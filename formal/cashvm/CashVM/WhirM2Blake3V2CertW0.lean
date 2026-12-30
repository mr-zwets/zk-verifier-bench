import CashVM.WhirM2Blake3V2CertW0Part3

/-!
# CashVM.WhirM2Blake3V2CertW0

Complete 100% separate-specification Lean 4 CashVM certification of:
1. **`cert_m2v2_fn88_EVAL_W0_MASK`** (`id = 0x21`, 668 ops, exact cost `43,658`):
   proves the shipped `EVAL_W0_MASK` bytecode computes exact
   `encodeEF3_24 (m2v2EvalW0MaskV2Spec z rZc eta betaLu rPrimes sPairs muNext)`.
2. **`cert_m2v2_fn90_ROLE_CODE_W0`** (`id = 0x36`, 46 ops, exact cost `43,745`, Input 1):
   proves the shipped `ROLE_CODE_W0` bytecode succeeds and verifies `WhirM2V2RoleCodeW0Valid`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**,
**ZERO oracle placeholders**.
-/

namespace CashVM.WhirM2Blake3V2Cert

set_option maxRecDepth 4000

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

/-! ## Section 1: Pure Algebraic Equivalence Bridge to `m2v2EvalW0MaskV2Spec` -/

private theorem m2v2_ef3_zero_canon : EF3.zero.canonical :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

private theorem m2v2_ef3_one_canon : EF3.one.canonical :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

private theorem m2v2_ef3_zero_mul (x : EF3) : EF3.mul EF3.zero x = EF3.zero := by
  unfold EF3.mul EF3.zero; simp only [Int.zero_mul, Int.add_zero, Int.mul_zero, Int.zero_emod]

private theorem m2v2_ef3_one_mul {x : EF3} (hx : x.canonical) : EF3.mul EF3.one x = x := by
  unfold EF3.mul EF3.one; cases x with | mk c0 c1 c2 =>
    simp only [EF3.mk.injEq, Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_zero]
    exact ⟨Int.emod_eq_of_lt hx.1.1 hx.1.2, Int.emod_eq_of_lt hx.2.1.1 hx.2.1.2, Int.emod_eq_of_lt hx.2.2.1 hx.2.2.2⟩

private theorem m2v2_ef3_foldl_shift (ys : List EF3) (u : EF3) (hu : u.canonical) :
    ys.foldl EF3.add u = EF3.add u (ys.foldl EF3.add EF3.zero) := by
  induction ys generalizing u with
  | nil => simp only [List.foldl_nil]; exact (m2v2_ef3_add_zero hu).symm
  | cons y yt ih =>
    simp only [List.foldl_cons]
    rw [ih (EF3.add u y) (sc_ef3_add_canon _ _), ih (EF3.add EF3.zero y) (sc_ef3_add_canon _ _),
        m2v2_ef3_add_assoc]
    have hzy : EF3.add EF3.zero y = EF3.add y EF3.zero := m2v2_ef3_add_comm _ _
    rw [← m2v2_ef3_add_assoc u y, m2v2_ef3_add_assoc u y,
        show EF3.add (EF3.add EF3.zero y) (yt.foldl EF3.add EF3.zero) =
             EF3.add y (yt.foldl EF3.add EF3.zero) by
          rw [m2v2_ef3_add_assoc, m2v2_ef3_zero_add (sc_ef3_add_canon _ _)]]

/-- Exact algebraic equivalence between the inner `List.range d` fold in `m2v2EvalW0MaskV2Spec`
    and `m2v2PowSumEF3 r cs r` + `cs.foldl EF3.add EF3.zero`. -/
theorem m2v2_inner_range_fold_eq (ge7 : Nat → EF3) (eH eV r : EF3) (sh : Int)
    (off deg : Nat) (acc0 : EF3) (hacc0 : acc0.canonical) :
    let step := fun (s : EF3 × Nat × EF3) (_ : Nat) =>
      let term := EF3.mul (ge7 s.2.1) (EF3.add (EF3.scale eH sh) (EF3.mul eV s.2.2))
      (EF3.add s.1 term, s.2.1 + 1, EF3.mul s.2.2 r)
    let cs := (List.range deg).map (fun j => ge7 (off + j))
    ((List.range deg).foldl step (acc0, off, r)).1 =
      EF3.add acc0 (EF3.add (EF3.mul (cs.foldl EF3.add EF3.zero) (EF3.scale eH sh))
                            (EF3.mul (m2v2PowSumEF3 r cs r) eV)) ∧
    ((List.range deg).foldl step (acc0, off, r)).2.1 = off + deg := by
  have hFoldMap : ∀ (xs : List Nat) (st : EF3 × Nat × EF3) (f : EF3 × Nat × EF3 → Nat → EF3 × Nat × EF3),
      (∀ s a b, f s a = f s b) → (xs.map (· + 1)).foldl f st = xs.foldl f st := by
    intro xs; induction xs with
    | nil => intro _ _ _; rfl
    | cons x xt ihx => intro st f hf; simp only [List.map_cons, List.foldl_cons, hf st (x + 1) x]; exact ihx _ f hf
  have hGen : ∀ (d off0 : Nat) (acc pw : EF3), acc.canonical →
      let step := fun (s : EF3 × Nat × EF3) (_ : Nat) =>
        let term := EF3.mul (ge7 s.2.1) (EF3.add (EF3.scale eH sh) (EF3.mul eV s.2.2))
        (EF3.add s.1 term, s.2.1 + 1, EF3.mul s.2.2 r)
      let cs := (List.range d).map (fun j => ge7 (off0 + j))
      ((List.range d).foldl step (acc, off0, pw)).1 =
        EF3.add acc (EF3.add (EF3.mul (cs.foldl EF3.add EF3.zero) (EF3.scale eH sh))
                             (EF3.mul (m2v2PowSumEF3 r cs pw) eV)) ∧
      ((List.range d).foldl step (acc, off0, pw)).2.1 = off0 + d := by
    intro d; induction d with
    | zero =>
      intro off0 acc pw hacc
      simp only [List.range_zero, List.foldl_nil, List.map_nil, m2v2PowSumEF3, Nat.add_zero]
      refine ⟨?_, trivial⟩
      rw [m2v2_ef3_zero_mul, m2v2_ef3_zero_mul, m2v2_ef3_add_zero m2v2_ef3_zero_canon, m2v2_ef3_add_zero hacc]
    | succ d' ih =>
      intro off0 acc pw hacc
      have hRange : List.range (d' + 1) = 0 :: (List.range d').map (· + 1) := List.range_succ_eq_map
      simp only [hRange, List.foldl_cons]
      rw [hFoldMap (List.range d') _ _ (fun _ _ _ => rfl)]
      have hstep := ih (off0 + 1)
        (EF3.add acc (EF3.mul (ge7 off0) (EF3.add (EF3.scale eH sh) (EF3.mul eV pw))))
        (EF3.mul pw r) (sc_ef3_add_canon _ _)
      refine ⟨?_, by rw [hstep.2]; omega⟩
      rw [hstep.1]
      have hMapShift : ((0 :: (List.range d').map (· + 1)).map (fun j => ge7 (off0 + j))) =
          ge7 off0 :: (List.range d').map (fun j => ge7 (off0 + 1 + j)) := by
        simp only [List.map_cons, Nat.add_zero, List.map_map]
        congr 1; apply List.map_congr_left; intro j _; dsimp; rw [show off0 + (j + 1) = off0 + 1 + j by omega]
      rw [hMapShift]
      let restCs := (List.range d').map (fun j => ge7 (off0 + 1 + j))
      simp only [List.foldl_cons, m2v2PowSumEF3]
      rw [m2v2_ef3_foldl_shift restCs (EF3.add EF3.zero (ge7 off0)) (sc_ef3_add_canon _ _)]
      have hMul0 : EF3.mul (EF3.add EF3.zero (ge7 off0)) (EF3.scale eH sh) = EF3.mul (ge7 off0) (EF3.scale eH sh) := by
        rw [m2v2_ef3_add_mul, m2v2_ef3_zero_mul, m2v2_ef3_zero_add (sc_ef3_mul_canon _ _)]
      rw [m2v2_ef3_add_mul, hMul0, m2v2_ef3_add_mul, m2v2_ef3_mul_add, m2v2_ef3_add_assoc]
      have hTerm2 : EF3.mul (ge7 off0) (EF3.mul eV pw) = EF3.mul (EF3.mul (ge7 off0) pw) eV := by
        rw [m2v2_ef3_mul_comm eV pw, m2v2_ef3_mul_assoc]
      rw [hTerm2]
      apply congrArg (EF3.add acc)
      generalize EF3.mul (ge7 off0) (EF3.scale eH sh) = A
      generalize EF3.mul (EF3.mul (ge7 off0) pw) eV = B
      generalize EF3.mul (restCs.foldl EF3.add EF3.zero) (EF3.scale eH sh) = C
      generalize EF3.mul (m2v2PowSumEF3 r restCs (EF3.mul pw r)) eV = D
      rw [m2v2_ef3_add_assoc A B, ← m2v2_ef3_add_assoc B C D, m2v2_ef3_add_comm B C,
          m2v2_ef3_add_assoc C B D, ← m2v2_ef3_add_assoc A C (EF3.add B D)]
  exact hGen deg off acc0 r hacc0

/-- Exact equivalence between `m2v2ShiftLoopSpec k rs ws v s` (combined with `eH·sh` and `eV`)
    and the outer `List.range rs.length` fold in `m2v2EvalW0MaskV2Spec`! -/
theorem m2v2_shiftLoop_eq_range_fold (ge7 : Nat → EF3) (eH eV : EF3) (sh : Int)
    (k : Nat) (hk : 2 ≤ k) (rs : List EF3) (hrc : ∀ r ∈ rs, r.canonical)
    (ws : List Int) (off : Nat) (hwsLen : k * rs.length ≤ ws.length)
    (hwsB : ∀ w ∈ ws, PackedBound (8 * PNat) w)
    (hwsGe7 : ∀ i < k * rs.length, unpack17 (ws.getD i 0) = ge7 (off + i))
    (Mv Ms : Nat) (v s : Int)
    (hvB : PackedBound Mv v) (hMv : Mv + rs.length * (3 * PNat ^ 2) ≤ 128 * 256 ^ 16)
    (hsB : PackedBound Ms s) (hMs : Ms + rs.length * (k * (8 * PNat)) ≤ 128 * 256 ^ 16) :
    let res := m2v2ShiftLoopSpec k rs ws v s
    let init := EF3.add (EF3.mul (unpack17 s) (EF3.scale eH sh)) (EF3.mul (unpack17 v) eV)
    EF3.add (EF3.mul (unpack17 res.2) (EF3.scale eH sh)) (EF3.mul (unpack17 res.1) eV) =
      ((List.range rs.length).foldl (fun (st : EF3 × Nat) i =>
        let ri := rs.getD i EF3.zero
        let (acc', p', _) := (List.range k).foldl (fun (st2 : EF3 × Nat × EF3) _ =>
          let term := EF3.mul (ge7 st2.2.1) (EF3.add (EF3.scale eH sh) (EF3.mul eV st2.2.2))
          (EF3.add st2.1 term, st2.2.1 + 1, EF3.mul st2.2.2 ri)) (st.1, st.2, ri)
        (acc', p')) (init, off)).1 := by
  induction rs generalizing ws off Mv Ms v s with
  | nil => simp [m2v2ShiftLoopSpec]
  | cons r tl ih =>
    simp only [m2v2ShiftLoopSpec, List.length_cons]
    simp only [List.length_cons] at hwsLen hMv hMs
    have hkr : k * (tl.length + 1) = k + k * tl.length := by
      rw [show tl.length + 1 = 1 + tl.length by omega, Nat.mul_add, Nat.mul_one]
    have htakeLen : (ws.take k).length = k := by simp [List.length_take]; omega
    have htakeNe : ws.take k ≠ [] := by intro h; rw [h] at htakeLen; simp at htakeLen; omega
    have hMv1 : Mv + 3 * PNat ^ 2 ≤ 128 * 256 ^ 16 := by
      have : 1 * (3 * PNat ^ 2) ≤ (tl.length + 1) * (3 * PNat ^ 2) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hMs1 : Ms + (ws.take k).length * (8 * PNat) ≤ 128 * 256 ^ 16 := by
      rw [htakeLen]
      have : 1 * (k * (8 * PNat)) ≤ (tl.length + 1) * (k * (8 * PNat)) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hrC : r.canonical := hrc r (by simp)
    have ⟨hUn1, hUn2⟩ := m2v2EvalShiftSpec_unpack hrC htakeNe
      (fun w hw => hwsB w (List.mem_of_mem_take hw)) hvB hMv1 hsB hMs1
    have hStepB : PackedBound (Mv + 3 * PNat ^ 2) (m2v2EvalShiftSpec r (ws.take k) v s).1 ∧
                  PackedBound (Ms + k * (8 * PNat)) (m2v2EvalShiftSpec r (ws.take k) v s).2 := by
      cases hrev : (ws.take k).reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) htakeNe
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
            rw [show M0 + 8 * PNat + xt.length * (8 * PNat) = M0 + (xt.length + 1) * (8 * PNat) by rw [Nat.add_mul, Nat.one_mul]; omega] at hrec
            exact hrec
        have hcLB : PackedBound (8 * PNat) cL := hwsB cL (List.mem_of_mem_take (by rw [← List.mem_reverse, hrev]; simp))
        have hrrB : ∀ w ∈ rr, PackedBound (8 * PNat) w := fun w hw => hwsB w (List.mem_of_mem_take (by rw [← List.mem_reverse, hrev]; simp [hw]))
        have hrrLen : rr.length + 1 = k := by have := congrArg List.length hrev; simp [htakeLen] at this; omega
        have hsOut := hsumAccB rr cL (s + cL) (Ms + 8 * PNat) (sc_packedBound_add hsB hcLB) hrrB
        rw [show Ms + 8 * PNat + rr.length * (8 * PNat) = Ms + k * (8 * PNat) by rw [← hrrLen, Nat.add_mul, Nat.one_mul]; omega] at hsOut
        exact ⟨sc_packedBound_add hvB (m2v2_mulCol17Pk_packedBound r _ hrC (m2v2_unpack17_canon _)), hsOut⟩
    have hMapTake : (ws.take k).map unpack17 = (List.range k).map (fun j => ge7 (off + j)) := by
      apply List.ext_getElem (by rw [List.length_map, htakeLen, List.length_map, List.length_range])
      intro i hi1 hi2
      have hik : i < k := by rw [List.length_map, List.length_range] at hi2; exact hi2
      simp only [List.getElem_map, List.getElem_take, List.getElem_range]
      have hgi := hwsGe7 i (by simp only [List.length_cons]; rw [hkr]; omega)
      unfold List.getD at hgi; rw [List.getElem?_eq_getElem (by rw [hkr] at hwsLen; omega)] at hgi; exact hgi
    -- Rewrite LHS using ih
    have hRec := ih (fun r' hr' => hrc r' (by simp [hr'])) (ws.drop k) (off + k)
      (by rw [List.length_drop]; omega) (fun w hw => hwsB w (List.mem_of_mem_drop hw))
      (fun i hi => by
        have hgi : (ws.drop k).getD i 0 = ws.getD (k + i) 0 := by
          unfold List.getD; rw [List.getElem?_drop]
        rw [hgi, hwsGe7 (k + i) (by simp only [List.length_cons]; rw [hkr]; omega), Nat.add_assoc])
      (Mv + 3 * PNat ^ 2) (Ms + k * (8 * PNat))
      (m2v2EvalShiftSpec r (ws.take k) v s).1 (m2v2EvalShiftSpec r (ws.take k) v s).2
      hStepB.1 (by rw [Nat.add_mul, Nat.one_mul] at hMv; omega)
      hStepB.2 (by rw [Nat.add_mul, Nat.one_mul] at hMs; omega)
    rw [hRec]
    -- Rewrite RHS first step of List.range (tl.length + 1)
    have hRange : List.range (tl.length + 1) = 0 :: (List.range tl.length).map (· + 1) := List.range_succ_eq_map
    rw [hRange, List.foldl_cons, List.foldl_map]
    have hEqInit :
        EF3.add (EF3.mul (unpack17 (m2v2EvalShiftSpec r (ws.take k) v s).2) (EF3.scale eH sh))
                (EF3.mul (unpack17 (m2v2EvalShiftSpec r (ws.take k) v s).1) eV) =
        ((List.range k).foldl (fun (st2 : EF3 × Nat × EF3) _ =>
          let term := EF3.mul (ge7 st2.2.1) (EF3.add (EF3.scale eH sh) (EF3.mul eV st2.2.2))
          (EF3.add st2.1 term, st2.2.1 + 1, EF3.mul st2.2.2 r))
          (EF3.add (EF3.mul (unpack17 s) (EF3.scale eH sh)) (EF3.mul (unpack17 v) eV), off, r)).1 := by
      have ⟨hIn1, _⟩ := m2v2_inner_range_fold_eq ge7 eH eV r sh off k
        (EF3.add (EF3.mul (unpack17 s) (EF3.scale eH sh)) (EF3.mul (unpack17 v) eV)) (sc_ef3_add_canon _ _)
      rw [hIn1, hUn1, hUn2, hMapTake, m2v2_ef3_foldl_shift _ _ (m2v2_unpack17_canon s),
          m2v2_ef3_add_mul, m2v2_ef3_add_mul]
      generalize EF3.mul (unpack17 s) (EF3.scale eH sh) = A
      generalize EF3.mul (((List.range k).map (fun j => ge7 (off + j))).foldl EF3.add EF3.zero) (EF3.scale eH sh) = B
      generalize EF3.mul (unpack17 v) eV = C
      generalize EF3.mul (m2v2PowSumEF3 r ((List.range k).map (fun j => ge7 (off + j))) r) eV = D
      rw [m2v2_ef3_add_assoc A B, ← m2v2_ef3_add_assoc B C D, m2v2_ef3_add_comm B C,
          m2v2_ef3_add_assoc C B D, ← m2v2_ef3_add_assoc A C (EF3.add B D)]
    have hEqOff :
        ((List.range k).foldl (fun (st2 : EF3 × Nat × EF3) _ =>
          let term := EF3.mul (ge7 st2.2.1) (EF3.add (EF3.scale eH sh) (EF3.mul eV st2.2.2))
          (EF3.add st2.1 term, st2.2.1 + 1, EF3.mul st2.2.2 r))
          (EF3.add (EF3.mul (unpack17 s) (EF3.scale eH sh)) (EF3.mul (unpack17 v) eV), off, r)).2.1 = off + k :=
      (m2v2_inner_range_fold_eq ge7 eH eV r sh off k _ (sc_ef3_add_canon _ _)).2
    have hGet0 : (r :: tl).getD 0 EF3.zero = r := rfl
    have hGetS : ∀ j, (r :: tl).getD (j + 1) EF3.zero = tl.getD j EF3.zero := fun _ => rfl
    simp only [hGet0, hGetS]
    rw [← hEqInit, hEqOff]

/-- Exact equivalence between `m2v2W0LayerShift` and `m2v2EvalW0MaskV2Spec`'s `layerAcc`! -/
theorem m2v2W0LayerShift_eq_spec (ge7 : Nat → EF3) (eH eV : EF3) (nVars off : Nat)
    (hn : 2 ≤ nVars) (hnMax : nVars ≤ 12) (rp : List EF3) (hrpLen : rp.length = nVars)
    (hrpC : ∀ r ∈ rp, r.canonical)
    (ws : List Int) (hwsLen : ws.length = 10 + 5 * (nVars - 1))
    (hwsB : ∀ w ∈ ws, PackedBound (8 * PNat) w)
    (hwsGe7 : ∀ i < 10 + 5 * (nVars - 1), unpack17 (ws.getD i 0) = ge7 (off + i)) :
    let init := EF3.mul (ge7 off) (EF3.add (EF3.scale eH (Int.ofNat (2 ^ nVars))) eV)
    m2v2W0LayerShift eH eV (nVars - 1) (rp.getD 0 EF3.zero) (rp.drop 1) ws =
      ((List.range nVars).foldl (fun (st : EF3 × Nat) j =>
        let deg := if j = 0 then 9 else 5
        let rj := rp.getD j EF3.zero
        let (acc', p', _) := (List.range deg).foldl (fun (s : EF3 × Nat × EF3) _ =>
          let term := EF3.mul (ge7 s.2.1)
            (EF3.add (EF3.scale eH (Int.ofNat (2 ^ (nVars - 1)))) (EF3.mul eV s.2.2))
          (EF3.add s.1 term, s.2.1 + 1, EF3.mul s.2.2 rj)) (st.1, st.2, rj)
        (acc', p')) (init, off + 1)).1 := by
  let r0 := rp.getD 0 EF3.zero
  have hr0C : r0.canonical := by
    have hgi : r0 = rp[0]'(by omega) := by dsimp [r0]; unfold List.getD; rw [List.getElem?_eq_getElem (by omega)]; rfl
    rw [hgi]; exact hrpC _ (List.getElem_mem _)
  let c0 := ws.getD 0 0
  have hc0B : PackedBound (8 * PNat) c0 := by
    have hgi : c0 = ws[0]'(by omega) := by dsimp [c0]; unfold List.getD; rw [List.getElem?_eq_getElem (by omega)]; rfl
    rw [hgi]; exact hwsB _ (List.getElem_mem _)
  have hc2B : PackedBound (16 * PNat) (c0 + c0) :=
    (show 8 * PNat + 8 * PNat = 16 * PNat by omega) ▸ sc_packedBound_add hc0B hc0B
  have ⟨hshAV, hshAS⟩ := m2v2_shA_bounds (ws := ws) hr0C (by omega) hwsB
  have hDropLen : (rp.drop 1).length = nVars - 1 := by simp [List.length_drop, hrpLen]
  have hLoopEq := m2v2_shiftLoop_eq_range_fold ge7 eH eV (Int.ofNat (2 ^ (nVars - 1))) 5 (by decide)
    (rp.drop 1) (fun r hr => hrpC r (List.mem_of_mem_drop hr)) (ws.drop 10) (off + 10)
    (by simp only [List.length_drop, hrpLen, hwsLen]; omega)
    (fun w hw => hwsB w (List.mem_of_mem_drop hw))
    (fun i hi => by
      have hgi : (ws.drop 10).getD i 0 = ws.getD (10 + i) 0 := by unfold List.getD; rw [List.getElem?_drop]
      rw [hgi, hwsGe7 (10 + i) (by rw [hDropLen] at hi; omega), Nat.add_assoc])
    (8 * PNat + 3 * PNat ^ 2) (16 * PNat + 9 * (8 * PNat))
    (m2v2EvalShiftSpec r0 ((ws.drop 1).take 9) c0 (c0 + c0)).1
    (m2v2EvalShiftSpec r0 ((ws.drop 1).take 9) c0 (c0 + c0)).2
    hshAV (by rw [hDropLen]; have : (nVars - 1) * (3 * PNat ^ 2) ≤ 11 * (3 * PNat ^ 2) := Nat.mul_le_mul_right _ (by omega); have hlim : 8 * PNat + 3 * PNat ^ 2 + 11 * (3 * PNat ^ 2) ≤ 128 * 256 ^ 16 := by { unfold PNat; decide }; omega)
    hshAS (by rw [hDropLen]; have : (nVars - 1) * (5 * (8 * PNat)) ≤ 11 * (5 * (8 * PNat)) := Nat.mul_le_mul_right _ (by omega); have hlim : 16 * PNat + 9 * (8 * PNat) + 11 * (5 * (8 * PNat)) ≤ 128 * 256 ^ 16 := by { unfold PNat; decide }; omega)
  dsimp only [m2v2W0LayerShift]
  dsimp only [r0, c0] at hLoopEq
  rw [hLoopEq, hDropLen]
  have hRange : List.range nVars = 0 :: (List.range (nVars - 1)).map (· + 1) := by
    have : nVars = (nVars - 1) + 1 := by omega
    conv => lhs; rw [this, List.range_succ_eq_map]
  rw [hRange, List.foldl_cons, List.foldl_map]
  have hSuccNe : ∀ m : Nat, (m + 1 = 0) = False := fun m => eq_false (Nat.succ_ne_zero m)
  simp only [↓reduceIte, hSuccNe]
  -- Show first step (j = 0, deg = 9) matches shA!
  have h9Len : ((ws.drop 1).take 9).length = 9 := by simp [List.length_take, List.length_drop, hwsLen]
  have hUn := m2v2EvalShiftSpec_unpack hr0C
    (by intro h; rw [h] at h9Len; simp at h9Len)
    (fun w hw => hwsB w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
    hc0B (by unfold PNat; decide) hc2B (by rw [h9Len]; unfold PNat; decide)
  have hMap9 : ((ws.drop 1).take 9).map unpack17 = (List.range 9).map (fun j => ge7 (off + 1 + j)) := by
    apply List.ext_getElem (by rw [List.length_map, h9Len, List.length_map, List.length_range])
    intro i hi1 hi2
    have hi9 : i < 9 := by rw [List.length_map, List.length_range] at hi2; exact hi2
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
    have hgi := hwsGe7 (1 + i) (by omega)
    unfold List.getD at hgi; rw [List.getElem?_eq_getElem (by omega)] at hgi
    rw [← Nat.add_assoc] at hgi; exact hgi
  have hInitEq : EF3.add (EF3.mul (unpack17 (c0 + c0)) (EF3.scale eH (Int.ofNat (2 ^ (nVars - 1))))) (EF3.mul (unpack17 c0) eV) =
      EF3.mul (ge7 off) (EF3.add (EF3.scale eH (Int.ofNat (2 ^ nVars))) eV) := by
    have h2 : EF3.mul (unpack17 (c0 + c0)) (EF3.scale eH (Int.ofNat (2 ^ (nVars - 1)))) =
        EF3.mul (ge7 off) (EF3.scale eH (Int.ofNat (2 ^ nVars))) := by
      rw [m2v2_unpack17_add hc0B hc0B (by unfold PNat; decide), hwsGe7 0 (by omega), Nat.add_zero]
      rw [m2v2_ef3_add_mul]
      have hTwo : EF3.add (EF3.mul (ge7 off) (EF3.scale eH (Int.ofNat (2 ^ (nVars - 1)))))
                          (EF3.mul (ge7 off) (EF3.scale eH (Int.ofNat (2 ^ (nVars - 1))))) =
                  EF3.mul (ge7 off) (EF3.add (EF3.scale eH (Int.ofNat (2 ^ (nVars - 1)))) (EF3.scale eH (Int.ofNat (2 ^ (nVars - 1))))) :=
        (m2v2_ef3_mul_add _ _ _).symm
      rw [hTwo]; apply congrArg (EF3.mul (ge7 off))
      have hPow : (2 : Nat) ^ nVars = 2 ^ (nVars - 1) + 2 ^ (nVars - 1) := by
        have hnv : nVars = (nVars - 1) + 1 := by omega
        have hstep : (2 : Nat) ^ nVars = 2 ^ (nVars - 1) * 2 := by conv => lhs; rw [hnv, Nat.pow_succ]
        omega
      rw [hPow, show Int.ofNat (2 ^ (nVars - 1) + 2 ^ (nVars - 1)) = Int.ofNat (2 ^ (nVars - 1)) + Int.ofNat (2 ^ (nVars - 1)) from rfl]
      unfold EF3.scale EF3.add fAdd fMul; simp only [EF3.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;>
      · rw [← Int.add_emod, Int.mul_add]
    rw [h2, hwsGe7 0 (by omega), Nat.add_zero, m2v2_ef3_mul_add]
  have hStep0Eq :
      EF3.add (EF3.mul (unpack17 (m2v2EvalShiftSpec r0 ((ws.drop 1).take 9) c0 (c0 + c0)).2) (EF3.scale eH (Int.ofNat (2 ^ (nVars - 1)))))
              (EF3.mul (unpack17 (m2v2EvalShiftSpec r0 ((ws.drop 1).take 9) c0 (c0 + c0)).1) eV) =
      ((List.range 9).foldl (fun (s : EF3 × Nat × EF3) _ =>
        let term := EF3.mul (ge7 s.2.1) (EF3.add (EF3.scale eH (Int.ofNat (2 ^ (nVars - 1)))) (EF3.mul eV s.2.2))
        (EF3.add s.1 term, s.2.1 + 1, EF3.mul s.2.2 r0))
        (EF3.mul (ge7 off) (EF3.add (EF3.scale eH (Int.ofNat (2 ^ nVars))) eV), off + 1, r0)).1 := by
    have ⟨hIn1, _⟩ := m2v2_inner_range_fold_eq ge7 eH eV r0 (Int.ofNat (2 ^ (nVars - 1))) (off + 1) 9
      (EF3.mul (ge7 off) (EF3.add (EF3.scale eH (Int.ofNat (2 ^ nVars))) eV)) (sc_ef3_mul_canon _ _)
    rw [hIn1, ← hInitEq, hUn.1, hUn.2, hMap9, m2v2_ef3_foldl_shift _ _ (m2v2_unpack17_canon _),
        m2v2_ef3_add_mul, m2v2_ef3_add_mul]
    generalize EF3.mul (unpack17 (c0 + c0)) (EF3.scale eH (Int.ofNat (2 ^ (nVars - 1)))) = A
    generalize EF3.mul (((List.range 9).map (fun j => ge7 (off + 1 + j))).foldl EF3.add EF3.zero) (EF3.scale eH (Int.ofNat (2 ^ (nVars - 1)))) = B
    generalize EF3.mul (unpack17 c0) eV = C
    generalize EF3.mul (m2v2PowSumEF3 r0 ((List.range 9).map (fun j => ge7 (off + 1 + j))) r0) eV = D
    rw [m2v2_ef3_add_assoc A B, ← m2v2_ef3_add_assoc B C D, m2v2_ef3_add_comm B C,
        m2v2_ef3_add_assoc C B D, ← m2v2_ef3_add_assoc A C (EF3.add B D)]
  have hOff0 : ((List.range 9).foldl (fun (s : EF3 × Nat × EF3) _ =>
        let term := EF3.mul (ge7 s.2.1) (EF3.add (EF3.scale eH (Int.ofNat (2 ^ (nVars - 1)))) (EF3.mul eV s.2.2))
        (EF3.add s.1 term, s.2.1 + 1, EF3.mul s.2.2 r0))
        (EF3.mul (ge7 off) (EF3.add (EF3.scale eH (Int.ofNat (2 ^ nVars))) eV), off + 1, r0)).2.1 = off + 10 := by
    have := (m2v2_inner_range_fold_eq ge7 eH eV r0 (Int.ofNat (2 ^ (nVars - 1))) (off + 1) 9
      (EF3.mul (ge7 off) (EF3.add (EF3.scale eH (Int.ofNat (2 ^ nVars))) eV)) (sc_ef3_mul_canon _ _)).2
    omega
  have hDropGet : ∀ j, rp.getD (j + 1) EF3.zero = (rp.drop 1).getD j EF3.zero := fun j => by
    unfold List.getD; rw [List.getElem?_drop, Nat.add_comm]
  simp only [hDropGet]
  rw [← hStep0Eq, hOff0]

/-- Exact equivalence between `m2v2W0QuadTerm` and one iteration of `blk3`'s `List.range 4` fold! -/
theorem m2v2W0QuadTerm_eq_fold (ge7 : Nat → EF3) (k : Nat) (acc r0 mult mu t0 t1 : EF3)
    (ws8 : List Int) (hws : ∀ i < 8, unpack17 (ws8.getD i 0) = ge7 (8 * k + i)) :
    let quad := EF3.mul r0 (ef3OneMinus r0)
    let coeff := ef3Neg (EF3.mul mult quad)
    let coeffQ := EF3.mul coeff mu
    let wk := m2v2EvalEq2 t0 t1
    EF3.add acc (m2v2W0QuadTerm r0 mult mu t0 t1 ws8) =
      (List.range 4).foldl (fun a c =>
        let wc := wk.getD c EF3.zero
        EF3.add (EF3.add a (EF3.mul (ge7 (8 * k + c)) (EF3.mul coeff wc)))
          (EF3.mul (ge7 (8 * k + 4 + c)) (EF3.mul coeffQ wc))) acc := by
  have hr4 : List.range 4 = [0, 1, 2, 3] := by decide
  rw [hr4]; simp only [List.foldl_cons, List.foldl_nil]
  unfold m2v2W0QuadTerm m2v2EvalEq2 ef3OneMinus EF3.oneMinus; dsimp only
  have hNeg : EF3.sub EF3.zero (EF3.mul (EF3.mul r0 (EF3.sub EF3.one r0)) mult) =
      ef3Neg (EF3.mul mult (EF3.mul r0 (EF3.sub EF3.one r0))) := by
    rw [m2v2_ef3_mul_comm mult, m2v2_ef3_neg_eq _ (sc_ef3_mul_canon _ _)]
  rw [hNeg, hws 0 (by decide), hws 1 (by decide), hws 2 (by decide), hws 3 (by decide),
      hws 4 (by decide), hws 5 (by decide), hws 6 (by decide), hws 7 (by decide)]
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    m2v2_ef3_zero_add (sc_ef3_mul_canon _ _), m2v2_ef3_add_mul, Nat.add_assoc, Nat.add_zero,
    show (4 : Nat) + 1 = 5 from rfl, show (4 : Nat) + 2 = 6 from rfl, show (4 : Nat) + 3 = 7 from rfl]
  have hAssoc : ∀ a b c : EF3, EF3.mul (EF3.mul a b) c = EF3.mul a (EF3.mul c b) := fun a b c => by
    rw [m2v2_ef3_mul_assoc, m2v2_ef3_mul_comm b c]
  have hA : ∀ g c m a b : EF3, EF3.mul g (EF3.mul c (EF3.mul a (EF3.mul m b))) = EF3.mul g (EF3.mul (EF3.mul c m) (EF3.mul a b)) := fun g c m a b => by
    rw [← m2v2_ef3_mul_assoc a m b, m2v2_ef3_mul_comm a m, m2v2_ef3_mul_assoc m a b, ← m2v2_ef3_mul_assoc c m (EF3.mul a b)]
  simp only [hAssoc]
  simp only [hA]
  generalize EF3.mul (ge7 (8 * k)) (EF3.mul (ef3Neg (EF3.mul mult (EF3.mul r0 (EF3.sub EF3.one r0)))) (EF3.mul (EF3.sub EF3.one t0) (EF3.sub EF3.one t1))) = A0
  generalize EF3.mul (ge7 (8 * k + 1)) (EF3.mul (ef3Neg (EF3.mul mult (EF3.mul r0 (EF3.sub EF3.one r0)))) (EF3.mul t0 (EF3.sub EF3.one t1))) = A1
  generalize EF3.mul (ge7 (8 * k + 2)) (EF3.mul (ef3Neg (EF3.mul mult (EF3.mul r0 (EF3.sub EF3.one r0)))) (EF3.mul (EF3.sub EF3.one t0) t1)) = A2
  generalize EF3.mul (ge7 (8 * k + 3)) (EF3.mul (ef3Neg (EF3.mul mult (EF3.mul r0 (EF3.sub EF3.one r0)))) (EF3.mul t0 t1)) = A3
  generalize EF3.mul (ge7 (8 * k + 4)) (EF3.mul (EF3.mul (ef3Neg (EF3.mul mult (EF3.mul r0 (EF3.sub EF3.one r0)))) mu) (EF3.mul (EF3.sub EF3.one t0) (EF3.sub EF3.one t1))) = B0
  generalize EF3.mul (ge7 (8 * k + 5)) (EF3.mul (EF3.mul (ef3Neg (EF3.mul mult (EF3.mul r0 (EF3.sub EF3.one r0)))) mu) (EF3.mul t0 (EF3.sub EF3.one t1))) = B1
  generalize EF3.mul (ge7 (8 * k + 6)) (EF3.mul (EF3.mul (ef3Neg (EF3.mul mult (EF3.mul r0 (EF3.sub EF3.one r0)))) mu) (EF3.mul (EF3.sub EF3.one t0) t1)) = B2
  generalize EF3.mul (ge7 (8 * k + 7)) (EF3.mul (EF3.mul (ef3Neg (EF3.mul mult (EF3.mul r0 (EF3.sub EF3.one r0)))) mu) (EF3.mul t0 t1)) = B3
  have hS : ∀ x y z : EF3, EF3.add (EF3.add x y) z = EF3.add (EF3.add x z) y := fun x y z => by
    rw [m2v2_ef3_add_assoc, m2v2_ef3_add_comm y z, ← m2v2_ef3_add_assoc]
  have hF : EF3.add acc (EF3.add (EF3.add (EF3.add (EF3.add A0 A1) A2) A3) (EF3.add (EF3.add (EF3.add B0 B1) B2) B3)) =
      EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add acc A0) B0) A1) B1) A2) B2) A3) B3 := by
    rw [← m2v2_ef3_add_assoc acc, ← m2v2_ef3_add_assoc acc, ← m2v2_ef3_add_assoc acc,
        ← m2v2_ef3_add_assoc acc, ← m2v2_ef3_add_assoc, ← m2v2_ef3_add_assoc, ← m2v2_ef3_add_assoc]
    rw [hS _ A3 B0, hS _ A2 B0, hS _ A1 B0, hS _ A3 B1, hS _ A2 B1, hS _ A3 B2]
  exact hF

/-! ## Section 2: Master End-to-End Certification of `fn88` (`EVAL_W0_MASK`, 668 ops, cost `43,658`) -/

private theorem m2v2_ep14_list (e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 : EF3)
    (h1 : e1.canonical) (h2 : e2 = e1.mul e1) (h3 : e3 = e2.mul e1) (h4 : e4 = e3.mul e1)
    (h5 : e5 = e4.mul e1) (h6 : e6 = e5.mul e1) (h7 : e7 = e6.mul e1) (h8 : e8 = e7.mul e1)
    (h9 : e9 = e8.mul e1) (h10 : e10 = e9.mul e1) (h11 : e11 = e10.mul e1) (h12 : e12 = e11.mul e1)
    (h13 : e13 = e12.mul e1) (h14 : e14 = e13.mul e1) :
    (List.range 14).foldl (fun acc _ => acc ++ [EF3.mul (acc.getLastD EF3.one) e1]) [EF3.one] =
      [EF3.one, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14] := by
  have hLast : ∀ (l : List EF3) (x : EF3), (l ++ [x]).getLastD EF3.one = x := by
    intro l x; induction l with
    | nil => rfl
    | cons a tl ihl => cases tl with | nil => rfl | cons b tl' => simpa [List.getLastD] using ihl
  have hS : ∀ (l : List EF3) (x y : EF3) (k : Nat) (xs : List Nat), y = EF3.mul x e1 →
      List.foldl (fun acc _ => acc ++ [EF3.mul (acc.getLastD EF3.one) e1]) (l ++ [x]) (k :: xs) =
      List.foldl (fun acc _ => acc ++ [EF3.mul (acc.getLastD EF3.one) e1]) ((l ++ [x]) ++ [y]) xs := by
    intro l x y k xs hy; simp only [List.foldl_cons, hLast, ← hy]
  have hR14 : List.range 14 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := by decide
  rw [hR14]
  conv => lhs; rw [show ([EF3.one] : List EF3) = [] ++ [EF3.one] from rfl]
  rw [hS _ _ e1 _ _ (m2v2_ef3_one_mul h1).symm, hS _ _ e2 _ _ h2, hS _ _ e3 _ _ h3,
      hS _ _ e4 _ _ h4, hS _ _ e5 _ _ h5, hS _ _ e6 _ _ h6, hS _ _ e7 _ _ h7,
      hS _ _ e8 _ _ h8, hS _ _ e9 _ _ h9, hS _ _ e10 _ _ h10, hS _ _ e11 _ _ h11,
      hS _ _ e12 _ _ h12, hS _ _ e13 _ _ h13, hS _ _ e14 _ _ h14]
  simp only [List.foldl_nil, List.cons_append, List.nil_append]

private theorem m2v2_pref_eq (a0 a1 a2 a3 a4 a5 a6 a7 a8 : EF3) :
    ((((((a0.mul a3.oneMinus).mul a4.oneMinus).mul a5.oneMinus).mul a6.oneMinus).mul a7.oneMinus).mul a8.oneMinus).mul
      (((a1.oneMinus.mul a2.oneMinus).add ((a1.mul a2.oneMinus).mul ⟨0, 1, 0⟩)).add
        ((a1.oneMinus.mul a2).mul ⟨0, 0, 1⟩)) =
    (a0.mul ((((((EF3.one.mul (ef3OneMinus a3)).mul (ef3OneMinus a4)).mul (ef3OneMinus a5)).mul (ef3OneMinus a6)).mul (ef3OneMinus a7)).mul (ef3OneMinus a8))).mul
      ((((ef3OneMinus a1).mul (ef3OneMinus a2)).add ((EF3.mul ⟨0, 1, 0⟩ a1).mul (ef3OneMinus a2))).add
        ((EF3.mul ⟨0, 0, 1⟩ (ef3OneMinus a1)).mul a2)) := by
  have hom : ∀ x : EF3, ef3OneMinus x = x.oneMinus := fun _ => rfl
  simp only [hom]
  rw [m2v2_ef3_one_mul (m2v2_ef3_oneMinus_canon a3)]
  have hL : ((((((a0.mul a3.oneMinus).mul a4.oneMinus).mul a5.oneMinus).mul a6.oneMinus).mul a7.oneMinus).mul a8.oneMinus) =
      a0.mul (((((a3.oneMinus.mul a4.oneMinus).mul a5.oneMinus).mul a6.oneMinus).mul a7.oneMinus).mul a8.oneMinus) := by
    rw [m2v2_ef3_mul_assoc a0, m2v2_ef3_mul_assoc a0, m2v2_ef3_mul_assoc a0, m2v2_ef3_mul_assoc a0, m2v2_ef3_mul_assoc a0]
  have hR1 : (a1.mul a2.oneMinus).mul ⟨0, 1, 0⟩ = (EF3.mul ⟨0, 1, 0⟩ a1).mul a2.oneMinus := by
    rw [m2v2_ef3_mul_comm (a1.mul a2.oneMinus) ⟨0, 1, 0⟩, m2v2_ef3_mul_assoc]
  have hR2 : (a1.oneMinus.mul a2).mul ⟨0, 0, 1⟩ = (EF3.mul ⟨0, 0, 1⟩ a1.oneMinus).mul a2 := by
    rw [m2v2_ef3_mul_comm (a1.oneMinus.mul a2) ⟨0, 0, 1⟩, m2v2_ef3_mul_assoc]
  rw [hL, hR1, hR2]

private theorem m2v2_blk0_init_eq (g0 eta ep2 : EF3) :
    EF3.add (EF3.mul (EF3.add g0 g0) (EF3.scale eta 1024)) (EF3.mul g0 ep2) =
    EF3.mul g0 (EF3.add (EF3.scale eta 2048) ep2) := by
  have hSc : EF3.add (EF3.scale eta 1024) (EF3.scale eta 1024) = EF3.scale eta 2048 := by
    unfold EF3.scale EF3.add fAdd fMul; simp only [EF3.mk.injEq]
    have hS : ∀ x : Int, (x * 1024 % P + x * 1024 % P) % P = x * 2048 % P := fun x => by
      rw [← Int.add_emod, ← Int.mul_add, show (1024 : Int) + 1024 = 2048 from rfl]
    exact ⟨hS _, hS _, hS _⟩
  rw [m2v2_ef3_add_mul, ← m2v2_ef3_mul_add g0 (EF3.scale eta 1024), hSc, ← m2v2_ef3_mul_add]

private theorem m2v2_eq7_getD_unpack (z : ByteArray) (_hzSz : z.size = 432)
    (hzCan : ∀ i < 18, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical)
    (i : Nat) (hi : i < 128) :
    let eq7Asc := (m2v2ExpandEqSpec (decodeEF3List (z.extract 216 384) 7)).reverse
    unpack17 (eq7Asc.getD i 0) = (m2v2Eq7Tensor (m2v2DecodeEF3Slice z 0 18)).getD i EF3.zero := by
  have hzSubCan : ∀ j < 7, (decodeEF3_24 ((z.extract 216 384).extract (24 * j) (24 * (j + 1)))).canonical := by
    intro j hj
    have he := ba_extract_extract z 216 384 (24 * j) 24 (by omega) (by omega)
    rw [show 24 * j + 24 = 24 * (j + 1) by omega, show 216 + 24 * j = 24 * (9 + j) by omega,
        show 24 * (9 + j) + 24 = 24 * (9 + j + 1) by omega] at he
    rw [he]; exact hzCan (9 + j) (by omega)
  have hPtsEq : decodeEF3List (z.extract 216 384) 7 =
      (List.range 7).map (fun b => (m2v2DecodeEF3Slice z 0 18).getD (9 + b) EF3.zero) := by
    have hGen : ∀ (b : ByteArray) (k : Nat),
        decodeEF3List b k = (List.range k).map (fun j => decodeEF3_24 (b.extract (24 * j) (24 * (j + 1)))) := by
      intro b k; induction k with
      | zero => rfl
      | succ k' ih =>
        unfold decodeEF3List; rw [ih, List.range_succ, List.map_append]; rfl
    rw [hGen]
    apply List.map_congr_left; intro b hb; rw [List.mem_range] at hb
    have he := ba_extract_extract z 216 384 (24 * b) 24 (by omega) (by omega)
    rw [show 24 * b + 24 = 24 * (b + 1) by omega, show 216 + 24 * b = 24 * (9 + b) by omega,
        show 24 * (9 + b) + 24 = 24 * (9 + b + 1) by omega] at he
    rw [he]
    unfold m2v2DecodeEF3Slice List.getD
    rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.getD_some]
    simp only [Nat.zero_add]
  have hMapEq : ((m2v2ExpandEqSpec (decodeEF3List (z.extract 216 384) 7)).reverse).map unpack17 =
      m2v2Eq7Tensor (m2v2DecodeEF3Slice z 0 18) := by
    rw [List.map_reverse, m2v2ExpandEqSpec_unpack (decodeEF3List (z.extract 216 384) 7) (by simp [decodeEF3List])]
    rw [m2v2ExpandEqEF3_reverse_eq_kron, hPtsEq]
    unfold m2v2Eq7Tensor
    have hR7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
    rw [hR7]; rfl
  have hLen : (m2v2ExpandEqSpec (decodeEF3List (z.extract 216 384) 7)).reverse.length = 128 := by
    rw [List.length_reverse, m2v2ExpandEqSpec_length]; simp [decodeEF3List]
  have hgi1 : ((m2v2ExpandEqSpec (decodeEF3List (z.extract 216 384) 7)).reverse.map unpack17)[i]'(by rw [List.length_map, hLen]; exact hi) =
      unpack17 ((m2v2ExpandEqSpec (decodeEF3List (z.extract 216 384) 7)).reverse.getD i 0) := by
    rw [List.getElem_map]; unfold List.getD; rw [List.getElem?_eq_getElem (by omega)]; rfl
  dsimp only; rw [← hgi1]
  have hgi2 : (m2v2Eq7Tensor (m2v2DecodeEF3Slice z 0 18)).getD i EF3.zero =
      (m2v2Eq7Tensor (m2v2DecodeEF3Slice z 0 18))[i]'(by rw [← hMapEq, List.length_map, hLen]; exact hi) := by
    unfold List.getD; rw [List.getElem?_eq_getElem (by rw [← hMapEq, List.length_map, hLen]; exact hi)]; rfl
  rw [hgi2]; congr 1

private theorem m2v2_ba_extract_append_sub_left (x y : ByteArray) (a b : Nat) (hab : a ≤ b) (hb : b ≤ x.size) :
    (x ++ y).extract a b = x.extract a b := by
  have h1 := ba_extract_extract (x ++ y) 0 x.size a (b - a) (by omega) (by omega)
  rw [m2v2_ba_extract_append_left x y, Nat.zero_add, show a + (b - a) = b by omega] at h1
  exact h1.symm

private theorem m2v2_ba_extract_append_sub_right (x y : ByteArray) (a b : Nat)
    (hx : x.size ≤ a) (hab : a ≤ b) (hb : b ≤ x.size + y.size) :
    (x ++ y).extract a b = y.extract (a - x.size) (b - x.size) := by
  have hsz : (x ++ y).size = x.size + y.size := m2v2_ba_size_append x y
  have h1 := ba_extract_extract (x ++ y) x.size (x ++ y).size (a - x.size) (b - a) (by omega) (by omega)
  rw [m2v2_ba_extract_append_right x y, show a - x.size + (b - a) = b - x.size by omega,
      show x.size + (a - x.size) = a by omega, show a + (b - a) = b by omega] at h1
  exact h1.symm

set_option maxHeartbeats 1200000 in
/-- **100% separate-specification CashVM certification of `m2v2FnBody_88` (`id = 0x21`, `EVAL_W0_MASK`, 668 ops).**
    Exact cost `43,658`. Proves the shipped bytecode computes exact
    `encodeEF3_24 (m2v2EvalW0MaskV2Spec z rZc eta betaLu rPrimes sPairs muNext)`. -/
theorem cert_m2v2_fn88_EVAL_W0_MASK :
    FnSpec m2v2FnOps_88 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 43658 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (zBytes rZcBytes etaBytes betaBytes handoff : ByteArray) (rest : List ByteArray),
        zBytes.size = 432 ∧ rZcBytes.size = 264 ∧ etaBytes.size = 24 ∧ betaBytes.size = 24 ∧ handoff.size = 1520 ∧
        (∀ i < 18, (decodeEF3_24 (zBytes.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ j < 11, (decodeEF3_24 (rZcBytes.extract (24 * j) (24 * (j + 1)))).canonical) ∧
        (decodeEF3_24 etaBytes).canonical ∧
        (decodeEF3_24 betaBytes).canonical ∧
        (∀ j < 14, (decodeEF3_24 (handoff.extract (32 + 24 * j) (32 + 24 * (j + 1)))).canonical) ∧
        (∀ j < 45, (decodeEF3_24 (handoff.extract (440 + 24 * j) (440 + 24 * (j + 1)))).canonical) ∧
        (decodeEF3_24 (handoff.extract 392 416)).canonical ∧
        sin = handoff :: betaBytes :: etaBytes :: rZcBytes :: zBytes :: rest ∧
        let z := m2v2DecodeEF3Slice zBytes 0 18
        let rZc := m2v2DecodeEF3Slice rZcBytes 0 11
        let eta := decodeEF3_24 etaBytes
        let betaLu := decodeEF3_24 betaBytes
        let rLeaf := m2v2DecodeEF3Slice handoff 32 14
        let rPrimes04 : List (List EF3) := [
          m2v2DecodeEF3Slice handoff 440 2,
          m2v2DecodeEF3Slice handoff 488 4,
          m2v2DecodeEF3Slice handoff 584 6,
          m2v2DecodeEF3Slice handoff 728 8,
          m2v2DecodeEF3Slice handoff 920 10]
        let rPrimes := rPrimes04 ++ [rLeaf.drop 2]
        let sPairs04 : List (EF3 × EF3) := (List.range 5).map (fun k =>
          (decodeEF3_24 (handoff.extract (1160 + 48 * k) (1184 + 48 * k)),
           decodeEF3_24 (handoff.extract (1184 + 48 * k) (1208 + 48 * k))))
        let sPairs := sPairs04 ++ [(rLeaf.getD 0 EF3.zero, rLeaf.getD 1 EF3.zero)]
        let muNext := m2v2DecodeEF3Slice handoff 1400 5 ++ [decodeEF3_24 (handoff.extract 392 416)]
        sout = encodeEF3_24 (m2v2EvalW0MaskV2Spec z rZc eta betaLu rPrimes sPairs muNext) :: rest) := by
  intro tx idx cfg fnIn sin altIn cost sout alt fn hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, zBytes, rZcBytes, etaBytes, betaBytes, handoff, rest,
    hzSz, hrZcSz, hetaSz, hbetaSz, hhSz, hzCan, hrZcCan, hetaCan, hbetaCan, hLeafCan, hH440Can, hMu5Can, rfl, rfl⟩
  -- Phase 0 (0..116, cost 10973)
  have hP0 := fn88_phase0 tx idx cfg hcfg fn htbl cs ctrl hact zBytes rZcBytes etaBytes betaBytes handoff rest alt
    hzSz hetaSz hbetaSz hzCan hetaCan hbetaCan
  let eqFull := m2v2ExpandEqSpec (decodeEF3List (zBytes.extract 216 384) 7)
  let eq7Asc := eqFull.reverse
  have heqFullLen : eqFull.length = 128 := by dsimp [eqFull]; rw [m2v2ExpandEqSpec_length]; simp [decodeEF3List]
  have heqAscLen : eq7Asc.length = 128 := by dsimp [eq7Asc]; rw [List.length_reverse, heqFullLen]
  have heqAscB : ∀ w ∈ eq7Asc, PackedBound (8 * PNat) w := by
    intro w hw; dsimp [eq7Asc, eqFull] at hw; rw [List.mem_reverse] at hw
    exact m2v2ExpandEqSpec_bounds (decodeEF3List (zBytes.extract 216 384) 7) (by simp [decodeEF3List]) w hw
  have hDropRev : eqFull.drop 8 = (eq7Asc.take 120).reverse := by
    have h1 : eqFull = eq7Asc.reverse := by dsimp [eq7Asc]; rw [List.reverse_reverse]
    rw [h1]
    have hRevDrop : ∀ (xs : List Int) (m n : Nat), xs.length = m + n → xs.reverse.drop n = (xs.take m).reverse := by
      intro xs m n hlen
      have hsp : xs = xs.take m ++ xs.drop m := (List.take_append_drop m xs).symm
      conv => lhs; rw [hsp, List.reverse_append]
      rw [List.drop_append_of_le_length (by simp [List.length_drop, hlen])]
      simp [List.length_drop, hlen]
    exact hRevDrop eq7Asc 120 8 (by omega)
  rw [hDropRev] at hP0
  -- Phase 1 (116..277, cost 1291)
  let zs := fun i => decodeEF3_24 (zBytes.extract (24 * i) (24 * (i + 1)))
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
  let altHi := encodeScriptNum (pack17 w3) :: encodeScriptNum (pack17 w2) ::
               encodeScriptNum (pack17 w1) :: encodeScriptNum (pack17 w0) ::
               encodeScriptNum (pack17 pref) :: alt
  let eta := decodeEF3_24 etaBytes
  let betaLu := decodeEF3_24 betaBytes
  have hP1 := fn88_phase1 tx idx cfg hcfg fn cs ctrl hact eq7Asc heqAscLen heqAscB
    (encodeScriptNum (pack17 betaLu)) (encodeScriptNum (pack17 eta)) handoff rZcBytes rest altHi
  -- Phase 2 (277..363, cost 6672)
  have hP2 := fn88_phase2 tx idx cfg hcfg fn htbl cs ctrl hact eq7Asc heqAscLen heqAscB
    eta hetaCan (encodeScriptNum (pack17 betaLu)) handoff rZcBytes rest altHi hrZcSz hrZcCan hhSz
  -- Properties of sAll, rAll, muAll
  let rAll := handoff.extract 440 1160 ++ handoff.extract 80 368
  let sAll := handoff.extract 1160 1400 ++ handoff.extract 32 80
  let muAll := handoff.extract 1400 1520 ++ handoff.extract 392 416
  have hrAllSz : rAll.size = 1008 := by
    dsimp [rAll]; rw [m2v2_ba_size_append, ba_size_extract _ 440 1160 (by decide), ba_size_extract _ 80 368 (by decide)]; omega
  have hsAllSz : sAll.size = 288 := by
    dsimp [sAll]; rw [m2v2_ba_size_append, ba_size_extract _ 1160 1400 (by decide), ba_size_extract _ 32 80 (by decide)]; omega
  have hmuAllSz : muAll.size = 144 := by
    dsimp [muAll]; rw [m2v2_ba_size_append, ba_size_extract _ 1400 1520 (by decide), ba_size_extract _ 392 416 (by decide)]; omega
  have hrAllExL : ∀ a b, a ≤ b → b ≤ 720 → rAll.extract a b = handoff.extract (440 + a) (440 + b) := fun a b hab hb => by
    dsimp [rAll]
    have hszL : (handoff.extract 440 1160).size = 720 := by rw [ba_size_extract _ 440 1160 (by decide)]; omega
    rw [m2v2_ba_extract_append_sub_left _ _ a b hab (by omega), m2v2_ba_extract_shift handoff 440 720 a b (by omega) hab hb]
  have hrAllExR : ∀ a b, 720 ≤ a → a ≤ b → b ≤ 1008 → rAll.extract a b = handoff.extract (80 + (a - 720)) (80 + (b - 720)) := fun a b h7 hab hb => by
    dsimp [rAll]
    have hszL : (handoff.extract 440 1160).size = 720 := by rw [ba_size_extract _ 440 1160 (by decide)]; omega
    have hszR : (handoff.extract 80 368).size = 288 := by rw [ba_size_extract _ 80 368 (by decide)]; omega
    rw [m2v2_ba_extract_append_sub_right _ _ a b (by omega) hab (by omega), hszL, m2v2_ba_extract_shift handoff 80 288 (a - 720) (b - 720) (by omega) (by omega) (by omega)]
  have hsAllExL : ∀ a b, a ≤ b → b ≤ 240 → sAll.extract a b = handoff.extract (1160 + a) (1160 + b) := fun a b hab hb => by
    dsimp [sAll]
    have hszL : (handoff.extract 1160 1400).size = 240 := by rw [ba_size_extract _ 1160 1400 (by decide)]; omega
    rw [m2v2_ba_extract_append_sub_left _ _ a b hab (by omega), m2v2_ba_extract_shift handoff 1160 240 a b (by omega) hab hb]
  have hsAllExR : ∀ a b, 240 ≤ a → a ≤ b → b ≤ 288 → sAll.extract a b = handoff.extract (32 + (a - 240)) (32 + (b - 240)) := fun a b h2 hab hb => by
    dsimp [sAll]
    have hszL : (handoff.extract 1160 1400).size = 240 := by rw [ba_size_extract _ 1160 1400 (by decide)]; omega
    have hszR : (handoff.extract 32 80).size = 48 := by rw [ba_size_extract _ 32 80 (by decide)]; omega
    rw [m2v2_ba_extract_append_sub_right _ _ a b (by omega) hab (by omega), hszL, m2v2_ba_extract_shift handoff 32 48 (a - 240) (b - 240) (by omega) (by omega) (by omega)]
  have hmuAllExL : ∀ a b, a ≤ b → b ≤ 120 → muAll.extract a b = handoff.extract (1400 + a) (1400 + b) := fun a b hab hb => by
    dsimp [muAll]
    have hszL : (handoff.extract 1400 1520).size = 120 := by rw [ba_size_extract _ 1400 1520 (by decide)]; omega
    rw [m2v2_ba_extract_append_sub_left _ _ a b hab (by omega), m2v2_ba_extract_shift handoff 1400 120 a b (by omega) hab hb]
  have hmuAllExR : muAll.extract 120 144 = handoff.extract 392 416 := by
    dsimp [muAll]
    have hszL : (handoff.extract 1400 1520).size = 120 := by rw [ba_size_extract _ 1400 1520 (by decide)]; omega
    have hszR : (handoff.extract 392 416).size = 24 := by rw [ba_size_extract _ 392 416 (by decide)]; omega
    rw [m2v2_ba_extract_append_sub_right _ _ 120 144 (by omega) (by decide) (by omega), hszL, m2v2_ba_extract_shift handoff 392 24 0 24 (by omega) (by decide) (by decide)]
  have hrAllCan : ∀ j < 42, (decodeEF3_24 (rAll.extract (24 * j) (24 * (j + 1)))).canonical := by
    intro j hj
    by_cases h30 : j < 30
    · rw [hrAllExL (24 * j) (24 * (j + 1)) (by omega) (by omega)]; exact hH440Can j (by omega)
    · rw [hrAllExR (24 * j) (24 * (j + 1)) (by omega) (by omega) (by omega)]
      have h1 : 80 + (24 * j - 720) = 32 + 24 * (j - 28) := by omega
      have h2 : 80 + (24 * (j + 1) - 720) = 32 + 24 * (j - 28 + 1) := by omega
      rw [h1, h2]; exact hLeafCan (j - 28) (by omega)
  have hsAllCan : ∀ j < 12, (decodeEF3_24 (sAll.extract (24 * j) (24 * (j + 1)))).canonical := by
    intro j hj
    by_cases h10 : j < 10
    · rw [hsAllExL (24 * j) (24 * (j + 1)) (by omega) (by omega)]
      have h1 : 1160 + 24 * j = 440 + 24 * (30 + j) := by omega
      have h2 : 1160 + 24 * (j + 1) = 440 + 24 * (30 + j + 1) := by omega
      rw [h1, h2]; exact hH440Can (30 + j) (by omega)
    · rw [hsAllExR (24 * j) (24 * (j + 1)) (by omega) (by omega) (by omega)]
      have h1 : 32 + (24 * j - 240) = 32 + 24 * (j - 10) := by omega
      have h2 : 32 + (24 * (j + 1) - 240) = 32 + 24 * (j - 10 + 1) := by omega
      rw [h1, h2]; exact hLeafCan (j - 10) (by omega)
  have hmuAllCan : ∀ j < 6, (decodeEF3_24 (muAll.extract (24 * j) (24 * (j + 1)))).canonical := by
    intro j hj
    by_cases h5 : j < 5
    · rw [hmuAllExL (24 * j) (24 * (j + 1)) (by omega) (by omega)]
      have h1 : 1400 + 24 * j = 440 + 24 * (40 + j) := by omega
      have h2 : 1400 + 24 * (j + 1) = 440 + 24 * (40 + j + 1) := by omega
      rw [h1, h2]; exact hH440Can (40 + j) (by omega)
    · have h5eq : j = 5 := by omega
      subst h5eq; exact hmuAllExR.symm ▸ hMu5Can
  -- Define powers of eta matching VM computation order
  let ep2 := EF3.mul eta eta
  let ep3 := EF3.mul ep2 eta
  let ep4 := EF3.mul ep3 eta
  let ep5 := EF3.mul ep4 eta
  let ep6 := EF3.mul ep5 eta
  let ep7 := EF3.mul ep6 eta
  let ep8 := EF3.mul ep7 eta
  let ep9 := EF3.mul ep8 eta
  let ep10 := EF3.mul ep9 eta
  let ep11 := EF3.mul ep10 eta
  let ep12 := EF3.mul ep11 eta
  let ep13 := EF3.mul ep12 eta
  let ep14 := EF3.mul ep13 eta
  let c0 := eq7Asc.getD 0 0
  let sh0 := m2v2ShiftLoopSpec 9 (m2v2DecodeEF3Slice rZcBytes 0 11) ((eq7Asc.drop 1).take 99) c0 (c0 + c0)
  let blk0 := EF3.add (EF3.mul (EF3.scale eta 1024) (unpack17 sh0.2)) (EF3.mul (unpack17 sh0.1) ep2)
  -- Phase 3 L0 (363..444, cost 2272)
  have hL0 := fn88_phase3_L0 tx idx cfg hcfg fn htbl cs ctrl hact eq7Asc heqAscLen heqAscB
    eta ep3 blk0 hetaCan (sc_ef3_mul_canon _ _) (sc_ef3_add_canon _ _)
    sAll rAll muAll (encodeScriptNum (pack17 betaLu)) rest altHi hsAllSz hrAllSz hmuAllSz hsAllCan hrAllCan hmuAllCan
  let blk1_0 := m2v2W0LayerShift ep3 ep4 1 (decodeEF3_24 (rAll.extract 0 24)) (m2v2DecodeEF3Slice (rAll.extract 24 48) 0 1) ((eq7Asc.drop 0).take 15)
  let blk3_0 := m2v2W0QuadTerm (decodeEF3_24 (rAll.extract 0 24)) ep5 (decodeEF3_24 (muAll.extract 0 24))
                  (decodeEF3_24 (sAll.extract 0 24)) (decodeEF3_24 (sAll.extract 24 48)) ((eq7Asc.drop 0).take 8)
  -- Phase 3 L1 prefix (444..448, 4 ops) + L1 core (448..478, cost 3003)
  let sl := fun a b => m2v2Pack51Asc ((eq7Asc.drop a).take (b - a))
  have hL1Pre : RunsTo 4
      { ops := m2v2FnOps_88, ip := 444, codeSep := cs,
        stack := encodeScriptNum (pack17 blk3_0) :: sl 8 48 ::
                 sAll.extract 48 288 :: muAll.extract 24 144 ::
                 encodeScriptNum (pack17 ep5) :: encodeScriptNum (pack17 blk1_0) ::
                 rAll.extract 48 1008 :: encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (pack17 blk0) ::
                 sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 15 40 ::
                 encodeScriptNum (pack17 betaLu) :: encodeScriptNum (pack17 eta) :: rest,
        altStack := altHi, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 448, codeSep := cs,
        stack := rAll.extract 72 1008 :: rAll.extract 48 72 ::
                 encodeScriptNum (pack17 blk3_0) :: sl 8 48 ::
                 sAll.extract 48 288 :: muAll.extract 24 144 ::
                 encodeScriptNum (pack17 ep5) :: encodeScriptNum (pack17 blk1_0) ::
                 encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (pack17 blk0) ::
                 sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 15 40 ::
                 encodeScriptNum (pack17 betaLu) :: encodeScriptNum (pack17 eta) :: rest,
        altStack := altHi, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+(1+(1+(1+0))) = 4)
    apply rt_smallInt 6 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c11 4 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c11 5 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c11 6 (by decide)) (by decide) (by decide); rw [m2v2_enc_24]
    have h48Sz : (rAll.extract 48 1008).size = 960 := by rw [ba_size_extract _ 48 1008 (by decide)]; omega
    apply rt_split hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c11 7 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
    rw [h48Sz, m2v2_ba_extract_shift rAll 48 960 0 24 (by omega) (by decide) (by decide),
        m2v2_ba_extract_shift rAll 48 960 24 960 (by omega) (by decide) (by decide)]
    exact runsTo_refl _
  -- Helper for sub-slice canonicality of rAll
  have hrSubCan : ∀ (start n : Nat), start + 24 * n ≤ 1008 → start % 24 = 0 →
      ∀ j < n, (decodeEF3_24 (((rAll.extract start 1008).extract 0 (24 * n)).extract (24 * j) (24 * (j + 1)))).canonical := by
    intro start n hle hmod j hj
    have h1 := m2v2_ba_extract_shift rAll start (1008 - start) 0 (24 * n) (by omega) (by omega) (by omega)
    rw [show start + (1008 - start) = 1008 by omega, Nat.add_zero] at h1
    rw [h1]
    have h2 := m2v2_ba_extract_shift rAll start (24 * n) (24 * j) (24 * (j + 1)) (by omega) (by omega) (by omega)
    rw [h2, show start + 24 * j = 24 * (start / 24 + j) by omega,
        show start + 24 * (j + 1) = 24 * (start / 24 + j + 1) by omega]
    exact hrAllCan (start / 24 + j) (by omega)
  have hDropTake : ∀ a b k, ((eq7Asc.drop a).take b).drop k = (eq7Asc.drop (a + k)).take (b - k) := fun a b k => by
    rw [List.drop_take, List.drop_drop]
  have hTakeTake : ∀ a b c, c ≤ b → ((eq7Asc.drop a).take b).take c = (eq7Asc.drop a).take c := fun a b c hcb => by
    rw [List.take_take, Nat.min_eq_left hcb]
  -- Layer 1 core (448..478, cost 3003)
  have hL1 := fn88_phase3_L123_core (ip0 := 448) tx idx cfg hcfg fn htbl cs ctrl hact
    3 (by decide) (by decide) (ByteArray.mk #[0x48]) m2v2_w0_enc_72 (by decide) (by decide)
    15 (by decide) (by decide) 18 (by decide) (by decide) (ByteArray.mk #[0x12])
    (fun _ => ⟨m2v2_w0_enc_18, by decide, by decide⟩) 3 (by decide) (by decide) 15 (by decide) (by decide)
    (by rw [m2v2FnOps_88_size]; decide)
    (fn88_op_c11 8 (by decide)) (fn88_op_c11 9 (by decide)) (fn88_op_c11 10 (by decide)) (fn88_op_c11 11 (by decide))
    (fn88_op_c11 12 (by decide)) (fn88_op_c11 13 (by decide)) (fn88_op_c11 14 (by decide)) (fn88_op_c11 15 (by decide))
    (fn88_op_c11 16 (by decide)) (fn88_op_c11 17 (by decide)) (fn88_op_c11 18 (by decide)) (fn88_op_c11 19 (by decide))
    (fn88_op_c11 20 (by decide)) (fn88_op_c11 21 (by decide)) (fn88_op_c11 22 (by decide)) (fn88_op_c11 23 (by decide))
    (fn88_op_c11 24 (by decide)) (fn88_op_c11 25 (by decide)) (fn88_op_c11 26 (by decide)) (fn88_op_c11 27 (by decide))
    (fn88_op_c11 28 (by decide)) (fn88_op_c11 29 (by decide)) (fn88_op_c11 30 (by decide)) (fn88_op_c11 31 (by decide))
    (fn88_op_c11 32 (by decide)) (fn88_op_c11 33 (by decide)) (fn88_op_c11 34 (by decide)) (fn88_op_c11 35 (by decide))
    (fn88_op_c11 36 (by decide)) (fn88_op_c11 37 (by decide))
    (rAll.extract 72 1008) (rAll.extract 48 72)
    (by rw [ba_size_extract _ 72 1008 (by decide)]; omega)
    (by rw [ba_size_extract _ 48 72 (by decide)]; omega) (hrAllCan 2 (by decide))
    (hrSubCan 72 3 (by decide) (by decide))
    blk3_0 ep5 blk1_0 eta (m2v2W0QuadTerm_canon _ _ _ _ _ _) (sc_ef3_mul_canon _ _) (m2v2W0LayerShift_canon _ _ _ _ _ _) hetaCan
    ((eq7Asc.drop 8).take 40) (by simp [List.length_take, List.length_drop, heqAscLen])
    (by simp [List.length_take, List.length_drop, heqAscLen])
    (fun w hw => heqAscB w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
    (sAll.extract 48 288) (muAll.extract 24 144)
    (by rw [ba_size_extract _ 48 288 (by decide)]; omega) (by rw [ba_size_extract _ 24 144 (by decide)]; omega)
    (by rw [m2v2_ba_extract_shift sAll 48 240 0 24 (by omega) (by decide) (by decide)]; exact hsAllCan 2 (by decide))
    (by rw [m2v2_ba_extract_shift sAll 48 240 24 48 (by omega) (by decide) (by decide)]; exact hsAllCan 3 (by decide))
    (by rw [m2v2_ba_extract_shift muAll 24 120 0 24 (by omega) (by decide) (by decide)]; exact hmuAllCan 1 (by decide))
    ((eq7Asc.drop 15).take 25) (by simp [List.length_take, List.length_drop, heqAscLen])
    (fun w hw => heqAscB w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
    (encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (pack17 blk0) ::
     sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 15 40 ::
     encodeScriptNum (pack17 betaLu) :: encodeScriptNum (pack17 eta) :: rest)
    (encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (pack17 blk0) ::
     sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 ::
     encodeScriptNum (pack17 betaLu) :: encodeScriptNum (pack17 eta) :: rest)
    rfl rfl rfl altHi
  -- Normalize slices after L1
  have hr72Sz : (rAll.extract 72 1008).size = 936 := by rw [ba_size_extract _ 72 1008 (by decide)]; omega
  have hr144Sz : (rAll.extract 144 1008).size = 864 := by rw [ba_size_extract _ 144 1008 (by decide)]; omega
  have hs48Sz : (sAll.extract 48 288).size = 240 := by rw [ba_size_extract _ 48 288 (by decide)]; omega
  have hmu24Sz : (muAll.extract 24 144).size = 120 := by rw [ba_size_extract _ 24 144 (by decide)]; omega
  dsimp only at hL1
  rw [hr72Sz, hs48Sz, hmu24Sz,
      m2v2_ba_extract_shift rAll 72 936 0 72 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift rAll 72 936 72 936 (by omega) (by decide) (by decide),
      hr144Sz,
      m2v2_ba_extract_shift rAll 144 864 0 24 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift rAll 144 864 24 864 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift sAll 48 240 0 24 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift sAll 48 240 24 48 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift sAll 48 240 48 240 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift muAll 24 120 0 24 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift muAll 24 120 24 120 (by omega) (by decide) (by decide),
      hDropTake 8 40 8, hTakeTake 8 40 8 (by decide)] at hL1
  let blk1_1 := EF3.add blk1_0 (m2v2W0LayerShift ep5 ep6 3 (decodeEF3_24 (rAll.extract 48 72)) (m2v2DecodeEF3Slice (rAll.extract 72 144) 0 3) ((eq7Asc.drop 15).take 25))
  let blk3_1 := EF3.add blk3_0 (m2v2W0QuadTerm (decodeEF3_24 (rAll.extract 48 72)) ep7 (decodeEF3_24 (muAll.extract 24 48))
                  (decodeEF3_24 (sAll.extract 48 72)) (decodeEF3_24 (sAll.extract 72 96)) ((eq7Asc.drop 8).take 8))
  -- Layer 2 core (478..508, cost 3727)
  have hL2 := fn88_phase3_L123_core (ip0 := 478) tx idx cfg hcfg fn htbl cs ctrl hact
    5 (by decide) (by decide) (ByteArray.mk #[0x78]) m2v2_w0_enc_120 (by decide) (by decide)
    13 (by decide) (by decide) 17 (by decide) (by decide) (ByteArray.mk #[0x11])
    (fun _ => ⟨m2v2_w0_enc_17, by decide, by decide⟩) 5 (by decide) (by decide) 14 (by decide) (by decide)
    (by rw [m2v2FnOps_88_size]; decide)
    (fn88_op_c11 38 (by decide)) (fn88_op_c11 39 (by decide)) (fn88_op_c12 0 (by decide)) (fn88_op_c12 1 (by decide))
    (fn88_op_c12 2 (by decide)) (fn88_op_c12 3 (by decide)) (fn88_op_c12 4 (by decide)) (fn88_op_c12 5 (by decide))
    (fn88_op_c12 6 (by decide)) (fn88_op_c12 7 (by decide)) (fn88_op_c12 8 (by decide)) (fn88_op_c12 9 (by decide))
    (fn88_op_c12 10 (by decide)) (fn88_op_c12 11 (by decide)) (fn88_op_c12 12 (by decide)) (fn88_op_c12 13 (by decide))
    (fn88_op_c12 14 (by decide)) (fn88_op_c12 15 (by decide)) (fn88_op_c12 16 (by decide)) (fn88_op_c12 17 (by decide))
    (fn88_op_c12 18 (by decide)) (fn88_op_c12 19 (by decide)) (fn88_op_c12 20 (by decide)) (fn88_op_c12 21 (by decide))
    (fn88_op_c12 22 (by decide)) (fn88_op_c12 23 (by decide)) (fn88_op_c12 24 (by decide)) (fn88_op_c12 25 (by decide))
    (fn88_op_c12 26 (by decide)) (fn88_op_c12 27 (by decide))
    (rAll.extract 168 1008) (rAll.extract 144 168)
    (by rw [ba_size_extract _ 168 1008 (by decide)]; omega)
    (by rw [ba_size_extract _ 144 168 (by decide)]; omega) (hrAllCan 6 (by decide))
    (hrSubCan 168 5 (by decide) (by decide))
    blk3_1 ep7 blk1_1 eta (sc_ef3_add_canon _ _) (sc_ef3_mul_canon _ _) (sc_ef3_add_canon _ _) hetaCan
    ((eq7Asc.drop 16).take 32) (by simp [List.length_take, List.length_drop, heqAscLen])
    (by simp [List.length_take, List.length_drop, heqAscLen])
    (fun w hw => heqAscB w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
    (sAll.extract 96 288) (muAll.extract 48 144)
    (by rw [ba_size_extract _ 96 288 (by decide)]; omega) (by rw [ba_size_extract _ 48 144 (by decide)]; omega)
    (by rw [m2v2_ba_extract_shift sAll 96 192 0 24 (by omega) (by decide) (by decide)]; exact hsAllCan 4 (by decide))
    (by rw [m2v2_ba_extract_shift sAll 96 192 24 48 (by omega) (by decide) (by decide)]; exact hsAllCan 5 (by decide))
    (by rw [m2v2_ba_extract_shift muAll 48 96 0 24 (by omega) (by decide) (by decide)]; exact hmuAllCan 2 (by decide))
    ((eq7Asc.drop 40).take 35) (by simp [List.length_take, List.length_drop, heqAscLen])
    (fun w hw => heqAscB w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
    (encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (pack17 blk0) ::
     sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 ::
     encodeScriptNum (pack17 betaLu) :: encodeScriptNum (pack17 eta) :: rest)
    (encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (pack17 blk0) ::
     sl 55 120 :: sl 75 120 :: sl 0 55 ::
     encodeScriptNum (pack17 betaLu) :: encodeScriptNum (pack17 eta) :: rest)
    rfl rfl rfl altHi
  have hr168Sz : (rAll.extract 168 1008).size = 840 := by rw [ba_size_extract _ 168 1008 (by decide)]; omega
  have hr288Sz : (rAll.extract 288 1008).size = 720 := by rw [ba_size_extract _ 288 1008 (by decide)]; omega
  have hs96Sz : (sAll.extract 96 288).size = 192 := by rw [ba_size_extract _ 96 288 (by decide)]; omega
  have hmu48Sz : (muAll.extract 48 144).size = 96 := by rw [ba_size_extract _ 48 144 (by decide)]; omega
  dsimp only at hL2
  rw [hr168Sz, hs96Sz, hmu48Sz,
      m2v2_ba_extract_shift rAll 168 840 0 120 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift rAll 168 840 120 840 (by omega) (by decide) (by decide),
      hr288Sz,
      m2v2_ba_extract_shift rAll 288 720 0 24 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift rAll 288 720 24 720 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift sAll 96 192 0 24 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift sAll 96 192 24 48 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift sAll 96 192 48 192 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift muAll 48 96 0 24 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift muAll 48 96 24 96 (by omega) (by decide) (by decide),
      hDropTake 16 32 8, hTakeTake 16 32 8 (by decide)] at hL2
  let blk1_2 := EF3.add blk1_1 (m2v2W0LayerShift ep7 ep8 5 (decodeEF3_24 (rAll.extract 144 168)) (m2v2DecodeEF3Slice (rAll.extract 168 288) 0 5) ((eq7Asc.drop 40).take 35))
  let blk3_2 := EF3.add blk3_1 (m2v2W0QuadTerm (decodeEF3_24 (rAll.extract 144 168)) ep9 (decodeEF3_24 (muAll.extract 48 72))
                  (decodeEF3_24 (sAll.extract 96 120)) (decodeEF3_24 (sAll.extract 120 144)) ((eq7Asc.drop 16).take 8))
  -- Layer 3 core (508..538, cost 4451)
  have hL3 := fn88_phase3_L123_core (ip0 := 508) tx idx cfg hcfg fn htbl cs ctrl hact
    7 (by decide) (by decide) (ByteArray.mk #[0xa8, 0x00]) m2v2_w0_enc_168 (by decide) (by decide)
    12 (by decide) (by decide) 16 (by decide) (by decide) ByteArray.empty
    (fun h => by omega) 7 (by decide) (by decide) 13 (by decide) (by decide)
    (by rw [m2v2FnOps_88_size]; decide)
    (fn88_op_c12 28 (by decide)) (fn88_op_c12 29 (by decide)) (fn88_op_c12 30 (by decide)) (fn88_op_c12 31 (by decide))
    (fn88_op_c12 32 (by decide)) (fn88_op_c12 33 (by decide)) (fn88_op_c12 34 (by decide)) (fn88_op_c12 35 (by decide))
    (fn88_op_c12 36 (by decide)) (fn88_op_c12 37 (by decide)) (fn88_op_c12 38 (by decide)) (fn88_op_c12 39 (by decide))
    (fn88_op_c13 0 (by decide)) (fn88_op_c13 1 (by decide)) (fn88_op_c13 2 (by decide)) (fn88_op_c13 3 (by decide))
    (fn88_op_c13 4 (by decide)) (fn88_op_c13 5 (by decide)) (fn88_op_c13 6 (by decide)) (fn88_op_c13 7 (by decide))
    (fn88_op_c13 8 (by decide)) (fn88_op_c13 9 (by decide)) (fn88_op_c13 10 (by decide)) (fn88_op_c13 11 (by decide))
    (fn88_op_c13 12 (by decide)) (fn88_op_c13 13 (by decide)) (fn88_op_c13 14 (by decide)) (fn88_op_c13 15 (by decide))
    (fn88_op_c13 16 (by decide)) (fn88_op_c13 17 (by decide))
    (rAll.extract 312 1008) (rAll.extract 288 312)
    (by rw [ba_size_extract _ 312 1008 (by decide)]; omega)
    (by rw [ba_size_extract _ 288 312 (by decide)]; omega) (hrAllCan 12 (by decide))
    (hrSubCan 312 7 (by decide) (by decide))
    blk3_2 ep9 blk1_2 eta (sc_ef3_add_canon _ _) (sc_ef3_mul_canon _ _) (sc_ef3_add_canon _ _) hetaCan
    ((eq7Asc.drop 24).take 24) (by simp [List.length_take, List.length_drop, heqAscLen])
    (by simp [List.length_take, List.length_drop, heqAscLen])
    (fun w hw => heqAscB w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
    (sAll.extract 144 288) (muAll.extract 72 144)
    (by rw [ba_size_extract _ 144 288 (by decide)]; omega) (by rw [ba_size_extract _ 72 144 (by decide)]; omega)
    (by rw [m2v2_ba_extract_shift sAll 144 144 0 24 (by omega) (by decide) (by decide)]; exact hsAllCan 6 (by decide))
    (by rw [m2v2_ba_extract_shift sAll 144 144 24 48 (by omega) (by decide) (by decide)]; exact hsAllCan 7 (by decide))
    (by rw [m2v2_ba_extract_shift muAll 72 72 0 24 (by omega) (by decide) (by decide)]; exact hmuAllCan 3 (by decide))
    ((eq7Asc.drop 75).take 45) (by simp [List.length_take, List.length_drop, heqAscLen])
    (fun w hw => heqAscB w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
    (encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (pack17 blk0) ::
     sl 55 120 :: sl 75 120 :: sl 0 55 ::
     encodeScriptNum (pack17 betaLu) :: encodeScriptNum (pack17 eta) :: rest)
    (encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (pack17 blk0) ::
     sl 55 120 :: sl 0 55 ::
     encodeScriptNum (pack17 betaLu) :: encodeScriptNum (pack17 eta) :: rest)
    rfl rfl rfl altHi
  have hr312Sz : (rAll.extract 312 1008).size = 696 := by rw [ba_size_extract _ 312 1008 (by decide)]; omega
  have hr480Sz : (rAll.extract 480 1008).size = 528 := by rw [ba_size_extract _ 480 1008 (by decide)]; omega
  have hs144Sz : (sAll.extract 144 288).size = 144 := by rw [ba_size_extract _ 144 288 (by decide)]; omega
  have hmu72Sz : (muAll.extract 72 144).size = 72 := by rw [ba_size_extract _ 72 144 (by decide)]; omega
  dsimp only at hL3
  rw [hr312Sz, hs144Sz, hmu72Sz,
      m2v2_ba_extract_shift rAll 312 696 0 168 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift rAll 312 696 168 696 (by omega) (by decide) (by decide),
      hr480Sz,
      m2v2_ba_extract_shift rAll 480 528 0 24 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift rAll 480 528 24 528 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift sAll 144 144 0 24 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift sAll 144 144 24 48 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift sAll 144 144 48 144 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift muAll 72 72 0 24 (by omega) (by decide) (by decide),
      m2v2_ba_extract_shift muAll 72 72 24 72 (by omega) (by decide) (by decide),
      hDropTake 24 24 8, hTakeTake 24 24 8 (by decide)] at hL3
  let blk1_3 := EF3.add blk1_2 (m2v2W0LayerShift ep9 ep10 7 (decodeEF3_24 (rAll.extract 288 312)) (m2v2DecodeEF3Slice (rAll.extract 312 480) 0 7) ((eq7Asc.drop 75).take 45))
  let blk3_3 := EF3.add blk3_2 (m2v2W0QuadTerm (decodeEF3_24 (rAll.extract 288 312)) ep11 (decodeEF3_24 (muAll.extract 72 96))
                  (decodeEF3_24 (sAll.extract 144 168)) (decodeEF3_24 (sAll.extract 168 192)) ((eq7Asc.drop 24).take 8))
  -- Layer 4 (538..577, cost 5173)
  have hL4 := fn88_phase3_L4 tx idx cfg hcfg fn htbl cs ctrl hact eq7Asc heqAscLen heqAscB
    eta ep11 blk0 blk1_3 blk3_3 hetaCan (sc_ef3_mul_canon _ _) (sc_ef3_add_canon _ _) (sc_ef3_add_canon _ _) (sc_ef3_add_canon _ _)
    sAll rAll muAll (encodeScriptNum (pack17 betaLu)) rest altHi hsAllSz hrAllSz hmuAllSz hsAllCan hrAllCan hmuAllCan
  let blk2_4 := m2v2W0LayerShift ep11 ep12 9 (decodeEF3_24 (rAll.extract 480 504)) (m2v2DecodeEF3Slice (rAll.extract 504 720) 0 9) ((eq7Asc.drop 0).take 55)
  let blk3_4 := EF3.add blk3_3 (m2v2W0QuadTerm (decodeEF3_24 (rAll.extract 480 504)) ep13 (decodeEF3_24 (muAll.extract 96 120))
                  (decodeEF3_24 (sAll.extract 192 216)) (decodeEF3_24 (sAll.extract 216 240)) ((eq7Asc.drop 32).take 8))
  -- Layer 5 (577..628, cost 5930)
  have hL5 := fn88_phase3_L5 tx idx cfg hcfg fn htbl cs ctrl hact eq7Asc heqAscLen heqAscB
    eta betaLu ep13 blk0 blk1_3 blk2_4 blk3_4 hetaCan hbetaCan (sc_ef3_mul_canon _ _)
    (sc_ef3_add_canon _ _) (sc_ef3_add_canon _ _) (m2v2W0LayerShift_canon _ _ _ _ _ _) (sc_ef3_add_canon _ _)
    sAll rAll muAll rest altHi hsAllSz hrAllSz hmuAllSz hsAllCan hrAllCan hmuAllCan
  let blk2_5 := EF3.add blk2_4 (m2v2W0LayerShift ep13 ep14 11 (decodeEF3_24 (rAll.extract 720 744)) (m2v2DecodeEF3Slice (rAll.extract 744 1008) 0 11) ((eq7Asc.drop 55).take 65))
  let blk3_5 := EF3.add blk3_4 (m2v2W0QuadTerm (decodeEF3_24 (rAll.extract 720 744)) (EF3.mul eta betaLu) (decodeEF3_24 (muAll.extract 120 144))
                  (decodeEF3_24 (sAll.extract 240 264)) (decodeEF3_24 (sAll.extract 264 288)) ((eq7Asc.drop 40).take 8))
  -- Phase 4 (628..668, cost 162)
  have hP4 := fn88_phase4 tx idx cfg hcfg fn htbl cs ctrl hact
    blk0 blk1_3 blk2_5 blk3_5 w0 w1 w2 w3 pref
    (sc_ef3_add_canon _ _) (sc_ef3_add_canon _ _) (sc_ef3_add_canon _ _) (sc_ef3_add_canon _ _)
    (sc_ef3_mul_canon _ _) (sc_ef3_mul_canon _ _) (sc_ef3_mul_canon _ _) (sc_ef3_mul_canon _ _) (sc_ef3_mul_canon _ _)
    (m2v2Pack51Asc (((eq7Asc.drop 40).take 8).drop 8))
    ((sAll.extract 240 288).extract 48 48) ((muAll.extract 120 144).extract 24 24)
    (encodeScriptNum (pack17 (EF3.mul ep14 eta))) ((rAll.extract 744 1008).extract 264 264)
    (encodeScriptNum (pack17 betaLu)) (encodeScriptNum (pack17 eta)) rest alt
  -- Chain all phases!
  have hAll := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hP0 hP1) hP2) hL0) hL1Pre) hL1) hL2) hL3) hL4) (runsTo_trans hL5 hP4)
  -- Now prove algebraic equality of the final EF3 value with m2v2EvalW0MaskV2Spec!
  let zList := m2v2DecodeEF3Slice zBytes 0 18
  let rZcList := m2v2DecodeEF3Slice rZcBytes 0 11
  let rLeaf := m2v2DecodeEF3Slice handoff 32 14
  let rPrimes04 : List (List EF3) := [
    m2v2DecodeEF3Slice handoff 440 2, m2v2DecodeEF3Slice handoff 488 4,
    m2v2DecodeEF3Slice handoff 584 6, m2v2DecodeEF3Slice handoff 728 8,
    m2v2DecodeEF3Slice handoff 920 10]
  let rPrimes := rPrimes04 ++ [rLeaf.drop 2]
  let sPairs04 : List (EF3 × EF3) := (List.range 5).map (fun k =>
    (decodeEF3_24 (handoff.extract (1160 + 48 * k) (1184 + 48 * k)),
     decodeEF3_24 (handoff.extract (1184 + 48 * k) (1208 + 48 * k))))
  let sPairs := sPairs04 ++ [(rLeaf.getD 0 EF3.zero, rLeaf.getD 1 EF3.zero)]
  let muNext := m2v2DecodeEF3Slice handoff 1400 5 ++ [decodeEF3_24 (handoff.extract 392 416)]
  have hAlg : EF3.mul (EF3.add (EF3.add (EF3.add (EF3.mul blk3_5 w3) (EF3.mul blk2_5 w2)) (EF3.mul blk1_3 w1)) (EF3.mul blk0 w0)) pref =
      m2v2EvalW0MaskV2Spec zList rZcList eta betaLu rPrimes sPairs muNext := by
    let ge7 := fun i => (m2v2Eq7Tensor zList).getD i EF3.zero
    have hGe7 : ∀ i < 128, unpack17 (eq7Asc.getD i 0) = ge7 i := fun i hi => m2v2_eq7_getD_unpack zBytes hzSz hzCan i hi
    have hZs : ∀ i < 18, zList.getD i EF3.zero = zs i := fun i hi => by
      dsimp [zList, zs]; unfold m2v2DecodeEF3Slice List.getD
      rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]; simp
    -- 1. Evaluate `ep` powers list from spec (O(1) via standalone m2v2_ep14_list!)
    have hepEval : (List.range 14).foldl (fun acc _ => acc ++ [EF3.mul (acc.getLastD EF3.one) eta]) [EF3.one] =
        [EF3.one, eta, ep2, ep3, ep4, ep5, ep6, ep7, ep8, ep9, ep10, ep11, ep12, ep13, ep14] :=
      m2v2_ep14_list eta ep2 ep3 ep4 ep5 ep6 ep7 ep8 ep9 ep10 ep11 ep12 ep13 ep14
        hetaCan rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    -- 2. Prefix equality: pref = (zs 0 * midZeroSpec) * laneWSpec (standalone theorem: instant!)
    have hPrefEq : pref =
        EF3.mul (EF3.mul (zList.getD 0 EF3.zero)
          ((List.range 6).foldl (fun acc b => EF3.mul acc (ef3OneMinus (zList.getD (3 + b) EF3.zero))) EF3.one))
          (EF3.add (EF3.add (EF3.mul (ef3OneMinus (zList.getD 1 EF3.zero)) (ef3OneMinus (zList.getD 2 EF3.zero)))
            (EF3.mul (EF3.mul ⟨0, 1, 0⟩ (zList.getD 1 EF3.zero)) (ef3OneMinus (zList.getD 2 EF3.zero))))
            (EF3.mul (EF3.mul ⟨0, 0, 1⟩ (ef3OneMinus (zList.getD 1 EF3.zero))) (zList.getD 2 EF3.zero))) := by
      have hr6 : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
      rw [hr6]; simp only [List.foldl_cons, List.foldl_nil]
      rw [hZs 0 (by decide), hZs 1 (by decide), hZs 2 (by decide), hZs 3 (by decide),
          hZs 4 (by decide), hZs 5 (by decide), hZs 6 (by decide), hZs 7 (by decide), hZs 8 (by decide)]
      exact m2v2_pref_eq (zs 0) (zs 1) (zs 2) (zs 3) (zs 4) (zs 5) (zs 6) (zs 7) (zs 8)
    -- 3. Block 0 equality
    have hBlk0Eq : blk0 =
        ((List.range 11).foldl (fun (st : EF3 × Nat) i =>
          let ri := rZcList.getD i EF3.zero
          let (acc', p', _) := (List.range 9).foldl (fun (s : EF3 × Nat × EF3) _ =>
            let term := EF3.mul (ge7 s.2.1) (EF3.add (EF3.scale eta 1024) (EF3.mul ep2 s.2.2))
            (EF3.add s.1 term, s.2.1 + 1, EF3.mul s.2.2 ri)) (st.1, st.2, ri)
          (acc', p')) (EF3.mul (ge7 0) (EF3.add (EF3.scale eta 2048) ep2), 1)).1 := by
      have hc0B : PackedBound (8 * PNat) c0 := by
        have hgi : c0 = eq7Asc[0]'(by omega) := by dsimp [c0]; unfold List.getD; rw [List.getElem?_eq_getElem (by omega)]; rfl
        rw [hgi]; exact heqAscB _ (List.getElem_mem _)
      have hc2B : PackedBound (16 * PNat) (c0 + c0) :=
        (show 8 * PNat + 8 * PNat = 16 * PNat by omega) ▸ sc_packedBound_add hc0B hc0B
      have hLoop0 := m2v2_shiftLoop_eq_range_fold ge7 eta ep2 1024 9 (by decide)
        rZcList (by intro r hr; unfold rZcList m2v2DecodeEF3Slice at hr; rw [List.mem_map] at hr; rcases hr with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj; simpa using hrZcCan j hj)
        ((eq7Asc.drop 1).take 99) 1 (by simp [rZcList, m2v2DecodeEF3Slice, List.length_take, List.length_drop, heqAscLen])
        (fun w hw => heqAscB w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
        (fun i hi => by
          have hi99 : i < 99 := by simp [rZcList, m2v2DecodeEF3Slice] at hi; exact hi
          have hgi : ((eq7Asc.drop 1).take 99).getD i 0 = eq7Asc.getD (1 + i) 0 := by
            unfold List.getD; rw [List.getElem?_take_of_lt hi99, List.getElem?_drop]
          rw [hgi, hGe7 (1 + i) (by omega)])
        (8 * PNat) (16 * PNat) c0 (c0 + c0) hc0B (by simp [rZcList, m2v2DecodeEF3Slice]; unfold PNat; decide)
        hc2B (by simp [rZcList, m2v2DecodeEF3Slice]; unfold PNat; decide)
      have hrZcLen : rZcList.length = 11 := by unfold rZcList m2v2DecodeEF3Slice; simp
      rw [hrZcLen] at hLoop0
      have hBlk0Init : EF3.add (EF3.mul (unpack17 (c0 + c0)) (EF3.scale eta 1024)) (EF3.mul (unpack17 c0) ep2) =
          EF3.mul (ge7 0) (EF3.add (EF3.scale eta 2048) ep2) := by
        rw [m2v2_unpack17_add hc0B hc0B (by unfold PNat; decide), hGe7 0 (by decide)]
        exact m2v2_blk0_init_eq (ge7 0) eta ep2
      rw [hBlk0Init] at hLoop0
      dsimp only [blk0]; rw [m2v2_ef3_mul_comm (EF3.scale eta 1024)]; exact hLoop0
    -- Helper: slice match for each GKR4 layer's rPrimes[k]
    have hRpSlice : ∀ (start n : Nat), start + 24 * n ≤ 1008 → 2 ≤ n →
        let rp := m2v2DecodeEF3Slice rAll start n
        rp.length = n ∧
        rp.getD 0 EF3.zero = decodeEF3_24 (rAll.extract start (start + 24)) ∧
        rp.drop 1 = m2v2DecodeEF3Slice (rAll.extract (start + 24) (start + 24 * n)) 0 (n - 1) := by
      intro start n hle hn
      have hlen : (m2v2DecodeEF3Slice rAll start n).length = n := by unfold m2v2DecodeEF3Slice; simp
      refine ⟨hlen, ?_, ?_⟩
      · unfold m2v2DecodeEF3Slice List.getD
        rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.getD_some]; simp
      · apply List.ext_getElem (by unfold m2v2DecodeEF3Slice; simp [List.length_drop])
        intro i hi1 hi2
        have hin : i < n - 1 := by unfold m2v2DecodeEF3Slice at hi2; simp at hi2; exact hi2
        unfold m2v2DecodeEF3Slice at hi1 hi2 ⊢; simp only [List.getElem_drop, List.getElem_map, List.getElem_range, Nat.zero_add]
        have he := m2v2_ba_extract_shift rAll (start + 24) (24 * (n - 1)) (24 * i) (24 * (i + 1)) (by omega) (by omega) (by omega)
        rw [show start + 24 + 24 * (n - 1) = start + 24 * n by omega] at he
        rw [he, show start + 24 + 24 * i = start + 24 * (1 + i) by omega,
            show start + 24 + 24 * (i + 1) = start + 24 * (1 + i + 1) by omega]
    -- Unfold m2v2EvalW0MaskV2Spec and apply clean O(1) rewrites (never simp over ep2..ep14)!
    have hGep : ∀ (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 : EF3),
        let L := [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
        L.getD 1 EF3.zero = e1 ∧ L.getD 2 EF3.zero = e2 ∧ L.getD 3 EF3.zero = e3 ∧
        L.getD 4 EF3.zero = e4 ∧ L.getD 5 EF3.zero = e5 ∧ L.getD 6 EF3.zero = e6 ∧
        L.getD 7 EF3.zero = e7 ∧ L.getD 8 EF3.zero = e8 ∧ L.getD 9 EF3.zero = e9 ∧
        L.getD 10 EF3.zero = e10 ∧ L.getD 11 EF3.zero = e11 ∧ L.getD 12 EF3.zero = e12 ∧
        L.getD 13 EF3.zero = e13 ∧ L.getD 14 EF3.zero = e14 := by
      intros; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hge1, hge2, hge3, hge4, hge5, hge6, hge7, hge8, hge9, hge10, hge11, hge12, hge13, hge14⟩ :=
      hGep EF3.one eta ep2 ep3 ep4 ep5 ep6 ep7 ep8 ep9 ep10 ep11 ep12 ep13 ep14
    unfold m2v2EvalW0MaskV2Spec
    dsimp only
    rw [hepEval]
    rw [show M2V2_GKR4_LAYER_VARS.getD 0 0 = 2 from rfl, show M2V2_GKR4_LAYER_VARS.getD 1 0 = 4 from rfl,
        show M2V2_GKR4_LAYER_VARS.getD 2 0 = 6 from rfl, show M2V2_GKR4_LAYER_VARS.getD 3 0 = 8 from rfl,
        show M2V2_GKR4_LAYER_VARS.getD 4 0 = 10 from rfl, show M2V2_GKR4_LAYER_VARS.getD 5 0 = 12 from rfl,
        show M2V2_G_BLOCK_OFF.getD 0 0 = 0 from rfl, show M2V2_G_BLOCK_OFF.getD 1 0 = 15 from rfl,
        show M2V2_G_BLOCK_OFF.getD 2 0 = 40 from rfl, show M2V2_G_BLOCK_OFF.getD 3 0 = 75 from rfl,
        show M2V2_G_BLOCK_OFF.getD 4 0 = 0 from rfl, show M2V2_G_BLOCK_OFF.getD 5 0 = 55 from rfl]
    rw [show 2 * 0 + 3 = 3 from rfl, show 2 * 0 + 4 = 4 from rfl,
        show 2 * 1 + 3 = 5 from rfl, show 2 * 1 + 4 = 6 from rfl,
        show 2 * 2 + 3 = 7 from rfl, show 2 * 2 + 4 = 8 from rfl,
        show 2 * 3 + 3 = 9 from rfl, show 2 * 3 + 4 = 10 from rfl,
        show 2 * 4 + 3 = 11 from rfl, show 2 * 4 + 4 = 12 from rfl,
        show 2 * 5 + 3 = 13 from rfl, show 2 * 5 + 4 = 14 from rfl]
    rw [hge1, hge2, hge3, hge4, hge5, hge6, hge7, hge8, hge9, hge10, hge11, hge12, hge13, hge14]
    -- Rewrite pref and eqHi
    rw [m2v2_ef3_mul_comm _ pref]
    have hEqHi : m2v2EvalEq2 (zList.getD 16 EF3.zero) (zList.getD 17 EF3.zero) = [w0, w1, w2, w3] := by
      rw [hZs 16 (by decide), hZs 17 (by decide)]; rfl
    rw [hPrefEq]
    apply congrArg (EF3.mul _)
    -- Match rPrimes[0..5] with m2v2DecodeEF3Slice rAll start n
    have hRpEq : ∀ (start n : Nat), start + 24 * n ≤ 720 →
        m2v2DecodeEF3Slice handoff (440 + start) n = m2v2DecodeEF3Slice rAll start n := fun start n hle => by
      unfold m2v2DecodeEF3Slice; apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
      rw [hrAllExL (start + 24 * j) (start + 24 * (j + 1)) (by omega) (by omega), Nat.add_assoc, Nat.add_assoc]
    have hRp5Eq : rLeaf.drop 2 = m2v2DecodeEF3Slice rAll 720 12 := by
      apply List.ext_getElem (by unfold rLeaf m2v2DecodeEF3Slice; simp [List.length_drop])
      intro i hi1 hi2
      have hi12 : i < 12 := by unfold m2v2DecodeEF3Slice at hi2; simp at hi2; exact hi2
      unfold rLeaf m2v2DecodeEF3Slice at hi1 hi2 ⊢; simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
      rw [hrAllExR (720 + 24 * i) (720 + 24 * (i + 1)) (by omega) (by omega) (by omega)]
      rw [show 80 + (720 + 24 * i - 720) = 32 + 24 * (2 + i) by omega,
          show 80 + (720 + 24 * (i + 1) - 720) = 32 + 24 * (2 + i + 1) by omega]
    have hLayerEq : ∀ (start nVars off : Nat) (eH eV : EF3),
        start % 24 = 0 → start + 24 * nVars ≤ 1008 → 2 ≤ nVars → nVars ≤ 12 →
        off + (10 + 5 * (nVars - 1)) ≤ 128 →
        let rp := m2v2DecodeEF3Slice rAll start nVars
        m2v2W0LayerShift eH eV (nVars - 1) (decodeEF3_24 (rAll.extract start (start + 24)))
          (m2v2DecodeEF3Slice (rAll.extract (start + 24) (start + 24 * nVars)) 0 (nVars - 1))
          ((eq7Asc.drop off).take (10 + 5 * (nVars - 1))) =
        ((List.range nVars).foldl (fun (st : EF3 × Nat) j =>
          let deg := if j = 0 then 9 else 5
          let rj := rp.getD j EF3.zero
          let (acc', p', _) := (List.range deg).foldl (fun (s : EF3 × Nat × EF3) _ =>
            let term := EF3.mul (ge7 s.2.1)
              (EF3.add (EF3.scale eH (Int.ofNat (2 ^ (nVars - 1)))) (EF3.mul eV s.2.2))
            (EF3.add s.1 term, s.2.1 + 1, EF3.mul s.2.2 rj)) (st.1, st.2, rj)
          (acc', p')) (EF3.mul (ge7 off) (EF3.add (EF3.scale eH (Int.ofNat (2 ^ nVars))) eV), off + 1)).1 := by
      intro start nVars off eH eV hmod hle hn hnM hoff
      have hS := hRpSlice start nVars hle hn
      rw [← hS.2.1, ← hS.2.2]
      exact m2v2W0LayerShift_eq_spec ge7 eH eV nVars off hn hnM (m2v2DecodeEF3Slice rAll start nVars) hS.1
        (by intro r hr; unfold m2v2DecodeEF3Slice at hr; rw [List.mem_map] at hr; rcases hr with ⟨j, hj, rfl⟩
            rw [List.mem_range] at hj
            rw [show start + 24 * j = 24 * (start / 24 + j) by omega, show start + 24 * (j + 1) = 24 * (start / 24 + j + 1) by omega]
            exact hrAllCan (start / 24 + j) (by omega))
        ((eq7Asc.drop off).take (10 + 5 * (nVars - 1)))
        (by simp [List.length_take, List.length_drop, heqAscLen]; omega)
        (fun w hw => heqAscB w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
        (fun i hi => by
          have hgi : ((eq7Asc.drop off).take (10 + 5 * (nVars - 1))).getD i 0 = eq7Asc.getD (off + i) 0 := by
            unfold List.getD; rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
          rw [hgi, hGe7 (off + i) (by omega)])
    -- Apply hLayerEq to all 6 layers!
    have hL0Eq := hLayerEq 0 2 0 ep3 ep4 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hL1Eq := hLayerEq 48 4 15 ep5 ep6 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hL2Eq := hLayerEq 144 6 40 ep7 ep8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hL3Eq := hLayerEq 288 8 75 ep9 ep10 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hL4Eq := hLayerEq 480 10 0 ep11 ep12 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hL5Eq := hLayerEq 720 12 55 ep13 ep14 (by decide) (by decide) (by decide) (by decide) (by decide)
    -- Apply m2v2W0QuadTerm_eq_fold to all 6 layers!
    have hQ : ∀ k, k < 6 → ∀ acc r0 mult mu t0 t1,
        EF3.add acc (m2v2W0QuadTerm r0 mult mu t0 t1 ((eq7Asc.drop (8 * k)).take 8)) =
        (List.range 4).foldl (fun a c =>
          let wc := (m2v2EvalEq2 t0 t1).getD c EF3.zero
          EF3.add (EF3.add a (EF3.mul (ge7 (8 * k + c)) (EF3.mul (ef3Neg (EF3.mul mult (EF3.mul r0 (ef3OneMinus r0)))) wc)))
            (EF3.mul (ge7 (8 * k + 4 + c)) (EF3.mul (EF3.mul (ef3Neg (EF3.mul mult (EF3.mul r0 (ef3OneMinus r0)))) mu) wc))) acc := by
      intro k hk acc r0 mult mu t0 t1
      exact m2v2W0QuadTerm_eq_fold ge7 k acc r0 mult mu t0 t1 ((eq7Asc.drop (8 * k)).take 8)
        (fun i hi => by
          have hgi : ((eq7Asc.drop (8 * k)).take 8).getD i 0 = eq7Asc.getD (8 * k + i) 0 := by
            unfold List.getD; rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
          rw [hgi, hGe7 (8 * k + i) (by omega)])
    -- Evaluate blk3 fold over List.range 6 = [0,1,2,3,4,5]
    have hR6 : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
    have hR5 : List.range 5 = [0, 1, 2, 3, 4] := by decide
    have hBlk3Eq : blk3_5 =
        (List.range 6).foldl (fun acc k =>
          let r0 := (rPrimes.getD k []).getD 0 EF3.zero
          let quad := EF3.mul r0 (ef3OneMinus r0)
          let coeff := if k < 5 then ef3Neg (EF3.mul (([EF3.one, eta, ep2, ep3, ep4, ep5, ep6, ep7, ep8, ep9, ep10, ep11, ep12, ep13, ep14] : List EF3).getD (2 * k + 5) EF3.zero) quad)
                       else ef3Neg (EF3.mul (EF3.mul eta betaLu) quad)
          let coeffQ := EF3.mul coeff (muNext.getD k EF3.zero)
          let (sk0, sk1) := sPairs.getD k (EF3.zero, EF3.zero)
          let wk := m2v2EvalEq2 sk0 sk1
          (List.range 4).foldl (fun a c =>
            let wc := wk.getD c EF3.zero
            EF3.add (EF3.add a (EF3.mul (ge7 (8 * k + c)) (EF3.mul coeff wc)))
              (EF3.mul (ge7 (8 * k + 4 + c)) (EF3.mul coeffQ wc))) acc) EF3.zero := by
      rw [hR6]
      dsimp only [rPrimes, rPrimes04, sPairs, sPairs04, muNext]
      rw [hR5]
      simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        show (0 : Nat) < 5 by decide, show (1 : Nat) < 5 by decide, show (2 : Nat) < 5 by decide,
        show (3 : Nat) < 5 by decide, show (4 : Nat) < 5 by decide, show ¬((5 : Nat) < 5) by decide, ↓reduceIte]
      rw [show 2 * 0 + 5 = 5 from rfl, show 2 * 1 + 5 = 7 from rfl, show 2 * 2 + 5 = 9 from rfl,
          show 2 * 3 + 5 = 11 from rfl, show 2 * 4 + 5 = 13 from rfl,
          hge5, hge7, hge9, hge11, hge13]
      rw [← hQ 5 (by decide), ← hQ 4 (by decide), ← hQ 3 (by decide),
          ← hQ 2 (by decide), ← hQ 1 (by decide), ← hQ 0 (by decide),
          m2v2_ef3_zero_add (m2v2W0QuadTerm_canon _ _ _ _ _ _)]
      simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      -- Now match each r0, mu, s0, s1 between handoff slices and rAll/sAll/muAll slices!
      have hRp0 : (m2v2DecodeEF3Slice handoff 440 2).getD 0 EF3.zero = decodeEF3_24 (rAll.extract 0 24) := by
        rw [hRpEq 0 2 (by decide)]; exact (hRpSlice 0 2 (by decide) (by decide)).2.1
      have hRp1 : (m2v2DecodeEF3Slice handoff 488 4).getD 0 EF3.zero = decodeEF3_24 (rAll.extract 48 72) := by
        rw [hRpEq 48 4 (by decide)]; exact (hRpSlice 48 4 (by decide) (by decide)).2.1
      have hRp2 : (m2v2DecodeEF3Slice handoff 584 6).getD 0 EF3.zero = decodeEF3_24 (rAll.extract 144 168) := by
        rw [hRpEq 144 6 (by decide)]; exact (hRpSlice 144 6 (by decide) (by decide)).2.1
      have hRp3 : (m2v2DecodeEF3Slice handoff 728 8).getD 0 EF3.zero = decodeEF3_24 (rAll.extract 288 312) := by
        rw [hRpEq 288 8 (by decide)]; exact (hRpSlice 288 8 (by decide) (by decide)).2.1
      have hRp4 : (m2v2DecodeEF3Slice handoff 920 10).getD 0 EF3.zero = decodeEF3_24 (rAll.extract 480 504) := by
        rw [hRpEq 480 10 (by decide)]; exact (hRpSlice 480 10 (by decide) (by decide)).2.1
      have hRp5 : (rLeaf.drop 2).getD 0 EF3.zero = decodeEF3_24 (rAll.extract 720 744) := by
        rw [hRp5Eq]; exact (hRpSlice 720 12 (by decide) (by decide)).2.1
      have hMuE : ∀ k < 5, (m2v2DecodeEF3Slice handoff 1400 5).getD k EF3.zero = decodeEF3_24 (muAll.extract (24 * k) (24 * (k + 1))) := fun k hk => by
        rw [hmuAllExL (24 * k) (24 * (k + 1)) (by omega) (by omega)]
        unfold m2v2DecodeEF3Slice List.getD; rw [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]
      have hMuList : m2v2DecodeEF3Slice handoff 1400 5 =
          [decodeEF3_24 (muAll.extract 0 24), decodeEF3_24 (muAll.extract 24 48), decodeEF3_24 (muAll.extract 48 72),
           decodeEF3_24 (muAll.extract 72 96), decodeEF3_24 (muAll.extract 96 120)] := by
        unfold m2v2DecodeEF3Slice; rw [hR5]; simp only [List.map_cons, List.map_nil]
        rw [hmuAllExL 0 24 (by decide) (by decide), hmuAllExL 24 48 (by decide) (by decide),
            hmuAllExL 48 72 (by decide) (by decide), hmuAllExL 72 96 (by decide) (by decide),
            hmuAllExL 96 120 (by decide) (by decide)]
      have hRL0 : rLeaf.getD 0 EF3.zero = decodeEF3_24 (sAll.extract 240 264) := by
        rw [hsAllExR 240 264 (by decide) (by decide) (by decide)]
        unfold rLeaf m2v2DecodeEF3Slice List.getD; rw [List.getElem?_map, List.getElem?_range (by decide), Option.map_some, Option.getD_some]
      have hRL1 : rLeaf.getD 1 EF3.zero = decodeEF3_24 (sAll.extract 264 288) := by
        rw [hsAllExR 264 288 (by decide) (by decide) (by decide)]
        unfold rLeaf m2v2DecodeEF3Slice List.getD; rw [List.getElem?_map, List.getElem?_range (by decide), Option.map_some, Option.getD_some]
      rw [hMuList, ← hmuAllExR]
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      rw [show (1160 + 48 * 0 : Nat) = 1160 + 0 from rfl, show (1184 + 48 * 0 : Nat) = 1160 + 24 from rfl,
          show (1208 + 48 * 0 : Nat) = 1160 + 48 from rfl,
          show (1160 + 48 * 1 : Nat) = 1160 + 48 from rfl, show (1184 + 48 * 1 : Nat) = 1160 + 72 from rfl,
          show (1208 + 48 * 1 : Nat) = 1160 + 96 from rfl,
          show (1160 + 48 * 2 : Nat) = 1160 + 96 from rfl, show (1184 + 48 * 2 : Nat) = 1160 + 120 from rfl,
          show (1208 + 48 * 2 : Nat) = 1160 + 144 from rfl,
          show (1160 + 48 * 3 : Nat) = 1160 + 144 from rfl, show (1184 + 48 * 3 : Nat) = 1160 + 168 from rfl,
          show (1208 + 48 * 3 : Nat) = 1160 + 192 from rfl,
          show (1160 + 48 * 4 : Nat) = 1160 + 192 from rfl, show (1184 + 48 * 4 : Nat) = 1160 + 216 from rfl,
          show (1208 + 48 * 4 : Nat) = 1160 + 240 from rfl]
      rw [← hsAllExL 0 24 (by decide) (by decide), ← hsAllExL 24 48 (by decide) (by decide),
          ← hsAllExL 48 72 (by decide) (by decide), ← hsAllExL 72 96 (by decide) (by decide),
          ← hsAllExL 96 120 (by decide) (by decide), ← hsAllExL 120 144 (by decide) (by decide),
          ← hsAllExL 144 168 (by decide) (by decide), ← hsAllExL 168 192 (by decide) (by decide),
          ← hsAllExL 192 216 (by decide) (by decide), ← hsAllExL 216 240 (by decide) (by decide)]
      rw [show rLeaf[0]?.getD EF3.zero = rLeaf.getD 0 EF3.zero from rfl,
          show rLeaf[1]?.getD EF3.zero = rLeaf.getD 1 EF3.zero from rfl, hRL0, hRL1,
          show (m2v2DecodeEF3Slice handoff 440 2)[0]?.getD EF3.zero = (m2v2DecodeEF3Slice handoff 440 2).getD 0 EF3.zero from rfl,
          show (m2v2DecodeEF3Slice handoff 488 4)[0]?.getD EF3.zero = (m2v2DecodeEF3Slice handoff 488 4).getD 0 EF3.zero from rfl,
          show (m2v2DecodeEF3Slice handoff 584 6)[0]?.getD EF3.zero = (m2v2DecodeEF3Slice handoff 584 6).getD 0 EF3.zero from rfl,
          show (m2v2DecodeEF3Slice handoff 728 8)[0]?.getD EF3.zero = (m2v2DecodeEF3Slice handoff 728 8).getD 0 EF3.zero from rfl,
          show (m2v2DecodeEF3Slice handoff 920 10)[0]?.getD EF3.zero = (m2v2DecodeEF3Slice handoff 920 10).getD 0 EF3.zero from rfl,
          show (rLeaf.drop 2)[0]?.getD EF3.zero = (rLeaf.drop 2).getD 0 EF3.zero from rfl,
          hRp0, hRp1, hRp2, hRp3, hRp4, hRp5]
    -- Now rewrite blk0, blk1_3, blk2_5, blk3_5 and reorder the 4-term eqHi sum!
    rw [hEqHi]
    rw [show ([w0, w1, w2, w3] : List EF3).getD 0 EF3.zero = w0 from rfl,
        show ([w0, w1, w2, w3] : List EF3).getD 1 EF3.zero = w1 from rfl,
        show ([w0, w1, w2, w3] : List EF3).getD 2 EF3.zero = w2 from rfl,
        show ([w0, w1, w2, w3] : List EF3).getD 3 EF3.zero = w3 from rfl]
    rw [← hBlk3Eq, ← hBlk0Eq]
    have hRpGet : rPrimes.getD 0 [] = m2v2DecodeEF3Slice rAll 0 2 ∧
        rPrimes.getD 1 [] = m2v2DecodeEF3Slice rAll 48 4 ∧
        rPrimes.getD 2 [] = m2v2DecodeEF3Slice rAll 144 6 ∧
        rPrimes.getD 3 [] = m2v2DecodeEF3Slice rAll 288 8 ∧
        rPrimes.getD 4 [] = m2v2DecodeEF3Slice rAll 480 10 ∧
        rPrimes.getD 5 [] = m2v2DecodeEF3Slice rAll 720 12 :=
      ⟨hRpEq 0 2 (by decide), hRpEq 48 4 (by decide), hRpEq 144 6 (by decide),
       hRpEq 288 8 (by decide), hRpEq 480 10 (by decide), hRp5Eq⟩
    rw [hRpGet.1, hRpGet.2.1, hRpGet.2.2.1, hRpGet.2.2.2.1, hRpGet.2.2.2.2.1, hRpGet.2.2.2.2.2]
    rw [← hL0Eq, ← hL1Eq, ← hL2Eq, ← hL3Eq, ← hL4Eq, ← hL5Eq]
    -- Both sides now have identical blk0, blk1_3, blk2_5, blk3_5! Just commute/associate the 4-term sum!
    rw [m2v2_ef3_mul_comm w0 blk0, m2v2_ef3_mul_comm w1 blk1_3, m2v2_ef3_mul_comm w2 blk2_5, m2v2_ef3_mul_comm w3 blk3_5]
    generalize EF3.mul blk0 w0 = T0; generalize EF3.mul blk1_3 w1 = T1
    generalize EF3.mul blk2_5 w2 = T2; generalize EF3.mul blk3_5 w3 = T3
    rw [m2v2_ef3_add_comm (EF3.add (EF3.add T3 T2) T1) T0, m2v2_ef3_add_comm (EF3.add T3 T2) T1,
        m2v2_ef3_add_comm T3 T2, m2v2_ef3_add_assoc T1 T2 T3]
  rw [hAlg] at hAll
  exact rt_cast_cost (by omega : 10973 + 1291 + 6672 + 2272 + 4 + (1917 + 3 * 362) + (1917 + 5 * 362) +
    (1917 + 7 * 362) + 5173 + (5930 + 162) = 43658) hAll

/-! ## Section 3: Input 1 (`ROLE_CODE_W0`, `fn90`, 46 ops, exact cost `43,745`) -/

private theorem m2v2_w0_enc_736 : ByteArray.mk #[0xe0, 0x02] = encodeScriptNum (Int.ofNat 736) :=
  (encodeScriptNum_of_pos_bytes 736 [0xe0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem m2v2_w0_enc_432 : ByteArray.mk #[0xb0, 0x01] = encodeScriptNum (Int.ofNat 432) :=
  (encodeScriptNum_of_pos_bytes 432 [0xb0, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem m2v2_w0_enc_864 : ByteArray.mk #[0x60, 0x03] = encodeScriptNum (Int.ofNat 864) :=
  (encodeScriptNum_of_pos_bytes 864 [0x60, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem m2v2_w0_enc_912 : ByteArray.mk #[0x90, 0x03] = encodeScriptNum (Int.ofNat 912) :=
  (encodeScriptNum_of_pos_bytes 912 [0x90, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem fn90_op_c0 (i : Nat) (hi : i < 40) :
    m2v2FnOps_90[i]'(by rw [m2v2FnOps_90_size]; omega) = m2v2Fn_90__c0[i]'(by rw [m2v2Fn_90__sz_c0]; omega) := by
  simp only [m2v2FnOps_90]; rw [Array.getElem_append_left (by rw [m2v2Fn_90__sz_c0]; omega)]

private theorem fn90_op_c1 (i : Nat) (hi : i < 6) :
    m2v2FnOps_90[40 + i]'(by rw [m2v2FnOps_90_size]; omega) = m2v2Fn_90__c1[i]'(by rw [m2v2Fn_90__sz_c1]; omega) := by
  simp only [m2v2FnOps_90]
  rw [Array.getElem_append_right (by rw [m2v2Fn_90__sz_c0]; omega)]
  simp only [m2v2Fn_90__sz_c0, Nat.add_sub_cancel_left]

/-- **100% separate-specification CashVM certification of `m2v2FnBody_90` (`id = 0x36`, `ROLE_CODE_W0`, 46 ops, Input 1).**
    Exact cost `43,745`. Certifies that Input 1 validates `WhirM2V2RoleCodeW0Valid` (including
    exact equality `aux24Mask = encodeEF3_24 (m2v2EvalW0MaskV2Spec ...)`). -/
theorem cert_m2v2_fn90_ROLE_CODE_W0 :
    FnSpec m2v2FnOps_90 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 43743 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (codeBlob1 aux24Mask t0Sib2 : ByteArray) (inp0 inp3 : TxInput),
        WhirM2V2RoleCodeW0Valid tx codeBlob1 aux24Mask t0Sib2 ∧
        tx.inputs[0]? = some inp0 ∧
        tx.inputs[3]? = some inp3 ∧
        9273 ≤ inp0.unlockingBytecode.size ∧ inp0.unlockingBytecode.size ≤ 10000 ∧
        inp0.unlockingBytecode.extract 8119 8122 = ByteArray.mk #[0x4d, 0x7f, 0x04] ∧
        1523 ≤ inp3.unlockingBytecode.size ∧ inp3.unlockingBytecode.size ≤ 10000 ∧
        inp3.unlockingBytecode.extract 0 3 = ByteArray.mk #[0x4d, 0xf0, 0x05] ∧
        let shared := inp0.unlockingBytecode.extract 8122 9273
        let handoff := inp3.unlockingBytecode.extract 3 1523
        (∀ i < 18, (decodeEF3_24 (shared.extract (144 + 24 * i) (144 + 24 * (i + 1)))).canonical) ∧
        (∀ j < 11, (decodeEF3_24 (shared.extract (576 + 24 * j) (576 + 24 * (j + 1)))).canonical) ∧
        (decodeEF3_24 (shared.extract 912 936)).canonical ∧
        (decodeEF3_24 (shared.extract 864 888)).canonical ∧
        (∀ j < 14, (decodeEF3_24 (handoff.extract (32 + 24 * j) (32 + 24 * (j + 1)))).canonical) ∧
        (∀ j < 45, (decodeEF3_24 (handoff.extract (440 + 24 * j) (440 + 24 * (j + 1)))).canonical) ∧
        (decodeEF3_24 (handoff.extract 392 416)).canonical ∧
        sin = [t0Sib2, aux24Mask, codeBlob1] ∧
        sout = [encodeScriptNum (Int.ofNat 1)]) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, codeBlob1, aux24Mask, t0Sib2, inp0, inp3,
     hValid, hIn0, hIn3, hSz0, hSz0M, hPref0, hSz3, hSz3M, hPref3,
     hzCan, hrZcCan, hetaCan, hbetaCan, hLeafCan, hH440Can, hMu5Can, rfl, rfl⟩
  rcases hValid with ⟨_, hAuxSz, hSibSz, inp0', inp3', hIn0', hIn3', _, _, hMaskEq⟩
  rw [hIn0] at hIn0'; injection hIn0' with h0eq; subst h0eq
  rw [hIn3] at hIn3'; injection hIn3' with h3eq; subst h3eq
  have hlk17 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_17
  have hlk21 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_21
  have hlk33 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_33
  have hlk37 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_37
  have hlk88 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_88
  have hshSz : (inp0.unlockingBytecode.extract 8122 9273).size = 1151 := by rw [ba_size_extract _ 8122 9273 (by omega)]; omega
  have hhoSz : (inp3.unlockingBytecode.extract 3 1523).size = 1520 := by rw [ba_size_extract _ 3 1523 (by omega)]; omega
  have hSlices : ∀ (sh : ByteArray), sh.size = 1151 →
      (∀ i < 18, (decodeEF3_24 (sh.extract (144 + 24 * i) (144 + 24 * (i + 1)))).canonical) →
      (∀ j < 11, (decodeEF3_24 (sh.extract (576 + 24 * j) (576 + 24 * (j + 1)))).canonical) →
      (sh.extract 144 1151).size = 1007 ∧
      (sh.extract 144 1151).extract 0 432 = sh.extract 144 576 ∧
      (sh.extract 144 576).size = 432 ∧
      (sh.extract 576 840).size = 264 ∧
      (sh.extract 912 936).size = 24 ∧
      (sh.extract 864 888).size = 24 ∧
      (∀ i < 18, (decodeEF3_24 ((sh.extract 144 576).extract (24 * i) (24 * (i + 1)))).canonical) ∧
      (∀ j < 11, (decodeEF3_24 ((sh.extract 576 840).extract (24 * j) (24 * (j + 1)))).canonical) ∧
      m2v2DecodeEF3Slice (sh.extract 144 576) 0 18 = m2v2DecodeEF3Slice sh 144 18 ∧
      m2v2DecodeEF3Slice (sh.extract 576 840) 0 11 = m2v2DecodeEF3Slice sh 576 11 := by
    intro sh hsz hzC hrC
    refine ⟨by rw [ba_size_extract _ 144 1151 (by omega)]; omega,
      m2v2_ba_extract_shift sh 144 1007 0 432 (by omega) (by omega) (by omega),
      by rw [ba_size_extract _ 144 576 (by omega)]; omega,
      by rw [ba_size_extract _ 576 840 (by omega)]; omega,
      by rw [ba_size_extract _ 912 936 (by omega)]; omega,
      by rw [ba_size_extract _ 864 888 (by omega)]; omega,
      fun i hi => by rw [m2v2_ba_extract_shift sh 144 432 (24 * i) (24 * (i + 1)) (by omega) (by omega) (by omega)]; exact hzC i hi,
      fun j hj => by rw [m2v2_ba_extract_shift sh 576 264 (24 * j) (24 * (j + 1)) (by omega) (by omega) (by omega)]; exact hrC j hj,
      by unfold m2v2DecodeEF3Slice; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi; simp only [Nat.zero_add]; rw [m2v2_ba_extract_shift sh 144 432 (24 * i) (24 * (i + 1)) (by omega) (by omega) (by omega)],
      by unfold m2v2DecodeEF3Slice; apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj; simp only [Nat.zero_add]; rw [m2v2_ba_extract_shift sh 576 264 (24 * j) (24 * (j + 1)) (by omega) (by omega) (by omega)]⟩
  obtain ⟨hsh144Sz, hZEx, hZSz, hRZcSz, hEtaSz, hBetaSz, hZSubCan, hRZcSubCan, hZListEq, hRZcListEq⟩ :=
    hSlices (inp0.unlockingBytecode.extract 8122 9273) hshSz hzCan hrZcCan
  let shared := inp0.unlockingBytecode.extract 8122 9273
  let handoff := inp3.unlockingBytecode.extract 3 1523
  apply rt_cast_cost (by omega : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+13)+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+6)+(1+(1+(1+(1+((1+5)+(1+(1+(1+(1+((1+5)+(1+((1+10)+(1+((1+43658)+(1+(1+(1+(1+(1+(1+0))))))))))))))))))))))))))))))))))))))))))))) = 43743)
  apply rt_depth hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 0 (by decide))
  apply rt_smallInt 3 hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 1 (by decide))
  apply rt_numEqVerify hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 2 (by decide))
    (fitsNum_small 3 (by decide)) (fitsNum_small 3 (by decide)) rfl
  change t0Sib2.data.size = 23 * 32 at hSibSz
  change aux24Mask.data.size = 24 at hAuxSz
  apply rt_size hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 3 (by decide)); rw [hSibSz]
  apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 4 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_736]
  apply rt_numEqVerify hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 5 (by decide))
    (fitsNum_small 736 (by decide)) (fitsNum_small 736 (by decide)) rfl
  apply rt_drop hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 6 (by decide))
  apply rt_nip hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 7 (by decide))
  apply rt_dup hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 8 (by decide))
  apply rt_size hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 9 (by decide)); rw [hAuxSz]
  apply rt_nip hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 10 (by decide))
  apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 11 (by decide)) (by decide) (by decide); rw [m2v2_enc_24]
  apply rt_numEqVerify hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 12 (by decide))
    (fitsNum_small 24 (by decide)) (fitsNum_small 24 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 13 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn37_READ_HEAD_SHARED hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 14 (by decide))
    hlk37 decode_m2v2FnBody_37 ⟨hcfg, rfl, rfl, rfl, inp0, [aux24Mask], hIn0, hSz0, hSz0M, hPref0, rfl, rfl⟩
  apply rt_dup hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 15 (by decide))
  apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 16 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_144]
  apply rt_split hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 17 (by decide)) (fitsNum_small 144 (by decide)) (by omega)
  apply rt_nip hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 18 (by decide)); rw [hshSz]
  apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 19 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_432]
  apply rt_split hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 20 (by decide)) (fitsNum_small 432 (by decide)) (by omega)
  apply rt_drop hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 21 (by decide)); rw [hZEx]
  apply rt_smallInt 1 hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 22 (by decide))
  apply rt_pick hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 23 (by decide)) (fitsNum_small 1 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 24 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn17_SLICE_576_264 hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 25 (by decide))
    hlk17 decode_m2v2FnBody_17 ⟨hcfg, rfl, rfl, rfl, shared, _, by rw [show shared.size = 1151 from hshSz]; omega, rfl, rfl⟩
  apply rt_smallInt 2 hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 26 (by decide))
  apply rt_pick hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 27 (by decide)) (fitsNum_small 2 (by decide)) rfl
  apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 28 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_912]
  apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 29 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 30 (by decide))
    hlk33 decode_m2v2FnBody_33 ⟨hcfg, rfl, rfl, rfl, 912, shared, _, fitsNum_small 912 (by decide), by rw [show shared.size = 1151 from hshSz]; omega, rfl, rfl⟩
  apply rt_smallInt 3 hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 31 (by decide))
  apply rt_pick hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 32 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 33 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_864]
  apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 34 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 35 (by decide))
    hlk33 decode_m2v2FnBody_33 ⟨hcfg, rfl, rfl, rfl, 864, shared, _, fitsNum_small 864 (by decide), by rw [show shared.size = 1151 from hshSz]; omega, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 36 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn21_READ_IN3_GKR_AUX hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 37 (by decide))
    hlk21 decode_m2v2FnBody_21 ⟨hcfg, rfl, rfl, rfl, inp3, _, hIn3, hSz3, hSz3M, hPref3, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 38 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn88_EVAL_W0_MASK hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c0 39 (by decide))
    hlk88 decode_m2v2FnBody_88 ⟨hcfg, htbl, rfl, rfl, rfl,
      shared.extract 144 576, shared.extract 576 840, shared.extract 912 936, shared.extract 864 888, handoff,
      [shared, aux24Mask], hZSz, hRZcSz, hEtaSz, hBetaSz, hhoSz,
      hZSubCan, hRZcSubCan, hetaCan, hbetaCan, hLeafCan, hH440Can, hMu5Can, rfl, rfl⟩
  rw [hZListEq, hRZcListEq]
  apply rt_nip hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c1 0 (by decide))
  apply rt_eqVerify hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c1 1 (by decide)) hMaskEq
  apply rt_depth hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c1 2 (by decide))
  apply rt_not hcfg hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c1 3 (by decide)) (fitsNum_small 0 (by decide))
  apply rt_verify hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c1 4 (by decide))
    (by rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = 1 from rfl]; exact toBool_one_true)
  apply rt_smallInt 1 hact (by rw [m2v2FnOps_90_size]; decide) (fn90_op_c1 5 (by decide))
  exact runsTo_refl _

end CashVM.WhirM2Blake3V2Cert
