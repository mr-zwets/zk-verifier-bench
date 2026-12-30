import CashVM.MiniVmV3CertW0Part1

/-!
# CashVM.MiniVmV3CertW0Part2

Part 2 of direct zero-`sorry` Lean 4 bytecode certification of shipped `mv3FnBody_85`
(`EVAL_W0`, 810 ops): ops `263..497` (`eq6` expansion + 4 loops computing `sumZc`, `eq0`,
`sumSh`, `dotSh`, `dotZc` for the block-spread Libra mask).

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV3Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec CashVM.MiniVmV2Cert
open CashVM.MiniVmV3Bytes CashVM.MiniVmV3Decode CashVM.MiniVmV3Spec

/-! ## Section 1: Shared `eq6` / Tensor / Horner Helpers -/

theorem mv3_w0_unpack17_canon (w : Int) : (unpack17 w).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem mv3_w0_packedBound_zero : PackedBound 1 0 :=
  ⟨0, 0, 0, by decide, by decide, by decide, rfl⟩

private theorem mv3_w0_unpack17_zero : unpack17 0 = EF3.zero := by
  unfold unpack17 EF3.zero; decide

private theorem mv3_w0_int_sub {a b : Nat} (h : b ≤ a) : (↑(a - b) : Int) = ↑a - ↑b := by
  omega

private theorem mv3_w0_pack_sub_add (a0 a1 a2 b0 b1 b2 : Nat)
    (hb0 : b0 < PNat) (hb1 : b1 < PNat) (hb2 : b2 < PNat) :
    Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) -
      Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) + P_PACKED =
    Int.ofNat ((a0 + PNat - b0) + 256 ^ 17 * ((a1 + PNat - b1) + 256 ^ 17 * (a2 + PNat - b2))) := by
  have hP : P_PACKED = Int.ofNat (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) := by decide
  rw [hP]
  have hnat : ∀ (B : Nat),
      ((a0 + PNat - b0) + B * ((a1 + PNat - b1) + B * (a2 + PNat - b2))) +
        (b0 + B * (b1 + B * b2)) =
      (a0 + B * (a1 + B * a2)) + (PNat + B * (PNat + B * PNat)) := fun B => by
    simp only [Nat.mul_add, Nat.add_mul]
    have h1 : B * (a1 + PNat - b1) + B * b1 = B * a1 + B * PNat := by
      rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
    have h2 : B * (B * (a2 + PNat - b2)) + B * (B * b2) = B * (B * a2) + B * (B * PNat) := by
      rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]; congr 2; omega
    omega
  have hcast := congrArg Int.ofNat (hnat (256 ^ 17))
  simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hcast ⊢
  omega

private theorem mv3_w0_pack_sub_add_ef (a0 a1 a2 : Nat) (b : EF3) (hb : b.canonical) :
    Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) - pack17 b + P_PACKED =
    Int.ofNat ((a0 + PNat - b.c0.toNat) + 256 ^ 17 * ((a1 + PNat - b.c1.toNat) + 256 ^ 17 * (a2 + PNat - b.c2.toNat))) := by
  have hpk : pack17 b = Int.ofNat (b.c0.toNat + 256 ^ 17 * (b.c1.toNat + 256 ^ 17 * b.c2.toNat)) := by
    unfold pack17
    have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
    rw [hB1, hB2]
    have h0 := ofNat_toNat_eq hb.1.1; have h1 := ofNat_toNat_eq hb.2.1.1; have h2 := ofNat_toNat_eq hb.2.2.1
    conv => lhs; rw [← h0, ← h1, ← h2]
    change Int.ofNat (b.c0.toNat + b.c1.toNat * 256 ^ 17 + b.c2.toNat * (256 ^ 17 * 256 ^ 17)) = _
    congr 1; rw [Nat.mul_add, Nat.mul_comm (256 ^ 17) b.c1.toNat, Nat.add_assoc]; congr 1; congr 1
    rw [Nat.mul_comm b.c2.toNat (256 ^ 17 * 256 ^ 17), Nat.mul_assoc]
  rw [hpk]
  exact mv3_w0_pack_sub_add a0 a1 a2 _ _ _ (fpCanon_toNat_lt hb.1) (fpCanon_toNat_lt hb.2.1) (fpCanon_toNat_lt hb.2.2)

private theorem mv3_w0_foldl_ef3_add_rev {α : Type} (f : α → EF3) (hf : ∀ x, (f x).canonical) :
    ∀ (l : List α),
      l.reverse.foldl (fun acc x => EF3.add acc (f x)) EF3.zero =
      l.foldl (fun acc x => EF3.add acc (f x)) EF3.zero := by
  have hshift : ∀ (l : List α) (a : EF3), a.canonical →
      l.foldl (fun acc x => EF3.add acc (f x)) a = EF3.add a (l.foldl (fun acc x => EF3.add acc (f x)) EF3.zero) := by
    intro l; induction l with
    | nil => intro a ha; simp only [List.foldl_nil]; rw [mv3_w0_ef3_add_comm, mv3_w0_ef3_zero_add a ha]
    | cons h t ih =>
      intro a ha
      simp only [List.foldl_cons]
      rw [ih (EF3.add a (f h)) (mv2_ef3_add_canon _ _), ih (EF3.add EF3.zero (f h)) (mv2_ef3_add_canon _ _)]
      rw [mv3_w0_ef3_zero_add _ (hf h), mv3_w0_ef3_add_assoc]
  intro l; induction l with
  | nil => rfl
  | cons h t ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih, mv3_w0_ef3_zero_add _ (hf h), hshift t (f h) (hf h), mv3_w0_ef3_add_comm]

theorem mv3_w0_expandEqSpec_eq6 (rs : List EF3) (hlen : rs.length = 6)
    (hcan : ∀ r ∈ rs, r.canonical) :
    (expandEqSpec rs).length = 64 ∧
    (∀ w ∈ expandEqSpec rs, PackedBound (7 * PNat) w) ∧
    (expandEqSpec rs).map unpack17 = eqTensorEF3 rs := by
  have ⟨hl, hb⟩ := mv2_expandEqSpec_props rs (by omega) hcan
  rw [hlen] at hl hb
  refine ⟨hl, hb, ?_⟩
  have hstep : ∀ (r : EF3) (hr : r.canonical) (M : Nat) (hM : M ≤ 42 * PNat) (ws acc : List Int),
      (∀ w ∈ ws, PackedBound M w) → (∀ w ∈ acc, PackedBound (M + PNat) w) →
      (expandEqStep r ws acc).map unpack17 =
        acc.reverse.map unpack17 ++ eqTensorStepEF3 r (ws.map unpack17) := by
    intro r hr M hM ws
    induction ws with
    | nil => intro acc _ _; simp [expandEqStep, eqTensorStepEF3]
    | cons w tl ih =>
      intro acc hws hacc
      have hwB := hws w (List.Mem.head _)
      have hprodC := mv2_ef3_mul_canon r (unpack17 w)
      have hprodB : PackedBound PNat (pack17 (EF3.mul r (unpack17 w))) := pack17_packedBound _ hprodC
      have hcompB : PackedBound (M + PNat) (w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED) := by
        obtain ⟨a0, a1, a2, ha0, ha1, ha2, hwe⟩ := hwB
        have hp0 := fpCanon_toNat_lt hprodC.1; have hp1 := fpCanon_toNat_lt hprodC.2.1; have hp2 := fpCanon_toNat_lt hprodC.2.2
        refine ⟨a0 + PNat - (EF3.mul r (unpack17 w)).c0.toNat, a1 + PNat - (EF3.mul r (unpack17 w)).c1.toNat, a2 + PNat - (EF3.mul r (unpack17 w)).c2.toNat, by omega, by omega, by omega, ?_⟩
        have h := mv3_w0_pack_sub_add_ef a0 a1 a2 _ hprodC; rwa [← hwe] at h
      have hacc' : ∀ u ∈ (w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED) :: pack17 (EF3.mul r (unpack17 w)) :: acc, PackedBound (M + PNat) u := by
        intro u hu; simp only [List.mem_cons] at hu
        rcases hu with rfl | rfl | hrest
        · exact hcompB
        · exact packedBound_mono (by omega) hprodB
        · exact hacc u hrest
      simp only [expandEqStep]
      rw [ih _ (fun u hu => hws u (List.Mem.tail _ hu)) hacc']
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, eqTensorStepEF3]
      congr 1; congr 1
      · exact unpack17_pack17 _ hprodC
      · congr 1
        obtain ⟨a0, a1, a2, ha0, ha1, ha2, hwe⟩ := hwB
        have hM42 : M + PNat < 256 ^ 17 := by
          have : 43 * PNat < 256 ^ 17 := by decide
          omega
        have hltM : M < 256 ^ 17 := by omega
        have hp0 := fpCanon_toNat_lt hprodC.1; have hp1 := fpCanon_toNat_lt hprodC.2.1; have hp2 := fpCanon_toNat_lt hprodC.2.2
        have huw : unpack17 w = ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ := by
          rw [hwe]; exact unpack17_of_packed (by omega) (by omega) (by omega)
        have hce : w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED =
            Int.ofNat ((a0 + PNat - (EF3.mul r (unpack17 w)).c0.toNat) + 256 ^ 17 * ((a1 + PNat - (EF3.mul r (unpack17 w)).c1.toNat) + 256 ^ 17 * (a2 + PNat - (EF3.mul r (unpack17 w)).c2.toNat))) := by
          have h := mv3_w0_pack_sub_add_ef a0 a1 a2 _ hprodC; rwa [← hwe] at h
        have hsub : ∀ (a : Nat) (b : Int), FpCanon b → Int.ofNat (a + PNat - b.toNat) % P = (Int.ofNat a % P - b + P) % P := fun a b hb => by
          have hbt := fpCanon_toNat_lt hb; have hbe := ofNat_toNat_eq hb.1; have hP : (P : Int) = Int.ofNat PNat := rfl
          have heq : Int.ofNat (a + PNat - b.toNat) = Int.ofNat a - b + P := by
            simp only [Int.ofNat_eq_natCast] at hbe hP ⊢; rw [mv3_w0_int_sub (by omega), Int.natCast_add]; omega
          rw [heq]; simp only [Int.add_emod, Int.sub_emod, Int.emod_emod]
        rw [hce, unpack17_of_packed (by omega) (by omega) (by omega)]
        unfold EF3.sub fSub
        rw [hsub a0 _ hprodC.1, hsub a1 _ hprodC.2.1, hsub a2 _ hprodC.2.2, huw]
  have hrounds : ∀ (l : List EF3) (M : Nat) (ws : List Int),
      (∀ r ∈ l, r.canonical) → M + l.length * PNat ≤ 42 * PNat → (∀ w ∈ ws, PackedBound M w) →
      (expandEqRounds l ws).map unpack17 = eqTensorRoundsEF3 l (ws.map unpack17) := by
    intro l; induction l with
    | nil => intro _ _ _ _ _; rfl
    | cons r tl ih =>
      intro M ws hl hM hws
      have hr := hl r (List.Mem.head _)
      simp only [expandEqRounds, eqTensorRoundsEF3]
      have hMle : M ≤ 42 * PNat := by omega
      have hst := hstep r hr M hMle ws [] hws (fun _ h => by cases h)
      simp only [List.reverse_nil, List.map_nil, List.nil_append] at hst
      have hws' : ∀ u ∈ expandEqStep r ws [], PackedBound (M + PNat) u := by
        have hgen : ∀ (xs acc : List Int), (∀ w ∈ xs, PackedBound M w) → (∀ w ∈ acc, PackedBound (M + PNat) w) →
            ∀ u ∈ expandEqStep r xs acc, PackedBound (M + PNat) u := by
          intro xs; induction xs with
          | nil => intro acc _ hacc u hu; exact hacc u (List.mem_reverse.mp hu)
          | cons w xs' ihx =>
            intro acc hxs hacc
            have hwB := hxs w (List.Mem.head _)
            have hprodC := mv2_ef3_mul_canon r (unpack17 w)
            have hprodB : PackedBound PNat (pack17 (EF3.mul r (unpack17 w))) := pack17_packedBound _ hprodC
            have hcompB : PackedBound (M + PNat) (w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED) := by
              obtain ⟨a0, a1, a2, ha0, ha1, ha2, hwe⟩ := hwB
              have hp0 := fpCanon_toNat_lt hprodC.1; have hp1 := fpCanon_toNat_lt hprodC.2.1; have hp2 := fpCanon_toNat_lt hprodC.2.2
              refine ⟨a0 + PNat - (EF3.mul r (unpack17 w)).c0.toNat,
                      a1 + PNat - (EF3.mul r (unpack17 w)).c1.toNat,
                      a2 + PNat - (EF3.mul r (unpack17 w)).c2.toNat, by omega, by omega, by omega, ?_⟩
              have h := mv3_w0_pack_sub_add_ef a0 a1 a2 _ hprodC; rwa [← hwe] at h
            apply ihx _ (fun u hu => hxs u (List.Mem.tail _ hu))
            intro u hu; simp only [List.mem_cons] at hu
            rcases hu with rfl | rfl | hrest
            · exact hcompB
            · exact packedBound_mono (by omega) hprodB
            · exact hacc u hrest
        exact hgen ws [] hws (fun _ h => by cases h)
      have hMnext : M + PNat + tl.length * PNat ≤ 42 * PNat := by
        simp only [List.length_cons] at hM
        rw [Nat.add_mul, Nat.one_mul] at hM; omega
      rw [ih (M + PNat) _ (fun u hu => hl u (List.Mem.tail _ hu)) hMnext hws', hst]
  cases hrev : rs.reverse with
  | nil => have h0 := congrArg List.length hrev; simp only [List.length_reverse, List.length_nil] at h0; omega
  | cons rLast rPrev =>
    have hLastC : rLast.canonical := hcan rLast (List.mem_reverse.mp (by rw [hrev]; exact List.Mem.head _))
    have hPrevC : ∀ r ∈ rPrev, r.canonical := fun r hr =>
      hcan r (List.mem_reverse.mp (by rw [hrev]; exact List.Mem.tail _ hr))
    have hPrevLen : rPrev.length = 5 := by
      have h0 := congrArg List.length hrev; simp only [List.length_reverse, List.length_cons] at h0; omega
    unfold expandEqSpec eqTensorEF3; rw [hrev]
    have hom := mv3_w0_pPk_oneMinus rLast hLastC
    have hinitB : ∀ w ∈ [pack17 rLast, P_PACKED + 1 - pack17 rLast], PackedBound (2 * PNat) w := by
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact packedBound_mono (by omega) (pack17_packedBound _ hLastC)
      · exact hom.1
    rw [hrounds rPrev (2 * PNat) _ hPrevC (by rw [hPrevLen]; omega) hinitB]
    congr 1; simp only [List.map_cons, List.map_nil]
    congr 1
    · exact unpack17_pack17 _ hLastC
    · congr 1; exact hom.2

theorem mv3_w0_eq6_getD_canon (rs : List EF3) (hcan : ∀ r ∈ rs, r.canonical) :
    ∀ i, ((eqTensorEF3 rs).getD i EF3.zero).canonical := by
  have hstepC : ∀ (r : EF3) (xs : List EF3), (∀ x ∈ xs, x.canonical) → ∀ x ∈ eqTensorStepEF3 r xs, x.canonical := by
    intro r xs; induction xs with
    | nil => intro _ _ hx; cases hx
    | cons a tl ih =>
      intro hxs x hx; simp only [eqTensorStepEF3, List.mem_cons] at hx
      rcases hx with rfl | rfl | hrest
      · exact mv2_ef3_mul_canon _ _
      · exact mv2_ef3_sub_canon _ _
      · exact ih (fun u hu => hxs u (List.Mem.tail _ hu)) x hrest
  have hroundsC : ∀ (l : List EF3) (ws : List EF3), (∀ w ∈ ws, w.canonical) → ∀ x ∈ eqTensorRoundsEF3 l ws, x.canonical := by
    intro l; induction l with
    | nil => intro _ hw x hx; exact hw x hx
    | cons r tl ih => intro ws hw; exact ih _ (hstepC r ws hw)
  have hall : ∀ x ∈ eqTensorEF3 rs, x.canonical := by
    unfold eqTensorEF3
    cases hrev : rs.reverse with
    | nil => intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact mv3_w0_ef3_one_canon
    | cons rLast rPrev =>
      have hLastC : rLast.canonical := hcan rLast (List.mem_reverse.mp (by rw [hrev]; exact List.Mem.head _))
      apply hroundsC rPrev
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hLastC
      · exact mv2_ef3_sub_canon _ _
  intro i; rw [List.getD_eq_getElem?_getD]
  cases hget : (eqTensorEF3 rs)[i]? with
  | none => exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  | some w => exact hall w (List.mem_of_getElem? hget)

private theorem mv3_w0_ws_getD_bound (ws : List Int) (M : Nat) (hbd : ∀ w ∈ ws, PackedBound M w)
    (i : Nat) (hi : i < ws.length) : PackedBound M (ws.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hbd _ (List.getElem_mem hi)

private theorem mv3_w0_ws_getD_unpack (ws : List Int) (eq6 : List EF3) (hmap : ws.map unpack17 = eq6)
    (i : Nat) (hi : i < ws.length) : unpack17 (ws.getD i 0) = eq6.getD i EF3.zero := by
  rw [← hmap, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl

private theorem mv3_w0_ws_drop_getElem? (ws : List Int) (d k : Nat) (hi : d + k < ws.length) :
    ((ws.drop d).map encodeScriptNum)[k]? = some (encodeScriptNum (ws.getD (d + k) 0)) := by
  rw [List.getElem?_map, List.getElem?_drop, List.getElem?_eq_getElem hi,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem mv3_w0_ws_drop_eq_cons (ws : List Int) (i : Nat) (hi : i < ws.length) :
    ws.drop i = ws.getD i 0 :: ws.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem mv3_w0_dotZc_hornerStep {ops ip cs a wCur wNext M rest alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (_htbl : HasMiniVmV3Table fn) (hact : executionIsActive ctrl = true)
    (hlk53 : fnLookup fn (encodeScriptNum (Int.ofNat 10)) = some mv3FnBody_53)
    (h0 : ip < ops.size) (hop0 : ops[ip]'h0 = .opSmallInt 3)
    (h1 : ip + 1 < ops.size) (hop1 : ops[ip + 1]'h1 = .opPick)
    (h2 : ip + 2 < ops.size) (hop2 : ops[ip + 2]'h2 = .opSmallInt 3)
    (h3 : ip + 3 < ops.size) (hop3 : ops[ip + 3]'h3 = .opPick)
    (h4 : ip + 4 < ops.size) (hop4 : ops[ip + 4]'h4 = .opSmallInt 3)
    (h5 : ip + 5 < ops.size) (hop5 : ops[ip + 5]'h5 = .opPick)
    (h6 : ip + 6 < ops.size) (hop6 : ops[ip + 6]'h6 = .opSmallInt 3)
    (h7 : ip + 7 < ops.size) (hop7 : ops[ip + 7]'h7 = .opRoll)
    (h8 : ip + 8 < ops.size) (hop8 : ops[ip + 8]'h8 = .opSmallInt 10)
    (h9 : ip + 9 < ops.size) (hop9 : ops[ip + 9]'h9 = .opInvoke)
    (h10 : ip + 10 < ops.size) (hop10 : ops[ip + 10]'h10 = .opSmallInt 4)
    (h11 : ip + 11 < ops.size) (hop11 : ops[ip + 11]'h11 = .opRoll)
    (h12 : ip + 12 < ops.size) (hop12 : ops[ip + 12]'h12 = .opAdd)
    (ha : a.canonical) (hM : M ≤ 128 * 256 ^ 16)
    (hwCur : PackedBound M wCur) (hwNext : PackedBound (7 * PNat) wNext)
    (hnext : RunsTo c
      { ops := ops, ip := ip + 13, codeSep := cs,
        stack := encodeScriptNum (mulCol17Pk (colsk a) (unpack17 wCur) + wNext) ::
                 encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (40 + c)
      { ops := ops, ip := ip, codeSep := cs,
        stack := encodeScriptNum wCur ::
                 encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 ::
                 encodeScriptNum wNext :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, hwEq⟩ := hwCur
  have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hu : unpack17 wCur = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
    rw [hwEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
  have hpBd : PackedBound (3 * PNat * PNat) (mulCol17Pk (colsk a) (unpack17 wCur)) :=
    mv2_mulCol17Pk_packedBound a (unpack17 wCur) ha (mv3_w0_unpack17_canon wCur)
  have hsum := mv3_w0_packedBound_add_unp hpBd hwNext (by decide)
  have hf3 := fitsNum_small 3 (by decide); have hf4 := fitsNum_small 4 (by decide)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 27 + (1 + (1 + (1 + c))))))))))))) (by omega)
  apply rt_smallInt 3 hact h0 hop0; apply rt_pick hcfg hact h1 hop1 hf3 rfl
  apply rt_smallInt 3 hact h2 hop2; apply rt_pick hcfg hact h3 hop3 hf3 rfl
  apply rt_smallInt 3 hact h4 hop4; apply rt_pick hcfg hact h5 hop5 hf3 rfl
  apply rt_smallInt 3 hact h6 hop6; apply rt_roll hcfg hact h7 hop7 hf3 rfl
  apply rt_smallInt 10 hact h8 hop8
  apply rt_invoke cert_mv3_fn53_MUL_COL17_PK hact h9 hop9 hlk53 decode_mv3FnBody_53
    ⟨hcfg, rfl, rfl, rfl, a, x0, x1, x2, _, ha, by omega, by omega, by omega, by rw [← hwEq], rfl⟩
  rw [← hu]
  apply rt_smallInt 4 hact h10 hop10; apply rt_roll hcfg hact h11 hop11 hf4 rfl
  apply rt_add hcfg hact h12 hop12 (packedBound_fitsNum (by decide) hpBd)
    (packedBound_fitsNum (by decide) hwNext) (packedBound_fitsNum (by decide) hsum.1)
  exact hnext

/-! ## Section 2: `mv3Fn85_phase3a`, `loop1_sumSh`, `loop2_copy14` (`ip = 263..330`) -/

theorem mv3Fn85_phase3a (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (wit et bt gm rp r z : ByteArray) (rest altOut : List ByteArray)
    (hzSz : z.size = 312)
    (hzC : ∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical) :
    let getZ i := (decodeEF3List z 13).getD i EF3.zero
    let rs := [getZ 6, getZ 7, getZ 8, getZ 9, getZ 10, getZ 11]
    let ws := expandEqSpec rs
    let eq6 := eqTensorEF3 rs
    let e j := eq6.getD (63 - j) EF3.zero
    let sumZc := EF3.oneMinus (EF3.add ([57, 58, 59, 60, 61, 62, 63].foldl (fun acc j => EF3.add acc (e j)) EF3.zero) (e 0))
    let eq0 := e 0
    RunsTo 5619
      { ops := mv3FnOps_85, ip := 263, codeSep := cs, stack := wit :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 299, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 55) :: encodeScriptNum (ws.getD 62 0) ::
                 ((ws.drop 7).map encodeScriptNum ++ wit :: et :: bt :: gm :: rp :: r :: z :: rest),
        altStack := encodeEF3_24 eq0 :: encodeEF3_24 sumZc :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk4  := mv3_w0_lk_small htbl 4 0x04 mv3FnBody_43 (mv3_w0_enc_small 4 (by decide) (by decide)) mv3FnLookup_43
  have hlk15 := mv3_w0_lk_small htbl 15 0x0f mv3FnBody_66 (mv3_w0_enc_small 15 (by decide) (by decide)) mv3FnLookup_66
  have hlk57 := mv3FnLookup_of_hasTable htbl mv3FnLookup_57
  let frame7 := wit :: et :: bt :: gm :: rp :: r :: z :: rest
  let getZ i := (decodeEF3List z 13).getD i EF3.zero
  let rs := [getZ 6, getZ 7, getZ 8, getZ 9, getZ 10, getZ 11]
  have hrsC : ∀ x ∈ rs, x.canonical := by
    intro x hx; simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only [getZ] <;> rw [mv3_w0_decodeEF3List_getD z 13 _ (by decide)] <;> exact hzC _ (by decide)
  have ⟨hwsLen0, hwsBd, hwsMap⟩ := mv3_w0_expandEqSpec_eq6 rs rfl hrsC
  let ws := expandEqSpec rs; let eq6 := eqTensorEF3 rs
  have hwsLen : ws.length = 64 := hwsLen0
  have hzTailSz : (z.extract 144 312).size = 168 := by rw [ba_size_extract z 144 312 (by omega), hzSz]; decide
  have hzMidEq : (z.extract 144 312).extract 0 144 = z.extract 144 288 := by
    simpa only [Nat.add_zero] using ba_extract_extract z 144 312 0 144 (by decide) (by omega)
  have hzMidSz : (z.extract 144 288).size = 144 := by rw [ba_size_extract z 144 288 (by omega), hzSz]; decide
  have hzMidSub : ∀ i < 6, (z.extract 144 288).extract (24 * i) (24 * (i + 1)) = z.extract (24 * (6 + i)) (24 * (6 + i + 1)) := fun i hi => by
    have h := ba_extract_extract z 144 288 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 144 + 24 * i = 24 * (6 + i) by omega, show 24 * (6 + i) + 24 = 24 * (6 + i + 1) by omega] at h; exact h
  have hzMidC : ∀ i < 6, (decodeEF3_24 ((z.extract 144 288).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    rw [hzMidSub i hi]; exact hzC (6 + i) (by omega)
  have hdecMid : decodeEF3List (z.extract 144 288) 6 = rs := by
    simp only [decodeEF3List, rs, List.nil_append, List.cons_append]
    rw [hzMidSub 0 (by decide), hzMidSub 1 (by decide), hzMidSub 2 (by decide), hzMidSub 3 (by decide), hzMidSub 4 (by decide), hzMidSub 5 (by decide)]
    dsimp only [getZ]; rw [mv3_w0_decodeEF3List_getD z 13 6 (by decide), mv3_w0_decodeEF3List_getD z 13 7 (by decide),
      mv3_w0_decodeEF3List_getD z 13 8 (by decide), mv3_w0_decodeEF3List_getD z 13 9 (by decide),
      mv3_w0_decodeEF3List_getD z 13 10 (by decide), mv3_w0_decodeEF3List_getD z 13 11 (by decide)]
  have hwsSplit : ws = ws.getD 0 0 :: ws.getD 1 0 :: ws.getD 2 0 :: ws.getD 3 0 :: ws.getD 4 0 :: ws.getD 5 0 :: ws.getD 6 0 :: ws.drop 7 := by
    have h0 := mv3_w0_ws_drop_eq_cons ws 0 (by omega); have h1 := mv3_w0_ws_drop_eq_cons ws 1 (by omega)
    have h2 := mv3_w0_ws_drop_eq_cons ws 2 (by omega); have h3 := mv3_w0_ws_drop_eq_cons ws 3 (by omega)
    have h4 := mv3_w0_ws_drop_eq_cons ws 4 (by omega); have h5 := mv3_w0_ws_drop_eq_cons ws 5 (by omega)
    have h6 := mv3_w0_ws_drop_eq_cons ws 6 (by omega)
    simp only [List.drop_zero, Nat.zero_add, Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6
    exact h0.trans (congrArg _ (h1.trans (congrArg _ (h2.trans (congrArg _ (h3.trans (congrArg _ (h4.trans (congrArg _ (h5.trans (congrArg _ h6)))))))))))
  have hb : ∀ i < 64, PackedBound (7 * PNat) (ws.getD i 0) := fun i hi => mv3_w0_ws_getD_bound ws _ hwsBd i (by omega)
  have hu : ∀ i < 64, unpack17 (ws.getD i 0) = eq6.getD i EF3.zero := fun i hi => mv3_w0_ws_getD_unpack ws eq6 hwsMap i (by omega)
  have hfit7 : ∀ i < 64, FitsNum (ws.getD i 0) := fun i hi => packedBound_fitsNum (by decide) (hb i hi)
  have ha1 := mv3_w0_packedBound_add_unp (hb 1 (by decide)) (hb 0 (by decide)) (by decide)
  have ha2 := mv3_w0_packedBound_add_unp (hb 2 (by decide)) ha1.1 (by decide)
  have ha3 := mv3_w0_packedBound_add_unp (hb 3 (by decide)) ha2.1 (by decide)
  have ha4 := mv3_w0_packedBound_add_unp (hb 4 (by decide)) ha3.1 (by decide)
  have ha5 := mv3_w0_packedBound_add_unp (hb 5 (by decide)) ha4.1 (by decide)
  have ha6 := mv3_w0_packedBound_add_unp (hb 6 (by decide)) ha5.1 (by decide)
  have ha7 := mv3_w0_packedBound_add_unp ha6.1 (hb 63 (by decide)) (by decide)
  let s1 := ws.getD 1 0 + ws.getD 0 0; let s2 := ws.getD 2 0 + s1; let s3 := ws.getD 3 0 + s2
  let s4 := ws.getD 4 0 + s3; let s5 := ws.getD 5 0 + s4; let s6 := ws.getD 6 0 + s5; let s7 := s6 + ws.getD 63 0
  have hunpS7 : unpack17 s7 = EF3.add ([57, 58, 59, 60, 61, 62, 63].foldl (fun acc j => EF3.add acc (eq6.getD (63 - j) EF3.zero)) EF3.zero) (eq6.getD 63 EF3.zero) := by
    have hc0 := mv3_w0_eq6_getD_canon rs hrsC 0
    rw [← mv3_w0_foldl_ef3_add_rev (fun j => eq6.getD (63 - j) EF3.zero) (fun _ => mv3_w0_eq6_getD_canon rs hrsC _)]
    dsimp only [s7, s6, s5, s4, s3, s2, s1]
    rw [ha7.2, ha6.2, ha5.2, ha4.2, ha3.2, ha2.2, ha1.2,
        hu 0 (by decide), hu 1 (by decide), hu 2 (by decide), hu 3 (by decide),
        hu 4 (by decide), hu 5 (by decide), hu 6 (by decide), hu 63 (by decide)]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil]
    rw [mv3_w0_ef3_zero_add _ hc0]
    apply congrArg (fun x => EF3.add x (eq6.getD 63 EF3.zero))
    rw [mv3_w0_ef3_add_comm (eq6.getD 1 EF3.zero), mv3_w0_ef3_add_comm (eq6.getD 2 EF3.zero),
        mv3_w0_ef3_add_comm (eq6.getD 3 EF3.zero), mv3_w0_ef3_add_comm (eq6.getD 4 EF3.zero),
        mv3_w0_ef3_add_comm (eq6.getD 5 EF3.zero), mv3_w0_ef3_add_comm (eq6.getD 6 EF3.zero)]
  have hpick63 : (encodeScriptNum s6 :: ((ws.drop 7).map encodeScriptNum ++ frame7))[57]? = some (encodeScriptNum (ws.getD 63 0)) := by
    rw [List.getElem?_cons_succ, List.getElem?_append_left (by simp [hwsLen])]; exact mv3_w0_ws_drop_getElem? ws 7 56 (by omega)
  have hpick63b : ((ws.drop 7).map encodeScriptNum ++ frame7)[56]? = some (encodeScriptNum (ws.getD 63 0)) := by
    rw [List.getElem?_append_left (by simp [hwsLen])]; exact mv3_w0_ws_drop_getElem? ws 7 56 (by omega)
  have hpick62 : ((ws.drop 7).map encodeScriptNum ++ frame7)[55]? = some (encodeScriptNum (ws.getD 62 0)) := by
    rw [List.getElem?_append_left (by simp [hwsLen])]; exact mv3_w0_ws_drop_getElem? ws 7 55 (by omega)
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+5476+(1+(1+(1+(1+(1+(1+(1+(1+(1+(21+(1+(1+29+(1+(1+20+(1+(1+(1+(21+(1+(1+20+(1+(1+(1+(1+0)))))))))))))))))))))))))))))))))) (by decide)
  apply rt_smallInt 6 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 23 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 24 (by decide)) (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 2) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 25 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_144]
  apply rt_split hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 26 (by decide)) (fitsNum_small 144 (by decide)) (by omega); rw [hzSz]
  apply rt_nip hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 27 (by decide))
  apply rt_push (.direct 2) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 28 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_144]
  apply rt_split hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 29 (by decide)) (fitsNum_small 144 (by decide)) (by rw [hzTailSz]; decide)
  apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 30 (by decide)); rw [hzMidEq]
  apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 31 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn57_EXPAND_EQ hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 32 (by decide)) hlk57 decode_mv3FnBody_57
    ⟨hcfg, htbl, rfl, rfl, 6, z.extract 144 288, frame7, by decide, by decide, hzMidSz, hzMidC, rfl, rfl, rfl⟩
  rw [hdecMid]
  change RunsTo _ { ops := mv3FnOps_85, ip := 273, codeSep := cs, stack := ws.map encodeScriptNum ++ frame7, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
  rw [hwsSplit]; simp only [List.map_cons, List.cons_append]
  apply rt_add hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 33 (by decide)) (hfit7 1 (by decide)) (hfit7 0 (by decide)) (packedBound_fitsNum (by decide) ha1.1)
  apply rt_add hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 34 (by decide)) (hfit7 2 (by decide)) (packedBound_fitsNum (by decide) ha1.1) (packedBound_fitsNum (by decide) ha2.1)
  apply rt_add hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 35 (by decide)) (hfit7 3 (by decide)) (packedBound_fitsNum (by decide) ha2.1) (packedBound_fitsNum (by decide) ha3.1)
  apply rt_add hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 36 (by decide)) (hfit7 4 (by decide)) (packedBound_fitsNum (by decide) ha3.1) (packedBound_fitsNum (by decide) ha4.1)
  apply rt_add hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 37 (by decide)) (hfit7 5 (by decide)) (packedBound_fitsNum (by decide) ha4.1) (packedBound_fitsNum (by decide) ha5.1)
  apply rt_add hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 38 (by decide)) (hfit7 6 (by decide)) (packedBound_fitsNum (by decide) ha5.1) (packedBound_fitsNum (by decide) ha6.1)
  apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 39 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_57]
  apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 0 (by decide)) (fitsNum_small 57 (by decide)) hpick63
  apply rt_add hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 1 (by decide)) (packedBound_fitsNum (by decide) ha6.1) (hfit7 63 (by decide)) (packedBound_fitsNum (by decide) ha7.1)
  apply mv3_w0_unpkSk_bound hcfg htbl hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 2 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 3 (by decide)) (by decide) ha7.1
  rw [hunpS7]
  apply rt_smallInt 15 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 4 (by decide))
  apply rt_invoke cert_mv3_fn66_ONE_M hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 5 (by decide)) hlk15 decode_mv3FnBody_66
    ⟨hcfg, htbl, rfl, rfl, rfl, _, _, mv2_ef3_add_canon _ _, rfl, rfl⟩
  apply rt_smallInt 4 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 6 (by decide))
  apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 7 (by decide)) hlk4 decode_mv3FnBody_43
    ⟨hcfg, rfl, rfl, rfl, _, _, mv2_ef3_sub_canon _ _, rfl, rfl⟩
  apply rt_toAlt hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 8 (by decide))
  apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 9 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_56]
  apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 10 (by decide)) (fitsNum_small 56 (by decide)) hpick63b
  apply mv3_w0_unpkSk_bound hcfg htbl hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 11 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 12 (by decide)) (by decide) (hb 63 (by decide))
  rw [hu 63 (by decide)]
  apply rt_smallInt 4 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 13 (by decide))
  apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 14 (by decide)) hlk4 decode_mv3FnBody_43
    ⟨hcfg, rfl, rfl, rfl, _, _, mv3_w0_eq6_getD_canon rs hrsC 63, rfl, rfl⟩
  apply rt_toAlt hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 15 (by decide))
  apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 16 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_55]
  apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 17 (by decide)) (fitsNum_small 55 (by decide)) hpick62
  apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 18 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_55]
  exact runsTo_refl _

private def mv3W0SumShRem (eq6 : List EF3) : Nat → EF3 → EF3
  | 0, acc => acc
  | k + 1, acc => mv3W0SumShRem eq6 k (EF3.add acc (eq6.getD (49 + k) EF3.zero))

private theorem mv3W0SumShRem_13 (eq6 : List EF3) (hcan : ∀ i, (eq6.getD i EF3.zero).canonical) :
    mv3W0SumShRem eq6 13 (eq6.getD 62 EF3.zero) =
      (List.range 14).foldl (fun acc i => EF3.add acc (eq6.getD (63 - (i + 1)) EF3.zero)) EF3.zero := by
  simp only [mv3W0SumShRem, List.range_succ, List.range_zero, List.nil_append, List.append_assoc, List.cons_append, List.foldl_cons, List.foldl_nil]
  rw [mv3_w0_ef3_zero_add _ (hcan 62)]

theorem mv3Fn85_loop1_sumSh (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (ws : List Int) (eq6 : List EF3)
    (tailStk alt : List ByteArray)
    (hwsLen : ws.length = 64) (hwsBd : ∀ w ∈ ws, PackedBound (7 * PNat) w)
    (hwsMap : ws.map unpack17 = eq6) (hcanEq : ∀ i, (eq6.getD i EF3.zero).canonical) :
    let sumSh := (List.range 14).foldl (fun acc i => EF3.add acc (eq6.getD (63 - (i + 1)) EF3.zero)) EF3.zero
    RunsTo 189
      { ops := mv3FnOps_85, ip := 299, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 55) :: encodeScriptNum (ws.getD 62 0) :: ((ws.drop 7).map encodeScriptNum ++ tailStk),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 317, codeSep := cs,
        stack := (ws.drop 7).map encodeScriptNum ++ tailStk,
        altStack := encodeEF3_24 sumSh :: alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk4 := mv3_w0_lk_small htbl 4 0x04 mv3FnBody_43 (mv3_w0_enc_small 4 (by decide) (by decide)) mv3FnLookup_43
  have hact1 : executionIsActive (.loop 299 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hLoop : ∀ (k : Nat) (acc : Int),
      1 ≤ k → k ≤ 13 → PackedBound (7 * (14 - k) * PNat) acc →
      ∃ accFin : Int, PackedBound (98 * PNat) accFin ∧ unpack17 accFin = mv3W0SumShRem eq6 k (unpack17 acc) ∧
        RunsTo (11 * k)
          { ops := mv3FnOps_85, ip := 300, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat (42 + k)) :: encodeScriptNum acc :: ((ws.drop 7).map encodeScriptNum ++ tailStk),
            altStack := alt, controlStack := .loop 299 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_85, ip := 311, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat 42) :: encodeScriptNum accFin :: ((ws.drop 7).map encodeScriptNum ++ tailStk),
            altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k; induction k with
    | zero => intro _ hk; omega
    | succ m ih =>
      intro acc _ hm haccBd
      let wCur := ws.getD (49 + m) 0
      have hwBd : PackedBound (7 * PNat) wCur := mv3_w0_ws_getD_bound ws _ hwsBd (49 + m) (by omega)
      have hwUnp : unpack17 wCur = eq6.getD (49 + m) EF3.zero := mv3_w0_ws_getD_unpack ws eq6 hwsMap (49 + m) (by omega)
      have hMle : 7 * PNat + 7 * (14 - (m + 1)) * PNat ≤ 128 * 256 ^ 16 := by
        have h1 : 7 * (14 - (m + 1)) * PNat ≤ 91 * PNat := Nat.mul_le_mul_right PNat (by omega)
        have h98 : 98 * PNat ≤ 128 * 256 ^ 16 := by decide
        omega
      have hsum := mv3_w0_packedBound_add_unp hwBd haccBd hMle
      have hacc'Bd : PackedBound (7 * (14 - m) * PNat) (wCur + acc) := by
        refine packedBound_mono ?_ hsum.1
        have hmul : 7 * (14 - m) * PNat = 7 * PNat + 7 * (14 - (m + 1)) * PNat := by rw [show 7 * (14 - m) = 7 + 7 * (14 - (m + 1)) by omega, Nat.add_mul]
        omega
      have hpick : (encodeScriptNum (Int.ofNat (42 + (m + 1))) :: encodeScriptNum acc :: ((ws.drop 7).map encodeScriptNum ++ tailStk))[42 + (m + 1) + 1]? = some (encodeScriptNum wCur) := by
        rw [show 42 + (m + 1) + 1 = (42 + m) + 1 + 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_append_left (by simp [hwsLen]; omega)]
        simpa only [show 7 + (42 + m) = 49 + m by omega] using mv3_w0_ws_drop_getElem? ws 7 (42 + m) (by omega)
      have h1add : Int.ofNat (42 + (m + 1)) + 1 = Int.ofNat (42 + (m + 1) + 1) := by simp only [Int.ofNat_eq_natCast]; omega
      have h1sub : Int.ofNat (42 + (m + 1)) - 1 = Int.ofNat (42 + m) := by simp only [Int.ofNat_eq_natCast]; omega
      have hBody : RunsTo 10
          { ops := mv3FnOps_85, ip := 300, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat (42 + (m + 1))) :: encodeScriptNum acc :: ((ws.drop 7).map encodeScriptNum ++ tailStk),
            altStack := alt, controlStack := .loop 299 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_85, ip := 310, codeSep := cs,
            stack := encodeBool (decide (Int.ofNat (42 + m) = Int.ofNat 42)) ::
                     encodeScriptNum (Int.ofNat (42 + m)) :: encodeScriptNum (wCur + acc) :: ((ws.drop 7).map encodeScriptNum ++ tailStk),
            altStack := alt, controlStack := .loop 299 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))) (by decide)
        apply rt_dup hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 20 (by decide))
        apply rt_1add hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 21 (by decide)) (fitsNum_small _ (by omega)) (by rw [h1add]; exact fitsNum_small _ (by omega)); rw [h1add]
        apply rt_pick hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 22 (by decide)) (fitsNum_small _ (by omega)) hpick
        apply rt_rot hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 23 (by decide))
        apply rt_add hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 24 (by decide)) (packedBound_fitsNum (by decide) hwBd) (packedBound_fitsNum (by omega) haccBd) (packedBound_fitsNum (by omega) hsum.1)
        apply rt_swap hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 25 (by decide))
        apply rt_1sub hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 26 (by decide)) (fitsNum_small _ (by omega)) (by rw [h1sub]; exact fitsNum_small _ (by omega)); rw [h1sub]
        apply rt_dup hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 27 (by decide))
        apply rt_push (.direct 1) _ hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 28 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_42]
        apply rt_numEq hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 29 (by decide)) (fitsNum_small _ (by omega)) (fitsNum_small 42 (by decide))
        exact runsTo_refl _
      cases m with
      | zero =>
        have hdec : decide (Int.ofNat (42 + 0) = Int.ofNat 42) = true := by decide
        rw [hdec] at hBody
        refine ⟨wCur + acc, by simpa using hacc'Bd, ?_, rt_cast_cost (c1 := 10 + 1) (by decide) (runsTo_trans hBody ?_)⟩
        · simp only [mv3W0SumShRem, hsum.2, hwUnp, mv3_w0_ef3_add_comm]
        · exact runsTo_until_exit _ 299 ctrl (encodeBool true) _ rfl hact (by dsimp only; rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 30 (by decide)) rfl rfl (by decide)
      | succ m' =>
        have hdec : decide (Int.ofNat (42 + (m' + 1)) = Int.ofNat 42) = false := decide_eq_false (by simp only [Int.ofNat_eq_natCast]; omega)
        rw [hdec] at hBody
        have ⟨accFin, hFinBd, hFinUnp, hRec⟩ := ih (wCur + acc) (by omega) (by omega) hacc'Bd
        refine ⟨accFin, hFinBd, ?_, rt_cast_cost (c1 := 10 + 1 + 11 * (m' + 1)) (by omega) (runsTo_trans (runsTo_trans hBody ?_) hRec)⟩
        · rw [hFinUnp]; simp only [mv3W0SumShRem, hsum.2, hwUnp, mv3_w0_ef3_add_comm]
        · exact runsTo_until_continue _ 299 ctrl (encodeBool false) _ rfl hact (by dsimp only; rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 30 (by decide)) rfl rfl (by decide)
  have hBegin := runsTo_begin
    { ops := mv3FnOps_85, ip := 299, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat (42 + 13)) :: encodeScriptNum (ws.getD 62 0) :: ((ws.drop 7).map encodeScriptNum ++ tailStk),
      altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (by dsimp only; rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 19 (by decide))
  have ⟨accFin, hFinBd, hFinUnp, hMain⟩ := hLoop 13 (ws.getD 62 0) (by decide) (by decide) (by simpa using mv3_w0_ws_getD_bound ws _ hwsBd 62 (by omega))
  have hFinEq : unpack17 accFin = (List.range 14).foldl (fun acc i => EF3.add acc (eq6.getD (63 - (i + 1)) EF3.zero)) EF3.zero := by
    rw [hFinUnp, mv3_w0_ws_getD_unpack ws eq6 hwsMap 62 (by omega), mv3W0SumShRem_13 eq6 hcanEq]
  have hPost : RunsTo 45
      { ops := mv3FnOps_85, ip := 311, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 42) :: encodeScriptNum accFin :: ((ws.drop 7).map encodeScriptNum ++ tailStk),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 317, codeSep := cs,
        stack := (ws.drop 7).map encodeScriptNum ++ tailStk,
        altStack := encodeEF3_24 (unpack17 accFin) :: alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(21+(1+(1+20+(1+0))))) (by decide)
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 31 (by decide))
    apply mv3_w0_unpkSk_bound hcfg htbl hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 32 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 33 (by decide)) (by decide) hFinBd
    apply rt_smallInt 4 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 34 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 35 (by decide)) hlk4 decode_mv3FnBody_43
      ⟨hcfg, rfl, rfl, rfl, unpack17 accFin, _, mv3_w0_unpack17_canon accFin, rfl, rfl⟩
    apply rt_toAlt hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 36 (by decide))
    exact runsTo_refl _
  rw [hFinEq] at hPost
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hBegin hMain) hPost)

theorem mv3Fn85_loop2_copy14 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (ws : List Int) (wit et bt gm rp r z : ByteArray) (rest alt : List ByteArray) (hwsLen : ws.length = 64) :
    let ws14 := (ws.drop 49).take 14
    RunsTo 104
      { ops := mv3FnOps_85, ip := 317, codeSep := cs,
        stack := (ws.drop 7).map encodeScriptNum ++ wit :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 330, codeSep := cs,
        stack := rp :: encodeScriptNum 0 :: (ws14.map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ wit :: et :: bt :: gm :: rp :: r :: z :: rest),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let frame7 := wit :: et :: bt :: gm :: rp :: r :: z :: rest
  have hact1 : executionIsActive (.loop 318 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hLoop : ∀ (k : Nat) (copied : List Int), 1 ≤ k → k ≤ 14 → copied = (ws.drop (49 + k)).take (14 - k) →
      RunsTo (7 * k)
        { ops := mv3FnOps_85, ip := 319, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat k) :: (copied.map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
          altStack := alt, controlStack := .loop 318 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_85, ip := 326, codeSep := cs,
          stack := encodeScriptNum 0 :: (((ws.drop 49).take 14).map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
          altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k; induction k with
    | zero => intro _ hk; omega
    | succ m ih =>
      intro copied _ hm hcop
      have hcopLen : copied.length = 14 - (m + 1) := by rw [hcop, List.length_take, List.length_drop, hwsLen]; omega
      have hpick : (encodeScriptNum (Int.ofNat (m + 1)) :: (copied.map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7))[56]? =
          some (encodeScriptNum (ws.getD (49 + m) 0)) := by
        rw [List.getElem?_cons_succ, List.append_assoc, List.getElem?_append_right (by simp [hcopLen]; omega)]
        rw [show 55 - (copied.map encodeScriptNum).length = 42 + m by simp [hcopLen]; omega,
            List.getElem?_append_left (by simp [hwsLen]; omega)]
        simpa only [show 7 + (42 + m) = 49 + m by omega] using mv3_w0_ws_drop_getElem? ws 7 (42 + m) (by omega)
      have hnextCop : ws.getD (49 + m) 0 :: copied = (ws.drop (49 + m)).take (14 - m) := by
        rw [hcop]; have hd := mv3_w0_ws_drop_eq_cons ws (49 + m) (by omega)
        rw [show 49 + m + 1 = 49 + (m + 1) by omega] at hd
        rw [hd, show 14 - m = (14 - (m + 1)) + 1 by omega, List.take_succ_cons]
      have h1sub : Int.ofNat (m + 1) - 1 = Int.ofNat m := by simp only [Int.ofNat_eq_natCast]; omega
      have hBody : RunsTo 6
          { ops := mv3FnOps_85, ip := 319, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat (m + 1)) :: (copied.map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
            altStack := alt, controlStack := .loop 318 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_85, ip := 325, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat m == 0) then 1 else 0) :: encodeScriptNum (Int.ofNat m) ::
                     (((ws.drop (49 + m)).take (14 - m)).map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
            altStack := alt, controlStack := .loop 318 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+0)))))) (by decide)
        apply rt_push (.direct 1) _ hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 39 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_56]
        apply rt_pick hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 0 (by decide)) (fitsNum_small 56 (by decide)) hpick
        apply rt_swap hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 1 (by decide))
        apply rt_1sub hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 2 (by decide)) (fitsNum_small (m + 1) (by omega)) (by rw [h1sub]; exact fitsNum_small m (by omega)); rw [h1sub]
        apply rt_dup hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 3 (by decide))
        apply rt_not hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 4 (by decide)) (fitsNum_small m (by omega))
        rw [← hnextCop]; simp only [List.map_cons, List.cons_append]
        exact runsTo_refl _
      cases m with
      | zero =>
        have hcond : (Int.ofNat 0 == 0) = true := rfl
        simp only [hcond, ↓reduceIte] at hBody
        exact rt_cast_cost (c1 := 6 + 1) (by decide) (runsTo_trans hBody
          (runsTo_until_exit _ 318 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 5 (by decide)) rfl rfl mv2_toBool_one))
      | succ m' =>
        have hcond : (Int.ofNat (m' + 1) == 0) = false := by simp [BEq.beq]; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBody
        have hrec := ih ((ws.drop (49 + (m' + 1))).take (14 - (m' + 1))) (by omega) (by omega) rfl
        exact rt_cast_cost (c1 := 6 + 1 + 7 * (m' + 1)) (by omega) (runsTo_trans (runsTo_trans hBody
          (runsTo_until_continue _ 318 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 5 (by decide)) rfl rfl mv2_toBool_zero)) hrec)
  have hPre : RunsTo 2
      { ops := mv3FnOps_85, ip := 317, codeSep := cs, stack := (ws.drop 7).map encodeScriptNum ++ frame7,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 319, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 14) :: ([].map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
        altStack := alt, controlStack := .loop 318 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 1) (by decide)
    apply rt_smallInt 14 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 37 (by decide))
    exact runsTo_begin _ rfl hact (by dsimp only; rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c7 38 (by decide))
  have hpickRp : (encodeScriptNum 0 :: (((ws.drop 49).take 14).map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7))[76]? = some rp := by
    rw [List.getElem?_cons_succ, List.append_assoc, List.getElem?_append_right (by simp [hwsLen])]
    rw [show 75 - (((ws.drop 49).take 14).map encodeScriptNum).length = 61 by simp [hwsLen], List.getElem?_append_right (by simp [hwsLen])]
    rw [show 61 - ((ws.drop 7).map encodeScriptNum).length = 4 by simp [hwsLen]]; rfl
  have hPost : RunsTo 4
      { ops := mv3FnOps_85, ip := 326, codeSep := cs,
        stack := encodeScriptNum 0 :: (((ws.drop 49).take 14).map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 330, codeSep := cs,
        stack := rp :: encodeScriptNum 0 :: (((ws.drop 49).take 14).map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+0)))) (by decide)
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 6 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 7 (by decide)) (by decide) (by decide)
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 8 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_76]
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 9 (by decide)) (fitsNum_small 76 (by decide)) hpickRp
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre (hLoop 14 [] (by decide) (by decide) (by simp))) hPost)

/-! ## Section 3: `mv3Fn85_loop3_dotSh` & `mv3Fn85_loop4_dotZc` (`ip = 330..497`) -/

def mv3W0DotShTerm (rSh eq6 : List EF3) (j : Nat) : EF3 :=
  let rj := rSh.getD j EF3.zero
  EF3.mul rj (EF3.add (EF3.mul rj (eq6.getD (63 - (2 * j + 2)) EF3.zero)) (eq6.getD (63 - (2 * j + 1)) EF3.zero))

theorem mv3Fn85_loop3_dotSh (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (ws : List Int) (eq6 : List EF3)
    (wit et bt gm rp r z : ByteArray) (rest alt : List ByteArray)
    (hwsLen : ws.length = 64) (hwsBd : ∀ w ∈ ws, PackedBound (7 * PNat) w)
    (hwsMap : ws.map unpack17 = eq6)
    (hrpSz : rp.size = 168) (hrpC : ∀ i < 7, (decodeEF3_24 (rp.extract (24 * i) (24 * (i + 1)))).canonical) :
    let ws14 := (ws.drop 49).take 14
    let dotSh := (List.range 7).foldl (fun acc j => EF3.add acc (mv3W0DotShTerm (decodeEF3List rp 7) eq6 j)) EF3.zero
    RunsTo 1155
      { ops := mv3FnOps_85, ip := 330, codeSep := cs,
        stack := rp :: encodeScriptNum 0 :: (ws14.map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ wit :: et :: bt :: gm :: rp :: r :: z :: rest),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 373, codeSep := cs,
        stack := r :: encodeScriptNum 0 :: ((ws.drop 7).map encodeScriptNum ++ wit :: et :: bt :: gm :: rp :: r :: z :: rest),
        altStack := encodeEF3_24 dotSh :: alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let frame7 := wit :: et :: bt :: gm :: rp :: r :: z :: rest
  let tail57 := (ws.drop 7).map encodeScriptNum ++ frame7
  let rSh := decodeEF3List rp 7
  have hlk4  := mv3_w0_lk_small htbl 4 0x04 mv3FnBody_43 (mv3_w0_enc_small 4 (by decide) (by decide)) mv3FnLookup_43
  have hlk8  := mv3_w0_lk_small htbl 8 0x08 mv3FnBody_64 (mv3_w0_enc_small 8 (by decide) (by decide)) mv3FnLookup_64
  have hlk10 := mv3_w0_lk_small htbl 10 0x0a mv3FnBody_53 (mv3_w0_enc_small 10 (by decide) (by decide)) mv3FnLookup_53
  have hlk50 := mv3FnLookup_of_hasTable htbl mv3FnLookup_50
  have hact1 : executionIsActive (.loop 330 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hLoop : ∀ (k : Nat) (acc : Int), 1 ≤ k → k ≤ 7 → PackedBound (1 + (7 - k) * (3 * PNat * PNat)) acc →
      ∃ accFin : Int, PackedBound (1 + 7 * (3 * PNat * PNat)) accFin ∧
        unpack17 accFin = (List.range k).reverse.foldl (fun a j => EF3.add a (mv3W0DotShTerm rSh eq6 j)) (unpack17 acc) ∧
        RunsTo (158 * k)
          { ops := mv3FnOps_85, ip := 331, codeSep := cs,
            stack := rp.extract 0 (24 * k) :: encodeScriptNum acc :: (((ws.drop (63 - 2 * k)).take (2 * k)).map encodeScriptNum ++ tail57),
            altStack := alt, controlStack := .loop 330 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_85, ip := 364, codeSep := cs,
            stack := ByteArray.empty :: encodeScriptNum accFin :: tail57,
            altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k; induction k with
    | zero => intro _ hk; omega
    | succ m ih =>
      intro acc _ hm haccBd
      let rpCur := rp.extract 0 (24 * (m + 1))
      have hrpCurSz : rpCur.size = 24 * (m + 1) := by rw [ba_size_extract rp 0 (24 * (m + 1)) (by omega), hrpSz]; omega
      have hpreEq : rpCur.extract 0 (24 * m) = rp.extract 0 (24 * m) := by simpa only [Nat.zero_add] using ba_extract_extract rp 0 (24 * (m + 1)) 0 (24 * m) (by omega) (by omega)
      have htailEq : rpCur.extract (24 * m) (24 * (m + 1)) = rp.extract (24 * m) (24 * (m + 1)) := by
        simpa only [Nat.zero_add, show 24 * m + 24 = 24 * (m + 1) by omega] using ba_extract_extract rp 0 (24 * (m + 1)) (24 * m) 24 (by omega) (by omega)
      let a := decodeEF3_24 (rp.extract (24 * m) (24 * (m + 1)))
      have haC : a.canonical := hrpC m (by omega)
      have haEq : a = rSh.getD m EF3.zero := (mv3_w0_decodeEF3List_getD rp 7 m (by omega)).symm
      let idx0 := 63 - 2 * (m + 1)
      let w0 := ws.getD idx0 0; let w1 := ws.getD (idx0 + 1) 0
      have hw0Bd : PackedBound (7 * PNat) w0 := mv3_w0_ws_getD_bound ws _ hwsBd idx0 (by omega)
      have hw1Bd : PackedBound (7 * PNat) w1 := mv3_w0_ws_getD_bound ws _ hwsBd (idx0 + 1) (by omega)
      have htakeEq : (ws.drop idx0).take (2 * (m + 1)) = w0 :: w1 :: (ws.drop (63 - 2 * m)).take (2 * m) := by
        have hd0 := mv3_w0_ws_drop_eq_cons ws idx0 (by omega); have hd1 := mv3_w0_ws_drop_eq_cons ws (idx0 + 1) (by omega)
        rw [hd0, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.take_succ_cons, hd1, List.take_succ_cons, show idx0 + 1 + 1 = 63 - 2 * m by omega]
      obtain ⟨x0, x1, x2, hx0, hx1, hx2, hw0Eq⟩ := hw0Bd
      have h7lt : 7 * PNat < 128 * 256 ^ 16 := by decide
      have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
      have hu0 : unpack17 w0 = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by rw [hw0Eq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
      let prod1 := mulCol17Pk (colsk a) (unpack17 w0)
      have hp1Bd := mv2_mulCol17Pk_packedBound a (unpack17 w0) haC (mv3_w0_unpack17_canon w0)
      have hmidP := mv3_w0_packedBound_add_unp hp1Bd hw1Bd (by decide)
      let mid := prod1 + w1
      obtain ⟨y0, y1, y2, hy0, hy1, hy2, hmidEq⟩ := hmidP.1
      have hmidLt : 3 * PNat * PNat + 7 * PNat < 128 * 256 ^ 16 := by decide
      have huMid : unpack17 mid = ⟨Int.ofNat y0 % P, Int.ofNat y1 % P, Int.ofNat y2 % P⟩ := by dsimp only [mid]; rw [hmidEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
      let prod2 := mulCol17Pk (colsk a) (unpack17 mid)
      have hp2Bd := mv2_mulCol17Pk_packedBound a (unpack17 mid) haC (mv3_w0_unpack17_canon mid)
      have haccMle : 3 * PNat * PNat + (1 + (7 - (m + 1)) * (3 * PNat * PNat)) ≤ 128 * 256 ^ 16 := by
        have h1 : 1 + 7 * (3 * PNat * PNat) ≤ 128 * 256 ^ 16 := by decide
        have h2 : (7 - (m + 1)) * (3 * PNat * PNat) ≤ 6 * (3 * PNat * PNat) := Nat.mul_le_mul_right _ (by omega); omega
      have hacc'P := mv3_w0_packedBound_add_unp hp2Bd haccBd haccMle
      have hacc'Bd : PackedBound (1 + (7 - m) * (3 * PNat * PNat)) (prod2 + acc) := by
        refine packedBound_mono ?_ hacc'P.1
        have : (7 - m) * (3 * PNat * PNat) = 3 * PNat * PNat + (7 - (m + 1)) * (3 * PNat * PNat) := by rw [show 7 - m = 1 + (7 - (m + 1)) by omega, Nat.add_mul, Nat.one_mul]
        omega
      have hunpAcc' : unpack17 (prod2 + acc) = EF3.add (unpack17 acc) (mv3W0DotShTerm rSh eq6 m) := by
        rw [hacc'P.2, mv3_w0_ef3_add_comm, unpack17_mulCol17Pk a (unpack17 mid) haC (mv3_w0_unpack17_canon mid),
            hmidP.2, unpack17_mulCol17Pk a (unpack17 w0) haC (mv3_w0_unpack17_canon w0)]
        dsimp only [w0, w1, mv3W0DotShTerm]
        rw [mv3_w0_ws_getD_unpack ws eq6 hwsMap idx0 (by omega), mv3_w0_ws_getD_unpack ws eq6 hwsMap (idx0 + 1) (by omega),
            haEq, show idx0 + 1 = 63 - (2 * m + 1) by omega, show idx0 = 63 - (2 * m + 2) by omega]
      have hsub24 : Int.ofNat (rp.extract 0 (24 * (m + 1))).data.size - Int.ofNat 24 = Int.ofNat (24 * m) := by
        change Int.ofNat rpCur.size - Int.ofNat 24 = Int.ofNat (24 * m); rw [hrpCurSz]; simp only [Int.ofNat_eq_natCast]; omega
      have hremSz : (rp.extract 0 (24 * m)).data.size = 24 * m := by
        change (rp.extract 0 (24 * m)).size = 24 * m; rw [ba_size_extract rp 0 (24 * m) (by omega), hrpSz]; omega
      have hBody : RunsTo 157
          { ops := mv3FnOps_85, ip := 331, codeSep := cs,
            stack := rpCur :: encodeScriptNum acc :: (((ws.drop idx0).take (2 * (m + 1))).map encodeScriptNum ++ tail57),
            altStack := alt, controlStack := .loop 330 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_85, ip := 363, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) :: rp.extract 0 (24 * m) ::
                     encodeScriptNum (prod2 + acc) :: (((ws.drop (63 - 2 * m)).take (2 * m)).map encodeScriptNum ++ tail57),
            altStack := alt, controlStack := .loop 330 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        rw [htakeEq]; simp only [List.map_cons, List.cons_append]
        apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+22+(1+(1+49+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+27+(1+(1+(1+(1+(1+27+(1+(1+(1+(1+(1+0)))))))))))))))))))))))))))))))) (by decide)
        apply rt_size hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 11 (by decide))
        apply rt_push (.direct 1) _ hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 12 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_24]
        apply rt_sub hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 13 (by decide)) (fitsNum_small _ (by change rpCur.size < 256 ^ 10; omega)) (fitsNum_small 24 (by decide)) (by rw [hsub24]; exact fitsNum_small _ (by omega)); rw [hsub24]
        apply rt_split hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 14 (by decide)) (fitsNum_small _ (by omega)) (by omega); rw [hrpCurSz, hpreEq, htailEq]
        apply rt_swap hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 15 (by decide))
        apply rt_toAlt hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 16 (by decide))
        apply rt_swap hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 17 (by decide))
        apply rt_toAlt hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 18 (by decide))
        apply rt_smallInt 8 hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 19 (by decide))
        apply rt_invoke cert_mv3_fn64_UNPF_FAST hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 20 (by decide)) hlk8 decode_mv3FnBody_64
          ⟨hcfg, htbl, rfl, rfl, rfl, rp.extract (24 * m) (24 * (m + 1)), _, by rw [ba_size_extract rp _ _ (by omega), hrpSz]; omega, rfl, rfl⟩
        apply rt_push (.direct 1) _ hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 21 (by decide)) (by decide) (by decide)
        apply rt_invoke cert_mv3_fn50_COLSK hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 22 (by decide)) hlk50 decode_mv3FnBody_50
          ⟨hcfg, htbl, rfl, rfl, rfl, a, _, haC, rfl, rfl⟩
        apply rt_smallInt 2 hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 23 (by decide)); apply rt_pick hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 24 (by decide)) (fitsNum_small 2 (by decide)) rfl
        apply rt_smallInt 2 hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 25 (by decide)); apply rt_pick hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 26 (by decide)) (fitsNum_small 2 (by decide)) rfl
        apply rt_smallInt 2 hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 27 (by decide)); apply rt_pick hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 28 (by decide)) (fitsNum_small 2 (by decide)) rfl
        apply rt_smallInt 6 hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 29 (by decide)); apply rt_roll hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 30 (by decide)) (fitsNum_small 6 (by decide)) rfl
        apply rt_smallInt 10 hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 31 (by decide))
        apply rt_invoke cert_mv3_fn53_MUL_COL17_PK hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 32 (by decide)) hlk10 decode_mv3FnBody_53
          ⟨hcfg, rfl, rfl, rfl, a, x0, x1, x2, _, haC, by omega, by omega, by omega, by rw [← hw0Eq], rfl⟩
        rw [← hu0]
        apply rt_smallInt 4 hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 33 (by decide)); apply rt_roll hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 34 (by decide)) (fitsNum_small 4 (by decide)) rfl
        apply rt_add hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 35 (by decide)) (packedBound_fitsNum (by decide) hp1Bd) (packedBound_fitsNum (by decide) hw1Bd) (packedBound_fitsNum (by decide) hmidP.1)
        apply rt_smallInt 10 hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 36 (by decide))
        apply rt_invoke cert_mv3_fn53_MUL_COL17_PK hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 37 (by decide)) hlk10 decode_mv3FnBody_53
          ⟨hcfg, rfl, rfl, rfl, a, y0, y1, y2, _, haC, by omega, by omega, by omega, by rw [← hmidEq], rfl⟩
        rw [← huMid]
        apply rt_fromAlt hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 38 (by decide))
        apply rt_add hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 39 (by decide)) (packedBound_fitsNum (by decide) hp2Bd) (packedBound_fitsNum (by omega) haccBd) (packedBound_fitsNum (by omega) hacc'P.1)
        apply rt_fromAlt hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 0 (by decide))
        apply rt_size hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 1 (by decide)); rw [hremSz]
        apply rt_not hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 2 (by decide)) (fitsNum_small (24 * m) (by omega))
        exact runsTo_refl _
      cases m with
      | zero =>
        have hemp : rp.extract 0 0 = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · change (rp.extract 0 0).size = 0; rw [ba_size_extract rp 0 0 (by decide)]; omega
          · intro i hi; change i < (rp.extract 0 0).size at hi; rw [ba_size_extract rp 0 0 (by decide)] at hi; omega
        have hcond : (Int.ofNat (24 * 0) == 0) = true := rfl
        simp only [hcond, ↓reduceIte, Nat.mul_zero, hemp] at hBody
        refine ⟨prod2 + acc, by simpa using hacc'Bd, ?_, rt_cast_cost (c1 := 157 + 1) (by decide) (runsTo_trans hBody ?_)⟩
        · simp only [show List.range 1 = [0] from rfl, List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil]; exact hunpAcc'
        · exact runsTo_until_exit _ 330 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 3 (by decide)) rfl rfl mv2_toBool_one
      | succ m' =>
        have hcond : (Int.ofNat (24 * (m' + 1)) == 0) = false := by simp [BEq.beq]; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBody
        have ⟨accFin, hFinBd, hFinUnp, hRec⟩ := ih (prod2 + acc) (by omega) (by omega) hacc'Bd
        refine ⟨accFin, hFinBd, ?_, rt_cast_cost (c1 := 157 + 1 + 158 * (m' + 1)) (by omega) (runsTo_trans (runsTo_trans hBody ?_) hRec)⟩
        · rw [hFinUnp, hunpAcc']; simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons]
        · exact runsTo_until_continue _ 330 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 3 (by decide)) rfl rfl mv2_toBool_zero
  have hBegin : RunsTo 1
      { ops := mv3FnOps_85, ip := 330, codeSep := cs, stack := rp :: encodeScriptNum 0 :: (((ws.drop 49).take 14).map encodeScriptNum ++ tail57),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 331, codeSep := cs, stack := rp.extract 0 (24 * 7) :: encodeScriptNum 0 :: (((ws.drop (63 - 2 * 7)).take (2 * 7)).map encodeScriptNum ++ tail57),
        altStack := alt, controlStack := .loop 330 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [show rp.extract 0 (24 * 7) = rp from mv3_w0_ba_extract_full rp 168 hrpSz]
    exact runsTo_begin _ rfl hact (by dsimp only; rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c8 10 (by decide))
  have ⟨accFin, hFinBd, hFinUnp, hMain⟩ := hLoop 7 0 (by decide) (by decide) (by simpa using mv3_w0_packedBound_zero)
  have hFinEq : unpack17 accFin = (List.range 7).foldl (fun a j => EF3.add a (mv3W0DotShTerm rSh eq6 j)) EF3.zero := by
    rw [hFinUnp, mv3_w0_unpack17_zero]; exact mv3_w0_foldl_ef3_add_rev (mv3W0DotShTerm rSh eq6) (fun _ => mv2_ef3_mul_canon _ _) (List.range 7)
  have hpickR : (encodeScriptNum 0 :: tail57)[63]? = some r := by
    change ((ws.drop 7).map encodeScriptNum ++ frame7)[62]? = some r
    rw [List.getElem?_append_right (by simp [hwsLen]), show 62 - ((ws.drop 7).map encodeScriptNum).length = 5 by simp [hwsLen]]; rfl
  have hPost : RunsTo 48
      { ops := mv3FnOps_85, ip := 364, codeSep := cs, stack := ByteArray.empty :: encodeScriptNum accFin :: tail57,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 373, codeSep := cs, stack := r :: encodeScriptNum 0 :: tail57,
        altStack := encodeEF3_24 (unpack17 accFin) :: alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(21+(1+(1+20+(1+(1+(1+(1+0)))))))) (by decide)
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 4 (by decide))
    apply mv3_w0_unpkSk_bound hcfg htbl hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 5 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 6 (by decide)) (by decide) hFinBd
    apply rt_smallInt 4 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 7 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 8 (by decide)) hlk4 decode_mv3FnBody_43
      ⟨hcfg, rfl, rfl, rfl, unpack17 accFin, _, mv3_w0_unpack17_canon accFin, rfl, rfl⟩
    apply rt_toAlt hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 9 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 10 (by decide)) (by decide) (by decide)
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 11 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_63]
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 12 (by decide)) (fitsNum_small 63 (by decide)) hpickR
    exact runsTo_refl _
  rw [hFinEq] at hPost; rw [List.append_assoc]
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hBegin hMain) hPost)

def mv3W0DotZcTerm (rZc eq6 : List EF3) (j : Nat) : EF3 :=
  let rj := rZc.getD j EF3.zero
  let poly := [8, 7, 6, 5, 4, 3, 2, 1].foldl (fun h d => EF3.add (EF3.mul rj h) (eq6.getD (63 - (8 * j + d)) EF3.zero)) EF3.zero
  EF3.mul rj poly

set_option maxHeartbeats 800000 in
theorem mv3Fn85_loop4_dotZc (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (ws : List Int) (eq6 : List EF3)
    (wit et bt gm rp r z dotShB sumShB eq0B sumZcB : ByteArray) (rest altOut : List ByteArray)
    (hwsLen : ws.length = 64) (hwsBd : ∀ w ∈ ws, PackedBound (7 * PNat) w)
    (hwsMap : ws.map unpack17 = eq6) (hcanEq : ∀ i, (eq6.getD i EF3.zero).canonical)
    (hrSz : r.size = 168) (hrC : ∀ i < 7, (decodeEF3_24 (r.extract (24 * i) (24 * (i + 1)))).canonical) :
    let dotZc := (List.range 7).foldl (fun acc j => EF3.add acc (mv3W0DotZcTerm (decodeEF3List r 7) eq6 j)) EF3.zero
    RunsTo 2838
      { ops := mv3FnOps_85, ip := 373, codeSep := cs,
        stack := r :: encodeScriptNum 0 :: ((ws.drop 7).map encodeScriptNum ++ wit :: et :: bt :: gm :: rp :: r :: z :: rest),
        altStack := dotShB :: sumShB :: eq0B :: sumZcB :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 497, codeSep := cs,
        stack := sumZcB :: eq0B :: sumShB :: dotShB :: encodeEF3_24 dotZc :: wit :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let frame7 := wit :: et :: bt :: gm :: rp :: r :: z :: rest
  let alt4 := dotShB :: sumShB :: eq0B :: sumZcB :: altOut
  let rZc := decodeEF3List r 7
  have hlk4  := mv3_w0_lk_small htbl 4 0x04 mv3FnBody_43 (mv3_w0_enc_small 4 (by decide) (by decide)) mv3FnLookup_43
  have hlk8  := mv3_w0_lk_small htbl 8 0x08 mv3FnBody_64 (mv3_w0_enc_small 8 (by decide) (by decide)) mv3FnLookup_64
  have hlk10 := mv3_w0_lk_small htbl 10 0x0a mv3FnBody_53 (mv3_w0_enc_small 10 (by decide) (by decide)) mv3FnLookup_53
  have hlk50 := mv3FnLookup_of_hasTable htbl mv3FnLookup_50
  have hact1 : executionIsActive (.loop 373 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hLoop : ∀ (k : Nat) (acc : Int), 1 ≤ k → k ≤ 7 → PackedBound (1 + (7 - k) * (3 * PNat * PNat)) acc →
      ∃ accFin : Int, PackedBound (1 + 7 * (3 * PNat * PNat)) accFin ∧
        unpack17 accFin = (List.range k).reverse.foldl (fun a j => EF3.add a (mv3W0DotZcTerm rZc eq6 j)) (unpack17 acc) ∧
        RunsTo (398 * k)
          { ops := mv3FnOps_85, ip := 374, codeSep := cs,
            stack := r.extract 0 (24 * k) :: encodeScriptNum acc :: ((ws.drop (63 - 8 * k)).map encodeScriptNum ++ frame7),
            altStack := alt4, controlStack := .loop 373 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_85, ip := 485, codeSep := cs,
            stack := ByteArray.empty :: encodeScriptNum accFin :: encodeScriptNum (ws.getD 63 0) :: frame7,
            altStack := alt4, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k; induction k with
    | zero => intro _ hk; omega
    | succ m ih =>
      intro acc _ hm haccBd
      let rCur := r.extract 0 (24 * (m + 1))
      have hrCurSz : rCur.size = 24 * (m + 1) := by rw [ba_size_extract r 0 (24 * (m + 1)) (by omega), hrSz]; omega
      have hpreEq : rCur.extract 0 (24 * m) = r.extract 0 (24 * m) := by simpa only [Nat.zero_add] using ba_extract_extract r 0 (24 * (m + 1)) 0 (24 * m) (by omega) (by omega)
      have htailEq : rCur.extract (24 * m) (24 * (m + 1)) = r.extract (24 * m) (24 * (m + 1)) := by
        simpa only [Nat.zero_add, show 24 * m + 24 = 24 * (m + 1) by omega] using ba_extract_extract r 0 (24 * (m + 1)) (24 * m) 24 (by omega) (by omega)
      let a := decodeEF3_24 (r.extract (24 * m) (24 * (m + 1)))
      have haC : a.canonical := hrC m (by omega)
      have haEq : a = rZc.getD m EF3.zero := (mv3_w0_decodeEF3List_getD r 7 m (by omega)).symm
      let idx0 := 63 - 8 * (m + 1)
      let w0 := ws.getD idx0 0; let w1 := ws.getD (idx0 + 1) 0; let w2 := ws.getD (idx0 + 2) 0; let w3 := ws.getD (idx0 + 3) 0
      let w4 := ws.getD (idx0 + 4) 0; let w5 := ws.getD (idx0 + 5) 0; let w6 := ws.getD (idx0 + 6) 0; let w7 := ws.getD (idx0 + 7) 0
      have hwBd_0 := mv3_w0_ws_getD_bound ws _ hwsBd idx0 (by omega); have hwBd_1 := mv3_w0_ws_getD_bound ws _ hwsBd (idx0 + 1) (by omega)
      have hwBd_2 := mv3_w0_ws_getD_bound ws _ hwsBd (idx0 + 2) (by omega); have hwBd_3 := mv3_w0_ws_getD_bound ws _ hwsBd (idx0 + 3) (by omega)
      have hwBd_4 := mv3_w0_ws_getD_bound ws _ hwsBd (idx0 + 4) (by omega); have hwBd_5 := mv3_w0_ws_getD_bound ws _ hwsBd (idx0 + 5) (by omega)
      have hwBd_6 := mv3_w0_ws_getD_bound ws _ hwsBd (idx0 + 6) (by omega); have hwBd_7 := mv3_w0_ws_getD_bound ws _ hwsBd (idx0 + 7) (by omega)
      have hdropEq : ws.drop idx0 = w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: ws.drop (63 - 8 * m) := by
        rw [mv3_w0_ws_drop_eq_cons ws idx0 (by omega), mv3_w0_ws_drop_eq_cons ws (idx0 + 1) (by omega),
            mv3_w0_ws_drop_eq_cons ws (idx0 + 2) (by omega), mv3_w0_ws_drop_eq_cons ws (idx0 + 3) (by omega),
            mv3_w0_ws_drop_eq_cons ws (idx0 + 4) (by omega), mv3_w0_ws_drop_eq_cons ws (idx0 + 5) (by omega),
            mv3_w0_ws_drop_eq_cons ws (idx0 + 6) (by omega), mv3_w0_ws_drop_eq_cons ws (idx0 + 7) (by omega),
            show idx0 + 7 + 1 = 63 - 8 * m by omega]
      obtain ⟨x0, x1, x2, hx0, hx1, hx2, hw0Eq⟩ := hwBd_0
      have h7lt : 7 * PNat < 128 * 256 ^ 16 := by decide
      have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
      have hu0 : unpack17 w0 = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by dsimp only [w0]; rw [hw0Eq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
      have hM1 : 3 * PNat * PNat + 7 * PNat ≤ 128 * 256 ^ 16 := by decide
      let step := fun (cur nxt : Int) => mulCol17Pk (colsk a) (unpack17 cur) + nxt
      let v1 := step w0 w1; let v2 := step v1 w2; let v3 := step v2 w3; let v4 := step v3 w4
      let v5 := step v4 w5; let v6 := step v5 w6; let v7 := step v6 w7
      have hp_0 := mv2_mulCol17Pk_packedBound a (unpack17 w0) haC (mv3_w0_unpack17_canon w0); have hP1 := mv3_w0_packedBound_add_unp hp_0 hwBd_1 hM1
      have hp_1 := mv2_mulCol17Pk_packedBound a (unpack17 v1) haC (mv3_w0_unpack17_canon v1); have hP2 := mv3_w0_packedBound_add_unp hp_1 hwBd_2 hM1
      have hp_2 := mv2_mulCol17Pk_packedBound a (unpack17 v2) haC (mv3_w0_unpack17_canon v2); have hP3 := mv3_w0_packedBound_add_unp hp_2 hwBd_3 hM1
      have hp_3 := mv2_mulCol17Pk_packedBound a (unpack17 v3) haC (mv3_w0_unpack17_canon v3); have hP4 := mv3_w0_packedBound_add_unp hp_3 hwBd_4 hM1
      have hp_4 := mv2_mulCol17Pk_packedBound a (unpack17 v4) haC (mv3_w0_unpack17_canon v4); have hP5 := mv3_w0_packedBound_add_unp hp_4 hwBd_5 hM1
      have hp_5 := mv2_mulCol17Pk_packedBound a (unpack17 v5) haC (mv3_w0_unpack17_canon v5); have hP6 := mv3_w0_packedBound_add_unp hp_5 hwBd_6 hM1
      have hp_6 := mv2_mulCol17Pk_packedBound a (unpack17 v6) haC (mv3_w0_unpack17_canon v6); have hP7 := mv3_w0_packedBound_add_unp hp_6 hwBd_7 hM1
      obtain ⟨z0, z1, z2, hz0, hz1, hz2, hv7Eq⟩ := hP7.1
      have huv7 : unpack17 v7 = ⟨Int.ofNat z0 % P, Int.ofNat z1 % P, Int.ofNat z2 % P⟩ := by dsimp only [v7, step]; rw [hv7Eq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
      let prodF := mulCol17Pk (colsk a) (unpack17 v7)
      have hpF := mv2_mulCol17Pk_packedBound a (unpack17 v7) haC (mv3_w0_unpack17_canon v7)
      have haccMle : 3 * PNat * PNat + (1 + (7 - (m + 1)) * (3 * PNat * PNat)) ≤ 128 * 256 ^ 16 := by
        have h1 : 1 + 7 * (3 * PNat * PNat) ≤ 128 * 256 ^ 16 := by decide
        have h2 : (7 - (m + 1)) * (3 * PNat * PNat) ≤ 6 * (3 * PNat * PNat) := Nat.mul_le_mul_right _ (by omega); omega
      have hacc'P := mv3_w0_packedBound_add_unp hpF haccBd haccMle
      have hacc'Bd : PackedBound (1 + (7 - m) * (3 * PNat * PNat)) (prodF + acc) := by
        refine packedBound_mono ?_ hacc'P.1
        have : (7 - m) * (3 * PNat * PNat) = 3 * PNat * PNat + (7 - (m + 1)) * (3 * PNat * PNat) := by rw [show 7 - m = 1 + (7 - (m + 1)) by omega, Nat.add_mul, Nat.one_mul]
        omega
      have hunpAcc' : unpack17 (prodF + acc) = EF3.add (unpack17 acc) (mv3W0DotZcTerm rZc eq6 m) := by
        rw [hacc'P.2, mv3_w0_ef3_add_comm]; apply congrArg (EF3.add (unpack17 acc))
        rw [unpack17_mulCol17Pk a (unpack17 v7) haC (mv3_w0_unpack17_canon v7)]
        dsimp only [v7, v6, v5, v4, v3, v2, v1, step]
        rw [hP7.2, unpack17_mulCol17Pk a _ haC (mv3_w0_unpack17_canon _),
            hP6.2, unpack17_mulCol17Pk a _ haC (mv3_w0_unpack17_canon _),
            hP5.2, unpack17_mulCol17Pk a _ haC (mv3_w0_unpack17_canon _),
            hP4.2, unpack17_mulCol17Pk a _ haC (mv3_w0_unpack17_canon _),
            hP3.2, unpack17_mulCol17Pk a _ haC (mv3_w0_unpack17_canon _),
            hP2.2, unpack17_mulCol17Pk a _ haC (mv3_w0_unpack17_canon _),
            hP1.2, unpack17_mulCol17Pk a _ haC (mv3_w0_unpack17_canon _)]
        dsimp only [w0, w1, w2, w3, w4, w5, w6, w7, mv3W0DotZcTerm]; simp only [List.foldl_cons, List.foldl_nil]
        rw [haEq, mv3_w0_ws_getD_unpack ws eq6 hwsMap idx0 (by omega), mv3_w0_ws_getD_unpack ws eq6 hwsMap (idx0 + 1) (by omega),
            mv3_w0_ws_getD_unpack ws eq6 hwsMap (idx0 + 2) (by omega), mv3_w0_ws_getD_unpack ws eq6 hwsMap (idx0 + 3) (by omega),
            mv3_w0_ws_getD_unpack ws eq6 hwsMap (idx0 + 4) (by omega), mv3_w0_ws_getD_unpack ws eq6 hwsMap (idx0 + 5) (by omega),
            mv3_w0_ws_getD_unpack ws eq6 hwsMap (idx0 + 6) (by omega), mv3_w0_ws_getD_unpack ws eq6 hwsMap (idx0 + 7) (by omega),
            show idx0 + 7 = 63 - (8 * m + 1) by omega, show idx0 + 6 = 63 - (8 * m + 2) by omega,
            show idx0 + 5 = 63 - (8 * m + 3) by omega, show idx0 + 4 = 63 - (8 * m + 4) by omega,
            show idx0 + 3 = 63 - (8 * m + 5) by omega, show idx0 + 2 = 63 - (8 * m + 6) by omega,
            show idx0 + 1 = 63 - (8 * m + 7) by omega, show idx0 = 63 - (8 * m + 8) by omega]
        have hm0 : EF3.mul (rZc.getD m EF3.zero) EF3.zero = EF3.zero := by unfold EF3.mul EF3.zero; simp
        rw [hm0, mv3_w0_ef3_zero_add _ (hcanEq _)]
      have hsub24 : Int.ofNat (r.extract 0 (24 * (m + 1))).data.size - Int.ofNat 24 = Int.ofNat (24 * m) := by
        change Int.ofNat rCur.size - Int.ofNat 24 = Int.ofNat (24 * m); rw [hrCurSz]; simp only [Int.ofNat_eq_natCast]; omega
      have hremSz : (r.extract 0 (24 * m)).data.size = 24 * m := by
        change (r.extract 0 (24 * m)).size = 24 * m; rw [ba_size_extract r 0 (24 * m) (by omega), hrSz]; omega
      have hBody : RunsTo 397
          { ops := mv3FnOps_85, ip := 374, codeSep := cs,
            stack := rCur :: encodeScriptNum acc :: ((ws.drop idx0).map encodeScriptNum ++ frame7),
            altStack := alt4, controlStack := .loop 373 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_85, ip := 484, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) :: r.extract 0 (24 * m) ::
                     encodeScriptNum (prodF + acc) :: ((ws.drop (63 - 8 * m)).map encodeScriptNum ++ frame7),
            altStack := alt4, controlStack := .loop 373 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        rw [hdropEq]; simp only [List.map_cons, List.cons_append]
        apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+22+(1+(1+49+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+27+(1+(1+(1+(40+(40+(40+(40+(40+(40+(1+(1+27+(1+(1+(1+(1+(1+0)))))))))))))))))))))))))))))))))))))) (by decide)
        apply rt_size hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 14 (by decide))
        apply rt_push (.direct 1) _ hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 15 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_24]
        apply rt_sub hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 16 (by decide)) (fitsNum_small _ (by change rCur.size < 256 ^ 10; omega)) (fitsNum_small 24 (by decide)) (by rw [hsub24]; exact fitsNum_small _ (by omega)); rw [hsub24]
        apply rt_split hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 17 (by decide)) (fitsNum_small _ (by omega)) (by omega); rw [hrCurSz, hpreEq, htailEq]
        apply rt_swap hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 18 (by decide))
        apply rt_toAlt hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 19 (by decide))
        apply rt_swap hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 20 (by decide))
        apply rt_toAlt hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 21 (by decide))
        apply rt_smallInt 8 hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 22 (by decide))
        apply rt_invoke cert_mv3_fn64_UNPF_FAST hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 23 (by decide)) hlk8 decode_mv3FnBody_64
          ⟨hcfg, htbl, rfl, rfl, rfl, r.extract (24 * m) (24 * (m + 1)), _, by rw [ba_size_extract r _ _ (by omega), hrSz]; omega, rfl, rfl⟩
        apply rt_push (.direct 1) _ hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 24 (by decide)) (by decide) (by decide)
        apply rt_invoke cert_mv3_fn50_COLSK hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 25 (by decide)) hlk50 decode_mv3FnBody_50
          ⟨hcfg, htbl, rfl, rfl, rfl, a, _, haC, rfl, rfl⟩
        apply rt_smallInt 2 hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 26 (by decide)); apply rt_pick hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 27 (by decide)) (fitsNum_small 2 (by decide)) rfl
        apply rt_smallInt 2 hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 28 (by decide)); apply rt_pick hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 29 (by decide)) (fitsNum_small 2 (by decide)) rfl
        apply rt_smallInt 2 hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 30 (by decide)); apply rt_pick hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 31 (by decide)) (fitsNum_small 2 (by decide)) rfl
        apply rt_smallInt 6 hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 32 (by decide)); apply rt_roll hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 33 (by decide)) (fitsNum_small 6 (by decide)) rfl
        apply rt_smallInt 10 hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 34 (by decide))
        apply rt_invoke cert_mv3_fn53_MUL_COL17_PK hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 35 (by decide)) hlk10 decode_mv3FnBody_53
          ⟨hcfg, rfl, rfl, rfl, a, x0, x1, x2, _, haC, by omega, by omega, by omega, by rw [← hw0Eq], rfl⟩
        rw [← hu0]
        apply rt_smallInt 4 hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 36 (by decide)); apply rt_roll hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 37 (by decide)) (fitsNum_small 4 (by decide)) rfl
        apply rt_add hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 38 (by decide)) (packedBound_fitsNum (by decide) hp_0) (packedBound_fitsNum (by decide) hwBd_1) (packedBound_fitsNum (by decide) hP1.1)
        apply mv3_w0_dotZc_hornerStep hcfg htbl hact1 hlk10
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 39 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 0 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 1 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 2 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 3 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 4 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 5 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 6 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 7 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 8 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 9 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 10 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 11 (by decide)) haC hM1 hP1.1 hwBd_2
        apply mv3_w0_dotZc_hornerStep hcfg htbl hact1 hlk10
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 12 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 13 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 14 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 15 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 16 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 17 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 18 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 19 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 20 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 21 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 22 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 23 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 24 (by decide)) haC hM1 hP2.1 hwBd_3
        apply mv3_w0_dotZc_hornerStep hcfg htbl hact1 hlk10
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 25 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 26 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 27 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 28 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 29 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 30 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 31 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 32 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 33 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 34 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 35 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 36 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 37 (by decide)) haC hM1 hP3.1 hwBd_4
        apply mv3_w0_dotZc_hornerStep hcfg htbl hact1 hlk10
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 38 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c10 39 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 0 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 1 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 2 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 3 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 4 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 5 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 6 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 7 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 8 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 9 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 10 (by decide)) haC hM1 hP4.1 hwBd_5
        apply mv3_w0_dotZc_hornerStep hcfg htbl hact1 hlk10
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 11 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 12 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 13 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 14 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 15 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 16 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 17 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 18 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 19 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 20 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 21 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 22 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 23 (by decide)) haC hM1 hP5.1 hwBd_6
        apply mv3_w0_dotZc_hornerStep hcfg htbl hact1 hlk10
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 24 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 25 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 26 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 27 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 28 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 29 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 30 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 31 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 32 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 33 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 34 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 35 (by decide))
          (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 36 (by decide)) haC hM1 hP6.1 hwBd_7
        apply rt_smallInt 10 hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 37 (by decide))
        apply rt_invoke cert_mv3_fn53_MUL_COL17_PK hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 38 (by decide)) hlk10 decode_mv3FnBody_53
          ⟨hcfg, rfl, rfl, rfl, a, z0, z1, z2, _, haC, by omega, by omega, by omega, by rw [← hv7Eq], rfl⟩
        rw [← huv7]
        apply rt_fromAlt hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c11 39 (by decide))
        apply rt_add hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 0 (by decide)) (packedBound_fitsNum (by decide) hpF) (packedBound_fitsNum (by omega) haccBd) (packedBound_fitsNum (by omega) hacc'P.1)
        apply rt_fromAlt hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 1 (by decide))
        apply rt_size hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 2 (by decide)); rw [hremSz]
        apply rt_not hcfg hact1 (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 3 (by decide)) (fitsNum_small (24 * m) (by omega))
        exact runsTo_refl _
      cases m with
      | zero =>
        have hemp : r.extract 0 0 = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · change (r.extract 0 0).size = 0; rw [ba_size_extract r 0 0 (by decide)]; omega
          · intro i hi; change i < (r.extract 0 0).size at hi; rw [ba_size_extract r 0 0 (by decide)] at hi; omega
        have hdrop63 : ws.drop 63 = [ws.getD 63 0] := by
          have h := mv3_w0_ws_drop_eq_cons ws 63 (by omega); rw [h, List.drop_of_length_le (by omega)]
        have hcond : (Int.ofNat (24 * 0) == 0) = true := rfl
        simp only [hcond, ↓reduceIte, Nat.mul_zero, Nat.sub_zero, hemp, hdrop63, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hBody
        refine ⟨prodF + acc, by simpa using hacc'Bd, ?_, rt_cast_cost (c1 := 397 + 1) (by decide) (runsTo_trans hBody ?_)⟩
        · simp only [show List.range 1 = [0] from rfl, List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil]; exact hunpAcc'
        · exact runsTo_until_exit _ 373 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 4 (by decide)) rfl rfl mv2_toBool_one
      | succ m' =>
        have hcond : (Int.ofNat (24 * (m' + 1)) == 0) = false := by simp [BEq.beq]; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBody
        have ⟨accFin, hFinBd, hFinUnp, hRec⟩ := ih (prodF + acc) (by omega) (by omega) hacc'Bd
        refine ⟨accFin, hFinBd, ?_, rt_cast_cost (c1 := 397 + 1 + 398 * (m' + 1)) (by omega) (runsTo_trans (runsTo_trans hBody ?_) hRec)⟩
        · rw [hFinUnp, hunpAcc']; simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons]
        · exact runsTo_until_continue _ 373 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 4 (by decide)) rfl rfl mv2_toBool_zero
  have hBegin : RunsTo 1
      { ops := mv3FnOps_85, ip := 373, codeSep := cs, stack := r :: encodeScriptNum 0 :: ((ws.drop 7).map encodeScriptNum ++ frame7),
        altStack := alt4, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 374, codeSep := cs, stack := r.extract 0 (24 * 7) :: encodeScriptNum 0 :: ((ws.drop (63 - 8 * 7)).map encodeScriptNum ++ frame7),
        altStack := alt4, controlStack := .loop 373 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [show r.extract 0 (24 * 7) = r from mv3_w0_ba_extract_full r 168 hrSz]
    exact runsTo_begin _ rfl hact (by dsimp only; rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c9 13 (by decide))
  have ⟨accFin, hFinBd, hFinUnp, hMain⟩ := hLoop 7 0 (by decide) (by decide) (by simpa using mv3_w0_packedBound_zero)
  have hFinEq : unpack17 accFin = (List.range 7).foldl (fun a j => EF3.add a (mv3W0DotZcTerm rZc eq6 j)) EF3.zero := by
    rw [hFinUnp, mv3_w0_unpack17_zero]; exact mv3_w0_foldl_ef3_add_rev (mv3W0DotZcTerm rZc eq6) (fun _ => mv2_ef3_mul_canon _ _) (List.range 7)
  have hPost : RunsTo 51
      { ops := mv3FnOps_85, ip := 485, codeSep := cs, stack := ByteArray.empty :: encodeScriptNum accFin :: encodeScriptNum (ws.getD 63 0) :: frame7,
        altStack := alt4, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 497, codeSep := cs,
        stack := sumZcB :: eq0B :: sumShB :: dotShB :: encodeEF3_24 (unpack17 accFin) :: frame7,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(21+(1+(1+(1+(1+(1+20+(1+(1+(1+(1+0))))))))))) (by decide)
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 5 (by decide))
    apply mv3_w0_unpkSk_bound hcfg htbl hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 6 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 7 (by decide)) (by decide) hFinBd
    apply rt_smallInt 3 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 8 (by decide))
    apply rt_roll hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 9 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 10 (by decide))
    apply rt_smallInt 4 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 11 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 12 (by decide)) hlk4 decode_mv3FnBody_43
      ⟨hcfg, rfl, rfl, rfl, unpack17 accFin, _, mv3_w0_unpack17_canon accFin, rfl, rfl⟩
    apply rt_fromAlt hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 13 (by decide))
    apply rt_fromAlt hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 14 (by decide))
    apply rt_fromAlt hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 15 (by decide))
    apply rt_fromAlt hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 16 (by decide))
    exact runsTo_refl _
  rw [hFinEq] at hPost
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hBegin hMain) hPost)

end CashVM.MiniVmV3Cert
