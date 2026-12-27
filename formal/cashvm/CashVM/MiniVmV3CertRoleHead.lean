import CashVM.MiniVmV3CertRoleHeadPart1

/-!
# CashVM.MiniVmV3CertRoleHead

Direct zero-`sorry` Lean 4 bytecode certification of **Phases 5–7 (`ip = 355 → 684`)** and the
master theorem **`cert_mv3_fn87_ROLE_HEAD`** for the top-level `minivm-v3` `ROLE_HEAD`
orchestrator (`mv3FnBody_87`, 684 ops, Input 0):
- **Phase 5 (`355 → 442`):** 6-bit cyclic shift sumcheck (`N_NEXT = 11` at `outerEvals[0..264)`,
  `UNP_FWD_PK` + `ACCUM_COL17_LOOP`, 7-round `SC_DEG2_WRAP`, `shEvals`, `EVAL_SHIFT_T`, shift bind)
- **Phase 6 (`442 → 593`):** 54-column witness Horner loop (`454..472`, `MUL_COL17_PK` popping
  `dig[21]..dig[0], col[31]..col[0]` from `altStack`), `roleHeadWhirClaim`, WHIR Round 0
  (`SC_DEG2_WRAP`, 6 rounds, 27-bit PoW), `a_final` (`3072 B`), WHIR Final (`SC_DEG2`, 7 rounds),
  28-bit query PoW (`CHK_POW`), and `phead` exhaustion check
- **Phase 7 (`593 → 684`):** exact `776 B` `shared` prefix verification, `SQZ_Q_VERIFY(17, 2^19)`,
  `READ_HEAD_EVAL_SLICE` (`in0[4152..7224)`), `EVAL_FINAL_MLE(k=7)`, `READ_IN1_AUX48` (`w0V`),
  final claim `mleVal * w0V = clFin`, stack drain, and acceptance (`push 1`).

Completes **90 / 90 (100.0%)** full separate-spec `OP_DEFINE` certification of shipped `minivm-v3`!
**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV3Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec CashVM.MiniVmV2Cert
open CashVM.MiniVmV3Bytes CashVM.MiniVmV3Decode CashVM.MiniVmV3Spec

/-! ## Section 0: Packed-17B Horner Helpers -/

private theorem mrh3_ef3_horner_canon (alpha : EF3) (xs : List EF3) :
    (EF3.horner alpha xs).canonical := by
  have hgo : ∀ (l : List EF3) (acc : EF3), acc.canonical →
      (l.foldl (fun a c => EF3.add (EF3.mul a alpha) c) acc).canonical := by
    intro l; induction l with
    | nil => intro acc ha; exact ha
    | cons c cs ih => intro acc _; exact ih _ (EF3.add_canonical _ _)
  exact hgo xs EF3.zero ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

private theorem mrh3_packedBound_isPack17 {M : Nat} {v : Int} (hM : M ≤ 128 * 256 ^ 16) (h : PackedBound M v) :
    IsPack17 v := by
  rcases h with ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  have hlt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  exact ⟨x0, x1, x2, by omega, by omega, by omega, rfl⟩

private theorem mrh3_unpack17EF3_canonical (v : Int) : (unpack17EF3 v).canonical := by
  unfold unpack17EF3 EF3.canonical FpCanon
  exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem mrh3_unpack17EF3_pack17 (a : EF3) (ha : a.canonical) : unpack17EF3 (pack17 a) = a := by
  rcases pack17_packedBound a ha with ⟨x0, x1, x2, hx0, hx1, hx2, heq⟩
  have hPlt : PNat < 128 * 256 ^ 16 := by decide
  have hPlt17 : PNat < 256 ^ 17 := by decide
  rw [heq, unpack17EF3_of_slots x0 x1 x2 (by omega) (by omega) (by omega),
      ← unpack17_of_packed (by omega) (by omega) (by omega), ← heq]
  exact unpack17_pack17 a ha

private theorem mrh3_packedBound_add_unpack {M1 M2 : Nat} {u v : Int} (hM : M1 + M2 ≤ 128 * 256 ^ 16)
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) :
    unpack17EF3 (u + v) = EF3.add (unpack17EF3 u) (unpack17EF3 v) := by
  rcases hu with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  rcases hv with ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩
  have hadd : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) + Int.ofNat (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2)) =
      Int.ofNat ((x0 + y0) + 256 ^ 17 * ((x1 + y1) + 256 ^ 17 * (x2 + y2))) := by
    have hnat : (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) + (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2)) =
        (x0 + y0) + 256 ^ 17 * ((x1 + y1) + 256 ^ 17 * (x2 + y2)) := by simp only [Nat.mul_add]; omega
    simpa only [Int.ofNat_eq_coe, Int.natCast_add] using congrArg Int.ofNat hnat
  rw [hadd, unpack17EF3_of_slots _ _ _ (by omega) (by omega) (by omega),
      unpack17EF3_of_slots _ _ _ (by omega) (by omega) (by omega),
      unpack17EF3_of_slots _ _ _ (by omega) (by omega) (by omega)]
  unfold EF3.add fAdd; dsimp only
  have hm : ∀ a b : Nat, Int.ofNat (a + b) % P = (Int.ofNat a % P + Int.ofNat b % P) % P := fun a b => by
    change (Int.ofNat a + Int.ofNat b) % P = _; rw [Int.add_emod]
  rw [hm x0 y0, hm x1 y1, hm x2 y2]

private theorem mrh3_mulCol17Pk_packedBound (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    PackedBound (3 * PNat * PNat) (mulCol17Pk (colsk a) b) := by
  let w1n := ((7 * a.c1) % P).toNat
  let w2n := ((7 * a.c2) % P).toNat
  have hw1 : FpCanon ((7 * a.c1) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw2 : FpCanon ((7 * a.c2) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hml : ∀ u v : Nat, u < PNat → v < PNat → u * v < PNat * PNat := fun u v hu hv => by
    have h1 : u * v ≤ (PNat - 1) * v := Nat.mul_le_mul_right v (by omega)
    have h2 : (PNat - 1) * v ≤ (PNat - 1) * (PNat - 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (PNat - 1) * (PNat - 1) < PNat * PNat := by decide
    omega
  let t0 := b.c0.toNat * a.c0.toNat + b.c1.toNat * w2n + b.c2.toNat * w1n
  let t1 := b.c0.toNat * a.c1.toNat + b.c1.toNat * a.c0.toNat + b.c2.toNat * w2n
  let t2 := b.c0.toNat * a.c2.toNat + b.c1.toNat * a.c1.toNat + b.c2.toNat * a.c0.toNat
  have h3pp : 3 * PNat * PNat = PNat * PNat + PNat * PNat + PNat * PNat := by decide
  refine ⟨t0, t1, t2, ?_, ?_, ?_, ?_⟩
  · have := hml _ _ (fpCanon_toNat_lt hb.1) (fpCanon_toNat_lt ha.1)
    have := hml _ _ (fpCanon_toNat_lt hb.2.1) (fpCanon_toNat_lt hw2)
    have := hml _ _ (fpCanon_toNat_lt hb.2.2) (fpCanon_toNat_lt hw1)
    dsimp only [t0, w1n, w2n]; rw [h3pp]; omega
  · have := hml _ _ (fpCanon_toNat_lt hb.1) (fpCanon_toNat_lt ha.2.1)
    have := hml _ _ (fpCanon_toNat_lt hb.2.1) (fpCanon_toNat_lt ha.1)
    have := hml _ _ (fpCanon_toNat_lt hb.2.2) (fpCanon_toNat_lt hw2)
    dsimp only [t1, w2n]; rw [h3pp]; omega
  · have := hml _ _ (fpCanon_toNat_lt hb.1) (fpCanon_toNat_lt ha.2.2)
    have := hml _ _ (fpCanon_toNat_lt hb.2.1) (fpCanon_toNat_lt ha.2.1)
    have := hml _ _ (fpCanon_toNat_lt hb.2.2) (fpCanon_toNat_lt ha.1)
    dsimp only [t2]; rw [h3pp]; omega
  · have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
    simp only [mulCol17Pk, colsk, pack17, t0, t1, t2, w1n, w2n, hB1, hB2]
    rw [← ofNat_toNat_eq ha.1.1, ← ofNat_toNat_eq ha.2.1.1, ← ofNat_toNat_eq ha.2.2.1,
        ← ofNat_toNat_eq hb.1.1, ← ofNat_toNat_eq hb.2.1.1, ← ofNat_toNat_eq hb.2.2.1]
    have h71 : (7 * Int.ofNat a.c1.toNat) % P = Int.ofNat ((7 * a.c1) % P).toNat := by
      rw [ofNat_toNat_eq ha.2.1.1, ofNat_toNat_eq hw1.1]
    have h72 : (7 * Int.ofNat a.c2.toNat) % P = Int.ofNat ((7 * a.c2) % P).toNat := by
      rw [ofNat_toNat_eq ha.2.2.1, ofNat_toNat_eq hw2.1]
    rw [h71, h72]
    generalize (256 ^ 17 : Nat) = B
    generalize a.c0.toNat = a0; generalize a.c1.toNat = a1; generalize a.c2.toNat = a2
    generalize ((7 * a.c1) % P).toNat = u1; generalize ((7 * a.c2) % P).toNat = u2
    generalize b.c0.toNat = y0; generalize b.c1.toNat = y1; generalize b.c2.toNat = y2
    have hnat :
        y0 * (a0 + a1 * B + a2 * (B * B)) + y1 * (u2 + a0 * B + a1 * (B * B)) + y2 * (u1 + u2 * B + a0 * (B * B)) =
        (y0 * a0 + y1 * u2 + y2 * u1) + B * ((y0 * a1 + y1 * a0 + y2 * u2) + B * (y0 * a2 + y1 * a1 + y2 * a0)) := by
      have c1 : ∀ p q r : Nat, p * (q * r) = r * (p * q) := fun p q r => by rw [← Nat.mul_assoc, Nat.mul_comm]
      have c2 : ∀ p q r : Nat, p * (q * (r * r)) = r * (r * (p * q)) := fun p q r => by
        rw [← Nat.mul_assoc, Nat.mul_comm _ (r * r), Nat.mul_assoc]
      simp only [Nat.mul_add]
      rw [c1 y0 a1 B, c2 y0 a2 B, c1 y1 a0 B, c2 y1 a1 B, c1 y2 u2 B, c2 y2 a0 B]; omega
    simpa only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul] using congrArg Int.ofNat hnat

private theorem mrh3_unpack17EF3_mulCol17Pk (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    unpack17EF3 (mulCol17Pk (colsk a) b) = EF3.mul a b := by
  rcases mrh3_mulCol17Pk_packedBound a b ha hb with ⟨x0, x1, x2, h0, h1, h2, hv⟩
  have hlt : 3 * PNat * PNat < 128 * 256 ^ 16 := by decide
  have hlt17 : 3 * PNat * PNat < 256 ^ 17 := by decide
  rw [hv, unpack17EF3_of_slots _ _ _ (by omega) (by omega) (by omega),
      ← unpack17_of_packed (by omega) (by omega) (by omega), ← hv]
  exact unpack17_mulCol17Pk a b ha hb

private theorem mrh3_hornerValid_of_packedBound (a : EF3) (ha : a.canonical) (M0 Mc : Nat)
    (hM0 : M0 ≤ 128 * 256 ^ 16) (hStep : 3 * PNat * PNat + Mc ≤ 128 * 256 ^ 16)
    (c0 : Int) (cs : List Int) (hc0 : PackedBound M0 c0) (hcs : ∀ c ∈ cs, PackedBound Mc c) :
    HornerValid a c0 cs ∧
    unpack17EF3 (hornerPack17 a c0 cs) =
      (cs.map unpack17EF3).foldl (fun acc x => EF3.add (EF3.mul acc a) x) (unpack17EF3 c0) := by
  induction cs generalizing c0 M0 with
  | nil => exact ⟨mrh3_packedBound_isPack17 hM0 hc0, rfl⟩
  | cons c rest ih =>
    have hc : PackedBound Mc c := hcs c (by simp)
    have hrest : ∀ x ∈ rest, PackedBound Mc x := fun x hx => hcs x (by simp [hx])
    have hprod := mrh3_mulCol17Pk_packedBound a (unpack17EF3 c0) ha (mrh3_unpack17EF3_canonical c0)
    have hnext := mv2_packedBound_add hprod hc
    have ⟨hV, hU⟩ := ih (3 * PNat * PNat + Mc) hStep (mulCol17Pk (colsk a) (unpack17EF3 c0) + c) hnext hrest
    refine ⟨⟨mrh3_packedBound_isPack17 hM0 hc0, packedBound_fitsNum (by omega) hc, hV⟩, ?_⟩
    simp only [hornerPack17, List.map_cons, List.foldl_cons]
    rw [hU, mrh3_packedBound_add_unpack hStep hprod hc,
        mrh3_unpack17EF3_mulCol17Pk a _ ha (mrh3_unpack17EF3_canonical c0), mv3_ef3_mul_comm]

private theorem mrh3_horner_pack17_canon (alpha : EF3) (ha : alpha.canonical) (x0 : EF3) (xs : List EF3)
    (hx0 : x0.canonical) (hxs : ∀ x ∈ xs, x.canonical) :
    HornerValid alpha (pack17 x0) (xs.map pack17) ∧
    unpack17EF3 (hornerPack17 alpha (pack17 x0) (xs.map pack17)) = EF3.horner alpha (x0 :: xs) := by
  have hcs : ∀ c ∈ xs.map pack17, PackedBound PNat c := by
    intro c hc; rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩; exact pack17_packedBound x (hxs x hx)
  have ⟨hV, hU⟩ := mrh3_hornerValid_of_packedBound alpha ha PNat PNat (by decide) (by decide)
    (pack17 x0) (xs.map pack17) (pack17_packedBound x0 hx0) hcs
  refine ⟨hV, ?_⟩
  rw [hU, mrh3_unpack17EF3_pack17 x0 hx0]
  have hmapGen : ∀ l : List EF3, (∀ x ∈ l, x.canonical) → (l.map pack17).map unpack17EF3 = l := by
    intro l hl; induction l with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons]
      rw [mrh3_unpack17EF3_pack17 y (hl y (by simp)), ih (fun z hz => hl z (by simp [hz]))]
  rw [hmapGen xs hxs]
  unfold EF3.horner; simp only [List.foldl_cons]
  have hz : EF3.add (EF3.mul EF3.zero alpha) x0 = x0 := by
    have hzm : EF3.mul EF3.zero alpha = EF3.zero := by unfold EF3.mul EF3.zero; simp
    rw [hzm]; cases x0 with | mk c0 c1 c2 =>
    unfold EF3.add EF3.zero fAdd; simp only [Int.zero_add]
    congr 1
    · exact Int.emod_eq_of_lt hx0.1.1 hx0.1.2
    · exact Int.emod_eq_of_lt hx0.2.1.1 hx0.2.1.2
    · exact Int.emod_eq_of_lt hx0.2.2.1 hx0.2.2.2
  rw [hz]

private theorem mrh3_concatBytes_chunks24 (bs : ByteArray) (off k : Nat) (hsz : off + 24 * k ≤ bs.size) :
    concatBytes ((List.range k).map (fun i => bs.extract (off + 24 * i) (off + 24 * (i + 1)))) =
      bs.extract off (off + 24 * k) := by
  induction k generalizing off with
  | zero =>
    simp only [List.range_zero, List.map_nil, concatBytes, Nat.mul_zero, Nat.add_zero]
    apply ba_ext; rw [ba_data_extract bs off off (Nat.le_refl _)]
    apply Array.toList_inj.mp; simp [ByteArray.empty, ByteArray.emptyWithCapacity]
  | succ k ih =>
    have hrange : ∀ n, List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
      intro n; induction n with
      | zero => rfl
      | succ m ihm =>
        calc List.range (m + 2) = List.range (m + 1) ++ [m + 1] := List.range_succ
          _ = (0 :: (List.range m).map (· + 1)) ++ [m + 1] := by rw [ihm]
          _ = 0 :: (List.range m ++ [m]).map (· + 1) := by simp
          _ = 0 :: (List.range (m + 1)).map (· + 1) := by rw [← List.range_succ]
    rw [hrange k, List.map_cons, List.map_map, concatBytes]
    have htail : (List.range k).map ((fun i => bs.extract (off + 24 * i) (off + 24 * (i + 1))) ∘ (· + 1)) =
        (List.range k).map (fun i => bs.extract ((off + 24) + 24 * i) ((off + 24) + 24 * (i + 1))) := by
      apply List.map_congr_left; intro i _
      dsimp only [Function.comp]
      rw [show off + 24 * (i + 1) = (off + 24) + 24 * i by omega,
          show off + 24 * (i + 1 + 1) = (off + 24) + 24 * (i + 1) by omega]
    rw [htail, ih (off + 24) (by omega), Nat.mul_zero, Nat.add_zero, Nat.mul_one]
    apply ba_ext; apply Array.toList_inj.mp
    rw [ba_data_append, Array.toList_append,
        ba_data_extract bs off (off + 24) (by omega),
        ba_data_extract bs (off + 24) (off + 24 + 24 * k) (by omega),
        ba_data_extract bs off (off + 24 * (k + 1)) (by omega)]
    simp only [Array.toList_extract, List.extract_eq_drop_take,
               show off + 24 - off = 24 by omega,
               show off + 24 + 24 * k - (off + 24) = 24 * k by omega,
               show off + 24 * (k + 1) - off = 24 + 24 * k by omega]
    have h := (List.take_add (i := 24) (j := 24 * k) (l := bs.data.toList.drop off)).symm
    rw [List.drop_drop] at h
    exact h

/-! ## Section 1: Phase 5 (`ip = 355 → 442`, 6-Bit Cyclic Shift Sumcheck) -/

theorem mv3_fn87_phase5 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (st6 gSh shEvals pRem7 outerEvals rx1 g0 rt0 shared pub96 : ByteArray)
    (alt : List ByteArray) (kBetaSh kEtaSh : Nat) (wsShift : List ScDeg2RoundWitness)
    (hst6Sz : st6.size = 32) (hgShSz : gSh.size = 24) (hgShCan : (decodeEF3_24 gSh).canonical)
    (hshSz : shEvals.size = 48) (houterSz : outerEvals.size = 1584)
    (hrxSz : rx1.size = 168)
    (hrxCan : ∀ i < 7, (decodeEF3_24 (rx1.extract (24 * i) (24 * (i + 1)))).canonical)
    (hp4Le : (gSh ++ (scDeg2Stream 0 wsShift ++ (shEvals ++ pRem7))).size ≤ 10000)
    (houterCan : ∀ i < 66, (decodeEF3_24 (outerEvals.extract (24 * i) (24 * (i + 1)))).canonical)
    (hwsLen : wsShift.length = 7)
    (haccBeta : SqzAcceptsAt kBetaSh (obsSpec st6 gSh))
    (haccEta : SqzAcceptsAt kEtaSh (sqzEfIter kBetaSh (obsSpec st6 gSh)).1)
    (hokShift :
      let r7 := sqzEfIter kBetaSh (obsSpec st6 gSh)
      let r8 := sqzEfIter kEtaSh r7.1
      let nextEvals := ((List.range 11).map (fun i =>
        decodeEF3_24 (outerEvals.extract (24 * i) (24 * (i + 1))))).reverse
      let clSh0 := EF3.add (EF3.horner r7.2 nextEvals) (EF3.mul r8.2 (decodeEF3_24 gSh))
      (scDeg2Run 0 wsShift r8.1 clSh0 ByteArray.empty).1)
    (hsh0C : (decodeEF3_24 (shEvals.extract 0 24)).canonical)
    (hsh1C : (decodeEF3_24 (shEvals.extract 24 48)).canonical)
    (hbindSh :
      let r7 := sqzEfIter kBetaSh (obsSpec st6 gSh)
      let r8 := sqzEfIter kEtaSh r7.1
      let nextEvals := ((List.range 11).map (fun i =>
        decodeEF3_24 (outerEvals.extract (24 * i) (24 * (i + 1))))).reverse
      let clSh0 := EF3.add (EF3.horner r7.2 nextEvals) (EF3.mul r8.2 (decodeEF3_24 gSh))
      let r9 := scDeg2Run 0 wsShift r8.1 clSh0 ByteArray.empty
      let shiftT := evalMinivmShiftTSpec (decodeEF3List rx1 7) (decodeEF3List r9.2.1.2.2 7)
      EF3.add (EF3.mul shiftT (decodeEF3_24 (shEvals.extract 0 24)))
              (EF3.mul r8.2 (decodeEF3_24 (shEvals.extract 24 48))) = r9.2.1.2.1) :
    let st6' := obsSpec st6 gSh
    let r7 := sqzEfIter kBetaSh st6'
    let r8 := sqzEfIter kEtaSh r7.1
    let nextEvals := ((List.range 11).map (fun i =>
      decodeEF3_24 (outerEvals.extract (24 * i) (24 * (i + 1))))).reverse
    let clSh0 := EF3.add (EF3.horner r7.2 nextEvals) (EF3.mul r8.2 (decodeEF3_24 gSh))
    let r9 := scDeg2Run 0 wsShift r8.1 clSh0 ByteArray.empty
    let st10 := obsSpec r9.2.1.1 shEvals
    ∃ c5, RunsTo c5
      { ops := mv3FnOps_87, ip := 355, codeSep := cs,
        stack := [st6, (gSh ++ (scDeg2Stream 0 wsShift ++ (shEvals ++ pRem7))), outerEvals, rx1, g0, rt0, shared, pub96],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 442, codeSep := cs,
        stack := [st10, pRem7, shEvals, r9.2.1.2.2, gSh, outerEvals, rx1, g0, rt0, shared, pub96],
        altStack := encodeEF3_24 r7.2 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let st6' := obsSpec st6 gSh
  let st7 := (sqzEfIter kBetaSh st6').1; let betaSh := (sqzEfIter kBetaSh st6').2
  let st8 := (sqzEfIter kEtaSh st7).1; let etaSh := (sqzEfIter kEtaSh st7).2
  let chunks11 := (List.range 11).map (fun i => outerEvals.extract (24 * i) (24 * (i + 1)))
  let nextEvals := ((List.range 11).map (fun i => decodeEF3_24 (outerEvals.extract (24 * i) (24 * (i + 1))))).reverse
  let hornerNext := EF3.horner betaSh nextEvals
  let clSh0 := EF3.add hornerNext (EF3.mul etaSh (decodeEF3_24 gSh))
  let st9 := (scDeg2Run 0 wsShift st8 clSh0 ByteArray.empty).2.1.1
  let clSh1 := (scDeg2Run 0 wsShift st8 clSh0 ByteArray.empty).2.1.2.1
  let ry1 := (scDeg2Run 0 wsShift st8 clSh0 ByteArray.empty).2.1.2.2
  let st10 := obsSpec st9 shEvals
  let shiftT := evalMinivmShiftTSpec (decodeEF3List rx1 7) (decodeEF3List ry1 7)
  let sh0 := decodeEF3_24 (shEvals.extract 0 24)
  let sh1 := decodeEF3_24 (shEvals.extract 24 48)
  have hst7Sz : st7.size = 32 := mrh3_sqzEfIter_st_size kBetaSh st6'
  have hst8Sz : st8.size = 32 := mrh3_sqzEfIter_st_size kEtaSh st7
  have hbetaC : betaSh.canonical := sqzEfIter_canonical kBetaSh st6' haccBeta
  have hetaC : etaSh.canonical := sqzEfIter_canonical kEtaSh st7 haccEta
  have hclSh0C : clSh0.canonical := EF3.add_canonical _ _
  have hwsNe : wsShift ≠ [] := by intro h; rw [h] at hwsLen; simp at hwsLen
  have hEmptyCan : ∀ i, 24 * (i + 1) ≤ ByteArray.empty.size → (decodeEF3_24 (ByteArray.empty.extract (24 * i) (24 * (i + 1)))).canonical :=
    fun _ hi => by simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity] at hi; omega
  have hEmptyMod : ByteArray.empty.size % 24 = 0 := by simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity]
  have hShP := mrh3_scDeg2Run_props 0 wsShift st8 clSh0 ByteArray.empty hokShift hEmptyCan hEmptyMod
  have hst9Sz : st9.size = 32 := (hShP.1 hwsNe).1
  have hclSh1C : clSh1.canonical := (hShP.1 hwsNe).2
  have hrySz : ry1.size = 168 := by have h := hShP.2.2.1; simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity, hwsLen] at h; exact h
  have hryCan : ∀ i < 7, (decodeEF3_24 (ry1.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => hShP.2.2.2 i (by rw [hrySz]; omega)
  have hsh0Sz : (shEvals.extract 0 24).size = 24 := by rw [ba_size_extract shEvals 0 24 (by decide), hshSz]; decide
  have hsh1Sz : (shEvals.extract 24 48).size = 24 := by rw [ba_size_extract shEvals 24 48 (by decide), hshSz]; decide
  have hshTCan : shiftT.canonical := by
    unfold shiftT evalMinivmShiftTSpec; dsimp only; exact EF3.mul_canonical _ _
  have hchunksCat : concatBytes chunks11 = outerEvals.extract 0 264 := by
    have h := mrh3_concatBytes_chunks24 outerEvals 0 11 (by rw [houterSz]; decide)
    simpa only [Nat.zero_add, chunks11] using h
  have hchunksSz : ∀ b ∈ chunks11, b.size = 24 := by
    intro b hb; rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
    have hil := List.mem_range.mp hi
    rw [ba_size_extract outerEvals (24 * i) (24 * (i + 1)) (by omega), houterSz]; omega
  let next0 := decodeEF3_24 (outerEvals.extract 240 264)
  let nextRest := ((List.range 10).map (fun i => decodeEF3_24 (outerEvals.extract (24 * i) (24 * (i + 1))))).reverse
  have hnextEq : nextEvals = next0 :: nextRest := by
    dsimp only [nextEvals, next0, nextRest]
    rw [show List.range 11 = List.range 10 ++ [10] from List.range_succ,
        List.map_append, List.map_singleton, List.reverse_append,
        show [decodeEF3_24 (outerEvals.extract (24 * 10) (24 * (10 + 1)))].reverse = [decodeEF3_24 (outerEvals.extract 240 264)] from rfl,
        List.singleton_append]
  have hnext0C : next0.canonical := houterCan 10 (by decide)
  have hnextRestC : ∀ x ∈ nextRest, x.canonical := by
    intro x hx; rw [List.mem_reverse] at hx; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    exact houterCan i (by have := List.mem_range.mp hi; omega)
  have ⟨hHV, hHU⟩ := mrh3_horner_pack17_canon betaSh hbetaC next0 nextRest hnext0C hnextRestC
  rw [← hnextEq] at hHU
  have hpk11Eq : chunks11.reverse.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) =
      encodeScriptNum (pack17 next0) :: (nextRest.map pack17).map encodeScriptNum := by
    dsimp only [chunks11, next0, nextRest]
    rw [show List.range 11 = List.range 10 ++ [10] from List.range_succ,
        List.map_append, List.map_singleton, List.reverse_append,
        show [outerEvals.extract (24 * 10) (24 * (10 + 1))].reverse = [outerEvals.extract 240 264] from rfl,
        List.singleton_append, List.map_cons,
        List.map_reverse (f := fun b => encodeScriptNum (pack17 (decodeEF3_24 b))),
        List.map_reverse (f := pack17), List.map_reverse (f := encodeScriptNum),
        List.map_map, List.map_map, List.map_map]
    rfl
  have hlk9 := mv3FnLookup_of_hasTable htbl mv3FnLookup_9
  have hlk47 := mv3FnLookup_of_hasTable htbl mv3FnLookup_47
  have hlk43 := mrh3_lk_small htbl 4 0x04 mv3FnBody_43 mrh3_enc_4 mv3FnLookup_43
  have hlk73 := mv3FnLookup_of_hasTable htbl mv3FnLookup_73
  have hlk64 := mrh3_lk_small htbl 8 0x08 mv3FnBody_64 mrh3_enc_8 mv3FnLookup_64
  have hlk50 := mv3FnLookup_of_hasTable htbl mv3FnLookup_50
  have hlk74 := mv3FnLookup_of_hasTable htbl mv3FnLookup_74
  have hlk42 := mrh3_lk_small htbl 9 0x09 mv3FnBody_42 mrh3_enc_9 mv3FnLookup_42
  have hlk35 := mrh3_lk_small htbl 1 0x01 mv3FnBody_35 mrh3_enc_1 mv3FnLookup_35
  have hlk38 := mrh3_lk_small htbl 2 0x02 mv3FnBody_38 mrh3_enc_2 mv3FnLookup_38
  have hlk7 := mv3FnLookup_of_hasTable htbl mv3FnLookup_7
  have hlk3 := mv3FnLookup_of_hasTable htbl mv3FnLookup_3
  have hlk82 := mv3FnLookup_of_hasTable htbl mv3FnLookup_82
  have hf0 := fitsNum_small 0 (by decide); have hf3 := fitsNum_small 3 (by decide)
  have hf4 := fitsNum_small 4 (by decide); have hf5 := fitsNum_small 5 (by decide)
  have hf7 := fitsNum_small 7 (by decide); have hf8 := fitsNum_small 8 (by decide)
  have hf9 := fitsNum_small 9 (by decide); have hf24 := fitsNum_small 24 (by decide)
  have hf48 := fitsNum_small 48 (by decide); have hf264 := fitsNum_small 264 (by decide)
  apply Exists.intro
  apply rt_push (.direct 1) (ByteArray.mk #[0x3a]) hcfg hact (ip87 355 (by decide)) (mv3Fn87_op_c8 35 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn9_SWAP_SPLIT24_OBS_SQZ hact (ip87 356 (by decide)) (mv3Fn87_op_c8 36 (by decide)) hlk9 decode_mv3FnBody_9
    ⟨hcfg, htbl, rfl, st6, gSh, scDeg2Stream 0 wsShift ++ (shEvals ++ pRem7), kBetaSh, [outerEvals, rx1, g0, rt0, shared, pub96],
     by rw [hst6Sz]; decide, hgShSz, hp4Le, haccBeta, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (ip87 357 (by decide)) (mv3Fn87_op_c8 37 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn47_SQZ_EF hact (ip87 358 (by decide)) (mv3Fn87_op_c8 38 (by decide)) hlk47 decode_mv3FnBody_47
    ⟨hcfg, rfl, rfl, kEtaSh, st7, [scDeg2Stream 0 wsShift ++ (shEvals ++ pRem7), gSh, outerEvals, rx1, g0, rt0, shared, pub96],
     by omega, haccEta, rfl, rfl, rfl⟩
  apply rt_smallInt 4 hact (ip87 359 (by decide)) (mv3Fn87_op_c8 39 (by decide))
  apply rt_invoke cert_mv3_fn43_PK_EF hact (ip87 360 (by decide)) (mv3Fn87_op_c9 0 (by decide)) hlk43 decode_mv3FnBody_43
    ⟨hcfg, rfl, rfl, rfl, etaSh, _, hetaC, rfl, rfl⟩
  apply rt_toAlt hact (ip87 361 (by decide)) (mv3Fn87_op_c9 1 (by decide))
  apply rt_smallInt 3 hact (ip87 362 (by decide)) (mv3Fn87_op_c9 2 (by decide))
  apply rt_pick hcfg hact (ip87 363 (by decide)) (mv3Fn87_op_c9 3 (by decide)) hf3 (n := 3) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x01]) hcfg hact (ip87 364 (by decide)) (mv3Fn87_op_c9 4 (by decide)) (by decide) (by decide)
  rw [← mrh3_enc_264]
  apply rt_split hcfg hact (ip87 365 (by decide)) (mv3Fn87_op_c9 5 (by decide)) hf264 (by omega)
  apply rt_drop hact (ip87 366 (by decide)) (mv3Fn87_op_c9 6 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x45]) hcfg hact (ip87 367 (by decide)) (mv3Fn87_op_c9 7 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn73_UNP_FWD_PK hact (ip87 368 (by decide)) (mv3Fn87_op_c9 8 (by decide)) hlk73 decode_mv3FnBody_73
    ⟨hcfg, rfl, rfl, chunks11, _, by simp [chunks11], hchunksSz, by simp [chunks11], rfl, by rw [hchunksCat], rfl⟩
  rw [hpk11Eq, List.cons_append]
  apply rt_smallInt 11 hact (ip87 369 (by decide)) (mv3Fn87_op_c9 9 (by decide))
  apply rt_fromAlt hact (ip87 370 (by decide)) (mv3Fn87_op_c9 10 (by decide))
  apply rt_fromAlt hact (ip87 371 (by decide)) (mv3Fn87_op_c9 11 (by decide))
  apply rt_dup hact (ip87 372 (by decide)) (mv3Fn87_op_c9 12 (by decide))
  apply rt_toAlt hact (ip87 373 (by decide)) (mv3Fn87_op_c9 13 (by decide))
  apply rt_swap hact (ip87 374 (by decide)) (mv3Fn87_op_c9 14 (by decide))
  apply rt_toAlt hact (ip87 375 (by decide)) (mv3Fn87_op_c9 15 (by decide))
  apply rt_smallInt 8 hact (ip87 376 (by decide)) (mv3Fn87_op_c9 16 (by decide))
  apply rt_invoke cert_mv3_fn64_UNPF_FAST hact (ip87 377 (by decide)) (mv3Fn87_op_c9 17 (by decide)) hlk64 decode_mv3FnBody_64
    ⟨hcfg, htbl, rfl, rfl, rfl, encodeEF3_24 betaSh, _, mrh3_encodeEF3_24_size betaSh, rfl, rfl⟩
  rw [mrh3_decodeEF3_24_encode betaSh hbetaC]
  apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (ip87 378 (by decide)) (mv3Fn87_op_c9 18 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn50_COLSK hact (ip87 379 (by decide)) (mv3Fn87_op_c9 19 (by decide)) hlk50 decode_mv3FnBody_50
    ⟨hcfg, htbl, rfl, rfl, rfl, betaSh, _, hbetaC, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x54]) hcfg hact (ip87 380 (by decide)) (mv3Fn87_op_c9 20 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn74_ACCUM_COL17_LOOP hact (ip87 381 (by decide)) (mv3Fn87_op_c9 21 (by decide)) hlk74 decode_mv3FnBody_74
    ⟨hcfg, htbl, rfl, rfl, betaSh, pack17 next0, nextRest.map pack17,
     [st8, scDeg2Stream 0 wsShift ++ (shEvals ++ pRem7), gSh, outerEvals, rx1, g0, rt0, shared, pub96],
     hbetaC, by simp [nextRest], by simp [nextRest], hHV, rfl,
     by rw [show (nextRest.map pack17).length + 1 = 11 by simp [nextRest]]; rfl, by rw [hHU]⟩
  apply rt_fromAlt hact (ip87 382 (by decide)) (mv3Fn87_op_c9 22 (by decide))
  apply rt_dup hact (ip87 383 (by decide)) (mv3Fn87_op_c9 23 (by decide))
  apply rt_toAlt hact (ip87 384 (by decide)) (mv3Fn87_op_c9 24 (by decide))
  apply rt_smallInt 8 hact (ip87 385 (by decide)) (mv3Fn87_op_c9 25 (by decide))
  apply rt_invoke cert_mv3_fn64_UNPF_FAST hact (ip87 386 (by decide)) (mv3Fn87_op_c9 26 (by decide)) hlk64 decode_mv3FnBody_64
    ⟨hcfg, htbl, rfl, rfl, rfl, encodeEF3_24 etaSh, _, mrh3_encodeEF3_24_size etaSh, rfl, rfl⟩
  rw [mrh3_decodeEF3_24_encode etaSh hetaC]
  apply rt_smallInt 8 hact (ip87 387 (by decide)) (mv3Fn87_op_c9 27 (by decide))
  apply rt_pick hcfg hact (ip87 388 (by decide)) (mv3Fn87_op_c9 28 (by decide)) hf8 (n := 8) rfl
  apply rt_smallInt 9 hact (ip87 389 (by decide)) (mv3Fn87_op_c9 29 (by decide))
  apply rt_invoke cert_mv3_fn42_UNP_EF hact (ip87 390 (by decide)) (mv3Fn87_op_c9 30 (by decide)) hlk42 decode_mv3FnBody_42
    ⟨hcfg, rfl, rfl, rfl, gSh, _, hgShSz, hgShCan, rfl, rfl⟩
  apply rt_smallInt 1 hact (ip87 391 (by decide)) (mv3Fn87_op_c9 31 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (ip87 392 (by decide)) (mv3Fn87_op_c9 32 (by decide)) hlk35 decode_mv3FnBody_35
    ⟨hcfg, htbl, rfl, rfl, rfl, etaSh, decodeEF3_24 gSh, _, hetaC, hgShCan, rfl, rfl⟩
  apply rt_smallInt 2 hact (ip87 393 (by decide)) (mv3Fn87_op_c9 33 (by decide))
  apply rt_invoke cert_mv3_fn38_ADDE hact (ip87 394 (by decide)) (mv3Fn87_op_c9 34 (by decide)) hlk38 decode_mv3FnBody_38
    ⟨hcfg, rfl, rfl, rfl, hornerNext, EF3.mul etaSh (decodeEF3_24 gSh), _, mrh3_ef3_horner_canon _ _, EF3.mul_canonical _ _, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (ip87 395 (by decide)) (mv3Fn87_op_c9 35 (by decide)) (by decide) (by decide)
  apply rt_smallInt 7 hact (ip87 396 (by decide)) (mv3Fn87_op_c9 36 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x39]) hcfg hact (ip87 397 (by decide)) (mv3Fn87_op_c9 37 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn7_SC_DEG2_WRAP hact (ip87 398 (by decide)) (mv3Fn87_op_c9 38 (by decide)) hlk7 decode_mv3FnBody_7
    ⟨hcfg, htbl, rfl, rfl, 0, wsShift, st8, shEvals ++ pRem7, clSh0, [gSh, outerEvals, rx1, g0, rt0, shared, pub96],
     by omega, by omega, hf0, by omega, hclSh0C, hokShift, rfl, by rw [hwsLen]; rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (ip87 399 (by decide)) (mv3Fn87_op_c9 39 (by decide)) (by decide) (by decide)
  rw [← mrh3_enc_48]
  apply rt_push (.direct 1) (ByteArray.mk #[0x29]) hcfg hact (ip87 400 (by decide)) (mv3Fn87_op_c10 0 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn3_SPLIT_ROLL6_OBS hact (ip87 401 (by decide)) (mv3Fn87_op_c10 1 (by decide)) hlk3 decode_mv3FnBody_3
    ⟨hcfg, htbl, rfl, rfl, rfl, 48, shEvals ++ pRem7, ry1,
     encodeScriptNum clSh1.c2, encodeScriptNum clSh1.c1, encodeScriptNum clSh1.c0, st9, [gSh, outerEvals, rx1, g0, rt0, shared, pub96],
     by rw [mrh3_ba_size_append, hshSz]; omega, hf48, by rw [hst9Sz]; decide, rfl,
     by rw [mrh3_ba_extract_left hshSz, mrh3_ba_extract_right hshSz]⟩
  apply rt_smallInt 9 hact (ip87 402 (by decide)) (mv3Fn87_op_c10 2 (by decide))
  apply rt_pick hcfg hact (ip87 403 (by decide)) (mv3Fn87_op_c10 3 (by decide)) hf9 (n := 9) rfl
  apply rt_smallInt 4 hact (ip87 404 (by decide)) (mv3Fn87_op_c10 4 (by decide))
  apply rt_pick hcfg hact (ip87 405 (by decide)) (mv3Fn87_op_c10 5 (by decide)) hf4 (n := 4) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x56]) hcfg hact (ip87 406 (by decide)) (mv3Fn87_op_c10 6 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn82_EVAL_SHIFT_T hact (ip87 407 (by decide)) (mv3Fn87_op_c10 7 (by decide)) hlk82 decode_mv3FnBody_82
    ⟨hcfg, htbl, rfl, rfl, rfl, rx1, ry1, _, hrxSz, hrySz, hrxCan, hryCan, rfl, rfl⟩
  apply rt_smallInt 5 hact (ip87 408 (by decide)) (mv3Fn87_op_c10 8 (by decide))
  apply rt_pick hcfg hact (ip87 409 (by decide)) (mv3Fn87_op_c10 9 (by decide)) hf5 (n := 5) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip87 410 (by decide)) (mv3Fn87_op_c10 10 (by decide)) (by decide) (by decide)
  rw [← mrh3_enc_24]
  apply rt_split hcfg hact (ip87 411 (by decide)) (mv3Fn87_op_c10 11 (by decide)) hf24 (by omega)
  apply rt_drop hact (ip87 412 (by decide)) (mv3Fn87_op_c10 12 (by decide))
  apply rt_smallInt 9 hact (ip87 413 (by decide)) (mv3Fn87_op_c10 13 (by decide))
  apply rt_invoke cert_mv3_fn42_UNP_EF hact (ip87 414 (by decide)) (mv3Fn87_op_c10 14 (by decide)) hlk42 decode_mv3FnBody_42
    ⟨hcfg, rfl, rfl, rfl, shEvals.extract 0 24, _, hsh0Sz, hsh0C, rfl, rfl⟩
  apply rt_smallInt 1 hact (ip87 415 (by decide)) (mv3Fn87_op_c10 15 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (ip87 416 (by decide)) (mv3Fn87_op_c10 16 (by decide)) hlk35 decode_mv3FnBody_35
    ⟨hcfg, htbl, rfl, rfl, rfl, shiftT, sh0, _, hshTCan, hsh0C, rfl, rfl⟩
  apply rt_fromAlt hact (ip87 417 (by decide)) (mv3Fn87_op_c10 17 (by decide))
  apply rt_smallInt 9 hact (ip87 418 (by decide)) (mv3Fn87_op_c10 18 (by decide))
  apply rt_invoke cert_mv3_fn42_UNP_EF hact (ip87 419 (by decide)) (mv3Fn87_op_c10 19 (by decide)) hlk42 decode_mv3FnBody_42
    ⟨hcfg, rfl, rfl, rfl, encodeEF3_24 etaSh, _, mrh3_encodeEF3_24_size etaSh,
     by rw [mrh3_decodeEF3_24_encode etaSh hetaC]; exact hetaC, rfl,
     by rw [mrh3_decodeEF3_24_encode etaSh hetaC]⟩
  apply rt_smallInt 8 hact (ip87 420 (by decide)) (mv3Fn87_op_c10 20 (by decide))
  apply rt_pick hcfg hact (ip87 421 (by decide)) (mv3Fn87_op_c10 21 (by decide)) hf8 (n := 8) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip87 422 (by decide)) (mv3Fn87_op_c10 22 (by decide)) (by decide) (by decide)
  rw [← mrh3_enc_24]
  apply rt_split hcfg hact (ip87 423 (by decide)) (mv3Fn87_op_c10 23 (by decide)) hf24 (by omega)
  rw [hshSz]
  apply rt_nip hact (ip87 424 (by decide)) (mv3Fn87_op_c10 24 (by decide))
  apply rt_smallInt 9 hact (ip87 425 (by decide)) (mv3Fn87_op_c10 25 (by decide))
  apply rt_invoke cert_mv3_fn42_UNP_EF hact (ip87 426 (by decide)) (mv3Fn87_op_c10 26 (by decide)) hlk42 decode_mv3FnBody_42
    ⟨hcfg, rfl, rfl, rfl, shEvals.extract 24 48, _, hsh1Sz, hsh1C, rfl, rfl⟩
  apply rt_smallInt 1 hact (ip87 427 (by decide)) (mv3Fn87_op_c10 27 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (ip87 428 (by decide)) (mv3Fn87_op_c10 28 (by decide)) hlk35 decode_mv3FnBody_35
    ⟨hcfg, htbl, rfl, rfl, rfl, etaSh, sh1, _, hetaC, hsh1C, rfl, rfl⟩
  apply rt_smallInt 2 hact (ip87 429 (by decide)) (mv3Fn87_op_c10 29 (by decide))
  apply rt_invoke cert_mv3_fn38_ADDE hact (ip87 430 (by decide)) (mv3Fn87_op_c10 30 (by decide)) hlk38 decode_mv3FnBody_38
    ⟨hcfg, rfl, rfl, rfl, EF3.mul shiftT sh0, EF3.mul etaSh sh1, _, EF3.mul_canonical _ _, EF3.mul_canonical _ _, rfl, rfl⟩
  apply rt_smallInt 4 hact (ip87 431 (by decide)) (mv3Fn87_op_c10 31 (by decide))
  apply rt_invoke cert_mv3_fn43_PK_EF hact (ip87 432 (by decide)) (mv3Fn87_op_c10 32 (by decide)) hlk43 decode_mv3FnBody_43
    ⟨hcfg, rfl, rfl, rfl, EF3.add (EF3.mul shiftT sh0) (EF3.mul etaSh sh1), _, EF3.add_canonical _ _, rfl, rfl⟩
  apply rt_smallInt 7 hact (ip87 433 (by decide)) (mv3Fn87_op_c10 33 (by decide))
  apply rt_roll hcfg hact (ip87 434 (by decide)) (mv3Fn87_op_c10 34 (by decide)) hf7 (n := 7) rfl
  apply rt_smallInt 7 hact (ip87 435 (by decide)) (mv3Fn87_op_c10 35 (by decide))
  apply rt_roll hcfg hact (ip87 436 (by decide)) (mv3Fn87_op_c10 36 (by decide)) hf7 (n := 7) rfl
  apply rt_smallInt 7 hact (ip87 437 (by decide)) (mv3Fn87_op_c10 37 (by decide))
  apply rt_roll hcfg hact (ip87 438 (by decide)) (mv3Fn87_op_c10 38 (by decide)) hf7 (n := 7) rfl
  apply rt_smallInt 4 hact (ip87 439 (by decide)) (mv3Fn87_op_c10 39 (by decide))
  apply rt_invoke cert_mv3_fn43_PK_EF hact (ip87 440 (by decide)) (mv3Fn87_op_c11 0 (by decide)) hlk43 decode_mv3FnBody_43
    ⟨hcfg, rfl, rfl, rfl, clSh1, _, hclSh1C, rfl, rfl⟩
  apply rt_eqVerify hact (ip87 441 (by decide)) (mv3Fn87_op_c11 1 (by decide)) (congrArg encodeEF3_24 hbindSh)
  exact runsTo_refl _

/-! ## Section 2: Phase 6 (`ip = 442 → 593`, 54-Col Horner + WHIR Round 0 & Final + PoW) -/

private theorem mv3_fn87_horner54_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (gamma : EF3) (hgammaC : gamma.canonical) (rest altBase : List ByteArray) :
    ∀ (xs : List EF3) (acc : Int),
      xs ≠ [] → xs.length ≤ 64 → (∀ x ∈ xs, x.canonical) →
      PackedBound (3 * PNat * PNat + PNat) acc →
      ∃ accFin : Int,
        PackedBound (3 * PNat * PNat + PNat) accFin ∧
        unpack17EF3 accFin = xs.foldl (fun a c => EF3.add (EF3.mul a gamma) c) (unpack17EF3 acc) ∧
        RunsTo (45 * xs.length)
          { ops := mv3FnOps_87, ip := 455, codeSep := cs,
            stack := encodeScriptNum acc :: encodeScriptNum (Int.ofNat xs.length) ::
                     encodeScriptNum (colsk gamma).2.2 :: encodeScriptNum (colsk gamma).2.1 ::
                     encodeScriptNum (colsk gamma).1 :: rest,
            altStack := xs.map (fun x => encodeScriptNum (pack17 x)) ++ altBase,
            controlStack := .loop 454 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_87, ip := 473, codeSep := cs,
            stack := encodeScriptNum accFin :: encodeScriptNum (Int.ofNat 0) ::
                     encodeScriptNum (colsk gamma).2.2 :: encodeScriptNum (colsk gamma).2.1 ::
                     encodeScriptNum (colsk gamma).1 :: rest,
            altStack := altBase, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 454 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk53 := mrh3_lk_small htbl 10 0x0a mv3FnBody_53 mrh3_enc_10 mv3FnLookup_53
  have hf3 := fitsNum_small 3 (by decide); have hf4 := fitsNum_small 4 (by decide)
  have hMlt : 3 * PNat * PNat + PNat < 128 * 256 ^ 16 := by decide
  have h3Plt : 3 * PNat * PNat < 128 * 256 ^ 16 := by decide
  have hPlt : PNat < 128 * 256 ^ 16 := by decide
  intro xs; induction xs with
  | nil => intro _ hne; exact absurd rfl hne
  | cons x rem ih =>
    intro acc _ hlen hxsC haccBd
    have hxC : x.canonical := hxsC x (by simp)
    rcases haccBd with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
    let curEF : EF3 := ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
    have hcurEq : unpack17EF3 (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) = curEF :=
      unpack17EF3_of_slots a0 a1 a2 (by omega) (by omega) (by omega)
    have hcurC : curEF.canonical := by rw [← hcurEq]; exact mrh3_unpack17EF3_canonical _
    let prod := mulCol17Pk (colsk gamma) curEF
    let acc' := prod + pack17 x
    have hprodBd : PackedBound (3 * PNat * PNat) prod := mrh3_mulCol17Pk_packedBound gamma curEF hgammaC hcurC
    have hacc'Bd : PackedBound (3 * PNat * PNat + PNat) acc' := mv2_packedBound_add hprodBd (pack17_packedBound x hxC)
    have hacc'U : unpack17EF3 acc' = EF3.add (EF3.mul curEF gamma) x := by
      dsimp only [acc', prod]
      rw [mrh3_packedBound_add_unpack (by omega) hprodBd (pack17_packedBound x hxC),
          mrh3_unpack17EF3_mulCol17Pk gamma curEF hgammaC hcurC, mrh3_unpack17EF3_pack17 x hxC, mv3_ef3_mul_comm]
    have hfLen := fitsNum_small (rem.length + 1) (by simp only [List.length_cons] at hlen; omega)
    have hfRem := fitsNum_small rem.length (by simp only [List.length_cons] at hlen; omega)
    have hStepPre : RunsTo 44
        { ops := mv3FnOps_87, ip := 455, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) ::
                   encodeScriptNum (Int.ofNat (rem.length + 1)) ::
                   encodeScriptNum (colsk gamma).2.2 :: encodeScriptNum (colsk gamma).2.1 ::
                   encodeScriptNum (colsk gamma).1 :: rest,
          altStack := encodeScriptNum (pack17 x) :: (rem.map (fun y => encodeScriptNum (pack17 y)) ++ altBase),
          controlStack := .loop 454 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_87, ip := 472, codeSep := cs,
          stack := encodeBool (rem.length == 0) :: encodeScriptNum acc' :: encodeScriptNum (Int.ofNat rem.length) ::
                   encodeScriptNum (colsk gamma).2.2 :: encodeScriptNum (colsk gamma).2.1 ::
                   encodeScriptNum (colsk gamma).1 :: rest,
          altStack := rem.map (fun y => encodeScriptNum (pack17 y)) ++ altBase,
          controlStack := .loop 454 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+27+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))))) (by decide)
      apply rt_smallInt 4 hactL (ip87 455 (by decide)) (mv3Fn87_op_c11 15 (by decide))
      apply rt_pick hcfg hactL (ip87 456 (by decide)) (mv3Fn87_op_c11 16 (by decide)) hf4 (n := 4) rfl
      apply rt_smallInt 4 hactL (ip87 457 (by decide)) (mv3Fn87_op_c11 17 (by decide))
      apply rt_pick hcfg hactL (ip87 458 (by decide)) (mv3Fn87_op_c11 18 (by decide)) hf4 (n := 4) rfl
      apply rt_smallInt 4 hactL (ip87 459 (by decide)) (mv3Fn87_op_c11 19 (by decide))
      apply rt_pick hcfg hactL (ip87 460 (by decide)) (mv3Fn87_op_c11 20 (by decide)) hf4 (n := 4) rfl
      apply rt_smallInt 3 hactL (ip87 461 (by decide)) (mv3Fn87_op_c11 21 (by decide))
      apply rt_roll hcfg hactL (ip87 462 (by decide)) (mv3Fn87_op_c11 22 (by decide)) hf3 (n := 3) rfl
      apply rt_smallInt 10 hactL (ip87 463 (by decide)) (mv3Fn87_op_c11 23 (by decide))
      apply rt_invoke cert_mv3_fn53_MUL_COL17_PK hactL (ip87 464 (by decide)) (mv3Fn87_op_c11 24 (by decide)) hlk53 decode_mv3FnBody_53
        ⟨hcfg, rfl, rfl, rfl, gamma, a0, a1, a2, _, hgammaC, by omega, by omega, by omega, rfl, rfl⟩
      apply rt_fromAlt hactL (ip87 465 (by decide)) (mv3Fn87_op_c11 25 (by decide))
      apply rt_add hcfg hactL (ip87 466 (by decide)) (mv3Fn87_op_c11 26 (by decide))
        (mv3_fitsNum_packedBound h3Plt hprodBd)
        (mv3_fitsNum_packedBound hPlt (pack17_packedBound x hxC))
        (mv3_fitsNum_packedBound hMlt hacc'Bd)
      apply rt_swap hactL (ip87 467 (by decide)) (mv3Fn87_op_c11 27 (by decide))
      apply rt_1sub hcfg hactL (ip87 468 (by decide)) (mv3Fn87_op_c11 28 (by decide)) hfLen (by rw [mrh3_ofNat_succ_sub_one]; exact hfRem)
      rw [mrh3_ofNat_succ_sub_one]
      apply rt_swap hactL (ip87 469 (by decide)) (mv3Fn87_op_c11 29 (by decide))
      apply rt_over hactL (ip87 470 (by decide)) (mv3Fn87_op_c11 30 (by decide))
      apply rt_not hcfg hactL (ip87 471 (by decide)) (mv3Fn87_op_c11 31 (by decide)) hfRem
      rw [mrh3_encodeNotInt_nat rem.length]
      exact runsTo_refl _
    cases rem with
    | nil =>
      refine ⟨acc', hacc'Bd, ?_, ?_⟩
      · simp only [List.foldl_cons, List.foldl_nil]; rw [hcurEq]; exact hacc'U
      · exact rt_cast_cost (by simp) (runsTo_trans hStepPre (mrh3_until_true hactL (ip87 472 (by decide)) (mv3Fn87_op_c11 32 (by decide))))
    | cons y ys =>
      have hF : ((y :: ys).length == 0) = false := rfl
      rw [hF] at hStepPre
      obtain ⟨accFin, hFinBd, hFinU, hRest⟩ := ih acc' (List.cons_ne_nil _ _)
        (by simp only [List.length_cons] at hlen ⊢; omega) (fun z hz => hxsC z (by simp [hz])) hacc'Bd
      refine ⟨accFin, hFinBd, ?_, ?_⟩
      · simp only [List.foldl_cons]; rw [hFinU, hacc'U, hcurEq]; rfl
      · exact rt_cast_cost (by simp only [List.length_cons]; omega)
          (runsTo_trans (runsTo_trans hStepPre (mrh3_until_false hactL (ip87 472 (by decide)) (mv3Fn87_op_c11 32 (by decide)))) hRest)

theorem mv3_fn87_phase6 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (st10 shEvals ry1 gSh outerEvals rx1 g0 rt0 shared pub96 aFinal qNonce8 : ByteArray)
    (alpha betaSh : EF3) (alt : List ByteArray) (kGamma kEta : Nat)
    (wsWhir0 wsWhirFin : List ScDeg2RoundWitness)
    (hst10Sz : st10.size = 32) (hshSz : shEvals.size = 48) (hgShSz : gSh.size = 24)
    (hg0Sz : g0.size = 24) (houterSz : outerEvals.size = 1584)
    (haFinSz : aFinal.size = 3072) (hqNoSz : qNonce8.size = 8)
    (houterCan : ∀ i < 66, (decodeEF3_24 (outerEvals.extract (24 * i) (24 * (i + 1)))).canonical)
    (hsh0C : (decodeEF3_24 (shEvals.extract 0 24)).canonical)
    (hsh1C : (decodeEF3_24 (shEvals.extract 24 48)).canonical)
    (hgShCan : (decodeEF3_24 gSh).canonical) (hg0Can : (decodeEF3_24 g0).canonical)
    (haccGamma : SqzAcceptsAt kGamma st10)
    (haccEta : SqzAcceptsAt kEta (sqzEfIter kGamma st10).1)
    (hw0Len : wsWhir0.length = 6) (hwFinLen : wsWhirFin.length = 7)
    (hokW0 :
      let r11 := sqzEfIter kGamma st10
      let r12 := sqzEfIter kEta r11.1
      let trace54 := ((List.range 54).map (fun i =>
        decodeEF3_24 (outerEvals.extract (288 + 24 * i) (288 + 24 * (i + 1))))).reverse
      let clW0 := roleHeadWhirClaim (EF3.horner r11.2 trace54) (decodeEF3_24 (shEvals.extract 0 24))
        (decodeEF3_24 g0) (decodeEF3_24 (outerEvals.extract 264 288))
        (decodeEF3_24 gSh) (decodeEF3_24 (shEvals.extract 24 48)) r12.2
      (scDeg2Run 32 wsWhir0 r12.1 clW0 ByteArray.empty).1)
    (hokWFin :
      let r11 := sqzEfIter kGamma st10
      let r12 := sqzEfIter kEta r11.1
      let trace54 := ((List.range 54).map (fun i =>
        decodeEF3_24 (outerEvals.extract (288 + 24 * i) (288 + 24 * (i + 1))))).reverse
      let clW0 := roleHeadWhirClaim (EF3.horner r11.2 trace54) (decodeEF3_24 (shEvals.extract 0 24))
        (decodeEF3_24 g0) (decodeEF3_24 (outerEvals.extract 264 288))
        (decodeEF3_24 gSh) (decodeEF3_24 (shEvals.extract 24 48)) r12.2
      let r13 := scDeg2Run 32 wsWhir0 r12.1 clW0 ByteArray.empty
      (scDeg2Run 0 wsWhirFin (obsSpec r13.2.1.1 aFinal) r13.2.1.2.1 ByteArray.empty).1)
    (hpow :
      let r11 := sqzEfIter kGamma st10
      let r12 := sqzEfIter kEta r11.1
      let trace54 := ((List.range 54).map (fun i =>
        decodeEF3_24 (outerEvals.extract (288 + 24 * i) (288 + 24 * (i + 1))))).reverse
      let clW0 := roleHeadWhirClaim (EF3.horner r11.2 trace54) (decodeEF3_24 (shEvals.extract 0 24))
        (decodeEF3_24 g0) (decodeEF3_24 (outerEvals.extract 264 288))
        (decodeEF3_24 gSh) (decodeEF3_24 (shEvals.extract 24 48)) r12.2
      let r13 := scDeg2Run 32 wsWhir0 r12.1 clW0 ByteArray.empty
      let r15 := scDeg2Run 0 wsWhirFin (obsSpec r13.2.1.1 aFinal) r13.2.1.2.1 ByteArray.empty
      chkPowValid r15.2.1.1 qNonce8 16) :
    let r11 := sqzEfIter kGamma st10
    let r12 := sqzEfIter kEta r11.1
    let trace54 := ((List.range 54).map (fun i =>
      decodeEF3_24 (outerEvals.extract (288 + 24 * i) (288 + 24 * (i + 1))))).reverse
    let clW0 := roleHeadWhirClaim (EF3.horner r11.2 trace54) (decodeEF3_24 (shEvals.extract 0 24))
      (decodeEF3_24 g0) (decodeEF3_24 (outerEvals.extract 264 288))
      (decodeEF3_24 gSh) (decodeEF3_24 (shEvals.extract 24 48)) r12.2
    let r13 := scDeg2Run 32 wsWhir0 r12.1 clW0 ByteArray.empty
    let r15 := scDeg2Run 0 wsWhirFin (obsSpec r13.2.1.1 aFinal) r13.2.1.2.1 ByteArray.empty
    let st16 := chkPowNext r15.2.1.1 qNonce8
    ∃ c6, RunsTo c6
      { ops := mv3FnOps_87, ip := 442, codeSep := cs,
        stack := [st10, (scDeg2Stream 32 wsWhir0 ++ (aFinal ++ (scDeg2Stream 0 wsWhirFin ++ qNonce8))),
                  shEvals, ry1, gSh, outerEvals, rx1, g0, rt0, shared, pub96],
        altStack := encodeEF3_24 betaSh :: trace54.map (fun x => encodeScriptNum (pack17 x)) ++ encodeEF3_24 alpha :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 593, codeSep := cs,
        stack := [st16, r15.2.1.2.2,
                  encodeScriptNum r15.2.1.2.1.c2, encodeScriptNum r15.2.1.2.1.c1, encodeScriptNum r15.2.1.2.1.c0,
                  r13.2.1.2.2, ry1, rx1, rt0, shared, pub96],
        altStack := encodeEF3_24 r12.2 :: encodeEF3_24 r11.2 :: encodeEF3_24 betaSh :: encodeEF3_24 alpha :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let pRem7 := scDeg2Stream 32 wsWhir0 ++ (aFinal ++ (scDeg2Stream 0 wsWhirFin ++ qNonce8))
  let st11 := (sqzEfIter kGamma st10).1; let gamma := (sqzEfIter kGamma st10).2
  let st12 := (sqzEfIter kEta st11).1; let eta := (sqzEfIter kEta st11).2
  let trace54 := ((List.range 54).map (fun i =>
    decodeEF3_24 (outerEvals.extract (288 + 24 * i) (288 + 24 * (i + 1))))).reverse
  let hornerTr := EF3.horner gamma trace54
  let sh0 := decodeEF3_24 (shEvals.extract 0 24)
  let sh1 := decodeEF3_24 (shEvals.extract 24 48)
  let outer11 := decodeEF3_24 (outerEvals.extract 264 288)
  let clW0 := roleHeadWhirClaim hornerTr sh0 (decodeEF3_24 g0) outer11 (decodeEF3_24 gSh) sh1 eta
  let st13 := (scDeg2Run 32 wsWhir0 st12 clW0 ByteArray.empty).2.1.1
  let clW1 := (scDeg2Run 32 wsWhir0 st12 clW0 ByteArray.empty).2.1.2.1
  let alphas0 := (scDeg2Run 32 wsWhir0 st12 clW0 ByteArray.empty).2.1.2.2
  let st14 := obsSpec st13 aFinal
  let st15 := (scDeg2Run 0 wsWhirFin st14 clW1 ByteArray.empty).2.1.1
  let clFin := (scDeg2Run 0 wsWhirFin st14 clW1 ByteArray.empty).2.1.2.1
  let alphaFin := (scDeg2Run 0 wsWhirFin st14 clW1 ByteArray.empty).2.1.2.2
  have hst11Sz : st11.size = 32 := mrh3_sqzEfIter_st_size kGamma st10
  have hst12Sz : st12.size = 32 := mrh3_sqzEfIter_st_size kEta st11
  have hgammaC : gamma.canonical := sqzEfIter_canonical kGamma st10 haccGamma
  have hetaC : eta.canonical := sqzEfIter_canonical kEta st11 haccEta
  have hclW0C : clW0.canonical := EF3.add_canonical _ _
  have htr54C : ∀ x ∈ trace54, x.canonical := by
    intro x hx; rw [List.mem_reverse] at hx; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    have hil := List.mem_range.mp hi
    have h12 := houterCan (12 + i) (by omega)
    simpa only [show 24 * (12 + i) = 288 + 24 * i by omega, show 24 * (12 + i + 1) = 288 + 24 * (i + 1) by omega] using h12
  have hout11C : outer11.canonical := houterCan 11 (by decide)
  have hsh0Sz : (shEvals.extract 0 24).size = 24 := by rw [ba_size_extract shEvals 0 24 (by decide), hshSz]; decide
  have hsh1Sz : (shEvals.extract 24 48).size = 24 := by rw [ba_size_extract shEvals 24 48 (by decide), hshSz]; decide
  have hw0Ne : wsWhir0 ≠ [] := by intro h; rw [h] at hw0Len; simp at hw0Len
  have hwFinNe : wsWhirFin ≠ [] := by intro h; rw [h] at hwFinLen; simp at hwFinLen
  have hEmptyCan : ∀ i, 24 * (i + 1) ≤ ByteArray.empty.size → (decodeEF3_24 (ByteArray.empty.extract (24 * i) (24 * (i + 1)))).canonical :=
    fun _ hi => by simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity] at hi; omega
  have hEmptyMod : ByteArray.empty.size % 24 = 0 := by simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity]
  have hpW0 := mrh3_scDeg2Run_props 32 wsWhir0 st12 clW0 ByteArray.empty hokW0 hEmptyCan hEmptyMod
  have hst13Sz : st13.size = 32 := (hpW0.1 hw0Ne).1
  have hclW1C : clW1.canonical := (hpW0.1 hw0Ne).2
  have hst14Sz : st14.size = 32 := sha256_size _
  have hpWFin := mrh3_scDeg2Run_props 0 wsWhirFin st14 clW1 ByteArray.empty hokWFin hEmptyCan hEmptyMod
  have hst15Sz : st15.size = 32 := (hpWFin.1 hwFinNe).1
  have hqExt0 : qNonce8.extract 0 8 = qNonce8 := by rw [← hqNoSz, mrh3_ba_extract_full]
  have hqExt8 : qNonce8.extract 8 qNonce8.size = ByteArray.empty := by
    apply ba_ext; rw [hqNoSz, ba_data_extract qNonce8 8 8 (Nat.le_refl _)]
    apply Array.toList_inj.mp; simp [ByteArray.empty, ByteArray.emptyWithCapacity]
  have h0Bd : PackedBound (3 * PNat * PNat + PNat) 0 := ⟨0, 0, 0, by decide, by decide, by decide, rfl⟩
  obtain ⟨acc54, hacc54Bd, hacc54U, hH54⟩ := mv3_fn87_horner54_loop tx idx cfg fn hcfg htbl cs ctrl hact gamma hgammaC
    [encodeEF3_24 betaSh, encodeEF3_24 gamma, st11, pRem7, shEvals, ry1, gSh, outerEvals, rx1, g0, rt0, shared, pub96]
    (encodeEF3_24 alpha :: alt) trace54 0 (by simp [trace54]) (by simp [trace54]) htr54C h0Bd
  have hacc54U' : unpack17EF3 acc54 = hornerTr := by
    rw [hacc54U]
    have h0U : unpack17EF3 0 = EF3.zero := by
      have h := mrh3_unpack17EF3_pack17 EF3.zero ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
      simpa [mv3_pack17_zero] using h
    rw [h0U]; rfl
  rcases hacc54Bd with ⟨f0, f1, f2, hf0', hf1', hf2', hacc54Eq⟩
  have hMlt : 3 * PNat * PNat + PNat < 128 * 256 ^ 16 := by decide
  have hfSlots : (⟨Int.ofNat f0 % P, Int.ofNat f1 % P, Int.ofNat f2 % P⟩ : EF3) = hornerTr := by
    rw [← unpack17EF3_of_slots f0 f1 f2 (by omega) (by omega) (by omega), ← hacc54Eq]; exact hacc54U'
  have hfc0 : Int.ofNat f0 % P = hornerTr.c0 := congrArg EF3.c0 hfSlots
  have hfc1 : Int.ofNat f1 % P = hornerTr.c1 := congrArg EF3.c1 hfSlots
  have hfc2 : Int.ofNat f2 % P = hornerTr.c2 := congrArg EF3.c2 hfSlots
  have hlk47 := mv3FnLookup_of_hasTable htbl mv3FnLookup_47
  have hlk43 := mrh3_lk_small htbl 4 0x04 mv3FnBody_43 mrh3_enc_4 mv3FnLookup_43
  have hlk64 := mrh3_lk_small htbl 8 0x08 mv3FnBody_64 mrh3_enc_8 mv3FnLookup_64
  have hlk50 := mv3FnLookup_of_hasTable htbl mv3FnLookup_50
  have hlk58 := mrh3_lk_small htbl 7 0x07 mv3FnBody_58 mrh3_enc_7 mv3FnLookup_58
  have hlk42 := mrh3_lk_small htbl 9 0x09 mv3FnBody_42 mrh3_enc_9 mv3FnLookup_42
  have hlk12 := mv3FnLookup_of_hasTable htbl mv3FnLookup_12
  have hlk38 := mrh3_lk_small htbl 2 0x02 mv3FnBody_38 mrh3_enc_2 mv3FnLookup_38
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  have hlk35 := mrh3_lk_small htbl 1 0x01 mv3FnBody_35 mrh3_enc_1 mv3FnLookup_35
  have hlk7 := mv3FnLookup_of_hasTable htbl mv3FnLookup_7
  have hlk3 := mv3FnLookup_of_hasTable htbl mv3FnLookup_3
  have hlk79 := mv3FnLookup_of_hasTable htbl mv3FnLookup_79
  have hlk48 := mv3FnLookup_of_hasTable htbl mv3FnLookup_48
  have hf0 := fitsNum_small 0 (by decide); have hf3 := fitsNum_small 3 (by decide)
  have hf5 := fitsNum_small 5 (by decide); have hf6 := fitsNum_small 6 (by decide)
  have hf7 := fitsNum_small 7 (by decide); have hf8 := fitsNum_small 8 (by decide)
  have hf11 := fitsNum_small 11 (by decide); have hf13 := fitsNum_small 13 (by decide)
  have hf14 := fitsNum_small 14 (by decide); have hf16 := fitsNum_small 16 (by decide)
  have hf24 := fitsNum_small 24 (by decide); have hf32 := fitsNum_small 32 (by decide)
  have hf264 := fitsNum_small 264 (by decide); have hf3072 := fitsNum_small 3072 (by decide)
  have htrLen : trace54.length = 54 := by simp [trace54]
  rw [htrLen] at hH54
  have hP6Pre : ∃ c, RunsTo c
      { ops := mv3FnOps_87, ip := 442, codeSep := cs,
        stack := [st10, pRem7, shEvals, ry1, gSh, outerEvals, rx1, g0, rt0, shared, pub96],
        altStack := encodeEF3_24 betaSh :: trace54.map (fun x => encodeScriptNum (pack17 x)) ++ encodeEF3_24 alpha :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 455, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum (Int.ofNat 54) ::
                 encodeScriptNum (colsk gamma).2.2 :: encodeScriptNum (colsk gamma).2.1 ::
                 encodeScriptNum (colsk gamma).1 ::
                 encodeEF3_24 betaSh :: encodeEF3_24 gamma :: st11 :: pRem7 :: shEvals :: ry1 ::
                 gSh :: outerEvals :: rx1 :: g0 :: rt0 :: shared :: pub96 :: [],
        altStack := trace54.map (fun x => encodeScriptNum (pack17 x)) ++ encodeEF3_24 alpha :: alt,
        controlStack := .loop 454 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply Exists.intro
    apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (ip87 442 (by decide)) (mv3Fn87_op_c11 2 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn47_SQZ_EF hact (ip87 443 (by decide)) (mv3Fn87_op_c11 3 (by decide)) hlk47 decode_mv3FnBody_47
      ⟨hcfg, rfl, rfl, kGamma, st10, [pRem7, shEvals, ry1, gSh, outerEvals, rx1, g0, rt0, shared, pub96], by omega, haccGamma, rfl, rfl, rfl⟩
    apply rt_smallInt 4 hact (ip87 444 (by decide)) (mv3Fn87_op_c11 4 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (ip87 445 (by decide)) (mv3Fn87_op_c11 5 (by decide)) hlk43 decode_mv3FnBody_43
      ⟨hcfg, rfl, rfl, rfl, gamma, _, hgammaC, rfl, rfl⟩
    apply rt_fromAlt hact (ip87 446 (by decide)) (mv3Fn87_op_c11 6 (by decide))
    apply rt_over hact (ip87 447 (by decide)) (mv3Fn87_op_c11 7 (by decide))
    apply rt_smallInt 8 hact (ip87 448 (by decide)) (mv3Fn87_op_c11 8 (by decide))
    apply rt_invoke cert_mv3_fn64_UNPF_FAST hact (ip87 449 (by decide)) (mv3Fn87_op_c11 9 (by decide)) hlk64 decode_mv3FnBody_64
      ⟨hcfg, htbl, rfl, rfl, rfl, encodeEF3_24 gamma, _, mrh3_encodeEF3_24_size gamma, rfl, rfl⟩
    rw [mrh3_decodeEF3_24_encode gamma hgammaC]
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (ip87 450 (by decide)) (mv3Fn87_op_c11 10 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn50_COLSK hact (ip87 451 (by decide)) (mv3Fn87_op_c11 11 (by decide)) hlk50 decode_mv3FnBody_50
      ⟨hcfg, htbl, rfl, rfl, rfl, gamma, _, hgammaC, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x36]) hcfg hact (ip87 452 (by decide)) (mv3Fn87_op_c11 12 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_54]
    apply rt_push .op0 ByteArray.empty hcfg hact (ip87 453 (by decide)) (mv3Fn87_op_c11 13 (by decide)) (by decide) (by decide)
    apply mrh3_rt_begin hact (ip87 454 (by decide)) (mv3Fn87_op_c11 14 (by decide))
    exact runsTo_refl _
  have hP6Post : ∃ c, RunsTo c
      { ops := mv3FnOps_87, ip := 473, codeSep := cs,
        stack := encodeScriptNum acc54 :: encodeScriptNum (Int.ofNat 0) ::
                 encodeScriptNum (colsk gamma).2.2 :: encodeScriptNum (colsk gamma).2.1 ::
                 encodeScriptNum (colsk gamma).1 ::
                 encodeEF3_24 betaSh :: encodeEF3_24 gamma :: st11 :: pRem7 :: shEvals :: ry1 ::
                 gSh :: outerEvals :: rx1 :: g0 :: rt0 :: shared :: pub96 :: [],
        altStack := encodeEF3_24 alpha :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 593, codeSep := cs,
        stack := [chkPowNext st15 qNonce8, alphaFin,
                  encodeScriptNum clFin.c2, encodeScriptNum clFin.c1, encodeScriptNum clFin.c0,
                  alphas0, ry1, rx1, rt0, shared, pub96],
        altStack := encodeEF3_24 eta :: encodeEF3_24 gamma :: encodeEF3_24 betaSh :: encodeEF3_24 alpha :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply Exists.intro
    apply rt_nip hact (ip87 473 (by decide)) (mv3Fn87_op_c11 33 (by decide))
    apply rt_nip hact (ip87 474 (by decide)) (mv3Fn87_op_c11 34 (by decide))
    apply rt_nip hact (ip87 475 (by decide)) (mv3Fn87_op_c11 35 (by decide))
    apply rt_nip hact (ip87 476 (by decide)) (mv3Fn87_op_c11 36 (by decide))
    apply rt_rot hact (ip87 477 (by decide)) (mv3Fn87_op_c11 37 (by decide))
    apply rt_rot hact (ip87 478 (by decide)) (mv3Fn87_op_c11 38 (by decide))
    apply rt_toAlt hact (ip87 479 (by decide)) (mv3Fn87_op_c11 39 (by decide))
    apply rt_toAlt hact (ip87 480 (by decide)) (mv3Fn87_op_c12 0 (by decide))
    apply rt_swap hact (ip87 481 (by decide)) (mv3Fn87_op_c12 1 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (ip87 482 (by decide)) (mv3Fn87_op_c12 2 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn47_SQZ_EF hact (ip87 483 (by decide)) (mv3Fn87_op_c12 3 (by decide)) hlk47 decode_mv3FnBody_47
      ⟨hcfg, rfl, rfl, kEta, st11, _, by omega, haccEta, rfl, rfl, rfl⟩
    apply rt_smallInt 4 hact (ip87 484 (by decide)) (mv3Fn87_op_c12 4 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (ip87 485 (by decide)) (mv3Fn87_op_c12 5 (by decide)) hlk43 decode_mv3FnBody_43
      ⟨hcfg, rfl, rfl, rfl, eta, _, hetaC, rfl, rfl⟩
    apply rt_toAlt hact (ip87 486 (by decide)) (mv3Fn87_op_c12 6 (by decide))
    apply rt_swap hact (ip87 487 (by decide)) (mv3Fn87_op_c12 7 (by decide))
    apply rt_smallInt 7 hact (ip87 488 (by decide)) (mv3Fn87_op_c12 8 (by decide))
    apply rt_invoke cert_mv3_fn58_UNPK_SK hact (ip87 489 (by decide)) (mv3Fn87_op_c12 9 (by decide)) hlk58 decode_mv3FnBody_58
      ⟨hcfg, rfl, rfl, rfl, f0, f1, f2, _, by omega, by omega, by omega, by rw [hacc54Eq], rfl⟩
    rw [hfc0, hfc1, hfc2]
    apply rt_fromAlt hact (ip87 490 (by decide)) (mv3Fn87_op_c12 10 (by decide))
    apply rt_dup hact (ip87 491 (by decide)) (mv3Fn87_op_c12 11 (by decide))
    apply rt_toAlt hact (ip87 492 (by decide)) (mv3Fn87_op_c12 12 (by decide))
    apply rt_smallInt 8 hact (ip87 493 (by decide)) (mv3Fn87_op_c12 13 (by decide))
    apply rt_invoke cert_mv3_fn64_UNPF_FAST hact (ip87 494 (by decide)) (mv3Fn87_op_c12 14 (by decide)) hlk64 decode_mv3FnBody_64
      ⟨hcfg, htbl, rfl, rfl, rfl, encodeEF3_24 eta, _, mrh3_encodeEF3_24_size eta, rfl, rfl⟩
    rw [mrh3_decodeEF3_24_encode eta hetaC]
    apply rt_smallInt 8 hact (ip87 495 (by decide)) (mv3Fn87_op_c12 15 (by decide))
    apply rt_pick hcfg hact (ip87 496 (by decide)) (mv3Fn87_op_c12 16 (by decide)) hf8 (n := 8) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip87 497 (by decide)) (mv3Fn87_op_c12 17 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_24]
    apply rt_split hcfg hact (ip87 498 (by decide)) (mv3Fn87_op_c12 18 (by decide)) hf24 (by omega)
    rw [hshSz]
    apply rt_nip hact (ip87 499 (by decide)) (mv3Fn87_op_c12 19 (by decide))
    apply rt_smallInt 9 hact (ip87 500 (by decide)) (mv3Fn87_op_c12 20 (by decide))
    apply rt_invoke cert_mv3_fn42_UNP_EF hact (ip87 501 (by decide)) (mv3Fn87_op_c12 21 (by decide)) hlk42 decode_mv3FnBody_42
      ⟨hcfg, rfl, rfl, rfl, shEvals.extract 24 48, _, hsh1Sz, hsh1C, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x23]) hcfg hact (ip87 502 (by decide)) (mv3Fn87_op_c12 22 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn12_MULE_DUP3 hact (ip87 503 (by decide)) (mv3Fn87_op_c12 23 (by decide)) hlk12 decode_mv3FnBody_12
      ⟨hcfg, htbl, rfl, rfl, rfl, eta, sh1, _, hetaC, hsh1C, rfl, rfl⟩
    apply rt_smallInt 13 hact (ip87 504 (by decide)) (mv3Fn87_op_c12 24 (by decide))
    apply rt_pick hcfg hact (ip87 505 (by decide)) (mv3Fn87_op_c12 25 (by decide)) hf13 (n := 13) rfl
    apply rt_smallInt 9 hact (ip87 506 (by decide)) (mv3Fn87_op_c12 26 (by decide))
    apply rt_invoke cert_mv3_fn42_UNP_EF hact (ip87 507 (by decide)) (mv3Fn87_op_c12 27 (by decide)) hlk42 decode_mv3FnBody_42
      ⟨hcfg, rfl, rfl, rfl, gSh, _, hgShSz, hgShCan, rfl, rfl⟩
    apply rt_smallInt 2 hact (ip87 508 (by decide)) (mv3Fn87_op_c12 28 (by decide))
    apply rt_invoke cert_mv3_fn38_ADDE hact (ip87 509 (by decide)) (mv3Fn87_op_c12 29 (by decide)) hlk38 decode_mv3FnBody_38
      ⟨hcfg, rfl, rfl, rfl, EF3.mul sh1 eta, decodeEF3_24 gSh, _, EF3.mul_canonical _ _, hgShCan, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x23]) hcfg hact (ip87 510 (by decide)) (mv3Fn87_op_c12 30 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn12_MULE_DUP3 hact (ip87 511 (by decide)) (mv3Fn87_op_c12 31 (by decide)) hlk12 decode_mv3FnBody_12
      ⟨hcfg, htbl, rfl, rfl, rfl, eta, EF3.add (EF3.mul sh1 eta) (decodeEF3_24 gSh), _, hetaC, EF3.add_canonical _ _, rfl, rfl⟩
    apply rt_smallInt 14 hact (ip87 512 (by decide)) (mv3Fn87_op_c12 32 (by decide))
    apply rt_pick hcfg hact (ip87 513 (by decide)) (mv3Fn87_op_c12 33 (by decide)) hf14 (n := 14) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x01]) hcfg hact (ip87 514 (by decide)) (mv3Fn87_op_c12 34 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_264]
    apply rt_push .op0 ByteArray.empty hcfg hact (ip87 515 (by decide)) (mv3Fn87_op_c12 35 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (ip87 516 (by decide)) (mv3Fn87_op_c12 36 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, outerEvals, 264, _, hf264, by omega, rfl, rfl⟩
    apply rt_smallInt 2 hact (ip87 517 (by decide)) (mv3Fn87_op_c12 37 (by decide))
    apply rt_invoke cert_mv3_fn38_ADDE hact (ip87 518 (by decide)) (mv3Fn87_op_c12 38 (by decide)) hlk38 decode_mv3FnBody_38
      ⟨hcfg, rfl, rfl, rfl, EF3.mul (EF3.add (EF3.mul sh1 eta) (decodeEF3_24 gSh)) eta, outer11, _, EF3.mul_canonical _ _, hout11C, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x23]) hcfg hact (ip87 519 (by decide)) (mv3Fn87_op_c12 39 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn12_MULE_DUP3 hact (ip87 520 (by decide)) (mv3Fn87_op_c13 0 (by decide)) hlk12 decode_mv3FnBody_12
      ⟨hcfg, htbl, rfl, rfl, rfl, eta, EF3.add (EF3.mul (EF3.add (EF3.mul sh1 eta) (decodeEF3_24 gSh)) eta) outer11, _, hetaC, EF3.add_canonical _ _, rfl, rfl⟩
    apply rt_smallInt 16 hact (ip87 521 (by decide)) (mv3Fn87_op_c13 1 (by decide))
    apply rt_pick hcfg hact (ip87 522 (by decide)) (mv3Fn87_op_c13 2 (by decide)) hf16 (n := 16) rfl
    apply rt_smallInt 9 hact (ip87 523 (by decide)) (mv3Fn87_op_c13 3 (by decide))
    apply rt_invoke cert_mv3_fn42_UNP_EF hact (ip87 524 (by decide)) (mv3Fn87_op_c13 4 (by decide)) hlk42 decode_mv3FnBody_42
      ⟨hcfg, rfl, rfl, rfl, g0, _, hg0Sz, hg0Can, rfl, rfl⟩
    apply rt_smallInt 2 hact (ip87 525 (by decide)) (mv3Fn87_op_c13 5 (by decide))
    apply rt_invoke cert_mv3_fn38_ADDE hact (ip87 526 (by decide)) (mv3Fn87_op_c13 6 (by decide)) hlk38 decode_mv3FnBody_38
      ⟨hcfg, rfl, rfl, rfl, EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul sh1 eta) (decodeEF3_24 gSh)) eta) outer11) eta, decodeEF3_24 g0, _, EF3.mul_canonical _ _, hg0Can, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x23]) hcfg hact (ip87 527 (by decide)) (mv3Fn87_op_c13 7 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn12_MULE_DUP3 hact (ip87 528 (by decide)) (mv3Fn87_op_c13 8 (by decide)) hlk12 decode_mv3FnBody_12
      ⟨hcfg, htbl, rfl, rfl, rfl, eta, EF3.add (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul sh1 eta) (decodeEF3_24 gSh)) eta) outer11) eta) (decodeEF3_24 g0), _, hetaC, EF3.add_canonical _ _, rfl, rfl⟩
    apply rt_smallInt 11 hact (ip87 529 (by decide)) (mv3Fn87_op_c13 9 (by decide))
    apply rt_pick hcfg hact (ip87 530 (by decide)) (mv3Fn87_op_c13 10 (by decide)) hf11 (n := 11) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip87 531 (by decide)) (mv3Fn87_op_c13 11 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_24]
    apply rt_split hcfg hact (ip87 532 (by decide)) (mv3Fn87_op_c13 12 (by decide)) hf24 (by omega)
    apply rt_drop hact (ip87 533 (by decide)) (mv3Fn87_op_c13 13 (by decide))
    apply rt_smallInt 9 hact (ip87 534 (by decide)) (mv3Fn87_op_c13 14 (by decide))
    apply rt_invoke cert_mv3_fn42_UNP_EF hact (ip87 535 (by decide)) (mv3Fn87_op_c13 15 (by decide)) hlk42 decode_mv3FnBody_42
      ⟨hcfg, rfl, rfl, rfl, shEvals.extract 0 24, _, hsh0Sz, hsh0C, rfl, rfl⟩
    apply rt_smallInt 2 hact (ip87 536 (by decide)) (mv3Fn87_op_c13 16 (by decide))
    apply rt_invoke cert_mv3_fn38_ADDE hact (ip87 537 (by decide)) (mv3Fn87_op_c13 17 (by decide)) hlk38 decode_mv3FnBody_38
      ⟨hcfg, rfl, rfl, rfl, _, sh0, _, EF3.mul_canonical _ _, hsh0C, rfl, rfl⟩
    apply rt_smallInt 1 hact (ip87 538 (by decide)) (mv3Fn87_op_c13 18 (by decide))
    apply rt_invoke cert_mv3_fn35_MULE hact (ip87 539 (by decide)) (mv3Fn87_op_c13 19 (by decide)) hlk35 decode_mv3FnBody_35
      ⟨hcfg, htbl, rfl, rfl, rfl, eta, _, _, hetaC, EF3.add_canonical _ _, rfl, rfl⟩
    apply rt_smallInt 2 hact (ip87 540 (by decide)) (mv3Fn87_op_c13 20 (by decide))
    apply rt_invoke cert_mv3_fn38_ADDE hact (ip87 541 (by decide)) (mv3Fn87_op_c13 21 (by decide)) hlk38 decode_mv3FnBody_38
      ⟨hcfg, rfl, rfl, rfl, hornerTr, _, _, mrh3_ef3_horner_canon _ _, EF3.mul_canonical _ _, rfl, rfl⟩
    apply rt_smallInt 5 hact (ip87 542 (by decide)) (mv3Fn87_op_c13 22 (by decide))
    apply rt_roll hcfg hact (ip87 543 (by decide)) (mv3Fn87_op_c13 23 (by decide)) hf5 (n := 5) rfl
    apply rt_drop hact (ip87 544 (by decide)) (mv3Fn87_op_c13 24 (by decide))
    apply rt_smallInt 6 hact (ip87 545 (by decide)) (mv3Fn87_op_c13 25 (by decide))
    apply rt_roll hcfg hact (ip87 546 (by decide)) (mv3Fn87_op_c13 26 (by decide)) hf6 (n := 6) rfl
    apply rt_drop hact (ip87 547 (by decide)) (mv3Fn87_op_c13 27 (by decide))
    apply rt_smallInt 6 hact (ip87 548 (by decide)) (mv3Fn87_op_c13 28 (by decide))
    apply rt_roll hcfg hact (ip87 549 (by decide)) (mv3Fn87_op_c13 29 (by decide)) hf6 (n := 6) rfl
    apply rt_drop hact (ip87 550 (by decide)) (mv3Fn87_op_c13 30 (by decide))
    apply rt_smallInt 7 hact (ip87 551 (by decide)) (mv3Fn87_op_c13 31 (by decide))
    apply rt_roll hcfg hact (ip87 552 (by decide)) (mv3Fn87_op_c13 32 (by decide)) hf7 (n := 7) rfl
    apply rt_drop hact (ip87 553 (by decide)) (mv3Fn87_op_c13 33 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip87 554 (by decide)) (mv3Fn87_op_c13 34 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_32]
    apply rt_smallInt 6 hact (ip87 555 (by decide)) (mv3Fn87_op_c13 35 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x39]) hcfg hact (ip87 556 (by decide)) (mv3Fn87_op_c13 36 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn7_SC_DEG2_WRAP hact (ip87 557 (by decide)) (mv3Fn87_op_c13 37 (by decide)) hlk7 decode_mv3FnBody_7
      ⟨hcfg, htbl, rfl, rfl, 32, wsWhir0, st12, aFinal ++ (scDeg2Stream 0 wsWhirFin ++ qNonce8), clW0, [ry1, rx1, rt0, shared, pub96],
       by omega, by omega, hf32, by omega, hclW0C, hokW0, rfl, by rw [hw0Len]; rfl, rfl⟩
    apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x0c]) hcfg hact (ip87 558 (by decide)) (mv3Fn87_op_c13 38 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_3072]
    apply rt_push (.direct 1) (ByteArray.mk #[0x29]) hcfg hact (ip87 559 (by decide)) (mv3Fn87_op_c13 39 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn3_SPLIT_ROLL6_OBS hact (ip87 560 (by decide)) (mv3Fn87_op_c14 0 (by decide)) hlk3 decode_mv3FnBody_3
      ⟨hcfg, htbl, rfl, rfl, rfl, 3072, aFinal ++ (scDeg2Stream 0 wsWhirFin ++ qNonce8), alphas0,
       encodeScriptNum clW1.c2, encodeScriptNum clW1.c1, encodeScriptNum clW1.c0, st13, [ry1, rx1, rt0, shared, pub96],
       by rw [mrh3_ba_size_append, haFinSz]; omega, hf3072, by rw [hst13Sz]; decide, rfl,
       by rw [mrh3_ba_extract_left haFinSz, mrh3_ba_extract_right haFinSz]⟩
    apply rt_rot hact (ip87 561 (by decide)) (mv3Fn87_op_c14 1 (by decide))
    apply rt_drop hact (ip87 562 (by decide)) (mv3Fn87_op_c14 2 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (ip87 563 (by decide)) (mv3Fn87_op_c14 3 (by decide)) (by decide) (by decide)
    apply rt_smallInt 7 hact (ip87 564 (by decide)) (mv3Fn87_op_c14 4 (by decide))
    apply rt_smallInt 3 hact (ip87 565 (by decide)) (mv3Fn87_op_c14 5 (by decide))
    apply rt_roll hcfg hact (ip87 566 (by decide)) (mv3Fn87_op_c14 6 (by decide)) hf3 (n := 3) rfl
    apply rt_smallInt 3 hact (ip87 567 (by decide)) (mv3Fn87_op_c14 7 (by decide))
    apply rt_roll hcfg hact (ip87 568 (by decide)) (mv3Fn87_op_c14 8 (by decide)) hf3 (n := 3) rfl
    apply rt_smallInt 7 hact (ip87 569 (by decide)) (mv3Fn87_op_c14 9 (by decide))
    apply rt_roll hcfg hact (ip87 570 (by decide)) (mv3Fn87_op_c14 10 (by decide)) hf7 (n := 7) rfl
    apply rt_smallInt 7 hact (ip87 571 (by decide)) (mv3Fn87_op_c14 11 (by decide))
    apply rt_roll hcfg hact (ip87 572 (by decide)) (mv3Fn87_op_c14 12 (by decide)) hf7 (n := 7) rfl
    apply rt_smallInt 7 hact (ip87 573 (by decide)) (mv3Fn87_op_c14 13 (by decide))
    apply rt_roll hcfg hact (ip87 574 (by decide)) (mv3Fn87_op_c14 14 (by decide)) hf7 (n := 7) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x48]) hcfg hact (ip87 575 (by decide)) (mv3Fn87_op_c14 15 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn79_SC_DEG2 hact (ip87 576 (by decide)) (mv3Fn87_op_c14 16 (by decide)) hlk79 decode_mv3FnBody_79
      ⟨hcfg, htbl, rfl, rfl, 0, wsWhirFin, st14, qNonce8, clW1, [alphas0, ry1, rx1, rt0, shared, pub96],
       by omega, by omega, hf0, by omega, hclW1C, hokWFin, rfl, by rw [hwFinLen]; rfl, rfl⟩
    apply rt_smallInt 5 hact (ip87 577 (by decide)) (mv3Fn87_op_c14 17 (by decide))
    apply rt_roll hcfg hact (ip87 578 (by decide)) (mv3Fn87_op_c14 18 (by decide)) hf5 (n := 5) rfl
    apply rt_smallInt 8 hact (ip87 579 (by decide)) (mv3Fn87_op_c14 19 (by decide))
    apply rt_split hcfg hact (ip87 580 (by decide)) (mv3Fn87_op_c14 20 (by decide)) hf8 (by omega)
    rw [hqExt0, hqExt8]
    apply rt_swap hact (ip87 581 (by decide)) (mv3Fn87_op_c14 21 (by decide))
    apply rt_smallInt 6 hact (ip87 582 (by decide)) (mv3Fn87_op_c14 22 (by decide))
    apply rt_roll hcfg hact (ip87 583 (by decide)) (mv3Fn87_op_c14 23 (by decide)) hf6 (n := 6) rfl
    apply rt_swap hact (ip87 584 (by decide)) (mv3Fn87_op_c14 24 (by decide))
    apply rt_smallInt 16 hact (ip87 585 (by decide)) (mv3Fn87_op_c14 25 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x44]) hcfg hact (ip87 586 (by decide)) (mv3Fn87_op_c14 26 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn48_CHK_POW hact (ip87 587 (by decide)) (mv3Fn87_op_c14 27 (by decide)) hlk48 decode_mv3FnBody_48
      ⟨hcfg, htbl, rfl, rfl, rfl, qNonce8, st15, 16,
       [ByteArray.empty, alphaFin, encodeScriptNum clFin.c2, encodeScriptNum clFin.c1, encodeScriptNum clFin.c0, alphas0, ry1, rx1, rt0, shared, pub96],
       by omega, by omega, hf16, hpow, rfl, rfl⟩
    apply rt_swap hact (ip87 588 (by decide)) (mv3Fn87_op_c14 28 (by decide))
    apply rt_size hact (ip87 589 (by decide)) (mv3Fn87_op_c14 29 (by decide))
    apply rt_nip hact (ip87 590 (by decide)) (mv3Fn87_op_c14 30 (by decide))
    apply rt_not hcfg hact (ip87 591 (by decide)) (mv3Fn87_op_c14 31 (by decide)) (by change FitsNum (Int.ofNat 0); exact hf0)
    rw [show encodeScriptNum (if (Int.ofNat ByteArray.empty.data.size == 0) = true then 1 else 0) = encodeBool true from mrh3_encodeNotInt_nat 0]
    apply rt_verify hact (ip87 592 (by decide)) (mv3Fn87_op_c14 32 (by decide)) rfl
    exact runsTo_refl _
  obtain ⟨_, h1⟩ := hP6Pre; obtain ⟨_, h2⟩ := hP6Post
  exact ⟨_, runsTo_trans (runsTo_trans h1 hH54) h2⟩

/-! ## Section 3: Phase 7 (`ip = 593 → 684`, `shared` Check, `SQZ_Q_VERIFY`, `EVAL_FINAL_MLE`, Drain) -/

private theorem mv3_fn87_drain_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt : List ByteArray) :
    ∀ sk : List ByteArray, sk ≠ [] → sk.length ≤ 32 →
      RunsTo (4 * sk.length)
        { ops := mv3FnOps_87, ip := 679, codeSep := cs, stack := sk, altStack := alt,
          controlStack := .loop 678 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_87, ip := 683, codeSep := cs, stack := [], altStack := alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 678 false :: ctrl) = true := by simp [executionIsActive, hact]
  intro sk; induction sk with
  | nil => intro hne; exact absurd rfl hne
  | cons x xs ih =>
    intro _ hle
    have hPre : RunsTo 3
        { ops := mv3FnOps_87, ip := 679, codeSep := cs, stack := x :: xs, altStack := alt,
          controlStack := .loop 678 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_87, ip := 682, codeSep := cs, stack := encodeBool (xs.length == 0) :: xs, altStack := alt,
          controlStack := .loop 678 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
      apply rt_drop hactL (ip87 679 (by decide)) (mv3Fn87_op_c16 39 (by decide))
      apply rt_depth hactL (ip87 680 (by decide)) (mv3Fn87_op_c17 0 (by decide))
      apply rt_not hcfg hactL (ip87 681 (by decide)) (mv3Fn87_op_c17 1 (by decide)) (fitsNum_small xs.length (by simp only [List.length_cons] at hle; omega))
      rw [mrh3_encodeNotInt_nat xs.length]
      exact runsTo_refl _
    cases xs with
    | nil =>
      exact rt_cast_cost (by simp) (runsTo_trans hPre (mrh3_until_true hactL (ip87 682 (by decide)) (mv3Fn87_op_c17 2 (by decide))))
    | cons y ys =>
      have hF : ((y :: ys).length == 0) = false := rfl
      rw [hF] at hPre
      have hRest := ih (List.cons_ne_nil _ _) (by simp only [List.length_cons] at hle ⊢; omega)
      exact rt_cast_cost (by simp only [List.length_cons]; omega)
        (runsTo_trans (runsTo_trans hPre (mrh3_until_false hactL (ip87 682 (by decide)) (mv3Fn87_op_c17 2 (by decide)))) hRest)

theorem mv3_fn87_phase7 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha24 betaSh24 gamma24 eta24 st16 alphaFin alphas0 ry1 rx1 rt0 shared pub96 : ByteArray)
    (m : Nat) (qBlob posBlob : ByteArray)
    (clFin mleVal : EF3) (inp0 inp1 : TxInput) (aux48 : ByteArray) (alt : List ByteArray)
    (ha24 : alpha24.size = 24) (hb24 : betaSh24.size = 24) (hg24 : gamma24.size = 24) (he24 : eta24.size = 24)
    (hrt0 : rt0.size = 32) (hal0 : alphas0.size = 144) (halF : alphaFin.size = 168)
    (hrx : rx1.size = 168) (hry : ry1.size = 168)
    (halFinCan : ∀ i < 7, (decodeEF3_24 (alphaFin.extract (24 * i) (24 * (i + 1)))).canonical)
    (hclFinC : clFin.canonical)
    (hshared : shared =
      ((((((((rt0 ++ alphas0) ++ alphaFin) ++ rx1) ++ ry1) ++ alpha24) ++ gamma24) ++ betaSh24) ++ eta24) ++
      ((ByteArray.mk #[UInt8.ofNat m] ++ qBlob) ++ posBlob))
    (hmLt : m < 256) (hqSz : qBlob.size = 4 * m) (hposSz : posBlob.size = 17)
    (hsqzQ : sqzQVerifySpec st16 17 524288 qBlob posBlob)
    (hin0 : tx.inputs[0]? = some inp0)
    (hin0Ge : 7224 ≤ inp0.unlockingBytecode.size) (hin0Le : inp0.unlockingBytecode.size ≤ 10000)
    (hin1 : tx.inputs[1]? = some inp1)
    (hin1Ge : 9019 ≤ inp1.unlockingBytecode.size) (hin1Le : inp1.unlockingBytecode.size ≤ 10000)
    (hin1Tag : inp1.unlockingBytecode.extract 8970 8971 = ByteArray.mk #[0x30])
    (hin1Aux : inp1.unlockingBytecode.extract 8971 9019 = aux48)
    (haFinIn0Can : ∀ i < 128, (decodeEF3_24 ((inp0.unlockingBytecode.extract 4152 7224).extract (24 * i) (24 * (i + 1)))).canonical)
    (hmleEq : evalMleEF3 (decodeEF3List alphaFin 7) (decodeEF3List (inp0.unlockingBytecode.extract 4152 7224) 128) = [mleVal])
    (hw0C : (decodeEF3_24 (aux48.extract 24 48)).canonical)
    (hfinBind : EF3.mul mleVal (decodeEF3_24 (aux48.extract 24 48)) = clFin) :
    ∃ c7, RunsTo c7
      { ops := mv3FnOps_87, ip := 593, codeSep := cs,
        stack := [st16, alphaFin,
                  encodeScriptNum clFin.c2, encodeScriptNum clFin.c1, encodeScriptNum clFin.c0,
                  alphas0, ry1, rx1, rt0, shared, pub96],
        altStack := eta24 :: gamma24 :: betaSh24 :: alpha24 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 684, codeSep := cs,
        stack := [encodeScriptNum 1], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let pref := (((((((rt0 ++ alphas0) ++ alphaFin) ++ rx1) ++ ry1) ++ alpha24) ++ gamma24) ++ betaSh24) ++ eta24
  let mb := ByteArray.mk #[UInt8.ofNat m]
  let sharedTail := (mb ++ qBlob) ++ posBlob
  let aFinalIn0 := inp0.unlockingBytecode.extract 4152 7224
  let w0V := decodeEF3_24 (aux48.extract 24 48)
  have hprefSz : pref.size = 776 := by
    dsimp only [pref]; simp only [mrh3_ba_size_append, hrt0, hal0, halF, hrx, hry, ha24, hg24, hb24, he24]
  have hmbSz : mb.size = 1 := rfl
  have hdecM : decodeNatLE mb.data.toList = m := by
    change (UInt8.ofNat m).toNat + 256 * 0 = m
    have hu : (UInt8.ofNat m).toNat = m % 256 := rfl
    rw [hu, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hmLt]
  have hmul4 : Int.ofNat m * Int.ofNat (2 ^ 2) = Int.ofNat (4 * m) := by simp only [Int.ofNat_eq_coe]; omega
  have hposExt0 : posBlob.extract 0 17 = posBlob := by rw [← hposSz, mrh3_ba_extract_full]
  have hposExt17 : posBlob.extract 17 posBlob.size = ByteArray.empty := by
    apply ba_ext; rw [hposSz, ba_data_extract posBlob 17 17 (Nat.le_refl _)]
    apply Array.toList_inj.mp; simp [ByteArray.empty, ByteArray.emptyWithCapacity]
  have haFinIn0Sz : aFinalIn0.size = 3072 := by dsimp only [aFinalIn0]; rw [ba_size_extract _ 4152 7224 (by decide)]; omega
  have hauxSz : aux48.size = 48 := by rw [← hin1Aux, ba_size_extract _ 8971 9019 (by decide)]; omega
  have haux24Sz : (aux48.extract 24 48).size = 24 := by rw [ba_size_extract aux48 24 48 (by decide), hauxSz]; decide
  have hmleC : mleVal.canonical := by
    have hstepCan : ∀ (r : EF3) (l : List EF3), ∀ x ∈ evalMleEF3Step r l, x.canonical := by
      intro r l; induction l using evalMleEF3Step.induct with
      | case1 f0 f1 rest ih2 =>
        intro x hx; simp only [evalMleEF3Step, List.mem_cons] at hx
        rcases hx with rfl | hrest
        · exact EF3.add_canonical _ _
        · exact ih2 x hrest
      | case2 _ _ => intro x hx; simp [evalMleEF3Step] at hx
    have hcan : ∀ (rs : List EF3) (vs : List EF3), rs ≠ [] → ∀ v ∈ evalMleEF3 rs vs, v.canonical := by
      intro rs; induction rs with
      | nil => intro _ hne; exact absurd rfl hne
      | cons r rrest ih =>
        intro vs _ v hv
        cases rrest with
        | nil => exact hstepCan r vs v hv
        | cons _ _ => exact ih (evalMleEF3Step r vs) (List.cons_ne_nil _ _) v hv
    have hne : (decodeEF3List alphaFin 7) ≠ [] := by intro h; have hlen := congrArg List.length h; simp [decodeEF3List] at hlen
    exact hcan (decodeEF3List alphaFin 7) (decodeEF3List aFinalIn0 128) hne mleVal (by rw [hmleEq]; simp)
  have hlk23 := mrh3_lk_small htbl 16 0x10 mv3FnBody_23 mrh3_enc_16 mv3FnLookup_23
  have hlk63 := mv3FnLookup_of_hasTable htbl mv3FnLookup_63
  have hlk0 := mv3FnLookup_of_hasTable htbl mv3FnLookup_0
  have hlk86 := mv3FnLookup_of_hasTable htbl mv3FnLookup_86
  have hlk14 := mv3FnLookup_of_hasTable htbl mv3FnLookup_14
  have hlk42 := mrh3_lk_small htbl 9 0x09 mv3FnBody_42 mrh3_enc_9 mv3FnLookup_42
  have hlk35 := mrh3_lk_small htbl 1 0x01 mv3FnBody_35 mrh3_enc_1 mv3FnLookup_35
  have hlk43 := mrh3_lk_small htbl 4 0x04 mv3FnBody_43 mrh3_enc_4 mv3FnLookup_43
  have hf0 := fitsNum_small 0 (by decide); have hf1 := fitsNum_small 1 (by decide)
  have hf2 := fitsNum_small 2 (by decide); have hf3 := fitsNum_small 3 (by decide)
  have hf4 := fitsNum_small 4 (by decide); have hf6 := fitsNum_small 6 (by decide)
  have hf9 := fitsNum_small 9 (by decide); have hf10 := fitsNum_small 10 (by decide)
  have hf11 := fitsNum_small 11 (by decide); have hf12 := fitsNum_small 12 (by decide)
  have hf14 := fitsNum_small 14 (by decide); have hf17 := fitsNum_small 17 (by decide)
  have hf776 := fitsNum_small 776 (by decide); have hfm := fitsNum_small m (by omega)
  have hf4m := fitsNum_small (4 * m) (by omega)
  have hP7Pre : ∃ c, RunsTo c
      { ops := mv3FnOps_87, ip := 593, codeSep := cs,
        stack := [st16, alphaFin,
                  encodeScriptNum clFin.c2, encodeScriptNum clFin.c1, encodeScriptNum clFin.c0,
                  alphas0, ry1, rx1, rt0, shared, pub96],
        altStack := eta24 :: gamma24 :: betaSh24 :: alpha24 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 679, codeSep := cs,
        stack := [alpha24, betaSh24, gamma24, eta24, st16, alphaFin, alphas0, ry1, rx1, rt0, shared, pub96],
        altStack := alt, controlStack := .loop 678 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply Exists.intro
    apply rt_fromAlt hact (ip87 593 (by decide)) (mv3Fn87_op_c14 33 (by decide))
    apply rt_fromAlt hact (ip87 594 (by decide)) (mv3Fn87_op_c14 34 (by decide))
    apply rt_fromAlt hact (ip87 595 (by decide)) (mv3Fn87_op_c14 35 (by decide))
    apply rt_fromAlt hact (ip87 596 (by decide)) (mv3Fn87_op_c14 36 (by decide))
    apply rt_smallInt 12 hact (ip87 597 (by decide)) (mv3Fn87_op_c14 37 (by decide))
    apply rt_pick hcfg hact (ip87 598 (by decide)) (mv3Fn87_op_c14 38 (by decide)) hf12 (n := 12) rfl
    apply rt_smallInt 10 hact (ip87 599 (by decide)) (mv3Fn87_op_c14 39 (by decide))
    apply rt_pick hcfg hact (ip87 600 (by decide)) (mv3Fn87_op_c15 0 (by decide)) hf10 (n := 10) rfl
    apply rt_cat hcfg hact (ip87 601 (by decide)) (mv3Fn87_op_c15 1 (by decide)) (by change ((_ : ByteArray) ++ _).size ≤ 10000; rw [mrh3_ba_size_append, hrt0, hal0]; decide)
    apply rt_smallInt 6 hact (ip87 602 (by decide)) (mv3Fn87_op_c15 2 (by decide))
    apply rt_pick hcfg hact (ip87 603 (by decide)) (mv3Fn87_op_c15 3 (by decide)) hf6 (n := 6) rfl
    apply rt_cat hcfg hact (ip87 604 (by decide)) (mv3Fn87_op_c15 4 (by decide)) (by change ((_ : ByteArray) ++ _).size ≤ 10000; simp only [mrh3_ba_size_append, hrt0, hal0, halF]; decide)
    apply rt_smallInt 12 hact (ip87 605 (by decide)) (mv3Fn87_op_c15 5 (by decide))
    apply rt_pick hcfg hact (ip87 606 (by decide)) (mv3Fn87_op_c15 6 (by decide)) hf12 (n := 12) rfl
    apply rt_cat hcfg hact (ip87 607 (by decide)) (mv3Fn87_op_c15 7 (by decide)) (by change ((_ : ByteArray) ++ _).size ≤ 10000; simp only [mrh3_ba_size_append, hrt0, hal0, halF, hrx]; decide)
    apply rt_smallInt 11 hact (ip87 608 (by decide)) (mv3Fn87_op_c15 8 (by decide))
    apply rt_pick hcfg hact (ip87 609 (by decide)) (mv3Fn87_op_c15 9 (by decide)) hf11 (n := 11) rfl
    apply rt_cat hcfg hact (ip87 610 (by decide)) (mv3Fn87_op_c15 10 (by decide)) (by change ((_ : ByteArray) ++ _).size ≤ 10000; simp only [mrh3_ba_size_append, hrt0, hal0, halF, hrx, hry]; decide)
    apply rt_smallInt 1 hact (ip87 611 (by decide)) (mv3Fn87_op_c15 11 (by decide))
    apply rt_pick hcfg hact (ip87 612 (by decide)) (mv3Fn87_op_c15 12 (by decide)) hf1 (n := 1) rfl
    apply rt_cat hcfg hact (ip87 613 (by decide)) (mv3Fn87_op_c15 13 (by decide)) (by change ((_ : ByteArray) ++ _).size ≤ 10000; simp only [mrh3_ba_size_append, hrt0, hal0, halF, hrx, hry, ha24]; decide)
    apply rt_smallInt 3 hact (ip87 614 (by decide)) (mv3Fn87_op_c15 14 (by decide))
    apply rt_pick hcfg hact (ip87 615 (by decide)) (mv3Fn87_op_c15 15 (by decide)) hf3 (n := 3) rfl
    apply rt_cat hcfg hact (ip87 616 (by decide)) (mv3Fn87_op_c15 16 (by decide)) (by change ((_ : ByteArray) ++ _).size ≤ 10000; simp only [mrh3_ba_size_append, hrt0, hal0, halF, hrx, hry, ha24, hg24]; decide)
    apply rt_smallInt 2 hact (ip87 617 (by decide)) (mv3Fn87_op_c15 17 (by decide))
    apply rt_pick hcfg hact (ip87 618 (by decide)) (mv3Fn87_op_c15 18 (by decide)) hf2 (n := 2) rfl
    apply rt_cat hcfg hact (ip87 619 (by decide)) (mv3Fn87_op_c15 19 (by decide)) (by change ((_ : ByteArray) ++ _).size ≤ 10000; simp only [mrh3_ba_size_append, hrt0, hal0, halF, hrx, hry, ha24, hg24, hb24]; decide)
    apply rt_smallInt 4 hact (ip87 620 (by decide)) (mv3Fn87_op_c15 20 (by decide))
    apply rt_pick hcfg hact (ip87 621 (by decide)) (mv3Fn87_op_c15 21 (by decide)) hf4 (n := 4) rfl
    apply rt_cat hcfg hact (ip87 622 (by decide)) (mv3Fn87_op_c15 22 (by decide)) (by change pref.size ≤ 10000; omega)
    apply rt_smallInt 14 hact (ip87 623 (by decide)) (mv3Fn87_op_c15 23 (by decide))
    apply rt_pick hcfg hact (ip87 624 (by decide)) (mv3Fn87_op_c15 24 (by decide)) hf14 (n := 14) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x03]) hcfg hact (ip87 625 (by decide)) (mv3Fn87_op_c15 25 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_776]
    apply rt_split hcfg hact (ip87 626 (by decide)) (mv3Fn87_op_c15 26 (by decide)) hf776 (by rw [hshared, mrh3_ba_size_append, hprefSz]; omega)
    have hshL : shared.extract 0 776 = pref := by rw [hshared]; exact mrh3_ba_extract_left hprefSz
    have hshR : shared.extract 776 shared.size = sharedTail := by rw [hshared]; exact mrh3_ba_extract_right hprefSz
    rw [hshL, hshR]
    apply rt_toAlt hact (ip87 627 (by decide)) (mv3Fn87_op_c15 27 (by decide))
    apply rt_eqVerify hact (ip87 628 (by decide)) (mv3Fn87_op_c15 28 (by decide)) rfl
    apply rt_fromAlt hact (ip87 629 (by decide)) (mv3Fn87_op_c15 29 (by decide))
    apply rt_smallInt 1 hact (ip87 630 (by decide)) (mv3Fn87_op_c15 30 (by decide))
    apply rt_split hcfg hact (ip87 631 (by decide)) (mv3Fn87_op_c15 31 (by decide)) hf1
      (by dsimp only [sharedTail]; rw [mrh3_ba_append_assoc, mrh3_ba_size_append, hmbSz]; omega)
    have htL : sharedTail.extract 0 1 = mb := by dsimp only [sharedTail]; rw [mrh3_ba_append_assoc]; exact mrh3_ba_extract_left hmbSz
    have htR : sharedTail.extract 1 sharedTail.size = qBlob ++ posBlob := by dsimp only [sharedTail]; rw [mrh3_ba_append_assoc]; exact mrh3_ba_extract_right hmbSz
    rw [htL, htR]
    apply rt_swap hact (ip87 632 (by decide)) (mv3Fn87_op_c15 32 (by decide))
    apply rt_smallInt 16 hact (ip87 633 (by decide)) (mv3Fn87_op_c15 33 (by decide))
    apply rt_invoke cert_mv3_fn23_UNP_U64_RAW hact (ip87 634 (by decide)) (mv3Fn87_op_c15 34 (by decide)) hlk23 decode_mv3FnBody_23
      ⟨hcfg, rfl, rfl, rfl, mb, _, by rw [hmbSz]; decide, rfl, rfl⟩
    rw [hdecM]
    apply rt_smallInt 2 hact (ip87 635 (by decide)) (mv3Fn87_op_c15 35 (by decide))
    apply rt_lshift hcfg hact (ip87 636 (by decide)) (mv3Fn87_op_c15 36 (by decide)) hfm hf2 (by decide) (by rw [hmul4]; exact hf4m)
    rw [hmul4]
    apply rt_split hcfg hact (ip87 637 (by decide)) (mv3Fn87_op_c15 37 (by decide)) hf4m (by rw [mrh3_ba_size_append, hqSz]; omega)
    rw [mrh3_ba_extract_left hqSz, mrh3_ba_extract_right hqSz]
    apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (ip87 638 (by decide)) (mv3Fn87_op_c15 38 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_17]
    apply rt_split hcfg hact (ip87 639 (by decide)) (mv3Fn87_op_c15 39 (by decide)) hf17 (by omega)
    rw [hposExt0, hposExt17]
    apply rt_size hact (ip87 640 (by decide)) (mv3Fn87_op_c16 0 (by decide))
    apply rt_nip hact (ip87 641 (by decide)) (mv3Fn87_op_c16 1 (by decide))
    apply rt_not hcfg hact (ip87 642 (by decide)) (mv3Fn87_op_c16 2 (by decide)) (by change FitsNum (Int.ofNat 0); exact hf0)
    rw [show encodeScriptNum (if (Int.ofNat ByteArray.empty.data.size == 0) = true then 1 else 0) = encodeBool true from mrh3_encodeNotInt_nat 0]
    apply rt_verify hact (ip87 643 (by decide)) (mv3Fn87_op_c16 3 (by decide)) rfl
    apply rt_smallInt 6 hact (ip87 644 (by decide)) (mv3Fn87_op_c16 4 (by decide))
    apply rt_pick hcfg hact (ip87 645 (by decide)) (mv3Fn87_op_c16 5 (by decide)) hf6 (n := 6) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (ip87 646 (by decide)) (mv3Fn87_op_c16 6 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_17]
    apply rt_push (.direct 3) (ByteArray.mk #[0x00, 0x00, 0x08]) hcfg hact (ip87 647 (by decide)) (mv3Fn87_op_c16 7 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_524288]
    apply rt_smallInt 4 hact (ip87 648 (by decide)) (mv3Fn87_op_c16 8 (by decide))
    apply rt_roll hcfg hact (ip87 649 (by decide)) (mv3Fn87_op_c16 9 (by decide)) hf4 (n := 4) rfl
    apply rt_smallInt 4 hact (ip87 650 (by decide)) (mv3Fn87_op_c16 10 (by decide))
    apply rt_roll hcfg hact (ip87 651 (by decide)) (mv3Fn87_op_c16 11 (by decide)) hf4 (n := 4) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x53]) hcfg hact (ip87 652 (by decide)) (mv3Fn87_op_c16 12 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn63_SQZ_Q_VERIFY hact (ip87 653 (by decide)) (mv3Fn87_op_c16 13 (by decide)) hlk63 decode_mv3FnBody_63
      ⟨hcfg, rfl, rfl, st16, qBlob, posBlob, 17, 524288, _, hsqzQ, rfl, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x34]) hcfg hact (ip87 654 (by decide)) (mv3Fn87_op_c16 14 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn0_READ_HEAD_EVAL_SLICE hact (ip87 655 (by decide)) (mv3Fn87_op_c16 15 (by decide)) hlk0 decode_mv3FnBody_0
      ⟨hcfg, rfl, rfl, rfl, inp0, hin0, hin0Le, hin0Ge, rfl⟩
    apply rt_smallInt 6 hact (ip87 656 (by decide)) (mv3Fn87_op_c16 16 (by decide))
    apply rt_pick hcfg hact (ip87 657 (by decide)) (mv3Fn87_op_c16 17 (by decide)) hf6 (n := 6) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x59]) hcfg hact (ip87 658 (by decide)) (mv3Fn87_op_c16 18 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn86_EVAL_FINAL_MLE hact (ip87 659 (by decide)) (mv3Fn87_op_c16 19 (by decide)) hlk86 decode_mv3FnBody_86
      ⟨hcfg, htbl, rfl, rfl, 7, aFinalIn0, alphaFin, mleVal, _, by decide, by decide, haFinIn0Sz, halF, haFinIn0Can, halFinCan, hmleEq, rfl, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x3f]) hcfg hact (ip87 660 (by decide)) (mv3Fn87_op_c16 20 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn14_READ_IN1_AUX48 hact (ip87 661 (by decide)) (mv3Fn87_op_c16 21 (by decide)) hlk14 decode_mv3FnBody_14
      ⟨hcfg, rfl, rfl, rfl, inp1, aux48, hin1, hin1Le, hin1Ge, hin1Tag, hin1Aux, rfl⟩
    apply rt_nip hact (ip87 662 (by decide)) (mv3Fn87_op_c16 22 (by decide))
    apply rt_smallInt 9 hact (ip87 663 (by decide)) (mv3Fn87_op_c16 23 (by decide))
    apply rt_invoke cert_mv3_fn42_UNP_EF hact (ip87 664 (by decide)) (mv3Fn87_op_c16 24 (by decide)) hlk42 decode_mv3FnBody_42
      ⟨hcfg, rfl, rfl, rfl, aux48.extract 24 48, _, haux24Sz, hw0C, rfl, rfl⟩
    apply rt_smallInt 1 hact (ip87 665 (by decide)) (mv3Fn87_op_c16 25 (by decide))
    apply rt_invoke cert_mv3_fn35_MULE hact (ip87 666 (by decide)) (mv3Fn87_op_c16 26 (by decide)) hlk35 decode_mv3FnBody_35
      ⟨hcfg, htbl, rfl, rfl, rfl, mleVal, w0V, _, hmleC, hw0C, rfl, rfl⟩
    apply rt_smallInt 4 hact (ip87 667 (by decide)) (mv3Fn87_op_c16 27 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (ip87 668 (by decide)) (mv3Fn87_op_c16 28 (by decide)) hlk43 decode_mv3FnBody_43
      ⟨hcfg, rfl, rfl, rfl, EF3.mul mleVal w0V, _, EF3.mul_canonical _ _, rfl, rfl⟩
    apply rt_smallInt 9 hact (ip87 669 (by decide)) (mv3Fn87_op_c16 29 (by decide))
    apply rt_roll hcfg hact (ip87 670 (by decide)) (mv3Fn87_op_c16 30 (by decide)) hf9 (n := 9) rfl
    apply rt_smallInt 9 hact (ip87 671 (by decide)) (mv3Fn87_op_c16 31 (by decide))
    apply rt_roll hcfg hact (ip87 672 (by decide)) (mv3Fn87_op_c16 32 (by decide)) hf9 (n := 9) rfl
    apply rt_smallInt 9 hact (ip87 673 (by decide)) (mv3Fn87_op_c16 33 (by decide))
    apply rt_roll hcfg hact (ip87 674 (by decide)) (mv3Fn87_op_c16 34 (by decide)) hf9 (n := 9) rfl
    apply rt_smallInt 4 hact (ip87 675 (by decide)) (mv3Fn87_op_c16 35 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (ip87 676 (by decide)) (mv3Fn87_op_c16 36 (by decide)) hlk43 decode_mv3FnBody_43
      ⟨hcfg, rfl, rfl, rfl, clFin, _, hclFinC, rfl, rfl⟩
    apply rt_eqVerify hact (ip87 677 (by decide)) (mv3Fn87_op_c16 37 (by decide)) (congrArg encodeEF3_24 hfinBind)
    apply mrh3_rt_begin hact (ip87 678 (by decide)) (mv3Fn87_op_c16 38 (by decide))
    exact runsTo_refl _
  have hP7Post : RunsTo 1
      { ops := mv3FnOps_87, ip := 683, codeSep := cs, stack := [], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 684, codeSep := cs, stack := [encodeScriptNum 1], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 0) rfl
    apply rt_smallInt 1 hact (ip87 683 (by decide)) (mv3Fn87_op_c17 3 (by decide))
    exact runsTo_refl _
  obtain ⟨_, h1⟩ := hP7Pre
  exact ⟨_, runsTo_trans (runsTo_trans h1 (mv3_fn87_drain_loop tx idx cfg fn hcfg cs ctrl hact alt
    [alpha24, betaSh24, gamma24, eta24, st16, alphaFin, alphas0, ry1, rx1, rt0, shared, pub96]
    (List.cons_ne_nil _ _) (by simp))) hP7Post⟩

/-! ## Section 4: Master Theorem `cert_mv3_fn87_ROLE_HEAD` (**90 / 90 Separate-Spec Closure!**) -/

/-- **Certified Shipped `mv3FnBody_87` (`ROLE_HEAD`, 684 ops, Input 0):**
    Direct zero-`sorry` CashVM bytecode certification of the top-level Input 0 verifier
    orchestrator in shipped `minivm-v3/code/blob1.hex`. Whenever `MiniVmV3RoleHeadValid tx pub96 prog320 phead shared w`
    holds, `mv3FnBody_87` runs to completion in finite CashVM steps with output stack
    `[encodeScriptNum 1]`, unmodified `altStack`, and unmodified `fnTable`! -/
theorem cert_mv3_fn87_ROLE_HEAD
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasMiniVmV3Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (pub96 prog320 phead shared : ByteArray) (w : MiniVmV3RoleHeadWitness) (alt : List ByteArray)
    (hvalid : MiniVmV3RoleHeadValid tx pub96 prog320 phead shared w) :
    ∃ cost, RunsTo cost
      { ops := mv3FnOps_87, ip := 0, codeSep := cs,
        stack := [shared, phead, prog320, pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := mv3FnOps_87.size, codeSep := cs,
        stack := [encodeScriptNum 1], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  rcases hvalid with
    ⟨hpubSz, hprogSz, hprogHash, hctlValid, hprogCan, hstCan, hpheadEq,
     hrt0Sz, hg0Sz, houterSz, hgShSz, hshSz, haFinSz, hqNoSz,
     hksLen, hdeg8Len, hshLen, hw0Len, hwFinLen,
     houtPos, houtLt, houtOk, houtTotSz,
     hin0, hin0Ge, hin0Le, hin1, hin1Ge, hin1Le, hin1Tag, hin1Aux,
     haccAlpha, hokZc, haccEtaZc, hg0Can, hokDeg8, houterCan, hairC, hbindZc,
     haccBetaSh, haccEtaSh, hgShCan, hokShift, hsh0C, hsh1C, hbindSh,
     haccGamma, haccEta, hokW0, hokWFin, hpow,
     hsharedEq, hmLt, hqBlobSz, hposBlobSz, hsqzQ, haFinIn0Can, hmleEq, hw0C, hfinBind⟩
  let st0 := miniVmV3RoleHeadInitSt tx pub96
  let st1 := obsSpec st0 w.rt0
  let st1' := obsSpec st1 w.g0
  let st2 := (sqzEfIter w.kAlpha st1').1
  let alpha := (sqzEfIter w.kAlpha st1').2
  let st3 := (sqzEfVec w.ksZc st2 ByteArray.empty).2.1.1
  let zcR6 := (sqzEfVec w.ksZc st2 ByteArray.empty).2.1.2
  let st4 := (sqzEfIter w.kEtaZc st3).1
  let etaZc := (sqzEfIter w.kEtaZc st3).2
  let clZc0 := EF3.mul etaZc (decodeEF3_24 w.g0)
  let st5 := (scDeg8Spec w.wsDeg8 st4 clZc0 ByteArray.empty).2.1.1
  let clZc1 := (scDeg8Spec w.wsDeg8 st4 clZc0 ByteArray.empty).2.1.2.1
  let rx1 := (scDeg8Spec w.wsDeg8 st4 clZc0 ByteArray.empty).2.1.2.2
  let st6 := obsSpec st5 w.outerEvals
  let st6' := obsSpec st6 w.gSh
  let st7 := (sqzEfIter w.kBetaSh st6').1
  let betaSh := (sqzEfIter w.kBetaSh st6').2
  let st8 := (sqzEfIter w.kEtaSh st7).1
  let etaSh := (sqzEfIter w.kEtaSh st7).2
  let nextEvals := ((List.range 11).map (fun i =>
    decodeEF3_24 (w.outerEvals.extract (24 * i) (24 * (i + 1))))).reverse
  let clSh0 := EF3.add (EF3.horner betaSh nextEvals) (EF3.mul etaSh (decodeEF3_24 w.gSh))
  let st9 := (scDeg2Run 0 w.wsShift st8 clSh0 ByteArray.empty).2.1.1
  let ry1 := (scDeg2Run 0 w.wsShift st8 clSh0 ByteArray.empty).2.1.2.2
  let st10 := obsSpec st9 w.shEvals
  let st11 := (sqzEfIter w.kGamma st10).1
  let gamma := (sqzEfIter w.kGamma st10).2
  let st12 := (sqzEfIter w.kEta st11).1
  let eta := (sqzEfIter w.kEta st11).2
  let trace54 := ((List.range 54).map (fun i =>
    decodeEF3_24 (w.outerEvals.extract (288 + 24 * i) (288 + 24 * (i + 1))))).reverse
  let clW0 := roleHeadWhirClaim (EF3.horner gamma trace54)
    (decodeEF3_24 (w.shEvals.extract 0 24)) (decodeEF3_24 w.g0)
    (decodeEF3_24 (w.outerEvals.extract 264 288)) (decodeEF3_24 w.gSh)
    (decodeEF3_24 (w.shEvals.extract 24 48)) eta
  let st13 := (scDeg2Run 32 w.wsWhir0 st12 clW0 ByteArray.empty).2.1.1
  let clW1 := (scDeg2Run 32 w.wsWhir0 st12 clW0 ByteArray.empty).2.1.2.1
  let alphas0 := (scDeg2Run 32 w.wsWhir0 st12 clW0 ByteArray.empty).2.1.2.2
  let st14 := obsSpec st13 w.aFinal
  let st15 := (scDeg2Run 0 w.wsWhirFin st14 clW1 ByteArray.empty).2.1.1
  let clFin := (scDeg2Run 0 w.wsWhirFin st14 clW1 ByteArray.empty).2.1.2.1
  let alphaFin := (scDeg2Run 0 w.wsWhirFin st14 clW1 ByteArray.empty).2.1.2.2
  let st16 := chkPowNext st15 w.qNonce8
  have hst0Sz : st0.size = 32 := sha256_size _
  have hst6Sz : st6.size = 32 := sha256_size _
  have hst10Sz : st10.size = 32 := sha256_size _
  have halphaC : alpha.canonical := sqzEfIter_canonical w.kAlpha st1' haccAlpha
  have hetaZcC : etaZc.canonical := sqzEfIter_canonical w.kEtaZc st3 haccEtaZc
  have hksNe : w.ksZc ≠ [] := by intro h; rw [h] at hksLen; simp at hksLen
  have hdeg8Ne : w.wsDeg8 ≠ [] := by intro h; rw [h] at hdeg8Len; simp at hdeg8Len
  have hshNe : w.wsShift ≠ [] := by intro h; rw [h] at hshLen; simp at hshLen
  have hw0Ne : w.wsWhir0 ≠ [] := by intro h; rw [h] at hw0Len; simp at hw0Len
  have hwFinNe : w.wsWhirFin ≠ [] := by intro h; rw [h] at hwFinLen; simp at hwFinLen
  have hEmptyCan : ∀ i, 24 * (i + 1) ≤ ByteArray.empty.size → (decodeEF3_24 (ByteArray.empty.extract (24 * i) (24 * (i + 1)))).canonical :=
    fun _ hi => by simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity] at hi; omega
  have hEmptyMod : ByteArray.empty.size % 24 = 0 := by simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity]
  have hZcP := mrh3_sqzEfVec_props w.ksZc st2 ByteArray.empty hokZc hEmptyCan hEmptyMod
  have hzcSz : zcR6.size = 144 := by have h := hZcP.2.1; simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity, hksLen] at h; exact h
  have hzcCan : ∀ i < 6, (decodeEF3_24 (zcR6.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => hZcP.2.2 i (by rw [hzcSz]; omega)
  have hDeg8P := mrh3_scDeg8Spec_props w.wsDeg8 st4 clZc0 ByteArray.empty hokDeg8 hEmptyCan hEmptyMod
  have hclZc1C : clZc1.canonical := (hDeg8P.1 hdeg8Ne).2
  have hdeg8StrSz : (scDeg8Stream w.wsDeg8).size = 1344 := by rw [hDeg8P.2.1, hdeg8Len]
  have hrxSz : rx1.size = 168 := by have h := hDeg8P.2.2.1; simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity, hdeg8Len] at h; exact h
  have hrxCan : ∀ i < 7, (decodeEF3_24 (rx1.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => hDeg8P.2.2.2 i (by rw [hrxSz]; omega)
  have hShP := mrh3_scDeg2Run_props 0 w.wsShift st8 clSh0 ByteArray.empty hokShift hEmptyCan hEmptyMod
  have hshStrSz : (scDeg2Stream 0 w.wsShift).size = 336 := by rw [hShP.2.1, hshLen]; decide
  have hrySz : ry1.size = 168 := by have h := hShP.2.2.1; simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity, hshLen] at h; exact h
  have hW0P := mrh3_scDeg2Run_props 32 w.wsWhir0 st12 clW0 ByteArray.empty hokW0 hEmptyCan hEmptyMod
  have hw0StrSz : (scDeg2Stream 32 w.wsWhir0).size = 336 := by rw [hW0P.2.1, hw0Len]; decide
  have hal0Sz : alphas0.size = 144 := by have h := hW0P.2.2.1; simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity, hw0Len] at h; exact h
  have hWFinP := mrh3_scDeg2Run_props 0 w.wsWhirFin st14 clW1 ByteArray.empty hokWFin hEmptyCan hEmptyMod
  have hclFinC : clFin.canonical := (hWFinP.1 hwFinNe).2
  have hwFinStrSz : (scDeg2Stream 0 w.wsWhirFin).size = 336 := by rw [hWFinP.2.1, hwFinLen]; decide
  have halFinSz : alphaFin.size = 168 := by have h := hWFinP.2.2.1; simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity, hwFinLen] at h; exact h
  have halFinCan : ∀ i < 7, (decodeEF3_24 (alphaFin.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => hWFinP.2.2.2 i (by rw [halFinSz]; omega)
  let pRem7 := scDeg2Stream 32 w.wsWhir0 ++ (w.aFinal ++ (scDeg2Stream 0 w.wsWhirFin ++ w.qNonce8))
  let pRem4 := w.gSh ++ (scDeg2Stream 0 w.wsShift ++ (w.shEvals ++ pRem7))
  let pRem2 := scDeg8Stream w.wsDeg8 ++ (w.outerEvals ++ pRem4)
  have hpheadReassoc : phead = w.rt0 ++ w.g0 ++ pRem2 := by
    rw [hpheadEq]; unfold miniVmV3RoleHeadPhead; dsimp only [pRem2, pRem4, pRem7]; simp only [mrh3_ba_append_assoc]
  have hp4Le : pRem4.size ≤ 10000 := by
    dsimp only [pRem4, pRem7]; repeat rw [mrh3_ba_size_append]
    rw [hgShSz, hshStrSz, hshSz, hw0StrSz, haFinSz, hwFinStrSz, hqNoSz]; decide
  have hp2Le : (w.g0 ++ pRem2).size ≤ 10000 := by
    dsimp only [pRem2, pRem4, pRem7]; repeat rw [mrh3_ba_size_append]
    rw [hg0Sz, hdeg8StrSz, houterSz, hgShSz, hshStrSz, hshSz, hw0StrSz, haFinSz, hwFinStrSz, hqNoSz]; decide
  have hpheadSz : phead.size = 7144 := by
    rw [hpheadReassoc]; dsimp only [pRem2, pRem4, pRem7]; repeat rw [mrh3_ba_size_append]
    rw [hrt0Sz, hg0Sz, hdeg8StrSz, houterSz, hgShSz, hshStrSz, hshSz, hw0StrSz, haFinSz, hwFinStrSz, hqNoSz]
  have hsharedReassoc : shared =
      ((((((((w.rt0 ++ alphas0) ++ alphaFin) ++ rx1) ++ ry1) ++ encodeEF3_24 alpha) ++
        encodeEF3_24 gamma) ++ encodeEF3_24 betaSh) ++ encodeEF3_24 eta) ++
      ((ByteArray.mk #[UInt8.ofNat w.m] ++ w.qBlob) ++ w.posBlob) := by
    have hre : ∀ a b c d : ByteArray, ((a ++ b) ++ c) ++ d = a ++ ((b ++ c) ++ d) := fun a b c d => by
      rw [mrh3_ba_append_assoc, mrh3_ba_append_assoc, mrh3_ba_append_assoc]
    exact hsharedEq.trans (hre _ _ _ _)
  obtain ⟨_, hP1⟩ := mv3_fn87_phase1 tx idx cfg fn hcfg htbl cs ctrl hact shared phead prog320 pub96 alt
    hpubSz hprogSz hprogHash hctlValid hprogCan hstCan hpheadSz
  obtain ⟨_, hP2⟩ := mv3_fn87_phase2 tx idx cfg fn hcfg cs ctrl hact shared phead pub96 alt hpubSz houtPos houtLt houtOk houtTotSz
  obtain ⟨_, hP3⟩ := mv3_fn87_phase3 tx idx cfg fn hcfg htbl cs ctrl hact st0 w.rt0 w.g0 w.outerEvals pRem4 shared pub96 alt
    w.kAlpha w.ksZc w.kEtaZc w.wsDeg8 hst0Sz hrt0Sz hg0Sz hg0Can houterSz hp2Le hksLen hdeg8Len haccAlpha hokZc haccEtaZc hokDeg8
  obtain ⟨_, hP4⟩ := mv3_fn87_phase4 tx idx cfg fn hcfg htbl cs ctrl hact st6 pRem4 w.outerEvals rx1 w.g0 w.rt0 shared pub96 zcR6
    alpha etaZc clZc1 w.inp1 w.aux48 alt houterSz houterCan hzcSz hzcCan hrxSz hrxCan halphaC hetaZcC hclZc1C
    hin1 hin1Ge hin1Le hin1Tag hin1Aux hairC hbindZc
  obtain ⟨_, hP5⟩ := mv3_fn87_phase5 tx idx cfg fn hcfg htbl cs ctrl hact st6 w.gSh w.shEvals pRem7 w.outerEvals rx1 w.g0 w.rt0 shared pub96
    (trace54.map (fun x => encodeScriptNum (pack17 x)) ++ encodeEF3_24 alpha :: alt) w.kBetaSh w.kEtaSh w.wsShift
    hst6Sz hgShSz hgShCan hshSz houterSz hrxSz hrxCan hp4Le houterCan hshLen haccBetaSh haccEtaSh hokShift hsh0C hsh1C hbindSh
  obtain ⟨_, hP6⟩ := mv3_fn87_phase6 tx idx cfg fn hcfg htbl cs ctrl hact st10 w.shEvals ry1 w.gSh w.outerEvals rx1 w.g0 w.rt0 shared pub96
    w.aFinal w.qNonce8 alpha betaSh alt w.kGamma w.kEta w.wsWhir0 w.wsWhirFin
    hst10Sz hshSz hgShSz hg0Sz houterSz haFinSz hqNoSz houterCan hsh0C hsh1C hgShCan hg0Can
    haccGamma haccEta hw0Len hwFinLen hokW0 hokWFin hpow
  obtain ⟨_, hP7⟩ := mv3_fn87_phase7 tx idx cfg fn hcfg htbl cs ctrl hact
    (encodeEF3_24 alpha) (encodeEF3_24 betaSh) (encodeEF3_24 gamma) (encodeEF3_24 eta)
    st16 alphaFin alphas0 ry1 rx1 w.rt0 shared pub96 w.m w.qBlob w.posBlob clFin w.mleVal w.inp0 w.inp1 w.aux48 alt
    (mrh3_encodeEF3_24_size alpha) (mrh3_encodeEF3_24_size betaSh) (mrh3_encodeEF3_24_size gamma) (mrh3_encodeEF3_24_size eta)
    hrt0Sz hal0Sz halFinSz hrxSz hrySz halFinCan hclFinC hsharedReassoc hmLt hqBlobSz hposBlobSz hsqzQ
    hin0 hin0Ge hin0Le hin1 hin1Ge hin1Le hin1Tag hin1Aux haFinIn0Can hmleEq hw0C hfinBind
  rw [← hpheadReassoc] at hP3
  rw [mv3FnOps_87_size]
  exact ⟨_, runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hP1 hP2) hP3) hP4) hP5) hP6) hP7⟩

end CashVM.MiniVmV3Cert
