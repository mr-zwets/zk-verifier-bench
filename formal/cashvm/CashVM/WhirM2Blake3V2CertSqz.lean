import CashVM.WhirM2Blake3V2CertBisim
import CashVM.WhirD13V2Spec

/-!
# CashVM.WhirM2Blake3V2CertSqz

Direct zero-`sorry` pure-kernel Lean 4 CashVM separate-spec certifications of 4 core
Fiat-Shamir & radix-16 power-table functions from shipped `whir-m2-blake3-v2/code/blob1.hex`:

1. `m2v2FnBody_64` (`SQZ_EF_PK17`, `0x32`, `48 ops`): rejection-sampled `F_{p³}` squeeze packed
   directly into a canonical 17B-slot Kronecker integer `pack17 e`.
2. `m2v2FnBody_66` (`MK_POW`, `0x1a`, `40 ops`): nested-loop radix-16 power-table generator
   producing `n` × 144-byte tables `mkPowTablesSpec n base`.
3. `m2v2FnBody_67` (`POW_LOOKUP_24`, `0x1b`, `119 ops`): 6-nibble straight-line 24-bit
   exponentiation lookup evaluating `∏_{k=0}^5 f_k((q >> 4k) % 16) mod P`.
4. `m2v2FnBody_6` (`INIT_POW_TABLE`, `0x9a`, `8 ops`): builds the 6 × 144 B `W24_INV` power
   tables via `MK_POW`, pushes `-1` sentinel to `altStack`, and picks stack depth 7.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.WhirM2Blake3V2Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Spec
open CashVM.WhirM2Blake3V2Bytes CashVM.WhirM2Blake3V2Decode CashVM.WhirM2Blake3V2Spec

/-! ## Local Helpers -/

private theorem sqz_ba_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  change (a ++ b).data.size = a.data.size + b.data.size
  rw [ba_data_append, Array.size_append]

private theorem sqz_pBytes_eq :
    ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum P :=
  (encodeScriptNum_of_pos_bytes 18446744069414584321 [0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem sqz_w24InvBytes_eq :
    ByteArray.mk #[0x5d, 0x64, 0x54, 0x44, 0x11, 0x4a, 0xd1, 0xe4, 0x00] =
      encodeScriptNum (Int.ofNat 16488041148801377373) :=
  (encodeScriptNum_of_pos_bytes 16488041148801377373 [0x5d, 0x64, 0x54, 0x44, 0x11, 0x4a, 0xd1, 0xe4] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem sqz_enc_136 : ByteArray.mk #[0x88, 0x00] = encodeScriptNum (Int.ofNat 136) :=
  (encodeScriptNum_of_pos_bytes 136 [0x88] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem sqz_enc_20 : ByteArray.mk #[0x14] = encodeScriptNum (Int.ofNat 20) :=
  (encodeScriptNum_of_pos_bytes 20 [0x14] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem sqz_fitsNum_P : FitsNum P :=
  fitsNum_of_nonneg_lt (bound := P + 1) (by decide) (by decide) (by decide)

private theorem sqz_fitsNum_canon {x : Int} (hx : FpCanon x) : FitsNum x :=
  fitsNum_of_nonneg_lt hx.1 (Int.lt_trans hx.2 (by unfold P pGoldilocks; decide : P < (256 ^ 8 : Int))) (by decide)

private theorem sqz_fitsNum_u64 (n : Nat) (hn : n < 256 ^ 8) : FitsNum (Int.ofNat n) :=
  fitsNum_of_nonneg_lt (Int.natCast_nonneg n) (Int.ofNat_lt.mpr hn) (by decide)

private theorem sqz_fitsNum_mul {a b : Int} (ha : FpCanon a) (hb : FpCanon b) : FitsNum (a * b) := by
  have h1 : 0 ≤ a * b := Int.mul_nonneg ha.1 hb.1
  have h2 : a * b < P * P := by
    have hle1 : a * b ≤ (P - 1) * b := Int.mul_le_mul_of_nonneg_right (by have := ha.2; omega) hb.1
    have hle2 : (P - 1) * b ≤ (P - 1) * (P - 1) :=
      Int.mul_le_mul_of_nonneg_left (by have := hb.2; omega) (by unfold P pGoldilocks; decide)
    have hlt : (P - 1) * (P - 1) < P * P := by unfold P pGoldilocks; decide
    omega
  exact fitsNum_of_nonneg_lt h1 (Int.lt_trans h2 (by unfold P pGoldilocks; decide : P * P < (256 ^ 17 : Int))) (by decide)

private theorem sqz_tmod_P {x : Int} (hx : 0 ≤ x) : Int.tmod x P = x % P :=
  tmod_eq_emod_of_nonneg x P hx (Int.le_of_lt pGoldilocks_pos)

private theorem sqz_decodeNatLE_lt : ∀ (l : List UInt8), decodeNatLE l < 256 ^ l.length
  | [] => by simp [decodeNatLE]
  | b :: rest => by
    have ih := sqz_decodeNatLE_lt rest
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [decodeNatLE, List.length_cons, Nat.pow_succ]
    omega

private theorem sqz_u64_lt (b : ByteArray) (hb : b.size = 8) : decodeNatLE b.data.toList < 256 ^ 8 := by
  have hlen : b.data.toList.length = 8 := hb
  simpa [hlen] using sqz_decodeNatLE_lt b.data.toList

private theorem sqz_pow2_136 : (2 : Nat) ^ 136 = 256 ^ 17 := by
  rw [show (136 : Nat) = 8 * 17 by omega, Nat.pow_mul, show (2 : Nat) ^ 8 = 256 by decide]

private theorem sqz_B136_eq : B136 = (256 : Int) ^ 17 := by
  have hNat : (256 : Nat) ^ 17 = 87112285931760246646623899502532662132736 := by
    rw [show (17 : Nat) = 8 + 8 + 1 by decide, Nat.pow_add, Nat.pow_add,
        show (256 : Nat) ^ 8 = 18446744073709551616 by decide]
  unfold B136
  exact (congrArg Int.ofNat hNat).symm

private theorem sqz_fitsNum_pack17_all (e : EF3) (he : e.canonical) :
    FitsNum (e.c2 * Int.ofNat (2 ^ 136)) ∧
    FitsNum (e.c2 * Int.ofNat (2 ^ 136) + e.c1) ∧
    FitsNum ((e.c2 * Int.ofNat (2 ^ 136) + e.c1) * Int.ofNat (2 ^ 136)) ∧
    FitsNum ((e.c2 * Int.ofNat (2 ^ 136) + e.c1) * Int.ofNat (2 ^ 136) + e.c0) ∧
    (e.c2 * Int.ofNat (2 ^ 136) + e.c1) * Int.ofNat (2 ^ 136) + e.c0 = pack17 e := by
  have hP8 : P < (256 : Int) ^ 8 := by unfold P pGoldilocks; decide
  have hB1 : Int.ofNat (2 ^ 136) = (256 : Int) ^ 17 := by rw [sqz_pow2_136]; rfl
  have hpos17 : (0 : Int) < (256 : Int) ^ 17 := by decide
  have hmul : ∀ a b : Nat, (256 : Int) ^ a * (256 : Int) ^ b = (256 : Int) ^ (a + b) := fun a b => by
    change ((256 : Nat) : Int) ^ a * ((256 : Nat) : Int) ^ b = ((256 : Nat) : Int) ^ (a + b)
    rw [← Int.natCast_pow, ← Int.natCast_pow, ← Int.natCast_pow, ← Int.natCast_mul, ← Nat.pow_add]
  have hlt1 : e.c2 * (256 : Int) ^ 17 < (256 : Int) ^ 25 := by
    have := Int.mul_lt_mul_of_pos_right (Int.lt_trans he.2.2.2 hP8) hpos17
    rw [hmul 8 17] at this; exact this
  have hlt2 : e.c2 * (256 : Int) ^ 17 + e.c1 < (256 : Int) ^ 26 := by
    have h1 : (256 : Int) ^ 25 + (256 : Int) ^ 8 < (256 : Int) ^ 26 := by decide
    have hc1 : e.c1 < (256 : Int) ^ 8 := Int.lt_trans he.2.1.2 hP8
    omega
  have hlt3 : (e.c2 * (256 : Int) ^ 17 + e.c1) * (256 : Int) ^ 17 < (256 : Int) ^ 43 := by
    have := Int.mul_lt_mul_of_pos_right hlt2 hpos17
    rw [hmul 26 17] at this; exact this
  have hlt4 : (e.c2 * (256 : Int) ^ 17 + e.c1) * (256 : Int) ^ 17 + e.c0 < (256 : Int) ^ 44 := by
    have h1 : (256 : Int) ^ 43 + (256 : Int) ^ 8 < (256 : Int) ^ 44 := by decide
    have hc0 : e.c0 < (256 : Int) ^ 8 := Int.lt_trans he.1.2 hP8
    omega
  have hnn1 : 0 ≤ e.c2 * (256 : Int) ^ 17 := Int.mul_nonneg he.2.2.1 (Int.le_of_lt hpos17)
  have hnn2 : 0 ≤ e.c2 * (256 : Int) ^ 17 + e.c1 := Int.add_nonneg hnn1 he.2.1.1
  have hnn3 : 0 ≤ (e.c2 * (256 : Int) ^ 17 + e.c1) * (256 : Int) ^ 17 := Int.mul_nonneg hnn2 (Int.le_of_lt hpos17)
  have hnn4 : 0 ≤ (e.c2 * (256 : Int) ^ 17 + e.c1) * (256 : Int) ^ 17 + e.c0 := Int.add_nonneg hnn3 he.1.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hB1]; exact fitsNum_of_nonneg_lt hnn1 hlt1 (by decide)
  · rw [hB1]; exact fitsNum_of_nonneg_lt hnn2 hlt2 (by decide)
  · rw [hB1]; exact fitsNum_of_nonneg_lt hnn3 hlt3 (by decide)
  · rw [hB1]; exact fitsNum_of_nonneg_lt hnn4 hlt4 (by decide)
  · unfold pack17 B272; rw [hB1, sqz_B136_eq, Int.add_mul, Int.mul_assoc]; omega

private theorem sqz_encode_num2bin9_eq (x : Int) (hx : FpCanon x) :
    padScriptNum (encodeScriptNum x) 9 = some (ByteArray.mk (encodeNatFixed 9 x.toNat).toArray) :=
  pad9_of_fpCanon x hx

private theorem sqz_encode_num2bin9_one :
    padScriptNum (encodeScriptNum (Int.ofNat 1)) 9 = some (ByteArray.mk (encodeNatFixed 9 1).toArray) :=
  pad9_of_fpCanon 1 ⟨by decide, by unfold P pGoldilocks; decide⟩

private theorem sqz_mkPowIter_props :
    ∀ (k : Nat) (val step : Int) (tbl : ByteArray),
      FpCanon val → FpCanon step →
      let (v', t') := mkPowIter k val step tbl
      FpCanon v' ∧ t'.size = tbl.size + 9 * k
  | 0, val, _, tbl, hval, _ => ⟨hval, by simp [mkPowIter]⟩
  | k + 1, val, step, tbl, hval, hstep => by
    simp only [mkPowIter, mkPowStep]
    have hmulC : FpCanon ((val * step) % P) :=
      ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
    have ih := sqz_mkPowIter_props k ((val * step) % P) step
      (tbl ++ ByteArray.mk (encodeNatFixed 9 val.toNat).toArray) hmulC hstep
    have hsz : (tbl ++ ByteArray.mk (encodeNatFixed 9 val.toNat).toArray).size = tbl.size + 9 := by
      rw [sqz_ba_size_append]; rfl
    rcases ih with ⟨hv, hs⟩
    exact ⟨hv, by rw [hs, hsz]; omega⟩

private theorem sqz_mkPowWindow_props (step : Int) (hstep : FpCanon step) :
    FpCanon (mkPowWindow step).1 ∧ (mkPowWindow step).2.size = 144 := by
  have h := sqz_mkPowIter_props 15 step step (ByteArray.mk (encodeNatFixed 9 1).toArray) hstep hstep
  exact ⟨h.1, by change (mkPowWindow step).2.size = 144; have hs := h.2; simp only [mkPowWindow]; exact hs⟩

private theorem sqz_enc_small_1 :
    encodeScriptNum (Int.ofNat 1) = ByteArray.mk #[0x01] :=
  encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem sqz_fitsNum_max {a b : Int} (ha : FitsNum a) (hb : FitsNum b) : FitsNum (max a b) := by
  change FitsNum (if a ≤ b then b else a)
  split <;> assumption

private theorem sqz_max_lt_iff (a b c : Int) :
    max (max a b) c < P ↔ a < P ∧ b < P ∧ c < P := by
  change (if (if a ≤ b then b else a) ≤ c then c else if a ≤ b then b else a) < P ↔ _
  split <;> split <;> omega

private theorem sqz_decodeEF3_nonneg (bs : ByteArray) :
    0 ≤ (decodeEF3_24 bs).c0 ∧ 0 ≤ (decodeEF3_24 bs).c1 ∧ 0 ≤ (decodeEF3_24 bs).c2 := by
  unfold decodeEF3_24
  dsimp only
  change 0 ≤ decodeScriptNum (_ ++ zeroByte) ∧ 0 ≤ decodeScriptNum (_ ++ zeroByte) ∧ 0 ≤ decodeScriptNum (_ ++ zeroByte)
  rw [decodeScriptNum_append_zero, decodeScriptNum_append_zero, decodeScriptNum_append_zero]
  exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _⟩

/-! ## Section 1: `m2v2FnBody_64` (`SQZ_EF_PK17`, `48 ops`, `id = 0x32`) -/

private theorem fn64_size : m2v2FnOps_64.size = 48 := rfl

private theorem fn64_op (i : Nat) (hi : i < 48) :
    m2v2FnOps_64[i]'(by rw [fn64_size]; exact hi) =
    if h0 : i < 40 then m2v2Fn_64__c0[i]'h0
    else m2v2Fn_64__c1[i - 40]'(by rw [m2v2Fn_64__sz_c1]; omega) := by
  unfold m2v2FnOps_64
  split
  · next h0 => rw [Array.getElem_append_left (by rw [m2v2Fn_64__sz_c0]; omega)]; rfl
  · next h0 => rw [Array.getElem_append_right (by rw [m2v2Fn_64__sz_c0]; omega)]; simp only [m2v2Fn_64__sz_c0]

private theorem fn64_step_after_hash (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (st' : ByteArray) (rest alt : List ByteArray) (hst'Sz : st'.size = 32) :
    let e := decodeEF3_24 (st'.extract 0 24)
    let ok := decide (max (max e.c2 e.c1) e.c0 < P)
    RunsTo 28
      { ops := m2v2FnOps_64, ip := 4, codeSep := cs, stack := st' :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_64, ip := 32, codeSep := cs,
        stack := encodeBool ok :: encodeBool ok ::
                 encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: st' :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro e ok
  have hst'24 : (st'.extract 8 32).size = 24 := by rw [ba_size_extract _ 8 32 (by omega), hst'Sz]; decide
  have hb0 : (st'.extract 0 8).size = 8 := by rw [ba_size_extract _ 0 8 (by omega), hst'Sz]; decide
  have hb1 : (st'.extract 8 16).size = 8 := by rw [ba_size_extract _ 8 16 (by omega), hst'Sz]; decide
  have hb2 : (st'.extract 16 24).size = 8 := by rw [ba_size_extract _ 16 24 (by omega), hst'Sz]; decide
  have he1 : (st'.extract 8 32).extract 0 8 = st'.extract 8 16 := by
    have h := ba_extract_extract st' 8 32 0 8 (by omega) (by omega); simpa using h
  have he1b : (st'.extract 8 32).extract 8 24 = st'.extract 16 32 := by
    have h := ba_extract_extract st' 8 32 8 16 (by omega) (by omega); simpa using h
  have he2 : (st'.extract 16 32).extract 0 8 = st'.extract 16 24 := by
    have h := ba_extract_extract st' 16 32 0 8 (by omega) (by omega); simpa using h
  have h0e : (st'.extract 0 24).extract 0 8 = st'.extract 0 8 := by
    have h := ba_extract_extract st' 0 24 0 8 (by omega) (by omega); simpa using h
  have h1e : (st'.extract 0 24).extract 8 16 = st'.extract 8 16 := by
    have h := ba_extract_extract st' 0 24 8 8 (by omega) (by omega); simpa using h
  have h2e : (st'.extract 0 24).extract 16 24 = st'.extract 16 24 := by
    have h := ba_extract_extract st' 0 24 16 8 (by omega) (by omega); simpa using h
  have hc0Eq : decodeScriptNum (st'.extract 0 8 ++ ByteArray.mk #[0x00]) = e.c0 := by
    dsimp only [e, decodeEF3_24]; rw [h0e]
  have hc1Eq : decodeScriptNum (st'.extract 8 16 ++ ByteArray.mk #[0x00]) = e.c1 := by
    dsimp only [e, decodeEF3_24]; rw [h1e]
  have hc2Eq : decodeScriptNum (st'.extract 16 24 ++ ByteArray.mk #[0x00]) = e.c2 := by
    dsimp only [e, decodeEF3_24]; rw [h2e]
  have hf0 : FitsNum e.c0 := by
    rw [← hc0Eq]; change FitsNum (decodeScriptNum (st'.extract 0 8 ++ zeroByte))
    rw [decodeScriptNum_append_zero]; exact sqz_fitsNum_u64 _ (sqz_u64_lt _ hb0)
  have hf1 : FitsNum e.c1 := by
    rw [← hc1Eq]; change FitsNum (decodeScriptNum (st'.extract 8 16 ++ zeroByte))
    rw [decodeScriptNum_append_zero]; exact sqz_fitsNum_u64 _ (sqz_u64_lt _ hb1)
  have hf2 : FitsNum e.c2 := by
    rw [← hc2Eq]; change FitsNum (decodeScriptNum (st'.extract 16 24 ++ zeroByte))
    rw [decodeScriptNum_append_zero]; exact sqz_fitsNum_u64 _ (sqz_u64_lt _ hb2)
  have hfM1 : FitsNum (max e.c2 e.c1) := sqz_fitsNum_max hf2 hf1
  have hfM2 : FitsNum (max (max e.c2 e.c1) e.c0) := sqz_fitsNum_max hfM1 hf0
  have hA1 : RunsTo 8
      { ops := m2v2FnOps_64, ip := 4, codeSep := cs, stack := st' :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_64, ip := 12, codeSep := cs,
        stack := st'.extract 16 24 :: st'.extract 8 16 :: st'.extract 0 8 :: st' :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+0)))))))) (by decide)
    apply rt_dup hact (by rw [fn64_size]; omega) (by rw [fn64_op 4 (by decide)]; rfl)
    apply rt_smallInt 8 hact (by rw [fn64_size]; omega) (by rw [fn64_op 5 (by decide)]; rfl)
    apply rt_split hcfg hact (by rw [fn64_size]; omega) (by rw [fn64_op 6 (by decide)]; rfl) (fitsNum_small 8 (by decide)) (by change 8 ≤ st'.size; omega)
    rw [show st'.size = 32 from hst'Sz]
    apply rt_smallInt 8 hact (by rw [fn64_size]; omega) (by rw [fn64_op 7 (by decide)]; rfl)
    apply rt_split hcfg hact (by rw [fn64_size]; omega) (by rw [fn64_op 8 (by decide)]; rfl) (fitsNum_small 8 (by decide)) (by change 8 ≤ (st'.extract 8 32).size; omega)
    rw [show (st'.extract 8 32).size = 24 from hst'24, he1, he1b]
    apply rt_smallInt 8 hact (by rw [fn64_size]; omega) (by rw [fn64_op 9 (by decide)]; rfl)
    apply rt_split hcfg hact (by rw [fn64_size]; omega) (by rw [fn64_op 10 (by decide)]; rfl) (fitsNum_small 8 (by decide))
      (by change 8 ≤ (st'.extract 16 32).size; rw [ba_size_extract _ 16 32 (by omega), hst'Sz]; decide)
    apply rt_drop hact (by rw [fn64_size]; omega) (by rw [fn64_op 11 (by decide)]; rfl)
    rw [he2]
    exact runsTo_refl _
  have hA2 : RunsTo 7
      { ops := m2v2FnOps_64, ip := 12, codeSep := cs,
        stack := st'.extract 16 24 :: st'.extract 8 16 :: st'.extract 0 8 :: st' :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_64, ip := 19, codeSep := cs,
        stack := encodeScriptNum e.c0 :: encodeScriptNum e.c2 :: st'.extract 8 16 :: st' :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+0))))))) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (by rw [fn64_size]; omega) (by rw [fn64_op 12 (by decide)]; rfl) (by decide) (by decide)
    apply rt_cat hcfg hact (by rw [fn64_size]; omega) (by rw [fn64_op 13 (by decide)]; rfl) (by change (st'.extract 16 24 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [sqz_ba_size_append, hb2]; decide)
    apply rt_bin2num hcfg hact (by rw [fn64_size]; omega) (by rw [fn64_op 14 (by decide)]; rfl) (by change (st'.extract 16 24 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [sqz_ba_size_append, hb2]; decide) (by rw [hc2Eq]; exact hf2)
    rw [hc2Eq]
    apply rt_rot hact (by rw [fn64_size]; omega) (by rw [fn64_op 15 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (by rw [fn64_size]; omega) (by rw [fn64_op 16 (by decide)]; rfl) (by decide) (by decide)
    apply rt_cat hcfg hact (by rw [fn64_size]; omega) (by rw [fn64_op 17 (by decide)]; rfl) (by change (st'.extract 0 8 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [sqz_ba_size_append, hb0]; decide)
    apply rt_bin2num hcfg hact (by rw [fn64_size]; omega) (by rw [fn64_op 18 (by decide)]; rfl) (by change (st'.extract 0 8 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [sqz_ba_size_append, hb0]; decide) (by rw [hc0Eq]; exact hf0)
    rw [hc0Eq]
    exact runsTo_refl _
  have hA : RunsTo 15
      { ops := m2v2FnOps_64, ip := 4, codeSep := cs, stack := st' :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_64, ip := 19, codeSep := cs,
        stack := encodeScriptNum e.c0 :: encodeScriptNum e.c2 :: st'.extract 8 16 :: st' :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
    rt_cast_cost (by decide) (runsTo_trans hA1 hA2)
  have hB : RunsTo 13
      { ops := m2v2FnOps_64, ip := 19, codeSep := cs,
        stack := encodeScriptNum e.c0 :: encodeScriptNum e.c2 :: st'.extract 8 16 :: st' :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_64, ip := 32, codeSep := cs,
        stack := encodeBool ok :: encodeBool ok ::
                 encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: st' :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))) (by decide)
    apply rt_rot hact (by rw [fn64_size]; omega) (by rw [fn64_op 19 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (by rw [fn64_size]; omega) (by rw [fn64_op 20 (by decide)]; rfl) (by decide) (by decide)
    apply rt_cat hcfg hact (by rw [fn64_size]; omega) (by rw [fn64_op 21 (by decide)]; rfl) (by change (st'.extract 8 16 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [sqz_ba_size_append, hb1]; decide)
    apply rt_bin2num hcfg hact (by rw [fn64_size]; omega) (by rw [fn64_op 22 (by decide)]; rfl) (by change (st'.extract 8 16 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [sqz_ba_size_append, hb1]; decide) (by rw [hc1Eq]; exact hf1)
    rw [hc1Eq]
    apply rt_rot hact (by rw [fn64_size]; omega) (by rw [fn64_op 23 (by decide)]; rfl)
    apply rt_2dup hact (by rw [fn64_size]; omega) (by rw [fn64_op 24 (by decide)]; rfl)
    apply rt_max hcfg hact (by rw [fn64_size]; omega) (by rw [fn64_op 25 (by decide)]; rfl) hf1 hf2
    have hifMax : ∀ x y : Int, (if x > y then x else y) = max y x := fun x y => by
      change (if x > y then x else y) = if y ≤ x then x else y; split <;> split <;> omega
    rw [hifMax e.c1 e.c2]
    apply rt_smallInt 3 hact (by rw [fn64_size]; omega) (by rw [fn64_op 26 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [fn64_size]; omega) (by rw [fn64_op 27 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_max hcfg hact (by rw [fn64_size]; omega) (by rw [fn64_op 28 (by decide)]; rfl) hfM1 hf0
    rw [show (if max e.c2 e.c1 > e.c0 then max e.c2 e.c1 else e.c0) = max (max e.c2 e.c1) e.c0 by
      change _ = if max e.c2 e.c1 ≤ e.c0 then e.c0 else max e.c2 e.c1; split <;> split <;> omega]
    apply rt_push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]) hcfg hact (by rw [fn64_size]; omega) (by rw [fn64_op 29 (by decide)]; rfl) (by decide) (by decide)
    rw [sqz_pBytes_eq]
    apply rt_lt hcfg hact (by rw [fn64_size]; omega) (by rw [fn64_op 30 (by decide)]; rfl) hfM2 sqz_fitsNum_P
    apply rt_dup hact (by rw [fn64_size]; omega) (by rw [fn64_op 31 (by decide)]; rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

private theorem fn64_step_core (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (st : ByteArray) (rest alt : List ByteArray) (hstSz : st.size = 32) :
    let st' := Sha256.sha256 (st ++ ByteArray.mk #[0x01])
    let e := decodeEF3_24 (st'.extract 0 24)
    let ok := decide (max (max e.c2 e.c1) e.c0 < P)
    RunsTo 31
      { ops := m2v2FnOps_64, ip := 1, codeSep := cs, stack := st :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_64, ip := 32, codeSep := cs,
        stack := encodeBool ok :: encodeBool ok ::
                 encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: st' :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hcatSz : (st ++ ByteArray.mk #[0x01]).size ≤ 10000 := by rw [sqz_ba_size_append, hstSz]; decide
  have hPre : RunsTo 3
      { ops := m2v2FnOps_64, ip := 1, codeSep := cs, stack := st :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_64, ip := 4, codeSep := cs, stack := Sha256.sha256 (st ++ ByteArray.mk #[0x01]) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+0))) (by decide)
    apply rt_smallInt 1 hact (by rw [fn64_size]; omega) (by rw [fn64_op 1 (by decide)]; rfl)
    rw [sqz_enc_small_1]
    apply rt_cat hcfg hact (by rw [fn64_size]; omega) (by rw [fn64_op 2 (by decide)]; rfl) hcatSz
    apply rt_sha256 hact (by rw [fn64_size]; omega) (by rw [fn64_op 3 (by decide)]; rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by decide)
    (runsTo_trans hPre (fn64_step_after_hash tx idx cfg hcfg fn cs ctrl hact _ rest alt (sha256_size _)))

private theorem fn64_skip_if :
    ∀ k (hk : k < 8), isNonControlOp (m2v2FnOps_64[33 + k]'(by rw [fn64_size]; omega)) = true := by
  intro k hk
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (rw [fn64_op _ (by decide)]; rfl)

private theorem fn64_skip_else :
    ∀ k (hk : k < 4), isNonControlOp (m2v2FnOps_64[42 + k]'(by rw [fn64_size]; omega)) = true := by
  intro k hk
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hc with rfl|rfl|rfl|rfl <;> (rw [fn64_op _ (by decide)]; rfl)

private theorem fn64_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (rest alt : List ByteArray) :
    ∀ (k : Nat) (st : ByteArray),
      st.size = 32 → SqzAcceptsAt k st →
      let (stF, eF) := sqzEfIter k st
      RunsTo (47 * (k + 1))
        { ops := m2v2FnOps_64, ip := 1, codeSep := cs, stack := st :: rest,
          altStack := alt, controlStack := .loop 0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_64, ip := 48, codeSep := cs,
          stack := encodeScriptNum (pack17 eF) :: stF :: rest,
          altStack := alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 0 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hactT : executionIsActive (.cond true :: .loop 0 false :: ctrl) = true := by simp [executionIsActive, hact]
  intro k
  induction k with
  | zero =>
    intro st hstSz hacc
    simp only [SqzAcceptsAt, sqzEfIter, sqzEfStep] at hacc ⊢
    have hst'Sz : (Sha256.sha256 (st ++ ByteArray.mk #[0x01])).size = 32 := sha256_size _
    generalize hst'Def : Sha256.sha256 (st ++ ByteArray.mk #[0x01]) = st' at hacc hst'Sz ⊢
    let e := decodeEF3_24 (st'.extract 0 24)
    have h0e : (st'.extract 0 24).extract 0 8 = st'.extract 0 8 := by
      have h := ba_extract_extract st' 0 24 0 8 (by omega) (by omega); simpa using h
    have h1e : (st'.extract 0 24).extract 8 16 = st'.extract 8 16 := by
      have h := ba_extract_extract st' 0 24 8 8 (by omega) (by omega); simpa using h
    have h2e : (st'.extract 0 24).extract 16 24 = st'.extract 16 24 := by
      have h := ba_extract_extract st' 0 24 16 8 (by omega) (by omega); simpa using h
    have heEq : e = { c0 := decodeScriptNum (st'.extract 0 8 ++ ByteArray.mk #[0x00]),
                      c1 := decodeScriptNum (st'.extract 8 16 ++ ByteArray.mk #[0x00]),
                      c2 := decodeScriptNum (st'.extract 16 24 ++ ByteArray.mk #[0x00]) } := by
      dsimp only [e, decodeEF3_24]; rw [h0e, h1e, h2e]
    have heC : e.canonical := by rw [heEq]; exact hacc
    have hokT : decide (max (max e.c2 e.c1) e.c0 < P) = true :=
      decide_eq_true ((sqz_max_lt_iff e.c2 e.c1 e.c0).mpr ⟨heC.2.2.2, heC.2.1.2, heC.1.2⟩)
    have hCore := fn64_step_core tx idx cfg hcfg fn cs (.loop 0 false :: ctrl) hactL st rest alt hstSz
    dsimp only at hCore; rw [hst'Def] at hCore; change RunsTo 31 _ { ops := m2v2FnOps_64, ip := 32, codeSep := cs, stack := encodeBool (decide (max (max e.c2 e.c1) e.c0 < P)) :: encodeBool (decide (max (max e.c2 e.c1) e.c0 < P)) :: encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: st' :: rest, altStack := alt, controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } at hCore
    rw [hokT] at hCore
    have hIf := runsTo_if_enter
      { ops := m2v2FnOps_64, ip := 32, codeSep := cs,
        stack := encodeBool true :: encodeBool true :: encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: st' :: rest,
        altStack := alt, controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (encodeBool true) _ rfl hactL (by dsimp only; rw [fn64_size]; omega) (by dsimp only; rw [fn64_op 32 (by decide)]; rfl) rfl
    dsimp only at hIf; rw [show toBool (encodeBool true) = true by decide] at hIf
    obtain ⟨hfA, hfB, hfC, hfD, hpk⟩ := sqz_fitsNum_pack17_all e heC
    have hBody : RunsTo 8
        { ops := m2v2FnOps_64, ip := 33, codeSep := cs,
          stack := encodeBool true :: encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: st' :: rest,
          altStack := alt, controlStack := .cond true :: .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_64, ip := 41, codeSep := cs,
          stack := encodeScriptNum 1 :: encodeScriptNum (pack17 e) :: st' :: rest,
          altStack := alt, controlStack := .cond true :: .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+0)))))))) (by decide)
      apply rt_drop hactT (by rw [fn64_size]; omega) (by rw [fn64_op 33 (by decide)]; rfl)
      apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x00]) hcfg hactT (by rw [fn64_size]; omega) (by rw [fn64_op 34 (by decide)]; rfl) (by decide) (by decide)
      rw [sqz_enc_136]
      apply rt_lshift hcfg hactT (by rw [fn64_size]; omega) (by rw [fn64_op 35 (by decide)]; rfl) (sqz_fitsNum_canon heC.2.2) (fitsNum_small 136 (by decide)) (by decide) hfA
      apply rt_add hcfg hactT (by rw [fn64_size]; omega) (by rw [fn64_op 36 (by decide)]; rfl) (sqz_fitsNum_canon heC.2.1) hfA (by rw [Int.add_comm]; exact hfB)
      rw [Int.add_comm e.c1]
      apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x00]) hcfg hactT (by rw [fn64_size]; omega) (by rw [fn64_op 37 (by decide)]; rfl) (by decide) (by decide)
      rw [sqz_enc_136]
      apply rt_lshift hcfg hactT (by rw [fn64_size]; omega) (by rw [fn64_op 38 (by decide)]; rfl) hfB (fitsNum_small 136 (by decide)) (by decide) hfC
      apply rt_add hcfg hactT (by rw [fn64_size]; omega) (by rw [fn64_op 39 (by decide)]; rfl) (sqz_fitsNum_canon heC.1) hfC (by rw [Int.add_comm]; exact hfD)
      rw [Int.add_comm e.c0, hpk]
      apply rt_smallInt 1 hactT (by rw [fn64_size]; omega) (by rw [fn64_op 40 (by decide)]; rfl)
      exact runsTo_refl _
    have hElse := runsTo_else
      { ops := m2v2FnOps_64, ip := 41, codeSep := cs,
        stack := encodeScriptNum 1 :: encodeScriptNum (pack17 e) :: st' :: rest,
        altStack := alt, controlStack := .cond true :: .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true (.loop 0 false :: ctrl) rfl (by dsimp only; rw [fn64_size]; omega) (by dsimp only; rw [fn64_op 41 (by decide)]; rfl) rfl
    dsimp only at hElse
    rw [show (!true) = false by decide, show 41 + 1 = 42 by decide] at hElse
    have hSkip := runsTo_skip_inactive
      { ops := m2v2FnOps_64, ip := 42, codeSep := cs,
        stack := encodeScriptNum 1 :: encodeScriptNum (pack17 e) :: st' :: rest,
        altStack := alt, controlStack := .cond false :: .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      4 rfl (by simp [executionIsActive]) (by dsimp only; rw [fn64_size]; omega) fn64_skip_else
    dsimp only at hSkip
    rw [show 42 + 4 = 46 by decide] at hSkip
    have hEnd := runsTo_endif
      { ops := m2v2FnOps_64, ip := 46, codeSep := cs,
        stack := encodeScriptNum 1 :: encodeScriptNum (pack17 e) :: st' :: rest,
        altStack := alt, controlStack := .cond false :: .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false (.loop 0 false :: ctrl) rfl (by dsimp only; rw [fn64_size]; omega) (by dsimp only; rw [fn64_op 46 (by decide)]; rfl) rfl
    dsimp only at hEnd
    rw [show 46 + 1 = 47 by decide] at hEnd
    have hUntil := runsTo_until_exit
      { ops := m2v2FnOps_64, ip := 47, codeSep := cs,
        stack := encodeScriptNum 1 :: encodeScriptNum (pack17 e) :: st' :: rest,
        altStack := alt, controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      0 ctrl (encodeScriptNum 1) (encodeScriptNum (pack17 e) :: st' :: rest)
      rfl hact (by dsimp only; rw [fn64_size]; omega) (by dsimp only; rw [fn64_op 47 (by decide)]; rfl) rfl rfl ((toBool_encode_iff 1).mpr (by decide))
    dsimp only at hUntil
    rw [show 47 + 1 = 48 by decide] at hUntil
    rw [heEq] at hCore hIf hBody hElse hSkip hEnd hUntil
    exact rt_cast_cost (c1 := 31 + 1 + 8 + 1 + 4 + 1 + 1) (c2 := 47 * (0 + 1)) (by decide)
      (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hCore hIf) hBody) hElse) hSkip) hEnd) hUntil)
  | succ m ih =>
    intro st hstSz hacc
    rcases hacc with ⟨hrej, haccRest⟩
    simp only [sqzEfIter, sqzEfStep]
    have hst'Sz : (Sha256.sha256 (st ++ ByteArray.mk #[0x01])).size = 32 := sha256_size _
    generalize hst'Def : Sha256.sha256 (st ++ ByteArray.mk #[0x01]) = st' at hrej haccRest hst'Sz ⊢
    let e := decodeEF3_24 (st'.extract 0 24)
    have h0e : (st'.extract 0 24).extract 0 8 = st'.extract 0 8 := by
      have h := ba_extract_extract st' 0 24 0 8 (by omega) (by omega); simpa using h
    have h1e : (st'.extract 0 24).extract 8 16 = st'.extract 8 16 := by
      have h := ba_extract_extract st' 0 24 8 8 (by omega) (by omega); simpa using h
    have h2e : (st'.extract 0 24).extract 16 24 = st'.extract 16 24 := by
      have h := ba_extract_extract st' 0 24 16 8 (by omega) (by omega); simpa using h
    have heEq : e = { c0 := decodeScriptNum (st'.extract 0 8 ++ ByteArray.mk #[0x00]),
                      c1 := decodeScriptNum (st'.extract 8 16 ++ ByteArray.mk #[0x00]),
                      c2 := decodeScriptNum (st'.extract 16 24 ++ ByteArray.mk #[0x00]) } := by
      dsimp only [e, decodeEF3_24]; rw [h0e, h1e, h2e]
    have ⟨h0n, h1n, h2n⟩ := sqz_decodeEF3_nonneg (st'.extract 0 24)
    have hokF : decide (max (max e.c2 e.c1) e.c0 < P) = false := by
      apply decide_eq_false; intro hlt
      obtain ⟨h2, h1, h0⟩ := (sqz_max_lt_iff e.c2 e.c1 e.c0).mp hlt
      have heC : e.canonical := ⟨⟨h0n, h0⟩, ⟨h1n, h1⟩, ⟨h2n, h2⟩⟩
      rw [heEq] at heC
      simp only [sqzEfStep, hst'Def] at hrej
      exact hrej heC
    have hCore := fn64_step_core tx idx cfg hcfg fn cs (.loop 0 false :: ctrl) hactL st rest alt hstSz
    dsimp only at hCore; rw [hst'Def] at hCore
    change RunsTo 31 _ { ops := m2v2FnOps_64, ip := 32, codeSep := cs, stack := encodeBool (decide (max (max e.c2 e.c1) e.c0 < P)) :: encodeBool (decide (max (max e.c2 e.c1) e.c0 < P)) :: encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: st' :: rest, altStack := alt, controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } at hCore
    rw [hokF] at hCore
    have hIf := runsTo_if_enter
      { ops := m2v2FnOps_64, ip := 32, codeSep := cs,
        stack := encodeBool false :: encodeBool false :: encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: st' :: rest,
        altStack := alt, controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (encodeBool false) _ rfl hactL (by dsimp only; rw [fn64_size]; omega) (by dsimp only; rw [fn64_op 32 (by decide)]; rfl) rfl
    dsimp only at hIf; rw [show toBool (encodeBool false) = false by decide] at hIf
    have hSkip := runsTo_skip_inactive
      { ops := m2v2FnOps_64, ip := 33, codeSep := cs,
        stack := encodeBool false :: encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: st' :: rest,
        altStack := alt, controlStack := .cond false :: .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      8 rfl (by simp [executionIsActive]) (by dsimp only; rw [fn64_size]; omega) fn64_skip_if
    dsimp only at hSkip
    have hElse := runsTo_else
      { ops := m2v2FnOps_64, ip := 41, codeSep := cs,
        stack := encodeBool false :: encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: st' :: rest,
        altStack := alt, controlStack := .cond false :: .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false (.loop 0 false :: ctrl) rfl (by dsimp only; rw [fn64_size]; omega) (by dsimp only; rw [fn64_op 41 (by decide)]; rfl) rfl
    dsimp only at hElse
    have hBody : RunsTo 4
        { ops := m2v2FnOps_64, ip := 42, codeSep := cs,
          stack := encodeBool false :: encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: st' :: rest,
          altStack := alt, controlStack := .cond true :: .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_64, ip := 46, codeSep := cs,
          stack := ByteArray.empty :: st' :: rest,
          altStack := alt, controlStack := .cond true :: .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1+(1+(1+(1+0)))) (by decide)
      apply rt_drop hactT (by rw [fn64_size]; omega) (by rw [fn64_op 42 (by decide)]; rfl)
      apply rt_2drop hactT (by rw [fn64_size]; omega) (by rw [fn64_op 43 (by decide)]; rfl)
      apply rt_drop hactT (by rw [fn64_size]; omega) (by rw [fn64_op 44 (by decide)]; rfl)
      apply rt_push .op0 ByteArray.empty hcfg hactT (by rw [fn64_size]; omega) (by rw [fn64_op 45 (by decide)]; rfl) (by decide) (by decide)
      exact runsTo_refl _
    have hEnd := runsTo_endif
      { ops := m2v2FnOps_64, ip := 46, codeSep := cs,
        stack := ByteArray.empty :: st' :: rest,
        altStack := alt, controlStack := .cond true :: .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true (.loop 0 false :: ctrl) rfl (by dsimp only; rw [fn64_size]; omega) (by dsimp only; rw [fn64_op 46 (by decide)]; rfl) rfl
    dsimp only at hEnd
    have hUntil := runsTo_until_continue
      { ops := m2v2FnOps_64, ip := 47, codeSep := cs,
        stack := ByteArray.empty :: st' :: rest,
        altStack := alt, controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      0 ctrl ByteArray.empty (st' :: rest) rfl hact (by dsimp only; rw [fn64_size]; omega) (by dsimp only; rw [fn64_op 47 (by decide)]; rfl) rfl rfl (by decide)
    have hIter := rt_cast_cost (c1 := 31 + 1 + 8 + 1 + 4 + 1 + 1) (c2 := 47) (by decide)
      (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hCore hIf) hSkip) hElse) hBody) hEnd) hUntil)
    simp only [sqzEfStep, hst'Def] at haccRest
    have hRec := ih st' hst'Sz haccRest
    exact rt_cast_cost (by omega) (runsTo_trans hIter hRec)

/-- **Certified `m2v2FnBody_64` (`SQZ_EF_PK17`, `48 ops`, `id = 0x32`):**
    rejection-samples canonical `EF3` element `(stF, eF) = sqzEfIter k st` and packs `eF` directly
    into canonical 17B-slot Kronecker integer `pack17 eF` at exact cost `1 + 47 * (k + 1)`. -/
theorem cert_m2v2_fn64_SQZ_EF_PK17 :
    FnSpec m2v2FnOps_64 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (st : ByteArray) (rest : List ByteArray),
        st.size = 32 ∧ SqzAcceptsAt k st ∧
        cost = 1 + 47 * (k + 1) ∧
        let (stF, eF) := sqzEfIter k st
        sin = st :: rest ∧
        sout = encodeScriptNum (pack17 eF) :: stF :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, halt, hfn, k, st, rest, hstSz, hacc, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hBeg := runsTo_begin
    { ops := m2v2FnOps_64, ip := 0, codeSep := cs, stack := st :: rest,
      altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (by dsimp only; rw [fn64_size]; omega) (by dsimp only; rw [fn64_op 0 (by decide)]; rfl)
  have hL := fn64_loop tx idx cfg hcfg fnOut cs ctrl hact rest altOut k st hstSz hacc
  rw [fn64_size]
  exact runsTo_trans hBeg hL

/-! ## Section 2: `m2v2FnBody_66` (`MK_POW`, `40 ops`, `id = 0x1a`) -/

private theorem fn66_inner_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (step : Int) (hstep : FpCanon step) (rest altBase : List ByteArray) :
    ∀ (k : Nat) (val : Int) (tbl : ByteArray),
      1 ≤ k → k ≤ 15 → FpCanon val → tbl.size + 9 * k ≤ 144 →
      let (valF, tblF) := mkPowIter k val step tbl
      RunsTo (18 * k)
        { ops := m2v2FnOps_66, ip := 9, codeSep := cs,
          stack := encodeScriptNum val :: tbl :: encodeScriptNum step :: rest,
          altStack := encodeScriptNum (Int.ofNat k) :: altBase,
          controlStack := .loop 8 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_66, ip := 27, codeSep := cs,
          stack := encodeScriptNum valF :: tblF :: encodeScriptNum step :: rest,
          altStack := encodeScriptNum 0 :: altBase, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 8 false :: ctrl) = true := by simp [executionIsActive, hact]
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ m ih =>
    intro val tbl _ hmLe hval htblSz
    have hfVal := sqz_fitsNum_canon hval
    have hfStep := sqz_fitsNum_canon hstep
    have hfMul := sqz_fitsNum_mul hval hstep
    have hNextC : FpCanon ((val * step) % P) :=
      ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
    have htmod : Int.tmod (val * step) P = (val * step) % P := sqz_tmod_P (Int.mul_nonneg hval.1 hstep.1)
    have hnb := sqz_encode_num2bin9_eq val hval
    have hfK := fitsNum_small (m + 1) (by omega)
    have hfM := fitsNum_small m (by omega)
    have hStep : RunsTo 17
        { ops := m2v2FnOps_66, ip := 9, codeSep := cs,
          stack := encodeScriptNum val :: tbl :: encodeScriptNum step :: rest,
          altStack := encodeScriptNum (Int.ofNat (m + 1)) :: altBase,
          controlStack := .loop 8 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_66, ip := 26, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat m == 0) = true then 1 else 0) ::
                   encodeScriptNum ((val * step) % P) ::
                   (tbl ++ ByteArray.mk (encodeNatFixed 9 val.toNat).toArray) ::
                   encodeScriptNum step :: rest,
          altStack := encodeScriptNum (Int.ofNat m) :: altBase,
          controlStack := .loop 8 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))))) (by decide)
      apply rt_dup hactL (by decide) rfl
      apply rt_smallInt 9 hactL (by decide) rfl
      apply rt_num2bin hcfg hactL (by decide) rfl (fitsNum_small 9 (by decide)) (by decide) hfVal hnb
      apply rt_rot hactL (by decide) rfl
      apply rt_swap hactL (by decide) rfl
      apply rt_cat hcfg hactL (by decide) rfl (by change (tbl ++ ByteArray.mk (encodeNatFixed 9 val.toNat).toArray).size ≤ 10000; rw [sqz_ba_size_append]; change tbl.size + 9 ≤ 10000; omega)
      apply rt_swap hactL (by decide) rfl
      apply rt_smallInt 2 hactL (by decide) rfl
      apply rt_pick hcfg hactL (by decide) rfl (fitsNum_small 2 (by decide)) rfl
      apply rt_mul hcfg hactL (by decide) rfl hfVal hfStep hfMul
      apply rt_push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]) hcfg hactL (by decide) rfl (by decide) (by decide)
      rw [sqz_pBytes_eq]
      apply rt_mod hcfg hactL (by decide) rfl hfMul sqz_fitsNum_P pGoldilocks_ne_zero (by rw [htmod]; exact sqz_fitsNum_canon hNextC)
      rw [htmod]
      apply rt_fromAlt hactL (by decide) rfl
      have hsubM : Int.ofNat (m + 1) - 1 = Int.ofNat m := by simp only [Int.ofNat_eq_natCast]; omega
      apply rt_1sub hcfg hactL (by decide) rfl hfK (by rw [hsubM]; exact hfM)
      rw [hsubM]
      apply rt_dup hactL (by decide) rfl
      apply rt_toAlt hactL (by decide) rfl
      apply rt_not hcfg hactL (by decide) rfl hfM
      exact runsTo_refl _
    cases m with
    | zero =>
      rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = 1 by decide] at hStep
      simp only [mkPowIter, mkPowStep]
      have hU := runsTo_until_exit
        { ops := m2v2FnOps_66, ip := 26, codeSep := cs,
          stack := encodeScriptNum 1 :: encodeScriptNum ((val * step) % P) ::
                   (tbl ++ ByteArray.mk (encodeNatFixed 9 val.toNat).toArray) :: encodeScriptNum step :: rest,
          altStack := encodeScriptNum 0 :: altBase, controlStack := .loop 8 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        8 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; decide) (by dsimp only; rfl) rfl rfl ((toBool_encode_iff 1).mpr (by decide))
      exact rt_cast_cost (by decide) (runsTo_trans hStep hU)
    | succ m' =>
      have hne : (Int.ofNat (m' + 1) == 0) = false := beq_false_of_ne (by simp; omega)
      rw [hne] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep
      have hU := runsTo_until_continue
        { ops := m2v2FnOps_66, ip := 26, codeSep := cs,
          stack := encodeScriptNum 0 :: encodeScriptNum ((val * step) % P) ::
                   (tbl ++ ByteArray.mk (encodeNatFixed 9 val.toNat).toArray) :: encodeScriptNum step :: rest,
          altStack := encodeScriptNum (Int.ofNat (m' + 1)) :: altBase, controlStack := .loop 8 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        8 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; decide) (by dsimp only; rfl) rfl rfl (by decide)
      have hRec := ih ((val * step) % P) (tbl ++ ByteArray.mk (encodeNatFixed 9 val.toNat).toArray)
        (by omega) (by omega) hNextC (by rw [sqz_ba_size_append]; change tbl.size + 9 + 9 * (m' + 1) ≤ 144; omega)
      simp only [mkPowIter, mkPowStep]
      exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hStep hU) hRec)

private theorem fn66_outer_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (rest altBase : List ByteArray) :
    ∀ (n : Nat) (step : Int) (acc : List ByteArray),
      1 ≤ n → n ≤ 16 → FpCanon step →
      let (stepF, tblsF) := mkPowTablesAux n step acc
      RunsTo (287 * n)
        { ops := m2v2FnOps_66, ip := 2, codeSep := cs,
          stack := encodeScriptNum step :: (acc ++ rest),
          altStack := encodeScriptNum (Int.ofNat n) :: altBase,
          controlStack := .loop 1 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_66, ip := 37, codeSep := cs,
          stack := encodeScriptNum stepF :: (tblsF ++ rest),
          altStack := encodeScriptNum 0 :: altBase, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 1 false :: ctrl) = true := by simp [executionIsActive, hact]
  intro n
  induction n with
  | zero => intro _ _ hn; omega
  | succ m ih =>
    intro step acc _ hmLe hstep
    have hSetup : RunsTo 7
        { ops := m2v2FnOps_66, ip := 2, codeSep := cs,
          stack := encodeScriptNum step :: (acc ++ rest),
          altStack := encodeScriptNum (Int.ofNat (m + 1)) :: altBase,
          controlStack := .loop 1 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_66, ip := 9, codeSep := cs,
          stack := encodeScriptNum step :: ByteArray.mk (encodeNatFixed 9 1).toArray ::
                   encodeScriptNum step :: (acc ++ rest),
          altStack := encodeScriptNum 15 :: encodeScriptNum (Int.ofNat (m + 1)) :: altBase,
          controlStack := .loop 8 false :: .loop 1 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+1)))))) (by decide)
      apply rt_smallInt 1 hactL (by decide) rfl
      apply rt_smallInt 9 hactL (by decide) rfl
      apply rt_num2bin hcfg hactL (by decide) rfl (fitsNum_small 9 (by decide)) (by decide) (fitsNum_small 1 (by decide)) sqz_encode_num2bin9_one
      apply rt_over hactL (by decide) rfl
      apply rt_smallInt 15 hactL (by decide) rfl
      apply rt_toAlt hactL (by decide) rfl
      exact runsTo_begin _ rfl hactL (by dsimp only; decide) rfl
    have hIn := fn66_inner_loop tx idx cfg hcfg fn cs (.loop 1 false :: ctrl) hactL
      step hstep (acc ++ rest) (encodeScriptNum (Int.ofNat (m + 1)) :: altBase)
      15 step (ByteArray.mk (encodeNatFixed 9 1).toArray) (by decide) (by decide) hstep (by decide)
    have hWProps := sqz_mkPowWindow_props step hstep
    cases hW : mkPowWindow step with
    | mk nextStep tbl =>
      have hIn' : RunsTo (18 * 15)
          { ops := m2v2FnOps_66, ip := 9, codeSep := cs,
            stack := encodeScriptNum step :: ByteArray.mk (encodeNatFixed 9 1).toArray ::
                     encodeScriptNum step :: (acc ++ rest),
            altStack := encodeScriptNum 15 :: encodeScriptNum (Int.ofNat (m + 1)) :: altBase,
            controlStack := .loop 8 false :: .loop 1 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_66, ip := 27, codeSep := cs,
            stack := encodeScriptNum nextStep :: tbl :: encodeScriptNum step :: (acc ++ rest),
            altStack := encodeScriptNum 0 :: encodeScriptNum (Int.ofNat (m + 1)) :: altBase,
            controlStack := .loop 1 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        dsimp only [mkPowWindow] at hW; rw [hW] at hIn; exact hIn
      rw [hW] at hWProps
      have hfK := fitsNum_small (m + 1) (by omega)
      have hfM := fitsNum_small m (by omega)
      have hPost : RunsTo 9
          { ops := m2v2FnOps_66, ip := 27, codeSep := cs,
            stack := encodeScriptNum nextStep :: tbl :: encodeScriptNum step :: (acc ++ rest),
            altStack := encodeScriptNum 0 :: encodeScriptNum (Int.ofNat (m + 1)) :: altBase,
            controlStack := .loop 1 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_66, ip := 36, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat m == 0) = true then 1 else 0) ::
                     encodeScriptNum nextStep :: tbl :: (acc ++ rest),
            altStack := encodeScriptNum (Int.ofNat m) :: altBase,
            controlStack := .loop 1 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))) (by decide)
        apply rt_fromAlt hactL (by decide) rfl
        apply rt_drop hactL (by decide) rfl
        apply rt_rot hactL (by decide) rfl
        apply rt_drop hactL (by decide) rfl
        apply rt_fromAlt hactL (by decide) rfl
        have hsubM : Int.ofNat (m + 1) - 1 = Int.ofNat m := by simp only [Int.ofNat_eq_natCast]; omega
        apply rt_1sub hcfg hactL (by decide) rfl hfK (by rw [hsubM]; exact hfM)
        rw [hsubM]
        apply rt_dup hactL (by decide) rfl
        apply rt_toAlt hactL (by decide) rfl
        apply rt_not hcfg hactL (by decide) rfl hfM
        exact runsTo_refl _
      cases m with
      | zero =>
        rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = 1 by decide] at hPost
        simp only [mkPowTablesAux, hW]
        have hU := runsTo_until_exit
          { ops := m2v2FnOps_66, ip := 36, codeSep := cs,
            stack := encodeScriptNum 1 :: encodeScriptNum nextStep :: tbl :: (acc ++ rest),
            altStack := encodeScriptNum 0 :: altBase, controlStack := .loop 1 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          1 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; decide) (by dsimp only; rfl) rfl rfl ((toBool_encode_iff 1).mpr (by decide))
        exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans hSetup hIn') hPost) hU)
      | succ m' =>
        have hne : (Int.ofNat (m' + 1) == 0) = false := beq_false_of_ne (by simp; omega)
        rw [hne] at hPost; simp only [Bool.false_eq_true, ↓reduceIte] at hPost
        have hU := runsTo_until_continue
          { ops := m2v2FnOps_66, ip := 36, codeSep := cs,
            stack := encodeScriptNum 0 :: encodeScriptNum nextStep :: tbl :: (acc ++ rest),
            altStack := encodeScriptNum (Int.ofNat (m' + 1)) :: altBase, controlStack := .loop 1 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          1 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; decide) (by dsimp only; rfl) rfl rfl (by decide)
        have hRec := ih nextStep (tbl :: acc) (by omega) (by omega) hWProps.1
        simp only [mkPowTablesAux, hW]
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hSetup hIn') hPost) hU) hRec)

/-- **Certified `m2v2FnBody_66` (`MK_POW`, `40 ops`, `id = 0x1a`):**
    builds `n` (`1 ≤ n ≤ 16`) consecutive 144-byte radix-16 power tables `mkPowTablesSpec n step`
    in exact cost `5 + 302 * n`. -/
theorem cert_m2v2_fn66_MK_POW :
    FnSpec m2v2FnOps_66 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (step : Int) (rest : List ByteArray),
        1 ≤ n ∧ n ≤ 16 ∧ FpCanon step ∧
        cost = 5 + 287 * n ∧
        sin = encodeScriptNum (Int.ofNat n) :: encodeScriptNum step :: rest ∧
        sout = mkPowTablesSpec n step ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, halt, hfn, n, step, rest, hn1, hn16, hstep, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hPre : RunsTo 2
      { ops := m2v2FnOps_66, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum step :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_66, ip := 2, codeSep := cs,
        stack := encodeScriptNum step :: ([] ++ rest),
        altStack := encodeScriptNum (Int.ofNat n) :: altOut, controlStack := .loop 1 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 1) (by decide)
    apply rt_toAlt hact (by decide) rfl
    exact runsTo_begin _ rfl hact (by dsimp only; decide) rfl
  have hOut := fn66_outer_loop tx idx cfg hcfg fnOut cs ctrl hact rest altOut n step [] hn1 hn16 hstep
  have hEnd : RunsTo 3
      { ops := m2v2FnOps_66, ip := 37, codeSep := cs,
        stack := encodeScriptNum (mkPowTablesAux n step []).1 :: (mkPowTablesSpec n step ++ rest),
        altStack := encodeScriptNum 0 :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_66, ip := 40, codeSep := cs,
        stack := mkPowTablesSpec n step ++ rest,
        altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+0))) (by decide)
    apply rt_fromAlt hact (by decide) rfl
    apply rt_drop hact (by decide) rfl
    apply rt_drop hact (by decide) rfl
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hOut) hEnd)

/-! ## Section 3: `m2v2FnBody_67` (`POW_LOOKUP_24`, `119 ops`, `id = 0x1b`) -/

private theorem fn67_size : m2v2FnOps_67.size = 119 := rfl

private theorem fn67_op (i : Nat) (hi : i < 119) :
    m2v2FnOps_67[i]'(by rw [fn67_size]; exact hi) =
    if h0 : i < 40 then m2v2Fn_67__c0[i]'h0
    else if h1 : i < 80 then m2v2Fn_67__c1[i - 40]'(by rw [m2v2Fn_67__sz_c1]; omega)
    else m2v2Fn_67__c2[i - 80]'(by rw [m2v2Fn_67__sz_c2]; omega) := by
  unfold m2v2FnOps_67 m2v2Fn_67__t0_0
  split
  · next h0 =>
    rw [Array.getElem_append_left (by simp only [Array.size_append, m2v2Fn_67__sz_c0, m2v2Fn_67__sz_c1]; omega)]
    rw [Array.getElem_append_left (by rw [m2v2Fn_67__sz_c0]; omega)]; rfl
  · next h0 =>
    split
    · next h1 =>
      rw [Array.getElem_append_left (by simp only [Array.size_append, m2v2Fn_67__sz_c0, m2v2Fn_67__sz_c1]; omega)]
      rw [Array.getElem_append_right (by rw [m2v2Fn_67__sz_c0]; omega)]
      simp only [m2v2Fn_67__sz_c0]
    · next h1 =>
      rw [Array.getElem_append_right (by simp only [Array.size_append, m2v2Fn_67__sz_c0, m2v2Fn_67__sz_c1]; omega)]
      simp only [Array.size_append, m2v2Fn_67__sz_c0, m2v2Fn_67__sz_c1]

private theorem fn67_lookup_slice (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (base depth nib : Nat) (tbl : ByteArray) (f : Nat → Int) (rk : List ByteArray) (alt : List ByteArray)
    (hsz : base + 13 ≤ 119) (hdepth : depth ≤ 16) (hnib : nib < 16)
    (htbl : IsPowTable16 tbl f) (hpick : (encodeScriptNum (Int.ofNat (9 * nib)) :: rk)[depth]? = some tbl)
    (ho0 : m2v2FnOps_67[base]'(by rw [fn67_size]; omega) = .opDup)
    (ho1 : m2v2FnOps_67[base+1]'(by rw [fn67_size]; omega) = .opSmallInt 3)
    (ho2 : m2v2FnOps_67[base+2]'(by rw [fn67_size]; omega) = .opLShiftNum)
    (ho3 : m2v2FnOps_67[base+3]'(by rw [fn67_size]; omega) = .opAdd)
    (ho4 : m2v2FnOps_67[base+4]'(by rw [fn67_size]; omega) = .opSmallInt depth)
    (ho5 : m2v2FnOps_67[base+5]'(by rw [fn67_size]; omega) = .opPick)
    (ho6 : m2v2FnOps_67[base+6]'(by rw [fn67_size]; omega) = .opSwap)
    (ho7 : m2v2FnOps_67[base+7]'(by rw [fn67_size]; omega) = .opSplit)
    (ho8 : m2v2FnOps_67[base+8]'(by rw [fn67_size]; omega) = .opNip)
    (ho9 : m2v2FnOps_67[base+9]'(by rw [fn67_size]; omega) = .opSmallInt 9)
    (ho10 : m2v2FnOps_67[base+10]'(by rw [fn67_size]; omega) = .opSplit)
    (ho11 : m2v2FnOps_67[base+11]'(by rw [fn67_size]; omega) = .opDrop)
    (ho12 : m2v2FnOps_67[base+12]'(by rw [fn67_size]; omega) = .opBin2Num) :
    RunsTo 13
      { ops := m2v2FnOps_67, ip := base, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat nib) :: rk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_67, ip := base + 13, codeSep := cs,
        stack := encodeScriptNum (f nib) :: rk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hmul8 : Int.ofNat nib * Int.ofNat (2 ^ 3) = Int.ofNat (8 * nib) := by
    simp only [Int.ofNat_eq_natCast]; omega
  have hadd9 : Int.ofNat nib + Int.ofNat (8 * nib) = Int.ofNat (9 * nib) := by
    simp only [Int.ofNat_eq_natCast]; omega
  have hszT : tbl.size = 144 := htbl.1
  have ⟨hfc, hdec⟩ := htbl.2 nib hnib
  have hsliceEq : (tbl.extract (9 * nib) tbl.size).extract 0 9 = tbl.extract (9 * nib) (9 * nib + 9) := by
    simpa using ba_extract_extract tbl (9 * nib) tbl.size 0 9 (by omega) (by omega)
  have hsliceSz : (tbl.extract (9 * nib) (9 * nib + 9)).size = 9 := by
    rw [ba_size_extract _ (9 * nib) (9 * nib + 9) (by omega), hszT]; omega
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))) (by decide)
  apply rt_dup hact (by rw [fn67_size]; omega) ho0
  apply rt_smallInt 3 hact (by rw [fn67_size]; omega) ho1
  apply rt_lshift hcfg hact (by rw [fn67_size]; omega) ho2 (fitsNum_small nib (by omega)) (fitsNum_small 3 (by decide)) (by decide)
    (by rw [hmul8]; exact fitsNum_small (8 * nib) (by omega))
  rw [hmul8]
  apply rt_add hcfg hact (by rw [fn67_size]; omega) ho3 (fitsNum_small nib (by omega)) (fitsNum_small (8 * nib) (by omega))
    (by rw [hadd9]; exact fitsNum_small (9 * nib) (by omega))
  rw [hadd9]
  apply rt_smallInt depth hact (by rw [fn67_size]; omega) ho4
  apply rt_pick hcfg hact (by rw [fn67_size]; omega) ho5 (fitsNum_small depth (by omega)) hpick
  apply rt_swap hact (by rw [fn67_size]; omega) ho6
  apply rt_split hcfg hact (by rw [fn67_size]; omega) ho7 (fitsNum_small (9 * nib) (by omega)) (by omega)
  apply rt_nip hact (by rw [fn67_size]; omega) ho8
  apply rt_smallInt 9 hact (by rw [fn67_size]; omega) ho9
  apply rt_split hcfg hact (by rw [fn67_size]; omega) ho10 (fitsNum_small 9 (by decide))
    (by rw [ba_size_extract _ (9 * nib) tbl.size (by omega), hszT]; omega)
  apply rt_drop hact (by rw [fn67_size]; omega) ho11
  rw [hsliceEq]
  apply rt_bin2num hcfg hact (by rw [fn67_size]; omega) ho12 (by change (tbl.extract (9 * nib) (9 * nib + 9)).size ≤ 10000; omega) (by rw [hdec]; exact sqz_fitsNum_canon hfc)
  rw [hdec]
  exact runsTo_refl _

private theorem fn67_mul_mod (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (base : Nat) (x y : Int) (rk alt : List ByteArray)
    (hsz : base + 3 ≤ 119) (hx : FpCanon x) (hy : FpCanon y)
    (ho0 : m2v2FnOps_67[base]'(by rw [fn67_size]; omega) = .opMul)
    (ho1 : m2v2FnOps_67[base+1]'(by rw [fn67_size]; omega) = .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]))
    (ho2 : m2v2FnOps_67[base+2]'(by rw [fn67_size]; omega) = .opMod) :
    RunsTo 3
      { ops := m2v2FnOps_67, ip := base, codeSep := cs,
        stack := encodeScriptNum y :: encodeScriptNum x :: rk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_67, ip := base + 3, codeSep := cs,
        stack := encodeScriptNum ((x * y) % P) :: rk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hmul := sqz_fitsNum_mul hx hy
  have htm := sqz_tmod_P (Int.mul_nonneg hx.1 hy.1)
  have hc : FpCanon ((x * y) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  apply rt_cast_cost (c1 := 1+(1+(1+0))) (by decide)
  apply rt_mul hcfg hact (by rw [fn67_size]; omega) ho0 (sqz_fitsNum_canon hx) (sqz_fitsNum_canon hy) hmul
  apply rt_push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]) hcfg hact (by rw [fn67_size]; omega) ho1 (by decide) (by decide)
  rw [sqz_pBytes_eq]
  apply rt_mod hcfg hact (by rw [fn67_size]; omega) ho2 hmul sqz_fitsNum_P pGoldilocks_ne_zero (by rw [htm]; exact sqz_fitsNum_canon hc)
  rw [htm]; exact runsTo_refl _

/-- **Certified `m2v2FnBody_67` (`POW_LOOKUP_24`, `119 ops`, `id = 0x1b`):**
    6-nibble (24-bit) modular exponentiation lookup across 6 × 144 B radix-16 tables
    `(t5, t4, t3, t2, t1, t0)` at exact cost `119`. -/
theorem cert_m2v2_fn67_POW_LOOKUP_24 :
    FnSpec m2v2FnOps_67 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 119 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (e : Nat) (t5 t4 t3 t2 t1 t0 : ByteArray) (f5 f4 f3 f2 f1 f0 : Nat → Int) (rest : List ByteArray),
        e < 2 ^ 24 ∧
        IsPowTable16 t5 f5 ∧ IsPowTable16 t4 f4 ∧ IsPowTable16 t3 f3 ∧
        IsPowTable16 t2 f2 ∧ IsPowTable16 t1 f1 ∧ IsPowTable16 t0 f0 ∧
        let v5 := f5 (e / 2 ^ 20)
        let v4 := (v5 * f4 ((e / 2 ^ 16) % 16)) % P
        let v3 := (v4 * f3 ((e / 2 ^ 12) % 16)) % P
        let v2 := (v3 * f2 ((e / 2 ^ 8) % 16)) % P
        let v1 := (v2 * f1 ((e / 2 ^ 4) % 16)) % P
        let v0 := (v1 * f0 (e % 16)) % P
        sin = encodeScriptNum (Int.ofNat e) :: t5 :: t4 :: t3 :: t2 :: t1 :: t0 :: rest ∧
        sout = encodeScriptNum v0 :: t5 :: t4 :: t3 :: t2 :: t1 :: t0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, e, t5, t4, t3, t2, t1, t0, f5, f4, f3, f2, f1, f0, rest,
     heLt, ht5, ht4, ht3, ht2, ht1, ht0, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let tbls := t5 :: t4 :: t3 :: t2 :: t1 :: t0 :: rest
  let n5 := e / 2 ^ 20; let n4 := (e / 2 ^ 16) % 16; let n3 := (e / 2 ^ 12) % 16
  let n2 := (e / 2 ^ 8) % 16; let n1 := (e / 2 ^ 4) % 16; let n0 := e % 16
  have hn5 : n5 < 16 := by dsimp [n5]; omega
  have hn4 : n4 < 16 := Nat.mod_lt _ (by decide)
  have hn3 : n3 < 16 := Nat.mod_lt _ (by decide)
  have hn2 : n2 < 16 := Nat.mod_lt _ (by decide)
  have hn1 : n1 < 16 := Nat.mod_lt _ (by decide)
  have hn0 : n0 < 16 := Nat.mod_lt _ (by decide)
  let v5 := f5 n5
  let v4 := (v5 * f4 n4) % P
  let v3 := (v4 * f3 n3) % P
  let v2 := (v3 * f2 n2) % P
  let v1 := (v2 * f1 n1) % P
  let v0 := (v1 * f0 n0) % P
  have hv5C : FpCanon v5 := (ht5.2 n5 hn5).1
  have hv4C : FpCanon v4 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hv3C : FpCanon v3 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hv2C : FpCanon v2 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hv1C : FpCanon v1 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hfe : FitsNum (Int.ofNat e) := fitsNum_small e (by omega)
  have hfdiv : ∀ s : Nat, Int.fdiv (Int.ofNat e) (Int.ofNat (2 ^ s)) = Int.ofNat (e / 2 ^ s) := fun s => by
    cases e with | zero => simp [Int.fdiv] | succ _ => rfl
  have hmod16 : ∀ m : Nat, Int.tmod (Int.ofNat m) (Int.ofNat 16) = Int.ofNat (m % 16) := fun _ => rfl
  -- Step 5 (ops 0..16): n5 = e >> 20, lookup t5
  have hS5_a : RunsTo 3
      { ops := m2v2FnOps_67, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat e) :: tbls,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_67, ip := 3, codeSep := cs, stack := encodeScriptNum (Int.ofNat n5) :: encodeScriptNum (Int.ofNat e) :: tbls,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+0))) (by decide)
    apply rt_dup hact (by rw [fn67_size]; omega) (by rw [fn67_op 0 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (by rw [fn67_size]; omega) (by rw [fn67_op 1 (by decide)]; rfl) (by decide) (by decide)
    rw [sqz_enc_20]
    apply rt_rshift hcfg hact (by rw [fn67_size]; omega) (by rw [fn67_op 2 (by decide)]; rfl) hfe (fitsNum_small 20 (by decide)) (Int.natCast_nonneg _)
      (by rw [hfdiv 20]; exact fitsNum_small n5 (by omega))
    rw [hfdiv 20]; exact runsTo_refl _
  have hS5_b := fn67_lookup_slice tx idx cfg hcfg fnOut cs ctrl hact 3 2 n5 t5 f5 (encodeScriptNum (Int.ofNat e) :: tbls) altOut
    (by decide) (by decide) hn5 ht5 rfl
    (by rw [fn67_op 3 (by decide)]; rfl) (by rw [fn67_op 4 (by decide)]; rfl) (by rw [fn67_op 5 (by decide)]; rfl)
    (by rw [fn67_op 6 (by decide)]; rfl) (by rw [fn67_op 7 (by decide)]; rfl) (by rw [fn67_op 8 (by decide)]; rfl)
    (by rw [fn67_op 9 (by decide)]; rfl) (by rw [fn67_op 10 (by decide)]; rfl) (by rw [fn67_op 11 (by decide)]; rfl)
    (by rw [fn67_op 12 (by decide)]; rfl) (by rw [fn67_op 13 (by decide)]; rfl) (by rw [fn67_op 14 (by decide)]; rfl)
    (by rw [fn67_op 15 (by decide)]; rfl)
  -- Helper for middle nibbles (ops 16..37, 37..58, 58..79, 79..100): 5 + 13 + 3 = 21 ops each
  have hMid : ∀ (base sh depth : Nat) (acc : Int) (t : ByteArray) (f : Nat → Int)
      (hsz : base + 21 ≤ 119), sh ≤ 16 → depth ≤ 16 → FpCanon acc → IsPowTable16 t f →
      (encodeScriptNum (Int.ofNat (9 * ((e / 2 ^ sh) % 16))) :: encodeScriptNum acc :: encodeScriptNum (Int.ofNat e) :: tbls)[depth]? = some t →
      m2v2FnOps_67[base]'(by rw [fn67_size]; omega) = .opOver →
      m2v2FnOps_67[base+1]'(by rw [fn67_size]; omega) = .opSmallInt sh →
      m2v2FnOps_67[base+2]'(by rw [fn67_size]; omega) = .opRShiftNum →
      m2v2FnOps_67[base+3]'(by rw [fn67_size]; omega) = .opSmallInt 16 →
      m2v2FnOps_67[base+4]'(by rw [fn67_size]; omega) = .opMod →
      m2v2FnOps_67[base+5]'(by rw [fn67_size]; omega) = .opDup →
      m2v2FnOps_67[base+6]'(by rw [fn67_size]; omega) = .opSmallInt 3 →
      m2v2FnOps_67[base+7]'(by rw [fn67_size]; omega) = .opLShiftNum →
      m2v2FnOps_67[base+8]'(by rw [fn67_size]; omega) = .opAdd →
      m2v2FnOps_67[base+9]'(by rw [fn67_size]; omega) = .opSmallInt depth →
      m2v2FnOps_67[base+10]'(by rw [fn67_size]; omega) = .opPick →
      m2v2FnOps_67[base+11]'(by rw [fn67_size]; omega) = .opSwap →
      m2v2FnOps_67[base+12]'(by rw [fn67_size]; omega) = .opSplit →
      m2v2FnOps_67[base+13]'(by rw [fn67_size]; omega) = .opNip →
      m2v2FnOps_67[base+14]'(by rw [fn67_size]; omega) = .opSmallInt 9 →
      m2v2FnOps_67[base+15]'(by rw [fn67_size]; omega) = .opSplit →
      m2v2FnOps_67[base+16]'(by rw [fn67_size]; omega) = .opDrop →
      m2v2FnOps_67[base+17]'(by rw [fn67_size]; omega) = .opBin2Num →
      m2v2FnOps_67[base+18]'(by rw [fn67_size]; omega) = .opMul →
      m2v2FnOps_67[base+19]'(by rw [fn67_size]; omega) = .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]) →
      m2v2FnOps_67[base+20]'(by rw [fn67_size]; omega) = .opMod →
      RunsTo 21
        { ops := m2v2FnOps_67, ip := base, codeSep := cs,
          stack := encodeScriptNum acc :: encodeScriptNum (Int.ofNat e) :: tbls,
          altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_67, ip := base + 21, codeSep := cs,
          stack := encodeScriptNum ((acc * f ((e / 2 ^ sh) % 16)) % P) :: encodeScriptNum (Int.ofNat e) :: tbls,
          altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro base sh depth acc t f hsz hsh hd hacc ht hpk o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20
    have hdivLt : e / 2 ^ sh < 2 ^ 24 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) heLt
    have hmodLt : (e / 2 ^ sh) % 16 < 16 := Nat.mod_lt _ (by decide)
    have hA : RunsTo 5
        { ops := m2v2FnOps_67, ip := base, codeSep := cs,
          stack := encodeScriptNum acc :: encodeScriptNum (Int.ofNat e) :: tbls,
          altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_67, ip := base + 5, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat ((e / 2 ^ sh) % 16)) :: encodeScriptNum acc :: encodeScriptNum (Int.ofNat e) :: tbls,
          altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+0))))) (by decide)
      apply rt_over hact (by rw [fn67_size]; omega) o0
      apply rt_smallInt sh hact (by rw [fn67_size]; omega) o1
      apply rt_rshift hcfg hact (by rw [fn67_size]; omega) o2 hfe (fitsNum_small sh (by omega)) (Int.natCast_nonneg _)
        (by rw [hfdiv sh]; exact fitsNum_small (e / 2 ^ sh) (by omega))
      rw [hfdiv sh]
      apply rt_smallInt 16 hact (by rw [fn67_size]; omega) o3
      apply rt_mod hcfg hact (by rw [fn67_size]; omega) o4 (fitsNum_small (e / 2 ^ sh) (by omega)) (fitsNum_small 16 (by decide)) (by decide)
        (by rw [hmod16]; exact fitsNum_small ((e / 2 ^ sh) % 16) (by omega))
      rw [hmod16]; exact runsTo_refl _
    have hB := fn67_lookup_slice tx idx cfg hcfg fnOut cs ctrl hact (base + 5) depth ((e / 2 ^ sh) % 16) t f
      (encodeScriptNum acc :: encodeScriptNum (Int.ofNat e) :: tbls) altOut
      (by omega) hd hmodLt ht hpk o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17
    have hC := fn67_mul_mod tx idx cfg hcfg fnOut cs ctrl hact (base + 18) acc (f ((e / 2 ^ sh) % 16))
      (encodeScriptNum (Int.ofNat e) :: tbls) altOut (by omega) hacc (ht.2 _ hmodLt).1 o18 o19 o20
    exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hA hB) hC)
  have hS4 := hMid 16 16 4 v5 t4 f4 (by decide) (by decide) (by decide) hv5C ht4 rfl
    (by rw [fn67_op 16 (by decide)]; rfl) (by rw [fn67_op 17 (by decide)]; rfl) (by rw [fn67_op 18 (by decide)]; rfl)
    (by rw [fn67_op 19 (by decide)]; rfl) (by rw [fn67_op 20 (by decide)]; rfl) (by rw [fn67_op 21 (by decide)]; rfl)
    (by rw [fn67_op 22 (by decide)]; rfl) (by rw [fn67_op 23 (by decide)]; rfl) (by rw [fn67_op 24 (by decide)]; rfl)
    (by rw [fn67_op 25 (by decide)]; rfl) (by rw [fn67_op 26 (by decide)]; rfl) (by rw [fn67_op 27 (by decide)]; rfl)
    (by rw [fn67_op 28 (by decide)]; rfl) (by rw [fn67_op 29 (by decide)]; rfl) (by rw [fn67_op 30 (by decide)]; rfl)
    (by rw [fn67_op 31 (by decide)]; rfl) (by rw [fn67_op 32 (by decide)]; rfl) (by rw [fn67_op 33 (by decide)]; rfl)
    (by rw [fn67_op 34 (by decide)]; rfl) (by rw [fn67_op 35 (by decide)]; rfl) (by rw [fn67_op 36 (by decide)]; rfl)
  have hS3 := hMid 37 12 5 v4 t3 f3 (by decide) (by decide) (by decide) hv4C ht3 rfl
    (by rw [fn67_op 37 (by decide)]; rfl) (by rw [fn67_op 38 (by decide)]; rfl) (by rw [fn67_op 39 (by decide)]; rfl)
    (by rw [fn67_op 40 (by decide)]; rfl) (by rw [fn67_op 41 (by decide)]; rfl) (by rw [fn67_op 42 (by decide)]; rfl)
    (by rw [fn67_op 43 (by decide)]; rfl) (by rw [fn67_op 44 (by decide)]; rfl) (by rw [fn67_op 45 (by decide)]; rfl)
    (by rw [fn67_op 46 (by decide)]; rfl) (by rw [fn67_op 47 (by decide)]; rfl) (by rw [fn67_op 48 (by decide)]; rfl)
    (by rw [fn67_op 49 (by decide)]; rfl) (by rw [fn67_op 50 (by decide)]; rfl) (by rw [fn67_op 51 (by decide)]; rfl)
    (by rw [fn67_op 52 (by decide)]; rfl) (by rw [fn67_op 53 (by decide)]; rfl) (by rw [fn67_op 54 (by decide)]; rfl)
    (by rw [fn67_op 55 (by decide)]; rfl) (by rw [fn67_op 56 (by decide)]; rfl) (by rw [fn67_op 57 (by decide)]; rfl)
  have hS2 := hMid 58 8 6 v3 t2 f2 (by decide) (by decide) (by decide) hv3C ht2 rfl
    (by rw [fn67_op 58 (by decide)]; rfl) (by rw [fn67_op 59 (by decide)]; rfl) (by rw [fn67_op 60 (by decide)]; rfl)
    (by rw [fn67_op 61 (by decide)]; rfl) (by rw [fn67_op 62 (by decide)]; rfl) (by rw [fn67_op 63 (by decide)]; rfl)
    (by rw [fn67_op 64 (by decide)]; rfl) (by rw [fn67_op 65 (by decide)]; rfl) (by rw [fn67_op 66 (by decide)]; rfl)
    (by rw [fn67_op 67 (by decide)]; rfl) (by rw [fn67_op 68 (by decide)]; rfl) (by rw [fn67_op 69 (by decide)]; rfl)
    (by rw [fn67_op 70 (by decide)]; rfl) (by rw [fn67_op 71 (by decide)]; rfl) (by rw [fn67_op 72 (by decide)]; rfl)
    (by rw [fn67_op 73 (by decide)]; rfl) (by rw [fn67_op 74 (by decide)]; rfl) (by rw [fn67_op 75 (by decide)]; rfl)
    (by rw [fn67_op 76 (by decide)]; rfl) (by rw [fn67_op 77 (by decide)]; rfl) (by rw [fn67_op 78 (by decide)]; rfl)
  have hS1 := hMid 79 4 7 v2 t1 f1 (by decide) (by decide) (by decide) hv2C ht1 rfl
    (by rw [fn67_op 79 (by decide)]; rfl) (by rw [fn67_op 80 (by decide)]; rfl) (by rw [fn67_op 81 (by decide)]; rfl)
    (by rw [fn67_op 82 (by decide)]; rfl) (by rw [fn67_op 83 (by decide)]; rfl) (by rw [fn67_op 84 (by decide)]; rfl)
    (by rw [fn67_op 85 (by decide)]; rfl) (by rw [fn67_op 86 (by decide)]; rfl) (by rw [fn67_op 87 (by decide)]; rfl)
    (by rw [fn67_op 88 (by decide)]; rfl) (by rw [fn67_op 89 (by decide)]; rfl) (by rw [fn67_op 90 (by decide)]; rfl)
    (by rw [fn67_op 91 (by decide)]; rfl) (by rw [fn67_op 92 (by decide)]; rfl) (by rw [fn67_op 93 (by decide)]; rfl)
    (by rw [fn67_op 94 (by decide)]; rfl) (by rw [fn67_op 95 (by decide)]; rfl) (by rw [fn67_op 96 (by decide)]; rfl)
    (by rw [fn67_op 97 (by decide)]; rfl) (by rw [fn67_op 98 (by decide)]; rfl) (by rw [fn67_op 99 (by decide)]; rfl)
  -- Final nibble (ops 100..119): SWAP, 16 MOD, lookup t0 (depth 7), MUL P MOD
  have hS0_a : RunsTo 3
      { ops := m2v2FnOps_67, ip := 100, codeSep := cs,
        stack := encodeScriptNum v1 :: encodeScriptNum (Int.ofNat e) :: tbls,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_67, ip := 103, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n0) :: encodeScriptNum v1 :: tbls,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+0))) (by decide)
    apply rt_swap hact (by rw [fn67_size]; omega) (by rw [fn67_op 100 (by decide)]; rfl)
    apply rt_smallInt 16 hact (by rw [fn67_size]; omega) (by rw [fn67_op 101 (by decide)]; rfl)
    apply rt_mod hcfg hact (by rw [fn67_size]; omega) (by rw [fn67_op 102 (by decide)]; rfl) hfe (fitsNum_small 16 (by decide)) (by decide)
      (by rw [hmod16]; exact fitsNum_small n0 (by omega))
    rw [hmod16]; exact runsTo_refl _
  have hS0_b := fn67_lookup_slice tx idx cfg hcfg fnOut cs ctrl hact 103 7 n0 t0 f0 (encodeScriptNum v1 :: tbls) altOut
    (by decide) (by decide) hn0 ht0 rfl
    (by rw [fn67_op 103 (by decide)]; rfl) (by rw [fn67_op 104 (by decide)]; rfl) (by rw [fn67_op 105 (by decide)]; rfl)
    (by rw [fn67_op 106 (by decide)]; rfl) (by rw [fn67_op 107 (by decide)]; rfl) (by rw [fn67_op 108 (by decide)]; rfl)
    (by rw [fn67_op 109 (by decide)]; rfl) (by rw [fn67_op 110 (by decide)]; rfl) (by rw [fn67_op 111 (by decide)]; rfl)
    (by rw [fn67_op 112 (by decide)]; rfl) (by rw [fn67_op 113 (by decide)]; rfl) (by rw [fn67_op 114 (by decide)]; rfl)
    (by rw [fn67_op 115 (by decide)]; rfl)
  have hS0_c := fn67_mul_mod tx idx cfg hcfg fnOut cs ctrl hact 116 v1 (f0 n0) tbls altOut
    (by decide) hv1C (ht0.2 n0 hn0).1
    (by rw [fn67_op 116 (by decide)]; rfl) (by rw [fn67_op 117 (by decide)]; rfl) (by rw [fn67_op 118 (by decide)]; rfl)
  rw [fn67_size]
  exact rt_cast_cost (by decide)
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hS5_a hS5_b) hS4) hS3) hS2) hS1) hS0_a) hS0_b) hS0_c)

/-! ## Section 4: `m2v2FnBody_6` (`INIT_POW_TABLE`, `8 ops`, `id = 0x9a`) -/

/-- Exact 6 × 144 B radix-16 power tables for `W24_INV = 16488041148801377373`. -/
def m2v2W24InvTables : List ByteArray := mkPowTablesSpec 6 (Int.ofNat 16488041148801377373)

private theorem m2v2W24InvTables_len : m2v2W24InvTables.length = 6 := by
  unfold m2v2W24InvTables mkPowTablesSpec mkPowTablesAux; rfl

/-- **Certified `m2v2FnBody_6` (`INIT_POW_TABLE`, `8 ops`, `id = 0x9a`):**
    builds the 6 radix-16 power tables for `W24_INV` via `MK_POW` (`fn66`), stashes `-1` sentinel
    on `altStack`, and picks the 2nd element under the 6 tables (`x1`). -/
theorem cert_m2v2_fn6_INIT_POW_TABLE :
    FnSpec m2v2FnOps_6 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 1735 ∧ fnOut = fn ∧
      ∃ (x0 x1 : ByteArray) (rest : List ByteArray),
        sin = x0 :: x1 :: rest ∧
        sout = x1 :: (m2v2W24InvTables ++ x0 :: x1 :: rest) ∧
        altOut = ByteArray.mk #[0x81] :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, hfn, x0, x1, rest, hsin, hsout, halt⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst hsout; subst halt
  have hlk66 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_66
  have hpick7 : (m2v2W24InvTables ++ x0 :: x1 :: rest)[7]? = some x1 := by
    have hlen : m2v2W24InvTables.length = 6 := m2v2W24InvTables_len
    rw [List.getElem?_append_right (by omega), hlen]; rfl
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(5+287*6)+(1+(1+(1+(1+0)))))))) (by decide)
  apply rt_push (.direct 9) (ByteArray.mk #[0x5d, 0x64, 0x54, 0x44, 0x11, 0x4a, 0xd1, 0xe4, 0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [sqz_w24InvBytes_eq]
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x1a]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn66_MK_POW hact (by decide) rfl hlk66 decode_m2v2FnBody_66
    ⟨hcfg, rfl, rfl, 6, Int.ofNat 16488041148801377373, x0 :: x1 :: rest,
     by decide, by decide, ⟨by decide, by unfold P pGoldilocks; decide⟩, rfl, rfl, rfl⟩
  apply rt_op1Negate hact (by decide) rfl
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) hpick7
  exact runsTo_refl _

end CashVM.WhirM2Blake3V2Cert
