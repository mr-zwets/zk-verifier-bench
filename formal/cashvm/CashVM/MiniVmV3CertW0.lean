import CashVM.MiniVmV3CertW0Part2

/-!
# CashVM.MiniVmV3CertW0

Direct zero-`sorry` Lean 4 bytecode certification of shipped `mv3FnBody_85` (`EVAL_W0`, 810 ops):
- `mv3Fn85_phases456` (`ip = 497..810`, exact cost `2310`): `eta^2..eta^5`, `zcMask`, `shMask`,
  `libraCore`, `libraScaled`, `laneW(z_2, z_3)`, `+ witVal`, stack cleanup.
- **`cert_mv3_fn85_EVAL_W0`** (exact cost `17905`): exact mathematical equivalence with
  `MiniVmV3Spec.evalMinivmV3W0Spec`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV3Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec CashVM.MiniVmV2Cert
open CashVM.MiniVmV3Bytes CashVM.MiniVmV3Decode CashVM.MiniVmV3Spec

private theorem mv3_w0_cat_sz (a b : ByteArray) (h : a.size + b.size ≤ 10000) :
    (a ++ b).size ≤ 10000 := by
  rw [mv2_ba_size_append]; exact h

private theorem mv3_w0_pGoldilocksBytes_eq : pGoldilocksBytes = encodeScriptNum P :=
  (encodeScriptNum_of_pos_bytes PNat [0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff] pGoldilocksBytes
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem mv3_w0_fitsNum_P : FitsNum P :=
  fitsNum_of_natAbs_lt P 8 (by decide) (by decide)

private theorem mv3_w0_getZ (z : ByteArray) (i : Nat) (_hz : z.size = 312) (hi : i < 13) :
    decodeEF3_24 (z.extract (24 * i) (24 * i + 24)) = (decodeEF3List z 13).getD i EF3.zero := by
  rw [mv3_w0_decodeEF3List_getD z 13 i hi, show 24 * (i + 1) = 24 * i + 24 by omega]

private theorem mv3_w0_inline_mulW {ops ip cs a rest alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (h0 : ip < ops.size) (hop0 : ops[ip]'h0 = .opSmallInt 7)
    (h1 : ip + 1 < ops.size) (hop1 : ops[ip + 1]'h1 = .opMul)
    (h2 : ip + 2 < ops.size) (hop2 : ops[ip + 2]'h2 = .push (.direct 9) pGoldilocksBytes)
    (h3 : ip + 3 < ops.size) (hop3 : ops[ip + 3]'h3 = .opMod)
    (h4 : ip + 4 < ops.size) (hop4 : ops[ip + 4]'h4 = .opRot)
    (h5 : ip + 5 < ops.size) (hop5 : ops[ip + 5]'h5 = .opRot)
    (ha : a.canonical)
    (hnext : RunsTo c
      { ops := ops, ip := ip + 6, codeSep := cs,
        stack := encodeScriptNum (EF3.mul ⟨0, 1, 0⟩ a).c2 ::
                 encodeScriptNum (EF3.mul ⟨0, 1, 0⟩ a).c1 ::
                 encodeScriptNum (EF3.mul ⟨0, 1, 0⟩ a).c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (6 + c)
      { ops := ops, ip := ip, codeSep := cs,
        stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  have hfc2 : FitsNum a.c2 := fitsNum_canon ha.2.2
  have hf7 : FitsNum (Int.ofNat 7) := fitsNum_small 7 (by decide)
  have hfprod : FitsNum (a.c2 * Int.ofNat 7) :=
    fitsNum_of_nonneg_lt (bound := P * 7) (Int.mul_nonneg ha.2.2.1 (by decide))
      (Int.mul_lt_mul_of_pos_right ha.2.2.2 (by decide)) (by decide)
  have htmod : Int.tmod (a.c2 * Int.ofNat 7) P = (7 * a.c2) % P := by
    rw [Int.tmod_eq_emod_of_nonneg (Int.mul_nonneg ha.2.2.1 (by decide)), Int.mul_comm]; rfl
  have hfeq : EF3.mul ⟨0, 1, 0⟩ a = ⟨(7 * a.c2) % P, a.c0, a.c1⟩ := by
    unfold EF3.mul
    have h0' : (0 * a.c0 + 7 * (1 * a.c2 + 0 * a.c1)) % P = (7 * a.c2) % P := by
      simp only [Int.zero_mul, Int.one_mul, Int.zero_add, Int.add_zero]
    have h1' : (0 * a.c1 + 1 * a.c0 + 7 * (0 * a.c2)) % P = a.c0 := by
      simp only [Int.zero_mul, Int.one_mul, Int.zero_add, Int.add_zero, Int.mul_zero]
      exact Int.emod_eq_of_lt ha.1.1 ha.1.2
    have h2' : (0 * a.c2 + 1 * a.c1 + 0 * a.c0) % P = a.c1 := by
      simp only [Int.zero_mul, Int.one_mul, Int.zero_add, Int.add_zero]
      exact Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2
    rw [h0', h1', h2']
  have hfmod : FitsNum (Int.tmod (a.c2 * Int.ofNat 7) P) := by
    rw [htmod]; exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + c)))))) (by omega)
  apply rt_smallInt 7 hact h0 hop0
  apply rt_mul hcfg hact h1 hop1 hfc2 hf7 hfprod
  apply rt_push (.direct 9) pGoldilocksBytes hcfg hact h2 hop2 (by decide) (by decide)
  rw [mv3_w0_pGoldilocksBytes_eq]
  apply rt_mod hcfg hact h3 hop3 hfprod mv3_w0_fitsNum_P pGoldilocks_ne_zero hfmod
  rw [htmod]
  apply rt_rot hact h4 hop4
  apply rt_rot hact h5 hop5
  rw [hfeq] at hnext
  exact hnext

private theorem mv3_w0_inline_mulW2 {ops ip cs a rest alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (h0 : ip < ops.size) (hop0 : ops[ip]'h0 = .opSmallInt 7)
    (h1 : ip + 1 < ops.size) (hop1 : ops[ip + 1]'h1 = .opMul)
    (h2 : ip + 2 < ops.size) (hop2 : ops[ip + 2]'h2 = .push (.direct 9) pGoldilocksBytes)
    (h3 : ip + 3 < ops.size) (hop3 : ops[ip + 3]'h3 = .opMod)
    (h4 : ip + 4 < ops.size) (hop4 : ops[ip + 4]'h4 = .opSwap)
    (h5 : ip + 5 < ops.size) (hop5 : ops[ip + 5]'h5 = .opSmallInt 7)
    (h6 : ip + 6 < ops.size) (hop6 : ops[ip + 6]'h6 = .opMul)
    (h7 : ip + 7 < ops.size) (hop7 : ops[ip + 7]'h7 = .push (.direct 9) pGoldilocksBytes)
    (h8 : ip + 8 < ops.size) (hop8 : ops[ip + 8]'h8 = .opMod)
    (h9 : ip + 9 < ops.size) (hop9 : ops[ip + 9]'h9 = .opSwap)
    (h10 : ip + 10 < ops.size) (hop10 : ops[ip + 10]'h10 = .opRot)
    (ha : a.canonical)
    (hnext : RunsTo c
      { ops := ops, ip := ip + 11, codeSep := cs,
        stack := encodeScriptNum (EF3.mul ⟨0, 0, 1⟩ a).c2 ::
                 encodeScriptNum (EF3.mul ⟨0, 0, 1⟩ a).c1 ::
                 encodeScriptNum (EF3.mul ⟨0, 0, 1⟩ a).c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (11 + c)
      { ops := ops, ip := ip, codeSep := cs,
        stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  have hfc2 : FitsNum a.c2 := fitsNum_canon ha.2.2
  have hfc1 : FitsNum a.c1 := fitsNum_canon ha.2.1
  have hf7 : FitsNum (Int.ofNat 7) := fitsNum_small 7 (by decide)
  have hfprod2 : FitsNum (a.c2 * Int.ofNat 7) :=
    fitsNum_of_nonneg_lt (bound := P * 7) (Int.mul_nonneg ha.2.2.1 (by decide))
      (Int.mul_lt_mul_of_pos_right ha.2.2.2 (by decide)) (by decide)
  have hfprod1 : FitsNum (a.c1 * Int.ofNat 7) :=
    fitsNum_of_nonneg_lt (bound := P * 7) (Int.mul_nonneg ha.2.1.1 (by decide))
      (Int.mul_lt_mul_of_pos_right ha.2.1.2 (by decide)) (by decide)
  have htmod2 : Int.tmod (a.c2 * Int.ofNat 7) P = (7 * a.c2) % P := by
    rw [Int.tmod_eq_emod_of_nonneg (Int.mul_nonneg ha.2.2.1 (by decide)), Int.mul_comm]; rfl
  have htmod1 : Int.tmod (a.c1 * Int.ofNat 7) P = (7 * a.c1) % P := by
    rw [Int.tmod_eq_emod_of_nonneg (Int.mul_nonneg ha.2.1.1 (by decide)), Int.mul_comm]; rfl
  have hfeq : EF3.mul ⟨0, 0, 1⟩ a = ⟨(7 * a.c1) % P, (7 * a.c2) % P, a.c0⟩ := by
    unfold EF3.mul
    have h0' : (0 * a.c0 + 7 * (0 * a.c2 + 1 * a.c1)) % P = (7 * a.c1) % P := by
      simp only [Int.zero_mul, Int.one_mul, Int.zero_add]
    have h1' : (0 * a.c1 + 0 * a.c0 + 7 * (1 * a.c2)) % P = (7 * a.c2) % P := by
      simp only [Int.zero_mul, Int.one_mul, Int.zero_add, Int.add_zero]
    have h2' : (0 * a.c2 + 0 * a.c1 + 1 * a.c0) % P = a.c0 := by
      simp only [Int.zero_mul, Int.one_mul, Int.zero_add]
      exact Int.emod_eq_of_lt ha.1.1 ha.1.2
    rw [h0', h1', h2']
  have hfmod2 : FitsNum (Int.tmod (a.c2 * Int.ofNat 7) P) := by
    rw [htmod2]; exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hfmod1 : FitsNum (Int.tmod (a.c1 * Int.ofNat 7) P) := by
    rw [htmod1]; exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + c))))))))))) (by omega)
  apply rt_smallInt 7 hact h0 hop0
  apply rt_mul hcfg hact h1 hop1 hfc2 hf7 hfprod2
  apply rt_push (.direct 9) pGoldilocksBytes hcfg hact h2 hop2 (by decide) (by decide)
  rw [mv3_w0_pGoldilocksBytes_eq]
  apply rt_mod hcfg hact h3 hop3 hfprod2 mv3_w0_fitsNum_P pGoldilocks_ne_zero hfmod2
  rw [htmod2]
  apply rt_swap hact h4 hop4
  apply rt_smallInt 7 hact h5 hop5
  apply rt_mul hcfg hact h6 hop6 hfc1 hf7 hfprod1
  apply rt_push (.direct 9) pGoldilocksBytes hcfg hact h7 hop7 (by decide) (by decide)
  rw [mv3_w0_pGoldilocksBytes_eq]
  apply rt_mod hcfg hact h8 hop8 hfprod1 mv3_w0_fitsNum_P pGoldilocks_ne_zero hfmod1
  rw [htmod1]
  apply rt_swap hact h9 hop9
  apply rt_rot hact h10 hop10
  rw [hfeq] at hnext
  exact hnext

/-! ## Phases 4, 5a, 5b, 6a, 6b (`ip = 497..810`, exact cost `2310`) -/

set_option maxHeartbeats 800000 in
theorem mv3Fn85_phases456 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (sumZc eq0 sumSh dotSh dotZc witVal : EF3)
    (hsumZcC : sumZc.canonical) (heq0C : eq0.canonical) (hsumShC : sumSh.canonical)
    (hdotShC : dotSh.canonical) (hdotZcC : dotZc.canonical) (hwitC : witVal.canonical)
    (et bt gm rp r z : ByteArray) (rest altOut : List ByteArray)
    (hzSz : z.size = 312) (hetSz : et.size = 24)
    (hzC : ∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical)
    (hetC : (decodeEF3_24 et).canonical) :
    let getZ i := (decodeEF3List z 13).getD i EF3.zero
    let eta := decodeEF3_24 et
    let eta2 := EF3.sq eta; let eta3 := EF3.mul eta2 eta; let eta4 := EF3.mul eta3 eta; let eta5 := EF3.mul eta4 eta
    let zcMask := EF3.add (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumZc 64)) eta2) (EF3.mul (EF3.add eq0 dotZc) eta3)
    let shMask := EF3.add (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumSh 64)) eta4) (EF3.mul (EF3.add eq0 dotSh) eta5)
    let libraCore := EF3.add (EF3.mul zcMask (EF3.oneMinus (getZ 12))) (EF3.mul shMask (getZ 12))
    let libraScaled := EF3.mul (EF3.mul (EF3.mul (EF3.mul libraCore (EF3.oneMinus (getZ 4))) (EF3.oneMinus (getZ 5))) (getZ 0)) (getZ 1)
    let u := EF3.oneMinus (getZ 2); let v := EF3.oneMinus (getZ 3); let uv := EF3.mul u v
    let laneW := EF3.add uv (EF3.add (EF3.mul ⟨0, 1, 0⟩ (EF3.sub v uv)) (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv)))
    let res := EF3.add (EF3.mul libraScaled laneW) witVal
    RunsTo 2310
      { ops := mv3FnOps_85, ip := 497, codeSep := cs,
        stack := encodeEF3_24 sumZc :: encodeEF3_24 eq0 :: encodeEF3_24 sumSh :: encodeEF3_24 dotSh :: encodeEF3_24 dotZc :: encodeEF3_24 witVal :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 810, codeSep := cs,
        stack := encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  have hlk35 := mv3_w0_lk_small htbl 1 0x01 mv3FnBody_35 (mv3_w0_enc_small 1 (by decide) (by decide)) mv3FnLookup_35
  have hlk38 := mv3_w0_lk_small htbl 2 0x02 mv3FnBody_38 (mv3_w0_enc_small 2 (by decide) (by decide)) mv3FnLookup_38
  have hlk43 := mv3_w0_lk_small htbl 4 0x04 mv3FnBody_43 (mv3_w0_enc_small 4 (by decide) (by decide)) mv3FnLookup_43
  have hlk39 := mv3_w0_lk_small htbl 6 0x06 mv3FnBody_39 (mv3_w0_enc_small 6 (by decide) (by decide)) mv3FnLookup_39
  have hlk66 := mv3_w0_lk_small htbl 15 0x0f mv3FnBody_66 (mv3_w0_enc_small 15 (by decide) (by decide)) mv3FnLookup_66
  have hlk37 := mv3FnLookup_of_hasTable htbl mv3FnLookup_37
  have hlk40 := mv3FnLookup_of_hasTable htbl mv3FnLookup_40
  let getZ i := (decodeEF3List z 13).getD i EF3.zero
  have hgetZC : ∀ i < 13, (getZ i).canonical := fun i hi => by
    dsimp only [getZ]; rw [mv3_w0_decodeEF3List_getD z 13 i hi]; exact hzC i hi
  let eta := decodeEF3_24 et
  let eta2 := EF3.sq eta; let eta3 := EF3.mul eta2 eta; let eta4 := EF3.mul eta3 eta; let eta5 := EF3.mul eta4 eta
  have heta2C : eta2.canonical := mv2_ef3_mul_canon _ _
  have heta3C : eta3.canonical := mv2_ef3_mul_canon _ _
  have heta4C : eta4.canonical := mv2_ef3_mul_canon _ _
  have heta5C : eta5.canonical := mv2_ef3_mul_canon _ _
  let etas := encodeEF3_24 eta2 ++ (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5))
  have hetasSz : etas.size = 96 := by simp [etas, mv2_ba_size_append, encodeEF3_24_size]
  have hetas_0 : decodeEF3_24 (etas.extract 0 24) = eta2 := by
    rw [mv2_ba_extract_append_left _ _ (encodeEF3_24_size _), decodeEF3_24_encodeEF3_24 _ heta2C]
  have hetas_1 : decodeEF3_24 (etas.extract 24 48) = eta3 := by
    have h1 := ba_extract_extract etas 24 96 0 24 (by decide) (by decide)
    simp only [Nat.add_zero, Nat.reduceAdd] at h1
    rw [← h1, show (96 : Nat) = etas.size from hetasSz.symm, mv2_ba_extract_append_right _ _ (encodeEF3_24_size _),
        mv2_ba_extract_append_left _ _ (encodeEF3_24_size _), decodeEF3_24_encodeEF3_24 _ heta3C]
  have hetas_2 : decodeEF3_24 (etas.extract 48 72) = eta4 := by
    have h1 := ba_extract_extract etas 24 96 24 24 (by decide) (by decide)
    simp only [Nat.reduceAdd] at h1
    rw [← h1, show (96 : Nat) = etas.size from hetasSz.symm, mv2_ba_extract_append_right _ _ (encodeEF3_24_size _)]
    have h2 := ba_extract_extract (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5)) 24 72 0 24 (by decide) (by decide)
    simp only [Nat.add_zero, Nat.reduceAdd] at h2
    rw [← h2, show (72 : Nat) = (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5)).size by simp [mv2_ba_size_append, encodeEF3_24_size],
        mv2_ba_extract_append_right _ _ (encodeEF3_24_size _), mv2_ba_extract_append_left _ _ (encodeEF3_24_size _), decodeEF3_24_encodeEF3_24 _ heta4C]
  have hetas_3 : decodeEF3_24 (etas.extract 72 96) = eta5 := by
    have h1 := ba_extract_extract etas 24 96 48 24 (by decide) (by decide)
    simp only [Nat.reduceAdd] at h1
    rw [← h1, show (96 : Nat) = etas.size from hetasSz.symm, mv2_ba_extract_append_right _ _ (encodeEF3_24_size _)]
    have h2 := ba_extract_extract (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5)) 24 72 24 24 (by decide) (by decide)
    simp only [Nat.reduceAdd] at h2
    rw [← h2, show (72 : Nat) = (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5)).size by simp [mv2_ba_size_append, encodeEF3_24_size],
        mv2_ba_extract_append_right _ _ (encodeEF3_24_size _)]
    rw [show (48 : Nat) = (encodeEF3_24 eta4 ++ encodeEF3_24 eta5).size by simp [mv2_ba_size_append, encodeEF3_24_size],
        mv2_ba_extract_append_right _ _ (encodeEF3_24_size _), decodeEF3_24_encodeEF3_24 _ heta5C]
  let zcPart := EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumZc 64)) eta2) (EF3.mul (EF3.add eq0 dotZc) eta3)) (EF3.oneMinus (getZ 12))
  have hzcPartC : zcPart.canonical := mv2_ef3_mul_canon _ _
  let libraCore := EF3.add zcPart (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumSh 64)) eta4) (EF3.mul (EF3.add eq0 dotSh) eta5)) (getZ 12))
  have hlibraCoreC : libraCore.canonical := mv2_ef3_add_canon _ _
  let libraScaled := EF3.mul (EF3.mul (EF3.mul (EF3.mul libraCore (EF3.oneMinus (getZ 4))) (EF3.oneMinus (getZ 5))) (getZ 0)) (getZ 1)
  have hlibraScaledC : libraScaled.canonical := mv2_ef3_mul_canon _ _
  let u := EF3.oneMinus (getZ 2); let v := EF3.oneMinus (getZ 3); let uv := EF3.mul u v; let d1 := EF3.sub v uv
  have huC : u.canonical := mv2_ef3_sub_canon _ _; have huvC : uv.canonical := mv2_ef3_mul_canon _ _; have hd1C : d1.canonical := mv2_ef3_sub_canon _ _
  let baseStk := encodeEF3_24 sumZc :: encodeEF3_24 eq0 :: encodeEF3_24 sumSh :: encodeEF3_24 dotSh :: encodeEF3_24 dotZc :: encodeEF3_24 witVal :: et :: bt :: gm :: rp :: r :: z :: rest
  have hP4 : RunsTo 447
      { ops := mv3FnOps_85, ip := 497, codeSep := cs, stack := baseStk, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 563, codeSep := cs, stack := etas :: baseStk, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 39 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_smallInt 6 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 17 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 18 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 19 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 20 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 21 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, et, 0, _, fitsNum_small 0 (by decide), (by omega), rfl, rfl⟩
    rw [mv3_w0_ba_extract_full et 24 hetSz]
    apply rt_push (.direct 1) (ByteArray.mk #[0x2f]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 22 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn37_SQE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 23 (by decide)) hlk37 decode_mv3FnBody_37
      ⟨hcfg, htbl, rfl, rfl, rfl, eta, _, hetC, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 24 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 25 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 26 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 27 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 28 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 29 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 4 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 30 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 31 (by decide)) hlk43 decode_mv3FnBody_43
      ⟨hcfg, rfl, rfl, rfl, (EF3.sq eta), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_toAlt hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 32 (by decide))
    apply rt_smallInt 9 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 33 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 34 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 35 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 36 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 37 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, et, 0, _, fitsNum_small 0 (by decide), (by omega), rfl, rfl⟩
    rw [mv3_w0_ba_extract_full et 24 hetSz]
    apply rt_smallInt 1 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 38 (by decide))
    apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c12 39 (by decide)) hlk35 decode_mv3FnBody_35
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.sq eta), eta, _, (mv2_ef3_mul_canon _ _), hetC, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 0 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 1 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 2 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 3 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 4 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 5 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 4 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 6 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 7 (by decide)) hlk43 decode_mv3FnBody_43
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul (EF3.sq eta) eta), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_toAlt hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 8 (by decide))
    apply rt_smallInt 9 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 9 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 10 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 11 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 12 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 13 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, et, 0, _, fitsNum_small 0 (by decide), (by omega), rfl, rfl⟩
    rw [mv3_w0_ba_extract_full et 24 hetSz]
    apply rt_smallInt 1 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 14 (by decide))
    apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 15 (by decide)) hlk35 decode_mv3FnBody_35
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (EF3.sq eta) eta), eta, _, (mv2_ef3_mul_canon _ _), hetC, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 16 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 17 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 18 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 19 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 20 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 21 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 4 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 22 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 23 (by decide)) hlk43 decode_mv3FnBody_43
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul (EF3.mul (EF3.sq eta) eta) eta), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_toAlt hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 24 (by decide))
    apply rt_smallInt 9 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 25 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 26 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 27 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 28 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 29 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, et, 0, _, fitsNum_small 0 (by decide), (by omega), rfl, rfl⟩
    rw [mv3_w0_ba_extract_full et 24 hetSz]
    apply rt_smallInt 1 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 30 (by decide))
    apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 31 (by decide)) hlk35 decode_mv3FnBody_35
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (EF3.mul (EF3.sq eta) eta) eta), eta, _, (mv2_ef3_mul_canon _ _), hetC, rfl, rfl⟩
    apply rt_smallInt 4 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 32 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 33 (by decide)) hlk43 decode_mv3FnBody_43
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul (EF3.mul (EF3.mul (EF3.sq eta) eta) eta) eta), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_fromAlt hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 34 (by decide))
    apply rt_swap hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 35 (by decide))
    apply rt_cat hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 36 (by decide)) (mv3_w0_cat_sz _ _ (by simp [mv2_ba_size_append, encodeEF3_24_size]))
    apply rt_fromAlt hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 37 (by decide))
    apply rt_swap hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 38 (by decide))
    apply rt_cat hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c13 39 (by decide)) (mv3_w0_cat_sz _ _ (by simp [mv2_ba_size_append, encodeEF3_24_size]))
    apply rt_fromAlt hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 0 (by decide))
    apply rt_swap hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 1 (by decide))
    apply rt_cat hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 2 (by decide)) (mv3_w0_cat_sz _ _ (by simp [mv2_ba_size_append, encodeEF3_24_size]))
    exact runsTo_refl _
  have hP5a : RunsTo 517
      { ops := mv3FnOps_85, ip := 563, codeSep := cs, stack := etas :: baseStk, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 618, codeSep := cs, stack := encodeScriptNum zcPart.c2 :: encodeScriptNum zcPart.c1 :: encodeScriptNum zcPart.c0 :: etas :: baseStk,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + 15 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + 15 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 46 + (0)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 3 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 4 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 5 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 6 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 7 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 eq0), 0, _, fitsNum_small 0 (by decide), (by rw [encodeEF3_24_size eq0]; decide), rfl, rfl⟩
    rw [mv3_w0_ba_extract_full _ 24 (encodeEF3_24_size eq0), decodeEF3_24_encodeEF3_24 _ heq0C]
    apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x00]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 8 (by decide)) (by decide) (by decide)
    rw [mv3_w0_enc_128]
    apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 9 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn40_MULF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 10 (by decide)) hlk40 decode_mv3FnBody_40
      ⟨hcfg, rfl, rfl, rfl, eq0, 128, _, heq0C, ⟨by decide, by decide⟩, rfl, rfl⟩
    apply rt_smallInt 4 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 11 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 12 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 13 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 14 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 15 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 sumZc), 0, _, fitsNum_small 0 (by decide), (by rw [encodeEF3_24_size sumZc]; decide), rfl, rfl⟩
    rw [mv3_w0_ba_extract_full _ 24 (encodeEF3_24_size sumZc), decodeEF3_24_encodeEF3_24 _ hsumZcC]
    apply rt_push (.direct 1) (ByteArray.mk #[0x40]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 16 (by decide)) (by decide) (by decide)
    rw [mv3_w0_enc_64]
    apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 17 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn40_MULF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 18 (by decide)) hlk40 decode_mv3FnBody_40
      ⟨hcfg, rfl, rfl, rfl, sumZc, 64, _, hsumZcC, ⟨by decide, by decide⟩, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 19 (by decide))
    apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 20 (by decide)) hlk38 decode_mv3FnBody_38
      ⟨hcfg, rfl, rfl, rfl, (EF3.scale eq0 128), (EF3.scale sumZc 64), _, (mv3_w0_ef3_scale_canon _ _), (mv3_w0_ef3_scale_canon _ _), rfl, rfl⟩
    apply rt_smallInt 3 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 21 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 22 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 23 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 24 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 25 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, etas, 0, _, fitsNum_small 0 (by decide), (by rw [hetasSz]; decide), rfl, rfl⟩
    rw [hetas_0]
    apply rt_smallInt 1 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 26 (by decide))
    apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 27 (by decide)) hlk35 decode_mv3FnBody_35
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.scale eq0 128) (EF3.scale sumZc 64)), eta2, _, (mv2_ef3_add_canon _ _), heta2C, rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 28 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 29 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 30 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 31 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 32 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 eq0), 0, _, fitsNum_small 0 (by decide), (by rw [encodeEF3_24_size eq0]; decide), rfl, rfl⟩
    rw [mv3_w0_ba_extract_full _ 24 (encodeEF3_24_size eq0), decodeEF3_24_encodeEF3_24 _ heq0C]
    apply rt_smallInt 11 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 33 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 34 (by decide)) (fitsNum_small 11 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 35 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 36 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 37 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 dotZc), 0, _, fitsNum_small 0 (by decide), (by rw [encodeEF3_24_size dotZc]; decide), rfl, rfl⟩
    rw [mv3_w0_ba_extract_full _ 24 (encodeEF3_24_size dotZc), decodeEF3_24_encodeEF3_24 _ hdotZcC]
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 38 (by decide))
    apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c14 39 (by decide)) hlk38 decode_mv3FnBody_38
      ⟨hcfg, rfl, rfl, rfl, eq0, dotZc, _, heq0C, hdotZcC, rfl, rfl⟩
    apply rt_smallInt 6 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 0 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 1 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 2 (by decide)) (by decide) (by decide)
    rw [mv3_w0_enc_24]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 3 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 4 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, etas, 24, _, fitsNum_small 24 (by decide), (by rw [hetasSz]; decide), rfl, rfl⟩
    rw [hetas_1]
    apply rt_smallInt 1 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 5 (by decide))
    apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 6 (by decide)) hlk35 decode_mv3FnBody_35
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add eq0 dotZc), eta3, _, (mv2_ef3_add_canon _ _), heta3C, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 7 (by decide))
    apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 8 (by decide)) hlk38 decode_mv3FnBody_38
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumZc 64)) eta2), (EF3.mul (EF3.add eq0 dotZc) eta3), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 15 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 9 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 10 (by decide)) (fitsNum_small 15 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 11 (by decide)) (by decide) (by decide)
    rw [mv3_w0_enc_288]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 12 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 13 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 288, _, fitsNum_small 288 (by decide), (by omega), rfl, rfl⟩
    rw [show (288 : Nat) = 24 * 12 by decide, mv3_w0_getZ z 12 hzSz (by decide)]
    apply rt_smallInt 15 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 14 (by decide))
    apply rt_invoke cert_mv3_fn66_ONE_M hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 15 (by decide)) hlk66 decode_mv3FnBody_66
      ⟨hcfg, htbl, rfl, rfl, rfl, (getZ 12), _, (hgetZC 12 (by decide)), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 16 (by decide))
    apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 17 (by decide)) hlk35 decode_mv3FnBody_35
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumZc 64)) eta2) (EF3.mul (EF3.add eq0 dotZc) eta3)), (EF3.oneMinus (getZ 12)), _, (mv2_ef3_add_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    exact runsTo_refl _
  have hP5b : RunsTo 504
      { ops := mv3FnOps_85, ip := 618, codeSep := cs, stack := encodeScriptNum zcPart.c2 :: encodeScriptNum zcPart.c1 :: encodeScriptNum zcPart.c0 :: etas :: baseStk,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 673, codeSep := cs, stack := encodeScriptNum libraCore.c2 :: encodeScriptNum libraCore.c1 :: encodeScriptNum libraCore.c0 :: etas :: baseStk,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + 15 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + 15 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 16 + (0)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 18 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 19 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 20 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 21 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 22 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 eq0), 0, _, fitsNum_small 0 (by decide), (by rw [encodeEF3_24_size eq0]; decide), rfl, rfl⟩
    rw [mv3_w0_ba_extract_full _ 24 (encodeEF3_24_size eq0), decodeEF3_24_encodeEF3_24 _ heq0C]
    apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x00]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 23 (by decide)) (by decide) (by decide)
    rw [mv3_w0_enc_128]
    apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 24 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn40_MULF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 25 (by decide)) hlk40 decode_mv3FnBody_40
      ⟨hcfg, rfl, rfl, rfl, eq0, 128, _, heq0C, ⟨by decide, by decide⟩, rfl, rfl⟩
    apply rt_smallInt 9 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 26 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 27 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 28 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 29 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 30 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 sumSh), 0, _, fitsNum_small 0 (by decide), (by rw [encodeEF3_24_size sumSh]; decide), rfl, rfl⟩
    rw [mv3_w0_ba_extract_full _ 24 (encodeEF3_24_size sumSh), decodeEF3_24_encodeEF3_24 _ hsumShC]
    apply rt_push (.direct 1) (ByteArray.mk #[0x40]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 31 (by decide)) (by decide) (by decide)
    rw [mv3_w0_enc_64]
    apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 32 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn40_MULF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 33 (by decide)) hlk40 decode_mv3FnBody_40
      ⟨hcfg, rfl, rfl, rfl, sumSh, 64, _, hsumShC, ⟨by decide, by decide⟩, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 34 (by decide))
    apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 35 (by decide)) hlk38 decode_mv3FnBody_38
      ⟨hcfg, rfl, rfl, rfl, (EF3.scale eq0 128), (EF3.scale sumSh 64), _, (mv3_w0_ef3_scale_canon _ _), (mv3_w0_ef3_scale_canon _ _), rfl, rfl⟩
    apply rt_smallInt 6 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 36 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 37 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 38 (by decide)) (by decide) (by decide)
    rw [mv3_w0_enc_48]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c15 39 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 0 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, etas, 48, _, fitsNum_small 48 (by decide), (by rw [hetasSz]; decide), rfl, rfl⟩
    rw [hetas_2]
    apply rt_smallInt 1 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 1 (by decide))
    apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 2 (by decide)) hlk35 decode_mv3FnBody_35
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.scale eq0 128) (EF3.scale sumSh 64)), eta4, _, (mv2_ef3_add_canon _ _), heta4C, rfl, rfl⟩
    apply rt_smallInt 8 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 3 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 4 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 5 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 6 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 7 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 eq0), 0, _, fitsNum_small 0 (by decide), (by rw [encodeEF3_24_size eq0]; decide), rfl, rfl⟩
    rw [mv3_w0_ba_extract_full _ 24 (encodeEF3_24_size eq0), decodeEF3_24_encodeEF3_24 _ heq0C]
    apply rt_smallInt 13 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 8 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 9 (by decide)) (fitsNum_small 13 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 10 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 11 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 12 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 dotSh), 0, _, fitsNum_small 0 (by decide), (by rw [encodeEF3_24_size dotSh]; decide), rfl, rfl⟩
    rw [mv3_w0_ba_extract_full _ 24 (encodeEF3_24_size dotSh), decodeEF3_24_encodeEF3_24 _ hdotShC]
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 13 (by decide))
    apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 14 (by decide)) hlk38 decode_mv3FnBody_38
      ⟨hcfg, rfl, rfl, rfl, eq0, dotSh, _, heq0C, hdotShC, rfl, rfl⟩
    apply rt_smallInt 9 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 15 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 16 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x48]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 17 (by decide)) (by decide) (by decide)
    rw [mv3_w0_enc_72]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 18 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 19 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, etas, 72, _, fitsNum_small 72 (by decide), (by rw [hetasSz]; decide), rfl, rfl⟩
    rw [hetas_3]
    apply rt_smallInt 1 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 20 (by decide))
    apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 21 (by decide)) hlk35 decode_mv3FnBody_35
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add eq0 dotSh), eta5, _, (mv2_ef3_add_canon _ _), heta5C, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 22 (by decide))
    apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 23 (by decide)) hlk38 decode_mv3FnBody_38
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumSh 64)) eta4), (EF3.mul (EF3.add eq0 dotSh) eta5), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 24 (by decide)) (by decide) (by decide)
    rw [mv3_w0_enc_18]
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 25 (by decide)) (fitsNum_small 18 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 26 (by decide)) (by decide) (by decide)
    rw [mv3_w0_enc_288]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 27 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 28 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 288, _, fitsNum_small 288 (by decide), (by omega), rfl, rfl⟩
    rw [show (288 : Nat) = 24 * 12 by decide, mv3_w0_getZ z 12 hzSz (by decide)]
    apply rt_smallInt 1 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 29 (by decide))
    apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 30 (by decide)) hlk35 decode_mv3FnBody_35
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumSh 64)) eta4) (EF3.mul (EF3.add eq0 dotSh) eta5)), (getZ 12), _, (mv2_ef3_add_canon _ _), (hgetZC 12 (by decide)), rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 31 (by decide))
    apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 32 (by decide)) hlk38 decode_mv3FnBody_38
      ⟨hcfg, rfl, rfl, rfl, zcPart, (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumSh 64)) eta4) (EF3.mul (EF3.add eq0 dotSh) eta5)) (getZ 12)), _, hzcPartC, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    exact runsTo_refl _
  have hP6a : RunsTo 630
      { ops := mv3FnOps_85, ip := 673, codeSep := cs, stack := encodeScriptNum libraCore.c2 :: encodeScriptNum libraCore.c1 :: encodeScriptNum libraCore.c0 :: etas :: baseStk,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 747, codeSep := cs,
        stack := encodeScriptNum d1.c2 :: encodeScriptNum d1.c1 :: encodeScriptNum d1.c0 ::
                 encodeScriptNum uv.c2 :: encodeScriptNum uv.c1 :: encodeScriptNum uv.c0 ::
                 encodeScriptNum u.c2 :: encodeScriptNum u.c1 :: encodeScriptNum u.c0 ::
                 encodeScriptNum libraScaled.c2 :: encodeScriptNum libraScaled.c1 :: encodeScriptNum libraScaled.c0 :: etas :: baseStk,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + (0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    -- * (1 - z[4])
    apply rt_smallInt 15 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 33 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 34 (by decide)) (fitsNum_small 15 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 35 (by decide)) (by decide) (by decide)
    rw [mv3_w0_enc_96]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 36 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 37 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 96, _, fitsNum_small 96 (by decide), (by omega), rfl, rfl⟩
    rw [show (96 : Nat) = 24 * 4 by decide, mv3_w0_getZ z 4 hzSz (by decide)]
    apply rt_smallInt 15 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 38 (by decide))
    apply rt_invoke cert_mv3_fn66_ONE_M hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c16 39 (by decide)) hlk66 decode_mv3FnBody_66
      ⟨hcfg, htbl, rfl, rfl, rfl, (getZ 4), _, (hgetZC 4 (by decide)), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 0 (by decide))
    apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 1 (by decide)) hlk35 decode_mv3FnBody_35
      ⟨hcfg, htbl, rfl, rfl, rfl, libraCore, (EF3.oneMinus (getZ 4)), _, hlibraCoreC, (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    -- * (1 - z[5])
    apply rt_smallInt 15 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 2 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 3 (by decide)) (fitsNum_small 15 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x78]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 4 (by decide)) (by decide) (by decide)
    rw [mv3_w0_enc_120]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 5 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 6 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 120, _, fitsNum_small 120 (by decide), (by omega), rfl, rfl⟩
    rw [show (120 : Nat) = 24 * 5 by decide, mv3_w0_getZ z 5 hzSz (by decide)]
    apply rt_smallInt 15 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 7 (by decide))
    apply rt_invoke cert_mv3_fn66_ONE_M hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 8 (by decide)) hlk66 decode_mv3FnBody_66
      ⟨hcfg, htbl, rfl, rfl, rfl, (getZ 5), _, (hgetZC 5 (by decide)), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 9 (by decide))
    apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 10 (by decide)) hlk35 decode_mv3FnBody_35
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul libraCore (EF3.oneMinus (getZ 4))), (EF3.oneMinus (getZ 5)), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    -- * z[0]
    apply rt_smallInt 15 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 11 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 12 (by decide)) (fitsNum_small 15 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 13 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 14 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 15 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 0, _, fitsNum_small 0 (by decide), (by omega), rfl, rfl⟩
    rw [show (0 : Nat) = 24 * 0 by decide, mv3_w0_getZ z 0 hzSz (by decide)]
    apply rt_smallInt 1 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 16 (by decide))
    apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 17 (by decide)) hlk35 decode_mv3FnBody_35
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (EF3.mul libraCore (EF3.oneMinus (getZ 4))) (EF3.oneMinus (getZ 5))), (getZ 0), _, (mv2_ef3_mul_canon _ _), (hgetZC 0 (by decide)), rfl, rfl⟩
    -- * z[1]
    apply rt_smallInt 15 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 18 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 19 (by decide)) (fitsNum_small 15 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 20 (by decide)) (by decide) (by decide)
    rw [mv3_w0_enc_24]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 21 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 22 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 24, _, fitsNum_small 24 (by decide), (by omega), rfl, rfl⟩
    rw [show (24 : Nat) = 24 * 1 by decide, mv3_w0_getZ z 1 hzSz (by decide)]
    apply rt_smallInt 1 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 23 (by decide))
    apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 24 (by decide)) hlk35 decode_mv3FnBody_35
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (EF3.mul (EF3.mul libraCore (EF3.oneMinus (getZ 4))) (EF3.oneMinus (getZ 5))) (getZ 0)), (getZ 1), _, (mv2_ef3_mul_canon _ _), (hgetZC 1 (by decide)), rfl, rfl⟩
    -- u = 1 - z[2], v = 1 - z[3], uv, d1 = v - uv
    apply rt_smallInt 15 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 25 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 26 (by decide)) (fitsNum_small 15 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 27 (by decide)) (by decide) (by decide)
    rw [mv3_w0_enc_48]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 28 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 29 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 48, _, fitsNum_small 48 (by decide), (by omega), rfl, rfl⟩
    rw [show (48 : Nat) = 24 * 2 by decide, mv3_w0_getZ z 2 hzSz (by decide)]
    apply rt_smallInt 15 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 30 (by decide))
    apply rt_invoke cert_mv3_fn66_ONE_M hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 31 (by decide)) hlk66 decode_mv3FnBody_66
      ⟨hcfg, htbl, rfl, rfl, rfl, (getZ 2), _, (hgetZC 2 (by decide)), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 32 (by decide)) (by decide) (by decide)
    rw [mv3_w0_enc_18]
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 33 (by decide)) (fitsNum_small 18 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x48]) hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 34 (by decide)) (by decide) (by decide)
    rw [mv3_w0_enc_72]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 35 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 36 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 72, _, fitsNum_small 72 (by decide), (by omega), rfl, rfl⟩
    rw [show (72 : Nat) = 24 * 3 by decide, mv3_w0_getZ z 3 hzSz (by decide)]
    apply rt_smallInt 15 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 37 (by decide))
    apply rt_invoke cert_mv3_fn66_ONE_M hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 38 (by decide)) hlk66 decode_mv3FnBody_66
      ⟨hcfg, htbl, rfl, rfl, rfl, (getZ 3), _, (hgetZC 3 (by decide)), rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c17 39 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 0 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 1 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 2 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 3 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 4 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 5 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 6 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 7 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 8 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 9 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 10 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 1 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 11 (by decide))
    apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 12 (by decide)) hlk35 decode_mv3FnBody_35
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.oneMinus (getZ 2)), (EF3.oneMinus (getZ 3)), _, (mv2_ef3_sub_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 13 (by decide))
    apply rt_roll hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 14 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 15 (by decide))
    apply rt_roll hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 16 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 17 (by decide))
    apply rt_roll hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 18 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 19 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 20 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 21 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 22 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 23 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 24 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 6 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 25 (by decide))
    apply rt_invoke cert_mv3_fn39_SUBE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 26 (by decide)) hlk39 decode_mv3FnBody_39
      ⟨hcfg, rfl, rfl, rfl, (EF3.oneMinus (getZ 3)), (EF3.mul (EF3.oneMinus (getZ 2)) (EF3.oneMinus (getZ 3))), _, (mv2_ef3_sub_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    exact runsTo_refl _
  have hP6b : RunsTo 212
      { ops := mv3FnOps_85, ip := 747, codeSep := cs,
        stack := encodeScriptNum d1.c2 :: encodeScriptNum d1.c1 :: encodeScriptNum d1.c0 ::
                 encodeScriptNum uv.c2 :: encodeScriptNum uv.c1 :: encodeScriptNum uv.c0 ::
                 encodeScriptNum u.c2 :: encodeScriptNum u.c1 :: encodeScriptNum u.c0 ::
                 encodeScriptNum libraScaled.c2 :: encodeScriptNum libraScaled.c1 :: encodeScriptNum libraScaled.c0 :: etas :: baseStk,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 810, codeSep := cs,
        stack := encodeScriptNum (EF3.add (EF3.mul libraScaled (EF3.add uv (EF3.add (EF3.mul ⟨0, 1, 0⟩ d1) (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv))))) witVal).c2 ::
                 encodeScriptNum (EF3.add (EF3.mul libraScaled (EF3.add uv (EF3.add (EF3.mul ⟨0, 1, 0⟩ d1) (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv))))) witVal).c1 ::
                 encodeScriptNum (EF3.add (EF3.mul libraScaled (EF3.add uv (EF3.add (EF3.mul ⟨0, 1, 0⟩ d1) (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv))))) witVal).c0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 6 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + (11 + (1 + (1 + 16 + (1 + (1 + 16 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (0))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply mv3_w0_inline_mulW hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 27 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 28 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 29 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 30 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 31 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 32 (by decide)) hd1C
    apply rt_smallInt 8 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 33 (by decide))
    apply rt_roll hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 34 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 35 (by decide))
    apply rt_roll hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 36 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 37 (by decide))
    apply rt_roll hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 38 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c18 39 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 0 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 1 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 2 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 3 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 4 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 6 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 5 (by decide))
    apply rt_invoke cert_mv3_fn39_SUBE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 6 (by decide)) hlk39 decode_mv3FnBody_39
      ⟨hcfg, rfl, rfl, rfl, u, uv, _, huC, huvC, rfl, rfl⟩
    apply mv3_w0_inline_mulW2 hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 7 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 8 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 9 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 10 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 11 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 12 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 13 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 14 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 15 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 16 (by decide)) (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 17 (by decide)) (mv2_ef3_sub_canon _ _)
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 18 (by decide))
    apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 19 (by decide)) hlk38 decode_mv3FnBody_38
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul ⟨0, 1, 0⟩ d1), (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv)), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 20 (by decide))
    apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 21 (by decide)) hlk38 decode_mv3FnBody_38
      ⟨hcfg, rfl, rfl, rfl, uv, (EF3.add (EF3.mul ⟨0, 1, 0⟩ d1) (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv))), _, huvC, (mv2_ef3_add_canon _ _), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 22 (by decide))
    apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 23 (by decide)) hlk35 decode_mv3FnBody_35
      ⟨hcfg, htbl, rfl, rfl, rfl, libraScaled, (EF3.add uv (EF3.add (EF3.mul ⟨0, 1, 0⟩ d1) (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv)))), _, hlibraScaledC, (mv2_ef3_add_canon _ _), rfl, rfl⟩
    apply rt_smallInt 9 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 24 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 25 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 26 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 27 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 28 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 witVal), 0, _, fitsNum_small 0 (by decide), (by rw [encodeEF3_24_size witVal]; decide), rfl, rfl⟩
    rw [mv3_w0_ba_extract_full _ 24 (encodeEF3_24_size witVal), decodeEF3_24_encodeEF3_24 _ hwitC]
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 29 (by decide))
    apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 30 (by decide)) hlk38 decode_mv3FnBody_38
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul libraScaled (EF3.add uv (EF3.add (EF3.mul ⟨0, 1, 0⟩ d1) (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv))))), witVal, _, (mv2_ef3_mul_canon _ _), hwitC, rfl, rfl⟩
    apply rt_toAlt hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 31 (by decide))
    apply rt_toAlt hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 32 (by decide))
    apply rt_toAlt hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 33 (by decide))
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 34 (by decide))
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 35 (by decide))
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 36 (by decide))
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 37 (by decide))
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 38 (by decide))
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c19 39 (by decide))
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c20 0 (by decide))
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c20 1 (by decide))
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c20 2 (by decide))
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c20 3 (by decide))
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c20 4 (by decide))
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c20 5 (by decide))
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c20 6 (by decide))
    apply rt_fromAlt hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c20 7 (by decide))
    apply rt_fromAlt hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c20 8 (by decide))
    apply rt_fromAlt hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c20 9 (by decide))
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hP4 hP5a) hP5b) hP6a) hP6b)

/-! ## Master Certificate: `cert_mv3_fn85_EVAL_W0` (exact cost `17905`) -/

/-- **Certified Shipped `mv3FnBody_85` (`EVAL_W0`, 810 ops, 4 loops, 0 branches):**
    On canonical inputs `[eta(24B), beta(24B), gamma(24B), rp(168B), r(168B), z(312B)]`,
    evaluates the exact `minivm-v3` WHIR `M_0 = 13` analytic weight (54 witness columns +
    `N_NEXT = 11` shifted columns) & block-spread Libra mask polynomial `evalMinivmV3W0Spec`
    in `F_{p³}` at exact VM cost `17905`! -/
theorem cert_mv3_fn85_EVAL_W0 :
    FnSpec mv3FnOps_85 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 17905 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (z r rp gm bt et : ByteArray) (rest : List ByteArray),
        z.size = 312 ∧ r.size = 168 ∧ rp.size = 168 ∧
        gm.size = 24 ∧ bt.size = 24 ∧ et.size = 24 ∧
        (∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < 7, (decodeEF3_24 (r.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < 7, (decodeEF3_24 (rp.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (decodeEF3_24 gm).canonical ∧ (decodeEF3_24 bt).canonical ∧ (decodeEF3_24 et).canonical ∧
        let res := evalMinivmV3W0Spec (decodeEF3List z 13) (decodeEF3List r 7) (decodeEF3List rp 7)
          (decodeEF3_24 gm) (decodeEF3_24 bt) (decodeEF3_24 et)
        sin = et :: bt :: gm :: rp :: r :: z :: rest ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, z, r, rp, gm, bt, et, rest,
     hzSz, hrSz, hrpSz, hgmSz, hbtSz, hetSz, hzC, hrC, hrpC, hgmC, hbtC, hetC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let getZ i := (decodeEF3List z 13).getD i EF3.zero
  let getR i := (decodeEF3List r 7).getD i EF3.zero
  let getRp i := (decodeEF3List rp 7).getD i EF3.zero
  let rs := [getZ 6, getZ 7, getZ 8, getZ 9, getZ 10, getZ 11]
  have hrsC : ∀ x ∈ rs, x.canonical := by
    intro x hx; simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only [getZ] <;> rw [mv3_w0_decodeEF3List_getD z 13 _ (by decide)] <;> exact hzC _ (by decide)
  have ⟨hwsLen, hwsBd, hwsMap⟩ := mv3_w0_expandEqSpec_eq6 rs rfl hrsC
  have hcanEq := mv3_w0_eq6_getD_canon rs hrsC
  have h12 := mv3Fn85_phases12 tx idx cfg fnOut hcfg htbl cs ctrl hact et bt gm rp r z rest altOut
    hzSz hrSz hrpSz hgmSz hbtSz hetSz hzC hrC hrpC hgmC hbtC hetC
  let gamma := decodeEF3_24 gm; let beta := decodeEF3_24 bt; let eta := decodeEF3_24 et
  let g1 := EF3.sq gamma; let g2 := EF3.sq g1; let g3 := EF3.sq g2; let g4 := EF3.sq g3; let g5 := EF3.sq g4
  let cG1 := colwStepEF3 EF3.one gamma (getZ 7)
  let cG2 := colwStepEF3 cG1 g1 (getZ 8)
  let cG3 := colwStepEF3 cG2 g2 (getZ 9)
  let cG4 := colwStepEF3 cG3 g3 (getZ 10)
  let colWLo32 := colwStepEF3 cG4 g4 (getZ 11)
  let b11Hi := colWBeta11CoreEF3 g1 (getZ 9) (getZ 10) (getZ 11) (getZ 12)
  let colWHi22 := EF3.mul (colwStepEF3 g5 gamma (getZ 8)) (EF3.add b11Hi.1 b11Hi.2)
  let hiTerm := EF3.mul (EF3.mul (EF3.mul colWHi22 (getZ 0)) (ef3EqBit (getR 6) (getZ 1))) (ef3EqBit (getR 0) (getZ 7))
  let loTerm := EF3.mul (EF3.mul (EF3.mul colWLo32 (EF3.oneMinus (getZ 0))) (ef3EqBit (getR 0) (getZ 1))) (ef3EqBit (getR 6) (getZ 12))
  let termA := EF3.mul (EF3.add hiTerm loTerm) (evalEqListEF3 [getR 1, getR 2, getR 3, getR 4, getR 5] [getZ 2, getZ 3, getZ 4, getZ 5, getZ 6])
  let b11Sh := colWBeta11CoreEF3 beta (getZ 7) (getZ 8) (getZ 9) (getZ 10)
  let colWSh := EF3.add b11Sh.1 b11Sh.2
  let shPre := EF3.mul (EF3.mul (EF3.mul (EF3.mul colWSh eta) (EF3.oneMinus (getZ 0))) (EF3.oneMinus (getZ 11))) (ef3EqBit (getRp 6) (getZ 12))
  let termB := EF3.mul shPre (evalEqListEF3 [getRp 0, getRp 1, getRp 2, getRp 3, getRp 4, getRp 5] [getZ 1, getZ 2, getZ 3, getZ 4, getZ 5, getZ 6])
  let witVal := EF3.add termA termB
  let ws := expandEqSpec rs; let eq6 := eqTensorEF3 rs
  let e j := eq6.getD (63 - j) EF3.zero
  let sumZc := EF3.oneMinus (EF3.add ([57, 58, 59, 60, 61, 62, 63].foldl (fun acc j => EF3.add acc (e j)) EF3.zero) (e 0))
  let eq0 := e 0
  let sumSh := (List.range 14).foldl (fun acc i => EF3.add acc (eq6.getD (63 - (i + 1)) EF3.zero)) EF3.zero
  let dotSh := (List.range 7).foldl (fun acc j => EF3.add acc (mv3W0DotShTerm (decodeEF3List rp 7) eq6 j)) EF3.zero
  let dotZc := (List.range 7).foldl (fun acc j => EF3.add acc (mv3W0DotZcTerm (decodeEF3List r 7) eq6 j)) EF3.zero
  have hfoldC : ∀ (l : List Nat) (f : Nat → EF3), (∀ x, (f x).canonical) →
      (l.foldl (fun a x => EF3.add a (f x)) EF3.zero).canonical := fun l f _ => by
    have hgen : ∀ (xs : List Nat) (acc : EF3), acc.canonical → (xs.foldl (fun a x => EF3.add a (f x)) acc).canonical := by
      intro xs; induction xs with
      | nil => intro acc ha; exact ha
      | cons x tl ih => intro acc _; exact ih _ (mv2_ef3_add_canon _ _)
    exact hgen l EF3.zero mv2_ef3_zero_canon
  have h3a := mv3Fn85_phase3a tx idx cfg fnOut hcfg htbl cs ctrl hact (encodeEF3_24 witVal) et bt gm rp r z rest altOut hzSz hzC
  have h3b1 := mv3Fn85_loop1_sumSh tx idx cfg fnOut hcfg htbl cs ctrl hact ws eq6
    (encodeEF3_24 witVal :: et :: bt :: gm :: rp :: r :: z :: rest) (encodeEF3_24 eq0 :: encodeEF3_24 sumZc :: altOut)
    hwsLen hwsBd hwsMap hcanEq
  have h3b2 := mv3Fn85_loop2_copy14 tx idx cfg fnOut hcfg cs ctrl hact ws (encodeEF3_24 witVal) et bt gm rp r z rest
    (encodeEF3_24 sumSh :: encodeEF3_24 eq0 :: encodeEF3_24 sumZc :: altOut) hwsLen
  have h3c1 := mv3Fn85_loop3_dotSh tx idx cfg fnOut hcfg htbl cs ctrl hact ws eq6 (encodeEF3_24 witVal) et bt gm rp r z rest
    (encodeEF3_24 sumSh :: encodeEF3_24 eq0 :: encodeEF3_24 sumZc :: altOut) hwsLen hwsBd hwsMap hrpSz hrpC
  have h3c2 := mv3Fn85_loop4_dotZc tx idx cfg fnOut hcfg htbl cs ctrl hact ws eq6 (encodeEF3_24 witVal) et bt gm rp r z
    (encodeEF3_24 dotSh) (encodeEF3_24 sumSh) (encodeEF3_24 eq0) (encodeEF3_24 sumZc) rest altOut
    hwsLen hwsBd hwsMap hcanEq hrSz hrC
  have h456 := mv3Fn85_phases456 tx idx cfg fnOut hcfg htbl cs ctrl hact sumZc eq0 sumSh dotSh dotZc witVal
    (mv2_ef3_sub_canon _ _) (hcanEq 63) (hfoldC _ _ (fun _ => hcanEq _)) (hfoldC _ _ (fun _ => mv2_ef3_mul_canon _ _))
    (hfoldC _ _ (fun _ => mv2_ef3_mul_canon _ _)) (mv2_ef3_add_canon _ _)
    et bt gm rp r z rest altOut hzSz hetSz hzC hetC
  rw [mv3FnOps_85_size]
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h12 h3a) h3b1) h3b2) h3c1) h3c2) h456)

end CashVM.MiniVmV3Cert
