import CashVM.WhirM2Blake3V2CertRoleHeadPart1

/-!
# CashVM.WhirM2Blake3V2CertRoleHead

Part 2 & top-level 100% separate-specification Lean 4 CashVM bytecode certification of
shipped **`m2v2FnBody_89`** (`id = 0x35`, `ROLE_HEAD`, Input 0 `HEAD+FP1`,
678 ops, 2 loops, 0 ifs) from `whir-m2-blake3-v2/code/blob1.hex`:

- `fn89_phase6` (`ip = 242..331`): `colBytes` + `g0Eval` observation, IN 2 `aux96` read,
  dual `EQ_POLY_LOOP` (`n = 11`) + zerocheck terminal binding `eqZc*airV + eqLf*leafV*betZc + g0Eval == cl9`.
- `fn89_phase7` (`ip = 331..404`): `gammaCol`, `eta`, `BATCH_EVAL_24` (64 EF3s),
  `eta`-Horner combination, WHIR Round-0 `SC_DEG2_WRAP` (`6` rounds, 26-bit fold PoW).
- `fn89_phase8` (`ip = 404..464`): `rt1`, `oodZ`, `oodY`, 28-bit PoW (`CHK_POW 16`),
  `PARSE_T0_QLIST` + `SQZ_Q_VERIFY(19, 2^23)`, `gamma1`.
- `fn89_phase9` (`ip = 464..517`): Round-1 claim combination with `oodY*gamma1`, `sumSA` (IN 4),
  `sumSB` (IN 5), WHIR Round-1 `SC_DEG2_WRAP` (`4` rounds, 26-bit fold PoW).
- `fn89_phase10` (`ip = 517..569`): `fpLo` read (IN 2) + `fpLo ++ fpHi` observation,
  WHIR Final `SC_DEG2_WRAP` (`8` rounds), exact `proofHead` exhaustion check,
  27-bit PoW (`CHK_POW 32`), `PARSE_T1_QLIST` + `SQZ_Q_VERIFY(14, 2^23)`.
- `fn89_phase11` (`ip = 569..678`): `aux24Mask` (IN 1), `EQ_POW_LOOP` (`12` rounds),
  `sumWA` (IN 4), `sumWB` (IN 6), `EVAL_MLE_64` on `fpHi`, final WHIR equation
  `wTotal * fFin == cl2_3`, full stack drain (`DEPTH == 0`), and `push 1`!
- **`cert_m2v2_fn89_ROLE_HEAD`**: end-to-end pure-kernel certification from `ip = 0` to `ip = 678`
  implying BOTH `M2V2RoleHeadValid` AND `WhirM2V2RoleHeadValid`!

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

/-! ## Local Helpers -/

private theorem rh89_ef3_add_canon (a b : EF3) : (EF3.add a b).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem rh89_ef3_mul_canon (a b : EF3) : (EF3.mul a b).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem rh89_evalEqList_canon (xs ys : List EF3) : (m2v2EvalEqList xs ys).canonical := by
  unfold m2v2EvalEqList
  have hgo : ∀ (l : List (EF3 × EF3)) (acc : EF3), acc.canonical →
      (l.foldl (fun a p => EF3.mul a (EF3.eqFactor p.1 p.2)) acc).canonical := by
    intro l
    induction l with
    | nil => intro acc ha; exact ha
    | cons p tl ih => intro acc _; exact ih _ (rh89_ef3_mul_canon _ _)
  exact hgo (xs.zip ys) EF3.one ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

private theorem rh89_hornerEF3_canon (alpha : EF3) : ∀ (cs : List EF3), (hornerEF3 alpha cs).canonical
  | [] => by unfold hornerEF3 EF3.zero; exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  | _ :: _ => rh89_ef3_add_canon _ _

private theorem rh89_eqPow_canon (x : EF3) (zs : List EF3) : (m2v2EqPowSpec x zs).canonical := by
  have hgo : ∀ (l : List EF3) (acc cur : EF3), acc.canonical → (m2v2EqPowAcc acc cur l).canonical := by
    intro l
    induction l with
    | nil => intro acc _ ha; exact ha
    | cons _ tl ih => intro acc cur _; exact ih _ _ (rh89_ef3_mul_canon _ _)
  exact hgo zs EF3.one x ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

private theorem rh89_pack17_unpk (e : EF3) (he : e.canonical) :
    ∃ x0 x1 x2 : Nat,
      x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
      pack17 e = Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) ∧
      Int.ofNat x0 % P = e.c0 ∧ Int.ofNat x1 % P = e.c1 ∧ Int.ofNat x2 % P = e.c2 := by
  have hPlt : PNat < 128 * 256 ^ 16 := by decide
  have h0 := fpCanon_toNat_lt he.1
  have h1 := fpCanon_toNat_lt he.2.1
  have h2 := fpCanon_toNat_lt he.2.2
  have hEq0 : Int.ofNat e.c0.toNat = e.c0 := Int.toNat_of_nonneg he.1.1
  have hEq1 : Int.ofNat e.c1.toNat = e.c1 := Int.toNat_of_nonneg he.2.1.1
  have hEq2 : Int.ofNat e.c2.toNat = e.c2 := Int.toNat_of_nonneg he.2.2.1
  refine ⟨e.c0.toNat, e.c1.toNat, e.c2.toNat, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
    unfold pack17
    rw [hB1, hB2, ← hEq0, ← hEq1, ← hEq2]
    have hn : e.c0.toNat + e.c1.toNat * 256 ^ 17 + e.c2.toNat * (256 ^ 17 * 256 ^ 17) =
        e.c0.toNat + 256 ^ 17 * (e.c1.toNat + 256 ^ 17 * e.c2.toNat) := by
      rw [Nat.mul_add, Nat.mul_comm (256 ^ 17) e.c1.toNat,
          Nat.mul_comm e.c2.toNat (256 ^ 17 * 256 ^ 17), Nat.mul_assoc]; omega
    simpa only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.toNat_natCast] using congrArg Int.ofNat hn
  · rw [hEq0, Int.emod_eq_of_lt he.1.1 he.1.2]
  · rw [hEq1, Int.emod_eq_of_lt he.2.1.1 he.2.1.2]
  · rw [hEq2, Int.emod_eq_of_lt he.2.2.1 he.2.2.2]

private theorem rh89_enc_small6 : encodeScriptNum (Int.ofNat 6) = ByteArray.mk #[6] :=
  encodeScriptNum_of_pos_bytes 6 [6] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rh89_enc_small7 : encodeScriptNum (Int.ofNat 7) = ByteArray.mk #[7] :=
  encodeScriptNum_of_pos_bytes 7 [7] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rh89_enc_small9 : encodeScriptNum (Int.ofNat 9) = ByteArray.mk #[9] :=
  encodeScriptNum_of_pos_bytes 9 [9] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rh89_sqzEfVec_size : ∀ (ks : List Nat) (st acc : ByteArray),
    (m2v2SqzEfVec ks st acc).2.1.2.size = acc.size + 24 * ks.length
  | [], _, acc => by simp [m2v2SqzEfVec]
  | k :: ks', st, acc => by
    simp only [m2v2SqzEfVec, List.length_cons]
    rw [rh89_sqzEfVec_size ks', rh89_ba_size_append, rh89_encodeEF3_24_size]; omega

private theorem rh89_sqzEfVec_st_size : ∀ (ks : List Nat) (st acc : ByteArray),
    1 ≤ ks.length → (m2v2SqzEfVec ks st acc).2.1.1.size = 32
  | [], _, _, h => by simp at h
  | [k], st, acc, _ => by simp only [m2v2SqzEfVec]; exact rh89_sqzEfIter_st_size k st
  | k :: k2 :: ks', st, acc, _ => by
    simp only [m2v2SqzEfVec]
    exact rh89_sqzEfVec_st_size (k2 :: ks') _ _ (by simp)

private theorem rh89_sqzEfVec_canon : ∀ (ks : List Nat) (st acc : ByteArray) (n0 : Nat),
    acc.size = 24 * n0 →
    (∀ i < n0, (decodeEF3_24 (acc.extract (24 * i) (24 * (i + 1)))).canonical) →
    (m2v2SqzEfVec ks st acc).1 →
    ∀ i < n0 + ks.length,
      (decodeEF3_24 ((m2v2SqzEfVec ks st acc).2.1.2.extract (24 * i) (24 * (i + 1)))).canonical
  | [], _, acc, n0, _, hAcc, _, i, hi => by
    simp only [List.length_nil, Nat.add_zero, m2v2SqzEfVec] at hi ⊢; exact hAcc i hi
  | k :: ks', st, acc, n0, hAccSz, hAcc, hOk, i, hi => by
    simp only [m2v2SqzEfVec, List.length_cons] at hOk hi ⊢
    rcases hOk with ⟨hSqz, _, hRest⟩
    let r := (sqzEfIter k st).2
    have hRCan : r.canonical := rh89_sqzEfIter_canon k st hSqz
    have hAcc1Sz : (acc ++ encodeEF3_24 r).size = 24 * (n0 + 1) := by
      rw [rh89_ba_size_append, hAccSz, rh89_encodeEF3_24_size]; omega
    have hAcc1Can : ∀ j < n0 + 1,
        (decodeEF3_24 ((acc ++ encodeEF3_24 r).extract (24 * j) (24 * (j + 1)))).canonical := by
      intro j hj
      by_cases hlt : j < n0
      · have hex : (acc ++ encodeEF3_24 r).extract (24 * j) (24 * (j + 1)) =
            acc.extract (24 * j) (24 * (j + 1)) := by
          have h := ba_extract_extract (acc ++ encodeEF3_24 r) 0 acc.size (24 * j) (24 * (j + 1) - 24 * j)
            (Nat.zero_le _) (by omega)
          rw [rh89_ba_extract_left] at h
          rw [Nat.zero_add, show 24 * j + (24 * (j + 1) - 24 * j) = 24 * (j + 1) by omega] at h
          exact h.symm
        rw [hex]; exact hAcc j hlt
      · have hjEq : j = n0 := by omega
        rw [hjEq]
        have hex : (acc ++ encodeEF3_24 r).extract (24 * n0) (24 * (n0 + 1)) = encodeEF3_24 r := by
          have h := rh89_ba_extract_right acc (encodeEF3_24 r)
          rw [hAccSz, hAcc1Sz] at h
          exact h
        rw [hex, decodeEF3_24_encodeEF3_24 r hRCan]; exact hRCan
    have hFinal := rh89_sqzEfVec_canon ks' (sqzEfIter k st).1 (acc ++ encodeEF3_24 r) (n0 + 1)
      hAcc1Sz hAcc1Can hRest i (by omega)
    exact hFinal

/-! ## Section 1: Phase 6 (`ip = 242..331`) — Zerocheck Terminal Equation -/

theorem fn89_phase6 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (inp2 : TxInput) (chals9 st9 colBytes g0Eval tailAfterG0 g0 betZc24 rZc264 gkrBat rLeaf11 shared fpHi : ByteArray)
    (cl9 : EF3) (alt : List ByteArray)
    (hIn2 : tx.inputs[2]? = some inp2)
    (hIn2Sz : 5529 ≤ inp2.unlockingBytecode.size ∧ inp2.unlockingBytecode.size ≤ 10000)
    (hIn2Pref : inp2.unlockingBytecode.extract 5431 5433 = ByteArray.mk #[0x4c, 0x60])
    (hSt9Sz : st9.size = 32) (hColSz : colBytes.size = 1536) (hG0ESz : g0Eval.size = 24)
    (hRzcSz : rZc264.size = 264) (hRLfSz : rLeaf11.size = 264) (hCh9Sz : chals9.size = 264)
    (hBet24Sz : betZc24.size = 24) (hBet24Can : (decodeEF3_24 betZc24).canonical)
    (hRzcCan : ∀ i < 11, (decodeEF3_24 (rZc264.extract (24 * i) (24 * (i + 1)))).canonical)
    (hRLfCan : ∀ i < 11, (decodeEF3_24 (rLeaf11.extract (24 * i) (24 * (i + 1)))).canonical)
    (hCh9Can : ∀ i < 11, (decodeEF3_24 (chals9.extract (24 * i) (24 * (i + 1)))).canonical)
    (hAirCan : (decodeEF3_24 ((inp2.unlockingBytecode.extract 5433 5529).extract 0 24)).canonical)
    (hLeafCan : (decodeEF3_24 ((inp2.unlockingBytecode.extract 5433 5529).extract 24 48)).canonical)
    (hG0ECan : (decodeEF3_24 g0Eval).canonical) (hCl9Can : cl9.canonical)
    (hZcEq :
      let aux96 := inp2.unlockingBytecode.extract 5433 5529
      let airV := decodeEF3_24 (aux96.extract 0 24)
      let leafV := decodeEF3_24 (aux96.extract 24 48)
      let eqZc := m2v2EvalEqList (decodeEF3List rZc264 11) (decodeEF3List chals9 11)
      let eqLf := m2v2EvalEqList (decodeEF3List rLeaf11 11) (decodeEF3List chals9 11)
      EF3.add (EF3.add (EF3.mul eqZc airV) (EF3.mul (EF3.mul eqLf leafV) (decodeEF3_24 betZc24))) (decodeEF3_24 g0Eval) = cl9) :
    let aux96 := inp2.unlockingBytecode.extract 5433 5529
    let stObs := obsSpec (obsSpec st9 colBytes) g0Eval
    RunsTo 4086
      { ops := m2v2FnOps_89, ip := 242, codeSep := cs,
        stack := [chals9, encodeScriptNum cl9.c2, encodeScriptNum cl9.c1, encodeScriptNum cl9.c0,
                  st9, colBytes ++ (g0Eval ++ tailAfterG0), g0, betZc24, rZc264, gkrBat, rLeaf11, shared, fpHi],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 331, codeSep := cs,
        stack := [aux96.extract 72 96, aux96.extract 48 72, stObs, tailAfterG0, g0Eval, colBytes, g0, gkrBat, shared, fpHi],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro aux96 stObs
  have hlk09 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_55
  have hlk9B := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_7
  have hlk1E := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_71
  have hlk06 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_52
  have hlk16 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_61
  have hlk11 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_56
  have hlk96 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_2
  have hlk12 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_57
  have hlkAB := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_23
  have hlk17 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_62
  have hAuxSz : aux96.size = 96 := by dsimp only [aux96]; rw [ba_size_extract _ 5433 5529 (by decide)]; omega
  have hS1 : (aux96.extract 24 aux96.size).size = 72 := by rw [ba_size_extract _ 24 _ (by omega), hAuxSz]; decide
  have hE1 : (aux96.extract 24 aux96.size).extract 0 24 = aux96.extract 24 48 := by
    have := ba_extract_extract aux96 24 aux96.size 0 24 (by omega) (by omega)
    simpa only [Nat.add_zero] using this
  have hR1 : (aux96.extract 24 aux96.size).extract 24 (aux96.extract 24 aux96.size).size = aux96.extract 48 96 := by
    rw [hS1]; have := ba_extract_extract aux96 24 aux96.size 24 48 (by omega) (by omega); simpa only [hAuxSz] using this
  have hS2 : (aux96.extract 48 96).size = 48 := by rw [ba_size_extract _ 48 96 (by decide), hAuxSz]; decide
  have hE2 : (aux96.extract 48 96).extract 0 24 = aux96.extract 48 72 := by
    have := ba_extract_extract aux96 48 96 0 24 (by omega) (by omega); simpa only [Nat.add_zero] using this
  have hR2 : (aux96.extract 48 96).extract 24 (aux96.extract 48 96).size = aux96.extract 72 96 := by
    rw [hS2]; exact ba_extract_extract aux96 48 96 24 24 (by omega) (by omega)
  have hAirSz : (aux96.extract 0 24).size = 24 := by rw [ba_size_extract _ 0 24 (by decide), hAuxSz]; decide
  have hLeafSz : (aux96.extract 24 48).size = 24 := by rw [ba_size_extract _ 24 48 (by decide), hAuxSz]; decide
  have hObs1Sz : (obsSpec st9 colBytes).size = 32 := by unfold obsSpec; exact sha256_size _
  let eqZc := m2v2EvalEqList (decodeEF3List rZc264 11) (decodeEF3List chals9 11)
  let eqLf := m2v2EvalEqList (decodeEF3List rLeaf11 11) (decodeEF3List chals9 11)
  have hEqZcC : eqZc.canonical := rh89_evalEqList_canon _ _
  have hEqLfC : eqLf.canonical := rh89_evalEqList_canon _ _
  rcases rh89_pack17_unpk eqZc hEqZcC with ⟨x0, x1, x2, hx0, hx1, hx2, hpk1, hm0, hm1, hm2⟩
  rcases rh89_pack17_unpk eqLf hEqLfC with ⟨y0, y1, y2, hy0, hy1, hy2, hpk2, hn0, hn1, hn2⟩
  let airV := decodeEF3_24 (aux96.extract 0 24)
  let leafV := decodeEF3_24 (aux96.extract 24 48)
  let t1 := EF3.mul eqZc airV
  let t2 := EF3.mul (EF3.mul eqLf leafV) (decodeEF3_24 betZc24)
  let lhs := EF3.add (EF3.add t1 t2) (decodeEF3_24 g0Eval)
  have hLhsEq : encodeEF3_24 lhs = encodeEF3_24 cl9 := congrArg encodeEF3_24 hZcEq
  apply rt_cast_cost (c1 :=
    1+(1+(1+(1+(1+(1+(1+(1+(1+((1+6)+
    (1+(1+(1+(1+(1+(1+(1+((1+6)+
    (1+((1+13)+
    (1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+(5+163*11))+
    (1+((1+19)+
    (1+(1+(1+(1+(1+(1+((1+24)+
    (1+((1+52)+
    (1+(1+(1+(1+(1+((1+(5+163*11))+
    (1+((1+19)+
    (1+(1+(1+(1+(1+(1+((1+24)+
    (1+((1+52)+
    (1+(1+(1+((1+24)+
    (1+((1+52)+
    (1+((1+10)+
    (1+(1+(1+((1+16)+
    (1+(1+(1+((1+44)+
    (1+((1+20)+
    (1+(1+(1+(1+(1+(1+(1+((1+20)+
    (1+(1+(1+0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  -- 242..251: 5 ROLL 1536 SPLIT 6 ROLL 2 PICK 9 INVOKE (OBS colBytes)
  apply rt_smallInt 5 hact (ip89 242 (by decide)) (by rw [fn89_op_c6 2 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 243 (by decide)) (by rw [fn89_op_c6 3 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
  apply rt_push (.direct 2) _ hcfg hact (ip89 244 (by decide)) (by rw [fn89_op_c6 4 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_1536]
  apply rt_split hcfg hact (ip89 245 (by decide)) (by rw [fn89_op_c6 5 (by decide)]; rfl) (fitsNum_small 1536 (by decide)) (by rw [rh89_ba_size_append, hColSz]; omega)
  rw [show (colBytes ++ (g0Eval ++ tailAfterG0)).extract 0 1536 = colBytes by rw [← hColSz]; exact rh89_ba_extract_left colBytes _,
      show (colBytes ++ (g0Eval ++ tailAfterG0)).extract 1536 (colBytes ++ (g0Eval ++ tailAfterG0)).size = g0Eval ++ tailAfterG0 by rw [← hColSz]; exact rh89_ba_extract_right colBytes _]
  apply rt_smallInt 6 hact (ip89 246 (by decide)) (by rw [fn89_op_c6 6 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 247 (by decide)) (by rw [fn89_op_c6 7 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
  apply rt_smallInt 2 hact (ip89 248 (by decide)) (by rw [fn89_op_c6 8 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 249 (by decide)) (by rw [fn89_op_c6 9 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
  apply rt_smallInt 9 hact (ip89 250 (by decide)) (by rw [fn89_op_c6 10 (by decide)]; rfl); rw [rh89_enc_small9]
  apply rt_invoke cert_m2v2_fn55_OBS hact (ip89 251 (by decide)) (by rw [fn89_op_c6 11 (by decide)]; rfl) hlk09 decode_m2v2FnBody_55
    ⟨hcfg, rfl, rfl, rfl, colBytes, st9, _, by omega, rfl, rfl⟩
  -- 252..261: SWAP 24 SPLIT ROT 2 PICK 9 INVOKE (OBS g0Eval) 0x9b INVOKE (READ_IN2_AUX96)
  apply rt_swap hact (ip89 252 (by decide)) (by rw [fn89_op_c6 12 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip89 253 (by decide)) (by rw [fn89_op_c6 13 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_24]
  apply rt_split hcfg hact (ip89 254 (by decide)) (by rw [fn89_op_c6 14 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by rw [rh89_ba_size_append, hG0ESz]; omega)
  rw [show (g0Eval ++ tailAfterG0).extract 0 24 = g0Eval by rw [← hG0ESz]; exact rh89_ba_extract_left g0Eval _,
      show (g0Eval ++ tailAfterG0).extract 24 (g0Eval ++ tailAfterG0).size = tailAfterG0 by rw [← hG0ESz]; exact rh89_ba_extract_right g0Eval _]
  apply rt_rot hact (ip89 255 (by decide)) (by rw [fn89_op_c6 15 (by decide)]; rfl)
  apply rt_smallInt 2 hact (ip89 256 (by decide)) (by rw [fn89_op_c6 16 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 257 (by decide)) (by rw [fn89_op_c6 17 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
  apply rt_smallInt 9 hact (ip89 258 (by decide)) (by rw [fn89_op_c6 18 (by decide)]; rfl); rw [rh89_enc_small9]
  apply rt_invoke cert_m2v2_fn55_OBS hact (ip89 259 (by decide)) (by rw [fn89_op_c6 19 (by decide)]; rfl) hlk09 decode_m2v2FnBody_55
    ⟨hcfg, rfl, rfl, rfl, g0Eval, obsSpec st9 colBytes, _, by omega, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (ip89 260 (by decide)) (by rw [fn89_op_c6 20 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn7_READ_IN2_AUX96 hact (ip89 261 (by decide)) (by rw [fn89_op_c6 21 (by decide)]; rfl) hlk9B decode_m2v2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, inp2, _, hIn2, hIn2Sz.1, hIn2Sz.2, hIn2Pref, rfl, rfl⟩
  -- 262..275: 24 SPLIT 24 SPLIT 24 SPLIT 14 ROLL 9 PICK 0x1e INVOKE 6 INVOKE
  apply rt_push (.direct 1) _ hcfg hact (ip89 262 (by decide)) (by rw [fn89_op_c6 22 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_24]
  apply rt_split hcfg hact (ip89 263 (by decide)) (by rw [fn89_op_c6 23 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by rw [hAuxSz]; decide)
  apply rt_push (.direct 1) _ hcfg hact (ip89 264 (by decide)) (by rw [fn89_op_c6 24 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_24]
  apply rt_split hcfg hact (ip89 265 (by decide)) (by rw [fn89_op_c6 25 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by rw [hS1]; decide)
  rw [hE1, hR1]
  apply rt_push (.direct 1) _ hcfg hact (ip89 266 (by decide)) (by rw [fn89_op_c6 26 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_24]
  apply rt_split hcfg hact (ip89 267 (by decide)) (by rw [fn89_op_c6 27 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by rw [hS2]; decide)
  rw [hE2, hR2]
  apply rt_smallInt 14 hact (ip89 268 (by decide)) (by rw [fn89_op_c6 28 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 269 (by decide)) (by rw [fn89_op_c6 29 (by decide)]; rfl) (fitsNum_small 14 (by decide)) rfl
  apply rt_smallInt 9 hact (ip89 270 (by decide)) (by rw [fn89_op_c6 30 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 271 (by decide)) (by rw [fn89_op_c6 31 (by decide)]; rfl) (fitsNum_small 9 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 272 (by decide)) (by rw [fn89_op_c6 32 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn71_EQ_POLY_LOOP hact (ip89 273 (by decide)) (by rw [fn89_op_c6 33 (by decide)]; rfl) hlk1E decode_m2v2FnBody_71
    ⟨hcfg, htbl, rfl, rfl, 11, rZc264, chals9, _, by decide, by decide, hRzcSz, hCh9Sz, hRzcCan, hCh9Can, rfl, rfl, rfl⟩
  apply rt_smallInt 6 hact (ip89 274 (by decide)) (by rw [fn89_op_c6 34 (by decide)]; rfl); rw [rh89_enc_small6]
  apply rt_invoke cert_m2v2_fn52_UNPK_SK hact (ip89 275 (by decide)) (by rw [fn89_op_c6 35 (by decide)]; rfl) hlk06 decode_m2v2FnBody_52
    ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, _, hx0, hx1, hx2, by rw [← hpk1], rfl⟩
  rw [hm0, hm1, hm2]
  -- 276..284: ROT ROT ROT 6 ROLL 0x16 INVOKE (airV) 0x11 INVOKE (MULE)
  apply rt_rot hact (ip89 276 (by decide)) (by rw [fn89_op_c6 36 (by decide)]; rfl)
  apply rt_rot hact (ip89 277 (by decide)) (by rw [fn89_op_c6 37 (by decide)]; rfl)
  apply rt_rot hact (ip89 278 (by decide)) (by rw [fn89_op_c6 38 (by decide)]; rfl)
  apply rt_smallInt 6 hact (ip89 279 (by decide)) (by rw [fn89_op_c6 39 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 280 (by decide)) (by rw [fn89_op_c7 0 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 281 (by decide)) (by rw [fn89_op_c7 1 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn61_UNP_EF hact (ip89 282 (by decide)) (by rw [fn89_op_c7 2 (by decide)]; rfl) hlk16 decode_m2v2FnBody_61
    ⟨hcfg, rfl, rfl, rfl, aux96.extract 0 24, _, hAirSz, hAirCan, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (ip89 283 (by decide)) (by rw [fn89_op_c7 3 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn56_MULE hact (ip89 284 (by decide)) (by rw [fn89_op_c7 4 (by decide)]; rfl) hlk11 decode_m2v2FnBody_56
    ⟨hcfg, htbl, rfl, rfl, rfl, eqZc, airV, _, hEqZcC, hAirCan, rfl, rfl⟩
  -- 285..292: 17 ROLL 11 ROLL 0x1e INVOKE (eqLf) 6 INVOKE (UNPK_SK)
  apply rt_push (.direct 1) _ hcfg hact (ip89 285 (by decide)) (by rw [fn89_op_c7 5 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_17]
  apply rt_roll hcfg hact (ip89 286 (by decide)) (by rw [fn89_op_c7 6 (by decide)]; rfl) (fitsNum_small 17 (by decide)) rfl
  apply rt_smallInt 11 hact (ip89 287 (by decide)) (by rw [fn89_op_c7 7 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 288 (by decide)) (by rw [fn89_op_c7 8 (by decide)]; rfl) (fitsNum_small 11 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 289 (by decide)) (by rw [fn89_op_c7 9 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn71_EQ_POLY_LOOP hact (ip89 290 (by decide)) (by rw [fn89_op_c7 10 (by decide)]; rfl) hlk1E decode_m2v2FnBody_71
    ⟨hcfg, htbl, rfl, rfl, 11, rLeaf11, chals9, _, by decide, by decide, hRLfSz, hCh9Sz, hRLfCan, hCh9Can, rfl, rfl, rfl⟩
  apply rt_smallInt 6 hact (ip89 291 (by decide)) (by rw [fn89_op_c7 11 (by decide)]; rfl); rw [rh89_enc_small6]
  apply rt_invoke cert_m2v2_fn52_UNPK_SK hact (ip89 292 (by decide)) (by rw [fn89_op_c7 12 (by decide)]; rfl) hlk06 decode_m2v2FnBody_52
    ⟨hcfg, rfl, rfl, rfl, y0, y1, y2, _, hy0, hy1, hy2, by rw [← hpk2], rfl⟩
  rw [hn0, hn1, hn2]
  -- 293..307: ROT ROT ROT 8 ROLL 0x16 (leafV) 0x11 (MULE) 16 ROLL 0x16 (betZc) 0x11 (MULE)
  apply rt_rot hact (ip89 293 (by decide)) (by rw [fn89_op_c7 13 (by decide)]; rfl)
  apply rt_rot hact (ip89 294 (by decide)) (by rw [fn89_op_c7 14 (by decide)]; rfl)
  apply rt_rot hact (ip89 295 (by decide)) (by rw [fn89_op_c7 15 (by decide)]; rfl)
  apply rt_smallInt 8 hact (ip89 296 (by decide)) (by rw [fn89_op_c7 16 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 297 (by decide)) (by rw [fn89_op_c7 17 (by decide)]; rfl) (fitsNum_small 8 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 298 (by decide)) (by rw [fn89_op_c7 18 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn61_UNP_EF hact (ip89 299 (by decide)) (by rw [fn89_op_c7 19 (by decide)]; rfl) hlk16 decode_m2v2FnBody_61
    ⟨hcfg, rfl, rfl, rfl, aux96.extract 24 48, _, hLeafSz, hLeafCan, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (ip89 300 (by decide)) (by rw [fn89_op_c7 20 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn56_MULE hact (ip89 301 (by decide)) (by rw [fn89_op_c7 21 (by decide)]; rfl) hlk11 decode_m2v2FnBody_56
    ⟨hcfg, htbl, rfl, rfl, rfl, eqLf, leafV, _, hEqLfC, hLeafCan, rfl, rfl⟩
  apply rt_smallInt 16 hact (ip89 302 (by decide)) (by rw [fn89_op_c7 22 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 303 (by decide)) (by rw [fn89_op_c7 23 (by decide)]; rfl) (fitsNum_small 16 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 304 (by decide)) (by rw [fn89_op_c7 24 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn61_UNP_EF hact (ip89 305 (by decide)) (by rw [fn89_op_c7 25 (by decide)]; rfl) hlk16 decode_m2v2FnBody_61
    ⟨hcfg, rfl, rfl, rfl, betZc24, _, hBet24Sz, hBet24Can, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (ip89 306 (by decide)) (by rw [fn89_op_c7 26 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn56_MULE hact (ip89 307 (by decide)) (by rw [fn89_op_c7 27 (by decide)]; rfl) hlk11 decode_m2v2FnBody_56
    ⟨hcfg, htbl, rfl, rfl, rfl, EF3.mul eqLf leafV, decodeEF3_24 betZc24, _, rh89_ef3_mul_canon _ _, hBet24Can, rfl, rfl⟩
  -- 308..330: 0x96 (ROLL5_5X) 5 ROLL 0x12 (ADDE) 7 PICK 0xab (UNP_ADDE g0Eval) 0x17 (PK_EF) 9 ROLL 9 ROLL 9 ROLL 0x17 (PK_EF) SWAP SWAP EQUALVERIFY
  apply rt_push (.direct 1) _ hcfg hact (ip89 308 (by decide)) (by rw [fn89_op_c7 28 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn2_ROLL5_5X hact (ip89 309 (by decide)) (by rw [fn89_op_c7 29 (by decide)]; rfl) hlk96 decode_m2v2FnBody_2
    ⟨hcfg, rfl, rfl, rfl, _, _, _, _, _, _, _, rfl, rfl⟩
  apply rt_smallInt 5 hact (ip89 310 (by decide)) (by rw [fn89_op_c7 30 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 311 (by decide)) (by rw [fn89_op_c7 31 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 312 (by decide)) (by rw [fn89_op_c7 32 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn57_ADDE hact (ip89 313 (by decide)) (by rw [fn89_op_c7 33 (by decide)]; rfl) hlk12 decode_m2v2FnBody_57
    ⟨hcfg, rfl, rfl, rfl, t1, t2, _, rh89_ef3_mul_canon _ _, rh89_ef3_mul_canon _ _, rfl, rfl⟩
  apply rt_smallInt 7 hact (ip89 314 (by decide)) (by rw [fn89_op_c7 34 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 315 (by decide)) (by rw [fn89_op_c7 35 (by decide)]; rfl) (fitsNum_small 7 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 316 (by decide)) (by rw [fn89_op_c7 36 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn23_UNP_ADDE hact (ip89 317 (by decide)) (by rw [fn89_op_c7 37 (by decide)]; rfl) hlkAB decode_m2v2FnBody_23
    ⟨hcfg, htbl, rfl, rfl, rfl, g0Eval, EF3.add t1 t2, _, hG0ESz, hG0ECan, rh89_ef3_add_canon _ _, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (ip89 318 (by decide)) (by rw [fn89_op_c7 38 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn62_PK_EF hact (ip89 319 (by decide)) (by rw [fn89_op_c7 39 (by decide)]; rfl) hlk17 decode_m2v2FnBody_62
    ⟨hcfg, rfl, rfl, rfl, lhs, _, rh89_ef3_add_canon _ _, rfl, rfl⟩
  apply rt_smallInt 9 hact (ip89 320 (by decide)) (by rw [fn89_op_c8 0 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 321 (by decide)) (by rw [fn89_op_c8 1 (by decide)]; rfl) (fitsNum_small 9 (by decide)) rfl
  apply rt_smallInt 9 hact (ip89 322 (by decide)) (by rw [fn89_op_c8 2 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 323 (by decide)) (by rw [fn89_op_c8 3 (by decide)]; rfl) (fitsNum_small 9 (by decide)) rfl
  apply rt_smallInt 9 hact (ip89 324 (by decide)) (by rw [fn89_op_c8 4 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 325 (by decide)) (by rw [fn89_op_c8 5 (by decide)]; rfl) (fitsNum_small 9 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 326 (by decide)) (by rw [fn89_op_c8 6 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn62_PK_EF hact (ip89 327 (by decide)) (by rw [fn89_op_c8 7 (by decide)]; rfl) hlk17 decode_m2v2FnBody_62
    ⟨hcfg, rfl, rfl, rfl, cl9, _, hCl9Can, rfl, rfl⟩
  apply rt_swap hact (ip89 328 (by decide)) (by rw [fn89_op_c8 8 (by decide)]; rfl)
  apply rt_swap hact (ip89 329 (by decide)) (by rw [fn89_op_c8 9 (by decide)]; rfl)
  apply rt_eqVerify hact (ip89 330 (by decide)) (by rw [fn89_op_c8 10 (by decide)]; rfl) hLhsEq
  exact runsTo_refl _

/-! ## Section 2: Phase 7 (`ip = 331..404`) — WHIR Round 0 (`BATCH_EVAL_24` + `SC_DEG2_WRAP`) -/

private theorem rh89_cost_ph7 (kGamCol kEta c0 : Nat) :
    1+(1+((1+(4+(1+39*(kGamCol+1))+20))+
    (1+(1+(1+(1+(1+(1+((1+5)+
    (1+(1+(1+((1+(4+(1+39*(kEta+1))+20))+
    (1+(1+(1+(1+(1+(1+((1+5)+
    (1+(1+(1+(1+(1+(1+((1+16)+
    (1+((1+43)+
    (1+((1+(59+343*16))+
    (1+(1+(1+((1+24)+
    (1+((1+77)+
    (1+(1+(1+((1+44)+
    (1+((1+77)+
    (1+(1+(1+((1+44)+
    (1+((1+77)+
    (1+(1+(1+((1+44)+
    (1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+(50+c0))+
    (1+(1+(1+(1+(1+(1+(1+0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) =
    6176 + 39 * (kGamCol + 1) + 39 * (kEta + 1) + c0 := by
  simp only [Nat.add_zero, Nat.add_assoc]; omega

private theorem rh89_cost_ph8 (kOodZ kGam1 m0 : Nat) :
    1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+5)+
    (1+(1+(1+(1+(1+((1+6)+
    (1+((1+(4+(1+39*(kOodZ+1))+20))+
    (1+(1+(1+(1+((1+5)+
    (1+(1+(1+(1+(1+(1+(1+(1+((1+6)+
    (1+(1+(1+(1+(1+(1+(1+((1+16)+
    (1+(1+(1+(1+(1+((1+42)+
    (1+(1+((1+(53+15*m0+22*3+62*(19+1)))+
    (1+((1+(4+(1+39*(kGam1+1))+20))+
    (1+(1+(1+(1+(1+(1+((1+5)+
    (1+0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) =
    1554 + 39 * (kOodZ + 1) + 39 * (kGam1 + 1) + 15 * m0 := by
  simp only [Nat.add_zero, Nat.add_assoc]; omega

private theorem rh89_cost_ph9 (c1 : Nat) :
    1+(1+(1+(1+(1+(1+(1+(1+(1+((1+24)+
    (1+(1+(1+((1+16)+
    (1+((1+52)+
    (1+((1+16)+
    (1+((1+10)+
    (1+(1+(1+(1+((1+44)+
    (1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+44)+
    (1+(1+(1+(1+(1+(1+(1+(1+((1+(50+c1))+
    (1+(1+(1+(1+(1+(1+(1+0)))))))))))))))))))))))))))))))))))))))))))))))))))) =
    309 + c1 := by
  simp only [Nat.add_zero, Nat.add_assoc]; omega

private theorem rh89_cost_ph10 (cF m1 : Nat) :
    1+(1+(1+(1+((1+10)+
    (1+(1+(1+(1+(1+(1+(1+((1+6)+
    (1+(1+(1+(1+(1+(1+(1+(1+((1+(50+cF))+
    (1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+16)+
    (1+(1+(1+(1+(1+((1+40)+
    (1+((1+(53+15*m1+22*2+62*(14+1)))+
    (1+0))))))))))))))))))))))))))))))))))))))))))))))))))) =
    1201 + cF + 15 * m1 := by
  simp only [Nat.add_zero, Nat.add_assoc]; omega

theorem fn89_phase7 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (witPartB lo128B st9 tailW0 g0Eval colBytes g0 gkrBat shared fpHi : ByteArray)
    (kGamCol kEta : Nat) (wsW0 : List M2V2ScDeg2Witness) (alt : List ByteArray)
    (hSt9Sz : st9.size = 32) (hSharedSz : shared.size = 1151)
    (hColSz : colBytes.size = 1536) (hG0ESz : g0Eval.size = 24) (hG0Sz : g0.size = 24) (hGkrSz : gkrBat.size = 24)
    (hColCan : ∀ i < 64, (decodeEF3_24 (colBytes.extract (24 * i) (24 * (i + 1)))).canonical)
    (hG0ECan : (decodeEF3_24 g0Eval).canonical) (hG0Can : (decodeEF3_24 g0).canonical)
    (hGkrCan : (decodeEF3_24 gkrBat).canonical)
    (hSqzGam : SqzAcceptsAt kGamCol st9)
    (hGamEq : encodeEF3_24 (sqzEfIter kGamCol st9).2 = shared.extract 888 912)
    (hSqzEta : SqzAcceptsAt kEta (sqzEfIter kGamCol st9).1)
    (hEtaEq : encodeEF3_24 (sqzEfIter kEta (sqzEfIter kGamCol st9).1).2 = shared.extract 912 936)
    (hWsLen : wsW0.length = 6)
    (hOkW0 :
      let gamCol := (sqzEfIter kGamCol st9).2
      let (st11, eta) := sqzEfIter kEta (sqzEfIter kGamCol st9).1
      let hCol := hornerEF3 gamCol (decodeEF3List colBytes 64)
      let clW0 := EF3.add (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (decodeEF3_24 gkrBat) eta) (decodeEF3_24 g0Eval)) eta) (decodeEF3_24 g0)) eta) hCol
      (m2v2ScDeg2Spec 64 wsW0 st11 clW0 ByteArray.empty).1)
    (hCh21Eq :
      let gamCol := (sqzEfIter kGamCol st9).2
      let (st11, eta) := sqzEfIter kEta (sqzEfIter kGamCol st9).1
      let hCol := hornerEF3 gamCol (decodeEF3List colBytes 64)
      let clW0 := EF3.add (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (decodeEF3_24 gkrBat) eta) (decodeEF3_24 g0Eval)) eta) (decodeEF3_24 g0)) eta) hCol
      (m2v2ScDeg2Spec 64 wsW0 st11 clW0 ByteArray.empty).2.1.2.2 = shared.extract 144 288) :
    let gamCol := (sqzEfIter kGamCol st9).2
    let (st11, eta) := sqzEfIter kEta (sqzEfIter kGamCol st9).1
    let hCol := hornerEF3 gamCol (decodeEF3List colBytes 64)
    let clW0 := EF3.add (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (decodeEF3_24 gkrBat) eta) (decodeEF3_24 g0Eval)) eta) (decodeEF3_24 g0)) eta) hCol
    let (_, (st12, cl2_1, _), cW0) := m2v2ScDeg2Spec 64 wsW0 st11 clW0 ByteArray.empty
    RunsTo (6176 + 39 * (kGamCol + 1) + 39 * (kEta + 1) + cW0)
      { ops := m2v2FnOps_89, ip := 331, codeSep := cs,
        stack := [witPartB, lo128B, st9, m2v2ScDeg2Stream 64 wsW0 ++ tailW0, g0Eval, colBytes, g0, gkrBat, shared, fpHi],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 404, codeSep := cs,
        stack := [encodeScriptNum cl2_1.c2, encodeScriptNum cl2_1.c1, encodeScriptNum cl2_1.c0,
                  st12, tailW0, witPartB, lo128B, shared, fpHi],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let st10 := (sqzEfIter kGamCol st9).1
  let gamCol := (sqzEfIter kGamCol st9).2
  let st11 := (sqzEfIter kEta st10).1
  let eta := (sqzEfIter kEta st10).2
  let hCol := hornerEF3 gamCol (decodeEF3List colBytes 64)
  let e1 := EF3.add (EF3.mul (decodeEF3_24 gkrBat) eta) (decodeEF3_24 g0Eval)
  let e2 := EF3.add (EF3.mul e1 eta) (decodeEF3_24 g0)
  let clW0 := EF3.add (EF3.mul e2 eta) hCol
  have hlkA1 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_13
  have hlkB5 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_33
  have hlk23 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_74
  have hlk07 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_53
  have hlk20 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_73
  have hlk16 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_61
  have hlk9F := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_11
  have hlkAB := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_23
  have hlkA2 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_14
  have hSt10Sz : st10.size = 32 := rh89_sqzEfIter_st_size kGamCol st9
  have hSt11Sz : st11.size = 32 := rh89_sqzEfIter_st_size kEta st10
  have hGamCan : gamCol.canonical := rh89_sqzEfIter_canon kGamCol st9 hSqzGam
  have hEtaCan : eta.canonical := rh89_sqzEfIter_canon kEta st10 hSqzEta
  have hGam24Sz : (encodeEF3_24 gamCol).size = 24 := rh89_encodeEF3_24_size gamCol
  have hEta24Sz : (encodeEF3_24 eta).size = 24 := rh89_encodeEF3_24_size eta
  have hGamDec : decodeEF3_24 (encodeEF3_24 gamCol) = gamCol := decodeEF3_24_encodeEF3_24 gamCol hGamCan
  have hEtaDec : decodeEF3_24 (encodeEF3_24 eta) = eta := decodeEF3_24_encodeEF3_24 eta hEtaCan
  have hHColCan : hCol.canonical := rh89_hornerEF3_canon gamCol _
  have hHCol24Sz : (encodeEF3_24 hCol).size = 24 := rh89_encodeEF3_24_size hCol
  have hHColDec : decodeEF3_24 (encodeEF3_24 hCol) = hCol := decodeEF3_24_encodeEF3_24 hCol hHColCan
  have hSplitSh : (shared.extract 144 shared.size).extract 0 144 = shared.extract 144 288 := by
    have := ba_extract_extract shared 144 shared.size 0 144 (by omega) (by omega)
    simpa only [Nat.add_zero] using this
  apply rt_cast_cost (rh89_cost_ph7 kGamCol kEta (m2v2ScDeg2Spec 64 wsW0 st11 clW0 ByteArray.empty).2.2)
  -- 331..341: ROT 0xa1 (gamCol) 0 PICK 10 PICK 888 0xb5 EQUALVERIFY
  apply rt_rot hact (ip89 331 (by decide)) (by rw [fn89_op_c8 11 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip89 332 (by decide)) (by rw [fn89_op_c8 12 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn13_SQZ_EF_PK24 hact (ip89 333 (by decide)) (by rw [fn89_op_c8 13 (by decide)]; rfl) hlkA1 decode_m2v2FnBody_13
    ⟨hcfg, htbl, rfl, rfl, kGamCol, st9, _, by omega, hSqzGam, rfl, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (ip89 334 (by decide)) (by rw [fn89_op_c8 14 (by decide)]; rfl) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_pick hcfg hact (ip89 335 (by decide)) (by rw [fn89_op_c8 15 (by decide)]; rfl) (fitsNum_small 0 (by decide)) rfl
  apply rt_smallInt 10 hact (ip89 336 (by decide)) (by rw [fn89_op_c8 16 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 337 (by decide)) (by rw [fn89_op_c8 17 (by decide)]; rfl) (fitsNum_small 10 (by decide)) rfl
  apply rt_push (.direct 2) _ hcfg hact (ip89 338 (by decide)) (by rw [fn89_op_c8 18 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_888]
  apply rt_push (.direct 1) _ hcfg hact (ip89 339 (by decide)) (by rw [fn89_op_c8 19 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (ip89 340 (by decide)) (by rw [fn89_op_c8 20 (by decide)]; rfl) hlkB5 decode_m2v2FnBody_33
    ⟨hcfg, rfl, rfl, rfl, 888, shared, _, fitsNum_small 888 (by decide), by omega, rfl, rfl⟩
  apply rt_eqVerify hact (ip89 341 (by decide)) (by rw [fn89_op_c8 21 (by decide)]; rfl) hGamEq
  -- 342..352: SWAP 0xa1 (eta) 0 PICK 11 PICK 912 0xb5 EQUALVERIFY
  apply rt_swap hact (ip89 342 (by decide)) (by rw [fn89_op_c8 22 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip89 343 (by decide)) (by rw [fn89_op_c8 23 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn13_SQZ_EF_PK24 hact (ip89 344 (by decide)) (by rw [fn89_op_c8 24 (by decide)]; rfl) hlkA1 decode_m2v2FnBody_13
    ⟨hcfg, htbl, rfl, rfl, kEta, st10, _, by omega, hSqzEta, rfl, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (ip89 345 (by decide)) (by rw [fn89_op_c8 25 (by decide)]; rfl) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_pick hcfg hact (ip89 346 (by decide)) (by rw [fn89_op_c8 26 (by decide)]; rfl) (fitsNum_small 0 (by decide)) rfl
  apply rt_smallInt 11 hact (ip89 347 (by decide)) (by rw [fn89_op_c8 27 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 348 (by decide)) (by rw [fn89_op_c8 28 (by decide)]; rfl) (fitsNum_small 11 (by decide)) rfl
  apply rt_push (.direct 2) _ hcfg hact (ip89 349 (by decide)) (by rw [fn89_op_c8 29 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_912]
  apply rt_push (.direct 1) _ hcfg hact (ip89 350 (by decide)) (by rw [fn89_op_c8 30 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (ip89 351 (by decide)) (by rw [fn89_op_c8 31 (by decide)]; rfl) hlkB5 decode_m2v2FnBody_33
    ⟨hcfg, rfl, rfl, rfl, 912, shared, _, fitsNum_small 912 (by decide), by omega, rfl, rfl⟩
  apply rt_eqVerify hact (ip89 352 (by decide)) (by rw [fn89_op_c8 32 (by decide)]; rfl) hEtaEq
  -- 353..362: 7 ROLL 3 ROLL 0x23 (UNPF_FAST) 7 (COLSK) 0x20 (BATCH_EVAL_24)
  apply rt_smallInt 7 hact (ip89 353 (by decide)) (by rw [fn89_op_c8 33 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 354 (by decide)) (by rw [fn89_op_c8 34 (by decide)]; rfl) (fitsNum_small 7 (by decide)) rfl
  apply rt_smallInt 3 hact (ip89 355 (by decide)) (by rw [fn89_op_c8 35 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 356 (by decide)) (by rw [fn89_op_c8 36 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 357 (by decide)) (by rw [fn89_op_c8 37 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn74_UNPF_FAST hact (ip89 358 (by decide)) (by rw [fn89_op_c8 38 (by decide)]; rfl) hlk23 decode_m2v2FnBody_74
    ⟨hcfg, rfl, rfl, rfl, encodeEF3_24 gamCol, _, hGam24Sz, rfl, rfl⟩
  rw [hGamDec]
  apply rt_smallInt 7 hact (ip89 359 (by decide)) (by rw [fn89_op_c8 39 (by decide)]; rfl); rw [rh89_enc_small7]
  apply rt_invoke cert_m2v2_fn53_COLSK hact (ip89 360 (by decide)) (by rw [fn89_op_c9 0 (by decide)]; rfl) hlk07 decode_m2v2FnBody_53
    ⟨hcfg, rfl, rfl, rfl, gamCol, _, hGamCan, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (ip89 361 (by decide)) (by rw [fn89_op_c9 1 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn73_BATCH_EVAL_24 hact (ip89 362 (by decide)) (by rw [fn89_op_c9 2 (by decide)]; rfl) hlk20 decode_m2v2FnBody_73
    ⟨hcfg, htbl, rfl, rfl, gamCol, 16, colBytes, _, hGamCan, by decide, by decide, hColSz, hColCan, rfl, rfl, rfl⟩
  -- 363..387: eta-Horner combination (gkrBat * eta + g0Eval) * eta + g0) * eta + hCol
  apply rt_smallInt 8 hact (ip89 363 (by decide)) (by rw [fn89_op_c9 3 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 364 (by decide)) (by rw [fn89_op_c9 4 (by decide)]; rfl) (fitsNum_small 8 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 365 (by decide)) (by rw [fn89_op_c9 5 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn61_UNP_EF hact (ip89 366 (by decide)) (by rw [fn89_op_c9 6 (by decide)]; rfl) hlk16 decode_m2v2FnBody_61
    ⟨hcfg, rfl, rfl, rfl, gkrBat, _, hGkrSz, hGkrCan, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (ip89 367 (by decide)) (by rw [fn89_op_c9 7 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn11_MUL_PICK4 hact (ip89 368 (by decide)) (by rw [fn89_op_c9 8 (by decide)]; rfl) hlk9F decode_m2v2FnBody_11
    ⟨hcfg, htbl, rfl, rfl, rfl, decodeEF3_24 gkrBat, _, encodeEF3_24 eta, _, hGkrCan, hEta24Sz, by rw [hEtaDec]; exact hEtaCan, rfl, rfl⟩
  rw [hEtaDec]
  apply rt_smallInt 9 hact (ip89 369 (by decide)) (by rw [fn89_op_c9 9 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 370 (by decide)) (by rw [fn89_op_c9 10 (by decide)]; rfl) (fitsNum_small 9 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 371 (by decide)) (by rw [fn89_op_c9 11 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn23_UNP_ADDE hact (ip89 372 (by decide)) (by rw [fn89_op_c9 12 (by decide)]; rfl) hlkAB decode_m2v2FnBody_23
    ⟨hcfg, htbl, rfl, rfl, rfl, g0Eval, EF3.mul (decodeEF3_24 gkrBat) eta, _, hG0ESz, hG0ECan, rh89_ef3_mul_canon _ _, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (ip89 373 (by decide)) (by rw [fn89_op_c9 13 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn11_MUL_PICK4 hact (ip89 374 (by decide)) (by rw [fn89_op_c9 14 (by decide)]; rfl) hlk9F decode_m2v2FnBody_11
    ⟨hcfg, htbl, rfl, rfl, rfl, e1, _, encodeEF3_24 eta, _, rh89_ef3_add_canon _ _, hEta24Sz, by rw [hEtaDec]; exact hEtaCan, rfl, rfl⟩
  rw [hEtaDec]
  apply rt_smallInt 9 hact (ip89 375 (by decide)) (by rw [fn89_op_c9 15 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 376 (by decide)) (by rw [fn89_op_c9 16 (by decide)]; rfl) (fitsNum_small 9 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 377 (by decide)) (by rw [fn89_op_c9 17 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn23_UNP_ADDE hact (ip89 378 (by decide)) (by rw [fn89_op_c9 18 (by decide)]; rfl) hlkAB decode_m2v2FnBody_23
    ⟨hcfg, htbl, rfl, rfl, rfl, g0, EF3.mul e1 eta, _, hG0Sz, hG0Can, rh89_ef3_mul_canon _ _, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (ip89 379 (by decide)) (by rw [fn89_op_c9 19 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn11_MUL_PICK4 hact (ip89 380 (by decide)) (by rw [fn89_op_c9 20 (by decide)]; rfl) hlk9F decode_m2v2FnBody_11
    ⟨hcfg, htbl, rfl, rfl, rfl, e2, _, encodeEF3_24 eta, _, rh89_ef3_add_canon _ _, hEta24Sz, by rw [hEtaDec]; exact hEtaCan, rfl, rfl⟩
  rw [hEtaDec]
  apply rt_smallInt 3 hact (ip89 381 (by decide)) (by rw [fn89_op_c9 21 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 382 (by decide)) (by rw [fn89_op_c9 22 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 383 (by decide)) (by rw [fn89_op_c9 23 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn23_UNP_ADDE hact (ip89 384 (by decide)) (by rw [fn89_op_c9 24 (by decide)]; rfl) hlkAB decode_m2v2FnBody_23
    ⟨hcfg, htbl, rfl, rfl, rfl, encodeEF3_24 hCol, EF3.mul e2 eta, _, hHCol24Sz, by rw [hHColDec]; exact hHColCan, rh89_ef3_mul_canon _ _, rfl, rfl⟩
  rw [hHColDec]
  -- 385..403: 3 ROLL DROP 64 6 SWAP SWAP 8 ROLL 6 0xa2 (SC_DEG2_WRAP) 144 SPLIT NIP 144 SPLIT DROP EQUALVERIFY
  apply rt_smallInt 3 hact (ip89 385 (by decide)) (by rw [fn89_op_c9 25 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 386 (by decide)) (by rw [fn89_op_c9 26 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
  apply rt_drop hact (ip89 387 (by decide)) (by rw [fn89_op_c9 27 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip89 388 (by decide)) (by rw [fn89_op_c9 28 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_64]
  apply rt_smallInt 6 hact (ip89 389 (by decide)) (by rw [fn89_op_c9 29 (by decide)]; rfl); rw [← hWsLen]
  apply rt_swap hact (ip89 390 (by decide)) (by rw [fn89_op_c9 30 (by decide)]; rfl)
  apply rt_swap hact (ip89 391 (by decide)) (by rw [fn89_op_c9 31 (by decide)]; rfl)
  apply rt_smallInt 8 hact (ip89 392 (by decide)) (by rw [fn89_op_c9 32 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 393 (by decide)) (by rw [fn89_op_c9 33 (by decide)]; rfl) (fitsNum_small 8 (by decide)) rfl
  apply rt_smallInt 6 hact (ip89 394 (by decide)) (by rw [fn89_op_c9 34 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip89 395 (by decide)) (by rw [fn89_op_c9 35 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn14_SC_DEG2_WRAP hact (ip89 396 (by decide)) (by rw [fn89_op_c9 36 (by decide)]; rfl) hlkA2 decode_m2v2FnBody_14
    ⟨hcfg, htbl, rfl, rfl, 6, 64, wsW0, st11, tailW0, shared, clW0, _, _,
     fitsNum_small 6 (by decide), fitsNum_small 64 (by decide), by omega, by omega, by omega,
     rh89_ef3_add_canon _ _, hOkW0, rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) _ hcfg hact (ip89 397 (by decide)) (by rw [fn89_op_c9 37 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_144]
  apply rt_split hcfg hact (ip89 398 (by decide)) (by rw [fn89_op_c9 38 (by decide)]; rfl) (fitsNum_small 144 (by decide)) (by omega)
  apply rt_nip hact (ip89 399 (by decide)) (by rw [fn89_op_c9 39 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip89 400 (by decide)) (by rw [fn89_op_c10 0 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_144]
  apply rt_split hcfg hact (ip89 401 (by decide)) (by rw [fn89_op_c10 1 (by decide)]; rfl) (fitsNum_small 144 (by decide))
    (by rw [ba_size_extract shared 144 shared.size (by omega), hSharedSz]; decide)
  apply rt_drop hact (ip89 402 (by decide)) (by rw [fn89_op_c10 2 (by decide)]; rfl)
  rw [hSplitSh]
  apply rt_eqVerify hact (ip89 403 (by decide)) (by rw [fn89_op_c10 3 (by decide)]; rfl) hCh21Eq
  exact runsTo_refl _

/-! ## Section 3: Phase 8 (`ip = 404..464`) — `rt1`, `oodZ`, `oodY`, 28-bit PoW, Tree-0 Queries, `gamma1` -/

theorem fn89_phase8 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (cl2_1 : EF3) (st12 rt1 oodY q0Nonce8 tailAfterQ0 witPartB lo128B shared fpHi : ByteArray)
    (kOodZ kGam1 m0 : Nat) (alt : List ByteArray)
    (hSt12Sz : st12.size = 32) (hRt1Sz : rt1.size = 32) (hOodYSz : oodY.size = 24)
    (hQ0NSz : q0Nonce8.size = 8) (hSharedSz : shared.size = 1151)
    (hRt1Eq : rt1 = shared.extract 32 64)
    (hSqzOodZ : SqzAcceptsAt kOodZ (obsSpec st12 rt1))
    (hOodZEq : encodeEF3_24 (sqzEfIter kOodZ (obsSpec st12 rt1)).2 = shared.extract 936 960)
    (hPow0 : chkPowValid (obsSpec (sqzEfIter kOodZ (obsSpec st12 rt1)).1 oodY) q0Nonce8 16)
    (hm0Lo : 1 ≤ m0) (hm0Hi : m0 ≤ 19)
    (hm0Dec : decodeNatLE (shared.extract 984 985).data.toList = m0)
    (hm0Pad : shared.extract (985 + 4 * m0) 1061 = m2v2ZeroBytes (76 - 4 * m0))
    (hSqzQ0 : sqzQVerifySpec (chkPowNext (obsSpec (sqzEfIter kOodZ (obsSpec st12 rt1)).1 oodY) q0Nonce8)
      19 8388608 (shared.extract 985 (985 + 4 * m0)) (shared.extract 1061 1080))
    (hSqzGam1 : SqzAcceptsAt kGam1 (sqzQBlockHash (chkPowNext (obsSpec (sqzEfIter kOodZ (obsSpec st12 rt1)).1 oodY) q0Nonce8) ((19 + 7) / 8 - 1)))
    (hGam1Eq : encodeEF3_24 (sqzEfIter kGam1 (sqzQBlockHash (chkPowNext (obsSpec (sqzEfIter kOodZ (obsSpec st12 rt1)).1 oodY) q0Nonce8) ((19 + 7) / 8 - 1))).2 = shared.extract 960 984) :
    let st13 := obsSpec st12 rt1
    let st14 := (sqzEfIter kOodZ st13).1
    let st15 := obsSpec st14 oodY
    let st16 := chkPowNext st15 q0Nonce8
    let st17 := sqzQBlockHash st16 ((19 + 7) / 8 - 1)
    let (st18, gam1) := sqzEfIter kGam1 st17
    RunsTo (1554 + 39 * (kOodZ + 1) + 39 * (kGam1 + 1) + 15 * m0)
      { ops := m2v2FnOps_89, ip := 404, codeSep := cs,
        stack := [encodeScriptNum cl2_1.c2, encodeScriptNum cl2_1.c1, encodeScriptNum cl2_1.c0,
                  st12, rt1 ++ (oodY ++ (q0Nonce8 ++ tailAfterQ0)), witPartB, lo128B, shared, fpHi],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 464, codeSep := cs,
        stack := [encodeEF3_24 gam1, st18, tailAfterQ0, oodY,
                  encodeScriptNum cl2_1.c2, encodeScriptNum cl2_1.c1, encodeScriptNum cl2_1.c0,
                  witPartB, lo128B, shared, fpHi],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let st13 := obsSpec st12 rt1
  let st14 := (sqzEfIter kOodZ st13).1
  let st15 := obsSpec st14 oodY
  let st16 := chkPowNext st15 q0Nonce8
  let st17 := sqzQBlockHash st16 ((19 + 7) / 8 - 1)
  have hlk95 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_1
  have hlk09 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_55
  have hlkA1 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_13
  have hlkB5 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_33
  have hlk19 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_65
  have hlkBC := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_40
  have hlk1C := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_68
  have hSt13Sz : st13.size = 32 := by unfold st13 obsSpec; exact sha256_size _
  have hSt14Sz : st14.size = 32 := rh89_sqzEfIter_st_size kOodZ st13
  have hSt15Sz : st15.size = 32 := by unfold st15 obsSpec; exact sha256_size _
  have hSt17Sz : st17.size = 32 := by unfold st17 sqzQBlockHash; exact sha256_size _
  have hQ0BlobDiv : (shared.extract 985 (985 + 4 * m0)).size / 4 = m0 := by
    rw [ba_size_extract shared 985 (985 + 4 * m0) (by omega)]; omega
  apply rt_cast_cost (c1 :=
    1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+5)+
    (1+(1+(1+(1+(1+((1+6)+
    (1+((1+(4+(1+39*(kOodZ+1))+20))+
    (1+(1+(1+(1+((1+5)+
    (1+(1+(1+(1+(1+(1+(1+(1+((1+6)+
    (1+(1+(1+(1+(1+(1+(1+((1+16)+
    (1+(1+(1+(1+(1+((1+42)+
    (1+(1+((1+(53+15*((shared.extract 985 (985+4*m0)).size/4)+22*((19+7)/8)+62*(19+if 19%8=0 then 0 else 1)))+
    (1+((1+(4+(1+39*(kGam1+1))+20))+
    (1+(1+(1+(1+(1+(1+((1+5)+
    (1+0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by
      rw [hQ0BlobDiv, show (19 + 7) / 8 = 3 by decide, show (if 19 % 8 = 0 then 0 else 1) = 1 by decide]
      exact rh89_cost_ph8 kOodZ kGam1 m0)
  -- 404..415: 4 ROLL 32 SPLIT 1 PICK 9 PICK 32 0x95 EQUALVERIFY
  apply rt_smallInt 4 hact (ip89 404 (by decide)) (by rw [fn89_op_c10 4 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 405 (by decide)) (by rw [fn89_op_c10 5 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 406 (by decide)) (by rw [fn89_op_c10 6 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_32]
  apply rt_split hcfg hact (ip89 407 (by decide)) (by rw [fn89_op_c10 7 (by decide)]; rfl) (fitsNum_small 32 (by decide)) (by rw [rh89_ba_size_append, hRt1Sz]; omega)
  rw [show (rt1 ++ (oodY ++ (q0Nonce8 ++ tailAfterQ0))).extract 0 32 = rt1 by rw [← hRt1Sz]; exact rh89_ba_extract_left rt1 _,
      show (rt1 ++ (oodY ++ (q0Nonce8 ++ tailAfterQ0))).extract 32 (rt1 ++ (oodY ++ (q0Nonce8 ++ tailAfterQ0))).size = oodY ++ (q0Nonce8 ++ tailAfterQ0) by rw [← hRt1Sz]; exact rh89_ba_extract_right rt1 _]
  apply rt_smallInt 1 hact (ip89 408 (by decide)) (by rw [fn89_op_c10 8 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 409 (by decide)) (by rw [fn89_op_c10 9 (by decide)]; rfl) (fitsNum_small 1 (by decide)) rfl
  apply rt_smallInt 9 hact (ip89 410 (by decide)) (by rw [fn89_op_c10 10 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 411 (by decide)) (by rw [fn89_op_c10 11 (by decide)]; rfl) (fitsNum_small 9 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 412 (by decide)) (by rw [fn89_op_c10 12 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_32]
  apply rt_push (.direct 1) _ hcfg hact (ip89 413 (by decide)) (by rw [fn89_op_c10 13 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn1_SLICE_32 hact (ip89 414 (by decide)) (by rw [fn89_op_c10 14 (by decide)]; rfl) hlk95 decode_m2v2FnBody_1
    ⟨hcfg, rfl, rfl, rfl, shared, 32, _, by omega, fitsNum_small 32 (by decide), rfl, rfl⟩
  apply rt_eqVerify hact (ip89 415 (by decide)) (by rw [fn89_op_c10 15 (by decide)]; rfl) hRt1Eq
  -- 416..428: 5 ROLL ROT 9 (OBS rt1) 0xa1 (oodZ) 8 PICK 936 0xb5 EQUALVERIFY
  apply rt_smallInt 5 hact (ip89 416 (by decide)) (by rw [fn89_op_c10 16 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 417 (by decide)) (by rw [fn89_op_c10 17 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
  apply rt_rot hact (ip89 418 (by decide)) (by rw [fn89_op_c10 18 (by decide)]; rfl)
  apply rt_smallInt 9 hact (ip89 419 (by decide)) (by rw [fn89_op_c10 19 (by decide)]; rfl); rw [rh89_enc_small9]
  apply rt_invoke cert_m2v2_fn55_OBS hact (ip89 420 (by decide)) (by rw [fn89_op_c10 20 (by decide)]; rfl) hlk09 decode_m2v2FnBody_55
    ⟨hcfg, rfl, rfl, rfl, rt1, st12, _, by omega, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (ip89 421 (by decide)) (by rw [fn89_op_c10 21 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn13_SQZ_EF_PK24 hact (ip89 422 (by decide)) (by rw [fn89_op_c10 22 (by decide)]; rfl) hlkA1 decode_m2v2FnBody_13
    ⟨hcfg, htbl, rfl, rfl, kOodZ, st13, _, by omega, hSqzOodZ, rfl, rfl, rfl⟩
  apply rt_smallInt 8 hact (ip89 423 (by decide)) (by rw [fn89_op_c10 23 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 424 (by decide)) (by rw [fn89_op_c10 24 (by decide)]; rfl) (fitsNum_small 8 (by decide)) rfl
  apply rt_push (.direct 2) _ hcfg hact (ip89 425 (by decide)) (by rw [fn89_op_c10 25 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_936]
  apply rt_push (.direct 1) _ hcfg hact (ip89 426 (by decide)) (by rw [fn89_op_c10 26 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (ip89 427 (by decide)) (by rw [fn89_op_c10 27 (by decide)]; rfl) hlkB5 decode_m2v2FnBody_33
    ⟨hcfg, rfl, rfl, rfl, 936, shared, _, fitsNum_small 936 (by decide), by omega, rfl, rfl⟩
  apply rt_eqVerify hact (ip89 428 (by decide)) (by rw [fn89_op_c10 28 (by decide)]; rfl) hOodZEq
  -- 429..444: SWAP 24 SPLIT ROT 2 PICK 9 (OBS oodY) SWAP 8 SPLIT ROT ROT 16 0x19 (CHK_POW)
  apply rt_swap hact (ip89 429 (by decide)) (by rw [fn89_op_c10 29 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip89 430 (by decide)) (by rw [fn89_op_c10 30 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_24]
  apply rt_split hcfg hact (ip89 431 (by decide)) (by rw [fn89_op_c10 31 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by rw [rh89_ba_size_append, hOodYSz]; omega)
  rw [show (oodY ++ (q0Nonce8 ++ tailAfterQ0)).extract 0 24 = oodY by rw [← hOodYSz]; exact rh89_ba_extract_left oodY _,
      show (oodY ++ (q0Nonce8 ++ tailAfterQ0)).extract 24 (oodY ++ (q0Nonce8 ++ tailAfterQ0)).size = q0Nonce8 ++ tailAfterQ0 by rw [← hOodYSz]; exact rh89_ba_extract_right oodY _]
  apply rt_rot hact (ip89 432 (by decide)) (by rw [fn89_op_c10 32 (by decide)]; rfl)
  apply rt_smallInt 2 hact (ip89 433 (by decide)) (by rw [fn89_op_c10 33 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 434 (by decide)) (by rw [fn89_op_c10 34 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
  apply rt_smallInt 9 hact (ip89 435 (by decide)) (by rw [fn89_op_c10 35 (by decide)]; rfl); rw [rh89_enc_small9]
  apply rt_invoke cert_m2v2_fn55_OBS hact (ip89 436 (by decide)) (by rw [fn89_op_c10 36 (by decide)]; rfl) hlk09 decode_m2v2FnBody_55
    ⟨hcfg, rfl, rfl, rfl, oodY, st14, _, by omega, rfl, rfl⟩
  apply rt_swap hact (ip89 437 (by decide)) (by rw [fn89_op_c10 37 (by decide)]; rfl)
  apply rt_smallInt 8 hact (ip89 438 (by decide)) (by rw [fn89_op_c10 38 (by decide)]; rfl)
  apply rt_split hcfg hact (ip89 439 (by decide)) (by rw [fn89_op_c10 39 (by decide)]; rfl) (fitsNum_small 8 (by decide)) (by rw [rh89_ba_size_append, hQ0NSz]; omega)
  rw [show (q0Nonce8 ++ tailAfterQ0).extract 0 8 = q0Nonce8 by rw [← hQ0NSz]; exact rh89_ba_extract_left q0Nonce8 _,
      show (q0Nonce8 ++ tailAfterQ0).extract 8 (q0Nonce8 ++ tailAfterQ0).size = tailAfterQ0 by rw [← hQ0NSz]; exact rh89_ba_extract_right q0Nonce8 _]
  apply rt_rot hact (ip89 440 (by decide)) (by rw [fn89_op_c11 0 (by decide)]; rfl)
  apply rt_rot hact (ip89 441 (by decide)) (by rw [fn89_op_c11 1 (by decide)]; rfl)
  apply rt_smallInt 16 hact (ip89 442 (by decide)) (by rw [fn89_op_c11 2 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip89 443 (by decide)) (by rw [fn89_op_c11 3 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn65_CHK_POW hact (ip89 444 (by decide)) (by rw [fn89_op_c11 4 (by decide)]; rfl) hlk19 decode_m2v2FnBody_65
    ⟨hcfg, rfl, rfl, rfl, 16, q0Nonce8, st15, _, fitsNum_small 16 (by decide), by omega, hPow0, rfl, rfl⟩
  -- 445..463: 19 8388608 10 PICK 0xbc (PARSE_T0) FROMALT 0x1c (SQZ_Q) 0xa1 (gam1) 0 PICK 10 PICK 960 0xb5 EQUALVERIFY
  apply rt_push (.direct 1) _ hcfg hact (ip89 445 (by decide)) (by rw [fn89_op_c11 5 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_19]
  apply rt_push (.direct 4) _ hcfg hact (ip89 446 (by decide)) (by rw [fn89_op_c11 6 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_8388608]
  apply rt_smallInt 10 hact (ip89 447 (by decide)) (by rw [fn89_op_c11 7 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 448 (by decide)) (by rw [fn89_op_c11 8 (by decide)]; rfl) (fitsNum_small 10 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 449 (by decide)) (by rw [fn89_op_c11 9 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn40_PARSE_T0_QLIST hact (ip89 450 (by decide)) (by rw [fn89_op_c11 10 (by decide)]; rfl) hlkBC decode_m2v2FnBody_40
    ⟨hcfg, htbl, rfl, rfl, shared, m0, _, by omega, hm0Lo, hm0Hi, hm0Dec, hm0Pad, rfl, rfl, rfl⟩
  apply rt_fromAlt hact (ip89 451 (by decide)) (by rw [fn89_op_c11 11 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip89 452 (by decide)) (by rw [fn89_op_c11 12 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn68_SQZ_Q_VERIFY hact (ip89 453 (by decide)) (by rw [fn89_op_c11 13 (by decide)]; rfl) hlk1C decode_m2v2FnBody_68
    ⟨hcfg, rfl, rfl, st16, shared.extract 985 (985 + 4 * m0), shared.extract 1061 1080, 19, 8388608, _, hSqzQ0, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (ip89 454 (by decide)) (by rw [fn89_op_c11 14 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn13_SQZ_EF_PK24 hact (ip89 455 (by decide)) (by rw [fn89_op_c11 15 (by decide)]; rfl) hlkA1 decode_m2v2FnBody_13
    ⟨hcfg, htbl, rfl, rfl, kGam1, st17, _, by omega, hSqzGam1, rfl, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (ip89 456 (by decide)) (by rw [fn89_op_c11 16 (by decide)]; rfl) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_pick hcfg hact (ip89 457 (by decide)) (by rw [fn89_op_c11 17 (by decide)]; rfl) (fitsNum_small 0 (by decide)) rfl
  apply rt_smallInt 10 hact (ip89 458 (by decide)) (by rw [fn89_op_c11 18 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 459 (by decide)) (by rw [fn89_op_c11 19 (by decide)]; rfl) (fitsNum_small 10 (by decide)) rfl
  apply rt_push (.direct 2) _ hcfg hact (ip89 460 (by decide)) (by rw [fn89_op_c11 20 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_960]
  apply rt_push (.direct 1) _ hcfg hact (ip89 461 (by decide)) (by rw [fn89_op_c11 21 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (ip89 462 (by decide)) (by rw [fn89_op_c11 22 (by decide)]; rfl) hlkB5 decode_m2v2FnBody_33
    ⟨hcfg, rfl, rfl, rfl, 960, shared, _, fitsNum_small 960 (by decide), by omega, rfl, rfl⟩
  apply rt_eqVerify hact (ip89 463 (by decide)) (by rw [fn89_op_c11 23 (by decide)]; rfl) hGam1Eq
  exact runsTo_refl _

/-! ## Section 4: Phase 9 (`ip = 464..517`) — WHIR Round 1 (`sumSA` + `sumSB` + `SC_DEG2_WRAP`) -/

theorem fn89_phase9 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (inp4 inp5 : TxInput) (gam1 : EF3) (st18 tailW1 oodY : ByteArray) (cl2_1 : EF3)
    (witPartB lo128B shared fpHi : ByteArray) (wsW1 : List M2V2ScDeg2Witness) (alt : List ByteArray)
    (hIn4 : tx.inputs[4]? = some inp4) (hIn4Sz : 403 ≤ inp4.unlockingBytecode.size ∧ inp4.unlockingBytecode.size ≤ 10000)
    (hIn4Pref : inp4.unlockingBytecode.extract 0 3 = ByteArray.mk #[0x4d, 0x90, 0x01])
    (hIn5 : tx.inputs[5]? = some inp5) (hIn5Sz : 25 ≤ inp5.unlockingBytecode.size ∧ inp5.unlockingBytecode.size ≤ 10000)
    (hIn5Pref : inp5.unlockingBytecode.extract 0 1 = ByteArray.mk #[0x18])
    (hGam1Can : gam1.canonical) (hSt18Sz : st18.size = 32) (hOodYSz : oodY.size = 24)
    (hOodYCan : (decodeEF3_24 oodY).canonical) (hCl21Can : cl2_1.canonical)
    (hSumSACan : (decodeEF3_24 ((inp4.unlockingBytecode.extract 3 403).extract 0 24)).canonical)
    (hSumSBCan : (decodeEF3_24 (inp5.unlockingBytecode.extract 1 25)).canonical)
    (hSharedSz : shared.size = 1151) (hWsLen : wsW1.length = 4)
    (hOkW1 :
      let sumSA := decodeEF3_24 ((inp4.unlockingBytecode.extract 3 403).extract 0 24)
      let sumSB := decodeEF3_24 (inp5.unlockingBytecode.extract 1 25)
      let clW1 := EF3.add (EF3.add (EF3.add cl2_1 (EF3.mul (decodeEF3_24 oodY) gam1)) sumSA) sumSB
      (m2v2ScDeg2Spec 64 wsW1 st18 clW1 ByteArray.empty).1)
    (hCh22Eq :
      let sumSA := decodeEF3_24 ((inp4.unlockingBytecode.extract 3 403).extract 0 24)
      let sumSB := decodeEF3_24 (inp5.unlockingBytecode.extract 1 25)
      let clW1 := EF3.add (EF3.add (EF3.add cl2_1 (EF3.mul (decodeEF3_24 oodY) gam1)) sumSA) sumSB
      (m2v2ScDeg2Spec 64 wsW1 st18 clW1 ByteArray.empty).2.1.2.2 = shared.extract 288 384) :
    let sumSA := decodeEF3_24 ((inp4.unlockingBytecode.extract 3 403).extract 0 24)
    let sumSB := decodeEF3_24 (inp5.unlockingBytecode.extract 1 25)
    let clW1 := EF3.add (EF3.add (EF3.add cl2_1 (EF3.mul (decodeEF3_24 oodY) gam1)) sumSA) sumSB
    let (_, (st19, cl2_2, _), cW1) := m2v2ScDeg2Spec 64 wsW1 st18 clW1 ByteArray.empty
    RunsTo (309 + cW1)
      { ops := m2v2FnOps_89, ip := 464, codeSep := cs,
        stack := [encodeEF3_24 gam1, st18, m2v2ScDeg2Stream 64 wsW1 ++ tailW1, oodY,
                  encodeScriptNum cl2_1.c2, encodeScriptNum cl2_1.c1, encodeScriptNum cl2_1.c0,
                  witPartB, lo128B, shared, fpHi],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 517, codeSep := cs,
        stack := [encodeScriptNum cl2_2.c2, encodeScriptNum cl2_2.c1, encodeScriptNum cl2_2.c0,
                  st19, tailW1, witPartB, lo128B, shared, fpHi],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let outT0A := inp4.unlockingBytecode.extract 3 403
  let sumSA := decodeEF3_24 (outT0A.extract 0 24)
  let sumSB := decodeEF3_24 (inp5.unlockingBytecode.extract 1 25)
  let clW1 := EF3.add (EF3.add (EF3.add cl2_1 (EF3.mul (decodeEF3_24 oodY) gam1)) sumSA) sumSB
  have hlk16 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_61
  have hlk23 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_74
  have hlk11 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_56
  have hlk12 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_57
  have hlkA8 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_20
  have hlkAB := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_23
  have hlkA2 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_14
  have hGam1Sz : (encodeEF3_24 gam1).size = 24 := rh89_encodeEF3_24_size gam1
  have hGam1Dec : decodeEF3_24 (encodeEF3_24 gam1) = gam1 := decodeEF3_24_encodeEF3_24 gam1 hGam1Can
  have hOut4Sz : outT0A.size = 400 := by dsimp only [outT0A]; rw [ba_size_extract _ 3 403 (by decide)]; omega
  have hSumSASz : (outT0A.extract 0 24).size = 24 := by rw [ba_size_extract _ 0 24 (by decide), hOut4Sz]; decide
  have hIn5TailSz : (inp5.unlockingBytecode.extract 1 inp5.unlockingBytecode.size).size = inp5.unlockingBytecode.size - 1 := by
    rw [ba_size_extract _ 1 _ (by omega)]; omega
  have hIn5Slice : (inp5.unlockingBytecode.extract 1 inp5.unlockingBytecode.size).extract 0 24 = inp5.unlockingBytecode.extract 1 25 := by
    have := ba_extract_extract inp5.unlockingBytecode 1 inp5.unlockingBytecode.size 0 24 (by omega) (by omega)
    simpa only [Nat.add_zero] using this
  have hSumSBSz : (inp5.unlockingBytecode.extract 1 25).size = 24 := by rw [ba_size_extract _ 1 25 (by decide)]; omega
  have hSplitSh : (shared.extract 288 shared.size).extract 0 96 = shared.extract 288 384 := by
    have := ba_extract_extract shared 288 shared.size 0 96 (by omega) (by omega)
    simpa only [Nat.add_zero] using this
  apply rt_cast_cost (rh89_cost_ph9 (m2v2ScDeg2Spec 64 wsW1 st18 clW1 ByteArray.empty).2.2)
  -- 464..481: 6 ROLL ×4, 0x16 (oodY), 6 ROLL, 0x23 (gam1), 0x11 (MULE), 0x12 (ADDE)
  apply rt_smallInt 6 hact (ip89 464 (by decide)) (by rw [fn89_op_c11 24 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 465 (by decide)) (by rw [fn89_op_c11 25 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
  apply rt_smallInt 6 hact (ip89 466 (by decide)) (by rw [fn89_op_c11 26 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 467 (by decide)) (by rw [fn89_op_c11 27 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
  apply rt_smallInt 6 hact (ip89 468 (by decide)) (by rw [fn89_op_c11 28 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 469 (by decide)) (by rw [fn89_op_c11 29 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
  apply rt_smallInt 6 hact (ip89 470 (by decide)) (by rw [fn89_op_c11 30 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 471 (by decide)) (by rw [fn89_op_c11 31 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 472 (by decide)) (by rw [fn89_op_c11 32 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn61_UNP_EF hact (ip89 473 (by decide)) (by rw [fn89_op_c11 33 (by decide)]; rfl) hlk16 decode_m2v2FnBody_61
    ⟨hcfg, rfl, rfl, rfl, oodY, _, hOodYSz, hOodYCan, rfl, rfl⟩
  apply rt_smallInt 6 hact (ip89 474 (by decide)) (by rw [fn89_op_c11 34 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 475 (by decide)) (by rw [fn89_op_c11 35 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 476 (by decide)) (by rw [fn89_op_c11 36 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn74_UNPF_FAST hact (ip89 477 (by decide)) (by rw [fn89_op_c11 37 (by decide)]; rfl) hlk23 decode_m2v2FnBody_74
    ⟨hcfg, rfl, rfl, rfl, encodeEF3_24 gam1, _, hGam1Sz, rfl, rfl⟩
  rw [hGam1Dec]
  apply rt_push (.direct 1) _ hcfg hact (ip89 478 (by decide)) (by rw [fn89_op_c11 38 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn56_MULE hact (ip89 479 (by decide)) (by rw [fn89_op_c11 39 (by decide)]; rfl) hlk11 decode_m2v2FnBody_56
    ⟨hcfg, htbl, rfl, rfl, rfl, decodeEF3_24 oodY, gam1, _, hOodYCan, hGam1Can, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (ip89 480 (by decide)) (by rw [fn89_op_c12 0 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn57_ADDE hact (ip89 481 (by decide)) (by rw [fn89_op_c12 1 (by decide)]; rfl) hlk12 decode_m2v2FnBody_57
    ⟨hcfg, rfl, rfl, rfl, cl2_1, EF3.mul (decodeEF3_24 oodY) gam1, _, hCl21Can, rh89_ef3_mul_canon _ _, rfl, rfl⟩
  -- 482..500: 0xa8 (READ_IN4) 24 SPLIT DROP 0xab (UNP_ADDE sumSA), 5 INPUTBC 1 SPLIT SWAP 0x18 EQV 24 SPLIT DROP 0xab (UNP_ADDE sumSB)
  apply rt_push (.direct 1) _ hcfg hact (ip89 482 (by decide)) (by rw [fn89_op_c12 2 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn20_READ_IN4_T0A_OUT hact (ip89 483 (by decide)) (by rw [fn89_op_c12 3 (by decide)]; rfl) hlkA8 decode_m2v2FnBody_20
    ⟨hcfg, rfl, rfl, rfl, inp4, _, hIn4, hIn4Sz.1, hIn4Sz.2, hIn4Pref, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (ip89 484 (by decide)) (by rw [fn89_op_c12 4 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_24]
  apply rt_split hcfg hact (ip89 485 (by decide)) (by rw [fn89_op_c12 5 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by rw [hOut4Sz]; decide)
  apply rt_drop hact (ip89 486 (by decide)) (by rw [fn89_op_c12 6 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip89 487 (by decide)) (by rw [fn89_op_c12 7 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn23_UNP_ADDE hact (ip89 488 (by decide)) (by rw [fn89_op_c12 8 (by decide)]; rfl) hlkAB decode_m2v2FnBody_23
    ⟨hcfg, htbl, rfl, rfl, rfl, outT0A.extract 0 24, EF3.add cl2_1 (EF3.mul (decodeEF3_24 oodY) gam1), _,
     hSumSASz, hSumSACan, rh89_ef3_add_canon _ _, rfl, rfl⟩
  apply rt_smallInt 5 hact (ip89 489 (by decide)) (by rw [fn89_op_c12 9 (by decide)]; rfl)
  apply rt_inputBytecode hcfg hact (ip89 490 (by decide)) (by rw [fn89_op_c12 10 (by decide)]; rfl) (fitsNum_small 5 (by decide)) hIn5 hIn5Sz.2
  apply rt_smallInt 1 hact (ip89 491 (by decide)) (by rw [fn89_op_c12 11 (by decide)]; rfl)
  apply rt_split hcfg hact (ip89 492 (by decide)) (by rw [fn89_op_c12 12 (by decide)]; rfl) (fitsNum_small 1 (by decide)) (by omega)
  apply rt_swap hact (ip89 493 (by decide)) (by rw [fn89_op_c12 13 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip89 494 (by decide)) (by rw [fn89_op_c12 14 (by decide)]; rfl) (by decide) (by decide)
  apply rt_eqVerify hact (ip89 495 (by decide)) (by rw [fn89_op_c12 15 (by decide)]; rfl) hIn5Pref
  apply rt_push (.direct 1) _ hcfg hact (ip89 496 (by decide)) (by rw [fn89_op_c12 16 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_24]
  apply rt_split hcfg hact (ip89 497 (by decide)) (by rw [fn89_op_c12 17 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by omega)
  apply rt_drop hact (ip89 498 (by decide)) (by rw [fn89_op_c12 18 (by decide)]; rfl)
  rw [hIn5Slice]
  apply rt_push (.direct 1) _ hcfg hact (ip89 499 (by decide)) (by rw [fn89_op_c12 19 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn23_UNP_ADDE hact (ip89 500 (by decide)) (by rw [fn89_op_c12 20 (by decide)]; rfl) hlkAB decode_m2v2FnBody_23
    ⟨hcfg, htbl, rfl, rfl, rfl, inp5.unlockingBytecode.extract 1 25, EF3.add (EF3.add cl2_1 (EF3.mul (decodeEF3_24 oodY) gam1)) sumSA, _,
     hSumSBSz, hSumSBCan, rh89_ef3_add_canon _ _, rfl, rfl⟩
  -- 501..516: 64 4 SWAP SWAP 6 ROLL 6 0xa2 (SC_DEG2_WRAP) 288 SPLIT NIP 96 SPLIT DROP EQUALVERIFY
  apply rt_push (.direct 1) _ hcfg hact (ip89 501 (by decide)) (by rw [fn89_op_c12 21 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_64]
  apply rt_smallInt 4 hact (ip89 502 (by decide)) (by rw [fn89_op_c12 22 (by decide)]; rfl); rw [← hWsLen]
  apply rt_swap hact (ip89 503 (by decide)) (by rw [fn89_op_c12 23 (by decide)]; rfl)
  apply rt_swap hact (ip89 504 (by decide)) (by rw [fn89_op_c12 24 (by decide)]; rfl)
  apply rt_smallInt 6 hact (ip89 505 (by decide)) (by rw [fn89_op_c12 25 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 506 (by decide)) (by rw [fn89_op_c12 26 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
  apply rt_smallInt 6 hact (ip89 507 (by decide)) (by rw [fn89_op_c12 27 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip89 508 (by decide)) (by rw [fn89_op_c12 28 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn14_SC_DEG2_WRAP hact (ip89 509 (by decide)) (by rw [fn89_op_c12 29 (by decide)]; rfl) hlkA2 decode_m2v2FnBody_14
    ⟨hcfg, htbl, rfl, rfl, 6, 64, wsW1, st18, tailW1, shared, clW1, _, _,
     fitsNum_small 6 (by decide), fitsNum_small 64 (by decide), by omega, by omega, by omega,
     rh89_ef3_add_canon _ _, hOkW1, rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 2) _ hcfg hact (ip89 510 (by decide)) (by rw [fn89_op_c12 30 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_288]
  apply rt_split hcfg hact (ip89 511 (by decide)) (by rw [fn89_op_c12 31 (by decide)]; rfl) (fitsNum_small 288 (by decide)) (by omega)
  apply rt_nip hact (ip89 512 (by decide)) (by rw [fn89_op_c12 32 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip89 513 (by decide)) (by rw [fn89_op_c12 33 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_96]
  apply rt_split hcfg hact (ip89 514 (by decide)) (by rw [fn89_op_c12 34 (by decide)]; rfl) (fitsNum_small 96 (by decide))
    (by rw [ba_size_extract shared 288 shared.size (by omega), hSharedSz]; decide)
  apply rt_drop hact (ip89 515 (by decide)) (by rw [fn89_op_c12 35 (by decide)]; rfl)
  rw [hSplitSh]
  apply rt_eqVerify hact (ip89 516 (by decide)) (by rw [fn89_op_c12 36 (by decide)]; rfl) hCh22Eq
  exact runsTo_refl _

/-! ## Section 5: Phase 10 (`ip = 517..569`) — WHIR Final Sumcheck, Exhaustion, 27-bit PoW, Tree-1 Queries -/

theorem fn89_phase10 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (inp2 : TxInput) (cl2_2 : EF3) (st19 q1Nonce8 witPartB lo128B shared fpHi : ByteArray)
    (wsWFin : List M2V2ScDeg2Witness) (m1 : Nat) (alt : List ByteArray)
    (hIn2 : tx.inputs[2]? = some inp2) (hIn2Sz : 8604 ≤ inp2.unlockingBytecode.size ∧ inp2.unlockingBytecode.size ≤ 10000)
    (hIn2FpPref : inp2.unlockingBytecode.extract 5529 5532 = ByteArray.mk #[0x4d, 0x00, 0x0c])
    (hCl22Can : cl2_2.canonical) (hSt19Sz : st19.size = 32) (hFpHiSz : fpHi.size = 3072)
    (hQ1NSz : q1Nonce8.size = 8) (hSharedSz : shared.size = 1151) (hWsLen : wsWFin.length = 8)
    (hOkWFin : (m2v2ScDeg2Spec 0 wsWFin (obsSpec st19 (inp2.unlockingBytecode.extract 5532 8604 ++ fpHi)) cl2_2 ByteArray.empty).1)
    (hCh23Eq : (m2v2ScDeg2Spec 0 wsWFin (obsSpec st19 (inp2.unlockingBytecode.extract 5532 8604 ++ fpHi)) cl2_2 ByteArray.empty).2.1.2.2 = shared.extract 384 576)
    (hPow1 : chkPowValid (m2v2ScDeg2Spec 0 wsWFin (obsSpec st19 (inp2.unlockingBytecode.extract 5532 8604 ++ fpHi)) cl2_2 ByteArray.empty).2.1.1 q1Nonce8 32)
    (hm1Lo : 1 ≤ m1) (hm1Hi : m1 ≤ 14)
    (hm1Dec : decodeNatLE (shared.extract 1080 1081).data.toList = m1)
    (hm1Pad : shared.extract (1081 + 4 * m1) 1137 = m2v2ZeroBytes (56 - 4 * m1))
    (hSqzQ1 : sqzQVerifySpec (chkPowNext (m2v2ScDeg2Spec 0 wsWFin (obsSpec st19 (inp2.unlockingBytecode.extract 5532 8604 ++ fpHi)) cl2_2 ByteArray.empty).2.1.1 q1Nonce8)
      14 8388608 (shared.extract 1081 (1081 + 4 * m1)) (shared.extract 1137 1151)) :
    let st20 := obsSpec st19 (inp2.unlockingBytecode.extract 5532 8604 ++ fpHi)
    let (_, (_, cl2_3, _), cWFin) := m2v2ScDeg2Spec 0 wsWFin st20 cl2_2 ByteArray.empty
    RunsTo (1201 + cWFin + 15 * m1)
      { ops := m2v2FnOps_89, ip := 517, codeSep := cs,
        stack := [encodeScriptNum cl2_2.c2, encodeScriptNum cl2_2.c1, encodeScriptNum cl2_2.c0,
                  st19, m2v2ScDeg2Stream 0 wsWFin ++ q1Nonce8, witPartB, lo128B, shared, fpHi],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 569, codeSep := cs,
        stack := [encodeScriptNum cl2_3.c2, encodeScriptNum cl2_3.c1, encodeScriptNum cl2_3.c0,
                  witPartB, lo128B, shared, fpHi],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let fpLo := inp2.unlockingBytecode.extract 5532 8604
  let st20 := obsSpec st19 (fpLo ++ fpHi)
  have hlkA7 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_19
  have hlk09 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_55
  have hlkA2 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_14
  have hlk19 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_65
  have hlkB7 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_35
  have hlk1C := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_68
  have hFpLoSz : fpLo.size = 3072 := by dsimp only [fpLo]; rw [ba_size_extract _ 5532 8604 (by decide)]; omega
  have hFpBothSz : (fpLo ++ fpHi).size = 6144 := by rw [rh89_ba_size_append, hFpLoSz, hFpHiSz]
  have hSt20Sz : st20.size = 32 := by unfold st20 obsSpec; exact sha256_size _
  have hSt21Sz : (m2v2ScDeg2Spec 0 wsWFin st20 cl2_2 ByteArray.empty).2.1.1.size ≤ 64 := by
    have hst : ∀ (ws : List M2V2ScDeg2Witness) (st acc : ByteArray) (cl : EF3),
        st.size = 32 → (m2v2ScDeg2Spec 0 ws st cl acc).2.1.1.size = 32 := by
      intro ws; induction ws with
      | nil => intro st _ _ h; exact h
      | cons w tl ih =>
        intro st acc cl _; simp only [m2v2ScDeg2Spec]
        exact ih _ _ _ (rh89_sqzEfIter_st_size w.sqzK _)
    rw [hst wsWFin st20 ByteArray.empty cl2_2 hSt20Sz]; decide
  have hSplitSh : (shared.extract 384 shared.size).extract 0 192 = shared.extract 384 576 := by
    have := ba_extract_extract shared 384 shared.size 0 192 (by omega) (by omega)
    simpa only [Nat.add_zero] using this
  have hQ1TailSz : (q1Nonce8.extract 8 q1Nonce8.size).size = 0 := by
    rw [ba_size_extract q1Nonce8 8 q1Nonce8.size (by omega), hQ1NSz]; decide
  have hQ1Head : q1Nonce8.extract 0 8 = q1Nonce8 := by
    apply ba_ext; rw [ba_data_extract _ 0 8 (by decide)]
    apply Array.toList_inj.mp
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
    exact List.take_of_length_le (by change q1Nonce8.size ≤ 8; omega)
  have hQ1BlobDiv : (shared.extract 1081 (1081 + 4 * m1)).size / 4 = m1 := by
    rw [ba_size_extract shared 1081 (1081 + 4 * m1) (by omega)]; omega
  have hSharedTail : shared.extract 1137 shared.size = shared.extract 1137 1151 := by rw [hSharedSz]
  apply rt_cast_cost (c1 :=
    1+(1+(1+(1+((1+10)+
    (1+(1+(1+(1+(1+(1+(1+((1+6)+
    (1+(1+(1+(1+(1+(1+(1+(1+((1+(50+(m2v2ScDeg2Spec 0 wsWFin st20 cl2_2 ByteArray.empty).2.2))+
    (1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+16)+
    (1+(1+(1+(1+(1+((1+40)+
    (1+((1+(53+15*((shared.extract 1081 (1081+4*m1)).size/4)+22*((14+7)/8)+62*(14+if 14%8=0 then 0 else 1)))+
    (1+0)))))))))))))))))))))))))))))))))))))))))))))))))))) (by
      rw [hQ1BlobDiv, show (14 + 7) / 8 = 2 by decide, show (if 14 % 8 = 0 then 0 else 1) = 1 by decide]
      exact rh89_cost_ph10 (m2v2ScDeg2Spec 0 wsWFin st20 cl2_2 ByteArray.empty).2.2 m1)
  -- 517..529: 2 INPUTBC 5529 0xa7 (READ_FP_3072) 9 PICK CAT 4 ROLL SWAP 9 (OBS)
  apply rt_smallInt 2 hact (ip89 517 (by decide)) (by rw [fn89_op_c12 37 (by decide)]; rfl)
  apply rt_inputBytecode hcfg hact (ip89 518 (by decide)) (by rw [fn89_op_c12 38 (by decide)]; rfl) (fitsNum_small 2 (by decide)) hIn2 hIn2Sz.2
  apply rt_push (.direct 2) _ hcfg hact (ip89 519 (by decide)) (by rw [fn89_op_c12 39 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_5529]
  apply rt_push (.direct 1) _ hcfg hact (ip89 520 (by decide)) (by rw [fn89_op_c13 0 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn19_READ_FP_3072 hact (ip89 521 (by decide)) (by rw [fn89_op_c13 1 (by decide)]; rfl) hlkA7 decode_m2v2FnBody_19
    ⟨hcfg, rfl, rfl, rfl, inp2.unlockingBytecode, 5529, _, fitsNum_small 5529 (by decide), by omega, hIn2FpPref, rfl, rfl⟩
  apply rt_smallInt 9 hact (ip89 522 (by decide)) (by rw [fn89_op_c13 2 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 523 (by decide)) (by rw [fn89_op_c13 3 (by decide)]; rfl) (fitsNum_small 9 (by decide)) rfl
  apply rt_cat hcfg hact (ip89 524 (by decide)) (by rw [fn89_op_c13 4 (by decide)]; rfl) (by change (fpLo ++ fpHi).size ≤ 10000; rw [hFpBothSz]; decide)
  apply rt_smallInt 4 hact (ip89 525 (by decide)) (by rw [fn89_op_c13 5 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 526 (by decide)) (by rw [fn89_op_c13 6 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
  apply rt_swap hact (ip89 527 (by decide)) (by rw [fn89_op_c13 7 (by decide)]; rfl)
  apply rt_smallInt 9 hact (ip89 528 (by decide)) (by rw [fn89_op_c13 8 (by decide)]; rfl); rw [rh89_enc_small9]
  apply rt_invoke cert_m2v2_fn55_OBS hact (ip89 529 (by decide)) (by rw [fn89_op_c13 9 (by decide)]; rfl) hlk09 decode_m2v2FnBody_55
    ⟨hcfg, rfl, rfl, rfl, fpLo ++ fpHi, st19, _, by omega, rfl, rfl⟩
  -- 530..545: 0 8 SWAP SWAP 6 ROLL 3 0xa2 (SC_DEG2_WRAP) 384 SPLIT NIP 192 SPLIT DROP EQUALVERIFY
  apply rt_push .op0 ByteArray.empty hcfg hact (ip89 530 (by decide)) (by rw [fn89_op_c13 10 (by decide)]; rfl) (by decide) (by decide)
  apply rt_smallInt 8 hact (ip89 531 (by decide)) (by rw [fn89_op_c13 11 (by decide)]; rfl); rw [← hWsLen]
  apply rt_swap hact (ip89 532 (by decide)) (by rw [fn89_op_c13 12 (by decide)]; rfl)
  apply rt_swap hact (ip89 533 (by decide)) (by rw [fn89_op_c13 13 (by decide)]; rfl)
  apply rt_smallInt 6 hact (ip89 534 (by decide)) (by rw [fn89_op_c13 14 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 535 (by decide)) (by rw [fn89_op_c13 15 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
  apply rt_smallInt 3 hact (ip89 536 (by decide)) (by rw [fn89_op_c13 16 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip89 537 (by decide)) (by rw [fn89_op_c13 17 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn14_SC_DEG2_WRAP hact (ip89 538 (by decide)) (by rw [fn89_op_c13 18 (by decide)]; rfl) hlkA2 decode_m2v2FnBody_14
    ⟨hcfg, htbl, rfl, rfl, 3, 0, wsWFin, st20, q1Nonce8, shared, cl2_2, _, _,
     fitsNum_small 3 (by decide), fitsNum_small 0 (by decide), by omega, by omega, by omega,
     hCl22Can, hOkWFin, rfl, rfl, rfl, rfl, rfl⟩
  rw [hWsLen]
  apply rt_push (.direct 2) _ hcfg hact (ip89 539 (by decide)) (by rw [fn89_op_c13 19 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_384]
  apply rt_split hcfg hact (ip89 540 (by decide)) (by rw [fn89_op_c13 20 (by decide)]; rfl) (fitsNum_small 384 (by decide)) (by omega)
  apply rt_nip hact (ip89 541 (by decide)) (by rw [fn89_op_c13 21 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip89 542 (by decide)) (by rw [fn89_op_c13 22 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_192]
  apply rt_split hcfg hact (ip89 543 (by decide)) (by rw [fn89_op_c13 23 (by decide)]; rfl) (fitsNum_small 192 (by decide))
    (by rw [ba_size_extract shared 384 shared.size (by omega), hSharedSz]; decide)
  apply rt_drop hact (ip89 544 (by decide)) (by rw [fn89_op_c13 24 (by decide)]; rfl)
  rw [hSplitSh]
  apply rt_eqVerify hact (ip89 545 (by decide)) (by rw [fn89_op_c13 25 (by decide)]; rfl) hCh23Eq
  -- 546..568: 4 ROLL 8 SPLIT SIZE NIP NOT VERIFY 4 ROLL SWAP 32 0x19 (CHK_POW) 14 8388608 8 PICK 0xb7 (PARSE_T1) 0x1c (SQZ_Q) DROP
  apply rt_smallInt 4 hact (ip89 546 (by decide)) (by rw [fn89_op_c13 26 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 547 (by decide)) (by rw [fn89_op_c13 27 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
  apply rt_smallInt 8 hact (ip89 548 (by decide)) (by rw [fn89_op_c13 28 (by decide)]; rfl)
  apply rt_split hcfg hact (ip89 549 (by decide)) (by rw [fn89_op_c13 29 (by decide)]; rfl) (fitsNum_small 8 (by decide)) (by omega)
  apply rt_size hact (ip89 550 (by decide)) (by rw [fn89_op_c13 30 (by decide)]; rfl)
  rw [show (q1Nonce8.extract 8 q1Nonce8.size).data.size = 0 from hQ1TailSz]
  apply rt_nip hact (ip89 551 (by decide)) (by rw [fn89_op_c13 31 (by decide)]; rfl)
  apply rt_not hcfg hact (ip89 552 (by decide)) (by rw [fn89_op_c13 32 (by decide)]; rfl) (fitsNum_small 0 (by decide))
  apply rt_verify hact (ip89 553 (by decide)) (by rw [fn89_op_c13 33 (by decide)]; rfl)
    (by rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = Int.ofNat 1 by decide]; exact toBool_one_true)
  rw [hQ1Head]
  apply rt_smallInt 4 hact (ip89 554 (by decide)) (by rw [fn89_op_c13 34 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 555 (by decide)) (by rw [fn89_op_c13 35 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
  apply rt_swap hact (ip89 556 (by decide)) (by rw [fn89_op_c13 36 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip89 557 (by decide)) (by rw [fn89_op_c13 37 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_32]
  apply rt_push (.direct 1) _ hcfg hact (ip89 558 (by decide)) (by rw [fn89_op_c13 38 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn65_CHK_POW hact (ip89 559 (by decide)) (by rw [fn89_op_c13 39 (by decide)]; rfl) hlk19 decode_m2v2FnBody_65
    ⟨hcfg, rfl, rfl, rfl, 32, q1Nonce8, _, _, fitsNum_small 32 (by decide),
     by change (m2v2ScDeg2Spec 0 wsWFin st20 cl2_2 ByteArray.empty).2.1.1.size + 1 + q1Nonce8.size ≤ 10000; omega,
     hPow1, rfl, rfl⟩
  apply rt_smallInt 14 hact (ip89 560 (by decide)) (by rw [fn89_op_c14 0 (by decide)]; rfl)
  apply rt_push (.direct 4) _ hcfg hact (ip89 561 (by decide)) (by rw [fn89_op_c14 1 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_8388608]
  apply rt_smallInt 8 hact (ip89 562 (by decide)) (by rw [fn89_op_c14 2 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 563 (by decide)) (by rw [fn89_op_c14 3 (by decide)]; rfl) (fitsNum_small 8 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 564 (by decide)) (by rw [fn89_op_c14 4 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn35_PARSE_T1_QLIST hact (ip89 565 (by decide)) (by rw [fn89_op_c14 5 (by decide)]; rfl) hlkB7 decode_m2v2FnBody_35
    ⟨hcfg, htbl, rfl, rfl, rfl, shared, m1, _, by omega, hm1Lo, hm1Hi, hm1Dec, hm1Pad, rfl, rfl⟩
  rw [hSharedTail]
  apply rt_push (.direct 1) _ hcfg hact (ip89 566 (by decide)) (by rw [fn89_op_c14 6 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn68_SQZ_Q_VERIFY hact (ip89 567 (by decide)) (by rw [fn89_op_c14 7 (by decide)]; rfl) hlk1C decode_m2v2FnBody_68
    ⟨hcfg, rfl, rfl, _, shared.extract 1081 (1081 + 4 * m1), shared.extract 1137 1151, 14, 8388608, _, hSqzQ1, rfl, rfl, rfl⟩
  apply rt_drop hact (ip89 568 (by decide)) (by rw [fn89_op_c14 8 (by decide)]; rfl)
  exact runsTo_refl _

/-! ## Section 6: Phase 11 (`ip = 569..678`) — Final WHIR Equation & Acceptance -/

theorem fn89_phase11 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (inp1 inp4 inp6 : TxInput) (cl2_3 mleHi : EF3) (witPartB lo128B shared fpHi : ByteArray) (alt : List ByteArray)
    (hIn1 : tx.inputs[1]? = some inp1) (hIn1Sz : 8932 ≤ inp1.unlockingBytecode.size ∧ inp1.unlockingBytecode.size ≤ 10000)
    (hIn1Pref : inp1.unlockingBytecode.extract 8907 8908 = ByteArray.mk #[0x18])
    (hIn4 : tx.inputs[4]? = some inp4) (hIn4Sz : 403 ≤ inp4.unlockingBytecode.size ∧ inp4.unlockingBytecode.size ≤ 10000)
    (hIn4Pref : inp4.unlockingBytecode.extract 0 3 = ByteArray.mk #[0x4d, 0x90, 0x01])
    (hIn6 : tx.inputs[6]? = some inp6) (hIn6Sz : 250 ≤ inp6.unlockingBytecode.size ∧ inp6.unlockingBytecode.size ≤ 10000)
    (hIn6Pref : inp6.unlockingBytecode.extract 0 2 = ByteArray.mk #[0x4c, 0xf8])
    (hCl23Can : cl2_3.canonical) (hWitSz : witPartB.size = 24) (hLoSz : lo128B.size = 24)
    (hSharedSz : shared.size = 1151) (hFpHiSz : fpHi.size = 3072)
    (hWitCan : (decodeEF3_24 witPartB).canonical)
    (hAux1Can : (decodeEF3_24 (inp1.unlockingBytecode.extract 8908 8932)).canonical)
    (hOodZCan : (decodeEF3_24 (shared.extract 936 960)).canonical)
    (hZs12Can : ∀ i < 12, (decodeEF3_24 ((shared.extract 288 576).extract (24 * i) (24 * (i + 1)))).canonical)
    (hGam1Can : (decodeEF3_24 (shared.extract 960 984)).canonical)
    (hSumWACan : (decodeEF3_24 ((inp4.unlockingBytecode.extract 3 403).extract 24 48)).canonical)
    (hSumWBCan : (decodeEF3_24 (inp6.unlockingBytecode.extract 2 26)).canonical)
    (hFpHiCan : ∀ i < 128, (decodeEF3_24 (fpHi.extract (24 * i) (24 * (i + 1)))).canonical)
    (hAlpFin7Can : ∀ i < 7, (decodeEF3_24 ((shared.extract 384 552).extract (24 * i) (24 * (i + 1)))).canonical)
    (hAlpFinLastCan : (decodeEF3_24 (shared.extract 552 576)).canonical)
    (hLoCan : (decodeEF3_24 lo128B).canonical)
    (hMleEval : evalMleEF3 (decodeEF3List (shared.extract 384 552) 7) (decodeEF3List fpHi 128) = [mleHi])
    (hMleHiCan : mleHi.canonical)
    (hFinalEq :
      let witPart := decodeEF3_24 witPartB
      let aux24Mask := decodeEF3_24 (inp1.unlockingBytecode.extract 8908 8932)
      let oodZ := decodeEF3_24 (shared.extract 936 960)
      let eqPow := m2v2EqPowSpec oodZ (m2v2DecodeEF3Slice (shared.extract 288 576) 0 12)
      let gam1 := decodeEF3_24 (shared.extract 960 984)
      let sumWA := decodeEF3_24 ((inp4.unlockingBytecode.extract 3 403).extract 24 48)
      let sumWB := decodeEF3_24 (inp6.unlockingBytecode.extract 2 26)
      let wTotal := EF3.add (EF3.add (EF3.add (EF3.add witPart aux24Mask) (EF3.mul eqPow gam1)) sumWA) sumWB
      let fFin := EF3.add (EF3.mul mleHi (decodeEF3_24 (shared.extract 552 576))) (decodeEF3_24 lo128B)
      EF3.mul wTotal fFin = cl2_3) :
    RunsTo 12313
      { ops := m2v2FnOps_89, ip := 569, codeSep := cs,
        stack := [encodeScriptNum cl2_3.c2, encodeScriptNum cl2_3.c1, encodeScriptNum cl2_3.c0,
                  witPartB, lo128B, shared, fpHi],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 678, codeSep := cs,
        stack := [encodeScriptNum (Int.ofNat 1)],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk16 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_61
  have hlkAB := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_23
  have hlkB5 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_33
  have hlk9E := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_10
  have hlk27 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_76
  have hlk23 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_74
  have hlk11 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_56
  have hlk12 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_57
  have hlkA8 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_20
  have hlk97 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_3
  have hlk22 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_75
  have hlk96 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_2
  have hlk17 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_62
  have hIn1TailSz : (inp1.unlockingBytecode.extract 8907 inp1.unlockingBytecode.size).size = inp1.unlockingBytecode.size - 8907 := by
    rw [ba_size_extract _ 8907 _ (by omega)]; omega
  have hIn1Pref' : (inp1.unlockingBytecode.extract 8907 inp1.unlockingBytecode.size).extract 0 1 = ByteArray.mk #[0x18] := by
    have h := ba_extract_extract inp1.unlockingBytecode 8907 inp1.unlockingBytecode.size 0 1 (by omega) (by omega)
    rw [Nat.zero_add, Nat.add_zero, show 8907 + 1 = 8908 by omega] at h
    exact h.trans hIn1Pref
  have hIn1MidEq : (inp1.unlockingBytecode.extract 8907 inp1.unlockingBytecode.size).extract 1
      (inp1.unlockingBytecode.extract 8907 inp1.unlockingBytecode.size).size = inp1.unlockingBytecode.extract 8908 inp1.unlockingBytecode.size := by
    rw [hIn1TailSz]
    have h := ba_extract_extract inp1.unlockingBytecode 8907 inp1.unlockingBytecode.size 1 (inp1.unlockingBytecode.size - 8908) (by omega) (by omega)
    rw [show 1 + (inp1.unlockingBytecode.size - 8908) = inp1.unlockingBytecode.size - 8907 by omega,
        show 8907 + 1 = 8908 by omega,
        show 8908 + (inp1.unlockingBytecode.size - 8908) = inp1.unlockingBytecode.size by omega] at h
    exact h
  have hIn1Mask : (inp1.unlockingBytecode.extract 8908 inp1.unlockingBytecode.size).extract 0 24 = inp1.unlockingBytecode.extract 8908 8932 := by
    have h := ba_extract_extract inp1.unlockingBytecode 8908 inp1.unlockingBytecode.size 0 24 (by omega) (by omega)
    rw [Nat.zero_add, Nat.add_zero, show 8908 + 24 = 8932 by omega] at h
    exact h
  have hIn1MaskSz : (inp1.unlockingBytecode.extract 8908 8932).size = 24 := by rw [ba_size_extract _ 8908 8932 (by omega)]; omega
  have hOodZSz : (shared.extract 936 960).size = 24 := by rw [ba_size_extract _ 936 960 (by omega), hSharedSz]; omega
  have hZs12Sz : (shared.extract 288 576).size = 288 := by rw [ba_size_extract _ 288 576 (by omega), hSharedSz]; omega
  have hGam1Sz : (shared.extract 960 984).size = 24 := by rw [ba_size_extract _ 960 984 (by omega), hSharedSz]; omega
  have hOut4Sz : (inp4.unlockingBytecode.extract 3 403).size = 400 := by rw [ba_size_extract _ 3 403 (by decide)]; omega
  have hSumWASz : ((inp4.unlockingBytecode.extract 3 403).extract 24 48).size = 24 := by rw [ba_size_extract _ 24 48 (by decide), hOut4Sz]; decide
  have hSumWBSz : (inp6.unlockingBytecode.extract 2 26).size = 24 := by rw [ba_size_extract _ 2 26 (by decide)]; omega
  have hSplitAlp7 : (shared.extract 384 shared.size).extract 0 168 = shared.extract 384 552 := by
    have := ba_extract_extract shared 384 shared.size 0 168 (by omega) (by omega)
    simpa only [Nat.add_zero] using this
  have hAlp7Sz : (shared.extract 384 552).size = 168 := by rw [ba_size_extract _ 384 552 (by decide), hSharedSz]; decide
  have hAlpLastSz : (shared.extract 552 576).size = 24 := by rw [ba_size_extract _ 552 576 (by decide), hSharedSz]; decide
  let witPart := decodeEF3_24 witPartB
  let aux24Mask := decodeEF3_24 (inp1.unlockingBytecode.extract 8908 8932)
  let oodZ := decodeEF3_24 (shared.extract 936 960)
  let eqPow := m2v2EqPowSpec oodZ (m2v2DecodeEF3Slice (shared.extract 288 576) 0 12)
  let gam1 := decodeEF3_24 (shared.extract 960 984)
  let sumWA := decodeEF3_24 ((inp4.unlockingBytecode.extract 3 403).extract 24 48)
  let sumWB := decodeEF3_24 (inp6.unlockingBytecode.extract 2 26)
  let wTotal := EF3.add (EF3.add (EF3.add (EF3.add witPart aux24Mask) (EF3.mul eqPow gam1)) sumWA) sumWB
  let fFin := EF3.add (EF3.mul mleHi (decodeEF3_24 (shared.extract 552 576))) (decodeEF3_24 lo128B)
  have hFinPkEq : encodeEF3_24 (EF3.mul wTotal fFin) = encodeEF3_24 cl2_3 := congrArg encodeEF3_24 hFinalEq
  have hPartA : RunsTo 2379
      { ops := m2v2FnOps_89, ip := 569, codeSep := cs,
        stack := [encodeScriptNum cl2_3.c2, encodeScriptNum cl2_3.c1, encodeScriptNum cl2_3.c0,
                  witPartB, lo128B, shared, fpHi],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 624, codeSep := cs,
        stack := [encodeScriptNum wTotal.c2, encodeScriptNum wTotal.c1, encodeScriptNum wTotal.c0,
                  encodeScriptNum cl2_3.c2, encodeScriptNum cl2_3.c1, encodeScriptNum cl2_3.c0,
                  lo128B, shared, fpHi],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 :=
      1+(1+(1+((1+24)+
      (1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+44)+
      (1+(1+(1+(1+((1+5)+
      (1+(1+((1+7)+
      (1+((1+(60+165*12))+
      (1+(1+(1+(1+((1+5)+
      (1+((1+16)+
      (1+((1+52)+
      (1+((1+16)+
      (1+((1+10)+
      (1+(1+((1+5)+
      (1+((1+44)+
      (1+((1+12)+
      (1+(1+((1+44)+0))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by omega)
    -- 569..572: 3 ROLL 0x16 (UNP_EF witPartB)
    apply rt_smallInt 3 hact (ip89 569 (by decide)) (by rw [fn89_op_c14 9 (by decide)]; rfl)
    apply rt_roll hcfg hact (ip89 570 (by decide)) (by rw [fn89_op_c14 10 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (ip89 571 (by decide)) (by rw [fn89_op_c14 11 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn61_UNP_EF hact (ip89 572 (by decide)) (by rw [fn89_op_c14 12 (by decide)]; rfl) hlk16 decode_m2v2FnBody_61
      ⟨hcfg, rfl, rfl, rfl, witPartB, _, hWitSz, hWitCan, rfl, rfl⟩
    -- 573..590: ROT ROT ROT 1 INPUTBC 8907 SPLIT NIP 1 SPLIT SWAP 0x18 EQV 24 SPLIT DROP 0xab (UNP_ADDE aux24Mask)
    apply rt_rot hact (ip89 573 (by decide)) (by rw [fn89_op_c14 13 (by decide)]; rfl)
    apply rt_rot hact (ip89 574 (by decide)) (by rw [fn89_op_c14 14 (by decide)]; rfl)
    apply rt_rot hact (ip89 575 (by decide)) (by rw [fn89_op_c14 15 (by decide)]; rfl)
    apply rt_smallInt 1 hact (ip89 576 (by decide)) (by rw [fn89_op_c14 16 (by decide)]; rfl)
    apply rt_inputBytecode hcfg hact (ip89 577 (by decide)) (by rw [fn89_op_c14 17 (by decide)]; rfl) (fitsNum_small 1 (by decide)) hIn1 hIn1Sz.2
    apply rt_push (.direct 2) _ hcfg hact (ip89 578 (by decide)) (by rw [fn89_op_c14 18 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_8907]
    apply rt_split hcfg hact (ip89 579 (by decide)) (by rw [fn89_op_c14 19 (by decide)]; rfl) (fitsNum_small 8907 (by decide)) (by omega)
    apply rt_nip hact (ip89 580 (by decide)) (by rw [fn89_op_c14 20 (by decide)]; rfl)
    apply rt_smallInt 1 hact (ip89 581 (by decide)) (by rw [fn89_op_c14 21 (by decide)]; rfl)
    apply rt_split hcfg hact (ip89 582 (by decide)) (by rw [fn89_op_c14 22 (by decide)]; rfl) (fitsNum_small 1 (by decide)) (by omega)
    apply rt_swap hact (ip89 583 (by decide)) (by rw [fn89_op_c14 23 (by decide)]; rfl)
    apply rt_push (.direct 1) _ hcfg hact (ip89 584 (by decide)) (by rw [fn89_op_c14 24 (by decide)]; rfl) (by decide) (by decide)
    apply rt_eqVerify hact (ip89 585 (by decide)) (by rw [fn89_op_c14 25 (by decide)]; rfl) hIn1Pref'
    rw [hIn1MidEq]
    apply rt_push (.direct 1) _ hcfg hact (ip89 586 (by decide)) (by rw [fn89_op_c14 26 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_24]
    apply rt_split hcfg hact (ip89 587 (by decide)) (by rw [fn89_op_c14 27 (by decide)]; rfl) (fitsNum_small 24 (by decide))
      (by rw [ba_size_extract _ 8908 _ (by omega)]; omega)
    apply rt_drop hact (ip89 588 (by decide)) (by rw [fn89_op_c14 28 (by decide)]; rfl)
    rw [hIn1Mask]
    apply rt_push (.direct 1) _ hcfg hact (ip89 589 (by decide)) (by rw [fn89_op_c14 29 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn23_UNP_ADDE hact (ip89 590 (by decide)) (by rw [fn89_op_c14 30 (by decide)]; rfl) hlkAB decode_m2v2FnBody_23
      ⟨hcfg, htbl, rfl, rfl, rfl, inp1.unlockingBytecode.extract 8908 8932, witPart, _, hIn1MaskSz, hAux1Can, hWitCan, rfl, rfl⟩
    -- 591..611: 7 PICK 936 0xb5 (oodZ) 8 0x9e (shared[288..576)) 0x27 (EQ_POW_LOOP) 10 PICK 960 0xb5 (gam1) 0x23 (UNPF_FAST) 0x11 (MULE) 0x12 (ADDE)
    apply rt_smallInt 7 hact (ip89 591 (by decide)) (by rw [fn89_op_c14 31 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip89 592 (by decide)) (by rw [fn89_op_c14 32 (by decide)]; rfl) (fitsNum_small 7 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (ip89 593 (by decide)) (by rw [fn89_op_c14 33 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_936]
    apply rt_push (.direct 1) _ hcfg hact (ip89 594 (by decide)) (by rw [fn89_op_c14 34 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (ip89 595 (by decide)) (by rw [fn89_op_c14 35 (by decide)]; rfl) hlkB5 decode_m2v2FnBody_33
      ⟨hcfg, rfl, rfl, rfl, 936, shared, _, fitsNum_small 936 (by decide), by omega, rfl, rfl⟩
    apply rt_smallInt 8 hact (ip89 596 (by decide)) (by rw [fn89_op_c14 36 (by decide)]; rfl)
    apply rt_push (.direct 1) _ hcfg hact (ip89 597 (by decide)) (by rw [fn89_op_c14 37 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn10_PICK_SLICE_288_288 hact (ip89 598 (by decide)) (by rw [fn89_op_c14 38 (by decide)]; rfl) hlk9E decode_m2v2FnBody_10
      ⟨hcfg, rfl, rfl, rfl, 8, shared, _, fitsNum_small 8 (by decide), rfl, by omega, rfl, rfl⟩
    apply rt_push (.direct 1) _ hcfg hact (ip89 599 (by decide)) (by rw [fn89_op_c14 39 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn76_EQ_POW_LOOP hact (ip89 600 (by decide)) (by rw [fn89_op_c15 0 (by decide)]; rfl) hlk27 decode_m2v2FnBody_76
      ⟨hcfg, htbl, rfl, rfl, 12, shared.extract 288 576, shared.extract 936 960, _,
       by decide, hZs12Sz, by omega, hOodZSz, hOodZCan, hZs12Can, rfl, rfl, rfl⟩
    apply rt_smallInt 10 hact (ip89 601 (by decide)) (by rw [fn89_op_c15 1 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip89 602 (by decide)) (by rw [fn89_op_c15 2 (by decide)]; rfl) (fitsNum_small 10 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (ip89 603 (by decide)) (by rw [fn89_op_c15 3 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_960]
    apply rt_push (.direct 1) _ hcfg hact (ip89 604 (by decide)) (by rw [fn89_op_c15 4 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (ip89 605 (by decide)) (by rw [fn89_op_c15 5 (by decide)]; rfl) hlkB5 decode_m2v2FnBody_33
      ⟨hcfg, rfl, rfl, rfl, 960, shared, _, fitsNum_small 960 (by decide), by omega, rfl, rfl⟩
    apply rt_push (.direct 1) _ hcfg hact (ip89 606 (by decide)) (by rw [fn89_op_c15 6 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn74_UNPF_FAST hact (ip89 607 (by decide)) (by rw [fn89_op_c15 7 (by decide)]; rfl) hlk23 decode_m2v2FnBody_74
      ⟨hcfg, rfl, rfl, rfl, shared.extract 960 984, _, hGam1Sz, rfl, rfl⟩
    apply rt_push (.direct 1) _ hcfg hact (ip89 608 (by decide)) (by rw [fn89_op_c15 8 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn56_MULE hact (ip89 609 (by decide)) (by rw [fn89_op_c15 9 (by decide)]; rfl) hlk11 decode_m2v2FnBody_56
      ⟨hcfg, htbl, rfl, rfl, rfl, eqPow, gam1, _, rh89_eqPow_canon _ _, hGam1Can, rfl, rfl⟩
    apply rt_push (.direct 1) _ hcfg hact (ip89 610 (by decide)) (by rw [fn89_op_c15 10 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn57_ADDE hact (ip89 611 (by decide)) (by rw [fn89_op_c15 11 (by decide)]; rfl) hlk12 decode_m2v2FnBody_57
      ⟨hcfg, rfl, rfl, rfl, EF3.add witPart aux24Mask, EF3.mul eqPow gam1, _, rh89_ef3_add_canon _ _, rh89_ef3_mul_canon _ _, rfl, rfl⟩
    -- 612..623: 0xa8 (IN4) 24 0xb5 (sumWA) 0xab (ADDE) 0x97 (IN6) DROP 0xab (ADDE sumWB)
    apply rt_push (.direct 1) _ hcfg hact (ip89 612 (by decide)) (by rw [fn89_op_c15 12 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn20_READ_IN4_T0A_OUT hact (ip89 613 (by decide)) (by rw [fn89_op_c15 13 (by decide)]; rfl) hlkA8 decode_m2v2FnBody_20
      ⟨hcfg, rfl, rfl, rfl, inp4, _, hIn4, hIn4Sz.1, hIn4Sz.2, hIn4Pref, rfl, rfl⟩
    apply rt_push (.direct 1) _ hcfg hact (ip89 614 (by decide)) (by rw [fn89_op_c15 14 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_24]
    apply rt_push (.direct 1) _ hcfg hact (ip89 615 (by decide)) (by rw [fn89_op_c15 15 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (ip89 616 (by decide)) (by rw [fn89_op_c15 16 (by decide)]; rfl) hlkB5 decode_m2v2FnBody_33
      ⟨hcfg, rfl, rfl, rfl, 24, inp4.unlockingBytecode.extract 3 403, _, fitsNum_small 24 (by decide), by omega, rfl, rfl⟩
    apply rt_push (.direct 1) _ hcfg hact (ip89 617 (by decide)) (by rw [fn89_op_c15 17 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn23_UNP_ADDE hact (ip89 618 (by decide)) (by rw [fn89_op_c15 18 (by decide)]; rfl) hlkAB decode_m2v2FnBody_23
      ⟨hcfg, htbl, rfl, rfl, rfl, (inp4.unlockingBytecode.extract 3 403).extract 24 48,
       EF3.add (EF3.add witPart aux24Mask) (EF3.mul eqPow gam1), _, hSumWASz, hSumWACan, rh89_ef3_add_canon _ _, rfl, rfl⟩
    apply rt_push (.direct 1) _ hcfg hact (ip89 619 (by decide)) (by rw [fn89_op_c15 19 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn3_READ_IN6_T1A_OUT hact (ip89 620 (by decide)) (by rw [fn89_op_c15 20 (by decide)]; rfl) hlk97 decode_m2v2FnBody_3
      ⟨hcfg, rfl, rfl, rfl, inp6, _, hIn6, hIn6Sz.1, hIn6Sz.2, hIn6Pref, rfl, rfl⟩
    apply rt_drop hact (ip89 621 (by decide)) (by rw [fn89_op_c15 21 (by decide)]; rfl)
    apply rt_push (.direct 1) _ hcfg hact (ip89 622 (by decide)) (by rw [fn89_op_c15 22 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn23_UNP_ADDE hact (ip89 623 (by decide)) (by rw [fn89_op_c15 23 (by decide)]; rfl) hlkAB decode_m2v2FnBody_23
      ⟨hcfg, htbl, rfl, rfl, rfl, inp6.unlockingBytecode.extract 2 26,
       EF3.add (EF3.add (EF3.add witPart aux24Mask) (EF3.mul eqPow gam1)) sumWA, _,
       hSumWBSz, hSumWBCan, rh89_ef3_add_canon _ _, rfl, rfl⟩
    exact runsTo_refl _
  have hPartB : RunsTo 9934
      { ops := m2v2FnOps_89, ip := 624, codeSep := cs,
        stack := [encodeScriptNum wTotal.c2, encodeScriptNum wTotal.c1, encodeScriptNum wTotal.c0,
                  encodeScriptNum cl2_3.c2, encodeScriptNum cl2_3.c1, encodeScriptNum cl2_3.c0,
                  lo128B, shared, fpHi],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 678, codeSep := cs,
        stack := [encodeScriptNum (Int.ofNat 1)],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 :=
      1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+(63+93*(7-1)+565*2^(7-3)))+
      (1+(1+(1+(1+(1+(1+(1+((1+5)+
      (1+((1+16)+
      (1+((1+52)+
      (1+(1+(1+(1+(1+(1+((1+44)+
      (1+((1+10)+
      (1+(1+(1+((1+52)+
      (1+((1+20)+
      (1+(1+(1+(1+(1+(1+(1+((1+20)+
      (1+(1+(1+(1+(1+(1+(1+0)))))))))))))))))))))))))))))))))))))))))))))))))))))) (by omega)
    -- 624..654: 8 ROLL 8 PICK 384 SPLIT NIP 168 SPLIT DROP 0x22 (EVAL_MLE_64) ROT ROT ROT 10 ROLL 552 0xb5 0x23 0x11 ROT ROT ROT 9 ROLL 0xab (lo128)
    apply rt_smallInt 8 hact (ip89 624 (by decide)) (by rw [fn89_op_c15 24 (by decide)]; rfl)
    apply rt_roll hcfg hact (ip89 625 (by decide)) (by rw [fn89_op_c15 25 (by decide)]; rfl) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (ip89 626 (by decide)) (by rw [fn89_op_c15 26 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip89 627 (by decide)) (by rw [fn89_op_c15 27 (by decide)]; rfl) (fitsNum_small 8 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (ip89 628 (by decide)) (by rw [fn89_op_c15 28 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_384]
    apply rt_split hcfg hact (ip89 629 (by decide)) (by rw [fn89_op_c15 29 (by decide)]; rfl) (fitsNum_small 384 (by decide)) (by omega)
    apply rt_nip hact (ip89 630 (by decide)) (by rw [fn89_op_c15 30 (by decide)]; rfl)
    apply rt_push (.direct 2) _ hcfg hact (ip89 631 (by decide)) (by rw [fn89_op_c15 31 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_168]
    apply rt_split hcfg hact (ip89 632 (by decide)) (by rw [fn89_op_c15 32 (by decide)]; rfl) (fitsNum_small 168 (by decide))
      (by rw [ba_size_extract shared 384 shared.size (by omega), hSharedSz]; decide)
    apply rt_drop hact (ip89 633 (by decide)) (by rw [fn89_op_c15 33 (by decide)]; rfl)
    rw [hSplitAlp7]
    apply rt_push (.direct 1) _ hcfg hact (ip89 634 (by decide)) (by rw [fn89_op_c15 34 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn75_EVAL_MLE_64 hact (ip89 635 (by decide)) (by rw [fn89_op_c15 35 (by decide)]; rfl) hlk22 decode_m2v2FnBody_75
      ⟨hcfg, htbl, rfl, rfl, 7, fpHi, shared.extract 384 552, mleHi, _,
       by decide, by decide, hFpHiSz, hAlp7Sz, hFpHiCan, hAlpFin7Can, hMleEval, rfl, rfl, rfl⟩
    apply rt_rot hact (ip89 636 (by decide)) (by rw [fn89_op_c15 36 (by decide)]; rfl)
    apply rt_rot hact (ip89 637 (by decide)) (by rw [fn89_op_c15 37 (by decide)]; rfl)
    apply rt_rot hact (ip89 638 (by decide)) (by rw [fn89_op_c15 38 (by decide)]; rfl)
    apply rt_smallInt 10 hact (ip89 639 (by decide)) (by rw [fn89_op_c15 39 (by decide)]; rfl)
    apply rt_roll hcfg hact (ip89 640 (by decide)) (by rw [fn89_op_c16 0 (by decide)]; rfl) (fitsNum_small 10 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (ip89 641 (by decide)) (by rw [fn89_op_c16 1 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_552]
    apply rt_push (.direct 1) _ hcfg hact (ip89 642 (by decide)) (by rw [fn89_op_c16 2 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (ip89 643 (by decide)) (by rw [fn89_op_c16 3 (by decide)]; rfl) hlkB5 decode_m2v2FnBody_33
      ⟨hcfg, rfl, rfl, rfl, 552, shared, _, fitsNum_small 552 (by decide), by omega, rfl, rfl⟩
    apply rt_push (.direct 1) _ hcfg hact (ip89 644 (by decide)) (by rw [fn89_op_c16 4 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn74_UNPF_FAST hact (ip89 645 (by decide)) (by rw [fn89_op_c16 5 (by decide)]; rfl) hlk23 decode_m2v2FnBody_74
      ⟨hcfg, rfl, rfl, rfl, shared.extract 552 576, _, hAlpLastSz, rfl, rfl⟩
    apply rt_push (.direct 1) _ hcfg hact (ip89 646 (by decide)) (by rw [fn89_op_c16 6 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn56_MULE hact (ip89 647 (by decide)) (by rw [fn89_op_c16 7 (by decide)]; rfl) hlk11 decode_m2v2FnBody_56
      ⟨hcfg, htbl, rfl, rfl, rfl, mleHi, decodeEF3_24 (shared.extract 552 576), _, hMleHiCan, hAlpFinLastCan, rfl, rfl⟩
    apply rt_rot hact (ip89 648 (by decide)) (by rw [fn89_op_c16 8 (by decide)]; rfl)
    apply rt_rot hact (ip89 649 (by decide)) (by rw [fn89_op_c16 9 (by decide)]; rfl)
    apply rt_rot hact (ip89 650 (by decide)) (by rw [fn89_op_c16 10 (by decide)]; rfl)
    apply rt_smallInt 9 hact (ip89 651 (by decide)) (by rw [fn89_op_c16 11 (by decide)]; rfl)
    apply rt_roll hcfg hact (ip89 652 (by decide)) (by rw [fn89_op_c16 12 (by decide)]; rfl) (fitsNum_small 9 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (ip89 653 (by decide)) (by rw [fn89_op_c16 13 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn23_UNP_ADDE hact (ip89 654 (by decide)) (by rw [fn89_op_c16 14 (by decide)]; rfl) hlkAB decode_m2v2FnBody_23
      ⟨hcfg, htbl, rfl, rfl, rfl, lo128B, EF3.mul mleHi (decodeEF3_24 (shared.extract 552 576)), _,
       hLoSz, hLoCan, rh89_ef3_mul_canon _ _, rfl, rfl⟩
    -- 655..677: 0x96 (ROLL5_5X) 5 ROLL 0x11 (MULE) 0x17 (PK_EF) 3 ROLL ×3 0x17 (PK_EF) SWAP SWAP EQV DEPTH NOT VERIFY 1
    apply rt_push (.direct 1) _ hcfg hact (ip89 655 (by decide)) (by rw [fn89_op_c16 15 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn2_ROLL5_5X hact (ip89 656 (by decide)) (by rw [fn89_op_c16 16 (by decide)]; rfl) hlk96 decode_m2v2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, _, _, _, _, _, _, _, rfl, rfl⟩
    apply rt_smallInt 5 hact (ip89 657 (by decide)) (by rw [fn89_op_c16 17 (by decide)]; rfl)
    apply rt_roll hcfg hact (ip89 658 (by decide)) (by rw [fn89_op_c16 18 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (ip89 659 (by decide)) (by rw [fn89_op_c16 19 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn56_MULE hact (ip89 660 (by decide)) (by rw [fn89_op_c16 20 (by decide)]; rfl) hlk11 decode_m2v2FnBody_56
      ⟨hcfg, htbl, rfl, rfl, rfl, wTotal, fFin, _, rh89_ef3_add_canon _ _, rh89_ef3_add_canon _ _, rfl, rfl⟩
    apply rt_push (.direct 1) _ hcfg hact (ip89 661 (by decide)) (by rw [fn89_op_c16 21 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn62_PK_EF hact (ip89 662 (by decide)) (by rw [fn89_op_c16 22 (by decide)]; rfl) hlk17 decode_m2v2FnBody_62
      ⟨hcfg, rfl, rfl, rfl, EF3.mul wTotal fFin, _, rh89_ef3_mul_canon _ _, rfl, rfl⟩
    apply rt_smallInt 3 hact (ip89 663 (by decide)) (by rw [fn89_op_c16 23 (by decide)]; rfl)
    apply rt_roll hcfg hact (ip89 664 (by decide)) (by rw [fn89_op_c16 24 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 3 hact (ip89 665 (by decide)) (by rw [fn89_op_c16 25 (by decide)]; rfl)
    apply rt_roll hcfg hact (ip89 666 (by decide)) (by rw [fn89_op_c16 26 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 3 hact (ip89 667 (by decide)) (by rw [fn89_op_c16 27 (by decide)]; rfl)
    apply rt_roll hcfg hact (ip89 668 (by decide)) (by rw [fn89_op_c16 28 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (ip89 669 (by decide)) (by rw [fn89_op_c16 29 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn62_PK_EF hact (ip89 670 (by decide)) (by rw [fn89_op_c16 30 (by decide)]; rfl) hlk17 decode_m2v2FnBody_62
      ⟨hcfg, rfl, rfl, rfl, cl2_3, _, hCl23Can, rfl, rfl⟩
    apply rt_swap hact (ip89 671 (by decide)) (by rw [fn89_op_c16 31 (by decide)]; rfl)
    apply rt_swap hact (ip89 672 (by decide)) (by rw [fn89_op_c16 32 (by decide)]; rfl)
    apply rt_eqVerify hact (ip89 673 (by decide)) (by rw [fn89_op_c16 33 (by decide)]; rfl) hFinPkEq
    apply rt_depth hact (ip89 674 (by decide)) (by rw [fn89_op_c16 34 (by decide)]; rfl)
    apply rt_not hcfg hact (ip89 675 (by decide)) (by rw [fn89_op_c16 35 (by decide)]; rfl) (fitsNum_small 0 (by decide))
    apply rt_verify hact (ip89 676 (by decide)) (by rw [fn89_op_c16 36 (by decide)]; rfl)
      (by rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = Int.ofNat 1 by decide]; exact toBool_one_true)
    apply rt_smallInt 1 hact (ip89 677 (by decide)) (by rw [fn89_op_c16 37 (by decide)]; rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans hPartA hPartB)

/-! ## Section 7: Top-Level `ROLE_HEAD` (`m2v2FnBody_89`, IN 0 `HEAD+FP1`) Certification -/

/-- **Full Separate-Spec CashVM Certification of `m2v2FnBody_89` (`ROLE_HEAD`, `0x35`, 678 ops, IN 0 `HEAD+FP1`):**
    On any transaction and witness satisfying `M2V2RoleHeadValid tx nfBytes proofHead fpHi shared w`,
    the shipped 678-op `m2v2FnOps_89` executes cleanly to `[encodeScriptNum 1]` (draining all
    4 inputs and verifying every Fiat-Shamir challenge, BCH-2026 output commitment, cross-input
    binding to IN 1..IN 6, all 4 PoW grinds, all 4 sumchecks, both query verifiers, and both
    terminal equations), AND satisfies `WhirM2V2RoleHeadValid tx nfBytes proofHead fpHi shared`! -/
theorem cert_m2v2_fn89_ROLE_HEAD (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (nfBytes proofHead fpHi shared : ByteArray) (w : M2V2RoleHeadWitness) (alt : List ByteArray)
    (hVal : M2V2RoleHeadValid tx nfBytes proofHead fpHi shared w) :
    (∃ cost,
      RunsTo cost
        { ops := m2v2FnOps_89, ip := 0, codeSep := cs,
          stack := [shared, fpHi, proofHead, nfBytes], altStack := alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_89, ip := m2v2FnOps_89.size, codeSep := cs,
          stack := [encodeScriptNum (Int.ofNat 1)], altStack := alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) ∧
    WhirM2V2RoleHeadValid tx nfBytes proofHead fpHi shared := by
  rcases hVal with ⟨hNfSz, hPheadSz, hFpHiSz, hSharedSz, hPheadEq,
    hRt0Sz, hG0Sz, hColSz, hG0ESz, hRt1Sz, hOodYSz, hQ0NSz, hQ1NSz,
    hKsRzcLen, hWsDeg9Len, hWsW0Len, hWsW1Len, hWsWFinLen,
    hOutPos, hOutLt, hOkAll, hTotSz,
    hIn1, hIn1Lo, hIn1Hi, hIn1Pref,
    hIn2, hIn2Lo, hIn2Hi, hIn2Pref, hIn2FpPref,
    hIn3, hIn3Lo, hIn3Hi, hIn3Pref,
    hIn4, hIn4Lo, hIn4Hi, hIn4Pref,
    hIn5, hIn5Lo, hIn5Hi, hIn5Pref,
    hIn6, hIn6Lo, hIn6Hi, hIn6Pref,
    hRt0Eq, hSqzGamLu, hGamLuEq, hSqzBetLu, hBetLuEq, hSt3Eq,
    hSqzAlpAir, hAlpAirEq, hOkRzc, hSqzBetZc, hBetZcEq,
    hSLeafCan, hG0Can, hOkDeg9, hCh9Eq, hRLfCan, hCh9Can,
    hAirCan, hLeafCan, hG0ECan, hZcEq,
    hSqzGamCol, hGamColEq, hSqzEta, hEtaEq, hColCan, hGkrCan,
    hOkW0, hCh21Eq, hRt1Eq, hSqzOodZ, hOodZEq, hPow0,
    hm0Lo, hm0Hi, hm0Dec, hm0Pad, hSqzQ0, hSqzGam1, hGam1Eq,
    hOodYCan, hSumSACan, hSumSBCan, hOkW1, hCh22Eq,
    hOkWFin, hCh23Eq, hPow1, hm1Lo, hm1Hi, hm1Dec, hm1Pad, hSqzQ1,
    hWitCan, hAux1Can, hZs12Can, hSumWACan, hSumWBCan, hLoCan,
    hFpHiCan, hMleEval, hMleHiCan, hFinEq⟩
  refine ⟨?_, ⟨hNfSz, hPheadSz, hFpHiSz, hSharedSz,
    ⟨Sha256.sha256 (serializeOutputsVm tx.outputs), m2v2CtxOutputsHash_of_ok tx hOutLt hOkAll⟩,
    ⟨w.inp1, w.inp2, w.inp3, w.inp4, w.inp5, w.inp6, hIn1, hIn2, hIn3, hIn4, hIn5, hIn6⟩,
    fun i hi => by
      have h := hFpHiCan i hi
      simpa only [Nat.zero_add, show 24 * (i + 1) = 24 * i + 24 by omega] using h⟩⟩
  -- Helper canonicality & sizes for intermediate states
  have hSc9Canon : ∀ (ws : List M2V2ScDeg9Witness) (st acc : ByteArray) (cl : EF3),
      cl.canonical → (m2v2ScDeg9Spec ws st cl acc).2.1.2.1.canonical := by
    intro ws; induction ws with
    | nil => intro _ _ _ h; exact h
    | cons _ tl ih => intro _ _ _ _; exact ih _ _ _ (rh89_ef3_add_canon _ _)
  have hSc9StSz : ∀ (ws : List M2V2ScDeg9Witness) (st acc : ByteArray) (cl : EF3),
      st.size = 32 → (m2v2ScDeg9Spec ws st cl acc).2.1.1.size = 32 := by
    intro ws; induction ws with
    | nil => intro _ _ _ h; exact h
    | cons ww tl ih => intro _ _ _ _; exact ih _ _ _ (rh89_sqzEfIter_st_size ww.sqzK _)
  have hSc2Canon : ∀ (lim : Int) (ws : List M2V2ScDeg2Witness) (st acc : ByteArray) (cl : EF3),
      cl.canonical → (m2v2ScDeg2Spec lim ws st cl acc).2.1.2.1.canonical := by
    intro lim ws; induction ws with
    | nil => intro _ _ _ h; exact h
    | cons _ tl ih => intro _ _ _ _; exact ih _ _ _ (rh89_ef3_add_canon _ _)
  have hSc2StSz : ∀ (lim : Int) (ws : List M2V2ScDeg2Witness) (st acc : ByteArray) (cl : EF3),
      st.size = 32 → (m2v2ScDeg2Spec lim ws st cl acc).2.1.1.size = 32 := by
    intro lim ws; induction ws with
    | nil => intro _ _ _ h; exact h
    | cons ww tl ih => intro _ _ _ _; exact ih _ _ _ (rh89_sqzEfIter_st_size ww.sqzK _)
  let tailW1 := m2v2ScDeg2Stream 0 w.wsWhirFin ++ w.q1Nonce8
  let tailQ0 := m2v2ScDeg2Stream 64 w.wsWhir1 ++ tailW1
  let tailW0 := w.rt1 ++ (w.oodY ++ (w.q0Nonce8 ++ tailQ0))
  let tailG0 := m2v2ScDeg2Stream 64 w.wsWhir0 ++ tailW0
  let tail9  := w.colBytes ++ (w.g0Eval ++ tailG0)
  let tailRt0 := w.g0 ++ (m2v2ScDeg9Stream w.wsDeg9 ++ tail9)
  have hPheadSplit : proofHead = w.rt0 ++ tailRt0 := by
    rw [hPheadEq]; unfold m2v2RoleHeadPhead; dsimp only [tailRt0, tail9, tailG0, tailW0, tailQ0, tailW1]
    simp only [rh89_ba_append_assoc]
  have hPrefSz : ((((m2v2InitStBytes ++ ByteArray.mk #[0x00]) ++ m2v2RootBytes) ++ nfBytes)).size = 97 := by
    have h1 : m2v2InitStBytes.size = 32 := rfl
    have h2 : m2v2RootBytes.size = 32 := rfl
    have h3 : (ByteArray.mk #[0x00]).size = 1 := rfl
    simp only [rh89_ba_size_append, h1, h2, h3, hNfSz]
  have hHandSz : (w.inp3.unlockingBytecode.extract 3 1523).size = 1520 := by
    rw [ba_size_extract _ 3 1523 (by decide)]; omega
  have hAuxSz : (w.inp2.unlockingBytecode.extract 5433 5529).size = 96 := by
    rw [ba_size_extract _ 5433 5529 (by decide)]; omega
  have hSLeafSz : ((w.inp3.unlockingBytecode.extract 3 1523).extract 368 392).size = 24 := by
    rw [ba_size_extract _ 368 392 (by decide), hHandSz]; decide
  have hRLfSz : ((w.inp3.unlockingBytecode.extract 3 1523).extract 32 296).size = 264 := by
    rw [ba_size_extract _ 32 296 (by decide), hHandSz]; decide
  have hGkrSz : ((w.inp3.unlockingBytecode.extract 3 1523).extract 416 440).size = 24 := by
    rw [ba_size_extract _ 416 440 (by decide), hHandSz]; decide
  have hWitSz : ((w.inp2.unlockingBytecode.extract 5433 5529).extract 72 96).size = 24 := by
    rw [ba_size_extract _ 72 96 (by decide), hAuxSz]; decide
  have hLoSz : ((w.inp2.unlockingBytecode.extract 5433 5529).extract 48 72).size = 24 := by
    rw [ba_size_extract _ 48 72 (by decide), hAuxSz]; decide
  -- Compose Phases 0..11 cleanly!
  have hp0 := fn89_phase0 tx idx cfg fn hcfg cs ctrl hact shared fpHi proofHead nfBytes alt
    hNfSz hPheadSz hFpHiSz hSharedSz hOutLt
  have hp1 := fn89_phase1 tx idx cfg fn hcfg cs ctrl hact
    [(((m2v2InitStBytes ++ ByteArray.mk #[0x00]) ++ m2v2RootBytes) ++ nfBytes), shared, fpHi, proofHead] alt
    hOutPos hOutLt hOkAll hTotSz
  have hp2 := fn89_phase2 tx idx cfg fn hcfg cs ctrl hact
    (Sha256.sha256 (serializeOutputsVm tx.outputs))
    (((m2v2InitStBytes ++ ByteArray.mk #[0x00]) ++ m2v2RootBytes) ++ nfBytes)
    [shared, fpHi, proofHead] alt (sha256_size _) hPrefSz
  have hp02 := runsTo_trans (runsTo_trans hp0 hp1) hp2
  rw [hPheadSplit] at hp02
  have hp3 := fn89_phase3 tx idx cfg fn hcfg htbl cs ctrl hact
    (m2v2RoleHeadInitSt tx nfBytes) shared fpHi w.rt0 tailRt0 w.kGamLu w.kBetLu alt
    (sha256_size _) hSharedSz hRt0Sz hRt0Eq hSqzGamLu hGamLuEq hSqzBetLu hBetLuEq hSt3Eq
  have hp4 := fn89_phase4 tx idx cfg fn hcfg htbl cs ctrl hact
    w.inp3 tailRt0 shared fpHi w.kAlpAir w.ksRzc alt
    hIn3 ⟨hIn3Lo, hIn3Hi⟩ hIn3Pref hSharedSz hKsRzcLen hSqzAlpAir hAlpAirEq hOkRzc
  let handoff := w.inp3.unlockingBytecode.extract 3 1523
  let rLeaf11 := handoff.extract 32 296
  let sLeafHat := handoff.extract 368 392
  let gkrBat := handoff.extract 416 440
  let st4 := (sqzEfIter w.kAlpAir (handoff.extract 0 32)).1
  let rZcRes := m2v2SqzEfVec w.ksRzc st4 ByteArray.empty
  let st5 := rZcRes.2.1.1
  let rZc264 := rZcRes.2.1.2
  have hSt5Sz : st5.size = 32 := rh89_sqzEfVec_st_size w.ksRzc st4 ByteArray.empty (by omega)
  have hRzcSz : rZc264.size = 264 := by dsimp only [rZc264, rZcRes]; rw [rh89_sqzEfVec_size, hKsRzcLen]; rfl
  have hRzcCan : ∀ i < 11, (decodeEF3_24 (rZc264.extract (24 * i) (24 * (i + 1)))).canonical :=
    fun i hi => rh89_sqzEfVec_canon w.ksRzc st4 ByteArray.empty 0 rfl (fun _ h => by omega) hOkRzc i (by omega)
  have hp5 := fn89_phase5 tx idx cfg fn hcfg htbl cs ctrl hact
    rZc264 st5 gkrBat sLeafHat rLeaf11 w.g0 tail9 shared fpHi w.kBetZc w.wsDeg9 alt
    hSt5Sz hSharedSz hG0Sz hSLeafSz hSLeafCan hG0Can hSqzBetZc hBetZcEq hWsDeg9Len hOkDeg9 hCh9Eq
  let st6 := (sqzEfIter w.kBetZc st5).1
  let betZc := (sqzEfIter w.kBetZc st5).2
  let deg9Res := m2v2ScDeg9Spec w.wsDeg9 (obsSpec st6 w.g0) (EF3.add (EF3.mul (decodeEF3_24 sLeafHat) betZc) (decodeEF3_24 w.g0)) ByteArray.empty
  let st9 := deg9Res.2.1.1
  let cl9 := deg9Res.2.1.2.1
  let chals9 := deg9Res.2.1.2.2
  have hSt9Sz' : st9.size = 32 := hSc9StSz w.wsDeg9 _ _ _ (sha256_size _)
  have hCh9Sz : chals9.size = 264 := by
    dsimp only [chals9, deg9Res]; rw [hCh9Eq, ba_size_extract shared 576 840 (by decide), hSharedSz]; decide
  have hBetZcCan : betZc.canonical := rh89_sqzEfIter_canon w.kBetZc st5 hSqzBetZc
  have hBetZcDec : decodeEF3_24 (encodeEF3_24 betZc) = betZc := decodeEF3_24_encodeEF3_24 betZc hBetZcCan
  have hCl9Can : cl9.canonical := hSc9Canon w.wsDeg9 _ _ _ (rh89_ef3_add_canon _ _)
  have hp6 := fn89_phase6 tx idx cfg fn hcfg htbl cs ctrl hact
    w.inp2 chals9 st9 w.colBytes w.g0Eval tailG0 w.g0 (encodeEF3_24 betZc) rZc264 gkrBat rLeaf11 shared fpHi cl9 alt
    hIn2 ⟨by omega, hIn2Hi⟩ hIn2Pref hSt9Sz' hColSz hG0ESz hRzcSz hRLfSz hCh9Sz
    (rh89_encodeEF3_24_size betZc) (by rw [hBetZcDec]; exact hBetZcCan)
    hRzcCan hRLfCan hCh9Can hAirCan hLeafCan hG0ECan hCl9Can (by rw [hBetZcDec]; exact hZcEq)
  let aux96 := w.inp2.unlockingBytecode.extract 5433 5529
  let stObs := obsSpec (obsSpec st9 w.colBytes) w.g0Eval
  have hp7 := fn89_phase7 tx idx cfg fn hcfg htbl cs ctrl hact
    (aux96.extract 72 96) (aux96.extract 48 72) stObs tailW0 w.g0Eval w.colBytes w.g0 gkrBat shared fpHi w.kGamCol w.kEta w.wsWhir0 alt
    (sha256_size _) hSharedSz hColSz hG0ESz hG0Sz hGkrSz hColCan hG0ECan hG0Can hGkrCan
    hSqzGamCol hGamColEq hSqzEta hEtaEq hWsW0Len hOkW0 hCh21Eq
  let gamCol := (sqzEfIter w.kGamCol stObs).2
  let st11 := (sqzEfIter w.kEta (sqzEfIter w.kGamCol stObs).1).1
  let eta := (sqzEfIter w.kEta (sqzEfIter w.kGamCol stObs).1).2
  let hCol := hornerEF3 gamCol (decodeEF3List w.colBytes 64)
  let clW0 := EF3.add (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (decodeEF3_24 gkrBat) eta) (decodeEF3_24 w.g0Eval)) eta) (decodeEF3_24 w.g0)) eta) hCol
  let w0Res := m2v2ScDeg2Spec 64 w.wsWhir0 st11 clW0 ByteArray.empty
  let st12 := w0Res.2.1.1
  let cl2_1 := w0Res.2.1.2.1
  have hSt12Sz : st12.size = 32 := hSc2StSz 64 w.wsWhir0 _ _ _ (rh89_sqzEfIter_st_size w.kEta _)
  have hCl21Can : cl2_1.canonical := hSc2Canon 64 w.wsWhir0 _ _ _ (rh89_ef3_add_canon _ _)
  have hp8 := fn89_phase8 tx idx cfg fn hcfg htbl cs ctrl hact
    cl2_1 st12 w.rt1 w.oodY w.q0Nonce8 tailQ0 (aux96.extract 72 96) (aux96.extract 48 72) shared fpHi w.kOodZ w.kGam1 w.m0 alt
    hSt12Sz hRt1Sz hOodYSz hQ0NSz hSharedSz hRt1Eq hSqzOodZ hOodZEq hPow0
    hm0Lo hm0Hi hm0Dec hm0Pad hSqzQ0 hSqzGam1 hGam1Eq
  let st13 := obsSpec st12 w.rt1
  let st14 := (sqzEfIter w.kOodZ st13).1
  let st17 := sqzQBlockHash (chkPowNext (obsSpec st14 w.oodY) w.q0Nonce8) ((19 + 7) / 8 - 1)
  let st18 := (sqzEfIter w.kGam1 st17).1
  let gam1 := (sqzEfIter w.kGam1 st17).2
  have hGam1Can : gam1.canonical := rh89_sqzEfIter_canon w.kGam1 st17 hSqzGam1
  have hSt18Sz : st18.size = 32 := rh89_sqzEfIter_st_size w.kGam1 st17
  have hp9 := fn89_phase9 tx idx cfg fn hcfg htbl cs ctrl hact
    w.inp4 w.inp5 gam1 st18 tailW1 w.oodY cl2_1 (aux96.extract 72 96) (aux96.extract 48 72) shared fpHi w.wsWhir1 alt
    hIn4 ⟨hIn4Lo, hIn4Hi⟩ hIn4Pref hIn5 ⟨hIn5Lo, hIn5Hi⟩ hIn5Pref
    hGam1Can hSt18Sz hOodYSz hOodYCan hCl21Can hSumSACan hSumSBCan hSharedSz hWsW1Len hOkW1 hCh22Eq
  let sumSA := decodeEF3_24 ((w.inp4.unlockingBytecode.extract 3 403).extract 0 24)
  let sumSB := decodeEF3_24 (w.inp5.unlockingBytecode.extract 1 25)
  let clW1 := EF3.add (EF3.add (EF3.add cl2_1 (EF3.mul (decodeEF3_24 w.oodY) gam1)) sumSA) sumSB
  let w1Res := m2v2ScDeg2Spec 64 w.wsWhir1 st18 clW1 ByteArray.empty
  let st19 := w1Res.2.1.1
  let cl2_2 := w1Res.2.1.2.1
  have hCl22Can : cl2_2.canonical := hSc2Canon 64 w.wsWhir1 _ _ _ (rh89_ef3_add_canon _ _)
  have hSt19Sz : st19.size = 32 := hSc2StSz 64 w.wsWhir1 _ _ _ hSt18Sz
  have hp10 := fn89_phase10 tx idx cfg fn hcfg htbl cs ctrl hact
    w.inp2 cl2_2 st19 w.q1Nonce8 (aux96.extract 72 96) (aux96.extract 48 72) shared fpHi w.wsWhirFin w.m1 alt
    hIn2 ⟨hIn2Lo, hIn2Hi⟩ hIn2FpPref hCl22Can hSt19Sz hFpHiSz hQ1NSz hSharedSz hWsWFinLen
    hOkWFin hCh23Eq hPow1 hm1Lo hm1Hi hm1Dec hm1Pad hSqzQ1
  let st20 := obsSpec st19 (w.inp2.unlockingBytecode.extract 5532 8604 ++ fpHi)
  let cl2_3 := (m2v2ScDeg2Spec 0 w.wsWhirFin st20 cl2_2 ByteArray.empty).2.1.2.1
  have hCl23Can : cl2_3.canonical := hSc2Canon 0 w.wsWhirFin _ _ _ hCl22Can
  have hOodZCan : (decodeEF3_24 (shared.extract 936 960)).canonical := by
    rw [← hOodZEq, decodeEF3_24_encodeEF3_24 _ (rh89_sqzEfIter_canon w.kOodZ _ hSqzOodZ)]
    exact rh89_sqzEfIter_canon w.kOodZ _ hSqzOodZ
  have hGam1ShCan : (decodeEF3_24 (shared.extract 960 984)).canonical := by
    rw [← hGam1Eq, decodeEF3_24_encodeEF3_24 _ hGam1Can]; exact hGam1Can
  have hAlpFin7Can : ∀ i < 7, (decodeEF3_24 ((shared.extract 384 552).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    have h := ba_extract_extract shared 288 576 (96 + 24 * i) 24 (by omega) (by omega)
    have h2 := ba_extract_extract shared 384 552 (24 * i) 24 (by omega) (by omega)
    have heq : (shared.extract 384 552).extract (24 * i) (24 * (i + 1)) =
        (shared.extract 288 576).extract (24 * (i + 4)) (24 * (i + 4 + 1)) := by
      have h3 : (shared.extract 384 552).extract (24 * i) (24 * (i + 1)) = shared.extract (384 + 24 * i) (384 + 24 * i + 24) := by
        simpa only [show 24 * (i + 1) = 24 * i + 24 by omega] using h2
      have h4 : (shared.extract 288 576).extract (24 * (i + 4)) (24 * (i + 4 + 1)) = shared.extract (288 + (96 + 24 * i)) (288 + (96 + 24 * i) + 24) := by
        simpa only [show 24 * (i + 4) = 96 + 24 * i by omega, show 24 * (i + 4 + 1) = 96 + 24 * i + 24 by omega] using h
      rw [h3, h4, show 288 + (96 + 24 * i) = 384 + 24 * i by omega]
    rw [heq]; exact hZs12Can (i + 4) (by omega)
  have hAlpFinLastCan : (decodeEF3_24 (shared.extract 552 576)).canonical := by
    have h := ba_extract_extract shared 288 576 264 24 (by omega) (by omega)
    have heq : shared.extract 552 576 = (shared.extract 288 576).extract (24 * 11) (24 * (11 + 1)) := by
      simpa only [show 288 + 264 = 552 by decide, show 552 + 24 = 576 by decide,
                  show 24 * 11 = 264 by decide, show 24 * (11 + 1) = 288 by decide] using h.symm
    rw [heq]; exact hZs12Can 11 (by decide)
  have hOodZShEq : decodeEF3_24 (shared.extract 936 960) = (sqzEfIter w.kOodZ st13).2 := by
    rw [← hOodZEq, decodeEF3_24_encodeEF3_24 _ (rh89_sqzEfIter_canon w.kOodZ st13 hSqzOodZ)]
  have hGam1ShEq : decodeEF3_24 (shared.extract 960 984) = gam1 := by
    rw [← hGam1Eq, decodeEF3_24_encodeEF3_24 _ hGam1Can]
  have hp11 := fn89_phase11 tx idx cfg fn hcfg htbl cs ctrl hact
    w.inp1 w.inp4 w.inp6 cl2_3 w.mleHi (aux96.extract 72 96) (aux96.extract 48 72) shared fpHi alt
    hIn1 ⟨hIn1Lo, hIn1Hi⟩ hIn1Pref hIn4 ⟨hIn4Lo, hIn4Hi⟩ hIn4Pref hIn6 ⟨hIn6Lo, hIn6Hi⟩ hIn6Pref
    hCl23Can hWitSz hLoSz hSharedSz hFpHiSz hWitCan hAux1Can hOodZCan hZs12Can hGam1ShCan
    hSumWACan hSumWBCan hFpHiCan hAlpFin7Can hAlpFinLastCan hLoCan hMleEval hMleHiCan
    (by rw [hOodZShEq, hGam1ShEq]; exact hFinEq)
  have hAll := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hp02 hp3) hp4) hp5) hp6) hp7) hp8) hp9) hp10) hp11
  rw [m2v2FnOps_89_size, hPheadSplit]
  exact ⟨_, hAll⟩

end CashVM.WhirM2Blake3V2Cert
