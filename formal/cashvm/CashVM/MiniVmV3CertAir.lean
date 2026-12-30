import CashVM.MiniVmV3CertAirCore

/-!
# CashVM.MiniVmV3CertAir

Direct zero-`sorry` pure-kernel Lean 4 bytecode certification of shipped `mv3FnBody_83`
(`EVAL_AIR`, 1,288 B, 985 ops, 7 loops, 0 branches) extracted from
`minivm-v3/code/blob1.hex`, together with its composition with the certified 70-byte
`ROLE_HEAD` 22-digit-check loop (`mv3FnBody_87.extract 361 431`, `cert_mv3_digitLoop`):

- **`cert_mv3_fn83_EVAL_AIR`**: executing `mv3FnOps_83` produces the exact canonical
  62-constraint Horner polynomial `evalMinivmV3Air62Spec` (Groups A, B, C_v3 including
  the `SHR2` base-7 quotient link `isOp[11] * (res - shrQuot)`, D, E1, E2).
- **`cert_mv3_evalAir_and_digitLoop`**: composing `EVAL_AIR` (`mv3FnOps_83`) with the
  `ROLE_HEAD` 22-digit-check loop (`mv3DigitLoop_ops`) produces the exact canonical
  84-constraint Horner polynomial `evalMinivmV3Air84Spec` matching `Air.MiniVmG1V3` 1-to-1.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV3Cert

set_option maxRecDepth 8000

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec CashVM.MiniVmV2Cert
open CashVM.MiniVmV3Bytes CashVM.MiniVmV3Decode

/-! ## Section 1: Shared State-Loop & Macro Wrappers -/

private theorem mv3_air_dec_enc (e : EF3) (he : e.canonical) :
    decodeEF3_24 ((encodeEF3_24 e).extract 0 (0 + 24)) = e := by
  rw [show 0 + 24 = 24 by decide, mv3_air_ba_extract_full (encodeEF3_24 e) 24 (encodeEF3_24_size e),
      decodeEF3_24_encodeEF3_24 e he]

private theorem mv3_air_rt_fn29 {ops ip cs alpha acc stPick stBytes col m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 rest alt ctrl fn tx idx cfg cost stEnd}
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (hact : executionIsActive ctrl = true)
    (hlk29 : fnLookup fn (ByteArray.mk #[0x43]) = some mv3FnBody_29)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opInvoke)
    (ha : alpha.canonical) (hacc : PackedBound (4 * PNat ^ 2) acc) (hstPickF : FitsNum (Int.ofNat stPick))
    (hstSz : stBytes.size = 32) (hcolSz : 96 ≤ col.size)
    (hpick : (encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 ::
              encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 ::
              m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: m7 :: m8 :: m9 :: m10 :: m11 :: m12 :: m13 :: m14 :: col :: rest)[stPick]? = some stBytes)
    (hcolC : ∀ i < 4, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical)
    (hstC : ∀ i < 4, FpCanon (Int.ofNat (decodeNatLE (stBytes.extract (8 * i) (8 * (i + 1))).data.toList)))
    (hnext : RunsTo cost
      { ops := ops, ip := ip + 1, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum (airStateLoopSpec alpha 4 (col.extract 0 96) stBytes acc) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 ::
                 m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: m7 :: m8 :: m9 :: m10 :: m11 :: m12 :: m13 :: m14 :: col :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + 492 + cost)
      { ops := ops, ip := ip, codeSep := cs,
        stack := ByteArray.mk #[0x43] :: encodeScriptNum (Int.ofNat stPick) :: encodeScriptNum acc ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 ::
                 m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: m7 :: m8 :: m9 :: m10 :: m11 :: m12 :: m13 :: m14 :: col :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  let mid : List ByteArray := [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14]
  apply rt_invoke cert_mv3_fn29_AIR_STATE_LOOP hact hip hop hlk29 decode_mv3FnBody_29
    ⟨hcfg, htbl, rfl, rfl, rfl, alpha, acc, stPick, stBytes, col, mid, rest,
     ha, hacc, hstPickF, hstSz, hcolSz, rfl, hpick, hcolC, hstC, rfl, rfl⟩
  exact hnext

private theorem mv3_air_unpack17EF3_eq {acc : Int} (hacc : PackedBound (4 * PNat ^ 2) acc) :
    unpack17EF3 acc = unpack17 acc := by
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩ := hacc
  have h4 : 4 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
  have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  rw [unpack17EF3_of_slots x0 x1 x2 (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]

private theorem mv3_airStateLoopSpec_props {alpha : EF3} (ha : alpha.canonical) :
    ∀ (k : Nat) (colBuf stBuf : ByteArray) (acc : Int),
      colBuf.size = 24 * k → stBuf.size = 8 * k →
      (∀ i < k, (decodeEF3_24 (colBuf.extract (24 * i) (24 * (i + 1)))).canonical) →
      (∀ i < k, FpCanon (Int.ofNat (decodeNatLE (stBuf.extract (8 * i) (8 * (i + 1))).data.toList))) →
      PackedBound (4 * PNat ^ 2) acc →
      PackedBound (4 * PNat ^ 2) (airStateLoopSpec alpha k colBuf stBuf acc) ∧
      unpack17 (airStateLoopSpec alpha k colBuf stBuf acc) =
        ((List.range k).map (fun i =>
          ef3SubBase (decodeEF3_24 (colBuf.extract (24 * i) (24 * (i + 1))))
                     (Int.ofNat (decodeNatLE (stBuf.extract (8 * i) (8 * (i + 1))).data.toList) % P))).foldl
          (fun a c => EF3.add (EF3.mul a alpha) c) (unpack17 acc) := by
  intro k; induction k with
  | zero => intro _ _ acc _ _ _ _ hacc; exact ⟨hacc, rfl⟩
  | succ m ih =>
    intro colBuf stBuf acc hcolSz hstSz hcolC hstC hacc
    have hc0 := hcolC 0 (by omega)
    have hs0 := hstC 0 (by omega)
    have hsubEq : EF3.sub (decodeEF3_24 (colBuf.extract 0 24))
                    ⟨Int.ofNat (decodeNatLE (stBuf.extract 0 8).data.toList), 0, 0⟩ =
                  ef3SubBase (decodeEF3_24 (colBuf.extract 0 24))
                    (Int.ofNat (decodeNatLE (stBuf.extract 0 8).data.toList) % P) := by
      unfold EF3.sub fSub ef3SubBase
      have hs0' : Int.ofNat (decodeNatLE (stBuf.extract 0 8).data.toList) % P =
                  Int.ofNat (decodeNatLE (stBuf.extract 0 8).data.toList) :=
        Int.emod_eq_of_lt hs0.1 hs0.2
      simp only [hs0']
      rcases hdec : decodeEF3_24 (colBuf.extract 0 24) with ⟨c0, c1, c2⟩
      rw [hdec] at hc0
      dsimp only [EF3.canonical, FpCanon] at hc0 ⊢
      congr 1
      · simp only [Int.sub_zero, Int.add_emod_right, Int.emod_eq_of_lt hc0.2.1.1 hc0.2.1.2]
      · simp only [Int.sub_zero, Int.add_emod_right, Int.emod_eq_of_lt hc0.2.2.1 hc0.2.2.2]
    have hstepEq : airStateStep alpha (colBuf.extract 0 24) (stBuf.extract 0 8) acc =
                   airAccStep alpha (ef3SubBase (decodeEF3_24 (colBuf.extract 0 24))
                     (Int.ofNat (decodeNatLE (stBuf.extract 0 8).data.toList) % P)) acc := by
      unfold airStateStep airAccStep; dsimp only
      rw [mv3_air_unpack17EF3_eq hacc, hsubEq]
    have hacc'B : PackedBound (4 * PNat ^ 2) (airStateStep alpha (colBuf.extract 0 24) (stBuf.extract 0 8) acc) := by
      rw [hstepEq]; exact airAccStep_bound ha (mv3_air_ef3SubBase_canon _ _) hacc
    have hcolTailSz : (colBuf.extract 24 colBuf.size).size = 24 * m := by
      rw [ba_size_extract colBuf 24 colBuf.size (by omega)]; omega
    have hstTailSz : (stBuf.extract 8 stBuf.size).size = 8 * m := by
      rw [ba_size_extract stBuf 8 stBuf.size (by omega)]; omega
    have hcolTailExt : ∀ i < m, (colBuf.extract 24 colBuf.size).extract (24 * i) (24 * (i + 1)) =
        colBuf.extract (24 * (i + 1)) (24 * (i + 1 + 1)) := fun i hi => by
      have h := ba_extract_extract colBuf 24 colBuf.size (24 * i) 24 (by omega) (by omega)
      rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
          show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at h; exact h
    have hstTailExt : ∀ i < m, (stBuf.extract 8 stBuf.size).extract (8 * i) (8 * (i + 1)) =
        stBuf.extract (8 * (i + 1)) (8 * (i + 1 + 1)) := fun i hi => by
      have h := ba_extract_extract stBuf 8 stBuf.size (8 * i) 8 (by omega) (by omega)
      rw [show 8 * i + 8 = 8 * (i + 1) by omega, show 8 + 8 * i = 8 * (i + 1) by omega,
          show 8 * (i + 1) + 8 = 8 * (i + 1 + 1) by omega] at h; exact h
    have ⟨hB, hU⟩ := ih (colBuf.extract 24 colBuf.size) (stBuf.extract 8 stBuf.size) _
      hcolTailSz hstTailSz
      (fun i hi => by rw [hcolTailExt i hi]; exact hcolC (i + 1) (by omega))
      (fun i hi => by rw [hstTailExt i hi]; exact hstC (i + 1) (by omega)) hacc'B
    refine ⟨hB, ?_⟩
    simp only [airStateLoopSpec]; rw [hU, hstepEq, airAccStep_unpack ha (mv3_air_ef3SubBase_canon _ _), mv3_air_ef3_mul_comm alpha]
    rw [mv3_air_range_succ_cons m]; simp only [List.map_cons, List.foldl_cons, List.map_map]
    apply congrArg (List.foldl (fun a c => EF3.add (EF3.mul a alpha) c) _)
    apply List.map_congr_left
    intro i hi; simp only [List.mem_range] at hi
    dsimp only [Function.comp]
    rw [hcolTailExt i hi, hstTailExt i hi]

private theorem mv3_airStateLoopSpec_bound {alpha : EF3} (ha : alpha.canonical)
    {colBuf stBuf : ByteArray} {acc : Int}
    (hcolSz : colBuf.size = 96) (hstSz : stBuf.size = 32)
    (hcolC : ∀ i < 4, (decodeEF3_24 (colBuf.extract (24 * i) (24 * (i + 1)))).canonical)
    (hstC : ∀ i < 4, FpCanon (Int.ofNat (decodeNatLE (stBuf.extract (8 * i) (8 * (i + 1))).data.toList)))
    (hacc : PackedBound (4 * PNat ^ 2) acc) :
    PackedBound (4 * PNat ^ 2) (airStateLoopSpec alpha 4 colBuf stBuf acc) :=
  (mv3_airStateLoopSpec_props ha 4 colBuf stBuf acc hcolSz hstSz hcolC hstC hacc).1

/-! ## Section 3: Phase 1 (`isFirst`, `isLast`, `notLast`, ops 0..73) -/

private theorem mv3_air_foldl_congr {α β : Type} (f g : α → β → α) (l : List β) (a : α)
    (h : ∀ x ∈ l, ∀ u, f u x = g u x) :
    l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons x xl ih =>
    simp only [List.foldl_cons, h x (List.Mem.head _) a]
    exact ih _ (fun y hy => h y (List.Mem.tail _ hy))



/-! ## Section 2: Phase 1 (`isFirst`, `isLast`, `notLast`, ops `0..73`) -/

set_option maxHeartbeats 400000 in
private theorem fn83_phase1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha : EF3) (halphaC : alpha.canonical)
    (stateOut stateIn prog320 dig col next rZc : ByteArray) (rest altOut : List ByteArray)
    (hrSz : rZc.size = 168) (hrC : ∀ i < 7, (decodeEF3_24 (rZc.extract (24 * i) (24 * (i + 1)))).canonical) :
    let rL := decodeEF3List rZc 7
    let isFirst := (List.range 6).foldl (fun acc i => EF3.mul acc (ef3OneMinus (ef3Get rL i))) EF3.one
    let isLast := (List.range 6).foldl (fun acc i => EF3.mul acc (ef3Get rL i)) EF3.one
    let notLast := ef3OneMinus isLast
    RunsTo 1322
      { ops := mv3FnOps_83, ip := 0, codeSep := cs,
        stack := encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 ::
                 stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 73, codeSep := cs,
        stack := encodeEF3_24 notLast :: encodeEF3_24 isLast :: encodeEF3_24 isFirst :: encodeEF3_24 alpha ::
                 stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk35 := mv3_lk_small htbl 1 0x01 mv3FnBody_35 (mv3_enc_small 1 (by decide) (by decide)) mv3FnLookup_35
  have hlk43 := mv3_lk_small htbl 4 0x04 mv3FnBody_43 (mv3_enc_small 4 (by decide) (by decide)) mv3FnLookup_43
  have hlk64 := mv3_lk_small htbl 8 0x08 mv3FnBody_64 (mv3_enc_small 8 (by decide) (by decide)) mv3FnLookup_64
  have hlk66 := mv3_lk_small htbl 15 0x0f mv3FnBody_66 (mv3_enc_small 15 (by decide) (by decide)) mv3FnLookup_66
  let r144 := rZc.extract 0 144
  have hr144Sz : r144.size = 144 := by rw [ba_size_extract rZc 0 144 (by omega), hrSz]; decide
  have hr144Ext : ∀ i < 6, r144.extract (24 * i) (24 * (i + 1)) = rZc.extract (24 * i) (24 * (i + 1)) := fun i hi => by
    have h := ba_extract_extract rZc 0 144 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 0 + 24 * i = 24 * i by omega] at h; exact h
  have hPre1 : RunsTo 32
      { ops := mv3FnOps_83, ip := 0, codeSep := cs,
        stack := encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 ::
                 stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 12, codeSep := cs,
        stack := encodeScriptNum EF3.one.c2 :: encodeScriptNum EF3.one.c1 :: encodeScriptNum EF3.one.c0 ::
                 encodeEF3_24 alpha :: stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest,
        altStack := r144 :: altOut, controlStack := .loop 11 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))))) (by decide)
    apply rt_smallInt 4 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 0 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 1 (by decide)) hlk43 decode_mv3FnBody_43 ⟨hcfg, rfl, rfl, rfl, alpha, _, halphaC, rfl, rfl⟩
    apply rt_smallInt 7 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 2 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 3 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x90, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 4 (by decide)) (by decide) (by decide)
    rw [mv3_air_enc_144]
    apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 5 (by decide)) (fitsNum_small 144 (by decide)) (by omega)
    apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 6 (by decide))
    apply rt_toAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 7 (by decide))
    apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 8 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 9 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 10 (by decide)) (by decide) (by decide)
    exact runsTo_begin _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 11 (by decide))
  have hLoop1 : ∀ (k : Nat) (buf : ByteArray) (acc : EF3) (tailStk : List ByteArray),
      1 ≤ k → k ≤ 6 → buf.size = 24 * k → acc.canonical →
      (∀ i < k, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) →
      RunsTo (113 * k)
        { ops := mv3FnOps_83, ip := 12, codeSep := cs,
          stack := encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: tailStk,
          altStack := buf :: altOut, controlStack := .loop 11 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_83, ip := 28, codeSep := cs,
          stack := encodeScriptNum ((List.range k).foldl (fun a i => EF3.mul a (ef3OneMinus (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))))) acc).c2 ::
                   encodeScriptNum ((List.range k).foldl (fun a i => EF3.mul a (ef3OneMinus (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))))) acc).c1 ::
                   encodeScriptNum ((List.range k).foldl (fun a i => EF3.mul a (ef3OneMinus (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))))) acc).c0 :: tailStk,
          altStack := ByteArray.empty :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k; induction k with
    | zero => intro _ _ _ h1; omega
    | succ m ih =>
      intro buf acc tailStk _ hm hbufSz haccC hbufC
      have hact1 : executionIsActive (.loop 11 false :: ctrl) = true := by simpa [executionIsActive] using hact
      let head := buf.extract 0 24
      let rem := buf.extract 24 buf.size
      have hheadSz : head.size = 24 := by rw [ba_size_extract buf 0 24 (by omega)]; omega
      have hremSz : rem.size = 24 * m := by rw [ba_size_extract buf 24 buf.size (by omega)]; omega
      have hremDataSz : rem.data.size = 24 * m := hremSz
      have hheadC : (decodeEF3_24 head).canonical := hbufC 0 (by omega)
      let acc' := EF3.mul acc (ef3OneMinus (decodeEF3_24 head))
      have hBody : RunsTo 112
          { ops := mv3FnOps_83, ip := 12, codeSep := cs,
            stack := encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: tailStk,
            altStack := buf :: altOut, controlStack := .loop 11 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_83, ip := 27, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) ::
                     encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: tailStk,
            altStack := rem :: altOut, controlStack := .loop 11 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))) (by decide)
        apply rt_fromAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 12 (by decide))
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 13 (by decide)) (by decide) (by decide)
        rw [mv3_air_enc_24]
        apply rt_split hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 14 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
        apply rt_toAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 15 (by decide))
        apply rt_smallInt 8 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 16 (by decide))
        apply rt_invoke cert_mv3_fn64_UNPF_FAST hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 17 (by decide)) hlk64 decode_mv3FnBody_64 ⟨hcfg, htbl, rfl, rfl, rfl, head, _, hheadSz, rfl, rfl⟩
        apply rt_smallInt 15 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 18 (by decide))
        apply rt_invoke cert_mv3_fn66_ONE_M hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 19 (by decide)) hlk66 decode_mv3FnBody_66 ⟨hcfg, htbl, rfl, rfl, rfl, decodeEF3_24 head, _, hheadC, rfl, rfl⟩
        apply rt_smallInt 1 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 20 (by decide))
        apply rt_invoke cert_mv3_fn35_MULE hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 21 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, acc, _, _, haccC, mv2_ef3_sub_canon _ _, rfl, rfl⟩
        apply rt_fromAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 22 (by decide))
        apply rt_size hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 23 (by decide))
        rw [hremDataSz]
        apply rt_not hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 24 (by decide)) (fitsNum_small (24 * m) (by omega))
        apply rt_swap hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 25 (by decide))
        apply rt_toAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 26 (by decide))
        exact runsTo_refl _
      cases m with
      | zero =>
        have hremEmpty : rem = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · exact hremSz
          · intro _ h; change _ < rem.size at h; omega
        rw [hremEmpty] at hBody
        have hExit := runsTo_until_exit
          { ops := mv3FnOps_83, ip := 27, codeSep := cs,
            stack := encodeScriptNum 1 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: tailStk,
            altStack := ByteArray.empty :: altOut, controlStack := .loop 11 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          11 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 27 (by decide)) rfl rfl mv2_toBool_one
        exact rt_cast_cost (by decide) (runsTo_trans hBody hExit)
      | succ m' =>
        have hcond : (Int.ofNat (24 * (m' + 1)) == 0) = false := by simp [BEq.beq]; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBody
        have hCont := runsTo_until_continue
          { ops := mv3FnOps_83, ip := 27, codeSep := cs,
            stack := encodeScriptNum 0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: tailStk,
            altStack := rem :: altOut, controlStack := .loop 11 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          11 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 27 (by decide)) rfl rfl mv2_toBool_zero
        have hremExt : ∀ i < m' + 1, rem.extract (24 * i) (24 * (i + 1)) = buf.extract (24 * (i + 1)) (24 * (i + 1 + 1)) := fun i hi => by
          have h := ba_extract_extract buf 24 buf.size (24 * i) 24 (by omega) (by omega)
          rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
              show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at h; exact h
        have hRec := ih rem acc' tailStk (by omega) (by omega) hremSz (mv2_ef3_mul_canon _ _) (fun i hi => by rw [hremExt i hi]; exact hbufC (i + 1) (by omega))
        have hrange := mv3_air_range_succ_cons (m' + 1)
        have hfoldEq : (List.range (m' + 1)).foldl (fun a i => EF3.mul a (ef3OneMinus (decodeEF3_24 (rem.extract (24 * i) (24 * (i + 1)))))) acc' =
            (List.range (m' + 2)).foldl (fun a i => EF3.mul a (ef3OneMinus (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))))) acc := by
          rw [hrange, List.foldl_cons, List.foldl_map]
          have h0 : buf.extract (24 * 0) (24 * (0 + 1)) = head := rfl
          rw [h0]
          exact mv3_air_foldl_congr _ _ (List.range (m' + 1)) acc' (fun x hx u => by
            rw [hremExt x (List.mem_range.mp hx)])
        rw [hfoldEq] at hRec
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)
  have hMid : ∀ (isF : EF3), isF.canonical →
      RunsTo 34
        { ops := mv3FnOps_83, ip := 28, codeSep := cs,
          stack := encodeScriptNum isF.c2 :: encodeScriptNum isF.c1 :: encodeScriptNum isF.c0 ::
                   encodeEF3_24 alpha :: stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest,
          altStack := ByteArray.empty :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_83, ip := 42, codeSep := cs,
          stack := encodeScriptNum EF3.one.c2 :: encodeScriptNum EF3.one.c1 :: encodeScriptNum EF3.one.c0 ::
                   encodeEF3_24 isF :: encodeEF3_24 alpha :: stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest,
          altStack := r144 :: altOut, controlStack := .loop 41 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro isF hisFC
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))))))) (by decide)
    apply rt_fromAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 28 (by decide))
    apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 29 (by decide))
    apply rt_smallInt 4 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 30 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 31 (by decide)) hlk43 decode_mv3FnBody_43 ⟨hcfg, rfl, rfl, rfl, isF, _, hisFC, rfl, rfl⟩
    apply rt_smallInt 8 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 32 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 33 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x90, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 34 (by decide)) (by decide) (by decide)
    rw [mv3_air_enc_144]
    apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 35 (by decide)) (fitsNum_small 144 (by decide)) (by omega)
    apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 36 (by decide))
    apply rt_toAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 37 (by decide))
    apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 38 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c0 39 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 0 (by decide)) (by decide) (by decide)
    exact runsTo_begin _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 1 (by decide))
  have hLoop2 : ∀ (k : Nat) (buf : ByteArray) (acc : EF3) (tailStk : List ByteArray),
      1 ≤ k → k ≤ 6 → buf.size = 24 * k → acc.canonical →
      (∀ i < k, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) →
      RunsTo (82 * k)
        { ops := mv3FnOps_83, ip := 42, codeSep := cs,
          stack := encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: tailStk,
          altStack := buf :: altOut, controlStack := .loop 41 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_83, ip := 56, codeSep := cs,
          stack := encodeScriptNum ((List.range k).foldl (fun a i => EF3.mul a (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1))))) acc).c2 ::
                   encodeScriptNum ((List.range k).foldl (fun a i => EF3.mul a (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1))))) acc).c1 ::
                   encodeScriptNum ((List.range k).foldl (fun a i => EF3.mul a (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1))))) acc).c0 :: tailStk,
          altStack := ByteArray.empty :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k; induction k with
    | zero => intro _ _ _ h1; omega
    | succ m ih =>
      intro buf acc tailStk _ hm hbufSz haccC hbufC
      have hact1 : executionIsActive (.loop 41 false :: ctrl) = true := by simpa [executionIsActive] using hact
      let head := buf.extract 0 24
      let rem := buf.extract 24 buf.size
      have hheadSz : head.size = 24 := by rw [ba_size_extract buf 0 24 (by omega)]; omega
      have hremSz : rem.size = 24 * m := by rw [ba_size_extract buf 24 buf.size (by omega)]; omega
      have hremDataSz : rem.data.size = 24 * m := hremSz
      have hheadC : (decodeEF3_24 head).canonical := hbufC 0 (by omega)
      let acc' := EF3.mul acc (decodeEF3_24 head)
      have hBody : RunsTo 81
          { ops := mv3FnOps_83, ip := 42, codeSep := cs,
            stack := encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: tailStk,
            altStack := buf :: altOut, controlStack := .loop 41 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_83, ip := 55, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) ::
                     encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: tailStk,
            altStack := rem :: altOut, controlStack := .loop 41 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
        apply rt_fromAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 2 (by decide))
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 3 (by decide)) (by decide) (by decide)
        rw [mv3_air_enc_24]
        apply rt_split hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 4 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
        apply rt_toAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 5 (by decide))
        apply rt_smallInt 8 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 6 (by decide))
        apply rt_invoke cert_mv3_fn64_UNPF_FAST hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 7 (by decide)) hlk64 decode_mv3FnBody_64 ⟨hcfg, htbl, rfl, rfl, rfl, head, _, hheadSz, rfl, rfl⟩
        apply rt_smallInt 1 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 8 (by decide))
        apply rt_invoke cert_mv3_fn35_MULE hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 9 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, acc, _, _, haccC, hheadC, rfl, rfl⟩
        apply rt_fromAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 10 (by decide))
        apply rt_size hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 11 (by decide))
        rw [hremDataSz]
        apply rt_not hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 12 (by decide)) (fitsNum_small (24 * m) (by omega))
        apply rt_swap hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 13 (by decide))
        apply rt_toAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 14 (by decide))
        exact runsTo_refl _
      cases m with
      | zero =>
        have hremEmpty : rem = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · exact hremSz
          · intro _ h; change _ < rem.size at h; omega
        rw [hremEmpty] at hBody
        have hExit := runsTo_until_exit
          { ops := mv3FnOps_83, ip := 55, codeSep := cs,
            stack := encodeScriptNum 1 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: tailStk,
            altStack := ByteArray.empty :: altOut, controlStack := .loop 41 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          41 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 15 (by decide)) rfl rfl mv2_toBool_one
        exact rt_cast_cost (by decide) (runsTo_trans hBody hExit)
      | succ m' =>
        have hcond : (Int.ofNat (24 * (m' + 1)) == 0) = false := by simp [BEq.beq]; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBody
        have hCont := runsTo_until_continue
          { ops := mv3FnOps_83, ip := 55, codeSep := cs,
            stack := encodeScriptNum 0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: tailStk,
            altStack := rem :: altOut, controlStack := .loop 41 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          41 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 15 (by decide)) rfl rfl mv2_toBool_zero
        have hremExt : ∀ i < m' + 1, rem.extract (24 * i) (24 * (i + 1)) = buf.extract (24 * (i + 1)) (24 * (i + 1 + 1)) := fun i hi => by
          have h := ba_extract_extract buf 24 buf.size (24 * i) 24 (by omega) (by omega)
          rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
              show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at h; exact h
        have hRec := ih rem acc' tailStk (by omega) (by omega) hremSz (mv2_ef3_mul_canon _ _) (fun i hi => by rw [hremExt i hi]; exact hbufC (i + 1) (by omega))
        have hrange := mv3_air_range_succ_cons (m' + 1)
        have hfoldEq : (List.range (m' + 1)).foldl (fun a i => EF3.mul a (decodeEF3_24 (rem.extract (24 * i) (24 * (i + 1))))) acc' =
            (List.range (m' + 2)).foldl (fun a i => EF3.mul a (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1))))) acc := by
          rw [hrange, List.foldl_cons, List.foldl_map]
          have h0 : buf.extract (24 * 0) (24 * (0 + 1)) = head := rfl
          rw [h0]
          exact mv3_air_foldl_congr _ _ (List.range (m' + 1)) acc' (fun x hx u => by
            rw [hremExt x (List.mem_range.mp hx)])
        rw [hfoldEq] at hRec
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)
  have hPost : ∀ (isF isL : EF3), isL.canonical →
      RunsTo 86
        { ops := mv3FnOps_83, ip := 56, codeSep := cs,
          stack := encodeScriptNum isL.c2 :: encodeScriptNum isL.c1 :: encodeScriptNum isL.c0 ::
                   encodeEF3_24 isF :: encodeEF3_24 alpha :: stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest,
          altStack := ByteArray.empty :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_83, ip := 73, codeSep := cs,
          stack := encodeEF3_24 (ef3OneMinus isL) :: encodeEF3_24 isL :: encodeEF3_24 isF :: encodeEF3_24 alpha ::
                   stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest,
          altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro isF isL hisLC
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 20 + (1 + (1 + (1 + 29 + (1 + (1 + 20 + (1 + (1 + 0))))))))))))))))) (by decide)
    apply rt_fromAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 16 (by decide))
    apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 17 (by decide))
    apply rt_smallInt 2 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 18 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 19 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 20 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 21 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 22 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 23 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 4 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 24 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 25 (by decide)) hlk43 decode_mv3FnBody_43 ⟨hcfg, rfl, rfl, rfl, isL, _, hisLC, rfl, rfl⟩
    apply rt_toAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 26 (by decide))
    apply rt_smallInt 15 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 27 (by decide))
    apply rt_invoke cert_mv3_fn66_ONE_M hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 28 (by decide)) hlk66 decode_mv3FnBody_66 ⟨hcfg, htbl, rfl, rfl, rfl, isL, _, hisLC, rfl, rfl⟩
    apply rt_smallInt 4 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 29 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 30 (by decide)) hlk43 decode_mv3FnBody_43 ⟨hcfg, rfl, rfl, rfl, ef3OneMinus isL, _, mv2_ef3_sub_canon _ _, rfl, rfl⟩
    apply rt_fromAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 31 (by decide))
    apply rt_swap hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 32 (by decide))
    exact runsTo_refl _
  have h1 := hLoop1 6 r144 EF3.one
    (encodeEF3_24 alpha :: stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest)
    (by decide) (by decide) hr144Sz mv3_air_ef3_one_canon (fun i hi => by rw [hr144Ext i hi]; exact hrC i (by omega))
  have hisFEq : (List.range 6).foldl (fun a i => EF3.mul a (ef3OneMinus (decodeEF3_24 (r144.extract (24 * i) (24 * (i + 1)))))) EF3.one =
      (List.range 6).foldl (fun acc i => EF3.mul acc (ef3OneMinus (ef3Get (decodeEF3List rZc 7) i))) EF3.one := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil, ef3Get]
    rw [hr144Ext 0 (by decide), hr144Ext 1 (by decide), hr144Ext 2 (by decide), hr144Ext 3 (by decide), hr144Ext 4 (by decide), hr144Ext 5 (by decide),
        mv3_air_decodeEF3List_getD rZc 7 0 (by decide), mv3_air_decodeEF3List_getD rZc 7 1 (by decide), mv3_air_decodeEF3List_getD rZc 7 2 (by decide),
        mv3_air_decodeEF3List_getD rZc 7 3 (by decide), mv3_air_decodeEF3List_getD rZc 7 4 (by decide), mv3_air_decodeEF3List_getD rZc 7 5 (by decide)]
  rw [hisFEq] at h1
  have hisFC : ((List.range 6).foldl (fun acc i => EF3.mul acc (ef3OneMinus (ef3Get (decodeEF3List rZc 7) i))) EF3.one).canonical := by
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact mv2_ef3_mul_canon _ _
  have h2 := hLoop2 6 r144 EF3.one
    (encodeEF3_24 ((List.range 6).foldl (fun acc i => EF3.mul acc (ef3OneMinus (ef3Get (decodeEF3List rZc 7) i))) EF3.one) ::
     encodeEF3_24 alpha :: stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest)
    (by decide) (by decide) hr144Sz mv3_air_ef3_one_canon (fun i hi => by rw [hr144Ext i hi]; exact hrC i (by omega))
  have hisLEq : (List.range 6).foldl (fun a i => EF3.mul a (decodeEF3_24 (r144.extract (24 * i) (24 * (i + 1))))) EF3.one =
      (List.range 6).foldl (fun acc i => EF3.mul acc (ef3Get (decodeEF3List rZc 7) i)) EF3.one := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil, ef3Get]
    rw [hr144Ext 0 (by decide), hr144Ext 1 (by decide), hr144Ext 2 (by decide), hr144Ext 3 (by decide), hr144Ext 4 (by decide), hr144Ext 5 (by decide),
        mv3_air_decodeEF3List_getD rZc 7 0 (by decide), mv3_air_decodeEF3List_getD rZc 7 1 (by decide), mv3_air_decodeEF3List_getD rZc 7 2 (by decide),
        mv3_air_decodeEF3List_getD rZc 7 3 (by decide), mv3_air_decodeEF3List_getD rZc 7 4 (by decide), mv3_air_decodeEF3List_getD rZc 7 5 (by decide)]
  rw [hisLEq] at h2
  have hisLC : ((List.range 6).foldl (fun acc i => EF3.mul acc (ef3Get (decodeEF3List rZc 7) i)) EF3.one).canonical := by
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact mv2_ef3_mul_canon _ _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPre1 h1) (hMid _ hisFC)) h2) (hPost _ _ hisLC))



/-! ## Section 3: Phase 2a (`EXPAND_EQ` + `prog320` Loop 3, ops `73..143`) -/

private theorem mv3_air_packed_mul_scalar {M : Nat} {w : Int} {s : Nat}
    (hw : PackedBound M w) (hs : s ≤ PNat) (hM : M * PNat < 256 ^ 17) :
    PackedBound (M * s + 1) (w * Int.ofNat s) ∧
    unpack17 (w * Int.ofNat s) = ef3Scale (unpack17 w) (Int.ofNat s % P) := by
  have h17 : M < 256 ^ 17 := by
    have h1 : 1 ≤ PNat := by decide
    have : M * 1 ≤ M * PNat := Nat.mul_le_mul_left M h1
    omega
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩ := hw
  have hmul : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) * Int.ofNat s =
      Int.ofNat ((x0 * s) + 256 ^ 17 * ((x1 * s) + 256 ^ 17 * (x2 * s))) := by
    apply congrArg Int.ofNat
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc]
  have hlt0 : x0 * s < M * s + 1 := by
    have : x0 * s ≤ M * s := Nat.mul_le_mul_right s (by omega); omega
  have hlt1 : x1 * s < M * s + 1 := by
    have : x1 * s ≤ M * s := Nat.mul_le_mul_right s (by omega); omega
  have hlt2 : x2 * s < M * s + 1 := by
    have : x2 * s ≤ M * s := Nat.mul_le_mul_right s (by omega); omega
  have hMs : M * s < 256 ^ 17 := by
    have : M * s ≤ M * PNat := Nat.mul_le_mul_left M hs; omega
  refine ⟨⟨x0 * s, x1 * s, x2 * s, hlt0, hlt1, hlt2, hmul⟩, ?_⟩
  rw [hmul, unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold ef3Scale
  congr 1 <;> (simp only [Int.ofNat_eq_natCast, Int.natCast_mul]; rw [mv3_air_int_mul_mod_l, mv3_air_int_mul_mod_r])

private theorem mv3_air_packed_add_unp {M1 M2 : Nat} {u v : Int}
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) (hM : M1 + M2 < 256 ^ 17) :
    PackedBound (M1 + M2) (u + v) ∧ unpack17 (u + v) = EF3.add (unpack17 u) (unpack17 v) := by
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩ := hu
  obtain ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩ := hv
  have hsum : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) +
              Int.ofNat (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2)) =
              Int.ofNat ((x0 + y0) + 256 ^ 17 * ((x1 + y1) + 256 ^ 17 * (x2 + y2))) := by
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]; omega
  refine ⟨⟨x0 + y0, x1 + y1, x2 + y2, by omega, by omega, by omega, hsum⟩, ?_⟩
  rw [hsum, unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.add fAdd
  congr 1 <;> simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.add_emod_emod, Int.emod_add_emod]

private theorem mv3_air_decodeNatLE_lt : ∀ (l : List UInt8), decodeNatLE l < 256 ^ l.length
  | [] => by decide
  | b :: tl => by
    have ih := mv3_air_decodeNatLE_lt tl
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [decodeNatLE, List.length_cons, Nat.pow_succ]; omega

private theorem mv3_air_bin2num_u16 (bs : ByteArray) (hsz : bs.size = 2) :
    decodeScriptNum (bs ++ ByteArray.mk #[0x00]) = Int.ofNat (decodeNatLE bs.data.toList) ∧
    decodeNatLE bs.data.toList < 65536 ∧
    (bs ++ ByteArray.mk #[0x00]).data.size ≤ 10000 := by
  have hle : decodeNatLE bs.data.toList < 256 ^ 2 := by
    have := mv3_air_decodeNatLE_lt bs.data.toList
    have hlen : bs.data.toList.length = 2 := hsz
    rw [hlen] at this; exact this
  have hsz3 : (bs ++ ByteArray.mk #[0x00]).data.size = 3 := by
    change (bs ++ ByteArray.mk #[0x00]).size = 3; rw [mv2_ba_size_append, hsz]; decide
  exact ⟨decodeScriptNum_append_zero bs, by omega, by omega⟩

private theorem mv3_air_bin2num_u64 (bs : ByteArray) (hsz : bs.size = 8) :
    decodeScriptNum (bs ++ ByteArray.mk #[0x00]) = Int.ofNat (decodeNatLE bs.data.toList) ∧
    decodeNatLE bs.data.toList < 256 ^ 8 ∧
    (bs ++ ByteArray.mk #[0x00]).data.size ≤ 10000 := by
  have hle : decodeNatLE bs.data.toList < 256 ^ 8 := by
    have := mv3_air_decodeNatLE_lt bs.data.toList
    have hlen : bs.data.toList.length = 8 := hsz
    rw [hlen] at this; exact this
  have hsz9 : (bs ++ ByteArray.mk #[0x00]).data.size = 9 := by
    change (bs ++ ByteArray.mk #[0x00]).size = 9; rw [mv2_ba_size_append, hsz]; decide
  exact ⟨decodeScriptNum_append_zero bs, hle, by omega⟩



set_option maxHeartbeats 800000 in
private theorem fn83_phase2a (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (notLastB isLastB isFirstB alphaB stateOut stateIn prog320 dig col next rZc : ByteArray) (rest altOut : List ByteArray)
    (hcolSz : col.size = 768) (hprogSz : prog320.size = 320)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical)
    (hprogImmC : ∀ k < 32, FpCanon (readU64LEInt prog320 (64 + 8 * k))) :
    let colL := decodeEF3List col 32
    let isPc := expandEqBitsEF3 ((colL.drop 11).take 5)
    let progCtlV := (List.range 32).foldl (fun acc k =>
      EF3.add acc (ef3Scale (ef3Get isPc k) (Int.ofNat (readU16LE prog320 (2 * k))))) EF3.zero
    let progImmV := (List.range 32).foldl (fun acc k =>
      EF3.add acc (ef3Scale (ef3Get isPc k) (readU64LEInt prog320 (64 + 8 * k) % P))) EF3.zero
    RunsTo 4264
      { ops := mv3FnOps_83, ip := 73, codeSep := cs,
        stack := notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 143, codeSep := cs,
        stack := encodeEF3_24 progImmV :: encodeEF3_24 progCtlV ::
                 notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk43 := mv3_lk_small htbl 4 0x04 mv3FnBody_43 (mv3_enc_small 4 (by decide) (by decide)) mv3FnLookup_43
  have hlk58 := mv3_lk_small htbl 7 0x07 mv3FnBody_58 (mv3_enc_small 7 (by decide) (by decide)) mv3FnLookup_58
  have hlk57 := mv3FnLookup_of_hasTable htbl mv3FnLookup_57
  let frame10 := notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest
  let colTail := col.extract 264 768
  have hcolTailSz : colTail.size = 504 := by rw [ba_size_extract col 264 768 (by omega), hcolSz]; decide
  have hpcEq : colTail.extract 0 120 = col.extract 264 384 := by
    have h := ba_extract_extract col 264 768 0 120 (by decide) (by omega); simpa only [Nat.add_zero] using h
  have hpcSz : (col.extract 264 384).size = 120 := by rw [ba_size_extract col 264 384 (by omega), hcolSz]; decide
  have hpcSub : ∀ i < 5, (col.extract 264 384).extract (24 * i) (24 * (i + 1)) = col.extract (24 * (11 + i)) (24 * (11 + i + 1)) := fun i hi => by
    have h := ba_extract_extract col 264 384 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 264 + 24 * i = 24 * (11 + i) by omega,
        show 24 * (11 + i) + 24 = 24 * (11 + i + 1) by omega] at h; exact h
  have hpcC : ∀ i < 5, (decodeEF3_24 ((col.extract 264 384).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    rw [hpcSub i hi]; exact hcolC (11 + i) (by omega)
  have hdecPc : decodeEF3List (col.extract 264 384) 5 = ((decodeEF3List col 32).drop 11).take 5 := by
    apply List.ext_getElem
    · rw [mv2_decodeEF3List_length, List.length_take, List.length_drop, mv2_decodeEF3List_length]; decide
    · intro i h1 h2
      have hi : i < 5 := by rw [mv2_decodeEF3List_length] at h1; exact h1
      have hg1 := mv3_air_decodeEF3List_getD (col.extract 264 384) 5 i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at hg1
      have hg2 := mv3_air_decodeEF3List_getD col 32 (11 + i) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [mv2_decodeEF3List_length]; omega)] at hg2
      simp only [Option.getD_some, List.getElem_take, List.getElem_drop] at hg1 hg2 ⊢
      rw [hg1, hpcSub i hi, ← hg2]
  let pcBits := decodeEF3List (col.extract 264 384) 5
  have hpcBitsLen : pcBits.length = 5 := mv2_decodeEF3List_length _ 5
  have hpcBitsC : ∀ r ∈ pcBits, r.canonical := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi5 : i < 5 := by rw [hpcBitsLen] at hi; exact hi
    have hg := mv3_air_decodeEF3List_getD (col.extract 264 384) 5 i hi5
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hg
    simp only [Option.getD_some] at hg; rw [hg]; exact hpcC i hi5
  let ws := expandEqSpec pcBits
  let isPc := expandEqBitsEF3 pcBits
  have ⟨hwsLen, hwsMap⟩ := mv3_air_expandEqSpec_map pcBits (by omega) (by omega) hpcBitsC
  have hwsLen32 : ws.length = 32 := by simpa [hpcBitsLen] using hwsLen
  have hisPcLen : isPc.length = 32 := by rw [mv3_air_expandEqBits_length, hpcBitsLen]
  have ⟨bs, hbsLen, hbsSum, hbsBd⟩ := mv3_air_expandEqSpec_sumBound5 pcBits hpcBitsLen hpcBitsC
  have hpickProg : (ws.map encodeScriptNum ++ frame10)[38]? = some prog320 := by
    rw [List.getElem?_append_right (by simp [hwsLen32]), show 38 - (ws.map encodeScriptNum).length = 6 by simp [hwsLen32]]; rfl
  have hPre : RunsTo 2862
      { ops := mv3FnOps_83, ip := 73, codeSep := cs, stack := frame10,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 90, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum 0 :: prog320.extract 64 320 :: prog320.extract 0 64 ::
                 (ws.map encodeScriptNum ++ frame10),
        altStack := altOut, controlStack := .loop 89 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 2845 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))))))))) (by decide)
    apply rt_smallInt 8 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 33 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 34 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x01]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 35 (by decide)) (by decide) (by decide)
    rw [mv3_air_enc_264]
    apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 36 (by decide)) (fitsNum_small 264 (by decide)) (by omega)
    rw [hcolSz]
    apply rt_nip hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 37 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x78]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 38 (by decide)) (by decide) (by decide)
    rw [mv3_air_enc_120]
    apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c1 39 (by decide)) (fitsNum_small 120 (by decide)) (by rw [hcolTailSz]; decide)
    rw [hpcEq]
    apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 0 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x31]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 1 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn57_EXPAND_EQ hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 2 (by decide)) hlk57 decode_mv3FnBody_57
      ⟨hcfg, htbl, rfl, rfl, 5, col.extract 264 384, frame10, by decide, by decide, hpcSz, hpcC, by decide, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x26]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 3 (by decide)) (by decide) (by decide)
    rw [mv3_air_enc_38]
    apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 4 (by decide)) (fitsNum_small 38 (by decide)) hpickProg
    apply rt_push (.direct 1) (ByteArray.mk #[0x40]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 5 (by decide)) (by decide) (by decide)
    rw [mv3_air_enc_64]
    apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 6 (by decide)) (fitsNum_small 64 (by decide)) (by omega)
    rw [hprogSz]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 7 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 8 (by decide)) (by decide) (by decide)
    exact runsTo_begin _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 9 (by decide))
  let ctlTerm (k : Nat) : EF3 := ef3Scale (ef3Get isPc k) (Int.ofNat (readU16LE prog320 (2 * k)))
  let immTerm (k : Nat) : EF3 := ef3Scale (ef3Get isPc k) (readU64LEInt prog320 (64 + 8 * k) % P)
  have hLoop : ∀ (m : Nat) (accImm accCtl : Int),
      1 ≤ m → m ≤ 32 →
      PackedBound ((bs.take (32 - m)).sum * PNat + (32 - m) + 1) accImm →
      PackedBound ((bs.take (32 - m)).sum * 65536 + (32 - m) + 1) accCtl →
      ∃ accImmF accCtlF,
        PackedBound (bs.sum * PNat + 33) accImmF ∧
        PackedBound (bs.sum * 65536 + 33) accCtlF ∧
        unpack17 accImmF = (List.range m).reverse.foldl (fun a j => EF3.add a (immTerm j)) (unpack17 accImm) ∧
        unpack17 accCtlF = (List.range m).reverse.foldl (fun a j => EF3.add a (ctlTerm j)) (unpack17 accCtl) ∧
        RunsTo (41 * m)
          { ops := mv3FnOps_83, ip := 90, codeSep := cs,
            stack := encodeScriptNum accImm :: encodeScriptNum accCtl ::
                     prog320.extract 64 (64 + 8 * m) :: prog320.extract 0 (2 * m) ::
                     ((ws.drop (32 - m)).map encodeScriptNum ++ frame10),
            altStack := altOut, controlStack := .loop 89 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_83, ip := 131, codeSep := cs,
            stack := encodeScriptNum accImmF :: encodeScriptNum accCtlF ::
                     ByteArray.empty :: ByteArray.empty :: frame10,
            altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro m; induction m with
    | zero => intro _ _ h1; omega
    | succ k ih =>
      intro accImm accCtl _ hk hImmB hCtlB
      have hact1 : executionIsActive (.loop 89 false :: ctrl) = true := by simpa [executionIsActive] using hact
      let idxW := 32 - (k + 1)
      have hidxW : idxW < ws.length := by dsimp only [idxW]; rw [hwsLen32]; omega
      have hidxB : idxW < bs.length := by dsimp only [idxW]; rw [hbsLen]; omega
      have hkIsPc : k < isPc.length := by rw [hisPcLen]; omega
      let w := ws.getD idxW 0
      let bw := bs.getD idxW 0
      have hwDrop : ws.drop idxW = w :: ws.drop (32 - k) := by
        rw [List.drop_eq_getElem_cons hidxW, show idxW + 1 = 32 - k by omega]
        simp only [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxW, Option.getD_some]
      have hsumStep : (bs.take (32 - k)).sum = (bs.take idxW).sum + bw := by
        have htk : bs.take (32 - k) = bs.take idxW ++ [bw] := by
          rw [show 32 - k = idxW + 1 by omega, List.take_add_one, List.getElem?_eq_getElem hidxB]
          simp only [Option.toList, bw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxB, Option.getD_some]
        rw [htk, mv3_air_list_sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
      have hsumLe : (bs.take (32 - k)).sum ≤ bs.sum := by
        have hsp := List.take_append_drop (32 - k) bs
        have := congrArg List.sum hsp
        rw [mv3_air_list_sum_append] at this; omega
      have hbwLe : bw ≤ bs.sum := by omega
      have hwB : PackedBound bw w := hbsBd idxW (by omega)
      have hwUnp : unpack17 w = ef3Get isPc k := by
        have hmapElem : (ws.map unpack17)[idxW]? = some (unpack17 w) := by
          rw [List.getElem?_map, List.getElem?_eq_getElem hidxW]
          simp only [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxW, Option.getD_some]; rfl
        have hrevLen : idxW < isPc.reverse.length := by rw [List.length_reverse, hisPcLen]; omega
        rw [hwsMap, List.getElem?_eq_getElem hrevLen, List.getElem_reverse] at hmapElem
        have heq := Option.some.inj hmapElem
        unfold ef3Get; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkIsPc, Option.getD_some]
        have hgetEq : ∀ {a b : Nat} (ha : a < isPc.length) (hb : b < isPc.length), a = b → isPc[a]'ha = isPc[b]'hb :=
          fun _ _ h => by subst h; rfl
        exact heq.symm.trans (hgetEq _ _ (by rw [hisPcLen]; omega))
      let ctlCur := prog320.extract 0 (2 * (k + 1))
      let immCur := prog320.extract 64 (64 + 8 * (k + 1))
      have hctlCurSz : ctlCur.size = 2 * (k + 1) := by rw [ba_size_extract prog320 0 _ (by omega), hprogSz]; omega
      have himmCurSz : immCur.size = 8 * (k + 1) := by rw [ba_size_extract prog320 64 _ (by omega), hprogSz]; omega
      have hctlPre : ctlCur.extract 0 (2 * k) = prog320.extract 0 (2 * k) := by
        have h := ba_extract_extract prog320 0 (2 * (k + 1)) 0 (2 * k) (by omega) (by omega); simpa using h
      have hctlTail : ctlCur.extract (2 * k) ctlCur.size = prog320.extract (2 * k) (2 * k + 2) := by
        rw [hctlCurSz]; have h := ba_extract_extract prog320 0 (2 * (k + 1)) (2 * k) 2 (by omega) (by omega)
        simpa [show 2 * k + 2 = 2 * (k + 1) by omega] using h
      have himmPre : immCur.extract 0 (8 * k) = prog320.extract 64 (64 + 8 * k) := by
        have h := ba_extract_extract prog320 64 (64 + 8 * (k + 1)) 0 (8 * k) (by omega) (by omega); simpa using h
      have himmTail : immCur.extract (8 * k) immCur.size = prog320.extract (64 + 8 * k) (64 + 8 * k + 8) := by
        rw [himmCurSz]; have h := ba_extract_extract prog320 64 (64 + 8 * (k + 1)) (8 * k) 8 (by omega) (by omega)
        simpa [show 8 * k + 8 = 8 * (k + 1) by omega, show 64 + 8 * k + 8 = 64 + 8 * (k + 1) by omega] using h
      let ctlVal := readU16LE prog320 (2 * k)
      let immValN := decodeNatLE (prog320.extract (64 + 8 * k) (64 + 8 * k + 8)).data.toList
      have hctlTailSz : (prog320.extract (2 * k) (2 * k + 2)).size = 2 := by rw [ba_size_extract prog320 _ _ (by omega), hprogSz]; omega
      have himmTailSz : (prog320.extract (64 + 8 * k) (64 + 8 * k + 8)).size = 8 := by rw [ba_size_extract prog320 _ _ (by omega), hprogSz]; omega
      have ⟨hctlDec, hctlLt, hctlCatSz⟩ := mv3_air_bin2num_u16 _ hctlTailSz
      have ⟨himmDec, himmLt, himmCatSz⟩ := mv3_air_bin2num_u64 _ himmTailSz
      have himmLtP : immValN < PNat := by
        have hc := hprogImmC k (by omega)
        have hP : (P : Int) = Int.ofNat PNat := rfl
        have hlt := hc.2; unfold readU64LEInt at hlt
        rw [hP] at hlt; exact Int.ofNat_lt.mp hlt
      have hctlLtP : ctlVal < PNat := by
        have h1 : 65536 < PNat := by decide
        have h2 : ctlVal < 65536 := hctlLt
        omega
      have hBig : (62 * PNat + 2) * PNat + 33 < 128 * 256 ^ 16 := by decide
      have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
      have hbwPN : bw * PNat < 256 ^ 17 := by
        have : bw * PNat ≤ (62 * PNat + 2) * PNat := Nat.mul_le_mul_right PNat (by omega); omega
      have ⟨hImmMulB, hImmMulU⟩ := mv3_air_packed_mul_scalar hwB (by omega : immValN ≤ PNat) hbwPN
      have ⟨hCtlMulB, hCtlMulU⟩ := mv3_air_packed_mul_scalar hwB (by omega : ctlVal ≤ PNat) hbwPN
      have hImmM1 : bw * immValN + 1 + ((bs.take idxW).sum * PNat + idxW + 1) < 256 ^ 17 := by
        have h1 : bw * immValN ≤ bw * PNat := Nat.mul_le_mul_left bw (by omega)
        have h2 : (bs.take idxW).sum * PNat + bw * PNat = (bs.take (32 - k)).sum * PNat := by rw [hsumStep, Nat.add_mul]
        have h3 : (bs.take (32 - k)).sum * PNat ≤ (62 * PNat + 2) * PNat := Nat.mul_le_mul_right PNat (by omega)
        omega
      have hctl65 : ctlVal ≤ 65536 := by have : ctlVal < 65536 := hctlLt; omega
      have hCtlM1 : bw * ctlVal + 1 + ((bs.take idxW).sum * 65536 + idxW + 1) < 256 ^ 17 := by
        have h1 : bw * ctlVal ≤ bw * 65536 := Nat.mul_le_mul_left bw hctl65
        have h2 : (bs.take idxW).sum * 65536 + bw * 65536 = (bs.take (32 - k)).sum * 65536 := by rw [hsumStep, Nat.add_mul]
        have h3 : (bs.take (32 - k)).sum * 65536 ≤ (62 * PNat + 2) * PNat := by
          have : 65536 ≤ PNat := by decide
          calc (bs.take (32 - k)).sum * 65536 ≤ (62 * PNat + 2) * 65536 := Nat.mul_le_mul_right 65536 (by omega)
            _ ≤ (62 * PNat + 2) * PNat := Nat.mul_le_mul_left _ this
        omega
      have hImmB' : PackedBound ((bs.take idxW).sum * PNat + idxW + 1) accImm := hImmB
      have hCtlB' : PackedBound ((bs.take idxW).sum * 65536 + idxW + 1) accCtl := hCtlB
      have ⟨hImmAddB0, hImmAddU⟩ := mv3_air_packed_add_unp hImmMulB hImmB' hImmM1
      have ⟨hCtlAddB0, hCtlAddU⟩ := mv3_air_packed_add_unp hCtlMulB hCtlB' hCtlM1
      have hImmAddB : PackedBound ((bs.take (32 - k)).sum * PNat + (32 - k) + 1) (w * Int.ofNat immValN + accImm) := by
        refine packedBound_mono ?_ hImmAddB0
        have h1 : bw * immValN ≤ bw * PNat := Nat.mul_le_mul_left bw (by omega)
        rw [hsumStep, Nat.add_mul]; omega
      have hCtlAddB : PackedBound ((bs.take (32 - k)).sum * 65536 + (32 - k) + 1) (w * Int.ofNat ctlVal + accCtl) := by
        refine packedBound_mono ?_ hCtlAddB0
        have h1 : bw * ctlVal ≤ bw * 65536 := Nat.mul_le_mul_left bw hctl65
        rw [hsumStep, Nat.add_mul]; omega
      have hCtlModEq : Int.ofNat ctlVal % P = Int.ofNat ctlVal :=
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by have : (P : Int) = Int.ofNat PNat := rfl; rw [this]; exact Int.ofNat_lt.mpr hctlLtP)
      have hImmU' : unpack17 (w * Int.ofNat immValN + accImm) = EF3.add (unpack17 accImm) (immTerm k) := by
        rw [hImmAddU, mv3_air_ef3_add_comm, hImmMulU, hwUnp]; rfl
      have hCtlU' : unpack17 (w * Int.ofNat ctlVal + accCtl) = EF3.add (unpack17 accCtl) (ctlTerm k) := by
        rw [hCtlAddU, mv3_air_ef3_add_comm, hCtlMulU, hwUnp, hCtlModEq]
      have hsubCtl : Int.ofNat ctlCur.data.size - Int.ofNat 2 = Int.ofNat (2 * k) := by
        change Int.ofNat ctlCur.size - Int.ofNat 2 = Int.ofNat (2 * k); rw [hctlCurSz]; simp only [Int.ofNat_eq_natCast]; omega
      have hsubImm : Int.ofNat immCur.data.size - Int.ofNat 8 = Int.ofNat (8 * k) := by
        change Int.ofNat immCur.size - Int.ofNat 8 = Int.ofNat (8 * k); rw [himmCurSz]; simp only [Int.ofNat_eq_natCast]; omega
      have hctlPreSz : (prog320.extract 0 (2 * k)).data.size = 2 * k := by
        change (prog320.extract 0 (2 * k)).size = 2 * k; rw [ba_size_extract prog320 0 _ (by omega), hprogSz]; omega
      have hfitW : FitsNum w := packedBound_fitsNum (by
        have hsmall : 62 * PNat + 2 < 128 * 256 ^ 16 := by decide
        omega) hwB
      have hfitImmMul : FitsNum (w * Int.ofNat immValN) := packedBound_fitsNum (by
        have h1 : bw * immValN ≤ bw * PNat := Nat.mul_le_mul_left bw (by omega)
        have h2 : bw * PNat ≤ (62 * PNat + 2) * PNat := Nat.mul_le_mul_right PNat (by omega)
        omega) hImmMulB
      have hfitCtlMul : FitsNum (w * Int.ofNat ctlVal) := packedBound_fitsNum (by
        have h1 : bw * ctlVal ≤ bw * PNat := Nat.mul_le_mul_left bw (by omega)
        have h2 : bw * PNat ≤ (62 * PNat + 2) * PNat := Nat.mul_le_mul_right PNat (by omega)
        omega) hCtlMulB
      have hfitImmAcc : FitsNum accImm := packedBound_fitsNum (by
        have h1 : (bs.take idxW).sum ≤ bs.sum := by
          have := congrArg List.sum (List.take_append_drop idxW bs); rw [mv3_air_list_sum_append] at this; omega
        have h2 : (bs.take idxW).sum * PNat ≤ (62 * PNat + 2) * PNat := Nat.mul_le_mul_right PNat (by omega)
        dsimp only [idxW] at h2 ⊢; omega) hImmB
      have hfitCtlAcc : FitsNum accCtl := packedBound_fitsNum (by
        have h1 : (bs.take idxW).sum ≤ bs.sum := by
          have := congrArg List.sum (List.take_append_drop idxW bs); rw [mv3_air_list_sum_append] at this; omega
        have h2 : (bs.take idxW).sum * 65536 ≤ (62 * PNat + 2) * PNat := by
          have : 65536 ≤ PNat := by decide
          calc (bs.take idxW).sum * 65536 ≤ (62 * PNat + 2) * 65536 := Nat.mul_le_mul_right 65536 (by omega)
            _ ≤ (62 * PNat + 2) * PNat := Nat.mul_le_mul_left _ this
        dsimp only [idxW] at h2 ⊢; rw [Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add h2 (by omega)) hBig) hCtlB
      have hfitImmNew : FitsNum (w * Int.ofNat immValN + accImm) := packedBound_fitsNum (by
        have h2 : (bs.take (32 - k)).sum * PNat ≤ (62 * PNat + 2) * PNat := Nat.mul_le_mul_right PNat (by omega)
        omega) hImmAddB
      have hfitCtlNew : FitsNum (w * Int.ofNat ctlVal + accCtl) := packedBound_fitsNum (by
        have : 65536 ≤ PNat := by decide
        have h2 : (bs.take (32 - k)).sum * 65536 ≤ (62 * PNat + 2) * PNat :=
          calc (bs.take (32 - k)).sum * 65536 ≤ (62 * PNat + 2) * 65536 := Nat.mul_le_mul_right 65536 (by omega)
            _ ≤ (62 * PNat + 2) * PNat := Nat.mul_le_mul_left _ this
        rw [Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add h2 (by omega)) hBig) hCtlAddB
      have himmPreSz : (prog320.extract 64 (64 + 8 * k)).data.size = 8 * k := by
        change (prog320.extract 64 (64 + 8 * k)).size = 8 * k; rw [ba_size_extract prog320 64 _ (by omega), hprogSz]; omega
      have hfitImmVal : FitsNum (Int.ofNat immValN) :=
        fitsNum_small immValN (by have hP10 : PNat < 256 ^ 10 := (by decide); omega)
      have hBody : RunsTo 40
          { ops := mv3FnOps_83, ip := 90, codeSep := cs,
            stack := encodeScriptNum accImm :: encodeScriptNum accCtl :: immCur :: ctlCur ::
                     ((ws.drop idxW).map encodeScriptNum ++ frame10),
            altStack := altOut, controlStack := .loop 89 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_83, ip := 130, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (8 * k) == 0) then 1 else 0) ::
                     encodeScriptNum (w * Int.ofNat immValN + accImm) ::
                     encodeScriptNum (w * Int.ofNat ctlVal + accCtl) ::
                     prog320.extract 64 (64 + 8 * k) :: prog320.extract 0 (2 * k) ::
                     ((ws.drop (32 - k)).map encodeScriptNum ++ frame10),
            altStack := altOut, controlStack := .loop 89 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        rw [hwDrop]; simp only [List.map_cons, List.cons_append]
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))) (by decide)
        apply rt_smallInt 3 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 10 (by decide))
        apply rt_roll hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 11 (by decide)) (fitsNum_small 3 (by decide)) rfl
        apply rt_size hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 12 (by decide))
        apply rt_smallInt 2 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 13 (by decide))
        apply rt_sub hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 14 (by decide)) (fitsNum_small _ (by change ctlCur.size < 256 ^ 10; omega)) (fitsNum_small 2 (by decide)) (by rw [hsubCtl]; exact fitsNum_small _ (by omega))
        rw [hsubCtl]
        apply rt_split hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 15 (by decide)) (fitsNum_small _ (by omega)) (by omega)
        rw [hctlPre, hctlTail]
        apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 16 (by decide)) (by decide) (by decide)
        apply rt_cat hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 17 (by decide)) hctlCatSz
        have hctlDec' : decodeScriptNum (prog320.extract (2 * k) (2 * k + 2) ++ ByteArray.mk #[0x00]) = Int.ofNat ctlVal := hctlDec
        apply rt_bin2num hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 18 (by decide)) hctlCatSz (by rw [hctlDec']; exact fitsNum_small ctlVal (by have : ctlVal < 65536 := hctlLt; omega))
        rw [hctlDec']
        apply rt_toAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 19 (by decide))
        apply rt_smallInt 3 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 20 (by decide))
        apply rt_roll hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 21 (by decide)) (fitsNum_small 3 (by decide)) rfl
        apply rt_size hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 22 (by decide))
        apply rt_smallInt 8 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 23 (by decide))
        apply rt_sub hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 24 (by decide)) (fitsNum_small _ (by change immCur.size < 256 ^ 10; omega)) (fitsNum_small 8 (by decide)) (by rw [hsubImm]; exact fitsNum_small _ (by omega))
        rw [hsubImm]
        apply rt_split hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 25 (by decide)) (fitsNum_small _ (by omega)) (by omega)
        rw [himmPre, himmTail]
        apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 26 (by decide)) (by decide) (by decide)
        apply rt_cat hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 27 (by decide)) himmCatSz
        have himmDec' : decodeScriptNum (prog320.extract (64 + 8 * k) (64 + 8 * k + 8) ++ ByteArray.mk #[0x00]) = Int.ofNat immValN := himmDec
        apply rt_bin2num hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 28 (by decide)) himmCatSz (by rw [himmDec']; exact hfitImmVal)
        rw [himmDec']
        apply rt_toAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 29 (by decide))
        apply rt_smallInt 4 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 30 (by decide))
        apply rt_roll hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 31 (by decide)) (fitsNum_small 4 (by decide)) rfl
        apply rt_dup hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 32 (by decide))
        apply rt_fromAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 33 (by decide))
        apply rt_mul hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 34 (by decide)) hfitW hfitImmVal hfitImmMul
        apply rt_smallInt 4 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 35 (by decide))
        apply rt_roll hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 36 (by decide)) (fitsNum_small 4 (by decide)) rfl
        apply rt_add hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 37 (by decide)) hfitImmMul hfitImmAcc hfitImmNew
        apply rt_swap hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 38 (by decide))
        apply rt_fromAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c2 39 (by decide))
        apply rt_mul hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 0 (by decide)) hfitW (fitsNum_small ctlVal (by omega)) hfitCtlMul
        apply rt_smallInt 4 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 1 (by decide))
        apply rt_roll hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 2 (by decide)) (fitsNum_small 4 (by decide)) rfl
        apply rt_add hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 3 (by decide)) hfitCtlMul hfitCtlAcc hfitCtlNew
        apply rt_swap hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 4 (by decide))
        apply rt_smallInt 2 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 5 (by decide))
        apply rt_pick hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 6 (by decide)) (fitsNum_small 2 (by decide)) rfl
        apply rt_size hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 7 (by decide))
        rw [himmPreSz]
        apply rt_nip hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 8 (by decide))
        apply rt_not hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 9 (by decide)) (fitsNum_small (8 * k) (by omega))
        exact runsTo_refl _
      cases k with
      | zero =>
        have hdrop32 : ws.drop 32 = [] := List.drop_eq_nil_of_le (by omega)
        have hctlE : prog320.extract 0 0 = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · change (prog320.extract 0 0).size = 0; rw [ba_size_extract prog320 0 0 (by omega)]; omega
          · intro _ h; change _ < (prog320.extract 0 0).size at h; rw [ba_size_extract prog320 0 0 (by omega)] at h; omega
        have himmE : prog320.extract 64 64 = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · change (prog320.extract 64 64).size = 0; rw [ba_size_extract prog320 64 64 (by omega)]; omega
          · intro _ h; change _ < (prog320.extract 64 64).size at h; rw [ba_size_extract prog320 64 64 (by omega)] at h; omega
        simp only [Nat.sub_zero, hdrop32, Nat.mul_zero, Nat.add_zero, hctlE, himmE, beq_self_eq_true, ↓reduceIte, List.map_nil, List.nil_append] at hBody
        have htake32 : bs.take 32 = bs := List.take_of_length_le (by omega)
        rw [show 32 - 0 = 32 by decide, htake32] at hImmAddB hCtlAddB
        have hExit := runsTo_until_exit
          { ops := mv3FnOps_83, ip := 130, codeSep := cs,
            stack := encodeScriptNum 1 :: encodeScriptNum (w * Int.ofNat immValN + accImm) ::
                     encodeScriptNum (w * Int.ofNat ctlVal + accCtl) :: ByteArray.empty :: ByteArray.empty :: frame10,
            altStack := altOut, controlStack := .loop 89 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          89 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 10 (by decide)) rfl rfl mv2_toBool_one
        exact ⟨w * Int.ofNat immValN + accImm, w * Int.ofNat ctlVal + accCtl,
               packedBound_mono (by omega) hImmAddB, packedBound_mono (by omega) hCtlAddB,
               by simpa using hImmU', by simpa using hCtlU', rt_cast_cost (by decide) (runsTo_trans hBody hExit)⟩
      | succ k' =>
        have hcond : (Int.ofNat (8 * (k' + 1)) == 0) = false := by simp [BEq.beq]; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBody
        have hCont := runsTo_until_continue
          { ops := mv3FnOps_83, ip := 130, codeSep := cs,
            stack := encodeScriptNum 0 :: encodeScriptNum (w * Int.ofNat immValN + accImm) ::
                     encodeScriptNum (w * Int.ofNat ctlVal + accCtl) ::
                     prog320.extract 64 (64 + 8 * (k' + 1)) :: prog320.extract 0 (2 * (k' + 1)) ::
                     ((ws.drop (32 - (k' + 1))).map encodeScriptNum ++ frame10),
            altStack := altOut, controlStack := .loop 89 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          89 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 10 (by decide)) rfl rfl mv2_toBool_zero
        have ⟨accImmF, accCtlF, hIFB, hCFB, hIFU, hCFU, hRec⟩ := ih _ _ (by omega) (by omega) hImmAddB hCtlAddB
        refine ⟨accImmF, accCtlF, hIFB, hCFB, ?_, ?_, rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)⟩
        · rw [hIFU, hImmU']; simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons]
        · rw [hCFU, hCtlU']; simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons]
  have ⟨accImmF, accCtlF, hIFB, hCFB, hIFU, hCFU, hMain⟩ := hLoop 32 0 0 (by decide) (by decide)
    (by simpa using mv3_air_packedBound_one) (by simpa using mv3_air_packedBound_one)
  have hIFB' : PackedBound ((62 * PNat + 2) * PNat + 33) accImmF :=
    packedBound_mono (by have := Nat.mul_le_mul_right PNat hbsSum; omega) hIFB
  have hCFB' : PackedBound ((62 * PNat + 2) * 65536 + 33) accCtlF :=
    packedBound_mono (Nat.add_le_add_right (Nat.mul_le_mul_right 65536 hbsSum) 33) hCFB
  have hIFU' : unpack17 accImmF = (List.range 32).foldl (fun a j => EF3.add a (immTerm j)) EF3.zero := by
    rw [hIFU, mv3_air_unpack17_zero]; exact mv3_air_foldl_ef3_add_rev immTerm (fun _ => mv3_air_ef3_scale_canon _ _) (List.range 32)
  have hCFU' : unpack17 accCtlF = (List.range 32).foldl (fun a j => EF3.add a (ctlTerm j)) EF3.zero := by
    rw [hCFU, mv3_air_unpack17_zero]; exact mv3_air_foldl_ef3_add_rev ctlTerm (fun _ => mv3_air_ef3_scale_canon _ _) (List.range 32)
  have hPost : RunsTo 90
      { ops := mv3FnOps_83, ip := 131, codeSep := cs,
        stack := encodeScriptNum accImmF :: encodeScriptNum accCtlF :: ByteArray.empty :: ByteArray.empty :: frame10,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 143, codeSep := cs,
        stack := encodeEF3_24 (unpack17 accImmF) :: encodeEF3_24 (unpack17 accCtlF) :: frame10,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 19 + (1 + (1 + 20 + (1 + (1 + (1 + 19 + (1 + (1 + 20 + (1 + (1 + (1 + 0)))))))))))) (by decide)
    apply rt_smallInt 7 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 11 (by decide))
    apply mv3_air_rt_unpkSk hcfg hact hlk58 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 12 (by decide)) hIFB' (by decide)
    apply rt_smallInt 4 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 13 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 14 (by decide)) hlk43 decode_mv3FnBody_43 ⟨hcfg, rfl, rfl, rfl, unpack17 accImmF, _, mv3_air_unpack17_canon _, rfl, rfl⟩
    apply rt_toAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 15 (by decide))
    apply rt_smallInt 7 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 16 (by decide))
    apply mv3_air_rt_unpkSk hcfg hact hlk58 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 17 (by decide)) hCFB' (by decide)
    apply rt_smallInt 4 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 18 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 19 (by decide)) hlk43 decode_mv3FnBody_43 ⟨hcfg, rfl, rfl, rfl, unpack17 accCtlF, _, mv3_air_unpack17_canon _, rfl, rfl⟩
    apply rt_nip hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 20 (by decide))
    apply rt_nip hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 21 (by decide))
    apply rt_fromAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 22 (by decide))
    exact runsTo_refl _
  rw [hIFU', hCFU'] at hPost
  have hpcMatch : isPc = expandEqBitsEF3 (((decodeEF3List col 32).drop 11).take 5) := by
    dsimp only [isPc, pcBits]; rw [hdecPc]
  simp only [immTerm, ctlTerm, hpcMatch] at hPost
  have hMain' : RunsTo (41 * 32)
      { ops := mv3FnOps_83, ip := 90, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum 0 :: prog320.extract 64 320 :: prog320.extract 0 64 ::
                 (ws.map encodeScriptNum ++ frame10),
        altStack := altOut, controlStack := .loop 89 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 131, codeSep := cs,
        stack := encodeScriptNum accImmF :: encodeScriptNum accCtlF :: ByteArray.empty :: ByteArray.empty :: frame10,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    simpa only [show 64 + 8 * 32 = 320 by decide, show 2 * 32 = 64 by decide, show 32 - 32 = 0 by decide, List.drop_zero] using hMain
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre hMain') hPost)

set_option maxHeartbeats 800000 in


/-! ## Section 4: Phase 2a.5 (`SHR2` Base-7 Digit Horner `shrQuotEF3`, ops `143..186`) -/

private theorem mv3_concatBytes_extract (buf : ByteArray) :
    ∀ (n : Nat), buf.size = 24 * n →
      concatBytes ((List.range n).map (fun i => buf.extract (24 * i) (24 * (i + 1)))) = buf := by
  intro n; induction n generalizing buf with
  | zero =>
    intro hsz; simp only [List.range_zero, List.map_nil, concatBytes]
    apply ba_ext; apply Array.ext
    · change 0 = buf.size; omega
    · intro _ h; exact absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro hsz
    rw [mv3_air_range_succ_cons, List.map_cons, concatBytes, List.map_map]
    let head := buf.extract 0 24
    let tail := buf.extract 24 buf.size
    have htailSz : tail.size = 24 * m := by rw [ba_size_extract _ 24 _ (by omega), hsz]; omega
    have hmap : (List.range m).map ((fun i => buf.extract (24 * i) (24 * (i + 1))) ∘ (· + 1)) =
        (List.range m).map (fun i => tail.extract (24 * i) (24 * (i + 1))) := by
      apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi
      dsimp only [Function.comp, tail]
      have hex := ba_extract_extract buf 24 buf.size (24 * i) 24 (by omega) (by omega)
      rw [show 24 * (i + 1) = 24 * i + 24 by omega, hex,
          show 24 * i + 24 = 24 + 24 * i by omega,
          show 24 * (i + 1 + 1) = 24 + 24 * i + 24 by omega]
    rw [hmap, ih tail htailSz]
    apply ba_ext
    rw [ba_data_append, ba_data_extract buf 0 24 (by omega), ba_data_extract buf 24 buf.size (by omega)]
    apply Array.toList_inj.mp
    simp only [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero]
    rw [Nat.sub_zero]
    have hdrop : buf.data.toList.drop 24 = (buf.data.toList.drop 0).drop 24 := rfl
    have htake : (buf.data.toList.drop 24).take (buf.size - 24) = buf.data.toList.drop 24 :=
      List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)
    rw [htake, List.take_append_drop]

private theorem mv3_s7_horner_bound : ∀ k : Nat, k ≤ 22 →
    (7 ^ k - 1) / 6 * PNat + mv3ShrHalf7ModP.toNat < 128 * 256 ^ 16 := by
  intro k hk
  have h1 : 7 ^ k ≤ 7 ^ 22 := Nat.pow_le_pow_right (by decide) hk
  have h2 : (7 ^ k - 1) / 6 ≤ (7 ^ 22 - 1) / 6 := Nat.div_le_div_right (by omega)
  have h3 : (7 ^ k - 1) / 6 * PNat ≤ (7 ^ 22 - 1) / 6 * PNat := Nat.mul_le_mul_right PNat h2
  have h4 : (7 ^ 22 - 1) / 6 * PNat + mv3ShrHalf7ModP.toNat < 128 * 256 ^ 16 := by decide
  omega

private theorem mv3_s7_step_bound (k : Nat) :
    7 * ((7 ^ k - 1) / 6) + 1 = (7 ^ (k + 1) - 1) / 6 := by
  have hdvd : 6 ∣ (7 ^ k - 1) := by
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      obtain ⟨q, hq⟩ := ih
      have hge : 1 ≤ 7 ^ m := Nat.one_le_pow m 7 (by decide)
      refine ⟨7 * q + 1, ?_⟩
      rw [Nat.pow_succ]; omega
  obtain ⟨q, hq⟩ := hdvd
  have hge : 1 ≤ 7 ^ k := Nat.one_le_pow k 7 (by decide)
  have hq1 : (7 ^ k - 1) / 6 = q := by rw [hq]; exact Nat.mul_div_right q (by decide)
  have hq2 : 7 ^ (k + 1) - 1 = 6 * (7 * q + 1) := by rw [Nat.pow_succ]; omega
  rw [hq1, hq2, Nat.mul_div_right _ (by decide)]

private theorem mv3_pack17_add_const0 {M : Nat} {w : Int} {C : Nat}
    (hw : PackedBound M w) (hM : M + C < 256 ^ 17) :
    PackedBound (M + C) (w + Int.ofNat C) ∧
    unpack17 (w + Int.ofNat C) = ef3AddBase (unpack17 w) (Int.ofNat C) := by
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩ := hw
  have hsum : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) + Int.ofNat C =
      Int.ofNat ((x0 + C) + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) := by
    change Int.ofNat ((x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) + C) = _
    congr 1; omega
  refine ⟨⟨x0 + C, x1, x2, by omega, by omega, by omega, hsum⟩, ?_⟩
  rw [hsum, unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold ef3AddBase
  congr 1
  · simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.add_emod, Int.emod_emod]
  · simp only [Int.emod_emod]
  · simp only [Int.emod_emod]

private theorem mv3_pack17_mul7 {M : Nat} {w : Int}
    (hw : PackedBound M w) (hM : M * 7 < 256 ^ 17) :
    PackedBound (M * 7 + 1) (w * 7) ∧
    unpack17 (w * 7) = EF3.scale (unpack17 w) 7 := by
  have hMlt : M < 256 ^ 17 := by omega
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩ := hw
  have hprod : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) * 7 =
      Int.ofNat (x0 * 7 + 256 ^ 17 * (x1 * 7 + 256 ^ 17 * (x2 * 7))) := by
    change Int.ofNat ((x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) * 7) = _
    congr 1; generalize 256 ^ 17 = B
    rw [Nat.add_mul, Nat.mul_assoc B (x1 + B * x2) 7, Nat.add_mul, Nat.mul_assoc B x2 7]
  have hb0 : x0 * 7 < M * 7 + 1 := by have := Nat.mul_le_mul_right 7 (Nat.le_of_lt hx0); omega
  have hb1 : x1 * 7 < M * 7 + 1 := by have := Nat.mul_le_mul_right 7 (Nat.le_of_lt hx1); omega
  have hb2 : x2 * 7 < M * 7 + 1 := by have := Nat.mul_le_mul_right 7 (Nat.le_of_lt hx2); omega
  refine ⟨⟨x0 * 7, x1 * 7, x2 * 7, hb0, hb1, hb2, hprod⟩, ?_⟩
  rw [hprod, unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.scale fMul
  have h7c : ((7 : Nat) : Int) = 7 := rfl
  congr 1 <;> simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_emod, Int.emod_emod, h7c]

set_option maxHeartbeats 800000 in
private theorem fn83_phase2a5_s7 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (progImmB progCtlB notLastB isLastB isFirstB alphaB stateOut stateIn prog320 dig col next rZc : ByteArray)
    (rest altOut : List ByteArray)
    (hdigSz : dig.size = 528) (hcolSz : col.size = 768)
    (hdigC : ∀ i < 22, (decodeEF3_24 (dig.extract (24 * i) (24 * (i + 1)))).canonical)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical) :
    let digL := decodeEF3List dig 22
    let colL := decodeEF3List col 32
    let shrQuotV := shrQuotEF3 digL (ef3Get colL 30) (ef3Get colL 31)
    RunsTo 946
      { ops := mv3FnOps_83, ip := 143, codeSep := cs,
        stack := progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: alphaB ::
                 stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 186, codeSep := cs,
        stack := encodeEF3_24 shrQuotV :: progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: alphaB ::
                 stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk73 := mv3FnLookup_of_hasTable htbl mv3FnLookup_73
  have hlk58 := mv3_lk_small htbl 7 0x07 mv3FnBody_58 (mv3_enc_small 7 (by decide) (by decide)) mv3FnLookup_58
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  have hlk35 := mv3_lk_small htbl 1 0x01 mv3FnBody_35 (mv3_enc_small 1 (by decide) (by decide)) mv3FnLookup_35
  have hlk38 := mv3_lk_small htbl 2 0x02 mv3FnBody_38 (mv3_enc_small 2 (by decide) (by decide)) mv3FnLookup_38
  have hlk43 := mv3_lk_small htbl 4 0x04 mv3FnBody_43 (mv3_enc_small 4 (by decide) (by decide)) mv3FnLookup_43
  let frame13 := progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: alphaB ::
                 stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest
  let chunks := (List.range 22).map (fun i => dig.extract (24 * i) (24 * (i + 1)))
  have hcatDig : concatBytes chunks = dig := mv3_concatBytes_extract dig 22 hdigSz
  have hchunksSz : ∀ b ∈ chunks, b.size = 24 := by
    intro b hb; simp only [chunks, List.mem_map, List.mem_range] at hb
    rcases hb with ⟨i, hi, rfl⟩; rw [ba_size_extract dig (24 * i) (24 * (i + 1)) (by omega)]; omega
  have hdigListEq : chunks.map decodeEF3_24 = decodeEF3List dig 22 := by
    apply List.ext_getElem
    · simp [chunks, mv2_decodeEF3List_length]
    · intro i h1 h2
      have hi : i < 22 := by simp [chunks] at h1; exact h1
      have hg := mv3_air_decodeEF3List_getD dig 22 i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] at hg
      simp only [Option.getD_some] at hg
      simp only [chunks, List.getElem_map, List.getElem_range]; exact hg.symm
  have hmapRev : chunks.reverse.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) =
      (decodeEF3List dig 22).reverse.map (fun x => encodeScriptNum (pack17 x)) := by
    rw [← hdigListEq, List.map_reverse, List.map_map, List.map_map]; rfl
  have hPre : RunsTo 537
      { ops := mv3FnOps_83, ip := 143, codeSep := cs, stack := frame13,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 150, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 22) :: encodeScriptNum 0 ::
                 ((decodeEF3List dig 22).reverse.map (fun x => encodeScriptNum (pack17 x)) ++ frame13),
        altStack := altOut, controlStack := .loop 149 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (2 + 24 * 22) + (1 + (1 + 1)))))) (by decide)
    apply rt_smallInt 9 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 23 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 24 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x45]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 25 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn73_UNP_FWD_PK hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 26 (by decide)) hlk73 decode_mv3FnBody_73
      ⟨hcfg, rfl, rfl, chunks, frame13, by simp [chunks], hchunksSz, by simp [chunks], by simp [chunks], by rw [hcatDig], rfl⟩
    rw [hmapRev]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 27 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
    apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 28 (by decide)) (by decide) (by decide)
    rw [mv3_air_enc_22]
    exact runsTo_begin _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 29 (by decide))
  -- 22-iteration base-7 Horner loop (ops 150..160)
  have hLoop : ∀ (xs : List EF3) (k : Nat) (acc : Int),
      1 ≤ xs.length → k + xs.length ≤ 22 →
      (∀ x ∈ xs, x.canonical) →
      PackedBound ((7 ^ k - 1) / 6 * PNat + 1) acc →
      ∃ (accOut : Int),
        PackedBound ((7 ^ (k + xs.length) - 1) / 6 * PNat + 1) accOut ∧
        unpack17 accOut = xs.foldl (fun a x => EF3.add (EF3.scale a 7) x) (unpack17 acc) ∧
        RunsTo (10 * xs.length)
          { ops := mv3FnOps_83, ip := 150, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat xs.length) :: encodeScriptNum acc ::
                     (xs.map (fun x => encodeScriptNum (pack17 x)) ++ frame13),
            altStack := altOut, controlStack := .loop 149 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_83, ip := 160, codeSep := cs,
            stack := encodeScriptNum 0 :: encodeScriptNum accOut :: frame13,
            altStack := altOut, controlStack := ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro xs; induction xs with
    | nil => intro _ _ h1; simp at h1
    | cons x tail ih =>
      intro k acc _ hk hxsC haccB
      have hact1 : executionIsActive (.loop 149 false :: ctrl) = true := by simpa [executionIsActive] using hact
      have hxC : x.canonical := hxsC x (List.Mem.head _)
      have hM : ((7 ^ k - 1) / 6 * PNat + 1) * 7 < 256 ^ 17 := by
        have h7 : (7 ^ k - 1) / 6 ≤ (7 ^ 21 - 1) / 6 := Nat.div_le_div_right (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 7) (show k ≤ 21 by simp at hk; omega); omega)
        have hmax : ((7 ^ 21 - 1) / 6 * PNat + 1) * 7 < 256 ^ 17 := by decide
        have hle : ((7 ^ k - 1) / 6 * PNat + 1) * 7 ≤ ((7 ^ 21 - 1) / 6 * PNat + 1) * 7 :=
          Nat.mul_le_mul_right 7 (by have := Nat.mul_le_mul_right PNat h7; omega)
        omega
      have ⟨hmulB, hmulU⟩ := mv3_pack17_mul7 haccB hM
      have hpkB : PackedBound PNat (pack17 x) := pack17_packedBound x hxC
      have hsumLt : (((7 ^ k - 1) / 6 * PNat + 1) * 7 + 1) + PNat < 256 ^ 17 := by
        have h7 : (7 ^ k - 1) / 6 ≤ (7 ^ 21 - 1) / 6 := Nat.div_le_div_right (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 7) (show k ≤ 21 by simp at hk; omega); omega)
        have hmax : (((7 ^ 21 - 1) / 6 * PNat + 1) * 7 + 1) + PNat < 256 ^ 17 := by decide
        have := Nat.mul_le_mul_right PNat h7; omega
      have ⟨haddB0, haddU⟩ := mv3_air_packed_add_unp hmulB hpkB hsumLt
      have hnextM : (((7 ^ k - 1) / 6 * PNat + 1) * 7 + 1) + PNat ≤ (7 ^ (k + 1) - 1) / 6 * PNat + 8 := by
        have hs := mv3_s7_step_bound k
        have h1 : (7 ^ k - 1) / 6 * PNat * 7 + PNat = (7 * ((7 ^ k - 1) / 6) + 1) * PNat := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 7, Nat.mul_assoc, Nat.mul_comm PNat 7, ← Nat.mul_assoc]
        rw [hs] at h1
        rw [Nat.add_mul]
        omega
      -- Even tighter: exact lane bound `7 * M_k + PNat = M_{k+1}`!
      have hacc'B : PackedBound ((7 ^ (k + 1) - 1) / 6 * PNat + 1) (acc * 7 + pack17 x) := by
        obtain ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩ := haccB
        obtain ⟨b0, b1, b2, hb0, hb1, hb2, hpkEq⟩ := hpkB
        have hs := mv3_s7_step_bound k
        have hbound : ∀ u v : Nat, u < (7 ^ k - 1) / 6 * PNat + 1 → v < PNat → u * 7 + v < (7 ^ (k + 1) - 1) / 6 * PNat + 1 := by
          intro u v hu hv
          have h1 : u * 7 ≤ (7 ^ k - 1) / 6 * PNat * 7 := Nat.mul_le_mul_right 7 (by omega)
          have h2 : (7 ^ k - 1) / 6 * PNat * 7 + PNat = (7 ^ (k + 1) - 1) / 6 * PNat := by
            rw [← hs, Nat.add_mul, Nat.one_mul, Nat.mul_comm 7, Nat.mul_assoc, Nat.mul_comm PNat 7, ← Nat.mul_assoc]
          omega
        refine ⟨a0 * 7 + b0, a1 * 7 + b1, a2 * 7 + b2, hbound _ _ ha0 hb0, hbound _ _ ha1 hb1, hbound _ _ ha2 hb2, ?_⟩
        rw [hpkEq]
        change Int.ofNat ((a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) * 7 + (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) = _
        congr 1; generalize 256 ^ 17 = B; simp only [Nat.add_mul, Nat.mul_add]; rw [Nat.mul_assoc B a1 7, Nat.mul_assoc B (B * a2) 7, Nat.mul_assoc B a2 7]; omega
      have h7eq : (Int.ofNat 7 : Int) = 7 := rfl
      have hacc'U : unpack17 (acc * 7 + pack17 x) = EF3.add (EF3.scale (unpack17 acc) 7) x := by
        rw [haddU, hmulU, unpack17_pack17 x hxC]
      have haccF : FitsNum acc := packedBound_fitsNum (by
        have := mv3_s7_horner_bound k (by simp at hk; omega); omega) haccB
      have hmulF : FitsNum (acc * 7) := packedBound_fitsNum (by
        have h7 : (7 ^ k - 1) / 6 ≤ (7 ^ 21 - 1) / 6 := Nat.div_le_div_right (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 7) (show k ≤ 21 by simp at hk; omega); omega)
        have hmax : ((7 ^ 21 - 1) / 6 * PNat + 1) * 7 + 1 ≤ 128 * 256 ^ 16 := by decide
        have := Nat.mul_le_mul_right PNat h7; omega) hmulB
      have hpkF : FitsNum (pack17 x) := packedBound_fitsNum (by decide) hpkB
      have hacc'F : FitsNum (acc * 7 + pack17 x) := packedBound_fitsNum (by
        have := mv3_s7_horner_bound (k + 1) (by simp at hk; omega); omega) hacc'B
      have hsub1 : Int.ofNat (tail.length + 1) - 1 = Int.ofNat tail.length := by simp only [Int.ofNat_eq_natCast]; omega
      have hBody : RunsTo 9
          { ops := mv3FnOps_83, ip := 150, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat (tail.length + 1)) :: encodeScriptNum acc ::
                     encodeScriptNum (pack17 x) :: (tail.map (fun y => encodeScriptNum (pack17 y)) ++ frame13),
            altStack := altOut, controlStack := .loop 149 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_83, ip := 159, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat tail.length == 0) then 1 else 0) ::
                     encodeScriptNum (Int.ofNat tail.length) :: encodeScriptNum (acc * 7 + pack17 x) ::
                     (tail.map (fun y => encodeScriptNum (pack17 y)) ++ frame13),
            altStack := altOut, controlStack := .loop 149 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))) (by decide)
        apply rt_swap hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 30 (by decide))
        apply rt_smallInt 7 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 31 (by decide))
        apply rt_mul hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 32 (by decide)) haccF (fitsNum_small 7 (by decide)) hmulF
        apply rt_rot hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 33 (by decide))
        apply rt_add hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 34 (by decide)) hmulF hpkF hacc'F
        apply rt_swap hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 35 (by decide))
        apply rt_1sub hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 36 (by decide))
          (fitsNum_small (tail.length + 1) (by simp at hk; omega)) (by rw [hsub1]; exact fitsNum_small tail.length (by simp at hk; omega))
        rw [hsub1]
        apply rt_dup hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 37 (by decide))
        apply rt_not hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 38 (by decide)) (fitsNum_small tail.length (by simp at hk; omega))
        exact runsTo_refl _
      cases tail with
      | nil =>
        have hExit := runsTo_until_exit
          { ops := mv3FnOps_83, ip := 159, codeSep := cs,
            stack := encodeScriptNum 1 :: encodeScriptNum 0 :: encodeScriptNum (acc * 7 + pack17 x) :: frame13,
            altStack := altOut, controlStack := .loop 149 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          149 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 39 (by decide)) rfl rfl mv2_toBool_one
        refine ⟨acc * 7 + pack17 x, hacc'B, ?_, ?_⟩
        · simpa using hacc'U
        · exact rt_cast_cost (by simp) (runsTo_trans hBody hExit)
      | cons x2 tail2 =>
        have hcond : (Int.ofNat (tail2.length + 1) == 0) = false := by simp [BEq.beq]; omega
        simp only [List.length_cons, hcond, Bool.false_eq_true, ↓reduceIte] at hBody
        have hCont := runsTo_until_continue
          { ops := mv3FnOps_83, ip := 159, codeSep := cs,
            stack := encodeScriptNum 0 :: encodeScriptNum (Int.ofNat (tail2.length + 1)) ::
                     encodeScriptNum (acc * 7 + pack17 x) ::
                     (encodeScriptNum (pack17 x2) :: tail2.map (fun y => encodeScriptNum (pack17 y)) ++ frame13),
            altStack := altOut, controlStack := .loop 149 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          149 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c3 39 (by decide)) rfl rfl mv2_toBool_zero
        obtain ⟨accOut, hBOut, hUOut, hRec⟩ := ih (k + 1) (acc * 7 + pack17 x) (by simp) (by simp at hk ⊢; omega)
          (fun y hy => hxsC y (List.Mem.tail _ hy)) hacc'B
        refine ⟨accOut, ?_, ?_, ?_⟩
        · rwa [show k + (x :: x2 :: tail2).length = k + 1 + (x2 :: tail2).length by simp; omega]
        · simp only [List.foldl_cons, ← hacc'U]; exact hUOut
        · exact rt_cast_cost (by simp; omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)
  have hdigLCan : ∀ x ∈ (decodeEF3List dig 22).reverse, x.canonical := by
    intro x hx; have hx' := List.mem_reverse.mp hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx'
    have hi22 : i < 22 := by rw [mv2_decodeEF3List_length] at hi; exact hi
    have hg := mv3_air_decodeEF3List_getD dig 22 i hi22
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hg
    simp only [Option.getD_some] at hg; rw [hg]; exact hdigC i hi22
  have hrevLen : (decodeEF3List dig 22).reverse.length = 22 := by simp [mv2_decodeEF3List_length]
  obtain ⟨accS7, haccS7B, haccS7U, hRunLoop⟩ :=
    hLoop (decodeEF3List dig 22).reverse 0 0 (by rw [hrevLen]; decide) (by rw [hrevLen]; decide) hdigLCan mv3_air_packedBound_one
  rw [hrevLen] at haccS7B hRunLoop
  rw [mv3_air_unpack17_zero] at haccS7U
  have hHornerEq : (decodeEF3List dig 22).reverse.foldl (fun a x => EF3.add (EF3.scale a 7) x) EF3.zero =
      digitHornerEF3 (decodeEF3List dig 22) := by
    unfold digitHornerEF3
    rw [List.foldl_reverse]
  rw [hHornerEq] at haccS7U
  have ⟨haccShB, haccShU⟩ := mv3_pack17_add_const0 haccS7B (C := 1954910524291494024) (by decide)
  rw [haccS7U] at haccShU
  have haccS7F : FitsNum accS7 := packedBound_fitsNum (by decide) haccS7B
  have hhalf7F : FitsNum mv3ShrHalf7ModP := fitsNum_of_nonneg_lt (bound := P) (by decide) (by decide) (by decide)
  have haccShF : FitsNum (accS7 + mv3ShrHalf7ModP) := packedBound_fitsNum (by decide) haccShB
  let colL := decodeEF3List col 32
  have hcolGet31 : decodeEF3_24 (col.extract 744 (744 + 24)) = ef3Get colL 31 := by
    dsimp only [ef3Get, colL]; rw [mv3_air_decodeEF3List_getD col 32 31 (by decide)]
  have hcolGet30 : decodeEF3_24 (col.extract 720 (720 + 24)) = ef3Get colL 30 := by
    dsimp only [ef3Get, colL]; rw [mv3_air_decodeEF3List_getD col 32 30 (by decide)]
  have hcol31C : (ef3Get colL 31).canonical := by rw [← hcolGet31]; exact hcolC 31 (by decide)
  have hcol30C : (ef3Get colL 30).canonical := by rw [← hcolGet30]; exact hcolC 30 (by decide)
  have hPost : RunsTo 189
      { ops := mv3FnOps_83, ip := 160, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum accS7 :: frame13,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 186, codeSep := cs,
        stack := encodeEF3_24 (shrQuotEF3 (decodeEF3List dig 22) (ef3Get colL 30) (ef3Get colL 31)) :: frame13,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+19+(1+(1+(1+(1+(1+31+(1+(1+(1+(1+(1+31+(53+(1+(1+16+(1+(1+20+0)))))))))))))))))))) (by decide)
    apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 0 (by decide))
    apply rt_push (.direct 8) (ByteArray.mk #[0x88, 0x30, 0x11, 0xa8, 0xc3, 0x3c, 0x21, 0x1b]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 1 (by decide)) (by decide) (by decide)
    rw [mv3_air_half7_eq]
    apply rt_add hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 2 (by decide)) haccS7F hhalf7F haccShF
    apply rt_smallInt 7 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 3 (by decide))
    apply mv3_air_rt_unpkSk hcfg hact hlk58 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 4 (by decide)) haccShB
    rw [haccShU]
    apply rt_smallInt 13 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 5 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 6 (by decide)) (fitsNum_small 13 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xe8, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 7 (by decide)) (by decide) (by decide)
    rw [mv3_air_enc_744]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 8 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 9 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 744, _, fitsNum_small 744 (by decide), by omega, rfl, rfl⟩
    rw [hcolGet31]
    apply rt_smallInt 16 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 10 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 11 (by decide)) (fitsNum_small 16 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xd0, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 12 (by decide)) (by decide) (by decide)
    rw [mv3_air_enc_720]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 13 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 14 (by decide)) hlk65 decode_mv3FnBody_65
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 720, _, fitsNum_small 720 (by decide), by omega, rfl, rfl⟩
    rw [hcolGet30]
    apply mv3_air_inline_addBase_mule (C := 701864968770658031) hcfg htbl hact hlk35
      (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 15 (by decide))
      (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 16 (by decide)) (by decide) (by decide) mv3_air_shrWB_eq (by decide)
      (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 17 (by decide))
      (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 18 (by decide))
      (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 19 (by decide))
      (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 20 (by decide))
      (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 21 (by decide)) hcol31C hcol30C
    apply rt_smallInt 2 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 22 (by decide))
    apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 23 (by decide)) hlk38 decode_mv3FnBody_38
      ⟨hcfg, rfl, rfl, rfl, _, _, _, mv3_air_ef3AddBase_canon _ _, mv2_ef3_mul_canon _ _, rfl, rfl⟩
    apply rt_smallInt 4 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 24 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 25 (by decide)) hlk43 decode_mv3FnBody_43
      ⟨hcfg, rfl, rfl, rfl, _, _, mv2_ef3_add_canon _ _, rfl, rfl⟩
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre hRunLoop) hPost)

/-! ## Section 5: Phase 2b (`isOp`, `isDst`, `muxDst`, `muxSrc`, `colsk`, ops `186..244`) -/

set_option maxHeartbeats 800000 in
private theorem fn83_phase2b (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha : EF3) (halphaC : alpha.canonical)
    (shrQuotB progImmB progCtlB notLastB isLastB isFirstB stateOut stateIn prog320 dig col next rZc : ByteArray) (rest altOut : List ByteArray)
    (hcolSz : col.size = 768)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical) :
    let colL := decodeEF3List col 32
    let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
    let isDstB := expandEqBytesSpec ((colL.drop 20).take 3)
    let muxDst := ef3Dot (expandEqBitsEF3 ((colL.drop 20).take 3)) (colL.take 8)
    let muxSrc := ef3Dot (expandEqBitsEF3 ((colL.drop 23).take 3)) (colL.take 8)
    RunsTo 7076
      { ops := mv3FnOps_83, ip := 186, codeSep := cs,
        stack := shrQuotB :: progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: encodeEF3_24 alpha ::
                 stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 244, codeSep := cs,
        stack := encodeScriptNum 0 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 ::
                 encodeEF3_24 muxSrc :: encodeEF3_24 muxDst :: isDstB :: isOpB ::
                 shrQuotB :: progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: encodeEF3_24 alpha ::
                 stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  have hlk43 := mv3_lk_small htbl 4 0x04 mv3FnBody_43 (mv3_enc_small 4 (by decide) (by decide)) mv3FnLookup_43
  have hlk50 := mv3FnLookup_of_hasTable htbl mv3FnLookup_50
  have hlk76 := mv3FnLookup_of_hasTable htbl mv3FnLookup_76
  have hlk78 := mv3FnLookup_of_hasTable htbl mv3FnLookup_78
  let alphaB := encodeEF3_24 alpha
  have halphaBSz : alphaB.size = 24 := encodeEF3_24_size alpha
  have hdecAlpha : decodeEF3_24 (alphaB.extract 0 (0 + 24)) = alpha := by
    rw [show 0 + 24 = 24 by decide, mv3_air_ba_extract_full alphaB 24 halphaBSz, decodeEF3_24_encodeEF3_24 _ halphaC]
  have hcol384Sz : (col.extract 384 768).size = 384 := by rw [ba_size_extract col 384 768 (by omega), hcolSz]; decide
  have hcol480Sz : (col.extract 480 768).size = 288 := by rw [ba_size_extract col 480 768 (by omega), hcolSz]; decide
  have hcol552Sz : (col.extract 552 768).size = 216 := by rw [ba_size_extract col 552 768 (by omega), hcolSz]; decide
  have hcol384_96 : (col.extract 384 768).extract 0 96 = col.extract 384 480 := by
    have h := ba_extract_extract col 384 768 0 96 (by decide) (by omega); simpa using h
  have hcol480_72 : (col.extract 480 768).extract 0 72 = col.extract 480 552 := by
    have h := ba_extract_extract col 480 768 0 72 (by decide) (by omega); simpa using h
  have hcol552_72 : (col.extract 552 768).extract 0 72 = col.extract 552 624 := by
    have h := ba_extract_extract col 552 768 0 72 (by decide) (by omega); simpa using h
  have hcol384_480Sz : (col.extract 384 480).size = 24 * 4 := by rw [ba_size_extract col 384 480 (by omega), hcolSz]; decide
  have hcol480_552Sz : (col.extract 480 552).size = 24 * 3 := by rw [ba_size_extract col 480 552 (by omega), hcolSz]; decide
  have hcol552_624Sz : (col.extract 552 624).size = 24 * 3 := by rw [ba_size_extract col 552 624 (by omega), hcolSz]; decide
  have hcol0_192Sz : (col.extract 0 192).size = 24 * 8 := by rw [ba_size_extract col 0 192 (by omega), hcolSz]; decide
  have hcolSlice : ∀ (s len : Nat), s + len ≤ 32 →
      decodeEF3List (col.extract (24 * s) (24 * (s + len))) len = ((decodeEF3List col 32).drop s).take len ∧
      (∀ i < len, (decodeEF3_24 ((col.extract (24 * s) (24 * (s + len))).extract (24 * i) (24 * (i + 1)))).canonical) := by
    intro s len hle
    have hsub : ∀ i < len, (col.extract (24 * s) (24 * (s + len))).extract (24 * i) (24 * (i + 1)) =
        col.extract (24 * (s + i)) (24 * (s + i + 1)) := fun i hi => by
      have h := ba_extract_extract col (24 * s) (24 * (s + len)) (24 * i) 24 (by omega) (by omega)
      rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 * s + 24 * i = 24 * (s + i) by omega,
          show 24 * (s + i) + 24 = 24 * (s + i + 1) by omega] at h; exact h
    refine ⟨?_, fun i hi => by rw [hsub i hi]; exact hcolC (s + i) (by omega)⟩
    apply List.ext_getElem
    · rw [mv2_decodeEF3List_length, List.length_take, List.length_drop, mv2_decodeEF3List_length]; omega
    · intro i h1 h2
      have hi : i < len := by rw [mv2_decodeEF3List_length] at h1; exact h1
      have hg1 := mv3_air_decodeEF3List_getD (col.extract (24 * s) (24 * (s + len))) len i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at hg1
      have hg2 := mv3_air_decodeEF3List_getD col 32 (s + i) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [mv2_decodeEF3List_length]; omega)] at hg2
      simp only [Option.getD_some, List.getElem_take, List.getElem_drop] at hg1 hg2 ⊢
      rw [hg1, hsub i hi, ← hg2]
  have ⟨hdecOp, hcol384_480C⟩ := hcolSlice 16 4 (by decide)
  have ⟨hdecDst, hcol480_552C⟩ := hcolSlice 20 3 (by decide)
  have ⟨hdecSrc, hcol552_624C⟩ := hcolSlice 23 3 (by decide)
  have ⟨hdecR8, hcol0_192C⟩ := hcolSlice 0 8 (by decide)
  simp only [List.drop_zero] at hdecR8
  let colL := decodeEF3List col 32
  let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
  let isDstB := expandEqBytesSpec ((colL.drop 20).take 3)
  let isSrcB := expandEqBytesSpec ((colL.drop 23).take 3)
  have hisOpDef : expandEqBytesSpec (decodeEF3List (col.extract 384 480) 4) = isOpB := by dsimp only [isOpB, colL]; rw [hdecOp]
  have hisDstDef : expandEqBytesSpec (decodeEF3List (col.extract 480 552) 3) = isDstB := by dsimp only [isDstB, colL]; rw [hdecDst]
  have hisSrcDef : expandEqBytesSpec (decodeEF3List (col.extract 552 624) 3) = isSrcB := by dsimp only [isSrcB, colL]; rw [hdecSrc]
  have hdstLen : ((colL.drop 20).take 3).length = 3 := by simp [colL, mv2_decodeEF3List_length]
  have hsrcLen : ((colL.drop 23).take 3).length = 3 := by simp [colL, mv2_decodeEF3List_length]
  have hcolLCan : ∀ r ∈ colL, r.canonical := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi32 : i < 32 := by rw [mv2_decodeEF3List_length] at hi; exact hi
    have hg := mv3_air_decodeEF3List_getD col 32 i hi32
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hg
    simp only [Option.getD_some] at hg; rw [hg]; exact hcolC i hi32
  have hdstCan : ∀ r ∈ (colL.drop 20).take 3, r.canonical := fun r hr => hcolLCan r (List.mem_of_mem_drop (List.mem_of_mem_take hr))
  have hsrcCan : ∀ r ∈ (colL.drop 23).take 3, r.canonical := fun r hr => hcolLCan r (List.mem_of_mem_drop (List.mem_of_mem_take hr))
  have ⟨hisDstSz0, _, hisDstC0, hisDstDec0⟩ := mv3_air_expandEqBytes_props _ (by rw [hdstLen]; decide) (by rw [hdstLen]; decide) hdstCan
  have ⟨hisSrcSz0, _, hisSrcC0, hisSrcDec0⟩ := mv3_air_expandEqBytes_props _ (by rw [hsrcLen]; decide) (by rw [hsrcLen]; decide) hsrcCan
  rw [hdstLen] at hisDstSz0 hisDstC0 hisDstDec0
  rw [hsrcLen] at hisSrcSz0 hisSrcC0 hisSrcDec0
  have hisDstSz : isDstB.size = 24 * 8 := hisDstSz0
  have hisSrcSz : isSrcB.size = 24 * 8 := hisSrcSz0
  have hisDstC : ∀ i < 8, (decodeEF3_24 (isDstB.extract (24 * i) (24 * (i + 1)))).canonical := hisDstC0
  have hisSrcC : ∀ i < 8, (decodeEF3_24 (isSrcB.extract (24 * i) (24 * (i + 1)))).canonical := hisSrcC0
  let muxDst := ef3Dot (expandEqBitsEF3 ((colL.drop 20).take 3)) (colL.take 8)
  let muxSrc := ef3Dot (expandEqBitsEF3 ((colL.drop 23).take 3)) (colL.take 8)
  have hmuxDstEq : ef3Dot (decodeEF3List isDstB 8) (decodeEF3List (col.extract 0 192) 8) = muxDst := by
    dsimp only [muxDst]; rw [hisDstDec0, hdecR8]
  have hmuxSrcEq : ef3Dot (decodeEF3List isSrcB 8) (decodeEF3List (col.extract 0 192) 8) = muxSrc := by
    dsimp only [muxSrc]; rw [hisSrcDec0, hdecR8]
  have hdotC : ∀ l1 l2, (ef3Dot l1 l2).canonical := by
    intro l1; induction l1 with
    | nil => intro l2; cases l2 <;> exact mv2_ef3_zero_canon
    | cons _ _ _ => intro l2; cases l2 with | nil => exact mv2_ef3_zero_canon | cons _ _ => exact mv2_ef3_add_canon _ _
  have hmuxDstC : muxDst.canonical := hdotC _ _
  have hmuxSrcC : muxSrc.canonical := hdotC _ _
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 2324 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1173 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1114 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1173 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1114 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 49 + (1 + (0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  apply rt_smallInt 11 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 26 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 27 (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x01]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 28 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_384]
  apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 29 (by decide)) (fitsNum_small 384 (by decide)) (by omega)
  rw [hcolSz]
  apply rt_nip hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 30 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 31 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_96]
  apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 32 (by decide)) (fitsNum_small 96 (by decide)) (by rw [hcol384Sz]; decide)
  rw [hcol384_96]
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 33 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x32]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 34 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn76_EXP_TO_BLOB hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 35 (by decide)) hlk76 decode_mv3FnBody_76
    ⟨hcfg, htbl, rfl, rfl, 4, (col.extract 384 480), _, by decide, by decide, hcol384_480Sz, hcol384_480C, by decide, rfl, rfl⟩
  rw [hisOpDef]
  apply rt_smallInt 12 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 36 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 37 (by decide)) (fitsNum_small 12 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xe0, 0x01]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 38 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_480]
  apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c4 39 (by decide)) (fitsNum_small 480 (by decide)) (by omega)
  rw [hcolSz]
  apply rt_nip hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 0 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x48]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 1 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_72]
  apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 2 (by decide)) (fitsNum_small 72 (by decide)) (by rw [hcol480Sz]; decide)
  rw [hcol480_72]
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 3 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x32]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 4 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn76_EXP_TO_BLOB hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 5 (by decide)) hlk76 decode_mv3FnBody_76
    ⟨hcfg, htbl, rfl, rfl, 3, (col.extract 480 552), _, by decide, by decide, hcol480_552Sz, hcol480_552C, by decide, rfl, rfl⟩
  rw [hisDstDef]
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 6 (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 7 (by decide)) (fitsNum_small 0 (by decide)) rfl
  apply rt_smallInt 14 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 8 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 9 (by decide)) (fitsNum_small 14 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 10 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_192]
  apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 11 (by decide)) (fitsNum_small 192 (by decide)) (by omega)
  rw [hcolSz]
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 12 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x47]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 13 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn78_DOT_EF_8 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 14 (by decide)) hlk78 decode_mv3FnBody_78
    ⟨hcfg, htbl, rfl, rfl, 8, isDstB, (col.extract 0 192), _, by decide, by decide, hisDstSz, hcol0_192Sz, hisDstC, hcol0_192C, by decide, rfl, rfl⟩
  rw [hmuxDstEq]
  apply rt_smallInt 4 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 15 (by decide))
  apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 16 (by decide)) hlk43 decode_mv3FnBody_43
    ⟨hcfg, rfl, rfl, rfl, muxDst, _, hmuxDstC, rfl, rfl⟩
  apply rt_smallInt 14 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 17 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 18 (by decide)) (fitsNum_small 14 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x28, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 19 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_552]
  apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 20 (by decide)) (fitsNum_small 552 (by decide)) (by omega)
  rw [hcolSz]
  apply rt_nip hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 21 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x48]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 22 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_72]
  apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 23 (by decide)) (fitsNum_small 72 (by decide)) (by rw [hcol552Sz]; decide)
  rw [hcol552_72]
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 24 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x32]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 25 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn76_EXP_TO_BLOB hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 26 (by decide)) hlk76 decode_mv3FnBody_76
    ⟨hcfg, htbl, rfl, rfl, 3, (col.extract 552 624), _, by decide, by decide, hcol552_624Sz, hcol552_624C, by decide, rfl, rfl⟩
  rw [hisSrcDef]
  apply rt_smallInt 15 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 27 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 28 (by decide)) (fitsNum_small 15 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 29 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_192]
  apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 30 (by decide)) (fitsNum_small 192 (by decide)) (by omega)
  rw [hcolSz]
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 31 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x47]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 32 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn78_DOT_EF_8 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 33 (by decide)) hlk78 decode_mv3FnBody_78
    ⟨hcfg, htbl, rfl, rfl, 8, isSrcB, (col.extract 0 192), _, by decide, by decide, hisSrcSz, hcol0_192Sz, hisSrcC, hcol0_192C, by decide, rfl, rfl⟩
  rw [hmuxSrcEq]
  apply rt_smallInt 4 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 34 (by decide))
  apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 35 (by decide)) hlk43 decode_mv3FnBody_43
    ⟨hcfg, rfl, rfl, rfl, muxSrc, _, hmuxSrcC, rfl, rfl⟩
  apply rt_smallInt 10 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 36 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 37 (by decide)) (fitsNum_small 10 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 38 (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c5 39 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 0 (by decide)) hlk65 decode_mv3FnBody_65
    ⟨hcfg, htbl, rfl, rfl, rfl, alphaB, 0, _, fitsNum_small 0 (by decide), (by rw [halphaBSz]; decide), rfl, rfl⟩
  rw [hdecAlpha]
  apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 1 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn50_COLSK hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 2 (by decide)) hlk50 decode_mv3FnBody_50
    ⟨hcfg, htbl, rfl, rfl, rfl, alpha, _, halphaC, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 3 (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  exact runsTo_refl _



/-! ## Section 6: Loop 4 (`GrpA[0..15]`, ops `244..272`) & Phase 3 (`GrpA[16] + GrpB + GrpC_v3`, ops `272..665`) -/

set_option maxHeartbeats 800000 in
private theorem fn83_loop4_grpA16 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha : EF3) (halphaC : alpha.canonical)
    (muxSrcB muxDstB isDstB isOpB shrQuotB progImmB progCtlB notLastB isLastB isFirstB alphaB stateOut stateIn prog320 dig col next rZc : ByteArray)
    (rest altOut : List ByteArray)
    (hcolSz : col.size = 768)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical) :
    let frame18 := muxSrcB :: muxDstB :: isDstB :: isOpB :: shrQuotB :: progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest
    let colL := decodeEF3List col 32
    let csA16 := (List.range 16).map (fun i => EF3.mul (ef3Get colL (10 + i)) (ef3SubBase (ef3Get colL (10 + i)) 1))
    let accA16 := csA16.foldl (fun a c => airAccStep alpha c a) 0
    RunsTo 2332
      { ops := mv3FnOps_83, ip := 244, codeSep := cs,
        stack := encodeScriptNum 0 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 272, codeSep := cs,
        stack := encodeScriptNum accA16 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk64 := mv3_lk_small htbl 8 0x08 mv3FnBody_64 (mv3_enc_small 8 (by decide) (by decide)) mv3FnLookup_64
  have hlk77 := mv3_lk_small htbl 11 0x0b mv3FnBody_77 (mv3_enc_small 11 (by decide) (by decide)) mv3FnLookup_77
  have hlk75 := mv3FnLookup_of_hasTable htbl mv3FnLookup_75
  let frame18 := muxSrcB :: muxDstB :: isDstB :: isOpB :: shrQuotB :: progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest
  let slice := col.extract 240 624
  have hcol240Sz : (col.extract 240 768).size = 528 := by rw [ba_size_extract col 240 768 (by omega), hcolSz]; decide
  have hsliceEq : (col.extract 240 768).extract 0 384 = slice := by
    have h := ba_extract_extract col 240 768 0 384 (by decide) (by omega); simpa using h
  have hsliceSz : slice.size = 24 * 16 := by rw [ba_size_extract col 240 624 (by omega), hcolSz]; decide
  have hsliceExt : ∀ i < 16, slice.extract (24 * i) (24 * (i + 1)) = col.extract (24 * (10 + i)) (24 * (10 + i + 1)) := fun i hi => by
    have h := ba_extract_extract col 240 624 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 240 + 24 * i = 24 * (10 + i) by omega,
        show 24 * (10 + i) + 24 = 24 * (10 + i + 1) by omega] at h; exact h
  have hPre : RunsTo 10
      { ops := mv3FnOps_83, ip := 244, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 254, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := slice :: altOut, controlStack := .loop 253 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 4 (by decide)) (by decide) (by decide)
    rw [mv3_air_enc_19]
    apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 5 (by decide)) (fitsNum_small 19 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 6 (by decide)) (by decide) (by decide)
    rw [mv3_air_enc_240]
    apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 7 (by decide)) (fitsNum_small 240 (by decide)) (by omega)
    rw [hcolSz]
    apply rt_nip hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 8 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x01]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 9 (by decide)) (by decide) (by decide)
    rw [mv3_air_enc_384]
    apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 10 (by decide)) (fitsNum_small 384 (by decide)) (by rw [hcol240Sz]; decide)
    rw [hsliceEq]
    apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 11 (by decide))
    apply rt_toAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 12 (by decide))
    exact runsTo_begin _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 13 (by decide))
  have hLoop : ∀ (k : Nat) (buf : ByteArray) (acc : Int),
      1 ≤ k → k ≤ 16 → buf.size = 24 * k → PackedBound (4 * PNat ^ 2) acc →
      (∀ i < k, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) →
      let csList := (List.range k).map (fun i =>
        let x := decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))
        EF3.mul x (ef3SubBase x 1))
      RunsTo (145 * k)
        { ops := mv3FnOps_83, ip := 254, codeSep := cs,
          stack := encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
          altStack := buf :: altOut, controlStack := .loop 253 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_83, ip := 270, codeSep := cs,
          stack := encodeScriptNum (csList.foldl (fun a c => airAccStep alpha c a) acc) ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
          altStack := ByteArray.empty :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k; induction k with
    | zero => intro _ _ h1; omega
    | succ m ih =>
      intro buf acc _ hm hbufSz haccB hbufC
      have hact1 : executionIsActive (.loop 253 false :: ctrl) = true := by simpa [executionIsActive] using hact
      let head := buf.extract 0 24; let rem := buf.extract 24 buf.size
      have hheadSz : head.size = 24 := by rw [ba_size_extract buf 0 24 (by omega)]; omega
      have hremSz : rem.size = 24 * m := by rw [ba_size_extract buf 24 buf.size (by omega)]; omega
      have hremDataSz : rem.data.size = 24 * m := hremSz
      have hheadC : (decodeEF3_24 head).canonical := hbufC 0 (by omega)
      let x0 := decodeEF3_24 head; let c0 := EF3.mul x0 (ef3SubBase x0 1)
      let acc' := airAccStep alpha c0 acc
      have hBody : RunsTo 144
          { ops := mv3FnOps_83, ip := 254, codeSep := cs,
            stack := encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
            altStack := buf :: altOut, controlStack := .loop 253 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_83, ip := 269, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) ::
                     encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
            altStack := rem :: altOut, controlStack := .loop 253 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 61 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))) (by decide)
        apply rt_fromAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 14 (by decide))
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 15 (by decide)) (by decide) (by decide)
        rw [mv3_air_enc_24]
        apply rt_split hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 16 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
        apply rt_toAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 17 (by decide))
        apply rt_smallInt 8 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 18 (by decide))
        apply rt_invoke cert_mv3_fn64_UNPF_FAST hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 19 (by decide)) hlk64 decode_mv3FnBody_64 ⟨hcfg, htbl, rfl, rfl, rfl, head, _, hheadSz, rfl, rfl⟩
        apply rt_push (.direct 1) (ByteArray.mk #[0x46]) hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 20 (by decide)) (by decide) (by decide)
        apply rt_invoke cert_mv3_fn75_BOOL_CHK hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 21 (by decide)) hlk75 decode_mv3FnBody_75 ⟨hcfg, htbl, rfl, rfl, rfl, x0, _, hheadC, rfl, rfl⟩
        apply rt_smallInt 11 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 22 (by decide))
        apply mv3_air_rt_accStep hcfg htbl hact1 hlk77 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 23 (by decide)) halphaC (mv2_ef3_mul_canon _ _) haccB
        apply rt_fromAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 24 (by decide))
        apply rt_size hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 25 (by decide))
        rw [hremDataSz]
        apply rt_not hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 26 (by decide)) (fitsNum_small (24 * m) (by omega))
        apply rt_swap hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 27 (by decide))
        apply rt_toAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 28 (by decide))
        exact runsTo_refl _
      cases m with
      | zero =>
        have hremEmpty : rem = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · exact hremSz
          · intro _ h; change _ < rem.size at h; omega
        rw [hremEmpty] at hBody
        have hExit := runsTo_until_exit
          { ops := mv3FnOps_83, ip := 269, codeSep := cs,
            stack := encodeScriptNum 1 :: encodeScriptNum acc' ::
                     encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
            altStack := ByteArray.empty :: altOut, controlStack := .loop 253 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          253 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 29 (by decide)) rfl rfl mv2_toBool_one
        exact rt_cast_cost (by decide) (runsTo_trans hBody hExit)
      | succ m' =>
        have hcond : (Int.ofNat (24 * (m' + 1)) == 0) = false := by simp [BEq.beq]; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBody
        have hCont := runsTo_until_continue
          { ops := mv3FnOps_83, ip := 269, codeSep := cs,
            stack := encodeScriptNum 0 :: encodeScriptNum acc' ::
                     encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
            altStack := rem :: altOut, controlStack := .loop 253 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          253 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 29 (by decide)) rfl rfl mv2_toBool_zero
        have hremExt : ∀ i < m' + 1, rem.extract (24 * i) (24 * (i + 1)) = buf.extract (24 * (i + 1)) (24 * (i + 1 + 1)) := fun i hi => by
          have h := ba_extract_extract buf 24 buf.size (24 * i) 24 (by omega) (by omega)
          rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
              show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at h; exact h
        have hRec := ih rem acc' (by omega) (by omega) hremSz (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccB)
          (fun i hi => by rw [hremExt i hi]; exact hbufC (i + 1) (by omega))
        have hrange := mv3_air_range_succ_cons (m' + 1)
        have hmapEq : (List.range (m' + 2)).map (fun i => let x := decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1))); EF3.mul x (ef3SubBase x 1)) =
            c0 :: (List.range (m' + 1)).map (fun i => let x := decodeEF3_24 (rem.extract (24 * i) (24 * (i + 1))); EF3.mul x (ef3SubBase x 1)) := by
          rw [hrange, List.map_cons, List.map_map]; simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
          apply congrArg (c0 :: ·)
          apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi; dsimp only [Function.comp]; rw [hremExt i hi]
        dsimp only; rw [hmapEq, List.foldl_cons]
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)
  have hMain := hLoop 16 slice 0 (by decide) (by decide) hsliceSz mv3_air_packedBound_zero (fun i hi => by rw [hsliceExt i hi]; exact hcolC (10 + i) (by omega))
  have hcsEq : (List.range 16).map (fun i => let x := decodeEF3_24 (slice.extract (24 * i) (24 * (i + 1))); EF3.mul x (ef3SubBase x 1)) =
      (List.range 16).map (fun i => EF3.mul (ef3Get (decodeEF3List col 32) (10 + i)) (ef3SubBase (ef3Get (decodeEF3List col 32) (10 + i)) 1)) := by
    apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi
    dsimp only [ef3Get]; rw [hsliceExt i hi, mv3_air_decodeEF3List_getD col 32 (10 + i) (by omega)]
  rw [hcsEq] at hMain
  have hPost : RunsTo 2
      { ops := mv3FnOps_83, ip := 270, codeSep := cs,
        stack := encodeScriptNum (((List.range 16).map (fun i => EF3.mul (ef3Get (decodeEF3List col 32) (10 + i)) (ef3SubBase (ef3Get (decodeEF3List col 32) (10 + i)) 1))).foldl (fun a c => airAccStep alpha c a) 0) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := ByteArray.empty :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 272, codeSep := cs,
        stack := encodeScriptNum (((List.range 16).map (fun i => EF3.mul (ef3Get (decodeEF3List col 32) (10 + i)) (ef3SubBase (ef3Get (decodeEF3List col 32) (10 + i)) 1))).foldl (fun a c => airAccStep alpha c a) 0) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_fromAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 30 (by decide))
    apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 31 (by decide))
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre hMain) hPost)



set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem fn83_phase3a (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha progCtlV progImmV shrQuotV muxDst muxSrc : EF3)
    (halphaC : alpha.canonical) (hprogCtlC : progCtlV.canonical) (hprogImmC : progImmV.canonical)
    (hshrQuotC : shrQuotV.canonical) (hmuxDstC : muxDst.canonical) (hmuxSrcC : muxSrc.canonical)
    (accIn : Int) (haccInBd : PackedBound (4 * PNat ^ 2) accIn)
    (isDstB notLastB isLastB isFirstB alphaB stateOut stateIn prog320 dig col next rZc : ByteArray)
    (rest altOut : List ByteArray)
    (hcolSz : col.size = 768)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical) :
    let colL := decodeEF3List col 32
    let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
    let frame18 := encodeEF3_24 muxSrc :: encodeEF3_24 muxDst :: isDstB :: isOpB :: encodeEF3_24 shrQuotV ::
                   encodeEF3_24 progImmV :: encodeEF3_24 progCtlV :: notLastB :: isLastB :: isFirstB :: alphaB ::
                   stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest
    let getCol i := colL.getD i EF3.zero
    let getIsOp i := (expandEqBitsEF3 ((colL.drop 16).take 4)).getD i EF3.zero
    let pcBits := EF3.add (EF3.add (EF3.add (EF3.add (getCol 11) (ef3Scale (getCol 12) 2)) (ef3Scale (getCol 13) 4)) (ef3Scale (getCol 14) 8)) (ef3Scale (getCol 15) 16)
    let opVal := EF3.add (EF3.add (getCol 16) (ef3Scale (getCol 17) 2)) (EF3.add (ef3Scale (getCol 18) 4) (ef3Scale (getCol 19) 8))
    let dstVal := EF3.add (EF3.add (getCol 20) (ef3Scale (getCol 21) 2)) (ef3Scale (getCol 22) 4)
    let srcVal := EF3.add (EF3.add (getCol 23) (ef3Scale (getCol 24) 2)) (ef3Scale (getCol 25) 4)
    let ctlWord := EF3.add opVal (EF3.add (ef3Scale dstVal 16) (ef3Scale srcVal 128))
    let cs3a : List EF3 := [(EF3.mul (getCol 31) (ef3SubBase (getCol 31) 1)), (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 16)), (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 17)), (EF3.sub (getCol 8) pcBits), (EF3.sub ctlWord progCtlV), (EF3.sub (getCol 26) progImmV), (EF3.sub (getCol 27) muxDst), (EF3.sub (getCol 28) muxSrc), (EF3.mul (getCol 10) (EF3.sub EF3.one (getIsOp 0)))]
    RunsTo 2649
      { ops := mv3FnOps_83, ip := 272, codeSep := cs,
        stack := encodeScriptNum accIn :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 355, codeSep := cs,
        stack := encodeScriptNum (cs3a.foldl (fun a c => airAccStep alpha c a) accIn) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  have hlk35 := mv3_lk_small htbl 1 0x01 mv3FnBody_35 (mv3_enc_small 1 (by decide) (by decide)) mv3FnLookup_35
  have hlk39 := mv3_lk_small htbl 6 0x06 mv3FnBody_39 (mv3_enc_small 6 (by decide) (by decide)) mv3FnLookup_39
  have hlk66 := mv3_lk_small htbl 15 0x0f mv3FnBody_66 (mv3_enc_small 15 (by decide) (by decide)) mv3FnLookup_66
  have hlk77 := mv3_lk_small htbl 11 0x0b mv3FnBody_77 (mv3_enc_small 11 (by decide) (by decide)) mv3FnLookup_77
  have hlk75 := mv3FnLookup_of_hasTable htbl mv3FnLookup_75
  have hlk16 := mv3FnLookup_of_hasTable htbl mv3FnLookup_16
  have hlk20 := mv3FnLookup_of_hasTable htbl mv3FnLookup_20
  have hlk22 := mv3FnLookup_of_hasTable htbl mv3FnLookup_22
  let colL := decodeEF3List col 32
  let getCol i := colL.getD i EF3.zero
  let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
  let getIsOp i := (expandEqBitsEF3 ((colL.drop 16).take 4)).getD i EF3.zero
  let progCtlB := encodeEF3_24 progCtlV; let progImmB := encodeEF3_24 progImmV
  let shrQuotB := encodeEF3_24 shrQuotV; let muxDstB := encodeEF3_24 muxDst; let muxSrcB := encodeEF3_24 muxSrc
  have hgetColC : ∀ i < 32, (getCol i).canonical := fun i hi => by
    dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 i hi]; exact hcolC i hi
  have hcolLCan : ∀ r ∈ colL, r.canonical := fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi32 : i < 32 := by rw [mv2_decodeEF3List_length] at hi; exact hi
    have hg := mv3_air_decodeEF3List_getD col 32 i hi32
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hg
    simp only [Option.getD_some] at hg; rw [hg]; exact hcolC i hi32
  have hopLen : ((colL.drop 16).take 4).length = 4 := by simp [colL, mv2_decodeEF3List_length]
  have hopCan : ∀ r ∈ (colL.drop 16).take 4, r.canonical := fun r hr => hcolLCan r (List.mem_of_mem_drop (List.mem_of_mem_take hr))
  have ⟨hisOpSz0, _, hisOpC0, hisOpDec0⟩ := mv3_air_expandEqBytes_props _ (by rw [hopLen]; decide) (by rw [hopLen]; decide) hopCan
  rw [hopLen] at hisOpSz0 hisOpC0 hisOpDec0
  have hisOpSz : isOpB.size = 384 := hisOpSz0
  have hisOpDec : decodeEF3List isOpB 16 = expandEqBitsEF3 ((colL.drop 16).take 4) := hisOpDec0
  have hgetIsOpC : ∀ i < 16, (getIsOp i).canonical := fun i hi => by
    dsimp only [getIsOp]; rw [← hisOpDec, mv3_air_decodeEF3List_getD isOpB 16 i hi]; exact hisOpC0 i hi
  have hdecProgCtl := mv3_air_dec_enc progCtlV hprogCtlC
  have hdecProgImm := mv3_air_dec_enc progImmV hprogImmC
  have hdecShrQuot := mv3_air_dec_enc shrQuotV hshrQuotC
  have hdecMuxDst := mv3_air_dec_enc muxDst hmuxDstC
  have hdecMuxSrc := mv3_air_dec_enc muxSrc hmuxSrcC
  have hcolGet_8 : decodeEF3_24 (col.extract 192 (192 + 24)) = getCol 8 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 8 (by decide)]
  have hcolGet_10 : decodeEF3_24 (col.extract 240 (240 + 24)) = getCol 10 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 10 (by decide)]
  have hcolGet_16 : decodeEF3_24 (col.extract 384 (384 + 24)) = getCol 16 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 16 (by decide)]
  have hcolGet_17 : decodeEF3_24 (col.extract 408 (408 + 24)) = getCol 17 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 17 (by decide)]
  have hcolGet_18 : decodeEF3_24 (col.extract 432 (432 + 24)) = getCol 18 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 18 (by decide)]
  have hcolGet_19 : decodeEF3_24 (col.extract 456 (456 + 24)) = getCol 19 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 19 (by decide)]
  have hcolGet_26 : decodeEF3_24 (col.extract 624 (624 + 24)) = getCol 26 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 26 (by decide)]
  have hcolGet_27 : decodeEF3_24 (col.extract 648 (648 + 24)) = getCol 27 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 27 (by decide)]
  have hcolGet_28 : decodeEF3_24 (col.extract 672 (672 + 24)) = getCol 28 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 28 (by decide)]
  have hcolGet_31 : decodeEF3_24 (col.extract 744 (744 + 24)) = getCol 31 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 31 (by decide)]
  have hisOpGet_0 : decodeEF3_24 (isOpB.extract 0 (0 + 24)) = getIsOp 0 := by dsimp only [getIsOp, isOpB, colL]; rw [← hisOpDec, mv3_air_decodeEF3List_getD _ 16 0 (by decide)]
  have hcol264Sz : 24 * 5 ≤ (col.extract 264 768).size := by rw [ba_size_extract col 264 768 (by omega), hcolSz]; decide
  have hcol384Sz : 24 * 10 ≤ (col.extract 384 768).size := by rw [ba_size_extract col 384 768 (by omega), hcolSz]; decide
  have hcol264Sub : ∀ i < 5, (col.extract 264 768).extract (24 * i) (24 * (i + 1)) = col.extract (24 * (11 + i)) (24 * (11 + i + 1)) := fun i hi => by
    have h := ba_extract_extract col 264 768 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 264 + 24 * i = 24 * (11 + i) by omega, show 24 * (11 + i) + 24 = 24 * (11 + i + 1) by omega] at h; exact h
  have hcol384Sub : ∀ i < 10, (col.extract 384 768).extract (24 * i) (24 * (i + 1)) = col.extract (24 * (16 + i)) (24 * (16 + i + 1)) := fun i hi => by
    have h := ba_extract_extract col 384 768 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 384 + 24 * i = 24 * (16 + i) by omega, show 24 * (16 + i) + 24 = 24 * (16 + i + 1) by omega] at h; exact h
  have hcol264C5 : ∀ i < 5, (decodeEF3_24 ((col.extract 264 768).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by rw [hcol264Sub i hi]; exact hcolC (11 + i) (by omega)
  have hcol384C10 : ∀ i < 10, (decodeEF3_24 ((col.extract 384 768).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by rw [hcol384Sub i hi]; exact hcolC (16 + i) (by omega)
  let pcBits := EF3.add (EF3.add (EF3.add (EF3.add (getCol 11) (ef3Scale (getCol 12) 2)) (ef3Scale (getCol 13) 4)) (ef3Scale (getCol 14) 8)) (ef3Scale (getCol 15) 16)
  let opVal := EF3.add (EF3.add (getCol 16) (ef3Scale (getCol 17) 2)) (EF3.add (ef3Scale (getCol 18) 4) (ef3Scale (getCol 19) 8))
  let dstVal := EF3.add (EF3.add (getCol 20) (ef3Scale (getCol 21) 2)) (ef3Scale (getCol 22) 4)
  let srcVal := EF3.add (EF3.add (getCol 23) (ef3Scale (getCol 24) 2)) (ef3Scale (getCol 25) 4)
  let ctlWord := EF3.add opVal (EF3.add (ef3Scale dstVal 16) (ef3Scale srcVal 128))
  have hpcBitsC : pcBits.canonical := mv2_ef3_add_canon _ _
  have hctlWordC : ctlWord.canonical := mv2_ef3_add_canon _ _
  have hpcBitsEq : hornerBit2Spec (decodeEF3List ((col.extract 264 768).extract 0 (24 * 5)) 5) = pcBits := by
    have h5 := mv3_air_hornerBit2_5 (getCol 11) (getCol 12) (getCol 13) (getCol 14) (getCol 15)
      (hgetColC 11 (by decide)) (hgetColC 12 (by decide)) (hgetColC 13 (by decide)) (hgetColC 14 (by decide)) (hgetColC 15 (by decide))
    have hext : ∀ i < 5, decodeEF3_24 (((col.extract 264 768).extract 0 (24 * 5)).extract (24 * i) (24 * (i + 1))) = getCol (11 + i) := fun i hi => by
      have h1 := ba_extract_extract (col.extract 264 768) 0 (24 * 5) (24 * i) 24 (by omega) (by omega)
      simp only [show 0 + 24 * i = 24 * i by omega, show 24 * i + 24 = 24 * (i + 1) by omega] at h1
      rw [h1, hcol264Sub i hi]; dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 (11 + i) (by omega)]
    have hdec5 : decodeEF3List ((col.extract 264 768).extract 0 (24 * 5)) 5 = [getCol 11, getCol 12, getCol 13, getCol 14, getCol 15] := by
      simp only [decodeEF3List, List.nil_append, List.cons_append]
      rw [hext 0 (by decide), hext 1 (by decide), hext 2 (by decide), hext 3 (by decide), hext 4 (by decide)]
    rw [hdec5]; exact h5
  have hctlWordEq : hornerBit2Spec (decodeEF3List ((col.extract 384 768).extract 0 (24 * 10)) 10) = ctlWord := by
    have h10 := mv3_air_hornerBit2_10 (getCol 16) (getCol 17) (getCol 18) (getCol 19) (getCol 20) (getCol 21) (getCol 22) (getCol 23) (getCol 24) (getCol 25)
    have hext : ∀ i < 10, decodeEF3_24 (((col.extract 384 768).extract 0 (24 * 10)).extract (24 * i) (24 * (i + 1))) = getCol (16 + i) := fun i hi => by
      have h1 := ba_extract_extract (col.extract 384 768) 0 (24 * 10) (24 * i) 24 (by omega) (by omega)
      simp only [show 0 + 24 * i = 24 * i by omega, show 24 * i + 24 = 24 * (i + 1) by omega] at h1
      rw [h1, hcol384Sub i hi]; dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 (16 + i) (by omega)]
    have hdec10 : decodeEF3List ((col.extract 384 768).extract 0 (24 * 10)) 10 =
        [getCol 16, getCol 17, getCol 18, getCol 19, getCol 20, getCol 21, getCol 22, getCol 23, getCol 24, getCol 25] := by
      simp only [decodeEF3List, List.nil_append, List.cons_append]
      rw [hext 0 (by decide), hext 1 (by decide), hext 2 (by decide), hext 3 (by decide), hext 4 (by decide),
          hext 5 (by decide), hext 6 (by decide), hext 7 (by decide), hext 8 (by decide), hext 9 (by decide)]
    rw [hdec10]; exact h10
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 61 + (1 + (1 + 170 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 170 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (9 + 73 * 5) + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (9 + 73 * 10) + (1 + (1 + (1 + 111 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + 111 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + 111 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + 111 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + 46 + (0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 32 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_19]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 33 (by decide)) (fitsNum_small 19 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xe8, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 34 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 35 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_744]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 36 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 744, _, fitsNum_small 744 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_31]
  apply rt_push (.direct 1) (ByteArray.mk #[0x46]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 37 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn75_BOOL_CHK hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 38 (by decide)) hlk75 decode_mv3FnBody_75 ⟨hcfg, htbl, rfl, rfl, rfl, (getCol 31), _, (hgetColC 31 (by decide)), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x40]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c6 39 (by decide)) (by decide) (by decide)
  have ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩ : PackedBound (4 * PNat ^ 2) accIn := haccInBd
  have _hu : unpack17 accIn = ⟨Int.ofNat _x0 % P, Int.ofNat _x1 % P, Int.ofNat _x2 % P⟩ := by rw [_haccEq]; exact unpack17_of_packed (Nat.lt_trans _hx0 mv3_air_4P2_lt_17) (Nat.lt_trans _hx1 mv3_air_4P2_lt_17) (Nat.lt_trans _hx2 mv3_air_4P2_lt_17)
  have _hresB := airAccStep_bound (c := (EF3.mul (getCol 31) (ef3SubBase (getCol 31) 1))) halphaC (mv2_ef3_mul_canon _ _) ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩
  apply rt_invoke cert_mv3_fn16_AIR_ACC_OP32 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 0 (by decide)) hlk16 decode_mv3FnBody_16 ⟨hcfg, htbl, rfl, rfl, rfl, alpha, (EF3.mul (getCol 31) (ef3SubBase (getCol 31) 1)), _x0, _x1, _x2, col, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, halphaC, (mv2_ef3_mul_canon _ _), Nat.lt_trans _hx0 mv3_air_4P2_lt_16, Nat.lt_trans _hx1 mv3_air_4P2_lt_16, Nat.lt_trans _hx2 mv3_air_4P2_lt_16, by omega, rfl, by rw [← _hu]; exact packedBound_fitsNum (by decide) _hresB, by rw [hcolGet_19]; exact hgetColC 19 (by decide), by rw [hcolGet_18]; exact hgetColC 18 (by decide), by rw [← _haccEq]; try rfl, rfl⟩
  rw [hcolGet_19, hcolGet_18, ← _hu]; clear _x0 _x1 _x2 _hx0 _hx1 _hx2 _haccEq _hu
  apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x01]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 1 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 2 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_384]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 3 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 384, _, fitsNum_small 384 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_16]
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 4 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 5 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (getCol 19) (getCol 18)), (getCol 16), _, (mv2_ef3_mul_canon _ _), (hgetColC 16 (by decide)), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x40]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 6 (by decide)) (by decide) (by decide)
  have ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩ : PackedBound (4 * PNat ^ 2) (airAccStep alpha (EF3.mul (getCol 31) (ef3SubBase (getCol 31) 1)) accIn) := (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccInBd)
  have _hu : unpack17 (airAccStep alpha (EF3.mul (getCol 31) (ef3SubBase (getCol 31) 1)) accIn) = ⟨Int.ofNat _x0 % P, Int.ofNat _x1 % P, Int.ofNat _x2 % P⟩ := by rw [_haccEq]; exact unpack17_of_packed (Nat.lt_trans _hx0 mv3_air_4P2_lt_17) (Nat.lt_trans _hx1 mv3_air_4P2_lt_17) (Nat.lt_trans _hx2 mv3_air_4P2_lt_17)
  have _hresB := airAccStep_bound (c := (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 16))) halphaC (mv2_ef3_mul_canon _ _) ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩
  apply rt_invoke cert_mv3_fn16_AIR_ACC_OP32 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 7 (by decide)) hlk16 decode_mv3FnBody_16 ⟨hcfg, htbl, rfl, rfl, rfl, alpha, (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 16)), _x0, _x1, _x2, col, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, halphaC, (mv2_ef3_mul_canon _ _), Nat.lt_trans _hx0 mv3_air_4P2_lt_16, Nat.lt_trans _hx1 mv3_air_4P2_lt_16, Nat.lt_trans _hx2 mv3_air_4P2_lt_16, by omega, rfl, by rw [← _hu]; exact packedBound_fitsNum (by decide) _hresB, by rw [hcolGet_19]; exact hgetColC 19 (by decide), by rw [hcolGet_18]; exact hgetColC 18 (by decide), by rw [← _haccEq]; try rfl, rfl⟩
  rw [hcolGet_19, hcolGet_18, ← _hu]; clear _x0 _x1 _x2 _hx0 _hx1 _hx2 _haccEq _hu
  apply rt_push (.direct 2) (ByteArray.mk #[0x98, 0x01]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 8 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 9 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_408]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 10 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 408, _, fitsNum_small 408 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_17]
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 11 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 12 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (getCol 19) (getCol 18)), (getCol 17), _, (mv2_ef3_mul_canon _ _), (hgetColC 17 (by decide)), rfl, rfl⟩
  apply rt_smallInt 11 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 13 (by decide))
  apply mv3_air_rt_accStep hcfg htbl hact hlk77 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 14 (by decide)) halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccInBd))
  apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 15 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_19]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 16 (by decide)) (fitsNum_small 19 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 17 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 18 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_192]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 19 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 192, _, fitsNum_small 192 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_8]
  apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 20 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_22]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 21 (by decide)) (fitsNum_small 22 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x01]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 22 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_264]
  apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 23 (by decide)) (fitsNum_small 264 (by decide)) (by omega)
  rw [hcolSz]
  apply rt_nip hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 24 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x78]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 25 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x42]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 26 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_120]
  apply rt_invoke cert_mv3_fn22_AIR_HORNER_BIT hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 27 (by decide)) hlk22 decode_mv3FnBody_22 ⟨hcfg, htbl, rfl, rfl, 5, (col.extract 264 768), _, by decide, by decide, hcol264Sz, hcol264C5, rfl, rfl, rfl⟩
  rw [hpcBitsEq]
  apply rt_smallInt 6 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 28 (by decide))
  apply rt_invoke cert_mv3_fn39_SUBE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 29 (by decide)) hlk39 decode_mv3FnBody_39 ⟨hcfg, rfl, rfl, rfl, (getCol 8), pcBits, _, (hgetColC 8 (by decide)), hpcBitsC, rfl, rfl⟩
  apply rt_smallInt 11 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 30 (by decide))
  apply mv3_air_rt_accStep hcfg htbl hact hlk77 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 31 (by decide)) halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccInBd)))
  apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 32 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_19]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 33 (by decide)) (fitsNum_small 19 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x01]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 34 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_384]
  apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 35 (by decide)) (fitsNum_small 384 (by decide)) (by omega)
  rw [hcolSz]
  apply rt_nip hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 36 (by decide))
  apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 37 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x42]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 38 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_240]
  apply rt_invoke cert_mv3_fn22_AIR_HORNER_BIT hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c7 39 (by decide)) hlk22 decode_mv3FnBody_22 ⟨hcfg, htbl, rfl, rfl, 10, (col.extract 384 768), _, by decide, by decide, hcol384Sz, hcol384C10, rfl, rfl, rfl⟩
  rw [hctlWordEq]
  apply rt_smallInt 13 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 0 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x25]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 1 (by decide)) (by decide) (by decide)
  have ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩ : PackedBound (4 * PNat ^ 2) (airAccStep alpha (EF3.sub (getCol 8) pcBits) (airAccStep alpha (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 17)) (airAccStep alpha (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 16)) (airAccStep alpha (EF3.mul (getCol 31) (ef3SubBase (getCol 31) 1)) accIn)))) := (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccInBd))))
  have _hu : unpack17 (airAccStep alpha (EF3.sub (getCol 8) pcBits) (airAccStep alpha (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 17)) (airAccStep alpha (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 16)) (airAccStep alpha (EF3.mul (getCol 31) (ef3SubBase (getCol 31) 1)) accIn)))) = ⟨Int.ofNat _x0 % P, Int.ofNat _x1 % P, Int.ofNat _x2 % P⟩ := by rw [_haccEq]; exact unpack17_of_packed (Nat.lt_trans _hx0 mv3_air_4P2_lt_17) (Nat.lt_trans _hx1 mv3_air_4P2_lt_17) (Nat.lt_trans _hx2 mv3_air_4P2_lt_17)
  have _hresB := airAccStep_bound (c := EF3.sub ctlWord progCtlV) halphaC (mv2_ef3_sub_canon ctlWord progCtlV) ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩
  apply rt_invoke cert_mv3_fn20_AIR_GET_SUB_ACC_PICK hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 2 (by decide)) hlk20 decode_mv3FnBody_20 ⟨hcfg, htbl, rfl, rfl, rfl, 13, progCtlB, col, alpha, ctlWord, _x0, _x1, _x2, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, fitsNum_small 13 (by decide), (by rw [encodeEF3_24_size]; decide), rfl, halphaC, hctlWordC, Nat.lt_trans _hx0 mv3_air_4P2_lt_16, Nat.lt_trans _hx1 mv3_air_4P2_lt_16, Nat.lt_trans _hx2 mv3_air_4P2_lt_16, rfl, by rw [hdecProgCtl]; exact hprogCtlC, by rw [hdecProgCtl, ← _hu]; exact packedBound_fitsNum (by decide) _hresB, by rw [← _haccEq]; try rfl, rfl⟩
  rw [hdecProgCtl, ← _hu]; clear _x0 _x1 _x2 _hx0 _hx1 _hx2 _haccEq _hu
  apply rt_push (.direct 2) (ByteArray.mk #[0x70, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 3 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 4 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_624]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 5 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 624, _, fitsNum_small 624 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_26]
  apply rt_smallInt 12 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 6 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x25]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 7 (by decide)) (by decide) (by decide)
  have ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩ : PackedBound (4 * PNat ^ 2) (airAccStep alpha (EF3.sub ctlWord progCtlV) (airAccStep alpha (EF3.sub (getCol 8) pcBits) (airAccStep alpha (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 17)) (airAccStep alpha (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 16)) (airAccStep alpha (EF3.mul (getCol 31) (ef3SubBase (getCol 31) 1)) accIn))))) := (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccInBd)))))
  have _hu : unpack17 (airAccStep alpha (EF3.sub ctlWord progCtlV) (airAccStep alpha (EF3.sub (getCol 8) pcBits) (airAccStep alpha (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 17)) (airAccStep alpha (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 16)) (airAccStep alpha (EF3.mul (getCol 31) (ef3SubBase (getCol 31) 1)) accIn))))) = ⟨Int.ofNat _x0 % P, Int.ofNat _x1 % P, Int.ofNat _x2 % P⟩ := by rw [_haccEq]; exact unpack17_of_packed (Nat.lt_trans _hx0 mv3_air_4P2_lt_17) (Nat.lt_trans _hx1 mv3_air_4P2_lt_17) (Nat.lt_trans _hx2 mv3_air_4P2_lt_17)
  have _hresB := airAccStep_bound (c := EF3.sub (getCol 26) progImmV) halphaC (mv2_ef3_sub_canon (getCol 26) progImmV) ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩
  apply rt_invoke cert_mv3_fn20_AIR_GET_SUB_ACC_PICK hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 8 (by decide)) hlk20 decode_mv3FnBody_20 ⟨hcfg, htbl, rfl, rfl, rfl, 12, progImmB, col, alpha, (getCol 26), _x0, _x1, _x2, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, fitsNum_small 12 (by decide), (by rw [encodeEF3_24_size]; decide), rfl, halphaC, (hgetColC 26 (by decide)), Nat.lt_trans _hx0 mv3_air_4P2_lt_16, Nat.lt_trans _hx1 mv3_air_4P2_lt_16, Nat.lt_trans _hx2 mv3_air_4P2_lt_16, rfl, by rw [hdecProgImm]; exact hprogImmC, by rw [hdecProgImm, ← _hu]; exact packedBound_fitsNum (by decide) _hresB, by rw [← _haccEq]; try rfl, rfl⟩
  rw [hdecProgImm, ← _hu]; clear _x0 _x1 _x2 _hx0 _hx1 _hx2 _haccEq _hu
  apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 9 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 10 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_648]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 11 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 648, _, fitsNum_small 648 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_27]
  apply rt_smallInt 8 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 12 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x25]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 13 (by decide)) (by decide) (by decide)
  have ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩ : PackedBound (4 * PNat ^ 2) (airAccStep alpha (EF3.sub (getCol 26) progImmV) (airAccStep alpha (EF3.sub ctlWord progCtlV) (airAccStep alpha (EF3.sub (getCol 8) pcBits) (airAccStep alpha (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 17)) (airAccStep alpha (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 16)) (airAccStep alpha (EF3.mul (getCol 31) (ef3SubBase (getCol 31) 1)) accIn)))))) := (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccInBd))))))
  have _hu : unpack17 (airAccStep alpha (EF3.sub (getCol 26) progImmV) (airAccStep alpha (EF3.sub ctlWord progCtlV) (airAccStep alpha (EF3.sub (getCol 8) pcBits) (airAccStep alpha (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 17)) (airAccStep alpha (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 16)) (airAccStep alpha (EF3.mul (getCol 31) (ef3SubBase (getCol 31) 1)) accIn)))))) = ⟨Int.ofNat _x0 % P, Int.ofNat _x1 % P, Int.ofNat _x2 % P⟩ := by rw [_haccEq]; exact unpack17_of_packed (Nat.lt_trans _hx0 mv3_air_4P2_lt_17) (Nat.lt_trans _hx1 mv3_air_4P2_lt_17) (Nat.lt_trans _hx2 mv3_air_4P2_lt_17)
  have _hresB := airAccStep_bound (c := EF3.sub (getCol 27) muxDst) halphaC (mv2_ef3_sub_canon (getCol 27) muxDst) ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩
  apply rt_invoke cert_mv3_fn20_AIR_GET_SUB_ACC_PICK hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 14 (by decide)) hlk20 decode_mv3FnBody_20 ⟨hcfg, htbl, rfl, rfl, rfl, 8, muxDstB, col, alpha, (getCol 27), _x0, _x1, _x2, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, fitsNum_small 8 (by decide), (by rw [encodeEF3_24_size]; decide), rfl, halphaC, (hgetColC 27 (by decide)), Nat.lt_trans _hx0 mv3_air_4P2_lt_16, Nat.lt_trans _hx1 mv3_air_4P2_lt_16, Nat.lt_trans _hx2 mv3_air_4P2_lt_16, rfl, by rw [hdecMuxDst]; exact hmuxDstC, by rw [hdecMuxDst, ← _hu]; exact packedBound_fitsNum (by decide) _hresB, by rw [← _haccEq]; try rfl, rfl⟩
  rw [hdecMuxDst, ← _hu]; clear _x0 _x1 _x2 _hx0 _hx1 _hx2 _haccEq _hu
  apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 15 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 16 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_672]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 17 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, _, fitsNum_small 672 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_28]
  apply rt_smallInt 7 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 18 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x25]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 19 (by decide)) (by decide) (by decide)
  have ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩ : PackedBound (4 * PNat ^ 2) (airAccStep alpha (EF3.sub (getCol 27) muxDst) (airAccStep alpha (EF3.sub (getCol 26) progImmV) (airAccStep alpha (EF3.sub ctlWord progCtlV) (airAccStep alpha (EF3.sub (getCol 8) pcBits) (airAccStep alpha (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 17)) (airAccStep alpha (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 16)) (airAccStep alpha (EF3.mul (getCol 31) (ef3SubBase (getCol 31) 1)) accIn))))))) := (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccInBd)))))))
  have _hu : unpack17 (airAccStep alpha (EF3.sub (getCol 27) muxDst) (airAccStep alpha (EF3.sub (getCol 26) progImmV) (airAccStep alpha (EF3.sub ctlWord progCtlV) (airAccStep alpha (EF3.sub (getCol 8) pcBits) (airAccStep alpha (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 17)) (airAccStep alpha (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 16)) (airAccStep alpha (EF3.mul (getCol 31) (ef3SubBase (getCol 31) 1)) accIn))))))) = ⟨Int.ofNat _x0 % P, Int.ofNat _x1 % P, Int.ofNat _x2 % P⟩ := by rw [_haccEq]; exact unpack17_of_packed (Nat.lt_trans _hx0 mv3_air_4P2_lt_17) (Nat.lt_trans _hx1 mv3_air_4P2_lt_17) (Nat.lt_trans _hx2 mv3_air_4P2_lt_17)
  have _hresB := airAccStep_bound (c := EF3.sub (getCol 28) muxSrc) halphaC (mv2_ef3_sub_canon (getCol 28) muxSrc) ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩
  apply rt_invoke cert_mv3_fn20_AIR_GET_SUB_ACC_PICK hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 20 (by decide)) hlk20 decode_mv3FnBody_20 ⟨hcfg, htbl, rfl, rfl, rfl, 7, muxSrcB, col, alpha, (getCol 28), _x0, _x1, _x2, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, fitsNum_small 7 (by decide), (by rw [encodeEF3_24_size]; decide), rfl, halphaC, (hgetColC 28 (by decide)), Nat.lt_trans _hx0 mv3_air_4P2_lt_16, Nat.lt_trans _hx1 mv3_air_4P2_lt_16, Nat.lt_trans _hx2 mv3_air_4P2_lt_16, rfl, by rw [hdecMuxSrc]; exact hmuxSrcC, by rw [hdecMuxSrc, ← _hu]; exact packedBound_fitsNum (by decide) _hresB, by rw [← _haccEq]; try rfl, rfl⟩
  rw [hdecMuxSrc, ← _hu]; clear _x0 _x1 _x2 _hx0 _hx1 _hx2 _haccEq _hu
  apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 21 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 22 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_240]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 23 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 240, _, fitsNum_small 240 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_10]
  apply rt_smallInt 10 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 24 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 25 (by decide)) (fitsNum_small 10 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 26 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 27 (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 28 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 0, _, fitsNum_small 0 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
  rw [hisOpGet_0]
  apply rt_smallInt 15 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 29 (by decide))
  apply rt_invoke cert_mv3_fn66_ONE_M hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 30 (by decide)) hlk66 decode_mv3FnBody_66 ⟨hcfg, htbl, rfl, rfl, rfl, (getIsOp 0), _, (hgetIsOpC 0 (by decide)), rfl, rfl⟩
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 31 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 32 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (getCol 10), (EF3.sub EF3.one (getIsOp 0)), _, (hgetColC 10 (by decide)), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
  apply rt_smallInt 11 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 33 (by decide))
  apply mv3_air_rt_accStep hcfg htbl hact hlk77 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 34 (by decide)) halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccInBd))))))))
  exact runsTo_refl _

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem fn83_phase3b (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha : EF3) (halphaC : alpha.canonical)
    (accIn : Int) (haccInBd : PackedBound (4 * PNat ^ 2) accIn)
    (muxSrcB muxDstB isDstB shrQuotB progImmB progCtlB notLastB isLastB isFirstB alphaB stateOut stateIn prog320 dig col next rZc : ByteArray)
    (rest altOut : List ByteArray)
    (hcolSz : col.size = 768)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical) :
    let colL := decodeEF3List col 32
    let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
    let frame18 := muxSrcB :: muxDstB :: isDstB :: isOpB :: shrQuotB :: progImmB :: progCtlB ::
                   notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest
    let getCol i := colL.getD i EF3.zero
    let getIsOp i := (expandEqBitsEF3 ((colL.drop 16).take 4)).getD i EF3.zero
    let cs3b : List EF3 := [(EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))) (EF3.mul (getIsOp 1) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 2) (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 3) (EF3.sub (getCol 29) (EF3.mul (getCol 27) (getCol 28))))) (EF3.mul (getIsOp 4) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 26)))) (EF3.mul (getIsOp 5) (EF3.sub (getCol 29) (getCol 28)))) (EF3.mul (getIsOp 6) (EF3.sub (getCol 29) (getCol 26)))) (EF3.mul (getIsOp 7) (EF3.sub (getCol 29) (getCol 31)))) (EF3.mul (getIsOp 12) (EF3.sub (EF3.sub (getCol 29) (EF3.mul (EF3.sq (getCol 30)) (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))) (getCol 27)))), (EF3.mul (EF3.mul (EF3.add (getIsOp 7) (getIsOp 8)) (getCol 28)) (getCol 31)), (EF3.mul (EF3.add (getIsOp 7) (getIsOp 8)) (EF3.sub (EF3.mul (getCol 28) (getCol 30)) (EF3.sub EF3.one (getCol 31))))]
    RunsTo 3240
      { ops := mv3FnOps_83, ip := 355, codeSep := cs,
        stack := encodeScriptNum accIn :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 534, codeSep := cs,
        stack := encodeScriptNum (cs3b.foldl (fun a c => airAccStep alpha c a) accIn) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  have hlk35 := mv3_lk_small htbl 1 0x01 mv3FnBody_35 (mv3_enc_small 1 (by decide) (by decide)) mv3FnLookup_35
  have hlk38 := mv3_lk_small htbl 2 0x02 mv3FnBody_38 (mv3_enc_small 2 (by decide) (by decide)) mv3FnLookup_38
  have hlk39 := mv3_lk_small htbl 6 0x06 mv3FnBody_39 (mv3_enc_small 6 (by decide) (by decide)) mv3FnLookup_39
  have hlk66 := mv3_lk_small htbl 15 0x0f mv3FnBody_66 (mv3_enc_small 15 (by decide) (by decide)) mv3FnLookup_66
  have hlk77 := mv3_lk_small htbl 11 0x0b mv3FnBody_77 (mv3_enc_small 11 (by decide) (by decide)) mv3FnLookup_77
  have hlk13 := mv3FnLookup_of_hasTable htbl mv3FnLookup_13
  have hlk15 := mv3FnLookup_of_hasTable htbl mv3FnLookup_15
  have hlk21 := mv3FnLookup_of_hasTable htbl mv3FnLookup_21
  have hlk30 := mv3FnLookup_of_hasTable htbl mv3FnLookup_30
  have hlk32 := mv3FnLookup_of_hasTable htbl mv3FnLookup_32
  have hlk37 := mv3FnLookup_of_hasTable htbl mv3FnLookup_37
  let colL := decodeEF3List col 32
  let getCol i := colL.getD i EF3.zero
  let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
  let getIsOp i := (expandEqBitsEF3 ((colL.drop 16).take 4)).getD i EF3.zero
  have hgetColC : ∀ i < 32, (getCol i).canonical := fun i hi => by
    dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 i hi]; exact hcolC i hi
  have hcolLCan : ∀ r ∈ colL, r.canonical := fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi32 : i < 32 := by rw [mv2_decodeEF3List_length] at hi; exact hi
    have hg := mv3_air_decodeEF3List_getD col 32 i hi32
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hg
    simp only [Option.getD_some] at hg; rw [hg]; exact hcolC i hi32
  have hopLen : ((colL.drop 16).take 4).length = 4 := by simp [colL, mv2_decodeEF3List_length]
  have hopCan : ∀ r ∈ (colL.drop 16).take 4, r.canonical := fun r hr => hcolLCan r (List.mem_of_mem_drop (List.mem_of_mem_take hr))
  have ⟨hisOpSz0, _, hisOpC0, hisOpDec0⟩ := mv3_air_expandEqBytes_props _ (by rw [hopLen]; decide) (by rw [hopLen]; decide) hopCan
  rw [hopLen] at hisOpSz0 hisOpC0 hisOpDec0
  have hisOpSz : isOpB.size = 384 := hisOpSz0
  have hisOpDec : decodeEF3List isOpB 16 = expandEqBitsEF3 ((colL.drop 16).take 4) := hisOpDec0
  have hgetIsOpC : ∀ i < 16, (getIsOp i).canonical := fun i hi => by
    dsimp only [getIsOp]; rw [← hisOpDec, mv3_air_decodeEF3List_getD isOpB 16 i hi]; exact hisOpC0 i hi
  have hcolGet_26 : decodeEF3_24 (col.extract 624 (624 + 24)) = getCol 26 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 26 (by decide)]
  have hcolGet_27 : decodeEF3_24 (col.extract 648 (648 + 24)) = getCol 27 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 27 (by decide)]
  have hcolGet_28 : decodeEF3_24 (col.extract 672 (672 + 24)) = getCol 28 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 28 (by decide)]
  have hcolGet_29 : decodeEF3_24 (col.extract 696 (696 + 24)) = getCol 29 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 29 (by decide)]
  have hcolGet_30 : decodeEF3_24 (col.extract 720 (720 + 24)) = getCol 30 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 30 (by decide)]
  have hcolGet_31 : decodeEF3_24 (col.extract 744 (744 + 24)) = getCol 31 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 31 (by decide)]
  have hisOpGet_0 : decodeEF3_24 (isOpB.extract 0 (0 + 24)) = getIsOp 0 := by dsimp only [getIsOp, isOpB, colL]; rw [← hisOpDec, mv3_air_decodeEF3List_getD _ 16 0 (by decide)]
  have hisOpGet_1 : decodeEF3_24 (isOpB.extract 24 (24 + 24)) = getIsOp 1 := by dsimp only [getIsOp, isOpB, colL]; rw [← hisOpDec, mv3_air_decodeEF3List_getD _ 16 1 (by decide)]
  have hisOpGet_2 : decodeEF3_24 (isOpB.extract 48 (48 + 24)) = getIsOp 2 := by dsimp only [getIsOp, isOpB, colL]; rw [← hisOpDec, mv3_air_decodeEF3List_getD _ 16 2 (by decide)]
  have hisOpGet_3 : decodeEF3_24 (isOpB.extract 72 (72 + 24)) = getIsOp 3 := by dsimp only [getIsOp, isOpB, colL]; rw [← hisOpDec, mv3_air_decodeEF3List_getD _ 16 3 (by decide)]
  have hisOpGet_4 : decodeEF3_24 (isOpB.extract 96 (96 + 24)) = getIsOp 4 := by dsimp only [getIsOp, isOpB, colL]; rw [← hisOpDec, mv3_air_decodeEF3List_getD _ 16 4 (by decide)]
  have hisOpGet_5 : decodeEF3_24 (isOpB.extract 120 (120 + 24)) = getIsOp 5 := by dsimp only [getIsOp, isOpB, colL]; rw [← hisOpDec, mv3_air_decodeEF3List_getD _ 16 5 (by decide)]
  have hisOpGet_6 : decodeEF3_24 (isOpB.extract 144 (144 + 24)) = getIsOp 6 := by dsimp only [getIsOp, isOpB, colL]; rw [← hisOpDec, mv3_air_decodeEF3List_getD _ 16 6 (by decide)]
  have hisOpGet_7 : decodeEF3_24 (isOpB.extract 168 (168 + 24)) = getIsOp 7 := by dsimp only [getIsOp, isOpB, colL]; rw [← hisOpDec, mv3_air_decodeEF3List_getD _ 16 7 (by decide)]
  have hisOpGet_8 : decodeEF3_24 (isOpB.extract 192 (192 + 24)) = getIsOp 8 := by dsimp only [getIsOp, isOpB, colL]; rw [← hisOpDec, mv3_air_decodeEF3List_getD _ 16 8 (by decide)]
  have hisOpGet_10 : decodeEF3_24 (isOpB.extract 240 (240 + 24)) = getIsOp 10 := by dsimp only [getIsOp, isOpB, colL]; rw [← hisOpDec, mv3_air_decodeEF3List_getD _ 16 10 (by decide)]
  have hisOpGet_12 : decodeEF3_24 (isOpB.extract 288 (288 + 24)) = getIsOp 12 := by dsimp only [getIsOp, isOpB, colL]; rw [← hisOpDec, mv3_air_decodeEF3List_getD _ 16 12 (by decide)]
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 135 + (1 + (1 + (1 + 127 + (1 + (1 + (1 + 135 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 71 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 135 + (1 + (1 + (1 + 127 + (1 + (1 + (1 + 71 + (1 + (1 + (1 + 127 + (1 + (1 + (1 + 71 + (1 + (1 + (1 + 127 + (1 + (1 + (1 + 71 + (1 + (1 + (1 + 127 + (1 + (1 + (1 + 71 + (1 + (1 + (1 + 31 + (1 + (1 + 39 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + 46 + (1 + (1 + 24 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + 138 + (1 + (1 + 36 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 138 + (1 + (1 + 36 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 46 + (0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  apply rt_smallInt 7 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 35 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 36 (by decide)) (fitsNum_small 7 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 37 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 38 (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c8 39 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 0, _, fitsNum_small 0 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
  rw [hisOpGet_0]
  apply rt_smallInt 10 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 0 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 1 (by decide)) (fitsNum_small 10 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 2 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 3 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_192]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 4 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 192, _, fitsNum_small 192 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
  rw [hisOpGet_8]
  apply rt_smallInt 2 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 5 (by decide))
  apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 6 (by decide)) hlk38 decode_mv3FnBody_38 ⟨hcfg, rfl, rfl, rfl, (getIsOp 0), (getIsOp 8), _, (hgetIsOpC 0 (by decide)), (hgetIsOpC 8 (by decide)), rfl, rfl⟩
  apply rt_smallInt 10 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 7 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 8 (by decide)) (fitsNum_small 10 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 9 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 10 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_240]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 11 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 240, _, fitsNum_small 240 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
  rw [hisOpGet_10]
  apply rt_smallInt 2 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 12 (by decide))
  apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 13 (by decide)) hlk38 decode_mv3FnBody_38 ⟨hcfg, rfl, rfl, rfl, (EF3.add (getIsOp 0) (getIsOp 8)), (getIsOp 10), _, (mv2_ef3_add_canon _ _), (hgetIsOpC 10 (by decide)), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 14 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_22]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 15 (by decide)) (fitsNum_small 22 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xb8, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 16 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 17 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_696]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 18 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 696, _, fitsNum_small 696 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_29]
  apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 19 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_25]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 20 (by decide)) (fitsNum_small 25 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 21 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 22 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_648]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 23 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 648, _, fitsNum_small 648 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_27]
  apply rt_smallInt 6 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 24 (by decide))
  apply rt_invoke cert_mv3_fn39_SUBE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 25 (by decide)) hlk39 decode_mv3FnBody_39 ⟨hcfg, rfl, rfl, rfl, (getCol 29), (getCol 27), _, (hgetColC 29 (by decide)), (hgetColC 27 (by decide)), rfl, rfl⟩
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 26 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 27 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)), (EF3.sub (getCol 29) (getCol 27)), _, (mv2_ef3_add_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
  apply rt_smallInt 10 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 28 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 29 (by decide)) (fitsNum_small 10 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 30 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x2c]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 31 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_24]
  apply rt_invoke cert_mv3_fn15_AIR_GET_RES_SUB_VALDST hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 32 (by decide)) hlk15 decode_mv3FnBody_15 ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, col, 24, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, fitsNum_small 24 (by decide), (by rw [hisOpSz]; decide), (by omega), rfl, by rw [hcolGet_29]; exact hgetColC 29 (by decide), by rw [hcolGet_27]; exact hgetColC 27 (by decide), rfl, rfl⟩
  rw [hisOpGet_1, hcolGet_29, hcolGet_27]
  apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 33 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 34 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_672]
  apply rt_invoke cert_mv3_fn21_AIR_GET_SUB_MUL_ADD_PICK10 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 35 (by decide)) hlk21 decode_mv3FnBody_21 ⟨hcfg, htbl, rfl, rfl, rfl, col, isOpB, 672, (EF3.sub (getCol 29) (getCol 27)), (getIsOp 1), (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))), [_, _, _, _, _, _, _], _, fitsNum_small 672 (by decide), (by rw [hcolSz]; decide), rfl, (mv2_ef3_sub_canon _ _), by rw [hcolGet_28]; exact (hgetColC 28 (by decide)), (hgetIsOpC 1 (by decide)), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
  rw [hcolGet_28]
  apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 36 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x2c]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 37 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_48]
  apply rt_invoke cert_mv3_fn15_AIR_GET_RES_SUB_VALDST hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 38 (by decide)) hlk15 decode_mv3FnBody_15 ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, col, 48, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, fitsNum_small 48 (by decide), (by rw [hisOpSz]; decide), (by omega), rfl, by rw [hcolGet_29]; exact hgetColC 29 (by decide), by rw [hcolGet_27]; exact hgetColC 27 (by decide), rfl, rfl⟩
  rw [hisOpGet_2, hcolGet_29, hcolGet_27]
  apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c9 39 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 0 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_672]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 1 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, _, fitsNum_small 672 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_28]
  apply rt_smallInt 2 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 2 (by decide))
  apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 3 (by decide)) hlk38 decode_mv3FnBody_38 ⟨hcfg, rfl, rfl, rfl, (EF3.sub (getCol 29) (getCol 27)), (getCol 28), _, (mv2_ef3_sub_canon _ _), (hgetColC 28 (by decide)), rfl, rfl⟩
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 4 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 5 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (getIsOp 2), (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28)), _, (hgetIsOpC 2 (by decide)), (mv2_ef3_add_canon _ _), rfl, rfl⟩
  apply rt_smallInt 2 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 6 (by decide))
  apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 7 (by decide)) hlk38 decode_mv3FnBody_38 ⟨hcfg, rfl, rfl, rfl, (EF3.add (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))) (EF3.mul (getIsOp 1) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))), (EF3.mul (getIsOp 2) (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28))), _, (mv2_ef3_add_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
  apply rt_smallInt 10 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 8 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 9 (by decide)) (fitsNum_small 10 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x48]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 10 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 11 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_72]
  apply rt_invoke cert_mv3_fn32_AIR_GET_RES_PICK hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 12 (by decide)) hlk32 decode_mv3FnBody_32 ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, col, 72, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, fitsNum_small 72 (by decide), (by rw [hisOpSz]; decide), (by omega), rfl, rfl, rfl⟩
  rw [hisOpGet_3, hcolGet_29]
  apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 13 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 14 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_648]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 15 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 648, _, fitsNum_small 648 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_27]
  apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 16 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_31]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 17 (by decide)) (fitsNum_small 31 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 18 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 19 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_672]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 20 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, _, fitsNum_small 672 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_28]
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 21 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 22 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (getCol 27), (getCol 28), _, (hgetColC 27 (by decide)), (hgetColC 28 (by decide)), rfl, rfl⟩
  apply rt_smallInt 6 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 23 (by decide))
  apply rt_invoke cert_mv3_fn39_SUBE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 24 (by decide)) hlk39 decode_mv3FnBody_39 ⟨hcfg, rfl, rfl, rfl, (getCol 29), (EF3.mul (getCol 27) (getCol 28)), _, (hgetColC 29 (by decide)), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 25 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 26 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (getIsOp 3), (EF3.sub (getCol 29) (EF3.mul (getCol 27) (getCol 28))), _, (hgetIsOpC 3 (by decide)), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
  apply rt_smallInt 2 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 27 (by decide))
  apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 28 (by decide)) hlk38 decode_mv3FnBody_38 ⟨hcfg, rfl, rfl, rfl, (EF3.add (EF3.add (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))) (EF3.mul (getIsOp 1) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 2) (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))), (EF3.mul (getIsOp 3) (EF3.sub (getCol 29) (EF3.mul (getCol 27) (getCol 28)))), _, (mv2_ef3_add_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
  apply rt_smallInt 10 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 29 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 30 (by decide)) (fitsNum_small 10 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 31 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x2c]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 32 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_96]
  apply rt_invoke cert_mv3_fn15_AIR_GET_RES_SUB_VALDST hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 33 (by decide)) hlk15 decode_mv3FnBody_15 ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, col, 96, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, fitsNum_small 96 (by decide), (by rw [hisOpSz]; decide), (by omega), rfl, by rw [hcolGet_29]; exact hgetColC 29 (by decide), by rw [hcolGet_27]; exact hgetColC 27 (by decide), rfl, rfl⟩
  rw [hisOpGet_4, hcolGet_29, hcolGet_27]
  apply rt_push (.direct 2) (ByteArray.mk #[0x70, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 34 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 35 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_624]
  apply rt_invoke cert_mv3_fn21_AIR_GET_SUB_MUL_ADD_PICK10 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 36 (by decide)) hlk21 decode_mv3FnBody_21 ⟨hcfg, htbl, rfl, rfl, rfl, col, isOpB, 624, (EF3.sub (getCol 29) (getCol 27)), (getIsOp 4), (EF3.add (EF3.add (EF3.add (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))) (EF3.mul (getIsOp 1) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 2) (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 3) (EF3.sub (getCol 29) (EF3.mul (getCol 27) (getCol 28))))), [_, _, _, _, _, _, _], _, fitsNum_small 624 (by decide), (by rw [hcolSz]; decide), rfl, (mv2_ef3_sub_canon _ _), by rw [hcolGet_26]; exact (hgetColC 26 (by decide)), (hgetIsOpC 4 (by decide)), (mv2_ef3_add_canon _ _), rfl, rfl⟩
  rw [hcolGet_26]
  apply rt_push (.direct 1) (ByteArray.mk #[0x78]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 37 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 38 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_120]
  apply rt_invoke cert_mv3_fn32_AIR_GET_RES_PICK hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c10 39 (by decide)) hlk32 decode_mv3FnBody_32 ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, col, 120, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, fitsNum_small 120 (by decide), (by rw [hisOpSz]; decide), (by omega), rfl, rfl, rfl⟩
  rw [hisOpGet_5, hcolGet_29]
  apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 0 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 1 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_672]
  apply rt_invoke cert_mv3_fn21_AIR_GET_SUB_MUL_ADD_PICK10 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 2 (by decide)) hlk21 decode_mv3FnBody_21 ⟨hcfg, htbl, rfl, rfl, rfl, col, isOpB, 672, (getCol 29), (getIsOp 5), (EF3.add (EF3.add (EF3.add (EF3.add (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))) (EF3.mul (getIsOp 1) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 2) (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 3) (EF3.sub (getCol 29) (EF3.mul (getCol 27) (getCol 28))))) (EF3.mul (getIsOp 4) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 26)))), [_, _, _, _, _, _, _], _, fitsNum_small 672 (by decide), (by rw [hcolSz]; decide), rfl, (hgetColC 29 (by decide)), by rw [hcolGet_28]; exact (hgetColC 28 (by decide)), (hgetIsOpC 5 (by decide)), (mv2_ef3_add_canon _ _), rfl, rfl⟩
  rw [hcolGet_28]
  apply rt_push (.direct 2) (ByteArray.mk #[0x90, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 3 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 4 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_144]
  apply rt_invoke cert_mv3_fn32_AIR_GET_RES_PICK hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 5 (by decide)) hlk32 decode_mv3FnBody_32 ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, col, 144, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, fitsNum_small 144 (by decide), (by rw [hisOpSz]; decide), (by omega), rfl, rfl, rfl⟩
  rw [hisOpGet_6, hcolGet_29]
  apply rt_push (.direct 2) (ByteArray.mk #[0x70, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 6 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 7 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_624]
  apply rt_invoke cert_mv3_fn21_AIR_GET_SUB_MUL_ADD_PICK10 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 8 (by decide)) hlk21 decode_mv3FnBody_21 ⟨hcfg, htbl, rfl, rfl, rfl, col, isOpB, 624, (getCol 29), (getIsOp 6), (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))) (EF3.mul (getIsOp 1) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 2) (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 3) (EF3.sub (getCol 29) (EF3.mul (getCol 27) (getCol 28))))) (EF3.mul (getIsOp 4) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 26)))) (EF3.mul (getIsOp 5) (EF3.sub (getCol 29) (getCol 28)))), [_, _, _, _, _, _, _], _, fitsNum_small 624 (by decide), (by rw [hcolSz]; decide), rfl, (hgetColC 29 (by decide)), by rw [hcolGet_26]; exact (hgetColC 26 (by decide)), (hgetIsOpC 6 (by decide)), (mv2_ef3_add_canon _ _), rfl, rfl⟩
  rw [hcolGet_26]
  apply rt_push (.direct 2) (ByteArray.mk #[0xa8, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 9 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 10 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_168]
  apply rt_invoke cert_mv3_fn32_AIR_GET_RES_PICK hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 11 (by decide)) hlk32 decode_mv3FnBody_32 ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, col, 168, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, fitsNum_small 168 (by decide), (by rw [hisOpSz]; decide), (by omega), rfl, rfl, rfl⟩
  rw [hisOpGet_7, hcolGet_29]
  apply rt_push (.direct 2) (ByteArray.mk #[0xe8, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 12 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 13 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_744]
  apply rt_invoke cert_mv3_fn21_AIR_GET_SUB_MUL_ADD_PICK10 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 14 (by decide)) hlk21 decode_mv3FnBody_21 ⟨hcfg, htbl, rfl, rfl, rfl, col, isOpB, 744, (getCol 29), (getIsOp 7), (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))) (EF3.mul (getIsOp 1) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 2) (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 3) (EF3.sub (getCol 29) (EF3.mul (getCol 27) (getCol 28))))) (EF3.mul (getIsOp 4) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 26)))) (EF3.mul (getIsOp 5) (EF3.sub (getCol 29) (getCol 28)))) (EF3.mul (getIsOp 6) (EF3.sub (getCol 29) (getCol 26)))), [_, _, _, _, _, _, _], _, fitsNum_small 744 (by decide), (by rw [hcolSz]; decide), rfl, (hgetColC 29 (by decide)), by rw [hcolGet_31]; exact (hgetColC 31 (by decide)), (hgetIsOpC 7 (by decide)), (mv2_ef3_add_canon _ _), rfl, rfl⟩
  rw [hcolGet_31]
  apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 15 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 16 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_288]
  apply rt_invoke cert_mv3_fn32_AIR_GET_RES_PICK hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 17 (by decide)) hlk32 decode_mv3FnBody_32 ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, col, 288, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, fitsNum_small 288 (by decide), (by rw [hisOpSz]; decide), (by omega), rfl, rfl, rfl⟩
  rw [hisOpGet_12, hcolGet_29]
  apply rt_push (.direct 2) (ByteArray.mk #[0xd0, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 18 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 19 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_720]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 20 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 720, _, fitsNum_small 720 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_30]
  apply rt_push (.direct 1) (ByteArray.mk #[0x2f]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 21 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn37_SQE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 22 (by decide)) hlk37 decode_mv3FnBody_37 ⟨hcfg, htbl, rfl, rfl, rfl, (getCol 30), _, (hgetColC 30 (by decide)), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 23 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_31]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 24 (by decide)) (fitsNum_small 31 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 25 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 26 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_648]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 27 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 648, _, fitsNum_small 648 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_27]
  apply rt_push (.direct 1) (ByteArray.mk #[0x22]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 28 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_34]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 29 (by decide)) (fitsNum_small 34 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 30 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 31 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_672]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 32 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, _, fitsNum_small 672 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_28]
  apply rt_smallInt 2 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 33 (by decide))
  apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 34 (by decide)) hlk38 decode_mv3FnBody_38 ⟨hcfg, rfl, rfl, rfl, (getCol 27), (getCol 28), _, (hgetColC 27 (by decide)), (hgetColC 28 (by decide)), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x22]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 35 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_34]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 36 (by decide)) (fitsNum_small 34 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x70, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 37 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 38 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_624]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c11 39 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 624, _, fitsNum_small 624 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_26]
  apply rt_smallInt 2 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 0 (by decide))
  apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 1 (by decide)) hlk38 decode_mv3FnBody_38 ⟨hcfg, rfl, rfl, rfl, (EF3.add (getCol 27) (getCol 28)), (getCol 26), _, (mv2_ef3_add_canon _ _), (hgetColC 26 (by decide)), rfl, rfl⟩
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 2 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 3 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.sq (getCol 30)), (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_add_canon _ _), rfl, rfl⟩
  apply rt_smallInt 6 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 4 (by decide))
  apply rt_invoke cert_mv3_fn39_SUBE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 5 (by decide)) hlk39 decode_mv3FnBody_39 ⟨hcfg, rfl, rfl, rfl, (getCol 29), (EF3.mul (EF3.sq (getCol 30)) (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26))), _, (hgetColC 29 (by decide)), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 6 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_28]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 7 (by decide)) (fitsNum_small 28 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 8 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 9 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_648]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 10 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 648, _, fitsNum_small 648 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_27]
  apply rt_smallInt 6 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 11 (by decide))
  apply rt_invoke cert_mv3_fn39_SUBE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 12 (by decide)) hlk39 decode_mv3FnBody_39 ⟨hcfg, rfl, rfl, rfl, (EF3.sub (getCol 29) (EF3.mul (EF3.sq (getCol 30)) (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))), (getCol 27), _, (mv2_ef3_sub_canon _ _), (hgetColC 27 (by decide)), rfl, rfl⟩
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 13 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 14 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (getIsOp 12), (EF3.sub (EF3.sub (getCol 29) (EF3.mul (EF3.sq (getCol 30)) (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))) (getCol 27)), _, (hgetIsOpC 12 (by decide)), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
  apply rt_smallInt 2 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 15 (by decide))
  apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 16 (by decide)) hlk38 decode_mv3FnBody_38 ⟨hcfg, rfl, rfl, rfl, (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))) (EF3.mul (getIsOp 1) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 2) (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 3) (EF3.sub (getCol 29) (EF3.mul (getCol 27) (getCol 28))))) (EF3.mul (getIsOp 4) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 26)))) (EF3.mul (getIsOp 5) (EF3.sub (getCol 29) (getCol 28)))) (EF3.mul (getIsOp 6) (EF3.sub (getCol 29) (getCol 26)))) (EF3.mul (getIsOp 7) (EF3.sub (getCol 29) (getCol 31)))), (EF3.mul (getIsOp 12) (EF3.sub (EF3.sub (getCol 29) (EF3.mul (EF3.sq (getCol 30)) (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))) (getCol 27))), _, (mv2_ef3_add_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x2e]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 17 (by decide)) (by decide) (by decide)
  have ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩ : PackedBound (4 * PNat ^ 2) accIn := haccInBd
  have _hu : unpack17 accIn = ⟨Int.ofNat _x0 % P, Int.ofNat _x1 % P, Int.ofNat _x2 % P⟩ := by rw [_haccEq]; exact unpack17_of_packed (Nat.lt_trans _hx0 mv3_air_4P2_lt_17) (Nat.lt_trans _hx1 mv3_air_4P2_lt_17) (Nat.lt_trans _hx2 mv3_air_4P2_lt_17)
  have _hresB := airAccStep_bound (c := (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))) (EF3.mul (getIsOp 1) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 2) (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 3) (EF3.sub (getCol 29) (EF3.mul (getCol 27) (getCol 28))))) (EF3.mul (getIsOp 4) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 26)))) (EF3.mul (getIsOp 5) (EF3.sub (getCol 29) (getCol 28)))) (EF3.mul (getIsOp 6) (EF3.sub (getCol 29) (getCol 26)))) (EF3.mul (getIsOp 7) (EF3.sub (getCol 29) (getCol 31)))) (EF3.mul (getIsOp 12) (EF3.sub (EF3.sub (getCol 29) (EF3.mul (EF3.sq (getCol 30)) (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))) (getCol 27))))) halphaC (mv2_ef3_add_canon _ _) ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩
  apply rt_invoke cert_mv3_fn30_AIR_ACC_ISZOP hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 18 (by decide)) hlk30 decode_mv3FnBody_30 ⟨hcfg, htbl, rfl, rfl, rfl, alpha, (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))) (EF3.mul (getIsOp 1) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 2) (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 3) (EF3.sub (getCol 29) (EF3.mul (getCol 27) (getCol 28))))) (EF3.mul (getIsOp 4) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 26)))) (EF3.mul (getIsOp 5) (EF3.sub (getCol 29) (getCol 28)))) (EF3.mul (getIsOp 6) (EF3.sub (getCol 29) (getCol 26)))) (EF3.mul (getIsOp 7) (EF3.sub (getCol 29) (getCol 31)))) (EF3.mul (getIsOp 12) (EF3.sub (EF3.sub (getCol 29) (EF3.mul (EF3.sq (getCol 30)) (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))) (getCol 27)))), _x0, _x1, _x2, isOpB, _, _, _, _, halphaC, (mv2_ef3_add_canon _ _), Nat.lt_trans _hx0 mv3_air_4P2_lt_16, Nat.lt_trans _hx1 mv3_air_4P2_lt_16, Nat.lt_trans _hx2 mv3_air_4P2_lt_16, by rw [hisOpSz]; decide, by rw [← _hu]; exact packedBound_fitsNum (by decide) _hresB, by rw [hisOpGet_7]; exact hgetIsOpC 7 (by decide), by rw [hisOpGet_8]; exact hgetIsOpC 8 (by decide), by rw [← _haccEq]; try rfl, rfl⟩
  rw [hisOpGet_7, hisOpGet_8, ← _hu]; clear _x0 _x1 _x2 _hx0 _hx1 _hx2 _haccEq _hu
  apply rt_push (.direct 1) (ByteArray.mk #[0x24]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 19 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn13_AIR_GET_VALSRC hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 20 (by decide)) hlk13 decode_mv3FnBody_13 ⟨hcfg, htbl, rfl, rfl, rfl, col, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, by omega, rfl, rfl, rfl⟩
  rw [hcolGet_28]
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 21 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 22 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (getIsOp 7) (getIsOp 8)), (getCol 28), _, (mv2_ef3_add_canon _ _), (hgetColC 28 (by decide)), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 23 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_22]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 24 (by decide)) (fitsNum_small 22 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xe8, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 25 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 26 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_744]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 27 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 744, _, fitsNum_small 744 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_31]
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 28 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 29 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (EF3.add (getIsOp 7) (getIsOp 8)) (getCol 28)), (getCol 31), _, (mv2_ef3_mul_canon _ _), (hgetColC 31 (by decide)), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x2e]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 30 (by decide)) (by decide) (by decide)
  have ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩ : PackedBound (4 * PNat ^ 2) (airAccStep alpha (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))) (EF3.mul (getIsOp 1) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 2) (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 3) (EF3.sub (getCol 29) (EF3.mul (getCol 27) (getCol 28))))) (EF3.mul (getIsOp 4) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 26)))) (EF3.mul (getIsOp 5) (EF3.sub (getCol 29) (getCol 28)))) (EF3.mul (getIsOp 6) (EF3.sub (getCol 29) (getCol 26)))) (EF3.mul (getIsOp 7) (EF3.sub (getCol 29) (getCol 31)))) (EF3.mul (getIsOp 12) (EF3.sub (EF3.sub (getCol 29) (EF3.mul (EF3.sq (getCol 30)) (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))) (getCol 27)))) accIn) := (airAccStep_bound halphaC (mv2_ef3_add_canon _ _) haccInBd)
  have _hu : unpack17 (airAccStep alpha (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))) (EF3.mul (getIsOp 1) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 2) (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 3) (EF3.sub (getCol 29) (EF3.mul (getCol 27) (getCol 28))))) (EF3.mul (getIsOp 4) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 26)))) (EF3.mul (getIsOp 5) (EF3.sub (getCol 29) (getCol 28)))) (EF3.mul (getIsOp 6) (EF3.sub (getCol 29) (getCol 26)))) (EF3.mul (getIsOp 7) (EF3.sub (getCol 29) (getCol 31)))) (EF3.mul (getIsOp 12) (EF3.sub (EF3.sub (getCol 29) (EF3.mul (EF3.sq (getCol 30)) (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))) (getCol 27)))) accIn) = ⟨Int.ofNat _x0 % P, Int.ofNat _x1 % P, Int.ofNat _x2 % P⟩ := by rw [_haccEq]; exact unpack17_of_packed (Nat.lt_trans _hx0 mv3_air_4P2_lt_17) (Nat.lt_trans _hx1 mv3_air_4P2_lt_17) (Nat.lt_trans _hx2 mv3_air_4P2_lt_17)
  have _hresB := airAccStep_bound (c := (EF3.mul (EF3.mul (EF3.add (getIsOp 7) (getIsOp 8)) (getCol 28)) (getCol 31))) halphaC (mv2_ef3_mul_canon _ _) ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩
  apply rt_invoke cert_mv3_fn30_AIR_ACC_ISZOP hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 31 (by decide)) hlk30 decode_mv3FnBody_30 ⟨hcfg, htbl, rfl, rfl, rfl, alpha, (EF3.mul (EF3.mul (EF3.add (getIsOp 7) (getIsOp 8)) (getCol 28)) (getCol 31)), _x0, _x1, _x2, isOpB, _, _, _, _, halphaC, (mv2_ef3_mul_canon _ _), Nat.lt_trans _hx0 mv3_air_4P2_lt_16, Nat.lt_trans _hx1 mv3_air_4P2_lt_16, Nat.lt_trans _hx2 mv3_air_4P2_lt_16, by rw [hisOpSz]; decide, by rw [← _hu]; exact packedBound_fitsNum (by decide) _hresB, by rw [hisOpGet_7]; exact hgetIsOpC 7 (by decide), by rw [hisOpGet_8]; exact hgetIsOpC 8 (by decide), by rw [← _haccEq]; try rfl, rfl⟩
  rw [hisOpGet_7, hisOpGet_8, ← _hu]; clear _x0 _x1 _x2 _hx0 _hx1 _hx2 _haccEq _hu
  apply rt_push (.direct 1) (ByteArray.mk #[0x24]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 32 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn13_AIR_GET_VALSRC hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 33 (by decide)) hlk13 decode_mv3FnBody_13 ⟨hcfg, htbl, rfl, rfl, rfl, col, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, by omega, rfl, rfl, rfl⟩
  rw [hcolGet_28]
  apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 34 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_25]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 35 (by decide)) (fitsNum_small 25 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xd0, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 36 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 37 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_720]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 38 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 720, _, fitsNum_small 720 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_30]
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c12 39 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 0 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (getCol 28), (getCol 30), _, (hgetColC 28 (by decide)), (hgetColC 30 (by decide)), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 1 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_25]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 2 (by decide)) (fitsNum_small 25 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xe8, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 3 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 4 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_744]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 5 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 744, _, fitsNum_small 744 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_31]
  apply rt_smallInt 15 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 6 (by decide))
  apply rt_invoke cert_mv3_fn66_ONE_M hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 7 (by decide)) hlk66 decode_mv3FnBody_66 ⟨hcfg, htbl, rfl, rfl, rfl, (getCol 31), _, (hgetColC 31 (by decide)), rfl, rfl⟩
  apply rt_smallInt 6 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 8 (by decide))
  apply rt_invoke cert_mv3_fn39_SUBE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 9 (by decide)) hlk39 decode_mv3FnBody_39 ⟨hcfg, rfl, rfl, rfl, (EF3.mul (getCol 28) (getCol 30)), (EF3.sub EF3.one (getCol 31)), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 10 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 11 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (getIsOp 7) (getIsOp 8)), (EF3.sub (EF3.mul (getCol 28) (getCol 30)) (EF3.sub EF3.one (getCol 31))), _, (mv2_ef3_add_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
  apply rt_smallInt 11 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 12 (by decide))
  apply mv3_air_rt_accStep hcfg htbl hact hlk77 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 13 (by decide)) halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_add_canon _ _) haccInBd))
  exact runsTo_refl _

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem fn83_phase3c (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha shrQuotV : EF3) (halphaC : alpha.canonical) (hshrQuotC : shrQuotV.canonical)
    (accIn : Int) (haccInBd : PackedBound (4 * PNat ^ 2) accIn)
    (muxSrcB muxDstB isDstB progImmB progCtlB notLastB isLastB isFirstB alphaB stateOut stateIn prog320 dig col next rZc : ByteArray)
    (rest altOut : List ByteArray)
    (hcolSz : col.size = 768)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical) :
    let colL := decodeEF3List col 32
    let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
    let frame18 := muxSrcB :: muxDstB :: isDstB :: isOpB :: encodeEF3_24 shrQuotV :: progImmB :: progCtlB ::
                   notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest
    let getCol i := colL.getD i EF3.zero
    let getIsOp i := (expandEqBitsEF3 ((colL.drop 16).take 4)).getD i EF3.zero
    let cs3c : List EF3 := [(EF3.mul (getIsOp 10) (getCol 28)), (EF3.mul (getIsOp 11) (EF3.add (EF3.scale (getCol 30) 6) (EF3.mul (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2) (ef3SubBase (EF3.sq (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2)) 1)))), (EF3.mul (EF3.mul (getIsOp 11) (getCol 30)) (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4))), (EF3.mul (getIsOp 12) (EF3.sub (getCol 30) (EF3.mul (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)) (EF3.sq (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))))), (EF3.mul (EF3.sub EF3.one (EF3.add (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11)) (getIsOp 12))) (getCol 30)), (EF3.mul (EF3.sub EF3.one (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11))) (getCol 31)), (EF3.mul (getIsOp 11) (EF3.sub (getCol 29) shrQuotV))]
    RunsTo 2287
      { ops := mv3FnOps_83, ip := 534, codeSep := cs,
        stack := encodeScriptNum accIn :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 665, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := encodeScriptNum (cs3c.foldl (fun a c => airAccStep alpha c a) accIn) :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  have hlk35 := mv3_lk_small htbl 1 0x01 mv3FnBody_35 (mv3_enc_small 1 (by decide) (by decide)) mv3FnLookup_35
  have hlk38 := mv3_lk_small htbl 2 0x02 mv3FnBody_38 (mv3_enc_small 2 (by decide) (by decide)) mv3FnLookup_38
  have hlk39 := mv3_lk_small htbl 6 0x06 mv3FnBody_39 (mv3_enc_small 6 (by decide) (by decide)) mv3FnLookup_39
  have hlk66 := mv3_lk_small htbl 15 0x0f mv3FnBody_66 (mv3_enc_small 15 (by decide) (by decide)) mv3FnLookup_66
  have hlk77 := mv3_lk_small htbl 11 0x0b mv3FnBody_77 (mv3_enc_small 11 (by decide) (by decide)) mv3FnLookup_77
  have hlk2 := mv3FnLookup_of_hasTable htbl mv3FnLookup_2
  have hlk5 := mv3FnLookup_of_hasTable htbl mv3FnLookup_5
  have hlk13 := mv3FnLookup_of_hasTable htbl mv3FnLookup_13
  have hlk18 := mv3FnLookup_of_hasTable htbl mv3FnLookup_18
  have hlk19 := mv3FnLookup_of_hasTable htbl mv3FnLookup_19
  have hlk24 := mv3FnLookup_of_hasTable htbl mv3FnLookup_24
  have hlk40 := mv3FnLookup_of_hasTable htbl mv3FnLookup_40
  let colL := decodeEF3List col 32
  let getCol i := colL.getD i EF3.zero
  let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
  let getIsOp i := (expandEqBitsEF3 ((colL.drop 16).take 4)).getD i EF3.zero
  let shrQuotB := encodeEF3_24 shrQuotV
  have hgetColC : ∀ i < 32, (getCol i).canonical := fun i hi => by
    dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 i hi]; exact hcolC i hi
  have hcolLCan : ∀ r ∈ colL, r.canonical := fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi32 : i < 32 := by rw [mv2_decodeEF3List_length] at hi; exact hi
    have hg := mv3_air_decodeEF3List_getD col 32 i hi32
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hg
    simp only [Option.getD_some] at hg; rw [hg]; exact hcolC i hi32
  have hopLen : ((colL.drop 16).take 4).length = 4 := by simp [colL, mv2_decodeEF3List_length]
  have hopCan : ∀ r ∈ (colL.drop 16).take 4, r.canonical := fun r hr => hcolLCan r (List.mem_of_mem_drop (List.mem_of_mem_take hr))
  have ⟨hisOpSz0, _, hisOpC0, hisOpDec0⟩ := mv3_air_expandEqBytes_props _ (by rw [hopLen]; decide) (by rw [hopLen]; decide) hopCan
  rw [hopLen] at hisOpSz0 hisOpC0 hisOpDec0
  have hisOpSz : isOpB.size = 384 := hisOpSz0
  have hisOpDec : decodeEF3List isOpB 16 = expandEqBitsEF3 ((colL.drop 16).take 4) := hisOpDec0
  have hgetIsOpC : ∀ i < 16, (getIsOp i).canonical := fun i hi => by
    dsimp only [getIsOp]; rw [← hisOpDec, mv3_air_decodeEF3List_getD isOpB 16 i hi]; exact hisOpC0 i hi
  have hdecShrQuot := mv3_air_dec_enc shrQuotV hshrQuotC
  have hcolGet_26 : decodeEF3_24 (col.extract 624 (624 + 24)) = getCol 26 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 26 (by decide)]
  have hcolGet_27 : decodeEF3_24 (col.extract 648 (648 + 24)) = getCol 27 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 27 (by decide)]
  have hcolGet_28 : decodeEF3_24 (col.extract 672 (672 + 24)) = getCol 28 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 28 (by decide)]
  have hcolGet_29 : decodeEF3_24 (col.extract 696 (696 + 24)) = getCol 29 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 29 (by decide)]
  have hcolGet_30 : decodeEF3_24 (col.extract 720 (720 + 24)) = getCol 30 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 30 (by decide)]
  have hcolGet_31 : decodeEF3_24 (col.extract 744 (744 + 24)) = getCol 31 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 31 (by decide)]
  have hisOpGet_7 : decodeEF3_24 (isOpB.extract 168 (168 + 24)) = getIsOp 7 := by dsimp only [getIsOp, isOpB, colL]; rw [← hisOpDec, mv3_air_decodeEF3List_getD _ 16 7 (by decide)]
  have hisOpGet_8 : decodeEF3_24 (isOpB.extract 192 (192 + 24)) = getIsOp 8 := by dsimp only [getIsOp, isOpB, colL]; rw [← hisOpDec, mv3_air_decodeEF3List_getD _ 16 8 (by decide)]
  have hisOpGet_10 : decodeEF3_24 (isOpB.extract 240 (240 + 24)) = getIsOp 10 := by dsimp only [getIsOp, isOpB, colL]; rw [← hisOpDec, mv3_air_decodeEF3List_getD _ 16 10 (by decide)]
  have hisOpGet_11 : decodeEF3_24 (isOpB.extract 264 (264 + 24)) = getIsOp 11 := by dsimp only [getIsOp, isOpB, colL]; rw [← hisOpDec, mv3_air_decodeEF3List_getD _ 16 11 (by decide)]
  have hisOpGet_12 : decodeEF3_24 (isOpB.extract 288 (288 + 24)) = getIsOp 12 := by dsimp only [getIsOp, isOpB, colL]; rw [← hisOpDec, mv3_air_decodeEF3List_getD _ 16 12 (by decide)]
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 36 + (1 + (1 + 134 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + 15 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + 79 + (9 + (1 + (1 + 47 + (53 + (1 + (1 + 16 + (1 + (1 + 134 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 36 + (1 + (1 + (1 + 79 + (1 + (1 + 46 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + 47 + (1 + (1 + 46 + (1 + (1 + 24 + (1 + (1 + 242 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + 29 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 242 + (1 + (1 + 29 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 134 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 46 + (1 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  apply rt_smallInt 7 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 14 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 15 (by decide)) (fitsNum_small 7 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 16 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 17 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_240]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 18 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 240, _, fitsNum_small 240 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
  rw [hisOpGet_10]
  apply rt_push (.direct 1) (ByteArray.mk #[0x24]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 19 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn13_AIR_GET_VALSRC hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 20 (by decide)) hlk13 decode_mv3FnBody_13 ⟨hcfg, htbl, rfl, rfl, rfl, col, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, by omega, rfl, rfl, rfl⟩
  rw [hcolGet_28]
  apply rt_push (.direct 1) (ByteArray.mk #[0x2d]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 21 (by decide)) (by decide) (by decide)
  have ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩ : PackedBound (4 * PNat ^ 2) accIn := haccInBd
  have _hu : unpack17 accIn = ⟨Int.ofNat _x0 % P, Int.ofNat _x1 % P, Int.ofNat _x2 % P⟩ := by rw [_haccEq]; exact unpack17_of_packed (Nat.lt_trans _hx0 mv3_air_4P2_lt_17) (Nat.lt_trans _hx1 mv3_air_4P2_lt_17) (Nat.lt_trans _hx2 mv3_air_4P2_lt_17)
  have _hresB := airAccStep_bound (c := EF3.mul (getIsOp 10) (getCol 28)) halphaC (mv2_ef3_mul_canon (getIsOp 10) (getCol 28)) ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩
  apply rt_invoke cert_mv3_fn18_AIR_MUL_ACC_ISOP11_PICKCOL hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 22 (by decide)) hlk18 decode_mv3FnBody_18 ⟨hcfg, htbl, rfl, rfl, rfl, alpha, (getIsOp 10), (getCol 28), _x0, _x1, _x2, isOpB, col, [_, _, _], [_, _, _, _, _, _, _, _, _, _, _], _, halphaC, (hgetIsOpC 10 (by decide)), (hgetColC 28 (by decide)), Nat.lt_trans _hx0 mv3_air_4P2_lt_16, Nat.lt_trans _hx1 mv3_air_4P2_lt_16, Nat.lt_trans _hx2 mv3_air_4P2_lt_16, by rw [hisOpSz]; decide, rfl, rfl, by rw [← _hu]; exact packedBound_fitsNum (by decide) _hresB, by rw [← _haccEq]; try rfl, rfl⟩
  rw [hisOpGet_11, ← _hu]; clear _x0 _x1 _x2 _hx0 _hx1 _hx2 _haccEq _hu
  apply rt_push (.direct 2) (ByteArray.mk #[0xd0, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 23 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 24 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_720]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 25 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 720, _, fitsNum_small 720 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_30]
  apply rt_smallInt 6 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 26 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 27 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn40_MULF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 28 (by decide)) hlk40 decode_mv3FnBody_40 ⟨hcfg, rfl, rfl, rfl, (getCol 30), 6, _, (hgetColC 30 (by decide)), by unfold FpCanon P; decide, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 29 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_25]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 30 (by decide)) (fitsNum_small 25 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 31 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 32 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_672]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 33 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, _, fitsNum_small 672 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_28]
  apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 34 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x36]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 35 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_28]
  apply rt_invoke cert_mv3_fn2_AIR_SUB_4RES hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 36 (by decide)) hlk2 decode_mv3FnBody_2 ⟨hcfg, htbl, rfl, rfl, rfl, 28, col, (getCol 28), _, fitsNum_small 28 (by decide), by omega, rfl, (hgetColC 28 (by decide)), by rw [hcolGet_29]; exact hgetColC 29 (by decide), rfl, rfl⟩
  rw [hcolGet_29]
  apply mv3_air_inline_sub2 hcfg hact hlk24 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 37 (by decide)) (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 38 (by decide)) (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c13 39 (by decide)) (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 0 (by decide)) (mv2_ef3_sub_canon _ _)
  apply rt_push (.direct 1) (ByteArray.mk #[0x1e]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 1 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn19_AIR_DUP_SQE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 2 (by decide)) hlk19 decode_mv3FnBody_19 ⟨hcfg, htbl, rfl, rfl, rfl, (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2), _, (mv3_air_ef3SubBase_canon _ _), rfl, rfl⟩
  apply mv3_air_inline_addBase_mule (C := PNat - 1) hcfg htbl hact hlk35 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 3 (by decide)) (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 4 (by decide)) (by decide) (by decide) mv3_air_pMinus1_eq (by decide) (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 5 (by decide)) (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 6 (by decide)) (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 7 (by decide)) (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 8 (by decide)) (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 9 (by decide)) (mv3_air_ef3SubBase_canon _ _) (mv2_ef3_mul_canon _ _)
  rw [mv3_air_ef3AddBase_pMinus1]
  apply rt_smallInt 2 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 10 (by decide))
  apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 11 (by decide)) hlk38 decode_mv3FnBody_38 ⟨hcfg, rfl, rfl, rfl, (EF3.scale (getCol 30) 6), (EF3.mul (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2) (ef3SubBase (EF3.sq (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2)) 1)), _, (mv3_air_ef3_scale_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x2d]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 12 (by decide)) (by decide) (by decide)
  have ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩ : PackedBound (4 * PNat ^ 2) (airAccStep alpha (EF3.mul (getIsOp 10) (getCol 28)) accIn) := (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccInBd)
  have _hu : unpack17 (airAccStep alpha (EF3.mul (getIsOp 10) (getCol 28)) accIn) = ⟨Int.ofNat _x0 % P, Int.ofNat _x1 % P, Int.ofNat _x2 % P⟩ := by rw [_haccEq]; exact unpack17_of_packed (Nat.lt_trans _hx0 mv3_air_4P2_lt_17) (Nat.lt_trans _hx1 mv3_air_4P2_lt_17) (Nat.lt_trans _hx2 mv3_air_4P2_lt_17)
  have _hresB := airAccStep_bound (c := EF3.mul (getIsOp 11) (EF3.add (EF3.scale (getCol 30) 6) (EF3.mul (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2) (ef3SubBase (EF3.sq (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2)) 1)))) halphaC (mv2_ef3_mul_canon (getIsOp 11) (EF3.add (EF3.scale (getCol 30) 6) (EF3.mul (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2) (ef3SubBase (EF3.sq (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2)) 1)))) ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩
  apply rt_invoke cert_mv3_fn18_AIR_MUL_ACC_ISOP11_PICKCOL hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 13 (by decide)) hlk18 decode_mv3FnBody_18 ⟨hcfg, htbl, rfl, rfl, rfl, alpha, (getIsOp 11), (EF3.add (EF3.scale (getCol 30) 6) (EF3.mul (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2) (ef3SubBase (EF3.sq (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2)) 1))), _x0, _x1, _x2, isOpB, col, [_, _, _], [_, _, _, _, _, _, _, _, _, _, _], _, halphaC, (hgetIsOpC 11 (by decide)), (mv2_ef3_add_canon _ _), Nat.lt_trans _hx0 mv3_air_4P2_lt_16, Nat.lt_trans _hx1 mv3_air_4P2_lt_16, Nat.lt_trans _hx2 mv3_air_4P2_lt_16, by rw [hisOpSz]; decide, rfl, rfl, by rw [← _hu]; exact packedBound_fitsNum (by decide) _hresB, by rw [← _haccEq]; try rfl, rfl⟩
  rw [hisOpGet_11, ← _hu]; clear _x0 _x1 _x2 _hx0 _hx1 _hx2 _haccEq _hu
  apply rt_push (.direct 2) (ByteArray.mk #[0xd0, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 14 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 15 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_720]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 16 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 720, _, fitsNum_small 720 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_30]
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 17 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 18 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (getIsOp 11), (getCol 30), _, (hgetIsOpC 11 (by decide)), (hgetColC 30 (by decide)), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x24]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 19 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn13_AIR_GET_VALSRC hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 20 (by decide)) hlk13 decode_mv3FnBody_13 ⟨hcfg, htbl, rfl, rfl, rfl, col, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, by omega, rfl, rfl, rfl⟩
  rw [hcolGet_28]
  apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 21 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x36]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 22 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_25]
  apply rt_invoke cert_mv3_fn2_AIR_SUB_4RES hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 23 (by decide)) hlk2 decode_mv3FnBody_2 ⟨hcfg, htbl, rfl, rfl, rfl, 25, col, (getCol 28), _, fitsNum_small 25 (by decide), by omega, rfl, (hgetColC 28 (by decide)), by rw [hcolGet_29]; exact hgetColC 29 (by decide), rfl, rfl⟩
  rw [hcolGet_29]
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 24 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 25 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (getIsOp 11) (getCol 30)), (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
  apply rt_smallInt 11 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 26 (by decide))
  apply mv3_air_rt_accStep hcfg htbl hact hlk77 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 27 (by decide)) halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccInBd))
  apply rt_smallInt 7 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 28 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 29 (by decide)) (fitsNum_small 7 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 30 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 31 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_288]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 32 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 288, _, fitsNum_small 288 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
  rw [hisOpGet_12]
  apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 33 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_22]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 34 (by decide)) (fitsNum_small 22 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xd0, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 35 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 36 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_720]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 37 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 720, _, fitsNum_small 720 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_30]
  apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 38 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_25]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c14 39 (by decide)) (fitsNum_small 25 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 0 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 1 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_648]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 2 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 648, _, fitsNum_small 648 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_27]
  apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 3 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_28]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 4 (by decide)) (fitsNum_small 28 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 5 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 6 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_672]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 7 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, _, fitsNum_small 672 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_28]
  apply rt_smallInt 2 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 8 (by decide))
  apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 9 (by decide)) hlk38 decode_mv3FnBody_38 ⟨hcfg, rfl, rfl, rfl, (getCol 27), (getCol 28), _, (hgetColC 27 (by decide)), (hgetColC 28 (by decide)), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 10 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_28]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 11 (by decide)) (fitsNum_small 28 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x70, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 12 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 13 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_624]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 14 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 624, _, fitsNum_small 624 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_26]
  apply rt_smallInt 2 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 15 (by decide))
  apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 16 (by decide)) hlk38 decode_mv3FnBody_38 ⟨hcfg, rfl, rfl, rfl, (EF3.add (getCol 27) (getCol 28)), (getCol 26), _, (mv2_ef3_add_canon _ _), (hgetColC 26 (by decide)), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x1e]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 17 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn19_AIR_DUP_SQE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 18 (by decide)) hlk19 decode_mv3FnBody_19 ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)), _, (mv2_ef3_add_canon _ _), rfl, rfl⟩
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 19 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 20 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)), (EF3.sq (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26))), _, (mv2_ef3_add_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
  apply rt_smallInt 6 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 21 (by decide))
  apply rt_invoke cert_mv3_fn39_SUBE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 22 (by decide)) hlk39 decode_mv3FnBody_39 ⟨hcfg, rfl, rfl, rfl, (getCol 30), (EF3.mul (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)) (EF3.sq (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))), _, (hgetColC 30 (by decide)), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x37]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 23 (by decide)) (by decide) (by decide)
  have ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩ : PackedBound (4 * PNat ^ 2) (airAccStep alpha (EF3.mul (EF3.mul (getIsOp 11) (getCol 30)) (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4))) (airAccStep alpha (EF3.mul (getIsOp 11) (EF3.add (EF3.scale (getCol 30) 6) (EF3.mul (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2) (ef3SubBase (EF3.sq (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2)) 1)))) (airAccStep alpha (EF3.mul (getIsOp 10) (getCol 28)) accIn))) := (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccInBd)))
  have _hu : unpack17 (airAccStep alpha (EF3.mul (EF3.mul (getIsOp 11) (getCol 30)) (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4))) (airAccStep alpha (EF3.mul (getIsOp 11) (EF3.add (EF3.scale (getCol 30) 6) (EF3.mul (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2) (ef3SubBase (EF3.sq (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2)) 1)))) (airAccStep alpha (EF3.mul (getIsOp 10) (getCol 28)) accIn))) = ⟨Int.ofNat _x0 % P, Int.ofNat _x1 % P, Int.ofNat _x2 % P⟩ := by rw [_haccEq]; exact unpack17_of_packed (Nat.lt_trans _hx0 mv3_air_4P2_lt_17) (Nat.lt_trans _hx1 mv3_air_4P2_lt_17) (Nat.lt_trans _hx2 mv3_air_4P2_lt_17)
  have _hresB := airAccStep_bound (c := EF3.mul (getIsOp 12) (EF3.sub (getCol 30) (EF3.mul (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)) (EF3.sq (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))))) halphaC (mv2_ef3_mul_canon (getIsOp 12) (EF3.sub (getCol 30) (EF3.mul (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)) (EF3.sq (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))))) ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩
  apply rt_invoke cert_mv3_fn5_AIR_MUL_ACC_ISZOP_PLUS_11 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 24 (by decide)) hlk5 decode_mv3FnBody_5 ⟨hcfg, htbl, rfl, rfl, rfl, alpha, (getIsOp 12), (EF3.sub (getCol 30) (EF3.mul (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)) (EF3.sq (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26))))), _x0, _x1, _x2, isOpB, _, _, _, _, halphaC, (hgetIsOpC 12 (by decide)), (mv2_ef3_sub_canon _ _), Nat.lt_trans _hx0 mv3_air_4P2_lt_16, Nat.lt_trans _hx1 mv3_air_4P2_lt_16, Nat.lt_trans _hx2 mv3_air_4P2_lt_16, by rw [hisOpSz]; decide, by rw [← _hu]; exact packedBound_fitsNum (by decide) _hresB, by rw [hisOpGet_7]; exact hgetIsOpC 7 (by decide), by rw [hisOpGet_8]; exact hgetIsOpC 8 (by decide), by rw [hisOpGet_11]; exact hgetIsOpC 11 (by decide), by rw [← _haccEq]; try rfl, rfl⟩
  rw [hisOpGet_7, hisOpGet_8, hisOpGet_11, ← _hu]; clear _x0 _x1 _x2 _hx0 _hx1 _hx2 _haccEq _hu
  apply rt_smallInt 10 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 25 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 26 (by decide)) (fitsNum_small 10 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 27 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 28 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_288]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 29 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 288, _, fitsNum_small 288 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
  rw [hisOpGet_12]
  apply rt_smallInt 2 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 30 (by decide))
  apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 31 (by decide)) hlk38 decode_mv3FnBody_38 ⟨hcfg, rfl, rfl, rfl, (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11)), (getIsOp 12), _, (mv2_ef3_add_canon _ _), (hgetIsOpC 12 (by decide)), rfl, rfl⟩
  apply rt_smallInt 15 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 32 (by decide))
  apply rt_invoke cert_mv3_fn66_ONE_M hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 33 (by decide)) hlk66 decode_mv3FnBody_66 ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11)) (getIsOp 12)), _, (mv2_ef3_add_canon _ _), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 34 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_22]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 35 (by decide)) (fitsNum_small 22 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xd0, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 36 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 37 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_720]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 38 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 720, _, fitsNum_small 720 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_30]
  apply rt_push (.direct 1) (ByteArray.mk #[0x37]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c15 39 (by decide)) (by decide) (by decide)
  have ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩ : PackedBound (4 * PNat ^ 2) (airAccStep alpha (EF3.mul (getIsOp 12) (EF3.sub (getCol 30) (EF3.mul (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)) (EF3.sq (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))))) (airAccStep alpha (EF3.mul (EF3.mul (getIsOp 11) (getCol 30)) (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4))) (airAccStep alpha (EF3.mul (getIsOp 11) (EF3.add (EF3.scale (getCol 30) 6) (EF3.mul (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2) (ef3SubBase (EF3.sq (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2)) 1)))) (airAccStep alpha (EF3.mul (getIsOp 10) (getCol 28)) accIn)))) := (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccInBd))))
  have _hu : unpack17 (airAccStep alpha (EF3.mul (getIsOp 12) (EF3.sub (getCol 30) (EF3.mul (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)) (EF3.sq (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))))) (airAccStep alpha (EF3.mul (EF3.mul (getIsOp 11) (getCol 30)) (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4))) (airAccStep alpha (EF3.mul (getIsOp 11) (EF3.add (EF3.scale (getCol 30) 6) (EF3.mul (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2) (ef3SubBase (EF3.sq (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2)) 1)))) (airAccStep alpha (EF3.mul (getIsOp 10) (getCol 28)) accIn)))) = ⟨Int.ofNat _x0 % P, Int.ofNat _x1 % P, Int.ofNat _x2 % P⟩ := by rw [_haccEq]; exact unpack17_of_packed (Nat.lt_trans _hx0 mv3_air_4P2_lt_17) (Nat.lt_trans _hx1 mv3_air_4P2_lt_17) (Nat.lt_trans _hx2 mv3_air_4P2_lt_17)
  have _hresB := airAccStep_bound (c := EF3.mul (EF3.sub EF3.one (EF3.add (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11)) (getIsOp 12))) (getCol 30)) halphaC (mv2_ef3_mul_canon (EF3.sub EF3.one (EF3.add (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11)) (getIsOp 12))) (getCol 30)) ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩
  apply rt_invoke cert_mv3_fn5_AIR_MUL_ACC_ISZOP_PLUS_11 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 0 (by decide)) hlk5 decode_mv3FnBody_5 ⟨hcfg, htbl, rfl, rfl, rfl, alpha, (EF3.sub EF3.one (EF3.add (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11)) (getIsOp 12))), (getCol 30), _x0, _x1, _x2, isOpB, _, _, _, _, halphaC, (mv2_ef3_sub_canon _ _), (hgetColC 30 (by decide)), Nat.lt_trans _hx0 mv3_air_4P2_lt_16, Nat.lt_trans _hx1 mv3_air_4P2_lt_16, Nat.lt_trans _hx2 mv3_air_4P2_lt_16, by rw [hisOpSz]; decide, by rw [← _hu]; exact packedBound_fitsNum (by decide) _hresB, by rw [hisOpGet_7]; exact hgetIsOpC 7 (by decide), by rw [hisOpGet_8]; exact hgetIsOpC 8 (by decide), by rw [hisOpGet_11]; exact hgetIsOpC 11 (by decide), by rw [← _haccEq]; try rfl, rfl⟩
  rw [hisOpGet_7, hisOpGet_8, hisOpGet_11, ← _hu]; clear _x0 _x1 _x2 _hx0 _hx1 _hx2 _haccEq _hu
  apply rt_smallInt 15 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 1 (by decide))
  apply rt_invoke cert_mv3_fn66_ONE_M hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 2 (by decide)) hlk66 decode_mv3FnBody_66 ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11)), _, (mv2_ef3_add_canon _ _), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 3 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_22]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 4 (by decide)) (fitsNum_small 22 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xe8, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 5 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 6 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_744]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 7 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 744, _, fitsNum_small 744 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_31]
  apply rt_push (.direct 1) (ByteArray.mk #[0x2d]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 8 (by decide)) (by decide) (by decide)
  have ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩ : PackedBound (4 * PNat ^ 2) (airAccStep alpha (EF3.mul (EF3.sub EF3.one (EF3.add (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11)) (getIsOp 12))) (getCol 30)) (airAccStep alpha (EF3.mul (getIsOp 12) (EF3.sub (getCol 30) (EF3.mul (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)) (EF3.sq (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))))) (airAccStep alpha (EF3.mul (EF3.mul (getIsOp 11) (getCol 30)) (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4))) (airAccStep alpha (EF3.mul (getIsOp 11) (EF3.add (EF3.scale (getCol 30) 6) (EF3.mul (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2) (ef3SubBase (EF3.sq (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2)) 1)))) (airAccStep alpha (EF3.mul (getIsOp 10) (getCol 28)) accIn))))) := (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccInBd)))))
  have _hu : unpack17 (airAccStep alpha (EF3.mul (EF3.sub EF3.one (EF3.add (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11)) (getIsOp 12))) (getCol 30)) (airAccStep alpha (EF3.mul (getIsOp 12) (EF3.sub (getCol 30) (EF3.mul (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)) (EF3.sq (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))))) (airAccStep alpha (EF3.mul (EF3.mul (getIsOp 11) (getCol 30)) (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4))) (airAccStep alpha (EF3.mul (getIsOp 11) (EF3.add (EF3.scale (getCol 30) 6) (EF3.mul (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2) (ef3SubBase (EF3.sq (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2)) 1)))) (airAccStep alpha (EF3.mul (getIsOp 10) (getCol 28)) accIn))))) = ⟨Int.ofNat _x0 % P, Int.ofNat _x1 % P, Int.ofNat _x2 % P⟩ := by rw [_haccEq]; exact unpack17_of_packed (Nat.lt_trans _hx0 mv3_air_4P2_lt_17) (Nat.lt_trans _hx1 mv3_air_4P2_lt_17) (Nat.lt_trans _hx2 mv3_air_4P2_lt_17)
  have _hresB := airAccStep_bound (c := EF3.mul (EF3.sub EF3.one (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11))) (getCol 31)) halphaC (mv2_ef3_mul_canon (EF3.sub EF3.one (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11))) (getCol 31)) ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _haccEq⟩
  apply rt_invoke cert_mv3_fn18_AIR_MUL_ACC_ISOP11_PICKCOL hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 9 (by decide)) hlk18 decode_mv3FnBody_18 ⟨hcfg, htbl, rfl, rfl, rfl, alpha, (EF3.sub EF3.one (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11))), (getCol 31), _x0, _x1, _x2, isOpB, col, [_, _, _], [_, _, _, _, _, _, _, _, _, _, _], _, halphaC, (mv2_ef3_sub_canon _ _), (hgetColC 31 (by decide)), Nat.lt_trans _hx0 mv3_air_4P2_lt_16, Nat.lt_trans _hx1 mv3_air_4P2_lt_16, Nat.lt_trans _hx2 mv3_air_4P2_lt_16, by rw [hisOpSz]; decide, rfl, rfl, by rw [← _hu]; exact packedBound_fitsNum (by decide) _hresB, by rw [← _haccEq]; try rfl, rfl⟩
  rw [hisOpGet_11, ← _hu]; clear _x0 _x1 _x2 _hx0 _hx1 _hx2 _haccEq _hu
  apply rt_push (.direct 2) (ByteArray.mk #[0xb8, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 10 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 11 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_696]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 12 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 696, _, fitsNum_small 696 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_29]
  apply rt_smallInt 14 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 13 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 14 (by decide)) (fitsNum_small 14 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 15 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 16 (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 17 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, shrQuotB, 0, _, fitsNum_small 0 (by decide), (by rw [encodeEF3_24_size]; decide), rfl, rfl⟩
  rw [hdecShrQuot]
  apply rt_smallInt 6 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 18 (by decide))
  apply rt_invoke cert_mv3_fn39_SUBE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 19 (by decide)) hlk39 decode_mv3FnBody_39 ⟨hcfg, rfl, rfl, rfl, (getCol 29), shrQuotV, _, (hgetColC 29 (by decide)), hshrQuotC, rfl, rfl⟩
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 20 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 21 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (getIsOp 11), (EF3.sub (getCol 29) shrQuotV), _, (hgetIsOpC 11 (by decide)), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
  apply rt_smallInt 11 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 22 (by decide))
  apply mv3_air_rt_accStep hcfg htbl hact hlk77 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 23 (by decide)) halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccInBd))))))
  apply rt_toAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 24 (by decide))
  exact runsTo_refl _

/-! ## Section 7: Loop 5 (`GrpD[0..7]`, ops `665..739`) & Phase 4 (`GrpD[8..10]`, ops `739..831`) -/

set_option maxHeartbeats 800000 in
private theorem fn83_loop5_grpD8 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha : EF3) (halphaC : alpha.canonical) (acc0 : Int)
    (muxSrcB muxDstB isOpB shrQuotB progImmB progCtlB notLastB isLastB isFirstB alphaB stateOut stateIn prog320 dig col next rZc : ByteArray)
    (rest altOut : List ByteArray)
    (hcolSz : col.size = 768) (hnextSz : next.size = 264)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical)
    (hnextC : ∀ i < 11, (decodeEF3_24 (next.extract (24 * i) (24 * (i + 1)))).canonical) :
    let colL := decodeEF3List col 32; let nextL := decodeEF3List next 11
    let isDstL := expandEqBitsEF3 ((colL.drop 20).take 3)
    let isDstB := expandEqBytesSpec ((colL.drop 20).take 3)
    let frame18 := muxSrcB :: muxDstB :: isDstB :: isOpB :: shrQuotB :: progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest
    let csD8 := (List.range 8).map (fun k =>
      let target := EF3.add (ef3Get colL k) (EF3.mul (ef3Get isDstL k) (EF3.sub (ef3Get colL 29) (ef3Get colL k)))
      EF3.sub (ef3Get nextL k) target)
    let accD8 := csD8.foldl (fun a c => airAccStep alpha c a) 0
    RunsTo 2631
      { ops := mv3FnOps_83, ip := 665, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 739, codeSep := cs,
        stack := encodeScriptNum accD8 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  have hlk35 := mv3_lk_small htbl 1 0x01 mv3FnBody_35 (mv3_enc_small 1 (by decide) (by decide)) mv3FnLookup_35
  have hlk38 := mv3_lk_small htbl 2 0x02 mv3FnBody_38 (mv3_enc_small 2 (by decide) (by decide)) mv3FnLookup_38
  have hlk64 := mv3_lk_small htbl 8 0x08 mv3FnBody_64 (mv3_enc_small 8 (by decide) (by decide)) mv3FnLookup_64
  have hlk39 := mv3_lk_small htbl 6 0x06 mv3FnBody_39 (mv3_enc_small 6 (by decide) (by decide)) mv3FnLookup_39
  have hlk77 := mv3_lk_small htbl 11 0x0b mv3FnBody_77 (mv3_enc_small 11 (by decide) (by decide)) mv3FnLookup_77
  let colL := decodeEF3List col 32; let nextL := decodeEF3List next 11
  let isDstL := expandEqBitsEF3 ((colL.drop 20).take 3)
  let isDstB := expandEqBytesSpec ((colL.drop 20).take 3)
  let frame18 := muxSrcB :: muxDstB :: isDstB :: isOpB :: shrQuotB :: progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest
  have hcolLCan : ∀ r ∈ colL, r.canonical := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi32 : i < 32 := by rw [mv2_decodeEF3List_length] at hi; exact hi
    have hg := mv3_air_decodeEF3List_getD col 32 i hi32
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hg
    simp only [Option.getD_some] at hg; rw [hg]; exact hcolC i hi32
  have hdstLen : ((colL.drop 20).take 3).length = 3 := by simp [colL, mv2_decodeEF3List_length]
  have hdstCan : ∀ r ∈ (colL.drop 20).take 3, r.canonical := fun r hr => hcolLCan r (List.mem_of_mem_drop (List.mem_of_mem_take hr))
  have ⟨hisDstSz0, hisDstExt0, hisDstC0, _⟩ := mv3_air_expandEqBytes_props _ (by rw [hdstLen]; decide) (by rw [hdstLen]; decide) hdstCan
  rw [hdstLen] at hisDstSz0 hisDstExt0 hisDstC0
  have hcol192Sz : (col.extract 0 192).size = 24 * 8 := by rw [ba_size_extract col 0 192 (by omega), hcolSz]; decide
  have hnext192Sz : (next.extract 0 192).size = 24 * 8 := by rw [ba_size_extract next 0 192 (by omega), hnextSz]; decide
  have hPre : RunsTo 17
      { ops := mv3FnOps_83, ip := 665, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 682, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := next.extract 0 192 :: col.extract 0 192 :: isDstB :: encodeScriptNum acc0 :: altOut,
        controlStack := .loop 681 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))))))))) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 25 (by decide)) (by decide) (by decide)
    apply rt_smallInt 6 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 26 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 27 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_toAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 28 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 29 (by decide)) (by decide) (by decide)
    rw [mv3_air_enc_19]
    apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 30 (by decide)) (fitsNum_small 19 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 31 (by decide)) (by decide) (by decide)
    rw [mv3_air_enc_192]
    apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 32 (by decide)) (fitsNum_small 192 (by decide)) (by omega)
    apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 33 (by decide))
    apply rt_toAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 34 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 35 (by decide)) (by decide) (by decide)
    rw [mv3_air_enc_20]
    apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 36 (by decide)) (fitsNum_small 20 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 37 (by decide)) (by decide) (by decide)
    rw [mv3_air_enc_192]
    apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 38 (by decide)) (fitsNum_small 192 (by decide)) (by omega)
    apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c16 39 (by decide))
    apply rt_toAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 0 (by decide))
    exact runsTo_begin _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 1 (by decide))
  let resEF := decodeEF3_24 (col.extract 696 720)
  have hresC : resEF.canonical := hcolC 29 (by decide)
  have hLoop : ∀ (k : Nat) (nB cB dB : ByteArray) (acc : Int),
      1 ≤ k → k ≤ 8 → nB.size = 24 * k → cB.size = 24 * k → dB.size = 24 * k →
      PackedBound (4 * PNat ^ 2) acc →
      (∀ i < k, (decodeEF3_24 (nB.extract (24 * i) (24 * (i + 1)))).canonical) →
      (∀ i < k, (decodeEF3_24 (cB.extract (24 * i) (24 * (i + 1)))).canonical) →
      (∀ i < k, (decodeEF3_24 (dB.extract (24 * i) (24 * (i + 1)))).canonical) →
      let csList := (List.range k).map (fun i =>
        let ni := decodeEF3_24 (nB.extract (24 * i) (24 * (i + 1)))
        let ci := decodeEF3_24 (cB.extract (24 * i) (24 * (i + 1)))
        let di := decodeEF3_24 (dB.extract (24 * i) (24 * (i + 1)))
        EF3.sub ni (EF3.add ci (EF3.mul di (EF3.sub resEF ci))))
      RunsTo (326 * k)
        { ops := mv3FnOps_83, ip := 682, codeSep := cs,
          stack := encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
          altStack := nB :: cB :: dB :: encodeScriptNum acc0 :: altOut,
          controlStack := .loop 681 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_83, ip := 733, codeSep := cs,
          stack := encodeScriptNum (csList.foldl (fun a c => airAccStep alpha c a) acc) ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
          altStack := ByteArray.empty :: ByteArray.empty :: ByteArray.empty :: encodeScriptNum acc0 :: altOut,
          controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k; induction k with
    | zero => intro _ _ _ _ h1; omega
    | succ m ih =>
      intro nB cB dB acc _ hm hnSz hcSz hdSz haccB hnC hcC hdC
      have hact1 : executionIsActive (.loop 681 false :: ctrl) = true := by simpa [executionIsActive] using hact
      let nH := nB.extract 0 24; let nR := nB.extract 24 nB.size
      let cH := cB.extract 0 24; let cR := cB.extract 24 cB.size
      let dH := dB.extract 0 24; let dR := dB.extract 24 dB.size
      have hnHSz : nH.size = 24 := by rw [ba_size_extract nB 0 24 (by omega)]; omega
      have hcHSz : cH.size = 24 := by rw [ba_size_extract cB 0 24 (by omega)]; omega
      have hdHSz : dH.size = 24 := by rw [ba_size_extract dB 0 24 (by omega)]; omega
      have hnRSz : nR.size = 24 * m := by rw [ba_size_extract nB 24 nB.size (by omega)]; omega
      have hcRSz : cR.size = 24 * m := by rw [ba_size_extract cB 24 cB.size (by omega)]; omega
      have hdRSz : dR.size = 24 * m := by rw [ba_size_extract dB 24 dB.size (by omega)]; omega
      have hnRDataSz : nR.data.size = 24 * m := hnRSz
      let n0 := decodeEF3_24 nH; let c0 := decodeEF3_24 cH; let d0 := decodeEF3_24 dH
      have hn0C : n0.canonical := hnC 0 (by omega)
      have hc0C : c0.canonical := hcC 0 (by omega)
      have hd0C : d0.canonical := hdC 0 (by omega)
      let term0 := EF3.sub n0 (EF3.add c0 (EF3.mul d0 (EF3.sub resEF c0)))
      let acc' := airAccStep alpha term0 acc
      have hBody : RunsTo 325
          { ops := mv3FnOps_83, ip := 682, codeSep := cs,
            stack := encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
            altStack := nB :: cB :: dB :: encodeScriptNum acc0 :: altOut,
            controlStack := .loop 681 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_83, ip := 732, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) ::
                     encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
            altStack := nR :: cR :: dR :: encodeScriptNum acc0 :: altOut,
            controlStack := .loop 681 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + (0))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
        apply rt_fromAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 2 (by decide))
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 3 (by decide)) (by decide) (by decide)
        rw [mv3_air_enc_24]
        apply rt_split hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 4 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
        apply rt_fromAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 5 (by decide))
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 6 (by decide)) (by decide) (by decide)
        rw [mv3_air_enc_24]
        apply rt_split hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 7 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
        apply rt_fromAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 8 (by decide))
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 9 (by decide)) (by decide) (by decide)
        rw [mv3_air_enc_24]
        apply rt_split hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 10 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
        apply rt_toAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 11 (by decide))
        apply rt_swap hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 12 (by decide))
        apply rt_toAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 13 (by decide))
        apply rt_smallInt 2 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 14 (by decide))
        apply rt_roll hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 15 (by decide)) (fitsNum_small 2 (by decide)) rfl
        apply rt_toAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 16 (by decide))
        apply rt_rot hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 17 (by decide))
        apply rt_smallInt 8 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 18 (by decide))
        apply rt_invoke cert_mv3_fn64_UNPF_FAST hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 19 (by decide)) hlk64 decode_mv3FnBody_64 ⟨hcfg, htbl, rfl, rfl, rfl, nH, _, hnHSz, rfl, rfl⟩
        apply rt_smallInt 4 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 20 (by decide))
        apply rt_pick hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 21 (by decide)) (fitsNum_small 4 (by decide)) rfl
        apply rt_smallInt 8 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 22 (by decide))
        apply rt_invoke cert_mv3_fn64_UNPF_FAST hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 23 (by decide)) hlk64 decode_mv3FnBody_64 ⟨hcfg, htbl, rfl, rfl, rfl, cH, _, hcHSz, rfl, rfl⟩
        apply rt_smallInt 6 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 24 (by decide))
        apply rt_roll hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 25 (by decide)) (fitsNum_small 6 (by decide)) rfl
        apply rt_smallInt 8 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 26 (by decide))
        apply rt_invoke cert_mv3_fn64_UNPF_FAST hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 27 (by decide)) hlk64 decode_mv3FnBody_64 ⟨hcfg, htbl, rfl, rfl, rfl, dH, _, hdHSz, rfl, rfl⟩
        apply rt_push (.direct 1) (ByteArray.mk #[0x1d]) hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 28 (by decide)) (by decide) (by decide)
        rw [mv3_air_enc_29]
        apply rt_pick hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 29 (by decide)) (fitsNum_small 29 (by decide)) rfl
        apply rt_push (.direct 2) (ByteArray.mk #[0xb8, 0x02]) hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 30 (by decide)) (by decide) (by decide)
        rw [mv3_air_enc_696]
        apply rt_push .op0 ByteArray.empty hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 31 (by decide)) (by decide) (by decide)
        apply rt_invoke cert_mv3_fn65_GET_EF hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 32 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 696, _, fitsNum_small 696 (by decide), by omega, rfl, rfl⟩
        apply rt_smallInt 12 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 33 (by decide))
        apply rt_roll hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 34 (by decide)) (fitsNum_small 12 (by decide)) rfl
        apply rt_smallInt 8 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 35 (by decide))
        apply rt_invoke cert_mv3_fn64_UNPF_FAST hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 36 (by decide)) hlk64 decode_mv3FnBody_64 ⟨hcfg, htbl, rfl, rfl, rfl, cH, _, hcHSz, rfl, rfl⟩
        apply rt_smallInt 6 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 37 (by decide))
        apply rt_invoke cert_mv3_fn39_SUBE hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 38 (by decide)) hlk39 decode_mv3FnBody_39 ⟨hcfg, rfl, rfl, rfl, resEF, c0, _, hresC, hc0C, rfl, rfl⟩
        apply rt_smallInt 1 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c17 39 (by decide))
        apply rt_invoke cert_mv3_fn35_MULE hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 0 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, d0, _, _, hd0C, mv2_ef3_sub_canon _ _, rfl, rfl⟩
        apply rt_smallInt 2 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 1 (by decide))
        apply rt_invoke cert_mv3_fn38_ADDE hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 2 (by decide)) hlk38 decode_mv3FnBody_38 ⟨hcfg, rfl, rfl, rfl, c0, _, _, hc0C, mv2_ef3_mul_canon _ _, rfl, rfl⟩
        apply rt_smallInt 6 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 3 (by decide))
        apply rt_invoke cert_mv3_fn39_SUBE hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 4 (by decide)) hlk39 decode_mv3FnBody_39 ⟨hcfg, rfl, rfl, rfl, n0, _, _, hn0C, mv2_ef3_add_canon _ _, rfl, rfl⟩
        apply rt_smallInt 11 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 5 (by decide))
        apply mv3_air_rt_accStep hcfg htbl hact1 hlk77 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 6 (by decide)) halphaC (mv2_ef3_sub_canon _ _) haccB
        apply rt_fromAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 7 (by decide))
        apply rt_size hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 8 (by decide))
        rw [hnRDataSz]
        apply rt_not hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 9 (by decide)) (fitsNum_small (24 * m) (by omega))
        apply rt_swap hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 10 (by decide))
        apply rt_toAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 11 (by decide))
        exact runsTo_refl _
      cases m with
      | zero =>
        have hnE : nR = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · exact hnRSz
          · intro _ h; change _ < nR.size at h; omega
        have hcE : cR = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · exact hcRSz
          · intro _ h; change _ < cR.size at h; omega
        have hdE : dR = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · exact hdRSz
          · intro _ h; change _ < dR.size at h; omega
        rw [hnE, hcE, hdE] at hBody
        have hExit := runsTo_until_exit
          { ops := mv3FnOps_83, ip := 732, codeSep := cs,
            stack := encodeScriptNum 1 :: encodeScriptNum acc' ::
                     encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
            altStack := ByteArray.empty :: ByteArray.empty :: ByteArray.empty :: encodeScriptNum acc0 :: altOut,
            controlStack := .loop 681 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          681 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 12 (by decide)) rfl rfl mv2_toBool_one
        exact rt_cast_cost (by decide) (runsTo_trans hBody hExit)
      | succ m' =>
        have hcond : (Int.ofNat (24 * (m' + 1)) == 0) = false := by simp [BEq.beq]; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBody
        have hCont := runsTo_until_continue
          { ops := mv3FnOps_83, ip := 732, codeSep := cs,
            stack := encodeScriptNum 0 :: encodeScriptNum acc' ::
                     encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
            altStack := nR :: cR :: dR :: encodeScriptNum acc0 :: altOut,
            controlStack := .loop 681 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          681 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 12 (by decide)) rfl rfl mv2_toBool_zero
        have hext : ∀ (b : ByteArray), b.size = 24 * (m' + 2) → ∀ i < m' + 1,
            (b.extract 24 b.size).extract (24 * i) (24 * (i + 1)) = b.extract (24 * (i + 1)) (24 * (i + 1 + 1)) := fun b hbsz i hi => by
          have h := ba_extract_extract b 24 b.size (24 * i) 24 (by omega) (by omega)
          rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
              show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at h; exact h
        have hRec := ih nR cR dR acc' (by omega) (by omega) hnRSz hcRSz hdRSz
          (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) haccB)
          (fun i hi => by rw [hext nB hnSz i hi]; exact hnC (i + 1) (by omega))
          (fun i hi => by rw [hext cB hcSz i hi]; exact hcC (i + 1) (by omega))
          (fun i hi => by rw [hext dB hdSz i hi]; exact hdC (i + 1) (by omega))
        have hrange := mv3_air_range_succ_cons (m' + 1)
        have hmapEq : (List.range (m' + 2)).map (fun i =>
              let ni := decodeEF3_24 (nB.extract (24 * i) (24 * (i + 1)))
              let ci := decodeEF3_24 (cB.extract (24 * i) (24 * (i + 1)))
              let di := decodeEF3_24 (dB.extract (24 * i) (24 * (i + 1)))
              EF3.sub ni (EF3.add ci (EF3.mul di (EF3.sub resEF ci)))) =
            term0 :: (List.range (m' + 1)).map (fun i =>
              let ni := decodeEF3_24 (nR.extract (24 * i) (24 * (i + 1)))
              let ci := decodeEF3_24 (cR.extract (24 * i) (24 * (i + 1)))
              let di := decodeEF3_24 (dR.extract (24 * i) (24 * (i + 1)))
              EF3.sub ni (EF3.add ci (EF3.mul di (EF3.sub resEF ci)))) := by
          rw [hrange, List.map_cons, List.map_map]; simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
          apply congrArg (term0 :: ·)
          apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi; dsimp only [Function.comp]
          rw [hext nB hnSz i hi, hext cB hcSz i hi, hext dB hdSz i hi]
        dsimp only; rw [hmapEq, List.foldl_cons]
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)
  have hsub0 : ∀ (b : ByteArray), 192 ≤ b.size → ∀ i < 8, (b.extract 0 192).extract (24 * i) (24 * (i + 1)) = b.extract (24 * i) (24 * (i + 1)) := fun b hbsz i hi => by
    have h := ba_extract_extract b 0 192 (24 * i) 24 (by decide) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 0 + 24 * i = 24 * i by omega] at h; exact h
  have hMain := hLoop 8 (next.extract 0 192) (col.extract 0 192) isDstB 0 (by decide) (by decide) hnext192Sz hcol192Sz hisDstSz0
    mv3_air_packedBound_zero (fun i hi => by rw [hsub0 next (by omega) i hi]; exact hnextC i (by omega))
    (fun i hi => by rw [hsub0 col (by omega) i hi]; exact hcolC i (by omega)) hisDstC0
  have hresEq : resEF = ef3Get colL 29 := by dsimp only [resEF, ef3Get, colL]; rw [mv3_air_decodeEF3List_getD col 32 29 (by decide)]
  have hcsEq : (List.range 8).map (fun i =>
        let ni := decodeEF3_24 ((next.extract 0 192).extract (24 * i) (24 * (i + 1)))
        let ci := decodeEF3_24 ((col.extract 0 192).extract (24 * i) (24 * (i + 1)))
        let di := decodeEF3_24 (isDstB.extract (24 * i) (24 * (i + 1)))
        EF3.sub ni (EF3.add ci (EF3.mul di (EF3.sub resEF ci)))) =
      (List.range 8).map (fun k =>
        let target := EF3.add (ef3Get colL k) (EF3.mul (ef3Get isDstL k) (EF3.sub (ef3Get colL 29) (ef3Get colL k)))
        EF3.sub (ef3Get nextL k) target) := by
    apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi
    rw [hsub0 next (by omega) i hi, hsub0 col (by omega) i hi, hisDstExt0 i hi, hresEq]
    dsimp only [ef3Get, colL, nextL, isDstL]
    rw [mv3_air_decodeEF3List_getD next 11 i (by omega), mv3_air_decodeEF3List_getD col 32 i (by omega)]
  rw [hcsEq] at hMain
  have hPost : RunsTo 6
      { ops := mv3FnOps_83, ip := 733, codeSep := cs,
        stack := encodeScriptNum (((List.range 8).map (fun k =>
          let target := EF3.add (ef3Get colL k) (EF3.mul (ef3Get isDstL k) (EF3.sub (ef3Get colL 29) (ef3Get colL k)))
          EF3.sub (ef3Get nextL k) target)).foldl (fun a c => airAccStep alpha c a) 0) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := ByteArray.empty :: ByteArray.empty :: ByteArray.empty :: encodeScriptNum acc0 :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 739, codeSep := cs,
        stack := encodeScriptNum (((List.range 8).map (fun k =>
          let target := EF3.add (ef3Get colL k) (EF3.mul (ef3Get isDstL k) (EF3.sub (ef3Get colL 29) (ef3Get colL k)))
          EF3.sub (ef3Get nextL k) target)).foldl (fun a c => airAccStep alpha c a) 0) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
    apply rt_fromAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 13 (by decide)); apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 14 (by decide))
    apply rt_fromAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 15 (by decide)); apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 16 (by decide))
    apply rt_fromAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 17 (by decide)); apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 18 (by decide))
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre hMain) hPost)

set_option maxHeartbeats 800000 in


set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem fn83_phase4_blkD (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha : EF3) (halphaC : alpha.canonical) (acc0 accD8 : Int) (haccD8Bd : PackedBound (4 * PNat ^ 2) accD8)
    (muxSrcB muxDstB isDstB shrQuotB progImmB progCtlB notLastB isLastB isFirstB alphaB stateOut stateIn prog320 dig col next rZc : ByteArray)
    (rest altOut : List ByteArray)
    (hcolSz : col.size = 768) (hnextSz : next.size = 264)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical)
    (hnextC : ∀ i < 11, (decodeEF3_24 (next.extract (24 * i) (24 * (i + 1)))).canonical) :
    let colL := decodeEF3List col 32
    let nextL := decodeEF3List next 11
    let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
    let frame18 := muxSrcB :: muxDstB :: isDstB :: isOpB :: shrQuotB :: progImmB :: progCtlB ::
                   notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest
    let getCol i := colL.getD i EF3.zero
    let getNext i := nextL.getD i EF3.zero
    let getIsOp i := (expandEqBitsEF3 ((colL.drop 16).take 4)).getD i EF3.zero
    let csD3 : List EF3 := [(EF3.sub (getNext 8) (EF3.add (EF3.sub (ef3AddBase (getCol 8) 1) (getIsOp 0)) (EF3.mul (EF3.mul (getIsOp 8) (EF3.sub EF3.one (getCol 31))) (EF3.sub (getCol 26) (ef3AddBase (getCol 8) 1))))), (EF3.sub (getNext 9) (ef3AddBase (getCol 9) 1)), (EF3.sub (getNext 10) (getIsOp 0))]
    RunsTo 843
      { ops := mv3FnOps_83, ip := 739, codeSep := cs,
        stack := encodeScriptNum accD8 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 831, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := encodeScriptNum (csD3.foldl (fun a c => airAccStep alpha c a) accD8) :: encodeScriptNum acc0 :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  have hlk35 := mv3_lk_small htbl 1 0x01 mv3FnBody_35 (mv3_enc_small 1 (by decide) (by decide)) mv3FnLookup_35
  have hlk38 := mv3_lk_small htbl 2 0x02 mv3FnBody_38 (mv3_enc_small 2 (by decide) (by decide)) mv3FnLookup_38
  have hlk39 := mv3_lk_small htbl 6 0x06 mv3FnBody_39 (mv3_enc_small 6 (by decide) (by decide)) mv3FnLookup_39
  have hlk66 := mv3_lk_small htbl 15 0x0f mv3FnBody_66 (mv3_enc_small 15 (by decide) (by decide)) mv3FnLookup_66
  have hlk77 := mv3_lk_small htbl 11 0x0b mv3FnBody_77 (mv3_enc_small 11 (by decide) (by decide)) mv3FnLookup_77
  have hlk24 := mv3FnLookup_of_hasTable htbl mv3FnLookup_24
  let colL := decodeEF3List col 32; let nextL := decodeEF3List next 11
  let getCol i := colL.getD i EF3.zero; let getNext i := nextL.getD i EF3.zero
  let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
  let getIsOp i := (expandEqBitsEF3 ((colL.drop 16).take 4)).getD i EF3.zero
  have hgetColC : ∀ i < 32, (getCol i).canonical := fun i hi => by
    dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 i hi]; exact hcolC i hi
  have hgetNextC : ∀ i < 11, (getNext i).canonical := fun i hi => by
    dsimp only [getNext, nextL]; rw [mv3_air_decodeEF3List_getD next 11 i hi]; exact hnextC i hi
  have hcolLCan : ∀ r ∈ colL, r.canonical := fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi32 : i < 32 := by rw [mv2_decodeEF3List_length] at hi; exact hi
    have hg := mv3_air_decodeEF3List_getD col 32 i hi32
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hg
    simp only [Option.getD_some] at hg; rw [hg]; exact hcolC i hi32
  have hopLen : ((colL.drop 16).take 4).length = 4 := by simp [colL, mv2_decodeEF3List_length]
  have hopCan : ∀ r ∈ (colL.drop 16).take 4, r.canonical := fun r hr => hcolLCan r (List.mem_of_mem_drop (List.mem_of_mem_take hr))
  have ⟨hisOpSz0, _, hisOpC0, hisOpDec0⟩ := mv3_air_expandEqBytes_props _ (by rw [hopLen]; decide) (by rw [hopLen]; decide) hopCan
  rw [hopLen] at hisOpSz0 hisOpC0 hisOpDec0
  have hisOpSz : isOpB.size = 384 := hisOpSz0
  have hisOpDec : decodeEF3List isOpB 16 = expandEqBitsEF3 ((colL.drop 16).take 4) := hisOpDec0
  have hgetIsOpC : ∀ i < 16, (getIsOp i).canonical := fun i hi => by
    dsimp only [getIsOp]; rw [← hisOpDec, mv3_air_decodeEF3List_getD isOpB 16 i hi]; exact hisOpC0 i hi
  have hcolGet_8 : decodeEF3_24 (col.extract 192 (192 + 24)) = getCol 8 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 8 (by decide)]
  have hcolGet_9 : decodeEF3_24 (col.extract 216 (216 + 24)) = getCol 9 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 9 (by decide)]
  have hcolGet_26 : decodeEF3_24 (col.extract 624 (624 + 24)) = getCol 26 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 26 (by decide)]
  have hcolGet_31 : decodeEF3_24 (col.extract 744 (744 + 24)) = getCol 31 := by dsimp only [getCol, colL]; rw [mv3_air_decodeEF3List_getD col 32 31 (by decide)]
  have hisOpGet_0 : decodeEF3_24 (isOpB.extract 0 (0 + 24)) = getIsOp 0 := by dsimp only [getIsOp, isOpB, colL]; rw [← hisOpDec, mv3_air_decodeEF3List_getD _ 16 0 (by decide)]
  have hisOpGet_8 : decodeEF3_24 (isOpB.extract 192 (192 + 24)) = getIsOp 8 := by dsimp only [getIsOp, isOpB, colL]; rw [← hisOpDec, mv3_air_decodeEF3List_getD _ 16 8 (by decide)]
  have hnextGet_8 : decodeEF3_24 (next.extract 192 (192 + 24)) = getNext 8 := by dsimp only [getNext, nextL]; rw [mv3_air_decodeEF3List_getD next 11 8 (by decide)]
  have hnextGet_9 : decodeEF3_24 (next.extract 216 (216 + 24)) = getNext 9 := by dsimp only [getNext, nextL]; rw [mv3_air_decodeEF3List_getD next 11 9 (by decide)]
  have hnextGet_10 : decodeEF3_24 (next.extract 240 (240 + 24)) = getNext 10 := by dsimp only [getNext, nextL]; rw [mv3_air_decodeEF3List_getD next 11 10 (by decide)]
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (9 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 24 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (9 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (9 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 19 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_20]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 20 (by decide)) (fitsNum_small 20 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 21 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 22 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_192]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 23 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, next, 192, _, fitsNum_small 192 (by decide), (by rw [hnextSz]; decide), rfl, rfl⟩
  rw [hnextGet_8]
  apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 24 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_22]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 25 (by decide)) (fitsNum_small 22 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 26 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 27 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_192]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 28 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 192, _, fitsNum_small 192 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_8]
  apply mv3_air_inline_add1 hcfg hact hlk24 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 29 (by decide)) (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 30 (by decide)) (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 31 (by decide)) (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 32 (by decide)) (hgetColC 8 (by decide))
  apply rt_smallInt 13 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 33 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 34 (by decide)) (fitsNum_small 13 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 35 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 36 (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 37 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 0, _, fitsNum_small 0 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
  rw [hisOpGet_0]
  apply rt_smallInt 6 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 38 (by decide))
  apply rt_invoke cert_mv3_fn39_SUBE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c18 39 (by decide)) hlk39 decode_mv3FnBody_39 ⟨hcfg, rfl, rfl, rfl, (ef3AddBase (getCol 8) 1), (getIsOp 0), _, (mv3_air_ef3AddBase_canon _ _), (hgetIsOpC 0 (by decide)), rfl, rfl⟩
  apply rt_smallInt 13 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 0 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 1 (by decide)) (fitsNum_small 13 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 2 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 3 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_192]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 4 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 192, _, fitsNum_small 192 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
  rw [hisOpGet_8]
  apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 5 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_28]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 6 (by decide)) (fitsNum_small 28 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xe8, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 7 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 8 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_744]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 9 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 744, _, fitsNum_small 744 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_31]
  apply rt_smallInt 15 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 10 (by decide))
  apply rt_invoke cert_mv3_fn66_ONE_M hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 11 (by decide)) hlk66 decode_mv3FnBody_66 ⟨hcfg, htbl, rfl, rfl, rfl, (getCol 31), _, (hgetColC 31 (by decide)), rfl, rfl⟩
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 12 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 13 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (getIsOp 8), (EF3.sub EF3.one (getCol 31)), _, (hgetIsOpC 8 (by decide)), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 14 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_28]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 15 (by decide)) (fitsNum_small 28 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x70, 0x02]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 16 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 17 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_624]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 18 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 624, _, fitsNum_small 624 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_26]
  apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 19 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_31]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 20 (by decide)) (fitsNum_small 31 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 21 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 22 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_192]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 23 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 192, _, fitsNum_small 192 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_8]
  apply mv3_air_inline_add1 hcfg hact hlk24 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 24 (by decide)) (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 25 (by decide)) (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 26 (by decide)) (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 27 (by decide)) (hgetColC 8 (by decide))
  apply rt_smallInt 6 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 28 (by decide))
  apply rt_invoke cert_mv3_fn39_SUBE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 29 (by decide)) hlk39 decode_mv3FnBody_39 ⟨hcfg, rfl, rfl, rfl, (getCol 26), (ef3AddBase (getCol 8) 1), _, (hgetColC 26 (by decide)), (mv3_air_ef3AddBase_canon _ _), rfl, rfl⟩
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 30 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 31 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (getIsOp 8) (EF3.sub EF3.one (getCol 31))), (EF3.sub (getCol 26) (ef3AddBase (getCol 8) 1)), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
  apply rt_smallInt 2 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 32 (by decide))
  apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 33 (by decide)) hlk38 decode_mv3FnBody_38 ⟨hcfg, rfl, rfl, rfl, (EF3.sub (ef3AddBase (getCol 8) 1) (getIsOp 0)), (EF3.mul (EF3.mul (getIsOp 8) (EF3.sub EF3.one (getCol 31))) (EF3.sub (getCol 26) (ef3AddBase (getCol 8) 1))), _, (mv2_ef3_sub_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
  apply rt_smallInt 6 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 34 (by decide))
  apply rt_invoke cert_mv3_fn39_SUBE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 35 (by decide)) hlk39 decode_mv3FnBody_39 ⟨hcfg, rfl, rfl, rfl, (getNext 8), (EF3.add (EF3.sub (ef3AddBase (getCol 8) 1) (getIsOp 0)) (EF3.mul (EF3.mul (getIsOp 8) (EF3.sub EF3.one (getCol 31))) (EF3.sub (getCol 26) (ef3AddBase (getCol 8) 1)))), _, (hgetNextC 8 (by decide)), (mv2_ef3_add_canon _ _), rfl, rfl⟩
  apply rt_smallInt 11 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 36 (by decide))
  apply mv3_air_rt_accStep hcfg htbl hact hlk77 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 37 (by decide)) halphaC (mv2_ef3_sub_canon _ _) haccD8Bd
  apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 38 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_20]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c19 39 (by decide)) (fitsNum_small 20 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xd8, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 0 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 1 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_216]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 2 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, next, 216, _, fitsNum_small 216 (by decide), (by rw [hnextSz]; decide), rfl, rfl⟩
  rw [hnextGet_9]
  apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 3 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_22]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 4 (by decide)) (fitsNum_small 22 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xd8, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 5 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 6 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_216]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 7 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, col, 216, _, fitsNum_small 216 (by decide), (by rw [hcolSz]; decide), rfl, rfl⟩
  rw [hcolGet_9]
  apply mv3_air_inline_add1 hcfg hact hlk24 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 8 (by decide)) (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 9 (by decide)) (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 10 (by decide)) (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 11 (by decide)) (hgetColC 9 (by decide))
  apply rt_smallInt 6 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 12 (by decide))
  apply rt_invoke cert_mv3_fn39_SUBE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 13 (by decide)) hlk39 decode_mv3FnBody_39 ⟨hcfg, rfl, rfl, rfl, (getNext 9), (ef3AddBase (getCol 9) 1), _, (hgetNextC 9 (by decide)), (mv3_air_ef3AddBase_canon _ _), rfl, rfl⟩
  apply rt_smallInt 11 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 14 (by decide))
  apply mv3_air_rt_accStep hcfg htbl hact hlk77 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 15 (by decide)) halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) haccD8Bd)
  apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 16 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_20]
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 17 (by decide)) (fitsNum_small 20 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 18 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 19 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_240]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 20 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, next, 240, _, fitsNum_small 240 (by decide), (by rw [hnextSz]; decide), rfl, rfl⟩
  rw [hnextGet_10]
  apply rt_smallInt 10 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 21 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 22 (by decide)) (fitsNum_small 10 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 23 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 24 (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 25 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 0, _, fitsNum_small 0 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
  rw [hisOpGet_0]
  apply rt_smallInt 6 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 26 (by decide))
  apply rt_invoke cert_mv3_fn39_SUBE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 27 (by decide)) hlk39 decode_mv3FnBody_39 ⟨hcfg, rfl, rfl, rfl, (getNext 10), (getIsOp 0), _, (hgetNextC 10 (by decide)), (hgetIsOpC 0 (by decide)), rfl, rfl⟩
  apply rt_smallInt 11 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 28 (by decide))
  apply mv3_air_rt_accStep hcfg htbl hact hlk77 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 29 (by decide)) halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) haccD8Bd))
  apply rt_toAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 30 (by decide))
  exact runsTo_refl _

/-! ## Section 8: Phase 5 (`GrpE1`, ops `831..863`) & Phase 6 (`GrpE2` + Horner Combine, ops `863..985`) -/

set_option maxHeartbeats 800000 in
private theorem fn83_phase5_blkE (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha : EF3) (halphaC : alpha.canonical) (acc0 accD : Int)
    (muxSrcB muxDstB isDstB isOpB shrQuotB progImmB progCtlB notLastB isLastB isFirstB alphaB stateOut stateIn prog320 dig col next rZc : ByteArray)
    (rest altOut : List ByteArray)
    (hcolSz : col.size = 768) (hstateInSz : stateIn.size = 32)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical)
    (hstateInC : ∀ i < 4, FpCanon (Int.ofNat (decodeNatLE (stateIn.extract (8 * i) (8 * (i + 1))).data.toList))) :
    let frame18 := muxSrcB :: muxDstB :: isDstB :: isOpB :: shrQuotB :: progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest
    let accE0 := airStateLoopSpec alpha 4 (col.extract 0 96) stateIn 0
    let colL := decodeEF3List col 32
    let csE7 := (List.range 7).map (fun i => ef3Get colL (4 + i))
    let accE := csE7.foldl (fun a c => airAccStep alpha c a) accE0
    RunsTo 1084
      { ops := mv3FnOps_83, ip := 831, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := encodeScriptNum accD :: encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 863, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := encodeScriptNum accE :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk64 := mv3_lk_small htbl 8 0x08 mv3FnBody_64 (mv3_enc_small 8 (by decide) (by decide)) mv3FnLookup_64
  have hlk77 := mv3_lk_small htbl 11 0x0b mv3FnBody_77 (mv3_enc_small 11 (by decide) (by decide)) mv3FnLookup_77
  have hlk29 := mv3FnLookup_of_hasTable htbl mv3FnLookup_29
  let frame18 := muxSrcB :: muxDstB :: isDstB :: isOpB :: shrQuotB :: progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest
  let accE0 := airStateLoopSpec alpha 4 (col.extract 0 96) stateIn 0
  have hcol0_4C : ∀ i < 4, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => hcolC i (by omega)
  have hcol96Sz : (col.extract 0 96).size = 96 := by rw [ba_size_extract col 0 96 (by omega), hcolSz]; decide
  have hcol96C : ∀ i < 4, (decodeEF3_24 ((col.extract 0 96).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    have h := ba_extract_extract col 0 96 (24 * i) 24 (by decide) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 0 + 24 * i = 24 * i by omega] at h; rw [h]; exact hcolC i (by omega)
  have haccE0Bd : PackedBound (4 * PNat ^ 2) accE0 :=
    mv3_airStateLoopSpec_bound halphaC hcol96Sz hstateInSz hcol96C hstateInC mv3_air_packedBound_zero
  have hP5pre : RunsTo 497
      { ops := mv3FnOps_83, ip := 831, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := encodeScriptNum accD :: encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 836, codeSep := cs,
        stack := encodeScriptNum accE0 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := encodeScriptNum accD :: encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 492 + (1 + (0)))))) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 31 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_smallInt 16 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 32 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x43]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 33 (by decide)) (by decide) (by decide)
    apply mv3_air_rt_fn29 hcfg htbl hact hlk29 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 34 (by decide)) halphaC mv3_air_packedBound_zero (fitsNum_small 16 (by decide)) hstateInSz (by omega) rfl hcol0_4C hstateInC
    apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 35 (by decide))
    exact runsTo_refl _
  let slice := col.extract 96 264
  have hcol96TailSz : (col.extract 96 768).size = 672 := by rw [ba_size_extract col 96 768 (by omega), hcolSz]; decide
  have hsliceEq : (col.extract 96 768).extract 0 168 = slice := by
    have h := ba_extract_extract col 96 768 0 168 (by decide) (by omega); simpa using h
  have hsliceSz : slice.size = 24 * 7 := by rw [ba_size_extract col 96 264 (by omega), hcolSz]; decide
  have hsliceExt : ∀ i < 7, slice.extract (24 * i) (24 * (i + 1)) = col.extract (24 * (4 + i)) (24 * (4 + i + 1)) := fun i hi => by
    have h := ba_extract_extract col 96 264 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 96 + 24 * i = 24 * (4 + i) by omega,
        show 24 * (4 + i) + 24 = 24 * (4 + i + 1) by omega] at h; exact h
  have hPre6 : RunsTo 10
      { ops := mv3FnOps_83, ip := 836, codeSep := cs,
        stack := encodeScriptNum accE0 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := encodeScriptNum accD :: encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 846, codeSep := cs,
        stack := encodeScriptNum accE0 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := slice :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut, controlStack := .loop 845 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 36 (by decide)) (by decide) (by decide)
    rw [mv3_air_enc_19]
    apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 37 (by decide)) (fitsNum_small 19 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 38 (by decide)) (by decide) (by decide)
    rw [mv3_air_enc_96]
    apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c20 39 (by decide)) (fitsNum_small 96 (by decide)) (by omega)
    rw [hcolSz]
    apply rt_nip hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 0 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0xa8, 0x00]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 1 (by decide)) (by decide) (by decide)
    rw [mv3_air_enc_168]
    apply rt_split hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 2 (by decide)) (fitsNum_small 168 (by decide)) (by rw [hcol96TailSz]; decide)
    rw [hsliceEq]
    apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 3 (by decide))
    apply rt_toAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 4 (by decide))
    exact runsTo_begin _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 5 (by decide))
  have hLoop6 : ∀ (k : Nat) (buf : ByteArray) (acc : Int),
      1 ≤ k → k ≤ 7 → buf.size = 24 * k → PackedBound (4 * PNat ^ 2) acc →
      (∀ i < k, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) →
      let csList := (List.range k).map (fun i => decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1))))
      RunsTo (82 * k)
        { ops := mv3FnOps_83, ip := 846, codeSep := cs,
          stack := encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
          altStack := buf :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
          controlStack := .loop 845 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_83, ip := 860, codeSep := cs,
          stack := encodeScriptNum (csList.foldl (fun a c => airAccStep alpha c a) acc) ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
          altStack := ByteArray.empty :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
          controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k; induction k with
    | zero => intro _ _ h1; omega
    | succ m ih =>
      intro buf acc _ hm hbufSz haccB hbufC
      have hact1 : executionIsActive (.loop 845 false :: ctrl) = true := by simpa [executionIsActive] using hact
      let head := buf.extract 0 24; let rem := buf.extract 24 buf.size
      have hheadSz : head.size = 24 := by rw [ba_size_extract buf 0 24 (by omega)]; omega
      have hremSz : rem.size = 24 * m := by rw [ba_size_extract buf 24 buf.size (by omega)]; omega
      have hremDataSz : rem.data.size = 24 * m := hremSz
      have hheadC : (decodeEF3_24 head).canonical := hbufC 0 (by omega)
      let acc' := airAccStep alpha (decodeEF3_24 head) acc
      have hBody : RunsTo 81
          { ops := mv3FnOps_83, ip := 846, codeSep := cs,
            stack := encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
            altStack := buf :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
            controlStack := .loop 845 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_83, ip := 859, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) ::
                     encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
            altStack := rem :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
            controlStack := .loop 845 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
        apply rt_fromAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 6 (by decide))
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 7 (by decide)) (by decide) (by decide)
        rw [mv3_air_enc_24]
        apply rt_split hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 8 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
        apply rt_toAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 9 (by decide))
        apply rt_smallInt 8 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 10 (by decide))
        apply rt_invoke cert_mv3_fn64_UNPF_FAST hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 11 (by decide)) hlk64 decode_mv3FnBody_64 ⟨hcfg, htbl, rfl, rfl, rfl, head, _, hheadSz, rfl, rfl⟩
        apply rt_smallInt 11 hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 12 (by decide))
        apply mv3_air_rt_accStep hcfg htbl hact1 hlk77 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 13 (by decide)) halphaC hheadC haccB
        apply rt_fromAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 14 (by decide))
        apply rt_size hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 15 (by decide))
        rw [hremDataSz]
        apply rt_not hcfg hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 16 (by decide)) (fitsNum_small (24 * m) (by omega))
        apply rt_swap hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 17 (by decide))
        apply rt_toAlt hact1 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 18 (by decide))
        exact runsTo_refl _
      cases m with
      | zero =>
        have hremEmpty : rem = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · exact hremSz
          · intro _ h; change _ < rem.size at h; omega
        rw [hremEmpty] at hBody
        have hExit := runsTo_until_exit
          { ops := mv3FnOps_83, ip := 859, codeSep := cs,
            stack := encodeScriptNum 1 :: encodeScriptNum acc' ::
                     encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
            altStack := ByteArray.empty :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
            controlStack := .loop 845 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          845 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 19 (by decide)) rfl rfl mv2_toBool_one
        exact rt_cast_cost (by decide) (runsTo_trans hBody hExit)
      | succ m' =>
        have hcond : (Int.ofNat (24 * (m' + 1)) == 0) = false := by simp [BEq.beq]; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBody
        have hCont := runsTo_until_continue
          { ops := mv3FnOps_83, ip := 859, codeSep := cs,
            stack := encodeScriptNum 0 :: encodeScriptNum acc' ::
                     encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
            altStack := rem :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
            controlStack := .loop 845 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          845 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 19 (by decide)) rfl rfl mv2_toBool_zero
        have hremExt : ∀ i < m' + 1, rem.extract (24 * i) (24 * (i + 1)) = buf.extract (24 * (i + 1)) (24 * (i + 1 + 1)) := fun i hi => by
          have h := ba_extract_extract buf 24 buf.size (24 * i) 24 (by omega) (by omega)
          rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
              show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at h; exact h
        have hRec := ih rem acc' (by omega) (by omega) hremSz (airAccStep_bound halphaC hheadC haccB)
          (fun i hi => by rw [hremExt i hi]; exact hbufC (i + 1) (by omega))
        have hrange := mv3_air_range_succ_cons (m' + 1)
        have hmapEq : (List.range (m' + 2)).map (fun i => decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))) =
            decodeEF3_24 head :: (List.range (m' + 1)).map (fun i => decodeEF3_24 (rem.extract (24 * i) (24 * (i + 1)))) := by
          rw [hrange, List.map_cons, List.map_map]; simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
          apply congrArg (decodeEF3_24 head :: ·)
          apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi; dsimp only [Function.comp]; rw [hremExt i hi]
        dsimp only; rw [hmapEq, List.foldl_cons]
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)
  have hMain6 := hLoop6 7 slice accE0 (by decide) (by decide) hsliceSz haccE0Bd (fun i hi => by rw [hsliceExt i hi]; exact hcolC (4 + i) (by omega))
  have hcs6Eq : (List.range 7).map (fun i => decodeEF3_24 (slice.extract (24 * i) (24 * (i + 1)))) =
      (List.range 7).map (fun i => ef3Get (decodeEF3List col 32) (4 + i)) := by
    apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi
    dsimp only [ef3Get]; rw [hsliceExt i hi, mv3_air_decodeEF3List_getD col 32 (4 + i) (by omega)]
  rw [hcs6Eq] at hMain6
  have hPost6 : RunsTo 3
      { ops := mv3FnOps_83, ip := 860, codeSep := cs,
        stack := encodeScriptNum (((List.range 7).map (fun i => ef3Get (decodeEF3List col 32) (4 + i))).foldl (fun a c => airAccStep alpha c a) accE0) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := ByteArray.empty :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := 863, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := encodeScriptNum (((List.range 7).map (fun i => ef3Get (decodeEF3List col 32) (4 + i))).foldl (fun a c => airAccStep alpha c a) accE0) ::
                    encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_fromAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 20 (by decide)); apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 21 (by decide))
    apply rt_toAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 22 (by decide)); exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans hP5pre hPre6) hMain6) hPost6)



set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem fn83_phase6_combine (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha notLast isLast isFirst : EF3)
    (halphaC : alpha.canonical) (hnotLastC : notLast.canonical) (hisLastC : isLast.canonical) (hisFirstC : isFirst.canonical)
    (acc0 accD accE : Int)
    (hacc0Bd : PackedBound (4 * PNat ^ 2) acc0) (haccDBd : PackedBound (4 * PNat ^ 2) accD) (haccEBd : PackedBound (4 * PNat ^ 2) accE)
    (muxSrcB muxDstB isDstB shrQuotB progImmB progCtlB stateOut stateIn prog320 dig col next rZc : ByteArray)
    (rest altOut : List ByteArray)
    (hcolSz : col.size = 768) (hstateOutSz : stateOut.size = 32)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical)
    (hstateOutC : ∀ i < 4, FpCanon (Int.ofNat (decodeNatLE (stateOut.extract (8 * i) (8 * (i + 1))).data.toList))) :
    let colL := decodeEF3List col 32
    let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
    let frame18 := muxSrcB :: muxDstB :: isDstB :: isOpB :: shrQuotB :: progImmB :: progCtlB ::
                   encodeEF3_24 notLast :: encodeEF3_24 isLast :: encodeEF3_24 isFirst :: encodeEF3_24 alpha ::
                   stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest
    let getIsOp i := (expandEqBitsEF3 ((colL.drop 16).take 4)).getD i EF3.zero
    let accF0 := airStateLoopSpec alpha 4 (col.extract 0 96) stateOut 0
    let res := (EF3.add (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (unpack17 acc0) (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha)) (EF3.mul (unpack17 accD) notLast)) (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha)) (EF3.mul (unpack17 accE) isFirst)) (EF3.mul (EF3.sq (EF3.sq alpha)) alpha)) (EF3.mul (unpack17 (airAccStep alpha (EF3.sub EF3.one (getIsOp 0)) accF0)) isLast))
    RunsTo 1710
      { ops := mv3FnOps_83, ip := 863, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame18,
        altStack := encodeScriptNum accE :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_83, ip := mv3FnOps_83.size, codeSep := cs,
        stack := encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  have hlk35 := mv3_lk_small htbl 1 0x01 mv3FnBody_35 (mv3_enc_small 1 (by decide) (by decide)) mv3FnLookup_35
  have hlk43 := mv3_lk_small htbl 4 0x04 mv3FnBody_43 (mv3_enc_small 4 (by decide) (by decide)) mv3FnLookup_43
  have hlk58 := mv3_lk_small htbl 7 0x07 mv3FnBody_58 (mv3_enc_small 7 (by decide) (by decide)) mv3FnLookup_58
  have hlk66 := mv3_lk_small htbl 15 0x0f mv3FnBody_66 (mv3_enc_small 15 (by decide) (by decide)) mv3FnLookup_66
  have hlk77 := mv3_lk_small htbl 11 0x0b mv3FnBody_77 (mv3_enc_small 11 (by decide) (by decide)) mv3FnLookup_77
  have hlk4 := mv3FnLookup_of_hasTable htbl mv3FnLookup_4
  have hlk10 := mv3FnLookup_of_hasTable htbl mv3FnLookup_10
  have hlk19 := mv3FnLookup_of_hasTable htbl mv3FnLookup_19
  have hlk29 := mv3FnLookup_of_hasTable htbl mv3FnLookup_29
  let colL := decodeEF3List col 32
  let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
  let getIsOp i := (expandEqBitsEF3 ((colL.drop 16).take 4)).getD i EF3.zero
  let alphaB := encodeEF3_24 alpha; let isFirstB := encodeEF3_24 isFirst
  let isLastB := encodeEF3_24 isLast; let notLastB := encodeEF3_24 notLast
  have hcol0_4C : ∀ i < 4, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => hcolC i (by omega)
  have hcol96Sz : (col.extract 0 96).size = 96 := by rw [ba_size_extract col 0 96 (by omega), hcolSz]; decide
  have hcol96C : ∀ i < 4, (decodeEF3_24 ((col.extract 0 96).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    have h := ba_extract_extract col 0 96 (24 * i) 24 (by decide) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 0 + 24 * i = 24 * i by omega] at h; rw [h]; exact hcolC i (by omega)
  let accF0 := airStateLoopSpec alpha 4 (col.extract 0 96) stateOut 0
  have haccF0Bd : PackedBound (4 * PNat ^ 2) accF0 :=
    mv3_airStateLoopSpec_bound halphaC hcol96Sz hstateOutSz hcol96C hstateOutC mv3_air_packedBound_zero
  have hcolLCan : ∀ r ∈ colL, r.canonical := fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi32 : i < 32 := by rw [mv2_decodeEF3List_length] at hi; exact hi
    have hg := mv3_air_decodeEF3List_getD col 32 i hi32
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hg
    simp only [Option.getD_some] at hg; rw [hg]; exact hcolC i hi32
  have hopLen : ((colL.drop 16).take 4).length = 4 := by simp [colL, mv2_decodeEF3List_length]
  have hopCan : ∀ r ∈ (colL.drop 16).take 4, r.canonical := fun r hr => hcolLCan r (List.mem_of_mem_drop (List.mem_of_mem_take hr))
  have ⟨hisOpSz0, _, hisOpC0, hisOpDec0⟩ := mv3_air_expandEqBytes_props _ (by rw [hopLen]; decide) (by rw [hopLen]; decide) hopCan
  rw [hopLen] at hisOpSz0 hisOpC0 hisOpDec0
  have hisOpSz : isOpB.size = 384 := hisOpSz0
  have hisOpDec : decodeEF3List isOpB 16 = expandEqBitsEF3 ((colL.drop 16).take 4) := hisOpDec0
  have hgetIsOpC : ∀ i < 16, (getIsOp i).canonical := fun i hi => by
    dsimp only [getIsOp]; rw [← hisOpDec, mv3_air_decodeEF3List_getD isOpB 16 i hi]; exact hisOpC0 i hi
  have hdecAlpha := mv3_air_dec_enc alpha halphaC
  have hdecIsFirst := mv3_air_dec_enc isFirst hisFirstC
  have hdecIsLast := mv3_air_dec_enc isLast hisLastC
  have hdecNotLast := mv3_air_dec_enc notLast hnotLastC
  have hisOpGet_0 : decodeEF3_24 (isOpB.extract 0 (0 + 24)) = getIsOp 0 := by dsimp only [getIsOp, isOpB, colL]; rw [← hisOpDec, mv3_air_decodeEF3List_getD _ 16 0 (by decide)]
  rw [mv3FnOps_83_size]
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 492 + (1 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 47 + (1 + (1 + 47 + (1 + (1 + 47 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 46 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 46 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 19 + (1 + (1 + (1 + 106 + (1 + (1 + (1 + 101 + (1 + (1 + (1 + 106 + (1 + (1 + (1 + 101 + (1 + (1 + (1 + 106 + (1 + (1 + (1 + 101 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 23 (by decide)) (by decide) (by decide)
  apply rt_smallInt 15 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 24 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x43]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 25 (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_invoke cert_mv3_fn29_AIR_STATE_LOOP hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 26 (by decide)) hlk29 decode_mv3FnBody_29 ⟨hcfg, htbl, rfl, rfl, rfl, alpha, 0, 15, stateOut, col, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, halphaC, mv3_air_packedBound_zero, fitsNum_small 15 (by decide), hstateOutSz, by omega, rfl, rfl, hcol0_4C, hstateOutC, rfl, rfl⟩
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 27 (by decide))
  apply rt_smallInt 7 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 28 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 29 (by decide)) (fitsNum_small 7 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 30 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 31 (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 32 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 0, _, fitsNum_small 0 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
  rw [hisOpGet_0]
  apply rt_smallInt 15 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 33 (by decide))
  apply rt_invoke cert_mv3_fn66_ONE_M hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 34 (by decide)) hlk66 decode_mv3FnBody_66 ⟨hcfg, htbl, rfl, rfl, rfl, (getIsOp 0), _, (hgetIsOpC 0 (by decide)), rfl, rfl⟩
  apply rt_smallInt 11 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 35 (by decide))
  apply mv3_air_rt_accStep hcfg htbl hact hlk77 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 36 (by decide)) halphaC (mv2_ef3_sub_canon _ _) haccF0Bd
  apply rt_toAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 37 (by decide))
  apply rt_smallInt 13 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 38 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c21 39 (by decide)) (fitsNum_small 13 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 0 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 1 (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 2 (by decide)) hlk65 decode_mv3FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, alphaB, 0, _, fitsNum_small 0 (by decide), (by rw [encodeEF3_24_size]; decide), rfl, rfl⟩
  rw [hdecAlpha]
  apply rt_push (.direct 1) (ByteArray.mk #[0x1e]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 3 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn19_AIR_DUP_SQE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 4 (by decide)) hlk19 decode_mv3FnBody_19 ⟨hcfg, htbl, rfl, rfl, rfl, alpha, _, halphaC, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x1e]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 5 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn19_AIR_DUP_SQE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 6 (by decide)) hlk19 decode_mv3FnBody_19 ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.sq alpha), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x1e]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 7 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn19_AIR_DUP_SQE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 8 (by decide)) hlk19 decode_mv3FnBody_19 ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.sq (EF3.sq alpha)), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
  apply rt_smallInt 8 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 9 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 10 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_smallInt 8 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 11 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 12 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_smallInt 8 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 13 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 14 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 15 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 16 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.sq (EF3.sq (EF3.sq alpha))), (EF3.sq alpha), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
  apply rt_smallInt 11 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 17 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 18 (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 11 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 19 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 20 (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 11 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 21 (by decide))
  apply rt_pick hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 22 (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 23 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 24 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)), alpha, _, (mv2_ef3_mul_canon _ _), halphaC, rfl, rfl⟩
  apply rt_smallInt 4 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 25 (by decide))
  apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 26 (by decide)) hlk43 decode_mv3FnBody_43 ⟨hcfg, rfl, rfl, rfl, (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
  apply rt_smallInt 3 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 27 (by decide))
  apply rt_roll hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 28 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 3 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 29 (by decide))
  apply rt_roll hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 30 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 3 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 31 (by decide))
  apply rt_roll hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 32 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 9 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 33 (by decide))
  apply rt_roll hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 34 (by decide)) (fitsNum_small 9 (by decide)) rfl
  apply rt_smallInt 9 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 35 (by decide))
  apply rt_roll hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 36 (by decide)) (fitsNum_small 9 (by decide)) rfl
  apply rt_smallInt 9 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 37 (by decide))
  apply rt_roll hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 38 (by decide)) (fitsNum_small 9 (by decide)) rfl
  apply rt_smallInt 1 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c22 39 (by decide))
  apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 0 (by decide)) hlk35 decode_mv3FnBody_35 ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.sq (EF3.sq alpha)), alpha, _, (mv2_ef3_mul_canon _ _), halphaC, rfl, rfl⟩
  apply rt_smallInt 4 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 1 (by decide))
  apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 2 (by decide)) hlk43 decode_mv3FnBody_43 ⟨hcfg, rfl, rfl, rfl, (EF3.mul (EF3.sq (EF3.sq alpha)) alpha), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
  apply rt_smallInt 4 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 3 (by decide))
  apply rt_roll hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 4 (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 5 (by decide))
  apply rt_smallInt 3 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 6 (by decide))
  apply rt_roll hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 7 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 8 (by decide))
  apply rt_smallInt 2 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 9 (by decide))
  apply rt_roll hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 10 (by decide)) (fitsNum_small 2 (by decide)) rfl
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 11 (by decide))
  apply rt_fromAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 12 (by decide))
  apply rt_fromAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 13 (by decide))
  apply rt_fromAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 14 (by decide))
  apply rt_fromAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 15 (by decide))
  apply rt_smallInt 7 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 16 (by decide))
  apply mv3_air_rt_unpkSk hcfg hact hlk58 (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 17 (by decide)) hacc0Bd
  apply rt_smallInt 7 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 18 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x2b]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 19 (by decide)) (by decide) (by decide)
  obtain ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _hpkEq⟩ := haccDBd
  have _hu : unpack17 accD = ⟨Int.ofNat _x0 % P, Int.ofNat _x1 % P, Int.ofNat _x2 % P⟩ := by rw [_hpkEq]; exact unpack17_of_packed (Nat.lt_trans _hx0 mv3_air_4P2_lt_17) (Nat.lt_trans _hx1 mv3_air_4P2_lt_17) (Nat.lt_trans _hx2 mv3_air_4P2_lt_17)
  apply rt_invoke cert_mv3_fn10_AIR_GET_MUL_UNPK hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 20 (by decide)) hlk10 decode_mv3FnBody_10 ⟨hcfg, htbl, rfl, rfl, rfl, 7, encodeEF3_24 (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha), (unpack17 acc0), _x0, _x1, _x2, _, fitsNum_small 7 (by decide), (by rw [encodeEF3_24_size]; decide), Nat.lt_trans _hx0 mv3_air_4P2_lt_16, Nat.lt_trans _hx1 mv3_air_4P2_lt_16, Nat.lt_trans _hx2 mv3_air_4P2_lt_16, rfl, (mv3_air_unpack17_canon _), by rw [mv3_air_dec_enc (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha) (mv2_ef3_mul_canon _ _)]; exact (mv2_ef3_mul_canon _ _), by rw [← _hpkEq], rfl⟩
  rw [mv3_air_dec_enc (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha) (mv2_ef3_mul_canon _ _), show encodeScriptNum (Int.ofNat _x2 % P) = encodeScriptNum (unpack17 accD).c2 by rw [_hu], show encodeScriptNum (Int.ofNat _x1 % P) = encodeScriptNum (unpack17 accD).c1 by rw [_hu], show encodeScriptNum (Int.ofNat _x0 % P) = encodeScriptNum (unpack17 accD).c0 by rw [_hu]]; clear _x0 _x1 _x2 _hx0 _hx1 _hx2 _hpkEq _hu
  apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 21 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x2a]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 22 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_20]
  apply rt_invoke cert_mv3_fn4_AIR_GET_MUL_ADD hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 23 (by decide)) hlk4 decode_mv3FnBody_4 ⟨hcfg, htbl, rfl, rfl, rfl, 20, notLastB, (unpack17 accD), (EF3.mul (unpack17 acc0) (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha)), _, fitsNum_small 20 (by decide), (by rw [encodeEF3_24_size]; decide), rfl, (mv3_air_unpack17_canon _), (mv2_ef3_mul_canon _ _), by rw [hdecNotLast]; exact hnotLastC, rfl, rfl⟩
  rw [hdecNotLast]
  apply rt_smallInt 6 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 24 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x2b]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 25 (by decide)) (by decide) (by decide)
  obtain ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _hpkEq⟩ := haccEBd
  have _hu : unpack17 accE = ⟨Int.ofNat _x0 % P, Int.ofNat _x1 % P, Int.ofNat _x2 % P⟩ := by rw [_hpkEq]; exact unpack17_of_packed (Nat.lt_trans _hx0 mv3_air_4P2_lt_17) (Nat.lt_trans _hx1 mv3_air_4P2_lt_17) (Nat.lt_trans _hx2 mv3_air_4P2_lt_17)
  apply rt_invoke cert_mv3_fn10_AIR_GET_MUL_UNPK hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 26 (by decide)) hlk10 decode_mv3FnBody_10 ⟨hcfg, htbl, rfl, rfl, rfl, 6, encodeEF3_24 (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha), (EF3.add (EF3.mul (unpack17 acc0) (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha)) (EF3.mul (unpack17 accD) notLast)), _x0, _x1, _x2, _, fitsNum_small 6 (by decide), (by rw [encodeEF3_24_size]; decide), Nat.lt_trans _hx0 mv3_air_4P2_lt_16, Nat.lt_trans _hx1 mv3_air_4P2_lt_16, Nat.lt_trans _hx2 mv3_air_4P2_lt_16, rfl, (mv2_ef3_add_canon _ _), by rw [mv3_air_dec_enc (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha) (mv2_ef3_mul_canon _ _)]; exact (mv2_ef3_mul_canon _ _), by rw [← _hpkEq], rfl⟩
  rw [mv3_air_dec_enc (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha) (mv2_ef3_mul_canon _ _), show encodeScriptNum (Int.ofNat _x2 % P) = encodeScriptNum (unpack17 accE).c2 by rw [_hu], show encodeScriptNum (Int.ofNat _x1 % P) = encodeScriptNum (unpack17 accE).c1 by rw [_hu], show encodeScriptNum (Int.ofNat _x0 % P) = encodeScriptNum (unpack17 accE).c0 by rw [_hu]]; clear _x0 _x1 _x2 _hx0 _hx1 _hx2 _hpkEq _hu
  apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 27 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x2a]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 28 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_21]
  apply rt_invoke cert_mv3_fn4_AIR_GET_MUL_ADD hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 29 (by decide)) hlk4 decode_mv3FnBody_4 ⟨hcfg, htbl, rfl, rfl, rfl, 21, isFirstB, (unpack17 accE), (EF3.mul (EF3.add (EF3.mul (unpack17 acc0) (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha)) (EF3.mul (unpack17 accD) notLast)) (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha)), _, fitsNum_small 21 (by decide), (by rw [encodeEF3_24_size]; decide), rfl, (mv3_air_unpack17_canon _), (mv2_ef3_mul_canon _ _), by rw [hdecIsFirst]; exact hisFirstC, rfl, rfl⟩
  rw [hdecIsFirst]
  apply rt_smallInt 4 hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 30 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x2b]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 31 (by decide)) (by decide) (by decide)
  obtain ⟨_x0, _x1, _x2, _hx0, _hx1, _hx2, _hpkEq⟩ := (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) haccF0Bd)
  have _hu : unpack17 (airAccStep alpha (EF3.sub EF3.one (getIsOp 0)) accF0) = ⟨Int.ofNat _x0 % P, Int.ofNat _x1 % P, Int.ofNat _x2 % P⟩ := by rw [_hpkEq]; exact unpack17_of_packed (Nat.lt_trans _hx0 mv3_air_4P2_lt_17) (Nat.lt_trans _hx1 mv3_air_4P2_lt_17) (Nat.lt_trans _hx2 mv3_air_4P2_lt_17)
  apply rt_invoke cert_mv3_fn10_AIR_GET_MUL_UNPK hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 32 (by decide)) hlk10 decode_mv3FnBody_10 ⟨hcfg, htbl, rfl, rfl, rfl, 4, encodeEF3_24 (EF3.mul (EF3.sq (EF3.sq alpha)) alpha), (EF3.add (EF3.mul (EF3.add (EF3.mul (unpack17 acc0) (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha)) (EF3.mul (unpack17 accD) notLast)) (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha)) (EF3.mul (unpack17 accE) isFirst)), _x0, _x1, _x2, _, fitsNum_small 4 (by decide), (by rw [encodeEF3_24_size]; decide), Nat.lt_trans _hx0 mv3_air_4P2_lt_16, Nat.lt_trans _hx1 mv3_air_4P2_lt_16, Nat.lt_trans _hx2 mv3_air_4P2_lt_16, rfl, (mv2_ef3_add_canon _ _), by rw [mv3_air_dec_enc (EF3.mul (EF3.sq (EF3.sq alpha)) alpha) (mv2_ef3_mul_canon _ _)]; exact (mv2_ef3_mul_canon _ _), by rw [← _hpkEq], rfl⟩
  rw [mv3_air_dec_enc (EF3.mul (EF3.sq (EF3.sq alpha)) alpha) (mv2_ef3_mul_canon _ _), show encodeScriptNum (Int.ofNat _x2 % P) = encodeScriptNum (unpack17 (airAccStep alpha (EF3.sub EF3.one (getIsOp 0)) accF0)).c2 by rw [_hu], show encodeScriptNum (Int.ofNat _x1 % P) = encodeScriptNum (unpack17 (airAccStep alpha (EF3.sub EF3.one (getIsOp 0)) accF0)).c1 by rw [_hu], show encodeScriptNum (Int.ofNat _x0 % P) = encodeScriptNum (unpack17 (airAccStep alpha (EF3.sub EF3.one (getIsOp 0)) accF0)).c0 by rw [_hu]]; clear _x0 _x1 _x2 _hx0 _hx1 _hx2 _hpkEq _hu
  apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 33 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x2a]) hcfg hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 34 (by decide)) (by decide) (by decide)
  rw [mv3_air_enc_19]
  apply rt_invoke cert_mv3_fn4_AIR_GET_MUL_ADD hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 35 (by decide)) hlk4 decode_mv3FnBody_4 ⟨hcfg, htbl, rfl, rfl, rfl, 19, isLastB, (unpack17 (airAccStep alpha (EF3.sub EF3.one (getIsOp 0)) accF0)), (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (unpack17 acc0) (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha)) (EF3.mul (unpack17 accD) notLast)) (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha)) (EF3.mul (unpack17 accE) isFirst)) (EF3.mul (EF3.sq (EF3.sq alpha)) alpha)), _, fitsNum_small 19 (by decide), (by rw [encodeEF3_24_size]; decide), rfl, (mv3_air_unpack17_canon _), (mv2_ef3_mul_canon _ _), by rw [hdecIsLast]; exact hisLastC, rfl, rfl⟩
  rw [hdecIsLast]
  apply rt_toAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 36 (by decide))
  apply rt_toAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 37 (by decide))
  apply rt_toAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 38 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c23 39 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 0 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 1 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 2 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 3 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 4 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 5 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 6 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 7 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 8 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 9 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 10 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 11 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 12 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 13 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 14 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 15 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 16 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 17 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 18 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 19 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 20 (by decide))
  apply rt_drop hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 21 (by decide))
  apply rt_fromAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 22 (by decide))
  apply rt_fromAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 23 (by decide))
  apply rt_fromAlt hact (by rw [mv3FnOps_83_size]; omega) (mv3Fn83_op_c24 24 (by decide))
  exact runsTo_refl _

/-! ## Section 9: Master Theorems (`cert_mv3_fn83_EVAL_AIR` & `cert_mv3_evalAir_and_digitLoop`) -/

set_option maxHeartbeats 1200000 in
/-- **Master Certification of Shipped `mv3FnBody_83` (`EVAL_AIR`, 1,288 B, 985 ops):**
    On any canonical EF3 trace evaluation `(rZc, next, col, dig)` + dynamic `(prog320, stateIn, stateOut)` +
    challenge `alpha`, `mv3FnOps_83` deterministically computes the exact canonical 62-constraint Horner
    polynomial `evalMinivmV3Air62Spec` (Groups A, B, C_v3 with exact `SHR2` quotient link, D, E1, E2). -/
theorem cert_mv3_fn83_EVAL_AIR :
    FnSpec mv3FnOps_83 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 30384 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (alpha : EF3) (stateOut stateIn prog320 dig col next rZc : ByteArray) (rest : List ByteArray),
        alpha.canonical ∧
        stateOut.size = 32 ∧ stateIn.size = 32 ∧ prog320.size = 320 ∧
        dig.size = 528 ∧ col.size = 768 ∧ next.size = 264 ∧ rZc.size = 168 ∧
        (∀ i < 22, (decodeEF3_24 (dig.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < 11, (decodeEF3_24 (next.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < 7, (decodeEF3_24 (rZc.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ k < 32, FpCanon (readU64LEInt prog320 (64 + 8 * k))) ∧
        (∀ k < 4, FpCanon (readU64LEInt stateIn (8 * k))) ∧
        (∀ k < 4, FpCanon (readU64LEInt stateOut (8 * k))) ∧
        let res := evalMinivmV3Air62Spec (decodeEF3List rZc 7) (decodeEF3List col 32)
          (decodeEF3List dig 22) (decodeEF3List next 11) prog320 stateIn stateOut alpha
        sin = encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 ::
              stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, alpha, stateOut, stateIn, prog320, dig, col, next, rZc, rest,
     halphaC, hsoSz, hsiSz, hprogSz, hdigSz, hcolSz, hnextSz, hrSz, hdigC, hcolC, hnextC, hrC,
     hprogImmC, hsiC, hsoC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let colL := decodeEF3List col 32; let digL := decodeEF3List dig 22
  let nextL := decodeEF3List next 11; let rL := decodeEF3List rZc 7
  let isFirst := (List.range 6).foldl (fun acc i => EF3.mul acc (ef3OneMinus (ef3Get rL i))) EF3.one
  let isLast := (List.range 6).foldl (fun acc i => EF3.mul acc (ef3Get rL i)) EF3.one
  let notLast := ef3OneMinus isLast
  have hisFC : isFirst.canonical := by simp only [isFirst, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact mv2_ef3_mul_canon _ _
  have hisLC : isLast.canonical := by simp only [isLast, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact mv2_ef3_mul_canon _ _
  have hnotLC : notLast.canonical := mv2_ef3_sub_canon _ _
  let isPc := expandEqBitsEF3 ((colL.drop 11).take 5)
  let progCtlV := (List.range 32).foldl (fun acc k => EF3.add acc (ef3Scale (ef3Get isPc k) (Int.ofNat (readU16LE prog320 (2 * k))))) EF3.zero
  let progImmV := (List.range 32).foldl (fun acc k => EF3.add acc (ef3Scale (ef3Get isPc k) (readU64LEInt prog320 (64 + 8 * k) % P))) EF3.zero
  have hprogCtlC : progCtlV.canonical := by simp only [progCtlV, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact mv2_ef3_add_canon _ _
  have hprogImmC' : progImmV.canonical := by simp only [progImmV, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact mv2_ef3_add_canon _ _
  let shrQuotV := shrQuotEF3 digL (ef3Get colL 30) (ef3Get colL 31)
  have hshrQuotC : shrQuotV.canonical := mv2_ef3_add_canon _ _
  let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
  let isDstB := expandEqBytesSpec ((colL.drop 20).take 3)
  let muxDst := ef3Dot (expandEqBitsEF3 ((colL.drop 20).take 3)) (colL.take 8)
  let muxSrc := ef3Dot (expandEqBitsEF3 ((colL.drop 23).take 3)) (colL.take 8)
  have hdotC : ∀ l1 l2, (ef3Dot l1 l2).canonical := by
    intro l1; induction l1 with
    | nil => intro l2; cases l2 <;> exact mv2_ef3_zero_canon
    | cons _ _ _ => intro l2; cases l2 with | nil => exact mv2_ef3_zero_canon | cons _ _ => exact mv2_ef3_add_canon _ _
  have h1 := fn83_phase1 tx idx cfg fnOut hcfg htbl cs ctrl hact alpha halphaC stateOut stateIn prog320 dig col next rZc rest altOut hrSz hrC
  have h2a := fn83_phase2a tx idx cfg fnOut hcfg htbl cs ctrl hact (encodeEF3_24 notLast) (encodeEF3_24 isLast) (encodeEF3_24 isFirst) (encodeEF3_24 alpha) stateOut stateIn prog320 dig col next rZc rest altOut hcolSz hprogSz hcolC hprogImmC
  have h2a5 := fn83_phase2a5_s7 tx idx cfg fnOut hcfg htbl cs ctrl hact (encodeEF3_24 progImmV) (encodeEF3_24 progCtlV) (encodeEF3_24 notLast) (encodeEF3_24 isLast) (encodeEF3_24 isFirst) (encodeEF3_24 alpha) stateOut stateIn prog320 dig col next rZc rest altOut hdigSz hcolSz hdigC hcolC
  have h2b := fn83_phase2b tx idx cfg fnOut hcfg htbl cs ctrl hact alpha halphaC (encodeEF3_24 shrQuotV) (encodeEF3_24 progImmV) (encodeEF3_24 progCtlV) (encodeEF3_24 notLast) (encodeEF3_24 isLast) (encodeEF3_24 isFirst) stateOut stateIn prog320 dig col next rZc rest altOut hcolSz hcolC
  have h4 := fn83_loop4_grpA16 tx idx cfg fnOut hcfg htbl cs ctrl hact alpha halphaC (encodeEF3_24 muxSrc) (encodeEF3_24 muxDst) isDstB isOpB (encodeEF3_24 shrQuotV) (encodeEF3_24 progImmV) (encodeEF3_24 progCtlV) (encodeEF3_24 notLast) (encodeEF3_24 isLast) (encodeEF3_24 isFirst) (encodeEF3_24 alpha) stateOut stateIn prog320 dig col next rZc rest altOut hcolSz hcolC
  let csA16 := (List.range 16).map (fun i => EF3.mul (ef3Get colL (10 + i)) (ef3SubBase (ef3Get colL (10 + i)) 1))
  let accA16 := csA16.foldl (fun a c => airAccStep alpha c a) 0
  have ⟨haccA16Bd, haccA16U⟩ := mv3_air_ef3Horner_foldl alpha halphaC csA16 (fun c hc => by simp only [csA16, List.mem_map] at hc; rcases hc with ⟨_, _, rfl⟩; exact mv2_ef3_mul_canon _ _) 0 mv3_air_packedBound_zero
  let getCol i := colL.getD i EF3.zero; let getNext i := nextL.getD i EF3.zero
  let getIsOp i := (expandEqBitsEF3 ((colL.drop 16).take 4)).getD i EF3.zero
  let pcBits := EF3.add (EF3.add (EF3.add (EF3.add (getCol 11) (ef3Scale (getCol 12) 2)) (ef3Scale (getCol 13) 4)) (ef3Scale (getCol 14) 8)) (ef3Scale (getCol 15) 16)
  let opVal := EF3.add (EF3.add (getCol 16) (ef3Scale (getCol 17) 2)) (EF3.add (ef3Scale (getCol 18) 4) (ef3Scale (getCol 19) 8))
  let dstVal := EF3.add (EF3.add (getCol 20) (ef3Scale (getCol 21) 2)) (ef3Scale (getCol 22) 4)
  let srcVal := EF3.add (EF3.add (getCol 23) (ef3Scale (getCol 24) 2)) (ef3Scale (getCol 25) 4)
  let ctlWord := EF3.add opVal (EF3.add (ef3Scale dstVal 16) (ef3Scale srcVal 128))
  let cs3a : List EF3 := [(EF3.mul (getCol 31) (ef3SubBase (getCol 31) 1)), (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 16)), (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 17)), (EF3.sub (getCol 8) pcBits), (EF3.sub ctlWord progCtlV), (EF3.sub (getCol 26) progImmV), (EF3.sub (getCol 27) muxDst), (EF3.sub (getCol 28) muxSrc), (EF3.mul (getCol 10) (EF3.sub EF3.one (getIsOp 0)))]
  let cs3b : List EF3 := [(EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))) (EF3.mul (getIsOp 1) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 2) (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 3) (EF3.sub (getCol 29) (EF3.mul (getCol 27) (getCol 28))))) (EF3.mul (getIsOp 4) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 26)))) (EF3.mul (getIsOp 5) (EF3.sub (getCol 29) (getCol 28)))) (EF3.mul (getIsOp 6) (EF3.sub (getCol 29) (getCol 26)))) (EF3.mul (getIsOp 7) (EF3.sub (getCol 29) (getCol 31)))) (EF3.mul (getIsOp 12) (EF3.sub (EF3.sub (getCol 29) (EF3.mul (EF3.sq (getCol 30)) (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))) (getCol 27)))), (EF3.mul (EF3.mul (EF3.add (getIsOp 7) (getIsOp 8)) (getCol 28)) (getCol 31)), (EF3.mul (EF3.add (getIsOp 7) (getIsOp 8)) (EF3.sub (EF3.mul (getCol 28) (getCol 30)) (EF3.sub EF3.one (getCol 31))))]
  let cs3c : List EF3 := [(EF3.mul (getIsOp 10) (getCol 28)), (EF3.mul (getIsOp 11) (EF3.add (EF3.scale (getCol 30) 6) (EF3.mul (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2) (ef3SubBase (EF3.sq (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2)) 1)))), (EF3.mul (EF3.mul (getIsOp 11) (getCol 30)) (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4))), (EF3.mul (getIsOp 12) (EF3.sub (getCol 30) (EF3.mul (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)) (EF3.sq (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))))), (EF3.mul (EF3.sub EF3.one (EF3.add (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11)) (getIsOp 12))) (getCol 30)), (EF3.mul (EF3.sub EF3.one (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11))) (getCol 31)), (EF3.mul (getIsOp 11) (EF3.sub (getCol 29) shrQuotV))]
  let acc3a := cs3a.foldl (fun a c => airAccStep alpha c a) accA16
  let acc3b := cs3b.foldl (fun a c => airAccStep alpha c a) acc3a
  let acc0 := cs3c.foldl (fun a c => airAccStep alpha c a) acc3b
  have hconsC : ∀ {a : EF3} {l : List EF3}, a.canonical → (∀ x ∈ l, x.canonical) → ∀ x ∈ a :: l, x.canonical := by
    intro a l ha hl x hx; cases hx with | head => exact ha | tail _ ht => exact hl x ht
  have hcs3aC : ∀ c ∈ cs3a, c.canonical := by
    dsimp only [cs3a]
    exact hconsC (mv2_ef3_mul_canon _ _) (hconsC (mv2_ef3_mul_canon _ _) (hconsC (mv2_ef3_mul_canon _ _) (hconsC (mv2_ef3_sub_canon _ _) (hconsC (mv2_ef3_sub_canon _ _) (hconsC (mv2_ef3_sub_canon _ _) (hconsC (mv2_ef3_sub_canon _ _) (hconsC (mv2_ef3_sub_canon _ _) (hconsC (mv2_ef3_mul_canon _ _) (fun _ h => by cases h)))))))))
  have hcs3bC : ∀ c ∈ cs3b, c.canonical := by
    dsimp only [cs3b]
    exact hconsC (mv2_ef3_add_canon _ _) (hconsC (mv2_ef3_mul_canon _ _) (hconsC (mv2_ef3_mul_canon _ _) (fun _ h => by cases h)))
  have hcs3cC : ∀ c ∈ cs3c, c.canonical := by
    dsimp only [cs3c]
    exact hconsC (mv2_ef3_mul_canon _ _) (hconsC (mv2_ef3_mul_canon _ _) (hconsC (mv2_ef3_mul_canon _ _) (hconsC (mv2_ef3_mul_canon _ _) (hconsC (mv2_ef3_mul_canon _ _) (hconsC (mv2_ef3_mul_canon _ _) (hconsC (mv2_ef3_mul_canon _ _) (fun _ h => by cases h)))))))
  have ⟨hacc3aBd, hacc3aU⟩ := mv3_air_ef3Horner_foldl alpha halphaC cs3a hcs3aC accA16 haccA16Bd
  have ⟨hacc3bBd, hacc3bU⟩ := mv3_air_ef3Horner_foldl alpha halphaC cs3b hcs3bC acc3a hacc3aBd
  have ⟨hacc0Bd, hacc0U⟩ := mv3_air_ef3Horner_foldl alpha halphaC cs3c hcs3cC acc3b hacc3bBd
  have h3a := fn83_phase3a tx idx cfg fnOut hcfg htbl cs ctrl hact alpha progCtlV progImmV shrQuotV muxDst muxSrc halphaC hprogCtlC hprogImmC' hshrQuotC (hdotC _ _) (hdotC _ _) accA16 haccA16Bd isDstB (encodeEF3_24 notLast) (encodeEF3_24 isLast) (encodeEF3_24 isFirst) (encodeEF3_24 alpha) stateOut stateIn prog320 dig col next rZc rest altOut hcolSz hcolC
  have h3b := fn83_phase3b tx idx cfg fnOut hcfg htbl cs ctrl hact alpha halphaC acc3a hacc3aBd (encodeEF3_24 muxSrc) (encodeEF3_24 muxDst) isDstB (encodeEF3_24 shrQuotV) (encodeEF3_24 progImmV) (encodeEF3_24 progCtlV) (encodeEF3_24 notLast) (encodeEF3_24 isLast) (encodeEF3_24 isFirst) (encodeEF3_24 alpha) stateOut stateIn prog320 dig col next rZc rest altOut hcolSz hcolC
  have h3c := fn83_phase3c tx idx cfg fnOut hcfg htbl cs ctrl hact alpha shrQuotV halphaC hshrQuotC acc3b hacc3bBd (encodeEF3_24 muxSrc) (encodeEF3_24 muxDst) isDstB (encodeEF3_24 progImmV) (encodeEF3_24 progCtlV) (encodeEF3_24 notLast) (encodeEF3_24 isLast) (encodeEF3_24 isFirst) (encodeEF3_24 alpha) stateOut stateIn prog320 dig col next rZc rest altOut hcolSz hcolC
  have h5 := fn83_loop5_grpD8 tx idx cfg fnOut hcfg htbl cs ctrl hact alpha halphaC acc0 (encodeEF3_24 muxSrc) (encodeEF3_24 muxDst) isOpB (encodeEF3_24 shrQuotV) (encodeEF3_24 progImmV) (encodeEF3_24 progCtlV) (encodeEF3_24 notLast) (encodeEF3_24 isLast) (encodeEF3_24 isFirst) (encodeEF3_24 alpha) stateOut stateIn prog320 dig col next rZc rest altOut hcolSz hnextSz hcolC hnextC
  let isDstL := expandEqBitsEF3 ((colL.drop 20).take 3)
  let csD8 := (List.range 8).map (fun k =>
    let target := EF3.add (ef3Get colL k) (EF3.mul (ef3Get isDstL k) (EF3.sub (ef3Get colL 29) (ef3Get colL k)))
    EF3.sub (ef3Get nextL k) target)
  let accD8 := csD8.foldl (fun a c => airAccStep alpha c a) 0
  have ⟨haccD8Bd, haccD8U⟩ := mv3_air_ef3Horner_foldl alpha halphaC csD8 (fun c hc => by simp only [csD8, List.mem_map] at hc; rcases hc with ⟨_, _, rfl⟩; exact mv2_ef3_sub_canon _ _) 0 mv3_air_packedBound_zero
  have h4D := fn83_phase4_blkD tx idx cfg fnOut hcfg htbl cs ctrl hact alpha halphaC acc0 accD8 haccD8Bd (encodeEF3_24 muxSrc) (encodeEF3_24 muxDst) isDstB (encodeEF3_24 shrQuotV) (encodeEF3_24 progImmV) (encodeEF3_24 progCtlV) (encodeEF3_24 notLast) (encodeEF3_24 isLast) (encodeEF3_24 isFirst) (encodeEF3_24 alpha) stateOut stateIn prog320 dig col next rZc rest altOut hcolSz hnextSz hcolC hnextC
  let csD3 : List EF3 := [(EF3.sub (getNext 8) (EF3.add (EF3.sub (ef3AddBase (getCol 8) 1) (getIsOp 0)) (EF3.mul (EF3.mul (getIsOp 8) (EF3.sub EF3.one (getCol 31))) (EF3.sub (getCol 26) (ef3AddBase (getCol 8) 1))))), (EF3.sub (getNext 9) (ef3AddBase (getCol 9) 1)), (EF3.sub (getNext 10) (getIsOp 0))]
  let accD := csD3.foldl (fun a c => airAccStep alpha c a) accD8
  have hcsD3C : ∀ c ∈ csD3, c.canonical := by
    intro c hc; simp only [csD3, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl|rfl|rfl <;> exact mv2_ef3_sub_canon _ _
  have ⟨haccDBd, haccDU⟩ := mv3_air_ef3Horner_foldl alpha halphaC csD3 hcsD3C accD8 haccD8Bd
  have hsiC' : ∀ i < 4, FpCanon (Int.ofNat (decodeNatLE (stateIn.extract (8 * i) (8 * (i + 1))).data.toList)) := fun i hi => by
    have h := hsiC i hi; unfold readU64LEInt at h; rwa [show 8 * i + 8 = 8 * (i + 1) by omega] at h
  have hsoC' : ∀ i < 4, FpCanon (Int.ofNat (decodeNatLE (stateOut.extract (8 * i) (8 * (i + 1))).data.toList)) := fun i hi => by
    have h := hsoC i hi; unfold readU64LEInt at h; rwa [show 8 * i + 8 = 8 * (i + 1) by omega] at h
  have h5E := fn83_phase5_blkE tx idx cfg fnOut hcfg htbl cs ctrl hact alpha halphaC acc0 accD (encodeEF3_24 muxSrc) (encodeEF3_24 muxDst) isDstB isOpB (encodeEF3_24 shrQuotV) (encodeEF3_24 progImmV) (encodeEF3_24 progCtlV) (encodeEF3_24 notLast) (encodeEF3_24 isLast) (encodeEF3_24 isFirst) (encodeEF3_24 alpha) stateOut stateIn prog320 dig col next rZc rest altOut hcolSz hsiSz hcolC hsiC'
  let accE0 := airStateLoopSpec alpha 4 (col.extract 0 96) stateIn 0
  have hcol96Sz : (col.extract 0 96).size = 96 := by rw [ba_size_extract col 0 96 (by omega), hcolSz]; decide
  have hcol96Sub : ∀ i < 4, (col.extract 0 96).extract (24 * i) (24 * (i + 1)) = col.extract (24 * i) (24 * (i + 1)) := fun i hi => by
    have h := ba_extract_extract col 0 96 (24 * i) 24 (by decide) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 0 + 24 * i = 24 * i by omega] at h; exact h
  have hcol96C : ∀ i < 4, (decodeEF3_24 ((col.extract 0 96).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    rw [hcol96Sub i hi]; exact hcolC i (by omega)
  have ⟨haccE0Bd, haccE0U⟩ := mv3_airStateLoopSpec_props halphaC 4 (col.extract 0 96) stateIn 0 hcol96Sz hsiSz hcol96C hsiC' mv3_air_packedBound_zero
  let csE7 := (List.range 7).map (fun i => ef3Get colL (4 + i))
  let accE := csE7.foldl (fun a c => airAccStep alpha c a) accE0
  have hcsE7C : ∀ c ∈ csE7, c.canonical := by
    intro c hc; simp only [csE7, List.mem_map, List.mem_range] at hc
    rcases hc with ⟨i, hi, rfl⟩; dsimp only [ef3Get, colL]; rw [mv3_air_decodeEF3List_getD col 32 (4 + i) (by omega)]; exact hcolC (4 + i) (by omega)
  have ⟨haccEBd, haccEU⟩ := mv3_air_ef3Horner_foldl alpha halphaC csE7 hcsE7C accE0 haccE0Bd
  have h6 := fn83_phase6_combine tx idx cfg fnOut hcfg htbl cs ctrl hact alpha notLast isLast isFirst halphaC hnotLC hisLC hisFC acc0 accD accE hacc0Bd haccDBd haccEBd (encodeEF3_24 muxSrc) (encodeEF3_24 muxDst) isDstB (encodeEF3_24 shrQuotV) (encodeEF3_24 progImmV) (encodeEF3_24 progCtlV) stateOut stateIn prog320 dig col next rZc rest altOut hcolSz hsoSz hcolC hsoC'
  let accF0 := airStateLoopSpec alpha 4 (col.extract 0 96) stateOut 0
  have ⟨haccF0Bd, haccF0U⟩ := mv3_airStateLoopSpec_props halphaC 4 (col.extract 0 96) stateOut 0 hcol96Sz hsoSz hcol96C hsoC' mv3_air_packedBound_zero
  let accF := airAccStep alpha (EF3.sub EF3.one (getIsOp 0)) accF0
  have haccFU : unpack17 accF = EF3.add (EF3.mul (unpack17 accF0) alpha) (ef3OneMinus (getIsOp 0)) := by
    dsimp only [accF]; rw [airAccStep_unpack halphaC (mv2_ef3_sub_canon _ _), mv3_air_ef3_mul_comm alpha]; rfl
  have hVmEqSpec :
      (EF3.add (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (unpack17 acc0) (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha)) (EF3.mul (unpack17 accD) notLast)) (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha)) (EF3.mul (unpack17 accE) isFirst)) (EF3.mul (EF3.sq (EF3.sq alpha)) alpha)) (EF3.mul (unpack17 (airAccStep alpha (EF3.sub EF3.one (getIsOp 0)) accF0)) isLast)) =
      evalMinivmV3Air62Spec rL colL digL nextL prog320 stateIn stateOut alpha := by
    rw [mv3_air_pow11 alpha halphaC, mv3_air_pow5 alpha halphaC]
    have hu0 : unpack17 acc0 = ef3Horner alpha (csA16 ++ cs3a ++ cs3b ++ cs3c) := by
      unfold ef3Horner; simp only [List.foldl_append]
      dsimp only [acc0]; rw [hacc0U]; dsimp only [acc3b]; rw [hacc3bU]
      dsimp only [acc3a]; rw [hacc3aU]; dsimp only [accA16]; rw [haccA16U, mv3_air_unpack17_zero]
    have huD : unpack17 accD = ef3Horner alpha (csD8 ++ csD3) := by
      unfold ef3Horner; rw [List.foldl_append]; dsimp only [accD]; rw [haccDU]; dsimp only [accD8]; rw [haccD8U, mv3_air_unpack17_zero]
    let csE4 := (List.range 4).map (fun k => ef3SubBase (ef3Get colL k) (readU64LEInt stateIn (8 * k) % P))
    have huE0 : unpack17 accE0 = ef3Horner alpha csE4 := by
      dsimp only [accE0]; rw [haccE0U, mv3_air_unpack17_zero]; unfold ef3Horner
      apply congrArg (List.foldl (fun a c => EF3.add (EF3.mul a alpha) c) EF3.zero)
      apply List.map_congr_left; intro k hk; simp only [List.mem_range] at hk
      rw [hcol96Sub k hk]; dsimp only [ef3Get, colL, readU64LEInt]
      rw [mv3_air_decodeEF3List_getD col 32 k (by omega), show 8 * k + 8 = 8 * (k + 1) by omega]
    have huE : unpack17 accE = ef3Horner alpha (csE4 ++ csE7) := by
      dsimp only [accE]; rw [haccEU, huE0]; unfold ef3Horner; rw [List.foldl_append]
    let csF4 := (List.range 4).map (fun k => ef3SubBase (ef3Get colL k) (readU64LEInt stateOut (8 * k) % P))
    have huF0 : unpack17 accF0 = ef3Horner alpha csF4 := by
      dsimp only [accF0]; rw [haccF0U, mv3_air_unpack17_zero]; unfold ef3Horner
      apply congrArg (List.foldl (fun a c => EF3.add (EF3.mul a alpha) c) EF3.zero)
      apply List.map_congr_left; intro k hk; simp only [List.mem_range] at hk
      rw [hcol96Sub k hk]; dsimp only [ef3Get, colL, readU64LEInt]
      rw [mv3_air_decodeEF3List_getD col 32 k (by omega), show 8 * k + 8 = 8 * (k + 1) by omega]
    let csF := csF4 ++ [ef3OneMinus (getIsOp 0)]
    have huF : unpack17 accF = ef3Horner alpha csF := by
      rw [haccFU, huF0]; unfold ef3Horner csF; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hu0, huD, huE, show unpack17 (airAccStep alpha (EF3.sub EF3.one (getIsOp 0)) accF0) = unpack17 accF from rfl, huF]
    have hlenD : ((csD8 ++ csD3).map (EF3.mul notLast)).length = 11 := by simp [csD8, csD3]
    have hlenE : ((csE4 ++ csE7).map (EF3.mul isFirst)).length = 11 := by simp [csE4, csE7]
    have hlenF : (csF.map (EF3.mul isLast)).length = 5 := by simp [csF, csF4]
    have hStepD := mv3_air_ef3Horner_append alpha halphaC (csA16 ++ cs3a ++ cs3b ++ cs3c) ((csD8 ++ csD3).map (EF3.mul notLast))
    rw [hlenD] at hStepD
    have hStepE := mv3_air_ef3Horner_append alpha halphaC ((csA16 ++ cs3a ++ cs3b ++ cs3c) ++ (csD8 ++ csD3).map (EF3.mul notLast)) ((csE4 ++ csE7).map (EF3.mul isFirst))
    rw [hlenE] at hStepE
    have hStepF := mv3_air_ef3Horner_append alpha halphaC (((csA16 ++ cs3a ++ cs3b ++ cs3c) ++ (csD8 ++ csD3).map (EF3.mul notLast)) ++ (csE4 ++ csE7).map (EF3.mul isFirst)) (csF.map (EF3.mul isLast))
    rw [hlenF] at hStepF
    rw [← mv3_air_ef3Horner_gated alpha notLast (csD8 ++ csD3), ← mv3_air_ef3Horner_gated alpha isFirst (csE4 ++ csE7),
        ← mv3_air_ef3Horner_gated alpha isLast csF, ← hStepD, ← hStepE, ← hStepF]
    unfold evalMinivmV3Air62Spec
    apply congrArg (ef3Horner alpha)
    unfold minivmV3Air62ConstraintsEF3
    dsimp only [csA16, cs3a, cs3b, cs3c, csD8, csD3, csE4, csE7, csF, csF4, getCol, getNext, getIsOp, ef3Get, pcBits, opVal, dstVal, srcVal, ctlWord, isFirst, isLast, notLast, progCtlV, progImmV, shrQuotV, isPc, isDstL, muxDst, muxSrc, ef3OneMinus]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.append_assoc, List.map_append]
    have hc7 : ∀ t : EF3, EF3.mul t (EF3.sq t) = EF3.mul (EF3.sq t) t := fun t => mv3_air_ef3_mul_comm t (EF3.sq t)
    simp only [EF3.oneMinus, EF3.scale, fMul, ef3Scale, hc7]
  dsimp only at h6
  rw [hVmEqSpec] at h6
  exact rt_cast_cost (by decide)
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h1 h2a) h2a5) h2b) h4) h3a) h3b) h3c) h5) h4D) h5E) h6)

/-- **Combined 84-Constraint Master Theorem (`EVAL_AIR` + `ROLE_HEAD` 22-Digit Loop):**
    Running `mv3FnOps_83` (`EVAL_AIR`, 985 ops) to produce `airV` and feeding `encodeEF3_24 airV`
    + `dig` (528 B) into `mv3DigitLoop_ops` (`mv3FnBody_87.extract 361 431`, 47 ops) produces
    the **exact canonical 84-constraint Horner polynomial** `evalMinivmV3Air84Spec`! -/
theorem cert_mv3_evalAir_and_digitLoop
    (rZc next col dig prog320 stateIn stateOut : ByteArray) (alpha : EF3)
    (halphaC : alpha.canonical)
    (hsoSz : stateOut.size = 32) (hsiSz : stateIn.size = 32) (hprogSz : prog320.size = 320)
    (hdigSz : dig.size = 528) (hcolSz : col.size = 768) (hnextSz : next.size = 264) (hrSz : rZc.size = 168)
    (hdigC : ∀ i < 22, (decodeEF3_24 (dig.extract (24 * i) (24 * (i + 1)))).canonical)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical)
    (hnextC : ∀ i < 11, (decodeEF3_24 (next.extract (24 * i) (24 * (i + 1)))).canonical)
    (hrC : ∀ i < 7, (decodeEF3_24 (rZc.extract (24 * i) (24 * (i + 1)))).canonical)
    (hprogImmC : ∀ k < 32, FpCanon (readU64LEInt prog320 (64 + 8 * k)))
    (hsiC : ∀ k < 4, FpCanon (readU64LEInt stateIn (8 * k)))
    (hsoC : ∀ k < 4, FpCanon (readU64LEInt stateOut (8 * k))) :
    let air62 := evalMinivmV3Air62Spec (decodeEF3List rZc 7) (decodeEF3List col 32)
                   (decodeEF3List dig 22) (decodeEF3List next 11) prog320 stateIn stateOut alpha
    let air84 := evalMinivmV3Air84Spec (decodeEF3List rZc 7) (decodeEF3List col 32)
                   (decodeEF3List dig 22) (decodeEF3List next 11) prog320 stateIn stateOut alpha
    air62.canonical ∧ air84.canonical ∧
    (∀ tx idx cfg fn rest alt cs ctrl,
      OkCfg cfg → HasMiniVmV3Table fn → executionIsActive ctrl = true →
      RunsTo 30384
        { ops := mv3FnOps_83, ip := 0, codeSep := cs,
          stack := encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 ::
                   stateOut :: stateIn :: prog320 :: dig :: col :: next :: rZc :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_83, ip := mv3FnOps_83.size, codeSep := cs,
          stack := encodeScriptNum air62.c2 :: encodeScriptNum air62.c1 :: encodeScriptNum air62.c0 :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) ∧
    (∀ tx idx cfg fn rest alt cs ctrl,
      OkCfg cfg → HasMiniVmV3Table fn → executionIsActive ctrl = true →
      RunsTo 4704
        { ops := mv3DigitLoop_ops, ip := 0, codeSep := cs,
          stack := encodeEF3_24 air62 :: dig ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                   encodeScriptNum (colsk alpha).1 :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3DigitLoop_ops, ip := mv3DigitLoop_ops.size, codeSep := cs,
          stack := encodeScriptNum (pack17 air84) ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                   encodeScriptNum (colsk alpha).1 :: rest,
          altStack := ((decodeEF3List dig 22).reverse.map (fun x => encodeScriptNum (pack17 x))) ++ alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) := by
  dsimp only
  have hhornerC : ∀ l : List EF3, (ef3Horner alpha l).canonical := by
    intro l; unfold ef3Horner
    have hgen : ∀ (xs : List EF3) (init : EF3), init.canonical → (xs.foldl (fun a c => EF3.add (EF3.mul a alpha) c) init).canonical := by
      intro xs; induction xs with
      | nil => intro init hi; exact hi
      | cons _ _ ih => intro init _; exact ih _ (mv2_ef3_add_canon _ _)
    exact hgen l EF3.zero mv2_ef3_zero_canon
  have hair62C : (evalMinivmV3Air62Spec (decodeEF3List rZc 7) (decodeEF3List col 32)
      (decodeEF3List dig 22) (decodeEF3List next 11) prog320 stateIn stateOut alpha).canonical := hhornerC _
  have hair84C : (evalMinivmV3Air84Spec (decodeEF3List rZc 7) (decodeEF3List col 32)
      (decodeEF3List dig 22) (decodeEF3List next 11) prog320 stateIn stateOut alpha).canonical := hhornerC _
  have hdigMapEq : (decodeEF3List dig 22).map digitChkEF3 =
      (List.range 22).map (fun i => digitChkEF3 (ef3Get (decodeEF3List dig 22) i)) := by
    apply List.ext_getElem
    · simp [mv2_decodeEF3List_length]
    · intro i h1 h2
      have hi : i < 22 := by simp [mv2_decodeEF3List_length] at h1; exact h1
      simp only [List.getElem_map, List.getElem_range, ef3Get, List.getD_eq_getElem?_getD,
                 List.getElem?_eq_getElem (by rw [mv2_decodeEF3List_length dig 22]; exact hi), Option.getD_some]
  have hfold84 :
      ((decodeEF3List dig 22).map digitChkEF3).foldl (fun a c => EF3.add (EF3.mul a alpha) c)
        (evalMinivmV3Air62Spec (decodeEF3List rZc 7) (decodeEF3List col 32)
          (decodeEF3List dig 22) (decodeEF3List next 11) prog320 stateIn stateOut alpha) =
      evalMinivmV3Air84Spec (decodeEF3List rZc 7) (decodeEF3List col 32)
        (decodeEF3List dig 22) (decodeEF3List next 11) prog320 stateIn stateOut alpha := by
    unfold evalMinivmV3Air84Spec evalMinivmV3Air62Spec minivmV3Air84ConstraintsEF3 ef3Horner
    rw [List.foldl_append, hdigMapEq]
  refine ⟨hair62C, hair84C, ?_, ?_⟩
  · intro tx idx cfg fn rest alt cs ctrl hcfg htbl hact
    exact cert_mv3_fn83_EVAL_AIR tx idx cfg fn _ alt _ _ alt fn
      ⟨hcfg, htbl, rfl, rfl, rfl, alpha, stateOut, stateIn, prog320, dig, col, next, rZc, rest,
       halphaC, hsoSz, hsiSz, hprogSz, hdigSz, hcolSz, hnextSz, hrSz, hdigC, hcolC, hnextC, hrC,
       hprogImmC, hsiC, hsoC, rfl, rfl⟩ cs ctrl hact
  · intro tx idx cfg fn rest alt cs ctrl hcfg htbl hact
    rw [← hfold84]
    exact cert_mv3_digitLoop tx idx cfg fn _ alt _ _ _ fn
      ⟨hcfg, htbl, rfl, rfl, alpha, _, dig, rest, halphaC, hair62C, hdigSz, hdigC, rfl, rfl, rfl⟩ cs ctrl hact

end CashVM.MiniVmV3Cert
