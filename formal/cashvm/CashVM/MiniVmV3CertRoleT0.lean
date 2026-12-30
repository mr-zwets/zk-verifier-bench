import CashVM.MiniVmV3CertRoleT0Part1

/-!
# CashVM.MiniVmV3CertRoleT0

Part 2 & master zero-`sorry` Lean 4 bytecode certification of shipped `mv3FnBody_89`
(`ROLE_T0`, 245 ops, Inputs 2 & 3 of `minivm-v3`):
- Phases 6–8 (`ip = 140..245`): hoisted `alphas0`, `FOLD_T0_BASE_K6` (`fn60`) + `UNPK_SK` (`fn58`),
  `READ_HEAD_EVAL_SLICE` (`fn0`, `@4152..7224`) + `PACK_FP` (`fn61`) + `FINAL_EVAL` (`fn62`) +
  `MUL_MOD_P` (`fn34`) + `MULF` (`fn40`) + stack drain
- **`cert_mv3_fn89_ROLE_T0`** (exact cost `5324 + 4135 * m + merklePrunedCost ...`)
- **`cert_mv3_roleT0_checked_zero_pad_iff`** (bidirectional `iff`)

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV3Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec CashVM.MiniVmV2Cert
open CashVM.MiniVmV3Bytes CashVM.MiniVmV3Decode CashVM.MiniVmV3Spec

/-- Exact CashVM step cost of shipped `minivm-v3` `ROLE_T0` (`mv3FnBody_89`). -/
def mv3RoleT0Cost (qShard leaves sibs : ByteArray) (m : Nat) : Nat :=
  5324 + 4135 * m + merklePrunedCost 19 (roleT0MerkleLeaves qShard leaves 0 m) sibs

/-- Transaction-indexed step cost of `minivm-v3` `ROLE_T0` (`mv3FnBody_89`). -/
def mv3RoleT0CostOf (tx : Tx) (idx : Nat) (sibs leaves : ByteArray) : Nat :=
  match tx.inputs[0]? with
  | none => 0
  | some inp0 =>
    let shared := inp0.unlockingBytecode.extract 7571 inp0.unlockingBytecode.size
    let qCount := decodeNatLE (shared.extract 776 777).data.toList
    let qAll := shared.extract 777 (777 + 4 * qCount)
    let qShard := if idx = 2 then qAll.extract 0 36 else qAll.extract 36 (4 * qCount)
    let m := if idx = 2 then 9 else qCount - 9
    mv3RoleT0Cost qShard leaves sibs m


/-! ## Section 7: Phase 6 (Unpack `alphas0` into 14 Hoisted Kronecker Items + Loop 4) -/

private def hoistedAlphas (a0 a1 a2 a3 a4 a5 : EF3) : List ByteArray :=
  [encodeScriptNum (colsk a5).2.2, encodeScriptNum (colsk a5).2.1, encodeScriptNum (colsk a5).1,
   encodeScriptNum (colsk a4).2.2, encodeScriptNum (colsk a4).2.1, encodeScriptNum (colsk a4).1,
   encodeScriptNum (colsk a3).2.2, encodeScriptNum (colsk a3).2.1, encodeScriptNum (colsk a3).1,
   encodeScriptNum (colsk a2).2.2, encodeScriptNum (colsk a2).2.1, encodeScriptNum (colsk a2).1,
   encodeScriptNum (pack17 a1), encodeScriptNum (pack17 a0)]

private theorem mv3_fn89_loop4_step (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (rest alt : List ByteArray)
    (buf : ByteArray) (k : Nat)
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (hact : executionIsActive ctrl = true)
    (hkLe : k ≤ 4) (hbufSz : buf.size = 24 * (k + 1))
    (hcan : (decodeEF3_24 (buf.extract 0 24)).canonical) :
    let a := decodeEF3_24 (buf.extract 0 24)
    let rem := buf.extract 24 buf.size
    RunsTo 83
      { ops := mv3FnOps_89, ip := 160, codeSep := cs,
        stack := buf :: rest, altStack := alt,
        controlStack := .loop 159 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 170, codeSep := cs,
        stack := encodeBool ((24 * k) == 0) :: rem ::
                 encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: rest,
        altStack := alt, controlStack := .loop 159 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hact1 : executionIsActive (.loop 159 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk42 := mv3_t0_lk_small htbl 9 0x09 mv3FnBody_42 mv3_t0_enc_9 mv3FnLookup_42
  have hlk50 := mv3FnLookup_of_hasTable htbl mv3FnLookup_50
  have hchSz : (buf.extract 0 24).size = 24 := by
    rw [ba_size_extract buf 0 24 (by omega)]; omega
  have hremSz : (buf.extract 24 buf.size).data.size = 24 * k := by
    change (buf.extract 24 buf.size).size = 24 * k
    rw [ba_size_extract buf 24 buf.size (by omega)]; omega
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 49 + (1 + (1 + (1 + 0)))))))))) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (ip89 160 (by decide)) (by rw [mv3Fn89_op_c4 0 (by decide)]; rfl) (by decide) (by decide)
  rw [← enc_24]
  apply rt_split hcfg hact1 (ip89 161 (by decide)) (by rw [mv3Fn89_op_c4 1 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by omega)
  apply rt_toAlt hact1 (ip89 162 (by decide)) (by rw [mv3Fn89_op_c4 2 (by decide)]; rfl)
  apply rt_smallInt 9 hact1 (ip89 163 (by decide)) (by rw [mv3Fn89_op_c4 3 (by decide)]; rfl)
  apply rt_invoke cert_mv3_fn42_UNP_EF hact1 (ip89 164 (by decide)) (by rw [mv3Fn89_op_c4 4 (by decide)]; rfl) hlk42 decode_mv3FnBody_42
    ⟨hcfg, rfl, rfl, rfl, buf.extract 0 24, rest, hchSz, hcan, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact1 (ip89 165 (by decide)) (by rw [mv3Fn89_op_c4 5 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn50_COLSK hact1 (ip89 166 (by decide)) (by rw [mv3Fn89_op_c4 6 (by decide)]; rfl) hlk50 decode_mv3FnBody_50
    ⟨hcfg, htbl, rfl, rfl, rfl, decodeEF3_24 (buf.extract 0 24), rest, hcan, rfl, rfl⟩
  apply rt_fromAlt hact1 (ip89 167 (by decide)) (by rw [mv3Fn89_op_c4 7 (by decide)]; rfl)
  apply rt_size hact1 (ip89 168 (by decide)) (by rw [mv3Fn89_op_c4 8 (by decide)]; rfl)
  rw [hremSz]
  apply rt_not hcfg hact1 (ip89 169 (by decide)) (by rw [mv3Fn89_op_c4 9 (by decide)]; rfl) (fitsNum_small (24 * k) (by omega))
  rw [encodeNotInt_nat (24 * k)]
  exact runsTo_refl _

private theorem mv3_fn89_phase6 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (rest alt : List ByteArray)
    (shared : ByteArray) (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn)
    (hact : executionIsActive ctrl = true) (hshGe : 176 ≤ shared.size)
    (ha0 : (roleT0Alpha shared 0).canonical) (ha1 : (roleT0Alpha shared 1).canonical)
    (ha2 : (roleT0Alpha shared 2).canonical) (ha3 : (roleT0Alpha shared 3).canonical)
    (ha4 : (roleT0Alpha shared 4).canonical) (ha5 : (roleT0Alpha shared 5).canonical) :
    RunsTo 415
      { ops := mv3FnOps_89, ip := 140, codeSep := cs,
        stack := rest, altStack := shared.extract 32 176 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 172, codeSep := cs,
        stack := hoistedAlphas (roleT0Alpha shared 0) (roleT0Alpha shared 1)
                   (roleT0Alpha shared 2) (roleT0Alpha shared 3)
                   (roleT0Alpha shared 4) (roleT0Alpha shared 5) ++ rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk42 := mv3_t0_lk_small htbl 9 0x09 mv3FnBody_42 mv3_t0_enc_9 mv3FnLookup_42
  have hlk27 := mv3FnLookup_of_hasTable htbl mv3FnLookup_27
  let al := shared.extract 32 176
  let a0 := roleT0Alpha shared 0; let a1 := roleT0Alpha shared 1
  let a2 := roleT0Alpha shared 2; let a3 := roleT0Alpha shared 3
  let a4 := roleT0Alpha shared 4; let a5 := roleT0Alpha shared 5
  have halSz : al.size = 144 := by rw [ba_size_extract shared 32 176 (by omega)]; omega
  have hex : ∀ s len : Nat, s + len ≤ 144 → al.extract s (s + len) = shared.extract (32 + s) (32 + s + len) :=
    fun s len hle => ba_extract_extract shared 32 176 s len (by omega) (by omega)
  have hsliceTail : ∀ s : Nat, s ≤ 144 → (al.extract s 144).size = 144 - s := fun s hs => by
    rw [ba_size_extract al s 144 (by omega)]; omega
  have hsliceHead : ∀ s : Nat, s + 24 ≤ 144 → (al.extract s 144).extract 0 24 = shared.extract (32 + s) (32 + s + 24) := by
    intro s hs
    have h1 := ba_extract_extract al s 144 0 24 (by omega) (by omega)
    rw [Nat.add_zero] at h1
    rw [h1]; exact hex s 24 hs
  have hsliceNext : ∀ s : Nat, s + 24 ≤ 144 →
      (al.extract s 144).extract 24 (al.extract s 144).size = al.extract (s + 24) 144 := by
    intro s hs
    rw [hsliceTail s (by omega)]
    have h1 := ba_extract_extract al s 144 24 (144 - (s + 24)) (by omega) (by omega)
    rw [show 24 + (144 - (s + 24)) = 144 - s by omega, show s + 24 + (144 - (s + 24)) = 144 by omega] at h1
    exact h1
  have hfits47 : ∀ a : EF3, a.canonical →
      FitsNum a.c1 ∧ FitsNum a.c2 ∧ FitsNum (a.c2 * B136) ∧
      FitsNum (a.c1 + a.c2 * B136) ∧ FitsNum ((a.c1 + a.c2 * B136) * B136) ∧
      FitsNum (a.c0 + (a.c1 + a.c2 * B136) * B136) := by
    intro a ha
    have h1 : FitsNum a.c1 := fitsNum_canon ha.2.1
    have h2 : FitsNum a.c2 := fitsNum_canon ha.2.2
    have h3 : FitsNum (a.c2 * B136) :=
      fitsNum_of_nonneg_lt (bound := P * B136) (Int.mul_nonneg ha.2.2.1 (by decide))
        (Int.mul_lt_mul_of_pos_right ha.2.2.2 (by decide)) (by decide)
    have h4 : FitsNum (a.c1 + a.c2 * B136) :=
      fitsNum_of_nonneg_lt (bound := P + P * B136)
        (Int.add_nonneg ha.2.1.1 (Int.mul_nonneg ha.2.2.1 (by decide)))
        (by have := ha.2.1.2; have := Int.mul_lt_mul_of_pos_right ha.2.2.2 (by decide : (0 : Int) < B136); omega) (by decide)
    have h5 : FitsNum ((a.c1 + a.c2 * B136) * B136) :=
      fitsNum_of_nonneg_lt (bound := (P + P * B136) * B136)
        (Int.mul_nonneg (Int.add_nonneg ha.2.1.1 (Int.mul_nonneg ha.2.2.1 (by decide))) (by decide))
        (Int.mul_lt_mul_of_pos_right
          (by have := ha.2.1.2; have := Int.mul_lt_mul_of_pos_right ha.2.2.2 (by decide : (0 : Int) < B136); omega) (by decide)) (by decide)
    have h6 : FitsNum (a.c0 + (a.c1 + a.c2 * B136) * B136) := by
      rw [pack17_eq_horner a]
      exact packedBound_fitsNum (by decide) (pack17_packedBound a ha)
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hf0 := hfits47 a0 ha0
  have hf1 := hfits47 a1 ha1
  have hPre : RunsTo 78
      { ops := mv3FnOps_89, ip := 140, codeSep := cs,
        stack := rest, altStack := al :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 160, codeSep := cs,
        stack := al.extract 48 144 :: encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: rest,
        altStack := alt, controlStack := .loop 159 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 5 + (1 + (1 +
        (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 5 + (1 + (1 + 1))))))))))))))))))) (by decide)
    apply rt_fromAlt hact (ip89 140 (by decide)) (by rw [mv3Fn89_op_c3 20 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip89 141 (by decide)) (by rw [mv3Fn89_op_c3 21 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_24]
    apply rt_split hcfg hact (ip89 142 (by decide)) (by rw [mv3Fn89_op_c3 22 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by omega)
    rw [halSz, show al.extract 0 24 = shared.extract 32 56 from hex 0 24 (by decide)]
    apply rt_swap hact (ip89 143 (by decide)) (by rw [mv3Fn89_op_c3 23 (by decide)]; rfl)
    apply rt_smallInt 9 hact (ip89 144 (by decide)) (by rw [mv3Fn89_op_c3 24 (by decide)]; rfl)
    apply rt_invoke cert_mv3_fn42_UNP_EF hact (ip89 145 (by decide)) (by rw [mv3Fn89_op_c3 25 (by decide)]; rfl) hlk42 decode_mv3FnBody_42
      ⟨hcfg, rfl, rfl, rfl, shared.extract 32 56, al.extract 24 144 :: rest,
       by rw [ba_size_extract shared 32 56 (by omega)]; omega, ha0, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip89 146 (by decide)) (by rw [mv3Fn89_op_c3 26 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn27_PACK17_HORNER_PART hact (ip89 147 (by decide)) (by rw [mv3Fn89_op_c3 27 (by decide)]; rfl) hlk27 decode_mv3FnBody_27
      ⟨hcfg, rfl, rfl, rfl, a0.c1, a0.c2, encodeScriptNum a0.c0 :: al.extract 24 144 :: rest,
       hf0.1, hf0.2.1, hf0.2.2.1, hf0.2.2.2.1, hf0.2.2.2.2.1, rfl, rfl⟩
    apply rt_add hcfg hact (ip89 148 (by decide)) (by rw [mv3Fn89_op_c3 28 (by decide)]; rfl)
      (fitsNum_canon ha0.1) hf0.2.2.2.2.1 hf0.2.2.2.2.2
    rw [pack17_eq_horner a0]
    apply rt_swap hact (ip89 149 (by decide)) (by rw [mv3Fn89_op_c3 29 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip89 150 (by decide)) (by rw [mv3Fn89_op_c3 30 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_24]
    apply rt_split hcfg hact (ip89 151 (by decide)) (by rw [mv3Fn89_op_c3 31 (by decide)]; rfl)
      (fitsNum_small 24 (by decide)) (by rw [hsliceTail 24 (by decide)]; decide)
    rw [hsliceHead 24 (by decide), hsliceNext 24 (by decide)]
    apply rt_swap hact (ip89 152 (by decide)) (by rw [mv3Fn89_op_c3 32 (by decide)]; rfl)
    apply rt_smallInt 9 hact (ip89 153 (by decide)) (by rw [mv3Fn89_op_c3 33 (by decide)]; rfl)
    apply rt_invoke cert_mv3_fn42_UNP_EF hact (ip89 154 (by decide)) (by rw [mv3Fn89_op_c3 34 (by decide)]; rfl) hlk42 decode_mv3FnBody_42
      ⟨hcfg, rfl, rfl, rfl, shared.extract 56 80, al.extract 48 144 :: encodeScriptNum (pack17 a0) :: rest,
       by rw [ba_size_extract shared 56 80 (by omega)]; omega, ha1, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip89 155 (by decide)) (by rw [mv3Fn89_op_c3 35 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn27_PACK17_HORNER_PART hact (ip89 156 (by decide)) (by rw [mv3Fn89_op_c3 36 (by decide)]; rfl) hlk27 decode_mv3FnBody_27
      ⟨hcfg, rfl, rfl, rfl, a1.c1, a1.c2, encodeScriptNum a1.c0 :: al.extract 48 144 :: encodeScriptNum (pack17 a0) :: rest,
       hf1.1, hf1.2.1, hf1.2.2.1, hf1.2.2.2.1, hf1.2.2.2.2.1, rfl, rfl⟩
    apply rt_add hcfg hact (ip89 157 (by decide)) (by rw [mv3Fn89_op_c3 37 (by decide)]; rfl)
      (fitsNum_canon ha1.1) hf1.2.2.2.2.1 hf1.2.2.2.2.2
    rw [pack17_eq_horner a1]
    apply rt_swap hact (ip89 158 (by decide)) (by rw [mv3Fn89_op_c3 38 (by decide)]; rfl)
    exact runsTo_begin _ rfl hact (ip89 159 (by decide)) (by rw [mv3Fn89_op_c3 39 (by decide)]; rfl)
  -- Unroll the 4 fixed Loop 4 iterations for a2, a3, a4, a5!
  let stk0 := encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: rest
  let stk1 := encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 :: stk0
  let stk2 := encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 :: stk1
  let stk3 := encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 :: stk2
  let stk4 := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 :: stk3
  have hIter2 := mv3_fn89_loop4_step tx idx cfg fn cs ctrl stk0 alt (al.extract 48 144) 3 hcfg htbl hact (by decide)
    (hsliceTail 48 (by decide)) (by rw [hsliceHead 48 (by decide)]; exact ha2)
  dsimp only at hIter2; rw [hsliceHead 48 (by decide), hsliceNext 48 (by decide)] at hIter2
  have hC2 := runsTo_until_continue
    { ops := mv3FnOps_89, ip := 170, codeSep := cs, stack := encodeBool false :: al.extract 72 144 :: stk1,
      altStack := alt, controlStack := .loop 159 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    159 ctrl (encodeBool false) _ rfl hact (ip89 170 (by decide)) (by rw [mv3Fn89_op_c4 10 (by decide)]; rfl) rfl rfl rfl
  have hIter3 := mv3_fn89_loop4_step tx idx cfg fn cs ctrl stk1 alt (al.extract 72 144) 2 hcfg htbl hact (by decide)
    (hsliceTail 72 (by decide)) (by rw [hsliceHead 72 (by decide)]; exact ha3)
  dsimp only at hIter3; rw [hsliceHead 72 (by decide), hsliceNext 72 (by decide)] at hIter3
  have hC3 := runsTo_until_continue
    { ops := mv3FnOps_89, ip := 170, codeSep := cs, stack := encodeBool false :: al.extract 96 144 :: stk2,
      altStack := alt, controlStack := .loop 159 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    159 ctrl (encodeBool false) _ rfl hact (ip89 170 (by decide)) (by rw [mv3Fn89_op_c4 10 (by decide)]; rfl) rfl rfl rfl
  have hIter4 := mv3_fn89_loop4_step tx idx cfg fn cs ctrl stk2 alt (al.extract 96 144) 1 hcfg htbl hact (by decide)
    (hsliceTail 96 (by decide)) (by rw [hsliceHead 96 (by decide)]; exact ha4)
  dsimp only at hIter4; rw [hsliceHead 96 (by decide), hsliceNext 96 (by decide)] at hIter4
  have hC4 := runsTo_until_continue
    { ops := mv3FnOps_89, ip := 170, codeSep := cs, stack := encodeBool false :: al.extract 120 144 :: stk3,
      altStack := alt, controlStack := .loop 159 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    159 ctrl (encodeBool false) _ rfl hact (ip89 170 (by decide)) (by rw [mv3Fn89_op_c4 10 (by decide)]; rfl) rfl rfl rfl
  have hIter5 := mv3_fn89_loop4_step tx idx cfg fn cs ctrl stk3 alt (al.extract 120 144) 0 hcfg htbl hact (by decide)
    (hsliceTail 120 (by decide)) (by rw [hsliceHead 120 (by decide)]; exact ha5)
  dsimp only at hIter5; rw [hsliceHead 120 (by decide), hsliceNext 120 (by decide)] at hIter5
  have hE5 := runsTo_until_exit
    { ops := mv3FnOps_89, ip := 170, codeSep := cs, stack := encodeBool true :: al.extract 144 144 :: stk4,
      altStack := alt, controlStack := .loop 159 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    159 ctrl (encodeBool true) _ rfl hact (ip89 170 (by decide)) (by rw [mv3Fn89_op_c4 10 (by decide)]; rfl) rfl rfl rfl
  have hDrop := step1_drop
    { ops := mv3FnOps_89, ip := 171, codeSep := cs, stack := al.extract 144 144 :: stk4,
      altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    (al.extract 144 144) stk4 rfl hact (ip89 171 (by decide)) (by rw [mv3Fn89_op_c4 11 (by decide)]; rfl) rfl
  have hL2 := runsTo_trans hIter2 hC2
  have hL3 := runsTo_trans hIter3 hC3
  have hL4 := runsTo_trans hIter4 hC4
  have hL5 := runsTo_trans (runsTo_trans hIter5 hE5) hDrop
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPre hL2) hL3) hL4) hL5)

/-! ## Section 8: Phase 7 (Loop 5 `FOLD_T0_BASE_K6` `fn 102` + `UNPK_SK` `fn 4`) -/

/-- AltStack encoding of folded query results `[(u, f), ...]`: `u :: f.c0 :: f.c1 :: f.c2 :: ...`. -/
private def encodeFoldedAlt : List (Int × EF3) → List ByteArray
  | [] => []
  | (u, f) :: rest =>
    encodeScriptNum u :: encodeScriptNum f.c0 :: encodeScriptNum f.c1 :: encodeScriptNum f.c2 :: encodeFoldedAlt rest

private def foldPairItem (a0 a1 a2 a3 a4 a5 : EF3) (p : ByteArray × Int) : Int × EF3 :=
  ((p.2 ^ 64) % P, foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 p.1 p.2)

private theorem mv3_fn89_loop5 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (baseRest : List ByteArray)
    (a0 a1 a2 a3 a4 a5 : EF3)
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (hact : executionIsActive ctrl = true)
    (ha0 : a0.canonical) (ha1 : a1.canonical) (ha2 : a2.canonical)
    (ha3 : a3.canonical) (ha4 : a4.canonical) (ha5 : a5.canonical) :
    ∀ (xs : List (ByteArray × Int)) (altAcc : List ByteArray),
      xs ≠ [] →
      (∀ p ∈ xs, p.1.size = 512 ∧ (∀ j < 64, FpCanon (readU64LE p.1 (8 * j))) ∧ 0 < p.2 ∧ p.2 < P) →
      RunsTo (2807 * xs.length)
        { ops := mv3FnOps_89, ip := 175, codeSep := cs,
          stack := hoistedAlphas a0 a1 a2 a3 a4 a5 ++ (mv3EncodePairsStk xs ++ ByteArray.empty :: baseRest),
          altStack := altAcc, controlStack := .loop 174 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_89, ip := 198, codeSep := cs,
          stack := hoistedAlphas a0 a1 a2 a3 a4 a5 ++ (ByteArray.empty :: baseRest),
          altStack := encodeFoldedAlt (xs.reverse.map (foldPairItem a0 a1 a2 a3 a4 a5)) ++ altAcc,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 174 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk60 := mv3FnLookup_of_hasTable htbl mv3FnLookup_60
  have hlk58 := mv3_t0_lk_small htbl 7 0x07 mv3FnBody_58 mv3_t0_enc_7 mv3FnLookup_58
  let H := hoistedAlphas a0 a1 a2 a3 a4 a5
  have hHlen : H.length = 14 := rfl
  intro xs
  induction xs with
  | nil => intro _ hne; exact absurd rfl hne
  | cons p tl ih =>
    intro altAcc _ hvalid
    rcases p with ⟨leaf, ybi⟩
    have hpv := hvalid (leaf, ybi) (List.mem_cons_self)
    rcases hpv with ⟨hleafSz, hleafCan, hybiPos, hybiLt⟩
    have hybiC : FpCanon ybi := ⟨by omega, hybiLt⟩
    let res := foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 leaf ybi
    have hpb := foldT0BaseK6Spec_packedBound a0 a1 a2 a3 a4 a5 leaf ybi ha2 ha3 ha4 ha5 hleafSz hleafCan
    have hunp := unpack17_foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 leaf ybi ha2 ha3 ha4 ha5 hleafSz hleafCan
    have huEq := foldT0BaseK6Spec_u_eq_pow64 a0 a1 a2 a3 a4 a5 leaf ybi
    rcases hpb with ⟨x0, x1, x2, hx0, hx1, hx2, hres1Eq⟩
    have hMlt : 109 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
    have h256_17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
    have hx0' : x0 < 128 * 256 ^ 16 := by omega
    have hx1' : x1 < 128 * 256 ^ 16 := by omega
    have hx2' : x2 < 128 * 256 ^ 16 := by omega
    have hEF : EF3.mk (Int.ofNat x0 % P) (Int.ofNat x1 % P) (Int.ofNat x2 % P) =
        foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 leaf ybi := by
      rw [← hunp, hres1Eq]
      exact (unpack17_of_packed (by omega) (by omega) (by omega)).symm
    let f := foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 leaf ybi
    have hf0 : Int.ofNat x0 % P = f.c0 := congrArg EF3.c0 hEF
    have hf1 : Int.ofNat x1 % P = f.c1 := congrArg EF3.c1 hEF
    have hf2 : Int.ofNat x2 % P = f.c2 := congrArg EF3.c2 hEF
    let tailStk := mv3EncodePairsStk tl ++ ByteArray.empty :: baseRest
    have hrm1 : removeAt 15 (H ++ (encodeScriptNum ybi :: leaf :: tailStk)) =
        some (leaf, H ++ (encodeScriptNum ybi :: tailStk)) :=
      removeAt_append_right 14 H (encodeScriptNum ybi :: leaf :: tailStk) 1 leaf (encodeScriptNum ybi :: tailStk) hHlen rfl
    have hrm2 : removeAt 15 (leaf :: (H ++ (encodeScriptNum ybi :: tailStk))) =
        some (encodeScriptNum ybi, leaf :: (H ++ tailStk)) := by
      change removeAt (14 + 1) ((leaf :: H) ++ (encodeScriptNum ybi :: tailStk)) =
             some (encodeScriptNum ybi, (leaf :: H) ++ tailStk)
      exact removeAt_append_right 15 (leaf :: H) (encodeScriptNum ybi :: tailStk) 0 (encodeScriptNum ybi) tailStk (by simp [hHlen]) rfl
    have hNextHead : ∃ topNext, tailStk = topNext :: tailStk.tail ∧
        (if tl = [] then topNext = ByteArray.empty else topNext.data.size ≠ 0) := by
      cases tl with
      | nil => exact ⟨ByteArray.empty, rfl, rfl⟩
      | cons p2 tl2 =>
        have hp2 := hvalid p2 (List.mem_cons_of_mem _ (List.mem_cons_self))
        exact ⟨encodeScriptNum p2.2, rfl, by simp only [List.cons_ne_nil, ↓reduceIte]; exact encodeScriptNum_pos_size_ne_zero p2.2 hp2.2.2.1⟩
    rcases hNextHead with ⟨topNext, htailEq, htopProp⟩
    have hpick14 : (H ++ tailStk)[14]? = some topNext := by
      rw [htailEq]; exact list_getElem_append_right_exact H (topNext :: tailStk.tail) hHlen topNext tailStk.tail
    have htopFit : FitsNum (Int.ofNat topNext.data.size) := by
      cases tl with
      | nil =>
        simp only [↓reduceIte] at htopProp; rw [htopProp]; exact fitsNum_small 0 (by decide)
      | cons p2 tl2 =>
        have hp2 := hvalid p2 (List.mem_cons_of_mem _ (List.mem_cons_self))
        have htopEq : topNext = encodeScriptNum p2.2 := by
          simp only [tailStk, mv3EncodePairsStk, List.cons_append] at htailEq
          exact (List.cons.inj htailEq).1.symm
        rw [htopEq]
        have hfit := fitsNum_canon (⟨by omega, hp2.2.2.2⟩ : FpCanon p2.2)
        have hsz : (encodeScriptNum p2.2).data.size ≤ 10000 := hfit
        exact fitsNum_small _ (by omega)
    have hBody : RunsTo 2806
        { ops := mv3FnOps_89, ip := 175, codeSep := cs,
          stack := H ++ (encodeScriptNum ybi :: leaf :: tailStk),
          altStack := altAcc, controlStack := .loop 174 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_89, ip := 197, codeSep := cs,
          stack := encodeBool (topNext.data.size == 0) :: (H ++ tailStk),
          altStack := encodeScriptNum ((ybi ^ 64) % P) :: encodeScriptNum f.c0 ::
                      encodeScriptNum f.c1 :: encodeScriptNum f.c2 :: altAcc,
          controlStack := .loop 174 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 2765 + (1 + (1 + (1 + 19 +
        (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))) (by decide)
      apply rt_smallInt 15 hact1 (ip89 175 (by decide)) (by rw [mv3Fn89_op_c4 15 (by decide)]; rfl)
      apply rt_roll hcfg hact1 (ip89 176 (by decide)) (by rw [mv3Fn89_op_c4 16 (by decide)]; rfl) (fitsNum_small 15 (by decide)) hrm1
      apply rt_smallInt 15 hact1 (ip89 177 (by decide)) (by rw [mv3Fn89_op_c4 17 (by decide)]; rfl)
      apply rt_roll hcfg hact1 (ip89 178 (by decide)) (by rw [mv3Fn89_op_c4 18 (by decide)]; rfl) (fitsNum_small 15 (by decide)) hrm2
      apply rt_push (.direct 1) (ByteArray.mk #[0x50]) hcfg hact1 (ip89 179 (by decide)) (by rw [mv3Fn89_op_c4 19 (by decide)]; rfl) (by decide) (by decide)
      have hFoldPair : foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 leaf ybi =
          (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)), (ybi ^ 64) % P) :=
        Prod.ext hres1Eq huEq
      apply rt_invoke (sout := encodeScriptNum ((ybi ^ 64) % P) :: encodeScriptNum (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) :: (H ++ tailStk))
        cert_mv3_fn60_FOLD_T0_BASE_K6 hact1 (ip89 180 (by decide)) (by rw [mv3Fn89_op_c4 20 (by decide)]; rfl) hlk60 decode_mv3FnBody_60
        ⟨hcfg, htbl, rfl, rfl, rfl, a0, a1, a2, a3, a4, a5, leaf, ybi, tailStk,
         ha0, ha1, ha2, ha3, ha4, ha5, hleafSz, hleafCan, hybiC, rfl,
         by exact congrArg (fun p => encodeScriptNum p.2 :: encodeScriptNum p.1 :: (H ++ tailStk)) hFoldPair.symm⟩
      apply rt_toAlt hact1 (ip89 181 (by decide)) (by rw [mv3Fn89_op_c4 21 (by decide)]; rfl)
      apply rt_smallInt 7 hact1 (ip89 182 (by decide)) (by rw [mv3Fn89_op_c4 22 (by decide)]; rfl)
      apply rt_invoke cert_mv3_fn58_UNPK_SK hact1 (ip89 183 (by decide)) (by rw [mv3Fn89_op_c4 23 (by decide)]; rfl) hlk58 decode_mv3FnBody_58
        ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, H ++ tailStk, hx0', hx1', hx2', rfl, rfl⟩
      rw [hf0, hf1, hf2]
      apply rt_fromAlt hact1 (ip89 184 (by decide)) (by rw [mv3Fn89_op_c4 24 (by decide)]; rfl)
      apply rt_swap hact1 (ip89 185 (by decide)) (by rw [mv3Fn89_op_c4 25 (by decide)]; rfl)
      apply rt_toAlt hact1 (ip89 186 (by decide)) (by rw [mv3Fn89_op_c4 26 (by decide)]; rfl)
      apply rt_swap hact1 (ip89 187 (by decide)) (by rw [mv3Fn89_op_c4 27 (by decide)]; rfl)
      apply rt_toAlt hact1 (ip89 188 (by decide)) (by rw [mv3Fn89_op_c4 28 (by decide)]; rfl)
      apply rt_swap hact1 (ip89 189 (by decide)) (by rw [mv3Fn89_op_c4 29 (by decide)]; rfl)
      apply rt_toAlt hact1 (ip89 190 (by decide)) (by rw [mv3Fn89_op_c4 30 (by decide)]; rfl)
      apply rt_toAlt hact1 (ip89 191 (by decide)) (by rw [mv3Fn89_op_c4 31 (by decide)]; rfl)
      apply rt_smallInt 14 hact1 (ip89 192 (by decide)) (by rw [mv3Fn89_op_c4 32 (by decide)]; rfl)
      apply rt_pick hcfg hact1 (ip89 193 (by decide)) (by rw [mv3Fn89_op_c4 33 (by decide)]; rfl) (fitsNum_small 14 (by decide)) hpick14
      apply rt_size hact1 (ip89 194 (by decide)) (by rw [mv3Fn89_op_c4 34 (by decide)]; rfl)
      apply rt_nip hact1 (ip89 195 (by decide)) (by rw [mv3Fn89_op_c4 35 (by decide)]; rfl)
      apply rt_not hcfg hact1 (ip89 196 (by decide)) (by rw [mv3Fn89_op_c4 36 (by decide)]; rfl) htopFit
      rw [encodeNotInt_nat topNext.data.size]
      exact runsTo_refl _
    cases tl with
    | nil =>
      simp only [↓reduceIte] at htopProp
      have hbt : (topNext.data.size == 0) = true := by rw [htopProp]; rfl
      rw [hbt] at hBody
      have hExit := runsTo_until_exit
        { ops := mv3FnOps_89, ip := 197, codeSep := cs,
          stack := encodeBool true :: (H ++ tailStk),
          altStack := encodeScriptNum ((ybi ^ 64) % P) :: encodeScriptNum f.c0 ::
                      encodeScriptNum f.c1 :: encodeScriptNum f.c2 :: altAcc,
          controlStack := .loop 174 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        174 ctrl (encodeBool true) _ rfl hact (ip89 197 (by decide)) (by rw [mv3Fn89_op_c4 37 (by decide)]; rfl) rfl rfl rfl
      simpa [tailStk, mv3EncodePairsStk, encodeFoldedAlt, foldPairItem, f] using
        rt_cast_cost (by omega) (runsTo_trans hBody hExit)
    | cons p2 tl2 =>
      simp only [List.cons_ne_nil, ↓reduceIte] at htopProp
      have hbf : (topNext.data.size == 0) = false := beq_false_of_ne htopProp
      rw [hbf] at hBody
      have hCont := runsTo_until_continue
        { ops := mv3FnOps_89, ip := 197, codeSep := cs,
          stack := encodeBool false :: (H ++ tailStk),
          altStack := encodeScriptNum ((ybi ^ 64) % P) :: encodeScriptNum f.c0 ::
                      encodeScriptNum f.c1 :: encodeScriptNum f.c2 :: altAcc,
          controlStack := .loop 174 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        174 ctrl (encodeBool false) _ rfl hact (ip89 197 (by decide)) (by rw [mv3Fn89_op_c4 37 (by decide)]; rfl) rfl rfl rfl
      have hRec := ih (encodeScriptNum ((ybi ^ 64) % P) :: encodeScriptNum f.c0 ::
                       encodeScriptNum f.c1 :: encodeScriptNum f.c2 :: altAcc)
        (List.cons_ne_nil p2 tl2) (fun q hq => hvalid q (List.mem_cons_of_mem _ hq))
      have hAltEq : encodeFoldedAlt ((p2 :: tl2).reverse.map (foldPairItem a0 a1 a2 a3 a4 a5)) ++
            (encodeScriptNum ((ybi ^ 64) % P) :: encodeScriptNum f.c0 ::
             encodeScriptNum f.c1 :: encodeScriptNum f.c2 :: altAcc) =
          encodeFoldedAlt (((leaf, ybi) :: p2 :: tl2).reverse.map (foldPairItem a0 a1 a2 a3 a4 a5)) ++ altAcc := by
        have hEA : ∀ u v : List (Int × EF3), encodeFoldedAlt (u ++ v) = encodeFoldedAlt u ++ encodeFoldedAlt v := by
          intro u v; induction u with
          | nil => rfl
          | cons q qs ihu => rcases q with ⟨uq, fq⟩; simp [encodeFoldedAlt, ihu]
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, hEA,
                   encodeFoldedAlt, foldPairItem, f, List.append_assoc, List.cons_append, List.nil_append]
      rw [hAltEq] at hRec
      exact rt_cast_cost (by simp; omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

private theorem mv3_fn89_phase7 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (baseRest alt : List ByteArray)
    (a0 a1 a2 a3 a4 a5 : EF3) (xs : List (ByteArray × Int))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (hact : executionIsActive ctrl = true)
    (ha0 : a0.canonical) (ha1 : a1.canonical) (ha2 : a2.canonical)
    (ha3 : a3.canonical) (ha4 : a4.canonical) (ha5 : a5.canonical)
    (hne : xs ≠ [])
    (hvalid : ∀ p ∈ xs, p.1.size = 512 ∧ (∀ j < 64, FpCanon (readU64LE p.1 (8 * j))) ∧ 0 < p.2 ∧ p.2 < P) :
    RunsTo (11 + 2807 * xs.length)
      { ops := mv3FnOps_89, ip := 172, codeSep := cs,
        stack := hoistedAlphas a0 a1 a2 a3 a4 a5 ++ (mv3EncodePairsStk xs ++ ByteArray.empty :: baseRest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 206, codeSep := cs,
        stack := baseRest,
        altStack := encodeFoldedAlt (xs.reverse.map (foldPairItem a0 a1 a2 a3 a4 a5)) ++ ByteArray.mk #[0x81] :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hPre : RunsTo 3
      { ops := mv3FnOps_89, ip := 172, codeSep := cs,
        stack := hoistedAlphas a0 a1 a2 a3 a4 a5 ++ (mv3EncodePairsStk xs ++ ByteArray.empty :: baseRest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 175, codeSep := cs,
        stack := hoistedAlphas a0 a1 a2 a3 a4 a5 ++ (mv3EncodePairsStk xs ++ ByteArray.empty :: baseRest),
        altStack := ByteArray.mk #[0x81] :: alt, controlStack := .loop 174 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 1)) (by decide)
    apply rt_op1Negate hact (ip89 172 (by decide)) (by rw [mv3Fn89_op_c4 12 (by decide)]; rfl)
    apply rt_toAlt hact (ip89 173 (by decide)) (by rw [mv3Fn89_op_c4 13 (by decide)]; rfl)
    exact runsTo_begin _ rfl hact (ip89 174 (by decide)) (by rw [mv3Fn89_op_c4 14 (by decide)]; rfl)
  have hLoop := mv3_fn89_loop5 tx idx cfg fn cs ctrl baseRest a0 a1 a2 a3 a4 a5 hcfg htbl hact
    ha0 ha1 ha2 ha3 ha4 ha5 xs (ByteArray.mk #[0x81] :: alt) hne hvalid
  have hPost : RunsTo 8
      { ops := mv3FnOps_89, ip := 198, codeSep := cs,
        stack := hoistedAlphas a0 a1 a2 a3 a4 a5 ++ (ByteArray.empty :: baseRest),
        altStack := encodeFoldedAlt (xs.reverse.map (foldPairItem a0 a1 a2 a3 a4 a5)) ++ ByteArray.mk #[0x81] :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 206, codeSep := cs,
        stack := baseRest,
        altStack := encodeFoldedAlt (xs.reverse.map (foldPairItem a0 a1 a2 a3 a4 a5)) ++ ByteArray.mk #[0x81] :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))) (by decide)
    unfold hoistedAlphas
    apply rt_2drop hact (ip89 198 (by decide)) (by rw [mv3Fn89_op_c4 38 (by decide)]; rfl)
    apply rt_2drop hact (ip89 199 (by decide)) (by rw [mv3Fn89_op_c4 39 (by decide)]; rfl)
    apply rt_2drop hact (ip89 200 (by decide)) (by rw [mv3Fn89_op_c5 0 (by decide)]; rfl)
    apply rt_2drop hact (ip89 201 (by decide)) (by rw [mv3Fn89_op_c5 1 (by decide)]; rfl)
    apply rt_2drop hact (ip89 202 (by decide)) (by rw [mv3Fn89_op_c5 2 (by decide)]; rfl)
    apply rt_2drop hact (ip89 203 (by decide)) (by rw [mv3Fn89_op_c5 3 (by decide)]; rfl)
    apply rt_2drop hact (ip89 204 (by decide)) (by rw [mv3Fn89_op_c5 4 (by decide)]; rfl)
    apply rt_drop hact (ip89 205 (by decide)) (by rw [mv3Fn89_op_c5 5 (by decide)]; rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

/-! ## Section 9: Phase 8 (`READ_HEAD_EVAL_SLICE`, `PACK_FP`, Loop 6 `FINAL_EVAL`, Loop 7 Drain, `OP_1`) -/

private theorem mv3_fn89_loop6 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (baseRest alt : List ByteArray)
    (aFinal : List EF3)
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (hact : executionIsActive ctrl = true)
    (hLen : aFinal.length = 128) (hCan : ∀ c ∈ aFinal, c.canonical) :
    let coeffStk := aFinal.reverse.map (fun c => encodeScriptNum (pack17 c))
    ∀ (ys : List (Int × EF3)),
      ys ≠ [] →
      (∀ y ∈ ys, FpCanon y.1 ∧ y.2.canonical ∧
        let fe := finalEvalSpec aFinal y.1
        EF3.scale y.2 ((fe.2 * INV_64) % P) = fe.1) →
      RunsTo (1187 * ys.length)
        { ops := mv3FnOps_89, ip := 211, codeSep := cs,
          stack := coeffStk ++ baseRest,
          altStack := encodeFoldedAlt ys ++ ByteArray.mk #[0x81] :: alt,
          controlStack := .loop 210 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_89, ip := 237, codeSep := cs,
          stack := coeffStk ++ baseRest,
          altStack := ByteArray.mk #[0x81] :: alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hact1 : executionIsActive (.loop 210 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk62 := mv3FnLookup_of_hasTable htbl mv3FnLookup_62
  have hlk34 := mv3FnLookup_of_hasTable htbl mv3FnLookup_34
  have hlk40 := mv3FnLookup_of_hasTable htbl mv3FnLookup_40
  have hinv64C : FpCanon INV_64 := by unfold FpCanon INV_64 P; decide
  let coeffStk := aFinal.reverse.map (fun c => encodeScriptNum (pack17 c))
  intro ys
  induction ys with
  | nil => intro hne; exact absurd rfl hne
  | cons y tl ih =>
    intro _ hvalid
    rcases y with ⟨u, f⟩
    have hy := hvalid (u, f) (List.mem_cons_self)
    rcases hy with ⟨huC, hfC, hEq⟩
    let e := (finalEvalSpec aFinal u).1
    let u127 := (finalEvalSpec aFinal u).2
    have hu127C : FpCanon u127 := fpCanon_of_emod (u ^ 127)
    have hmulFits := fitsNum_mul_canon u127 INV_64 hu127C hinv64C
    have htmod : Int.tmod (u127 * INV_64) P = (u127 * INV_64) % P :=
      tmod_eq_emod_of_nonneg _ _ (Int.mul_nonneg hu127C.1 hinv64C.1) (by decide)
    let sc := (u127 * INV_64) % P
    have hscC : FpCanon sc := fpCanon_of_emod _
    let g := EF3.scale f sc
    have hgC : g.canonical := ef3_scale_canonical f sc
    have hg0 : g.c0 = e.c0 := congrArg EF3.c0 hEq
    have hg1 : g.c1 = e.c1 := congrArg EF3.c1 hEq
    have hg2 : g.c2 = e.c2 := congrArg EF3.c2 hEq
    have hPeek : ∃ (peekVal : Int), FitsNum peekVal ∧
        encodeFoldedAlt tl ++ ByteArray.mk #[0x81] :: alt =
          encodeScriptNum peekVal :: (encodeFoldedAlt tl ++ ByteArray.mk #[0x81] :: alt).tail ∧
        (if tl = [] then peekVal < 0 else 0 ≤ peekVal) := by
      cases tl with
      | nil =>
        refine ⟨-1, fitsNum_of_natAbs_lt (-1) 1 (by decide) (by decide), ?_, by decide⟩
        simp [encodeFoldedAlt, enc_neg1]
      | cons y2 tl2 =>
        have hy2 := hvalid y2 (List.mem_cons_of_mem _ (List.mem_cons_self))
        exact ⟨y2.1, fitsNum_canon hy2.1, rfl, by simp [hy2.1.1]⟩
    rcases hPeek with ⟨peekVal, hpeekFit, hpeekEq, hpeekSign⟩
    have hBody : RunsTo 1186
        { ops := mv3FnOps_89, ip := 211, codeSep := cs,
          stack := coeffStk ++ baseRest,
          altStack := encodeScriptNum u :: encodeScriptNum f.c0 :: encodeScriptNum f.c1 :: encodeScriptNum f.c2 ::
                      (encodeFoldedAlt tl ++ ByteArray.mk #[0x81] :: alt),
          controlStack := .loop 210 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_89, ip := 236, codeSep := cs,
          stack := encodeBool (decide (peekVal < 0)) :: (coeffStk ++ baseRest),
          altStack := encodeFoldedAlt tl ++ ByteArray.mk #[0x81] :: alt,
          controlStack := .loop 210 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + 1143 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 3 +
        (1 + (1 + 15 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))) (by decide)
      apply rt_fromAlt hact1 (ip89 211 (by decide)) (by rw [mv3Fn89_op_c5 11 (by decide)]; rfl)
      apply rt_push (.direct 1) (ByteArray.mk #[0x52]) hcfg hact1 (ip89 212 (by decide)) (by rw [mv3Fn89_op_c5 12 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_mv3_fn62_FINAL_EVAL hact1 (ip89 213 (by decide)) (by rw [mv3Fn89_op_c5 13 (by decide)]; rfl) hlk62 decode_mv3FnBody_62
        ⟨hcfg, htbl, rfl, rfl, rfl, aFinal, u, baseRest, hLen, hCan, huC, rfl, rfl⟩
      apply rt_fromAlt hact1 (ip89 214 (by decide)) (by rw [mv3Fn89_op_c5 14 (by decide)]; rfl)
      apply rt_fromAlt hact1 (ip89 215 (by decide)) (by rw [mv3Fn89_op_c5 15 (by decide)]; rfl)
      apply rt_fromAlt hact1 (ip89 216 (by decide)) (by rw [mv3Fn89_op_c5 16 (by decide)]; rfl)
      apply rt_smallInt 6 hact1 (ip89 217 (by decide)) (by rw [mv3Fn89_op_c5 17 (by decide)]; rfl)
      apply rt_roll hcfg hact1 (ip89 218 (by decide)) (by rw [mv3Fn89_op_c5 18 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
      apply rt_push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb, 0x00])
        hcfg hact1 (ip89 219 (by decide)) (by rw [mv3Fn89_op_c5 19 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_inv64]
      apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact1 (ip89 220 (by decide)) (by rw [mv3Fn89_op_c5 20 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_mv3_fn34_MUL_MOD_P hact1 (ip89 221 (by decide)) (by rw [mv3Fn89_op_c5 21 (by decide)]; rfl) hlk34 decode_mv3FnBody_34
        ⟨hcfg, rfl, rfl, rfl, u127, INV_64, _, hu127C.1, hu127C.2, hinv64C.1, hinv64C.2, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact1 (ip89 222 (by decide)) (by rw [mv3Fn89_op_c5 22 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_mv3_fn40_MULF hact1 (ip89 223 (by decide)) (by rw [mv3Fn89_op_c5 23 (by decide)]; rfl) hlk40 decode_mv3FnBody_40
        ⟨hcfg, rfl, rfl, rfl, f, sc, encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: (coeffStk ++ baseRest),
         hfC, hscC, rfl, rfl⟩
      apply rt_smallInt 3 hact1 (ip89 224 (by decide)) (by rw [mv3Fn89_op_c5 24 (by decide)]; rfl)
      apply rt_roll hcfg hact1 (ip89 225 (by decide)) (by rw [mv3Fn89_op_c5 25 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
      apply rt_numEqVerify hcfg hact1 (ip89 226 (by decide)) (by rw [mv3Fn89_op_c5 26 (by decide)]; rfl)
        (fitsNum_canon hgC.2.2) (by rw [← hg2]; exact fitsNum_canon hgC.2.2) hg2
      apply rt_rot hact1 (ip89 227 (by decide)) (by rw [mv3Fn89_op_c5 27 (by decide)]; rfl)
      apply rt_numEqVerify hcfg hact1 (ip89 228 (by decide)) (by rw [mv3Fn89_op_c5 28 (by decide)]; rfl)
        (fitsNum_canon hgC.2.1) (by rw [← hg1]; exact fitsNum_canon hgC.2.1) hg1
      apply rt_numEqVerify hcfg hact1 (ip89 229 (by decide)) (by rw [mv3Fn89_op_c5 29 (by decide)]; rfl)
        (by rw [← hg0]; exact fitsNum_canon hgC.1) (fitsNum_canon hgC.1) hg0.symm
      rw [hpeekEq]
      apply rt_fromAlt hact1 (ip89 230 (by decide)) (by rw [mv3Fn89_op_c5 30 (by decide)]; rfl)
      apply rt_dup hact1 (ip89 231 (by decide)) (by rw [mv3Fn89_op_c5 31 (by decide)]; rfl)
      apply rt_push .op0 ByteArray.empty hcfg hact1 (ip89 232 (by decide)) (by rw [mv3Fn89_op_c5 32 (by decide)]; rfl) (by decide) (by decide)
      change RunsTo _ { ops := mv3FnOps_89, ip := 233, codeSep := cs,
                        stack := encodeScriptNum 0 :: encodeScriptNum peekVal :: encodeScriptNum peekVal :: (coeffStk ++ baseRest),
                        altStack := (encodeFoldedAlt tl ++ ByteArray.mk #[0x81] :: alt).tail,
                        controlStack := .loop 210 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
      apply rt_lt hcfg hact1 (ip89 233 (by decide)) (by rw [mv3Fn89_op_c5 33 (by decide)]; rfl)
        hpeekFit (fitsNum_small 0 (by decide))
      apply rt_swap hact1 (ip89 234 (by decide)) (by rw [mv3Fn89_op_c5 34 (by decide)]; rfl)
      apply rt_toAlt hact1 (ip89 235 (by decide)) (by rw [mv3Fn89_op_c5 35 (by decide)]; rfl)
      exact runsTo_refl _
    cases tl with
    | nil =>
      simp only [↓reduceIte] at hpeekSign
      have hbt : decide (peekVal < 0) = true := by simp [hpeekSign]
      rw [hbt] at hBody
      have hExit := runsTo_until_exit
        { ops := mv3FnOps_89, ip := 236, codeSep := cs,
          stack := encodeBool true :: (coeffStk ++ baseRest),
          altStack := ByteArray.mk #[0x81] :: alt,
          controlStack := .loop 210 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        210 ctrl (encodeBool true) _ rfl hact (ip89 236 (by decide)) (by rw [mv3Fn89_op_c5 36 (by decide)]; rfl) rfl rfl rfl
      exact rt_cast_cost (by simp) (runsTo_trans hBody hExit)
    | cons y2 tl2 =>
      simp only [List.cons_ne_nil, ↓reduceIte] at hpeekSign
      have hbf : decide (peekVal < 0) = false := by simp; omega
      rw [hbf] at hBody
      have hCont := runsTo_until_continue
        { ops := mv3FnOps_89, ip := 236, codeSep := cs,
          stack := encodeBool false :: (coeffStk ++ baseRest),
          altStack := encodeFoldedAlt (y2 :: tl2) ++ ByteArray.mk #[0x81] :: alt,
          controlStack := .loop 210 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        210 ctrl (encodeBool false) _ rfl hact (ip89 236 (by decide)) (by rw [mv3Fn89_op_c5 36 (by decide)]; rfl) rfl rfl rfl
      have hRec := ih (List.cons_ne_nil y2 tl2) (fun z hz => hvalid z (List.mem_cons_of_mem _ hz))
      exact rt_cast_cost (by simp; omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

private theorem mv3_fn89_loop7 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (alt : List ByteArray)
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true) :
    ∀ (sk : List ByteArray),
      sk ≠ [] → sk.length ≤ 1000 →
      RunsTo (4 * sk.length)
        { ops := mv3FnOps_89, ip := 240, codeSep := cs,
          stack := sk, altStack := alt, controlStack := .loop 239 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_89, ip := 244, codeSep := cs,
          stack := [], altStack := alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 239 false :: ctrl) = true := by simp [executionIsActive, hact]
  intro sk
  induction sk with
  | nil => intro hne; exact absurd rfl hne
  | cons a tl ih =>
    intro _ hle
    have hBody : RunsTo 3
        { ops := mv3FnOps_89, ip := 240, codeSep := cs,
          stack := a :: tl, altStack := alt, controlStack := .loop 239 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_89, ip := 243, codeSep := cs,
          stack := encodeBool (tl.length == 0) :: tl, altStack := alt,
          controlStack := .loop 239 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
      apply rt_drop hact1 (ip89 240 (by decide)) (by rw [mv3Fn89_op_c6 0 (by decide)]; rfl)
      apply rt_depth hact1 (ip89 241 (by decide)) (by rw [mv3Fn89_op_c6 1 (by decide)]; rfl)
      apply rt_not hcfg hact1 (ip89 242 (by decide)) (by rw [mv3Fn89_op_c6 2 (by decide)]; rfl)
        (fitsNum_small tl.length (by simp only [List.length_cons] at hle; omega))
      rw [encodeNotInt_nat tl.length]
      exact runsTo_refl _
    cases tl with
    | nil =>
      have hExit := runsTo_until_exit
        { ops := mv3FnOps_89, ip := 243, codeSep := cs,
          stack := encodeBool true :: [], altStack := alt,
          controlStack := .loop 239 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        239 ctrl (encodeBool true) [] rfl hact (ip89 243 (by decide)) (by rw [mv3Fn89_op_c6 3 (by decide)]; rfl) rfl rfl rfl
      exact rt_cast_cost (by simp) (runsTo_trans hBody hExit)
    | cons b tl2 =>
      have hbf : ((b :: tl2).length == 0) = false := by simp [BEq.beq]
      rw [hbf] at hBody
      have hCont := runsTo_until_continue
        { ops := mv3FnOps_89, ip := 243, codeSep := cs,
          stack := encodeBool false :: b :: tl2, altStack := alt,
          controlStack := .loop 239 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        239 ctrl (encodeBool false) (b :: tl2) rfl hact (ip89 243 (by decide)) (by rw [mv3Fn89_op_c6 3 (by decide)]; rfl) rfl rfl rfl
      have hRec := ih (List.cons_ne_nil b tl2) (by simp at hle ⊢; omega)
      exact rt_cast_cost (by simp; omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

private theorem decodeEF3List_length (bs : ByteArray) (n : Nat) : (decodeEF3List bs n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [decodeEF3List, ih]

private theorem mv3_fn89_phase8 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (baseRest alt : List ByteArray)
    (inp0 : TxInput) (ys : List (Int × EF3))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (hact : executionIsActive ctrl = true)
    (hbaseLen : baseRest.length = 4)
    (hin0 : tx.inputs[0]? = some inp0)
    (hge0 : 7224 ≤ inp0.unlockingBytecode.size) (hle0 : inp0.unlockingBytecode.size ≤ 10000)
    (haFinCan : ∀ c ∈ decodeEF3List (inp0.unlockingBytecode.extract 4152 7224) 128, c.canonical)
    (hne : ys ≠ [])
    (hvalid : ∀ y ∈ ys, FpCanon y.1 ∧ y.2.canonical ∧
      let fe := finalEvalSpec (decodeEF3List (inp0.unlockingBytecode.extract 4152 7224) 128) y.1
      EF3.scale y.2 ((fe.2 * INV_64) % P) = fe.1) :
    RunsTo (3392 + 1187 * ys.length)
      { ops := mv3FnOps_89, ip := 206, codeSep := cs,
        stack := baseRest,
        altStack := encodeFoldedAlt ys ++ ByteArray.mk #[0x81] :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 245, codeSep := cs,
        stack := [encodeScriptNum 1], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk0 := mv3FnLookup_of_hasTable htbl mv3FnLookup_0
  have hlk61 := mv3FnLookup_of_hasTable htbl mv3FnLookup_61
  let fp := inp0.unlockingBytecode.extract 4152 7224
  let aFinal := decodeEF3List fp 128
  let coeffStk := aFinal.reverse.map (fun c => encodeScriptNum (pack17 c))
  have hfpSz : fp.size = 3072 := by rw [ba_size_extract inp0.unlockingBytecode 4152 7224 (by omega)]; omega
  have hpackEq : (packFpSpec fp).map encodeScriptNum = coeffStk := by
    rw [packFpSpec_eq_map_reverse fp, List.map_map]; rfl
  have hPre : RunsTo 2860
      { ops := mv3FnOps_89, ip := 206, codeSep := cs,
        stack := baseRest,
        altStack := encodeFoldedAlt ys ++ ByteArray.mk #[0x81] :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 211, codeSep := cs,
        stack := coeffStk ++ baseRest,
        altStack := encodeFoldedAlt ys ++ ByteArray.mk #[0x81] :: alt,
        controlStack := .loop 210 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 8 + (1 + (1 + 2847 + 1)))) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x34]) hcfg hact (ip89 206 (by decide)) (by rw [mv3Fn89_op_c5 6 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn0_READ_HEAD_EVAL_SLICE hact (ip89 207 (by decide)) (by rw [mv3Fn89_op_c5 7 (by decide)]; rfl) hlk0 decode_mv3FnBody_0
      ⟨hcfg, rfl, rfl, rfl, inp0, hin0, hle0, hge0, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x51]) hcfg hact (ip89 208 (by decide)) (by rw [mv3Fn89_op_c5 8 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn61_PACK_FP hact (ip89 209 (by decide)) (by rw [mv3Fn89_op_c5 9 (by decide)]; rfl) hlk61 decode_mv3FnBody_61
      ⟨hcfg, htbl, rfl, rfl, rfl, fp, baseRest, hfpSz, rfl, by rw [hpackEq]⟩
    exact runsTo_begin _ rfl hact (ip89 210 (by decide)) (by rw [mv3Fn89_op_c5 10 (by decide)]; rfl)
  have hLoop6 := mv3_fn89_loop6 tx idx cfg fn cs ctrl baseRest alt aFinal hcfg htbl hact
    (decodeEF3List_length fp 128) haFinCan ys hne hvalid
  have hMid : RunsTo 3
      { ops := mv3FnOps_89, ip := 237, codeSep := cs,
        stack := coeffStk ++ baseRest,
        altStack := ByteArray.mk #[0x81] :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 240, codeSep := cs,
        stack := coeffStk ++ baseRest,
        altStack := alt,
        controlStack := .loop 239 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 1)) (by decide)
    apply rt_fromAlt hact (ip89 237 (by decide)) (by rw [mv3Fn89_op_c5 37 (by decide)]; rfl)
    apply rt_drop hact (ip89 238 (by decide)) (by rw [mv3Fn89_op_c5 38 (by decide)]; rfl)
    exact runsTo_begin _ rfl hact (ip89 239 (by decide)) (by rw [mv3Fn89_op_c5 39 (by decide)]; rfl)
  have hskLen : (coeffStk ++ baseRest).length = 132 := by
    simp [coeffStk, aFinal, decodeEF3List_length, hbaseLen]
  have hLoop7 := mv3_fn89_loop7 tx idx cfg fn cs ctrl alt hcfg hact (coeffStk ++ baseRest)
    (by intro h0; rw [h0] at hskLen; simp at hskLen) (by omega)
  rw [hskLen] at hLoop7
  have hPush1 := step1_smallInt
    { ops := mv3FnOps_89, ip := 244, codeSep := cs,
      stack := [], altStack := alt, controlStack := ctrl,
      fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    1 rfl hact (ip89 244 (by decide)) (by rw [mv3Fn89_op_c6 4 (by decide)]; rfl)
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPre hLoop6) hMid) hLoop7) hPush1)

/-! ## Section 10: Main Theorem `cert_mv3_fn89_ROLE_T0` -/

private theorem mv3RoleT0Pairs_length (qShard leaves : ByteArray) (off k : Nat) :
    (mv3RoleT0Pairs qShard leaves off k).length = k := by
  induction k generalizing off with
  | zero => rfl
  | succ k' ih => simp [mv3RoleT0Pairs, ih]

private theorem mv3RoleT0Pairs_mem_iff (qShard leaves : ByteArray) :
    ∀ (k off : Nat) (p : ByteArray × Int),
      p ∈ mv3RoleT0Pairs qShard leaves off k ↔
      ∃ i : Nat, i < k ∧
        p = (leaves.extract (528 * (off + i)) (528 * (off + i) + 512),
             (W25_INV ^ readU32LE qShard (4 * (off + i))) % P)
  | 0, _, _ => by simp [mv3RoleT0Pairs]
  | k' + 1, off, p => by
    simp only [mv3RoleT0Pairs, List.mem_cons, mv3RoleT0Pairs_mem_iff qShard leaves k' (off + 1) p]
    constructor
    · intro h
      rcases h with rfl | ⟨i, hi, hp⟩
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨i + 1, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hp⟩
    · intro ⟨i, hi, hp⟩
      cases i with
      | zero => left; simpa using hp
      | succ i' =>
        right
        exact ⟨i', by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hp⟩

private theorem roleT0_fe_congr {p1 p2 : EF3 × Int} {f1 f2 : EF3}
    (h : EF3.scale f1 ((p1.2 * INV_64) % P) = p1.1)
    (hp : p1 = p2) (hf : f1 = f2) :
    EF3.scale f2 ((p2.2 * INV_64) % P) = p2.1 := by
  subst hp; subst hf; exact h

/-- **Certified Shipped `mv3FnBody_89` (`ROLE_T0`, 297 B, 245 ops, 7 loops, 2 branches):**
    Full dual-shard Tree-0 verifier for Inputs 2 & 3 of `minivm-v3`.
    Composes all certified callees (`fn0`, `fn17`, `fn23`, `fn25`, `fn27`, `fn40`, `fn42`, `fn44`,
    `fn45`, `fn49`, `fn50`, `fn58`, `fn60`, `fn61`, `fn62`) to prove that whenever
    `MiniVmV3RoleT0Valid tx idx pad sibs leaves` holds, `mv3FnBody_89` runs to completion in
    `mv3RoleT0CostOf tx idx sibs leaves` CashVM steps with output stack `[encodeScriptNum 1]`
    and unmodified `altStack` and `fnTable`! -/
theorem cert_mv3_fn89_ROLE_T0 :
    FnSpec mv3FnOps_89 (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (pad sibs leaves : ByteArray),
        MiniVmV3RoleT0Valid tx idx pad sibs leaves ∧
        cost = mv3RoleT0CostOf tx idx sibs leaves ∧
        sin = [pad, sibs, leaves] ∧
        sout = [encodeScriptNum 1]) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, pad, sibs, leaves, hvalid, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hsin; subst hsout
  rcases hvalid with ⟨hidx, hsibLe, hpad, inp0, hin0, hge0, hle0, htag, hszEq, hshGe, hqGe, hqFit,
    hmPos, hlSz, hmerkle, ha0, ha1, ha2, ha3, ha4, ha5, haFinCan, hqueries⟩
  let shared := inp0.unlockingBytecode.extract 7571 inp0.unlockingBytecode.size
  let qCount := decodeNatLE (shared.extract 776 777).data.toList
  let qAll := shared.extract 777 (777 + 4 * qCount)
  let qShard := if idx = 2 then qAll.extract 0 36 else qAll.extract 36 (4 * qCount)
  let m := if idx = 2 then 9 else qCount - 9
  have hshGe' : 777 ≤ shared.size := hshGe
  have hqGe' : 9 ≤ qCount := hqGe
  have hqFit' : 777 + 4 * qCount ≤ shared.size := hqFit
  have hmPos' : 0 < m := hmPos
  have hlSz' : leaves.size = 528 * m := hlSz
  have hcostEq : mv3RoleT0CostOf tx idx sibs leaves = mv3RoleT0Cost qShard leaves sibs m := by
    unfold mv3RoleT0CostOf; rw [hin0]
  rw [hcostEq] at hcost; subst hcost
  have hqByteSz : (shared.extract 776 777).size = 1 := by
    rw [ba_size_extract shared 776 777 (by decide), Nat.min_eq_left hshGe']
  have hqCountLt : qCount < 256 := by
    have h := decodeNatLE_lt_256_pow (shared.extract 776 777).data.toList
    have hlen : (shared.extract 776 777).data.toList.length = 1 := hqByteSz
    rw [hlen] at h; simpa [qCount] using h
  have hmLt : m < 256 := by dsimp [m]; split <;> omega
  have hqAllSz : qAll.size = 4 * qCount := by
    rw [ba_size_extract shared 777 (777 + 4 * qCount) (Nat.le_add_right 777 _), Nat.min_eq_left hqFit', Nat.add_sub_cancel_left]
  have hqSz : qShard.size = 4 * m := by
    by_cases h2 : idx = 2
    · have hqS : qShard = qAll.extract 0 36 := by simp [qShard, h2]
      have hmE : m = 9 := by simp [m, h2]
      rw [hqS, hmE, ba_size_extract qAll 0 36 (by decide), Nat.min_eq_left (by rw [hqAllSz]; exact Nat.mul_le_mul_left 4 hqGe')]
    · have hqS : qShard = qAll.extract 36 (4 * qCount) := by simp [qShard, h2]
      have hmE : m = qCount - 9 := by simp [m, h2]
      rw [hqS, hmE, ba_size_extract qAll 36 (4 * qCount) (Nat.mul_le_mul_left 4 hqGe'), Nat.min_eq_left (by rw [hqAllSz]; exact Nat.le_refl _), Nat.mul_sub_left_distrib]
  have hqLt20 : ∀ i : Nat, i < m → readU32LE qShard (4 * i) < 2 ^ 20 := by
    intro i hi
    have hmem := roleT0MerkleLeaves_mem qShard leaves m 0 i hi
    simp only [Nat.zero_add] at hmem
    have h19 := (hmerkle.2.2.2.2.1 _ hmem).1
    have hpow : (2 : Nat) ^ 19 < 2 ^ 20 := by decide
    omega
  let xs := mv3RoleT0Pairs qShard leaves 0 m
  have hxsLen : xs.length = m := mv3RoleT0Pairs_length qShard leaves 0 m
  have hxsNe : xs ≠ [] := by intro h0; rw [h0] at hxsLen; simp at hxsLen; omega
  have hxsValid : ∀ p ∈ xs, p.1.size = 512 ∧ (∀ j < 64, FpCanon (readU64LE p.1 (8 * j))) ∧ 0 < p.2 ∧ p.2 < P := by
    intro p hp
    rcases (mv3RoleT0Pairs_mem_iff qShard leaves m 0 p).mp hp with ⟨i, hi, rfl⟩
    simp only [Nat.zero_add]
    refine ⟨by rw [ba_size_extract leaves (528 * i) (528 * i + 512) (by omega)]; omega,
            (hqueries i hi).1, w25Inv_pow_mod_pos _, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  let a0 := roleT0Alpha shared 0; let a1 := roleT0Alpha shared 1
  let a2 := roleT0Alpha shared 2; let a3 := roleT0Alpha shared 3
  let a4 := roleT0Alpha shared 4; let a5 := roleT0Alpha shared 5
  let ys := xs.reverse.map (foldPairItem a0 a1 a2 a3 a4 a5)
  have hysLen : ys.length = m := by simp [ys, hxsLen]
  have hysNe : ys ≠ [] := by intro h0; rw [h0] at hysLen; simp at hysLen; omega
  have hysValid : ∀ y ∈ ys, FpCanon y.1 ∧ y.2.canonical ∧
      let fe := finalEvalSpec (decodeEF3List (inp0.unlockingBytecode.extract 4152 7224) 128) y.1
      EF3.scale y.2 ((fe.2 * INV_64) % P) = fe.1 := by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨p, hpRev, rfl⟩
    have hp := List.mem_reverse.mp hpRev
    rcases (mv3RoleT0Pairs_mem_iff qShard leaves m 0 p).mp hp with ⟨i, hi, rfl⟩
    simp only [Nat.zero_add, foldPairItem, w25Inv_pow64_eq]
    have hleafSz : (leaves.extract (528 * i) (528 * i + 512)).size = 512 := by
      rw [ba_size_extract leaves (528 * i) (528 * i + 512) (by omega)]; omega
    have hqi := hqueries i hi
    have hfoldCan : (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 (leaves.extract (528 * i) (528 * i + 512))
        ((W25_INV ^ readU32LE qShard (4 * i)) % P)).canonical := by
      rw [← unpack17_foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 _ _ ha2 ha3 ha4 ha5 hleafSz hqi.1]
      unfold unpack17
      exact ⟨fpCanon_of_emod _, fpCanon_of_emod _, fpCanon_of_emod _⟩
    exact ⟨fpCanon_of_emod _, hfoldCan,
      roleT0_fe_congr hqi.2
        (by dsimp only [shared, qCount, qAll, qShard])
        (by dsimp only [shared, qCount, qAll, qShard, a0, a1, a2, a3, a4, a5])⟩
  have hP1 := mv3_fn89_phase1 tx idx cfg fnOut cs ctrl altOut pad sibs leaves hcfg hact hidx hsibLe hpad
  have hP2 := mv3_fn89_phase2 tx idx cfg fnOut cs ctrl altOut sibs leaves inp0 hcfg htbl hact hidx
    hin0 hge0 hle0 htag hszEq hshGe' hqGe' hqFit' hmPos'
  have hP3 := mv3_fn89_phase3 tx idx cfg fnOut cs ctrl altOut qShard shared sibs leaves m hcfg htbl hact
    hmPos' hmLt hqSz hlSz' (by omega) hmerkle
  have hP4 := mv3_fn89_phase4 tx idx cfg fnOut cs ctrl altOut qShard shared sibs leaves m hcfg htbl hact
    hmPos' hmLt hqSz (by omega) hqLt20
  have hP5 := mv3_fn89_phase5 tx idx cfg fnOut cs ctrl altOut qShard shared sibs leaves m hcfg hact
    hmPos' hmLt hlSz'
  have hP6 := mv3_fn89_phase6 tx idx cfg fnOut cs ctrl
    (mv3EncodePairsStk xs ++ ByteArray.empty :: qShard :: shared :: sibs :: leaves :: []) altOut
    shared hcfg htbl hact (by omega) ha0 ha1 ha2 ha3 ha4 ha5
  have hP7 := mv3_fn89_phase7 tx idx cfg fnOut cs ctrl [qShard, shared, sibs, leaves] altOut
    a0 a1 a2 a3 a4 a5 xs hcfg htbl hact ha0 ha1 ha2 ha3 ha4 ha5 hxsNe hxsValid
  rw [hxsLen] at hP7
  have hP8 := mv3_fn89_phase8 tx idx cfg fnOut cs ctrl [qShard, shared, sibs, leaves] altOut
    inp0 ys hcfg htbl hact rfl hin0 (by omega) hle0 haFinCan hysNe hysValid
  rw [hysLen] at hP8
  have h1234 := runsTo_trans (runsTo_trans (runsTo_trans hP1 hP2) hP3) hP4
  have h5678 := runsTo_trans (runsTo_trans (runsTo_trans hP5 hP6) hP7) hP8
  rw [mv3FnOps_89_size]
  exact rt_cast_cost (by unfold mv3RoleT0Cost; omega) (runsTo_trans h1234 h5678)

end CashVM.MiniVmV3Cert
