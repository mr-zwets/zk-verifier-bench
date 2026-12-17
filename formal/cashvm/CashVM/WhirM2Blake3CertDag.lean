import CashVM.WhirM2Blake3CertCore

/-!
# CashVM.WhirM2Blake3CertDag — Checked Zero-Pad Soundness & Levels 2–3 (119 / 132)

Certifies:
1. **Bidirectional Checked Zero-Pad Security (`cert_m2_fn62_checked_zero_pad_iff`)**:
   Proves on the exact shipped `m2FnOps_62` (`id=0x6d`, 39 ops) that ops `0..28` enforce
   zero-byte witness malleability across ALL 7 Merkle sibling inputs (Inputs 4..10:
   `5,408 / 4,864 / 4,288 B`): for any `sibs` of size `targetLen ≤ 10000` and 2-byte count
   `cntBytes` with `cnt * 32 ≤ targetLen`, the 29-op prefix succeeds (`∃ st29, RunsTo 32 st0 st29`)
   **if and only if** `sibs.extract (cnt * 32) targetLen = m2ZeroPad (targetLen - cnt * 32)`.
2. **Level-2 Compositional Oracle (`m2OracleL2`, `m2OracleL2_sound`)** — all 24 Level-2
   functions including `fn62`, `fn95` (`EXPAND_EQ`), `fn113` (`RECON_NIB8`),
   `fn120` (`SC_DEG6`), and `fn124` (`EVAL_FINAL_MLE`).
3. **Level-3 Compositional Oracle (`m2OracleL3`, `m2OracleL3_sound`)** — all 12 Level-3
   functions including `fn24`, `fn111`, `fn114` (`COMBINE4_PK`), `fn115` (`EQ3_PK`),
   `fn116`, `fn119` (`GKR_LAYER_FULL`), and `fn121`.

Brings total certified functions to **119 / 132** (and equips `m2OracleL3` with all 10
packed-17B EF3 functions invoked by `blob2.hex`!).

**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.WhirM2Blake3Cert

open CashVM CashVM.Hoare CashVM.HoareStep
open CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirM2Blake3Bytes CashVM.WhirM2Blake3Decode
open CashVM.WhirM2Blake3SlExec CashVM.WhirM2Blake3Spec

/-! ## Section 1: Bidirectional Checked Zero-Pad Soundness (`fn62`, Inputs 4..10) -/

private theorem m2_ba_empty_eq_zeroPad0 {bs : ByteArray} (h : bs.size = 0) :
    bs = m2ZeroPad 0 := by
  cases bs with
  | mk arr =>
    have hsz : arr.size = 0 := h
    have hemp : arr = #[] := Array.eq_empty_of_size_eq_zero hsz
    subst hemp; rfl

private theorem m2_encodeScriptNum_zero : encodeScriptNum 0 = ByteArray.empty := rfl

private theorem m2_encode_8 : encodeScriptNum (Int.ofNat 8) = ByteArray.mk #[0x08] :=
  encodeScriptNum_of_pos_bytes 8 [0x08] _ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Bidirectional Checked Zero-Pad Soundness Theorem (`fn62`, `id=0x6d`, ops `0..28`):**
    On any valid sibling-hash blob `sibs` (`sibs.size = targetLen ≤ 10000`) and 2-byte LE16
    sibling count `cntBytes` (`cnt * 32 ≤ targetLen`), the 29-op checked zero-pad prefix of
    `m2FnOps_62` reaches `ip = 29` without error (`∃ st29, RunsTo 32 st0 st29 ∧ st29.ip = 29`)
    **if and only if** the trailing pad bytes equal exact all-zero bytes
    `sibs.extract (cnt * 32) targetLen = m2ZeroPad (targetLen - cnt * 32)` (0 B malleability)! -/
theorem cert_m2_fn62_checked_zero_pad_iff
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2Blake3Table fn)
    (alt : List ByteArray) (cs : Nat)
    (targetLen : Nat) (hTargetLe : targetLen ≤ 10000)
    (sibs cntBytes : ByteArray) (rest : List ByteArray)
    (hsibsSz : sibs.size = targetLen) (hcntSz : cntBytes.size = 2)
    (hcntLe : decodeNatLE cntBytes.data.toList * 32 ≤ targetLen) :
    let cnt := decodeNatLE cntBytes.data.toList
    let sibLen := cnt * 32
    let padLen := targetLen - sibLen
    let st0 : VmState :=
      { ops := m2FnOps_62, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat targetLen) :: encodeScriptNum (Int.ofNat targetLen) ::
                 encodeScriptNum (Int.ofNat targetLen) :: sibs :: cntBytes :: rest,
        altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    ((∃ st29, RunsTo 32 st0 st29 ∧ st29.error = none ∧ st29.ip = 29) ↔
      sibs.extract sibLen targetLen = m2ZeroPad padLen) ∧
    (sibs.extract sibLen targetLen = m2ZeroPad padLen →
      RunsTo 32 st0
        { st0 with ip := 29, stack := sibs.extract 0 sibLen :: rest }) := by
  intro cnt sibLen padLen st0
  have hfitT : FitsNum (Int.ofNat targetLen) := fitsNum_small targetLen (by omega)
  have hcntBound : cnt < 256 ^ 2 := by
    have h := decodeNatLE_lt_256_pow cntBytes.data.toList
    have hl : cntBytes.data.toList.length = 2 := hcntSz
    rw [hl] at h; exact h
  have hfitCnt : FitsNum (Int.ofNat cnt) := fitsNum_small cnt (by omega)
  have hsibLenEq : Int.ofNat cnt * Int.ofNat (2 ^ 5) = Int.ofNat sibLen := by
    change Int.ofNat (cnt * 32) = Int.ofNat sibLen; rfl
  have hfitSibLen : FitsNum (Int.ofNat sibLen) := fitsNum_small sibLen (by omega)
  have hfitPadLen : FitsNum (Int.ofNat padLen) := fitsNum_small padLen (by omega)
  have hlk58 := m2FnLookup_of_hasTable htbl m2FnLookup_58
  have hdec58 : decodeBytecode m2FnBody_58 = some WhirD13V2Cert.v2FnOps_7 := by
    rw [← m2FnOps_58_eq_v2]; exact decode_m2FnBody_58
  have hleTrue : decide (Int.ofNat sibLen ≤ Int.ofNat targetLen) = true :=
    decide_eq_true (Int.ofNat_le.mpr hcntLe)
  have hpadSz : (sibs.extract sibLen sibs.size).data.size = padLen := by
    change (sibs.extract sibLen sibs.size).size = padLen
    rw [ba_size_extract _ _ _ (by omega)]; omega
  have hsibsDataLe : sibLen ≤ sibs.data.size := by change sibLen ≤ sibs.size; omega
  have hPre21 : RunsTo 24 st0
      { ops := m2FnOps_62, ip := 21, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat padLen) :: encodeScriptNum (Int.ofNat padLen) ::
                 sibs.extract sibLen sibs.size :: sibs.extract 0 sibLen :: rest,
        altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    dsimp only [st0]
    apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))) = 24)
    apply rt_toAlt rfl (by decide) rfl
    apply rt_numEqVerify hcfg rfl (by decide) rfl hfitT hfitT rfl
    apply rt_swap rfl (by decide) rfl
    apply rt_dup rfl (by decide) rfl
    apply rt_size rfl (by decide) rfl
    apply rt_nip rfl (by decide) rfl
    have hcntDataSz : cntBytes.data.size = 2 := hcntSz
    rw [hcntDataSz]
    apply rt_smallInt 2 rfl (by decide) rfl
    apply rt_numEqVerify hcfg rfl (by decide) rfl (fitsNum_small 2 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 8 rfl (by decide) rfl
    rw [m2_encode_8]
    apply rt_invoke cert_m2_fn58_UNP_U64_RAW rfl (by decide) rfl hlk58 hdec58
      ⟨hcfg, rfl, rfl, rfl, cntBytes, sibs :: rest, by omega, rfl, rfl⟩
    apply rt_smallInt 5 rfl (by decide) rfl
    apply rt_lshift hcfg rfl (by decide) rfl hfitCnt (fitsNum_small 5 (by decide)) (by decide)
      (by rw [hsibLenEq]; exact hfitSibLen)
    rw [hsibLenEq]
    apply rt_dup rfl (by decide) rfl
    apply rt_fromAlt rfl (by decide) rfl
    apply rt_le hcfg rfl (by decide) rfl hfitSibLen hfitT
    rw [hleTrue]
    apply rt_verify rfl (by decide) rfl (by decide)
    apply rt_split hcfg rfl (by decide) rfl hfitSibLen hsibsDataLe
    apply rt_dup rfl (by decide) rfl
    apply rt_size rfl (by decide) rfl
    apply rt_nip rfl (by decide) rfl
    rw [hpadSz]
    apply rt_dup rfl (by decide) rfl
    exact runsTo_refl _
  by_cases hpad0 : padLen = 0
  · have hpadEmpty : sibs.extract sibLen targetLen = m2ZeroPad padLen := by
      rw [hpad0]; apply m2_ba_empty_eq_zeroPad0
      rw [← hsibsSz]; exact hpadSz.trans hpad0
    have hPost0 : RunsTo 8
        { ops := m2FnOps_62, ip := 21, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat padLen) :: encodeScriptNum (Int.ofNat padLen) ::
                   sibs.extract sibLen sibs.size :: sibs.extract 0 sibLen :: rest,
          altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { st0 with ip := 29, stack := sibs.extract 0 sibLen :: rest } := by
      rw [hpad0]
      let stk22 : List ByteArray :=
        encodeScriptNum (Int.ofNat 0) :: sibs.extract sibLen sibs.size :: sibs.extract 0 sibLen :: rest
      let st21 : VmState :=
        { ops := m2FnOps_62, ip := 21, codeSep := cs, stack := encodeScriptNum (Int.ofNat 0) :: stk22,
          altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      let st22 : VmState := { st21 with ip := 22, stack := stk22, controlStack := [.cond false] }
      let st26 : VmState := { st21 with ip := 26, stack := stk22, controlStack := [.cond false] }
      let st27 : VmState := { st21 with ip := 27, stack := stk22, controlStack := [.cond true] }
      let st28 : VmState := { st21 with ip := 28, stack := sibs.extract 0 sibLen :: rest, controlStack := [.cond true] }
      have h1 := runsTo_if_enter st21 (encodeScriptNum (Int.ofNat 0)) stk22 rfl rfl (by dsimp [st21]; decide) rfl rfl
      have htb0 : toBool (encodeScriptNum (Int.ofNat 0)) = false := rfl
      rw [htb0] at h1
      have h2 := runsTo_skip_inactive st22 4 rfl rfl (by dsimp [st22, st21]; decide) (fun k hk => by
        match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl)
      have h3 := runsTo_else st26 false [] rfl (by dsimp [st26, st21]; decide) rfl rfl
      have h4 : RunsTo 1 st27 st28 := by
        dsimp only [st27, st28, st21, stk22]
        apply rt_cast_cost (by decide : 1 + 0 = 1)
        apply rt_2drop (by decide) (by decide) rfl
        exact runsTo_refl _
      have h5 := runsTo_endif st28 true [] rfl (by dsimp [st28, st21]; decide) rfl rfl
      exact runsTo_trans h1 (runsTo_trans h2 (runsTo_trans h3 (runsTo_trans h4 h5)))
    have hFull : RunsTo 32 st0 { st0 with ip := 29, stack := sibs.extract 0 sibLen :: rest } :=
      runsTo_trans hPre21 hPost0
    exact ⟨⟨fun _ => hpadEmpty, fun _ => ⟨_, hFull, rfl, rfl⟩⟩, fun _ => hFull⟩
  · have hpadPos : 0 < padLen := Nat.pos_of_ne_zero hpad0
    have htbPos : toBool (encodeScriptNum (Int.ofNat padLen)) = true :=
      (toBool_encode_iff (Int.ofNat padLen)).mpr (by intro h; have : padLen = 0 := Int.ofNat.inj h; omega)
    have hpadLe10k : padLen ≤ 10000 := by omega
    let stk22 : List ByteArray :=
      encodeScriptNum (Int.ofNat padLen) :: sibs.extract sibLen sibs.size :: sibs.extract 0 sibLen :: rest
    let st21 : VmState :=
      { ops := m2FnOps_62, ip := 21, codeSep := cs, stack := encodeScriptNum (Int.ofNat padLen) :: stk22,
        altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let st25 : VmState :=
      { ops := m2FnOps_62, ip := 25, codeSep := cs,
        stack := m2ZeroPad padLen :: sibs.extract sibLen sibs.size :: sibs.extract 0 sibLen :: rest,
        altStack := alt, controlStack := [.cond true], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    have hMid25 : RunsTo 4 st21 st25 := by
      have h1 := runsTo_if_enter st21 (encodeScriptNum (Int.ofNat padLen)) stk22 rfl rfl (by dsimp [st21]; decide) rfl rfl
      rw [htbPos] at h1
      have h234 : RunsTo 3 { st21 with ip := 22, stack := stk22, controlStack := [.cond true] } st25 := by
        dsimp only [st21, st25, stk22]
        apply rt_cast_cost (by decide : 1 + (1 + (1 + 0)) = 3)
        apply rt_push .op0 ByteArray.empty hcfg (by decide) (by decide) rfl (by decide) (by decide)
        apply rt_swap (by decide) (by decide) rfl
        rw [← m2_encodeScriptNum_zero]
        apply rt_num2bin hcfg (by decide) (by decide) rfl hfitPadLen hpadLe10k
          (fitsNum_small 0 (by decide)) (padScriptNum_zero_eq_zeroPad padLen)
        exact runsTo_refl _
      exact runsTo_trans h1 h234
    have hPre25 : RunsTo 28 st0 st25 := runsTo_trans hPre21 hMid25
    have hSucc : sibs.extract sibLen targetLen = m2ZeroPad padLen →
        RunsTo 32 st0 { st0 with ip := 29, stack := sibs.extract 0 sibLen :: rest } := by
      intro heq
      have hPost4 : RunsTo 4 st25 { st0 with ip := 29, stack := sibs.extract 0 sibLen :: rest } := by
        let st26 : VmState := { st25 with ip := 26, stack := sibs.extract 0 sibLen :: rest }
        let st27 : VmState := { st25 with ip := 27, stack := sibs.extract 0 sibLen :: rest, controlStack := [.cond false] }
        let st28 : VmState := { st25 with ip := 28, stack := sibs.extract 0 sibLen :: rest, controlStack := [.cond false] }
        have h1 : RunsTo 1 st25 st26 := by
          dsimp only [st25, st26]
          apply rt_cast_cost (by decide : 1 + 0 = 1)
          apply rt_eqVerify (by decide) (by decide) rfl (by rw [hsibsSz, heq])
          exact runsTo_refl _
        have h2 := runsTo_else st26 true [] rfl (by dsimp [st26, st25]; decide) rfl rfl
        have h3 := runsTo_skip_inactive st27 1 rfl rfl (by dsimp [st27, st25]; decide)
          (fun k hk => by match k, hk with | 0, _ => rfl)
        have h4 := runsTo_endif st28 false [] rfl (by dsimp [st28, st25]; decide) rfl rfl
        exact runsTo_trans h1 (runsTo_trans h2 (runsTo_trans h3 h4))
      exact runsTo_trans hPre25 hPost4
    refine ⟨⟨?_, fun heq => ⟨_, hSucc heq, rfl, rfl⟩⟩, hSucc⟩
    intro ⟨st29, h32, herr29, _⟩
    by_cases heq : sibs.extract sibLen targetLen = m2ZeroPad padLen
    · exact heq
    · exfalso
      have hRun32 := h32 0
      have hRun28 := hPre25 4
      rw [show (32 : Nat) + 0 = 28 + 4 from rfl] at hRun32
      have hEqLoop : runLoop 0 st29 = runLoop 4 st25 := hRun32.symm.trans hRun28
      have hneBeq : (sibs.extract sibLen sibs.size == m2ZeroPad padLen) = false := by
        rw [hsibsSz]; exact beq_false_of_ne heq
      have hlt25 : (25 : Nat) < m2FnOps_62.size := by decide
      have hnge25 : ¬ ((25 : Nat) ≥ m2FnOps_62.size) := by decide
      have hop25 : m2FnOps_62[25]'(by decide) = .opEqualVerify := rfl
      have hRhsErr : (runLoop 4 st25).error = some .failedVerify := by
        dsimp only [st25]
        unfold runLoop
        simp only [unwindFrames, hnge25, ↓reduceIte, hlt25, ↓reduceDIte, hop25]
        unfold stepOne stepActive
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hneBeq, fail]
        unfold runLoop; rfl
      have hLhsNe : (runLoop 0 st29).error ≠ some .failedVerify := by
        unfold runLoop
        rw [herr29]
        dsimp only
        have hpres : ∀ (n : Nat) (s : VmState), s.error = none → (unwindFrames s n).error = none := by
          intro n; induction n with
          | zero => intro s hs; exact hs
          | succ k ih =>
            intro s hs; unfold unwindFrames
            split
            · cases hc : s.controlStack with
              | nil => exact hs
              | cons ce _ => cases ce with
                | callFrame _ _ _ => exact ih _ hs
                | cond _ => exact hs
                | loop _ _ => exact hs
            · exact hs
        have hUnw := hpres (st29.controlStack.length + 1) st29 herr29
        split
        · simp [fail]
        · split
          · simp [hUnw]
          · simp [fail]
      rw [hEqLoop, hRhsErr] at hLhsNe
      exact hLhsNe rfl

/-! ## Section 2: Level-2 Compositional Oracle (`24` Level-2 Functions) -/

/-- Verified Level-2 callee oracle extending `m2OracleL1` with all 24 Level-2 `OP_DEFINE` functions. -/
def m2OracleL2 (fuel : Nat) : M2CalleeOracle :=
  let o1 := m2OracleL1 fuel
  let o := o1
  let o := oracleExtend o m2FnId_3   (m2ExecSl o1 m2FnOps_3)
  let o := oracleExtend o m2FnId_5   (m2ExecSl o1 m2FnOps_5)
  let o := oracleExtend o m2FnId_6   (m2ExecSl o1 m2FnOps_6)
  let o := oracleExtend o m2FnId_7   (m2ExecSl o1 m2FnOps_7)
  let o := oracleExtend o m2FnId_8   (m2ExecSl o1 m2FnOps_8)
  let o := oracleExtend o m2FnId_9   (m2ExecSl o1 m2FnOps_9)
  let o := oracleExtend o m2FnId_13  (m2ExecSl o1 m2FnOps_13)
  let o := oracleExtend o m2FnId_22  (m2ExecSl o1 m2FnOps_22)
  let o := oracleExtend o m2FnId_25  (m2ExecSl o1 m2FnOps_25)
  let o := oracleExtend o m2FnId_29  (m2ExecSl o1 m2FnOps_29)
  let o := oracleExtend o m2FnId_34  (m2ExecCF o1 m2FnOps_34 fuel)
  let o := oracleExtend o m2FnId_35  (m2ExecSl o1 m2FnOps_35)
  let o := oracleExtend o m2FnId_36  (m2ExecSl o1 m2FnOps_36)
  let o := oracleExtend o m2FnId_45  (m2ExecSl o1 m2FnOps_45)
  let o := oracleExtend o m2FnId_51  (m2ExecCF o1 m2FnOps_51 fuel)
  let o := oracleExtend o m2FnId_52  (m2ExecSl o1 m2FnOps_52)
  let o := oracleExtend o m2FnId_53  (m2ExecSl o1 m2FnOps_53)
  let o := oracleExtend o m2FnId_62  (m2ExecCF o1 m2FnOps_62 fuel)
  let o := oracleExtend o m2FnId_95  (m2ExecCF o1 m2FnOps_95 fuel)
  let o := oracleExtend o m2FnId_102 (m2ExecSl o1 m2FnOps_102)
  let o := oracleExtend o m2FnId_113 (m2ExecCF o1 m2FnOps_113 fuel)
  let o := oracleExtend o m2FnId_117 (m2ExecCF o1 m2FnOps_117 fuel)
  let o := oracleExtend o m2FnId_120 (m2ExecCF o1 m2FnOps_120 fuel)
  oracleExtend o m2FnId_124 (m2ExecCF o1 m2FnOps_124 fuel)

theorem m2OracleL2_sound (fuel : Nat) (fn : List (ByteArray × ByteArray)) (cfg : VmConfig)
    (htbl : HasWhirM2Blake3Table fn) (hcfg : OkCfg cfg) :
    OracleSound fn cfg (m2OracleL2 fuel) := by
  have h1 := m2OracleL1_sound fuel fn cfg htbl hcfg
  have h := oracleSound_extend_sl hcfg h1 h1 (m2FnLookup_of_hasTable htbl m2FnLookup_3) decode_m2FnBody_3
  have h := oracleSound_extend_sl hcfg h h1 (m2FnLookup_of_hasTable htbl m2FnLookup_5) decode_m2FnBody_5
  have h := oracleSound_extend_sl hcfg h h1 (m2FnLookup_of_hasTable htbl m2FnLookup_6) decode_m2FnBody_6
  have h := oracleSound_extend_sl hcfg h h1 (m2FnLookup_of_hasTable htbl m2FnLookup_7) decode_m2FnBody_7
  have h := oracleSound_extend_sl hcfg h h1 (m2FnLookup_of_hasTable htbl m2FnLookup_8) decode_m2FnBody_8
  have h := oracleSound_extend_sl hcfg h h1 (m2FnLookup_of_hasTable htbl m2FnLookup_9) decode_m2FnBody_9
  have h := oracleSound_extend_sl hcfg h h1 (m2FnLookup_of_hasTable htbl m2FnLookup_13) decode_m2FnBody_13
  have h := oracleSound_extend_sl hcfg h h1 (m2FnLookup_of_hasTable htbl m2FnLookup_22) decode_m2FnBody_22
  have h := oracleSound_extend_sl hcfg h h1 (m2FnLookup_of_hasTable htbl m2FnLookup_25) decode_m2FnBody_25
  have h := oracleSound_extend_sl hcfg h h1 (m2FnLookup_of_hasTable htbl m2FnLookup_29) decode_m2FnBody_29
  have h := oracleSound_extend_cf hcfg h h1 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_34) decode_m2FnBody_34
  have h := oracleSound_extend_sl hcfg h h1 (m2FnLookup_of_hasTable htbl m2FnLookup_35) decode_m2FnBody_35
  have h := oracleSound_extend_sl hcfg h h1 (m2FnLookup_of_hasTable htbl m2FnLookup_36) decode_m2FnBody_36
  have h := oracleSound_extend_sl hcfg h h1 (m2FnLookup_of_hasTable htbl m2FnLookup_45) decode_m2FnBody_45
  have h := oracleSound_extend_cf hcfg h h1 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_51) decode_m2FnBody_51
  have h := oracleSound_extend_sl hcfg h h1 (m2FnLookup_of_hasTable htbl m2FnLookup_52) decode_m2FnBody_52
  have h := oracleSound_extend_sl hcfg h h1 (m2FnLookup_of_hasTable htbl m2FnLookup_53) decode_m2FnBody_53
  have h := oracleSound_extend_cf hcfg h h1 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_62) decode_m2FnBody_62
  have h := oracleSound_extend_cf hcfg h h1 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_95) decode_m2Fn_95_Body
  have h := oracleSound_extend_sl hcfg h h1 (m2FnLookup_of_hasTable htbl m2FnLookup_102) decode_m2Fn_102_Body
  have h := oracleSound_extend_cf hcfg h h1 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_113) decode_m2FnBody_113
  have h := oracleSound_extend_cf hcfg h h1 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_117) decode_m2Fn_117_Body
  have h := oracleSound_extend_cf hcfg h h1 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_120) decode_m2Fn_120_Body
  exact oracleSound_extend_cf hcfg h h1 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_124) decode_m2Fn_124_Body

/-! ### Explicit `FnSpec` Certifications for All 22 New Level-2 Functions -/

abbrev cert_m2_fn3_UNPF_COLSK (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_3) (m2OracleL1_sound fuel)
abbrev cert_m2_fn5_MULE_ADD_PK (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_5) (m2OracleL1_sound fuel)
abbrev cert_m2_fn6_SPLIT24_PK17 (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_6) (m2OracleL1_sound fuel)
abbrev cert_m2_fn7_GET_ONE_M_PK (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_7) (m2OracleL1_sound fuel)
abbrev cert_m2_fn8_PICK_MULE_ADD_PK (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_8) (m2OracleL1_sound fuel)
abbrev cert_m2_fn9_ALT_RESET_READ_SHARED (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_9) (m2OracleL1_sound fuel)
abbrev cert_m2_fn13_MK_POW_POW6_INIT (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_13) (m2OracleL1_sound fuel)
abbrev cert_m2_fn22_COMBINE_PAIR_PK (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_22) (m2OracleL1_sound fuel)
abbrev cert_m2_fn25_ACCUM_COSET_CLAIM (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_25) (m2OracleL1_sound fuel)
abbrev cert_m2_fn29_UNP_ADDE_MULE (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_29) (m2OracleL1_sound fuel)
abbrev cert_m2_fn34_COLSK_LOOP := m2FnSpec_of_cf (ora := m2OracleL1) (ops := m2FnOps_34) m2OracleL1_sound
abbrev cert_m2_fn35_READ_IN_TAIL24_ADD (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_35) (m2OracleL1_sound fuel)
abbrev cert_m2_fn36_READ_IN_HEAD24_ADD (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_36) (m2OracleL1_sound fuel)
abbrev cert_m2_fn45_OVER_MULE_PK_ALT (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_45) (m2OracleL1_sound fuel)
abbrev cert_m2_fn51_GAMMA_POWERS_LOOP := m2FnSpec_of_cf (ora := m2OracleL1) (ops := m2FnOps_51) m2OracleL1_sound
abbrev cert_m2_fn52_UNP4_PK17_STEP (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_52) (m2OracleL1_sound fuel)
abbrev cert_m2_fn53_OBS_POW_SLICE (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_53) (m2OracleL1_sound fuel)
abbrev cert_m2_fn62_CHECKED_ZERO_PAD_AND_HDR := m2FnSpec_of_cf (ora := m2OracleL1) (ops := m2FnOps_62) m2OracleL1_sound
abbrev cert_m2_fn95_EXPAND_EQ := m2FnSpec_of_cf (ora := m2OracleL1) (ops := m2FnOps_95) m2OracleL1_sound
abbrev cert_m2_fn113_RECON_NIB8 := m2FnSpec_of_cf (ora := m2OracleL1) (ops := m2FnOps_113) m2OracleL1_sound
abbrev cert_m2_fn120_SC_DEG6 := m2FnSpec_of_cf (ora := m2OracleL1) (ops := m2FnOps_120) m2OracleL1_sound
abbrev cert_m2_fn124_EVAL_FINAL_MLE := m2FnSpec_of_cf (ora := m2OracleL1) (ops := m2FnOps_124) m2OracleL1_sound

/-! ## Section 3: Level-3 Compositional Oracle (`12` Level-3 Functions) -/

/-- Verified Level-3 callee oracle extending `m2OracleL2` with all 12 Level-3 `OP_DEFINE` functions
    (equips all 10 packed-17B EF3 functions invoked by `blob2.hex`!). -/
def m2OracleL3 (fuel : Nat) : M2CalleeOracle :=
  let o2 := m2OracleL2 fuel
  let o := o2
  let o := oracleExtend o m2FnId_24  (m2ExecCF o2 m2FnOps_24 fuel)
  let o := oracleExtend o m2FnId_27  (m2ExecSl o2 m2FnOps_27)
  let o := oracleExtend o m2FnId_41  (m2ExecSl o2 m2FnOps_41)
  let o := oracleExtend o m2FnId_43  (m2ExecSl o2 m2FnOps_43)
  let o := oracleExtend o m2FnId_64  (m2ExecSl o2 m2FnOps_64)
  let o := oracleExtend o m2FnId_65  (m2ExecSl o2 m2FnOps_65)
  let o := oracleExtend o m2FnId_111 (m2ExecCF o2 m2FnOps_111 fuel)
  let o := oracleExtend o m2FnId_114 (m2ExecSl o2 m2FnOps_114)
  let o := oracleExtend o m2FnId_115 (m2ExecSl o2 m2FnOps_115)
  let o := oracleExtend o m2FnId_116 (m2ExecCF o2 m2FnOps_116 fuel)
  let o := oracleExtend o m2FnId_119 (m2ExecCF o2 m2FnOps_119 fuel)
  oracleExtend o m2FnId_121 (m2ExecCF o2 m2FnOps_121 fuel)

theorem m2OracleL3_sound (fuel : Nat) (fn : List (ByteArray × ByteArray)) (cfg : VmConfig)
    (htbl : HasWhirM2Blake3Table fn) (hcfg : OkCfg cfg) :
    OracleSound fn cfg (m2OracleL3 fuel) := by
  have h2 := m2OracleL2_sound fuel fn cfg htbl hcfg
  have h := oracleSound_extend_cf hcfg h2 h2 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_24) decode_m2FnBody_24
  have h := oracleSound_extend_sl hcfg h h2 (m2FnLookup_of_hasTable htbl m2FnLookup_27) decode_m2FnBody_27
  have h := oracleSound_extend_sl hcfg h h2 (m2FnLookup_of_hasTable htbl m2FnLookup_41) decode_m2FnBody_41
  have h := oracleSound_extend_sl hcfg h h2 (m2FnLookup_of_hasTable htbl m2FnLookup_43) decode_m2FnBody_43
  have h := oracleSound_extend_sl hcfg h h2 (m2FnLookup_of_hasTable htbl m2FnLookup_64) decode_m2FnBody_64
  have h := oracleSound_extend_sl hcfg h h2 (m2FnLookup_of_hasTable htbl m2FnLookup_65) decode_m2FnBody_65
  have h := oracleSound_extend_cf hcfg h h2 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_111) decode_m2FnBody_111
  have h := oracleSound_extend_sl hcfg h h2 (m2FnLookup_of_hasTable htbl m2FnLookup_114) decode_m2FnBody_114
  have h := oracleSound_extend_sl hcfg h h2 (m2FnLookup_of_hasTable htbl m2FnLookup_115) decode_m2Fn_115_Body
  have h := oracleSound_extend_cf hcfg h h2 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_116) decode_m2FnBody_116
  have h := oracleSound_extend_cf hcfg h h2 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_119) decode_m2Fn_119_Body
  exact oracleSound_extend_cf hcfg h h2 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_121) decode_m2FnBody_121

/-! ### Explicit `FnSpec` Certifications for All 12 Level-3 Functions -/

abbrev cert_m2_fn24_SELECT_T_PAD_TARGET := m2FnSpec_of_cf (ora := m2OracleL2) (ops := m2FnOps_24) m2OracleL2_sound
abbrev cert_m2_fn27_FOLD_ACCUM_STEP (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_27) (m2OracleL2_sound fuel)
abbrev cert_m2_fn41_EQ_POW_ACCUM (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_41) (m2OracleL2_sound fuel)
abbrev cert_m2_fn43_ROLL6_SC_DEG2 (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_43) (m2OracleL2_sound fuel)
abbrev cert_m2_fn64_INTERP_BIT_PK (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_64) (m2OracleL2_sound fuel)
abbrev cert_m2_fn65_GET_ONE_M_MULE_PK (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_65) (m2OracleL2_sound fuel)
abbrev cert_m2_fn111_SPLIT24_PK17_LOOP := m2FnSpec_of_cf (ora := m2OracleL2) (ops := m2FnOps_111) m2OracleL2_sound
abbrev cert_m2_fn114_COMBINE4_PK (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_114) (m2OracleL2_sound fuel)
abbrev cert_m2_fn115_EQ3_PK (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_115) (m2OracleL2_sound fuel)
abbrev cert_m2_fn116_EVAL_EQ_COSET_LOOP := m2FnSpec_of_cf (ora := m2OracleL2) (ops := m2FnOps_116) m2OracleL2_sound
abbrev cert_m2_fn119_GKR_LAYER_FULL := m2FnSpec_of_cf (ora := m2OracleL2) (ops := m2FnOps_119) m2OracleL2_sound
abbrev cert_m2_fn121_EVAL_EQ_24B_LOOP := m2FnSpec_of_cf (ora := m2OracleL2) (ops := m2FnOps_121) m2OracleL2_sound

end CashVM.WhirM2Blake3Cert
