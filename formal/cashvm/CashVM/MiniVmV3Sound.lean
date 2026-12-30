import CashVM.HoareSound
import CashVM.WhirD13V2Sound
import CashVM.MiniVmV3Cert

/-!
# CashVM.MiniVmV3Sound

Direct **reverse-implication (soundness)** theorems (`(runLoop fuel st0).error = none → ...`)
for every critical on-chain cryptographic check of the shipped 4-input `minivm-v3` universal
zkVM verifier (`mv3FnOps_49`, `mv3ProgCtlCheck_ops`, `mv3FnOps_87`, `mv3FnOps_88`, `mv3FnOps_89`):

1. **`cert_mv3_fn49_MERKLE_PRUNED_sound`**: Height-19 pruned Merkle multiproof soundness on
   shipped `mv3FnOps_49` (`= v2FnOps_99`), forcing `computedRoot = expectedRoot`,
   `remSibs.size = 0`, and `merkleDfsAux height leaves sibsBlob [] = some expectedRoot`.
2. **`cert_mv3_progCtlCheck_sound`**: 512-bit SWAR program control-word soundness for all `fuel : Nat`
   (lifting `cert_mv3_progCtlCheck_iff` via `runLoop_terminates_stable`).
3. **`cert_mv3_fn87_prog_hash_sound`** (`mv3FnOps_87`, `ip = 0..20`): Error-free execution of Input 0
   `ROLE_HEAD` forces stack arity `= 4` (`sk = [shared, phead, prog320, pub96]`), `pub96.size = 96`,
   `prog320.size = 320`, and the exact `PROG_HASH` commitment `Sha256.sha256 prog320 = pub96.extract 0 32`.
4. **`cert_mv3_fn87_phead_size_sound`** (`mv3FnOps_87`, `ip = 56..62`): Forces `phead.size = 7144`.
5. **`cert_mv3_fn87_zc_final_sound`** (`mv3FnOps_87`, `ip = 345..355`): Forces the exact degree-8
   universal AIR zero-check binding `lhs = clZc1` (`pack17` injectivity + `OP_NUMEQUALVERIFY`).
6. **`cert_mv3_fn87_sh_final_sound`** (`mv3FnOps_87`, `ip = 433..442`): Forces the exact 6-bit
   cyclic shift sumcheck binding `lhs = clSh1` (`encodeEF3_24` injectivity + `OP_EQUALVERIFY`).
7. **`cert_mv3_fn87_whir_final_sound`** (`mv3FnOps_87`, `ip = 654..678`): Forces the exact terminal
   WHIR evaluation identity `EF3.mul mleVal (decodeEF3_24 (aux48.extract 24 48)) = clFin`.
8. **`cert_mv3_fn88_header_sound`**, **`cert_mv3_fn88_air_check_sound`**,
   **`cert_mv3_fn88_w0_check_sound`** (`mv3FnOps_88`, `ROLE_CODE`, Input 1): Forces
   `sk = [aux48, codeBlob] ∧ aux48.size = 48`, `computedAir24 = aux48.extract 0 24`, and
   `computedW0_24 = aux48.extract 24 48`.
9. **`cert_mv3_fn89_zeroPad_sound`** & **`cert_mv3_fn89_fold_eval_sound`** (`mv3FnOps_89`,
   `ROLE_T0`, Inputs 2 & 3): Forces non-malleable dual-shard zero-padding
   `checkedZeroPadSpec (v2RoleT0PadTarget idx) sibs pad` and per-query fold-vs-final-eval
   equality `lhs = rhs` in `F_{p^3}`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**, **ZERO warnings**.
-/

namespace CashVM.MiniVmV3Sound

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.HoareSound
open CashVM.WhirLayer2 CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert CashVM.WhirD13V2Sound
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec CashVM.MiniVmV2Cert
open CashVM.MiniVmV3Bytes CashVM.MiniVmV3Decode CashVM.MiniVmV3Spec CashVM.MiniVmV3Cert

/-! ## Local Helpers -/

private theorem mv3s_fitsNum_canon {x : Int} (hx : FpCanon x) : FitsNum x :=
  fitsNum_of_nonneg_lt hx.1 (Int.lt_trans hx.2 (by unfold P pGoldilocks; decide : P < (256 ^ 8 : Int))) (by decide)

private theorem mv3s_encodeEF3_24_inj {a b : EF3} (ha : a.canonical) (hb : b.canonical)
    (heq : encodeEF3_24 a = encodeEF3_24 b) : a = b := by
  have h1 := mrh3_decodeEF3_24_encode a ha
  have h2 := mrh3_decodeEF3_24_encode b hb
  rw [← h1, ← h2, heq]

private theorem mv3s_pack17_inj {a b : EF3} (ha : a.canonical) (hb : b.canonical)
    (heq : pack17 a = pack17 b) : a = b := by
  have h1 := unpack17_pack17 a ha
  have h2 := unpack17_pack17 b hb
  rw [← h1, ← h2, heq]

private theorem mv3s_enc_24 : encodeScriptNum (Int.ofNat 24) = ByteArray.mk #[0x18] :=
  encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv3s_enc_32 : encodeScriptNum (Int.ofNat 32) = ByteArray.mk #[0x20] :=
  encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv3s_enc_48 : encodeScriptNum (Int.ofNat 48) = ByteArray.mk #[0x30] :=
  encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv3s_enc_96 : encodeScriptNum (Int.ofNat 96) = ByteArray.mk #[0x60] :=
  encodeScriptNum_of_pos_bytes 96 [0x60] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv3s_enc_320 : encodeScriptNum (Int.ofNat 320) = ByteArray.mk #[0x40, 0x01] :=
  encodeScriptNum_of_pos_bytes 320 [0x40, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv3s_enc_4352 : encodeScriptNum (Int.ofNat 4352) = ByteArray.mk #[0x00, 0x11] :=
  encodeScriptNum_of_pos_bytes 4352 [0x00, 0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv3s_enc_4800 : encodeScriptNum (Int.ofNat 4800) = ByteArray.mk #[0xc0, 0x12] :=
  encodeScriptNum_of_pos_bytes 4800 [0xc0, 0x12] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv3s_enc_7144 : encodeScriptNum (Int.ofNat 7144) = ByteArray.mk #[0xe8, 0x1b] :=
  encodeScriptNum_of_pos_bytes 7144 [0xe8, 0x1b] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem mv3s_lk_small {fn : List (ByteArray × ByteArray)} (htbl : HasMiniVmV3Table fn)
    (n : Nat) (b : UInt8) (body : ByteArray)
    (he : encodeScriptNum (Int.ofNat n) = ByteArray.mk #[b])
    (hlk : fnLookup miniVmV3_fnTable (ByteArray.mk #[b]) = some body) :
    fnLookup fn (encodeScriptNum (Int.ofNat n)) = some body := by
  rw [he]; exact mv3FnLookup_of_hasTable htbl hlk

private theorem mv3s_enc_1 : encodeScriptNum (Int.ofNat 1) = ByteArray.mk #[0x01] := mv3_enc_small 1 (by decide) (by decide)
private theorem mv3s_enc_4 : encodeScriptNum (Int.ofNat 4) = ByteArray.mk #[0x04] := mv3_enc_small 4 (by decide) (by decide)
private theorem mv3s_enc_9 : encodeScriptNum (Int.ofNat 9) = ByteArray.mk #[0x09] := mv3_enc_small 9 (by decide) (by decide)

/-! ## Section 1: `MERKLE_PRUNED` (`mv3FnOps_49`) & 512-bit SWAR Program Control Soundness -/

/-- **Full-Function Reverse Soundness of `mv3FnOps_49` (`MERKLE_PRUNED` in `minivm-v3`):**
    Transported directly from `cert_v2_fn99_MERKLE_PRUNED_sound` via `mv3_ops_49_eq`.
    Error-free execution forces `computedRoot = expectedRoot`, `remSibs.size = 0`, and
    `merkleDfsAux height leaves sibsBlob [] = some expectedRoot`. -/
theorem cert_mv3_fn49_MERKLE_PRUNED_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (expectedRoot computedRoot remSibs : ByteArray) (height : Nat)
    (leaves : List (Nat × ByteArray)) (sibsBlob : ByteArray)
    (rest altOut : List ByteArray)
    (hH1 : 1 ≤ height) (hH28 : height ≤ 28)
    (hne : leaves ≠ [])
    (hleaves : ∀ x ∈ leaves, x.1 < 2 ^ height ∧ x.2.size = 32)
    (hsibMax : sibsBlob.size ≤ 10000) (hsibMod : sibsBlob.size % 32 = 0)
    (heval : merkleDfsEval height leaves sibsBlob [] = some (computedRoot, remSibs))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := mv3FnOps_49, ip := 0, codeSep := cs,
        stack := sibsBlob :: encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: expectedRoot :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    computedRoot = expectedRoot ∧
    remSibs.size = 0 ∧
    merkleDfsAux height leaves sibsBlob [] = some expectedRoot := by
  rw [mv3_ops_49_eq] at hok
  have h := cert_v2_fn99_MERKLE_PRUNED_sound tx idx cfg hcfg fn cs ctrl hact
    expectedRoot computedRoot remSibs height leaves sibsBlob rest altOut
    hH1 hH28 hne hleaves hsibMax hsibMod heval fuel hok
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Reverse Soundness of 512-bit SWAR Program Control Validator (`mv3ProgCtlCheck_ops`):**
    Valid for ALL `fuel : Nat` (no `fuel ≥ 53` lower bound needed, via `runLoop_terminates_stable`). -/
theorem cert_mv3_progCtlCheck_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (ctl : ByteArray) (hctlSz : ctl.size = 64)
    (rest : List ByteArray) (fuel : Nat)
    (hok : (evalOps mv3ProgCtlCheck_ops (ctl :: rest) tx idx cfg fuel).error = none)
    (hstk : (evalOps mv3ProgCtlCheck_ops (ctl :: rest) tx idx cfg fuel).stack = rest) :
    mv3ProgCtlValid ctl := by
  have hstab := runLoop_terminates_stable fuel _ hok 53
  have hiff := cert_mv3_progCtlCheck_iff tx idx cfg hcfg ctl hctlSz rest (fuel + 53) (by omega)
  apply hiff.mp
  change (runLoop (fuel + 53) _).error = none ∧ (runLoop (fuel + 53) _).stack = rest
  rw [hstab]
  exact ⟨hok, hstk⟩

/-! ## Section 2: `ROLE_HEAD` (`mv3FnOps_87`, Input 0) Reverse Soundness -/

/-- **Reverse Soundness of `mv3FnOps_87` (`ROLE_HEAD` header & `PROG_HASH`, `ip = 0..20`):**
    Error-free execution forces stack arity `= 4` (`sk = [shared, phead, prog320, pub96]`),
    `pub96.size = 96`, `prog320.size = 320`, and **`Sha256.sha256 prog320 = pub96.extract 0 32`**! -/
theorem cert_mv3_fn87_prog_hash_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (sk : List ByteArray) (hLenFit : FitsNum (Int.ofNat sk.length))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := mv3FnOps_87, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    ∃ shared phead prog320 pub96 : ByteArray,
      sk = [shared, phead, prog320, pub96] ∧
      pub96.size = 96 ∧
      prog320.size = 320 ∧
      Sha256.sha256 prog320 = pub96.extract 0 32 := by
  have h01 : RunsTo 2
      { ops := mv3FnOps_87, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 2, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 4) :: encodeScriptNum (Int.ofNat sk.length) :: sk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_depth hact (ip87 0 (by decide)) (mv3Fn87_op_c0 0 (by decide))
    apply rt_smallInt 4 hact (ip87 1 (by decide)) (mv3Fn87_op_c0 1 (by decide))
    exact runsTo_refl _
  have hok2 := (runsTo_sound_fwd h01 hok).1
  rcases check_numEqualVerify_encode_sound hcfg hLenFit (fitsNum_small 4 (by decide)) rfl hact
    (by dsimp only; exact ip87 2 (by decide)) (by dsimp only; exact mv3Fn87_op_c0 2 (by decide)) rfl hok2 with ⟨hSkLen, f3, _, hok3, _⟩
  have hSkLenNat : sk.length = 4 := Int.ofNat.inj hSkLen
  cases sk with
  | nil => simp at hSkLenNat
  | cons shared tl1 =>
    cases tl1 with
    | nil => simp at hSkLenNat
    | cons phead tl2 =>
      cases tl2 with
      | nil => simp at hSkLenNat
      | cons prog320 tl3 =>
        cases tl3 with
        | nil => simp at hSkLenNat
        | cons pub96 tl4 =>
          cases tl4 with
          | cons _ _ => simp at hSkLenNat
          | nil =>
            have h36 : RunsTo 4
                { ops := mv3FnOps_87, ip := 3, codeSep := cs, stack := [shared, phead, prog320, pub96], altStack := alt,
                  controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
                { ops := mv3FnOps_87, ip := 7, codeSep := cs,
                  stack := encodeScriptNum (Int.ofNat 96) :: encodeScriptNum (Int.ofNat pub96.size) :: pub96 :: [shared, phead, prog320, pub96],
                  altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
              apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
              apply rt_smallInt 3 hact (ip87 3 (by decide)) (mv3Fn87_op_c0 3 (by decide))
              apply rt_pick hcfg hact (ip87 4 (by decide)) (mv3Fn87_op_c0 4 (by decide)) (fitsNum_small 3 (by decide)) rfl
              apply rt_size hact (ip87 5 (by decide)) (mv3Fn87_op_c0 5 (by decide))
              apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hact (ip87 6 (by decide)) (mv3Fn87_op_c0 6 (by decide)) (by decide) (by decide)
              rw [← mv3s_enc_96]
              exact runsTo_refl _
            have hok7 := (runsTo_sound_fwd h36 hok3).1
            rcases check_numEqualVerify_sound rfl hact (by dsimp only; exact ip87 7 (by decide))
              (by dsimp only; exact mv3Fn87_op_c0 7 (by decide)) rfl hok7 with ⟨⟨av, bv, hav, hbv, heqv⟩, f8, _, hok8, _⟩
            rw [decodeNum_okCfg_encode hcfg (fitsNum_small 96 (by decide))] at hbv
            cases hbv
            have hpubSz : pub96.size = 96 := by
              unfold decodeNum at hav
              split at hav
              · cases hav
              · split at hav
                · cases hav
                · rw [decode_encode_id] at hav; cases hav; exact Int.ofNat.inj heqv
            have h8_14 : RunsTo 6
                { ops := mv3FnOps_87, ip := 8, codeSep := cs, stack := [pub96, shared, phead, prog320, pub96], altStack := alt,
                  controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
                { ops := mv3FnOps_87, ip := 14, codeSep := cs,
                  stack := encodeScriptNum (Int.ofNat 320) :: encodeScriptNum (Int.ofNat prog320.size) ::
                           prog320 :: pub96.extract 32 96 :: pub96.extract 0 32 :: [shared, phead, prog320, pub96],
                  altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
              apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
              apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip87 8 (by decide)) (mv3Fn87_op_c0 8 (by decide)) (by decide) (by decide)
              rw [← mv3s_enc_32]
              apply rt_split hcfg hact (ip87 9 (by decide)) (mv3Fn87_op_c0 9 (by decide)) (fitsNum_small 32 (by decide)) (by omega)
              rw [hpubSz]
              apply rt_smallInt 4 hact (ip87 10 (by decide)) (mv3Fn87_op_c0 10 (by decide))
              apply rt_pick hcfg hact (ip87 11 (by decide)) (mv3Fn87_op_c0 11 (by decide)) (fitsNum_small 4 (by decide)) rfl
              apply rt_size hact (ip87 12 (by decide)) (mv3Fn87_op_c0 12 (by decide))
              apply rt_push (.direct 2) (ByteArray.mk #[0x40, 0x01]) hcfg hact (ip87 13 (by decide)) (mv3Fn87_op_c0 13 (by decide)) (by decide) (by decide)
              rw [← mv3s_enc_320]
              exact runsTo_refl _
            have hok14 := (runsTo_sound_fwd h8_14 hok8).1
            rcases check_numEqualVerify_sound rfl hact (by dsimp only; exact ip87 14 (by decide))
              (by dsimp only; exact mv3Fn87_op_c0 14 (by decide)) rfl hok14 with ⟨⟨av2, bv2, hav2, hbv2, heqv2⟩, f15, _, hok15, _⟩
            rw [decodeNum_okCfg_encode hcfg (fitsNum_small 320 (by decide))] at hbv2
            cases hbv2
            have hprogSz : prog320.size = 320 := by
              unfold decodeNum at hav2
              split at hav2
              · cases hav2
              · split at hav2
                · cases hav2
                · rw [decode_encode_id] at hav2; cases hav2; exact Int.ofNat.inj heqv2
            have h15_19 : RunsTo 4
                { ops := mv3FnOps_87, ip := 15, codeSep := cs,
                  stack := prog320 :: pub96.extract 32 96 :: pub96.extract 0 32 :: [shared, phead, prog320, pub96],
                  altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
                { ops := mv3FnOps_87, ip := 19, codeSep := cs,
                  stack := pub96.extract 0 32 :: Sha256.sha256 prog320 :: prog320 :: pub96.extract 32 96 :: [shared, phead, prog320, pub96],
                  altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
              apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
              apply rt_dup hact (ip87 15 (by decide)) (mv3Fn87_op_c0 15 (by decide))
              apply rt_sha256 hact (ip87 16 (by decide)) (mv3Fn87_op_c0 16 (by decide))
              apply rt_smallInt 3 hact (ip87 17 (by decide)) (mv3Fn87_op_c0 17 (by decide))
              apply rt_roll hcfg hact (ip87 18 (by decide)) (mv3Fn87_op_c0 18 (by decide)) (fitsNum_small 3 (by decide)) rfl
              exact runsTo_refl _
            have hok19 := (runsTo_sound_fwd h15_19 hok15).1
            have hhash := (check_equalVerify_sound rfl hact (by dsimp only; exact ip87 19 (by decide))
              (by dsimp only; exact mv3Fn87_op_c0 19 (by decide)) rfl hok19).1
            exact ⟨shared, phead, prog320, pub96, rfl, hpubSz, hprogSz, hhash⟩

/-- **Reverse Soundness of `mv3FnOps_87` (`ROLE_HEAD` `phead.size = 7144` check, `ip = 56..62`):** -/
theorem cert_mv3_fn87_phead_size_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (shared phead prog320 pub96 : ByteArray) (fuel : Nat)
    (hok : (runLoop fuel
      { ops := mv3FnOps_87, ip := 56, codeSep := cs, stack := [shared, phead, prog320, pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    phead.size = 7144 := by
  have h56 : RunsTo 5
      { ops := mv3FnOps_87, ip := 56, codeSep := cs, stack := [shared, phead, prog320, pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 61, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 7144) :: encodeScriptNum (Int.ofNat phead.size) :: [shared, phead, prog320, pub96],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_smallInt 1 hact (ip87 56 (by decide)) (mv3Fn87_op_c1 16 (by decide))
    apply rt_pick hcfg hact (ip87 57 (by decide)) (mv3Fn87_op_c1 17 (by decide)) (fitsNum_small 1 (by decide)) rfl
    apply rt_size hact (ip87 58 (by decide)) (mv3Fn87_op_c1 18 (by decide))
    apply rt_nip hact (ip87 59 (by decide)) (mv3Fn87_op_c1 19 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0xe8, 0x1b]) hcfg hact (ip87 60 (by decide)) (mv3Fn87_op_c1 20 (by decide)) (by decide) (by decide)
    rw [← mv3s_enc_7144]
    exact runsTo_refl _
  have hok61 := (runsTo_sound_fwd h56 hok).1
  rcases check_numEqualVerify_sound rfl hact (by dsimp only; exact ip87 61 (by decide))
    (by dsimp only; exact mv3Fn87_op_c1 21 (by decide)) rfl hok61 with ⟨⟨av, bv, hav, hbv, heqv⟩, _⟩
  rw [decodeNum_okCfg_encode hcfg (fitsNum_small 7144 (by decide))] at hbv
  cases hbv
  unfold decodeNum at hav
  split at hav
  · cases hav
  · split at hav
    · cases hav
    · rw [decode_encode_id] at hav; cases hav; exact Int.ofNat.inj heqv

/-- **Reverse Soundness of `mv3FnOps_87` (`ROLE_HEAD` degree-8 AIR zero-check bind, `ip = 345..355`):**
    Error-free execution of the packed-17B zero-check terminal check forces `lhs = clZc1`
    (i.e. `EF3.add (EF3.mul eqVal air84) (EF3.mul etaZc outer11) = clZc1`)! -/
theorem cert_mv3_fn87_zc_final_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasMiniVmV3Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (lhs clZc1 : EF3) (hlhsC : lhs.canonical) (hclC : clZc1.canonical)
    (st6 pRem4 outerEvals rx1 : ByteArray) (tail alt : List ByteArray)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := mv3FnOps_87, ip := 345, codeSep := cs,
        stack := encodeScriptNum (pack17 lhs) :: st6 :: pRem4 :: outerEvals :: rx1 ::
                 encodeScriptNum clZc1.c2 :: encodeScriptNum clZc1.c1 :: encodeScriptNum clZc1.c0 :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    lhs = clZc1 := by
  have hlk27 := mv3FnLookup_of_hasTable htbl mv3FnLookup_27
  have hf7 := fitsNum_small 7 (by decide)
  have hfcl0 : FitsNum clZc1.c0 := mv3s_fitsNum_canon hclC.1
  have hfcl1 : FitsNum clZc1.c1 := mv3s_fitsNum_canon hclC.2.1
  have hfcl2 : FitsNum clZc1.c2 := mv3s_fitsNum_canon hclC.2.2
  have hB1 : (0 : Int) ≤ B136 := by decide
  have hPlt : P < 256 ^ 8 := by unfold P pGoldilocks; decide
  have h256_51 : (256 ^ 8 : Int) * B136 + (256 ^ 8 : Int) < 256 ^ 51 := by decide
  have hfcl2B : FitsNum (clZc1.c2 * B136) :=
    fitsNum_of_nonneg_lt (Int.mul_nonneg hclC.2.2.1 hB1)
      (by have : clZc1.c2 * B136 < (256 ^ 8 : Int) * B136 := Int.mul_lt_mul_of_pos_right (Int.lt_trans hclC.2.2.2 hPlt) (by decide)
          have hb : (256 ^ 8 : Int) * B136 < 256 ^ 51 := by decide
          exact Int.lt_trans this hb) (by decide)
  have hfcl12 : FitsNum (clZc1.c1 + clZc1.c2 * B136) :=
    fitsNum_of_nonneg_lt (Int.add_nonneg hclC.2.1.1 (Int.mul_nonneg hclC.2.2.1 hB1))
      (by have h1 := Int.lt_trans hclC.2.1.2 hPlt
          have h2 : clZc1.c2 * B136 < (256 ^ 8 : Int) * B136 := Int.mul_lt_mul_of_pos_right (Int.lt_trans hclC.2.2.2 hPlt) (by decide)
          exact Int.lt_trans (by omega : clZc1.c1 + clZc1.c2 * B136 < (256 ^ 8 : Int) * B136 + (256 ^ 8 : Int)) h256_51) (by decide)
  have hfcl12B : FitsNum ((clZc1.c1 + clZc1.c2 * B136) * B136) := by
    have hlt : clZc1.c1 + clZc1.c2 * B136 < (256 ^ 8 : Int) * B136 + (256 ^ 8 : Int) := by
      have h1 := Int.lt_trans hclC.2.1.2 hPlt
      have h2 : clZc1.c2 * B136 < (256 ^ 8 : Int) * B136 := Int.mul_lt_mul_of_pos_right (Int.lt_trans hclC.2.2.2 hPlt) (by decide)
      omega
    have hbound : ((256 ^ 8 : Int) * B136 + (256 ^ 8 : Int)) * B136 < 256 ^ 51 := by decide
    exact fitsNum_of_nonneg_lt (Int.mul_nonneg (Int.add_nonneg hclC.2.1.1 (Int.mul_nonneg hclC.2.2.1 hB1)) hB1)
      (Int.lt_trans (Int.mul_lt_mul_of_pos_right hlt (by decide)) hbound) (by decide)
  have hclPkEq : clZc1.c0 + (clZc1.c1 + clZc1.c2 * B136) * B136 = pack17 clZc1 := by
    unfold pack17
    have hB2 : B272 = B136 * B136 := by decide
    rw [hB2, Int.add_mul, Int.mul_assoc]; omega
  have hfclPk : FitsNum (pack17 clZc1) := mv3_fitsNum_packedBound (M := PNat) (by decide) (pack17_packedBound clZc1 hclC)
  have hflhsPk : FitsNum (pack17 lhs) := mv3_fitsNum_packedBound (M := PNat) (by decide) (pack17_packedBound lhs hlhsC)
  have hPre : RunsTo 14
      { ops := mv3FnOps_87, ip := 345, codeSep := cs,
        stack := encodeScriptNum (pack17 lhs) :: st6 :: pRem4 :: outerEvals :: rx1 ::
                 encodeScriptNum clZc1.c2 :: encodeScriptNum clZc1.c1 :: encodeScriptNum clZc1.c0 :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 354, codeSep := cs,
        stack := encodeScriptNum (pack17 clZc1) :: encodeScriptNum (pack17 lhs) :: st6 :: pRem4 :: outerEvals :: rx1 :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 5 + (1 + 0))))))))) (by decide)
    apply rt_smallInt 7 hact (ip87 345 (by decide)) (mv3Fn87_op_c8 25 (by decide))
    apply rt_roll hcfg hact (ip87 346 (by decide)) (mv3Fn87_op_c8 26 (by decide)) hf7 (n := 7) rfl
    apply rt_smallInt 7 hact (ip87 347 (by decide)) (mv3Fn87_op_c8 27 (by decide))
    apply rt_roll hcfg hact (ip87 348 (by decide)) (mv3Fn87_op_c8 28 (by decide)) hf7 (n := 7) rfl
    apply rt_smallInt 7 hact (ip87 349 (by decide)) (mv3Fn87_op_c8 29 (by decide))
    apply rt_roll hcfg hact (ip87 350 (by decide)) (mv3Fn87_op_c8 30 (by decide)) hf7 (n := 7) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip87 351 (by decide)) (mv3Fn87_op_c8 31 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn27_PACK17_HORNER_PART hact (ip87 352 (by decide)) (mv3Fn87_op_c8 32 (by decide)) hlk27 decode_mv3FnBody_27
      ⟨hcfg, rfl, rfl, rfl, clZc1.c1, clZc1.c2, _, hfcl1, hfcl2, hfcl2B, hfcl12, hfcl12B, rfl, rfl⟩
    apply rt_add hcfg hact (ip87 353 (by decide)) (mv3Fn87_op_c8 33 (by decide)) hfcl0 hfcl12B (by rw [hclPkEq]; exact hfclPk)
    rw [hclPkEq]
    exact runsTo_refl _
  have hok354 := (runsTo_sound_fwd hPre hok).1
  have hpkEq := (check_numEqualVerify_encode_sound hcfg hflhsPk hfclPk rfl hact
    (by dsimp only; exact ip87 354 (by decide)) (by dsimp only; exact mv3Fn87_op_c8 34 (by decide)) rfl hok354).1
  exact mv3s_pack17_inj hlhsC hclC hpkEq

/-- **Reverse Soundness of `mv3FnOps_87` (`ROLE_HEAD` cyclic shift sumcheck bind, `ip = 433..442`):**
    Error-free execution forces `lhs = clSh1`
    (i.e. `EF3.add (EF3.mul shiftT sh0) (EF3.mul etaSh sh1) = clSh1`)! -/
theorem cert_mv3_fn87_sh_final_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasMiniVmV3Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (lhs clSh1 : EF3) (hlhsC : lhs.canonical) (hclC : clSh1.canonical)
    (st10 pRem7 shEvals ry1 : ByteArray) (tail alt : List ByteArray)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := mv3FnOps_87, ip := 433, codeSep := cs,
        stack := encodeEF3_24 lhs :: st10 :: pRem7 :: shEvals :: ry1 ::
                 encodeScriptNum clSh1.c2 :: encodeScriptNum clSh1.c1 :: encodeScriptNum clSh1.c0 :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    lhs = clSh1 := by
  have hlk43 := mv3s_lk_small htbl 4 0x04 mv3FnBody_43 mv3s_enc_4 mv3FnLookup_43
  have hf7 := fitsNum_small 7 (by decide)
  have hPre : RunsTo 28
      { ops := mv3FnOps_87, ip := 433, codeSep := cs,
        stack := encodeEF3_24 lhs :: st10 :: pRem7 :: shEvals :: ry1 ::
                 encodeScriptNum clSh1.c2 :: encodeScriptNum clSh1.c1 :: encodeScriptNum clSh1.c0 :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 441, codeSep := cs,
        stack := encodeEF3_24 clSh1 :: encodeEF3_24 lhs :: st10 :: pRem7 :: shEvals :: ry1 :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 20 + 0)))))))) (by decide)
    apply rt_smallInt 7 hact (ip87 433 (by decide)) (mv3Fn87_op_c10 33 (by decide))
    apply rt_roll hcfg hact (ip87 434 (by decide)) (mv3Fn87_op_c10 34 (by decide)) hf7 (n := 7) rfl
    apply rt_smallInt 7 hact (ip87 435 (by decide)) (mv3Fn87_op_c10 35 (by decide))
    apply rt_roll hcfg hact (ip87 436 (by decide)) (mv3Fn87_op_c10 36 (by decide)) hf7 (n := 7) rfl
    apply rt_smallInt 7 hact (ip87 437 (by decide)) (mv3Fn87_op_c10 37 (by decide))
    apply rt_roll hcfg hact (ip87 438 (by decide)) (mv3Fn87_op_c10 38 (by decide)) hf7 (n := 7) rfl
    apply rt_smallInt 4 hact (ip87 439 (by decide)) (mv3Fn87_op_c10 39 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (ip87 440 (by decide)) (mv3Fn87_op_c11 0 (by decide)) hlk43 decode_mv3FnBody_43
      ⟨hcfg, rfl, rfl, rfl, clSh1, _, hclC, rfl, rfl⟩
    exact runsTo_refl _
  have hok441 := (runsTo_sound_fwd hPre hok).1
  have henc := (check_equalVerify_sound rfl hact (by dsimp only; exact ip87 441 (by decide))
    (by dsimp only; exact mv3Fn87_op_c11 1 (by decide)) rfl hok441).1
  exact mv3s_encodeEF3_24_inj hlhsC hclC henc

/-- **Reverse Soundness of `mv3FnOps_87` (`ROLE_HEAD` terminal WHIR check, `ip = 654..678`):**
    Error-free execution of Phase 7 forces the exact terminal WHIR identity
    `EF3.mul mleVal (decodeEF3_24 (aux48.extract 24 48)) = clFin`! -/
theorem cert_mv3_fn87_whir_final_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasMiniVmV3Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alpha24 betaSh24 gamma24 eta24 st16 alphaFin alphas0 ry1 rx1 rt0 shared pub96 : ByteArray)
    (clFin mleVal : EF3) (inp0 inp1 : TxInput) (aux48 : ByteArray) (alt : List ByteArray)
    (halFinSz : alphaFin.size = 168)
    (halFinCan : ∀ i < 7, (decodeEF3_24 (alphaFin.extract (24 * i) (24 * (i + 1)))).canonical)
    (hclFinC : clFin.canonical)
    (hin0 : tx.inputs[0]? = some inp0)
    (hin0Ge : 7224 ≤ inp0.unlockingBytecode.size) (hin0Le : inp0.unlockingBytecode.size ≤ 10000)
    (hin1 : tx.inputs[1]? = some inp1)
    (hin1Ge : 9019 ≤ inp1.unlockingBytecode.size) (hin1Le : inp1.unlockingBytecode.size ≤ 10000)
    (hin1Tag : inp1.unlockingBytecode.extract 8970 8971 = ByteArray.mk #[0x30])
    (hin1Aux : inp1.unlockingBytecode.extract 8971 9019 = aux48)
    (haFinIn0Can : ∀ i < 128, (decodeEF3_24 ((inp0.unlockingBytecode.extract 4152 7224).extract (24 * i) (24 * (i + 1)))).canonical)
    (hmleEq : evalMleEF3 (decodeEF3List alphaFin 7) (decodeEF3List (inp0.unlockingBytecode.extract 4152 7224) 128) = [mleVal])
    (hw0C : (decodeEF3_24 (aux48.extract 24 48)).canonical)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := mv3FnOps_87, ip := 654, codeSep := cs,
        stack := [alpha24, betaSh24, gamma24, eta24, st16, alphaFin,
                  encodeScriptNum clFin.c2, encodeScriptNum clFin.c1, encodeScriptNum clFin.c0,
                  alphas0, ry1, rx1, rt0, shared, pub96],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    EF3.mul mleVal (decodeEF3_24 (aux48.extract 24 48)) = clFin := by
  let aFinalIn0 := inp0.unlockingBytecode.extract 4152 7224
  let w0V := decodeEF3_24 (aux48.extract 24 48)
  have haFinIn0Sz : aFinalIn0.size = 3072 := by
    dsimp only [aFinalIn0]; rw [ba_size_extract _ 4152 7224 (by decide)]; omega
  have hauxSz : aux48.size = 48 := by
    rw [← hin1Aux, ba_size_extract _ 8971 9019 (by decide)]; omega
  have haux24Sz : (aux48.extract 24 48).size = 24 := by
    rw [ba_size_extract aux48 24 48 (by decide), hauxSz]; decide
  have hmleC : mleVal.canonical := by
    have hstepCan : ∀ (r : EF3) (l : List EF3), ∀ x ∈ evalMleEF3Step r l, x.canonical := by
      intro r l; induction l using evalMleEF3Step.induct with
      | case1 f0 f1 rest ih2 =>
        intro x hx; simp only [evalMleEF3Step, List.mem_cons] at hx
        rcases hx with rfl | hx'; exact EF3.add_canonical _ _; exact ih2 x hx'
      | case2 _ _ => intro y hy; simp [evalMleEF3Step] at hy
    have hcan : ∀ (rs l : List EF3), rs ≠ [] → ∀ x ∈ evalMleEF3 rs l, x.canonical := by
      intro rs; induction rs with
      | nil => intro _ hne; exact absurd rfl hne
      | cons r rt ih =>
        intro l _ x hx
        cases rt with
        | nil => exact hstepCan r l x hx
        | cons _ _ => exact ih (evalMleEF3Step r l) (List.cons_ne_nil _ _) x hx
    have hne : decodeEF3List alphaFin 7 ≠ [] := by
      intro h; have hlen := congrArg List.length h; simp [decodeEF3List] at hlen
    exact hcan (decodeEF3List alphaFin 7) (decodeEF3List aFinalIn0 128) hne mleVal (by rw [hmleEq]; simp)
  have hlk0 := mv3FnLookup_of_hasTable htbl mv3FnLookup_0
  have hlk86 := mv3FnLookup_of_hasTable htbl mv3FnLookup_86
  have hlk14 := mv3FnLookup_of_hasTable htbl mv3FnLookup_14
  have hlk42 := mv3s_lk_small htbl 9 0x09 mv3FnBody_42 mv3s_enc_9 mv3FnLookup_42
  have hlk35 := mv3s_lk_small htbl 1 0x01 mv3FnBody_35 mv3s_enc_1 mv3FnLookup_35
  have hlk43 := mv3s_lk_small htbl 4 0x04 mv3FnBody_43 mv3s_enc_4 mv3FnLookup_43
  have hf6 := fitsNum_small 6 (by decide); have hf9 := fitsNum_small 9 (by decide)
  have hPre : ∃ c, RunsTo c
      { ops := mv3FnOps_87, ip := 654, codeSep := cs,
        stack := [alpha24, betaSh24, gamma24, eta24, st16, alphaFin,
                  encodeScriptNum clFin.c2, encodeScriptNum clFin.c1, encodeScriptNum clFin.c0,
                  alphas0, ry1, rx1, rt0, shared, pub96],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 677, codeSep := cs,
        stack := [encodeEF3_24 clFin, encodeEF3_24 (EF3.mul mleVal w0V),
                  alpha24, betaSh24, gamma24, eta24, st16, alphaFin, alphas0, ry1, rx1, rt0, shared, pub96],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply Exists.intro
    apply rt_push (.direct 1) (ByteArray.mk #[0x34]) hcfg hact (ip87 654 (by decide)) (mv3Fn87_op_c16 14 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn0_READ_HEAD_EVAL_SLICE hact (ip87 655 (by decide)) (mv3Fn87_op_c16 15 (by decide)) hlk0 decode_mv3FnBody_0
      ⟨hcfg, rfl, rfl, rfl, inp0, hin0, hin0Le, hin0Ge, rfl⟩
    apply rt_smallInt 6 hact (ip87 656 (by decide)) (mv3Fn87_op_c16 16 (by decide))
    apply rt_pick hcfg hact (ip87 657 (by decide)) (mv3Fn87_op_c16 17 (by decide)) hf6 (n := 6) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x59]) hcfg hact (ip87 658 (by decide)) (mv3Fn87_op_c16 18 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn86_EVAL_FINAL_MLE hact (ip87 659 (by decide)) (mv3Fn87_op_c16 19 (by decide)) hlk86 decode_mv3FnBody_86
      ⟨hcfg, htbl, rfl, rfl, 7, aFinalIn0, alphaFin, mleVal, _, by decide, by decide, haFinIn0Sz, halFinSz, haFinIn0Can, halFinCan, hmleEq, rfl, rfl, rfl⟩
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
    exact runsTo_refl _
  obtain ⟨_, hPreRT⟩ := hPre
  have hok677 := (runsTo_sound_fwd hPreRT hok).1
  have henc := (check_equalVerify_sound rfl hact (by dsimp only; exact ip87 677 (by decide))
    (by dsimp only; exact mv3Fn87_op_c16 37 (by decide)) rfl hok677).1
  exact mv3s_encodeEF3_24_inj (EF3.mul_canonical _ _) hclFinC henc

/-! ## Section 3: `ROLE_CODE` (`mv3FnOps_88`, Input 1) Reverse Soundness -/

/-- **Reverse Soundness of `mv3FnOps_88` (`ROLE_CODE` header, `ip = 0..10`):**
    Error-free execution forces stack arity `= 2` (`sk = [aux48, codeBlob]`) and `aux48.size = 48`. -/
theorem cert_mv3_fn88_header_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (sk : List ByteArray) (hLenFit : FitsNum (Int.ofNat sk.length))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := mv3FnOps_88, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    ∃ aux48 codeBlob : ByteArray, sk = [aux48, codeBlob] ∧ aux48.size = 48 := by
  have h01 : RunsTo 2
      { ops := mv3FnOps_88, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_88, ip := 2, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum (Int.ofNat sk.length) :: sk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_depth hact (by rw [MiniVmV3Decode.mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 0 (by decide))
    apply rt_smallInt 2 hact (by rw [MiniVmV3Decode.mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 1 (by decide))
    exact runsTo_refl _
  have hok2 := (runsTo_sound_fwd h01 hok).1
  rcases check_numEqualVerify_encode_sound hcfg hLenFit (fitsNum_small 2 (by decide)) rfl hact
    (by dsimp only; rw [MiniVmV3Decode.mv3FnOps_88_size]; omega) (by dsimp only; exact mv3Fn88_op_c0 2 (by decide)) rfl hok2 with ⟨hSkLen, f3, _, hok3, _⟩
  have hSkLenNat : sk.length = 2 := Int.ofNat.inj hSkLen
  cases sk with
  | nil => simp at hSkLenNat
  | cons aux48 tl1 =>
    cases tl1 with
    | nil => simp at hSkLenNat
    | cons codeBlob tl2 =>
      cases tl2 with
      | cons _ _ => simp at hSkLenNat
      | nil =>
        have h38 : RunsTo 6
            { ops := mv3FnOps_88, ip := 3, codeSep := cs, stack := [aux48, codeBlob], altStack := alt,
              controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := mv3FnOps_88, ip := 9, codeSep := cs,
              stack := encodeScriptNum (Int.ofNat 48) :: encodeScriptNum (Int.ofNat aux48.size) :: aux48 :: [aux48, codeBlob],
              altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
          apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
          apply rt_depth hact (by rw [MiniVmV3Decode.mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 3 (by decide))
          apply rt_smallInt 2 hact (by rw [MiniVmV3Decode.mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 4 (by decide))
          apply rt_sub hcfg hact (by rw [MiniVmV3Decode.mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 5 (by decide))
            (fitsNum_small 2 (by decide)) (fitsNum_small 2 (by decide)) (fitsNum_small 0 (by decide))
          apply rt_pick hcfg hact (by rw [MiniVmV3Decode.mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 6 (by decide)) (fitsNum_small 0 (by decide)) rfl
          apply rt_size hact (by rw [MiniVmV3Decode.mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 7 (by decide))
          apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (by rw [MiniVmV3Decode.mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 8 (by decide)) (by decide) (by decide)
          rw [← mv3s_enc_48]
          exact runsTo_refl _
        have hok9 := (runsTo_sound_fwd h38 hok3).1
        rcases check_numEqualVerify_sound rfl hact (by dsimp only; rw [MiniVmV3Decode.mv3FnOps_88_size]; omega)
          (by dsimp only; exact mv3Fn88_op_c0 9 (by decide)) rfl hok9 with ⟨⟨av, bv, hav, hbv, heqv⟩, _⟩
        rw [decodeNum_okCfg_encode hcfg (fitsNum_small 48 (by decide))] at hbv
        cases hbv
        unfold decodeNum at hav
        split at hav
        · cases hav
        · split at hav
          · cases hav
          · rw [decode_encode_id] at hav; cases hav; exact ⟨aux48, codeBlob, rfl, Int.ofNat.inj heqv⟩

/-- **Reverse Soundness of `mv3FnOps_88` (`ROLE_CODE` AIR check, `ip = 62..68`):**
    Error-free execution forces `computedAir24 = aux48.extract 0 24`! -/
theorem cert_mv3_fn88_air_check_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (computedAir24 shared aux48 codeBlob : ByteArray) (hauxSz : aux48.size = 48)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := mv3FnOps_88, ip := 62, codeSep := cs,
        stack := [computedAir24, shared, aux48, aux48, codeBlob], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    computedAir24 = aux48.extract 0 24 := by
  have hPre : RunsTo 5
      { ops := mv3FnOps_88, ip := 62, codeSep := cs,
        stack := [computedAir24, shared, aux48, aux48, codeBlob], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_88, ip := 67, codeSep := cs,
        stack := [aux48.extract 0 24, computedAir24, shared, aux48, aux48, codeBlob], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_smallInt 2 hact (by rw [MiniVmV3Decode.mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 22 (by decide))
    apply rt_pick hcfg hact (by rw [MiniVmV3Decode.mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 23 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [MiniVmV3Decode.mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 24 (by decide)) (by decide) (by decide)
    rw [← mv3s_enc_24]
    apply rt_split hcfg hact (by rw [MiniVmV3Decode.mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 25 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
    apply rt_drop hact (by rw [MiniVmV3Decode.mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 26 (by decide))
    exact runsTo_refl _
  have hok67 := (runsTo_sound_fwd hPre hok).1
  exact (check_equalVerify_sound rfl hact (by dsimp only; rw [MiniVmV3Decode.mv3FnOps_88_size]; omega)
    (by dsimp only; exact mv3Fn88_op_c1 27 (by decide)) rfl hok67).1

/-- **Reverse Soundness of `mv3FnOps_88` (`ROLE_CODE` W0 check, `ip = 110..116`):**
    Error-free execution forces `computedW0_24 = aux48.extract 24 48`! -/
theorem cert_mv3_fn88_w0_check_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (computedW0_24 shared aux48 codeBlob : ByteArray) (hauxSz : aux48.size = 48)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := mv3FnOps_88, ip := 110, codeSep := cs,
        stack := [computedW0_24, shared, aux48, aux48, codeBlob], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    computedW0_24 = aux48.extract 24 48 := by
  have hPre : RunsTo 5
      { ops := mv3FnOps_88, ip := 110, codeSep := cs,
        stack := [computedW0_24, shared, aux48, aux48, codeBlob], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_88, ip := 115, codeSep := cs,
        stack := [aux48.extract 24 48, computedW0_24, shared, aux48, aux48, codeBlob], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_smallInt 2 hact (by rw [MiniVmV3Decode.mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 30 (by decide))
    apply rt_pick hcfg hact (by rw [MiniVmV3Decode.mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 31 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [MiniVmV3Decode.mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 32 (by decide)) (by decide) (by decide)
    rw [← mv3s_enc_24]
    apply rt_split hcfg hact (by rw [MiniVmV3Decode.mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 33 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
    apply rt_nip hact (by rw [MiniVmV3Decode.mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 34 (by decide))
    rw [hauxSz]
    exact runsTo_refl _
  have hok115 := (runsTo_sound_fwd hPre hok).1
  exact (check_equalVerify_sound rfl hact (by dsimp only; rw [MiniVmV3Decode.mv3FnOps_88_size]; omega)
    (by dsimp only; exact mv3Fn88_op_c2 35 (by decide)) rfl hok115).1

/-! ## Section 4: `ROLE_T0` (`mv3FnOps_89`, Inputs 2 & 3) Reverse Soundness -/

/-- **Reverse Soundness of `mv3FnOps_89` (`ROLE_T0` dual-shard zero-pad, `ip = 0..19`):**
    Error-free execution on `[pad, sibs, leaves]` forces `checkedZeroPadSpec (v2RoleT0PadTarget idx) sibs pad`! -/
theorem cert_mv3_fn89_zeroPad_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (pad sibs leaves : ByteArray) (hidx : idx ≤ 10000) (hsibMax : sibs.size ≤ 10000)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := mv3FnOps_89, ip := 0, codeSep := cs, stack := [pad, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    checkedZeroPadSpec (v2RoleT0PadTarget idx) sibs pad := by
  let target := v2RoleT0PadTarget idx
  have htLe : target ≤ 4800 := by unfold target v2RoleT0PadTarget; split <;> omega
  have hPre : RunsTo 7
      { ops := mv3FnOps_89, ip := 0, codeSep := cs, stack := [pad, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 7, codeSep := cs,
        stack := encodeBool (decide (Int.ofNat idx = Int.ofNat 2)) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) (by decide)
    apply rt_depth hact (ip89 0 (by decide)) (mv3Fn89_op_c0 0 (by decide))
    apply rt_smallInt 3 hact (ip89 1 (by decide)) (mv3Fn89_op_c0 1 (by decide))
    apply rt_numEqVerify hcfg hact (ip89 2 (by decide)) (mv3Fn89_op_c0 2 (by decide))
      (fitsNum_small 3 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (ip89 3 (by decide)) (mv3Fn89_op_c0 3 (by decide)) (by decide) (by decide)
    apply rt_inputIndex hact (ip89 4 (by decide)) (mv3Fn89_op_c0 4 (by decide))
    apply rt_smallInt 2 hact (ip89 5 (by decide)) (mv3Fn89_op_c0 5 (by decide))
    apply rt_numEq hcfg hact (ip89 6 (by decide)) (mv3Fn89_op_c0 6 (by decide))
      (fitsNum_small idx (by omega)) (fitsNum_small 2 (by decide))
    exact runsTo_refl _
  have hBranch : RunsTo 5
      { ops := mv3FnOps_89, ip := 7, codeSep := cs,
        stack := encodeBool (decide (Int.ofNat idx = Int.ofNat 2)) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 12, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat target) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    by_cases h2 : idx = 2
    · have hcond : decide (Int.ofNat idx = Int.ofNat 2) = true := by simp [h2]
      have ht : target = 4800 := by simp [target, v2RoleT0PadTarget, h2]
      rw [hcond, ht]
      have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      have h7 := runsTo_if_enter
        { ops := mv3FnOps_89, ip := 7, codeSep := cs,
          stack := encodeBool true :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool true) (ByteArray.empty :: pad :: sibs :: leaves :: [])
        rfl hact (by dsimp only; exact ip89 7 (by decide)) (by dsimp only; exact mv3Fn89_op_c0 7 (by decide)) rfl
      have h8 := step1_push
        { ops := mv3FnOps_89, ip := 8, codeSep := cs,
          stack := ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (.direct 2) (ByteArray.mk #[0xc0, 0x12]) rfl hcfg hactT
        (by dsimp only; exact ip89 8 (by decide)) (by dsimp only; exact mv3Fn89_op_c0 8 (by decide)) (by decide) (by decide)
      rw [← mv3s_enc_4800] at h8
      have h9 := runsTo_else
        { ops := mv3FnOps_89, ip := 9, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 4800) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true ctrl rfl (by dsimp only; exact ip89 9 (by decide)) (by dsimp only; exact mv3Fn89_op_c0 9 (by decide)) rfl
      have h10 := runsTo_skip_inactive
        { ops := mv3FnOps_89, ip := 10, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 4800) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        1 rfl (by simp [executionIsActive])
        (by dsimp only; rw [MiniVmV3Decode.mv3FnOps_89_size]; omega)
        (fun k hk => by cases k with | zero => dsimp only; rw [mv3Fn89_op_c0 10 (by decide)]; rfl | succ _ => omega)
      have h11 := runsTo_endif
        { ops := mv3FnOps_89, ip := 11, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 4800) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false ctrl rfl (by dsimp only; exact ip89 11 (by decide)) (by dsimp only; exact mv3Fn89_op_c0 11 (by decide)) rfl
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h7 h8) h9) h10) h11)
    · have hcond : decide (Int.ofNat idx = Int.ofNat 2) = false := decide_eq_false (by intro h; exact h2 (Int.ofNat.inj h))
      have ht : target = 4352 := by simp [target, v2RoleT0PadTarget, h2]
      rw [hcond, ht]
      have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      have h7 := runsTo_if_enter
        { ops := mv3FnOps_89, ip := 7, codeSep := cs,
          stack := encodeBool false :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool false) (ByteArray.empty :: pad :: sibs :: leaves :: [])
        rfl hact (by dsimp only; exact ip89 7 (by decide)) (by dsimp only; exact mv3Fn89_op_c0 7 (by decide)) rfl
      have h8 := runsTo_skip_inactive
        { ops := mv3FnOps_89, ip := 8, codeSep := cs,
          stack := ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        1 rfl (by simp [executionIsActive])
        (by dsimp only; rw [MiniVmV3Decode.mv3FnOps_89_size]; omega)
        (fun k hk => by cases k with | zero => dsimp only; rw [mv3Fn89_op_c0 8 (by decide)]; rfl | succ _ => omega)
      have h9 := runsTo_else
        { ops := mv3FnOps_89, ip := 9, codeSep := cs,
          stack := ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false ctrl rfl (by dsimp only; exact ip89 9 (by decide)) (by dsimp only; exact mv3Fn89_op_c0 9 (by decide)) rfl
      have h10 := step1_push
        { ops := mv3FnOps_89, ip := 10, codeSep := cs,
          stack := ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (.direct 2) (ByteArray.mk #[0x00, 0x11]) rfl hcfg hactT
        (by dsimp only; exact ip89 10 (by decide)) (by dsimp only; exact mv3Fn89_op_c0 10 (by decide)) (by decide) (by decide)
      rw [← mv3s_enc_4352] at h10
      have h11 := runsTo_endif
        { ops := mv3FnOps_89, ip := 11, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 4352) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true ctrl rfl (by dsimp only; exact ip89 11 (by decide)) (by dsimp only; exact mv3Fn89_op_c0 11 (by decide)) rfl
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h7 h8) h9) h10) h11)
  have hSubFit : FitsNum (Int.ofNat target - Int.ofNat sibs.size) :=
    fitsNum_of_bounds _ (by simp only [Int.ofNat_eq_natCast]; omega) (by simp only [Int.ofNat_eq_natCast]; omega)
  have hMid : RunsTo 5
      { ops := mv3FnOps_89, ip := 12, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat target) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 17, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat target - Int.ofNat sibs.size) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_smallInt 3 hact (ip89 12 (by decide)) (mv3Fn89_op_c0 12 (by decide))
    apply rt_pick hcfg hact (ip89 13 (by decide)) (mv3Fn89_op_c0 13 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_size hact (ip89 14 (by decide)) (mv3Fn89_op_c0 14 (by decide))
    apply rt_nip hact (ip89 15 (by decide)) (mv3Fn89_op_c0 15 (by decide))
    apply rt_sub hcfg hact (ip89 16 (by decide)) (mv3Fn89_op_c0 16 (by decide))
      (fitsNum_small target (by omega)) (fitsNum_small sibs.size (by omega)) hSubFit
    exact runsTo_refl _
  have hok17 := (runsTo_sound_fwd (runsTo_trans (runsTo_trans hPre hBranch) hMid) hok).1
  rcases step_sound_op (op := .opNum2Bin) rfl (by dsimp only; exact ip89 17 (by decide))
    (by dsimp only; rw [mv3Fn89_op_c0 17 (by decide)]; rfl) hok17 with ⟨f18, _, hok18, _⟩
  by_cases hle : sibs.size ≤ target
  · have hsubEq : Int.ofNat target - Int.ofNat sibs.size = Int.ofNat (target - sibs.size) := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hstep17 : stepOne
        { ops := mv3FnOps_89, ip := 17, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat target - Int.ofNat sibs.size) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        .opNum2Bin =
        { ops := mv3FnOps_89, ip := 18, codeSep := cs,
          stack := ByteArray.mk (List.replicate (target - sibs.size) 0).toArray :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      rw [hsubEq]
      unfold stepOne stepActive
      have hnn : ¬ ((Int.ofNat (target - sibs.size)) < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
      have hmax : (cfg.maxStackItemLength != 0 && decide ((Int.ofNat (target - sibs.size)).toNat > cfg.maxStackItemLength)) = false := by
        change (cfg.maxStackItemLength != 0 && decide (target - sibs.size > cfg.maxStackItemLength)) = false
        rcases hcfg.2.1 with h0 | hge
        · simp [h0]
        · have hng : ¬ (target - sibs.size > cfg.maxStackItemLength) := by omega
          simp only [decide_eq_false hng, Bool.and_false]
      have hdec0 : decodeNum cfg ByteArray.empty false cfg.maxStackItemLength = .ok 0 :=
        decodeNum_okCfg_nonminimal hcfg (by decide)
      simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        decodeNum_okCfg_encode hcfg (fitsNum_small (target - sibs.size) (by omega)), hnn, hmax, hdec0, Int.toNat_natCast]
      change (match padScriptNum (encodeScriptNum 0) (target - sibs.size) with | none => _ | some p => _) = _
      rw [WhirLayer2.padScriptNum_zero (target - sibs.size)]
    rw [hstep17] at hok18
    have hpadEq := (check_equalVerify_sound rfl hact (by dsimp only; exact ip89 18 (by decide))
      (by dsimp only; exact mv3Fn89_op_c0 18 (by decide)) rfl hok18).1
    refine ⟨hle, ?_, ?_⟩
    · rw [hpadEq]; exact Array.size_replicate
    · intro i hi; subst hpadEq; simp
  · exfalso
    have hlt : Int.ofNat target - Int.ofNat sibs.size < 0 := by simp only [Int.ofNat_eq_natCast]; omega
    have hfail : stepOne
        { ops := mv3FnOps_89, ip := 17, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat target - Int.ofNat sibs.size) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        .opNum2Bin =
        fail { ops := mv3FnOps_89, ip := 17, codeSep := cs,
               stack := encodeScriptNum (Int.ofNat target - Int.ofNat sibs.size) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
               altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          .insufficientLength := by
      unfold stepOne stepActive
      simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        decodeNum_okCfg_encode hcfg hSubFit, hlt, ↓reduceIte]
    rw [hfail] at hok18
    exact absurd hok18 (runLoop_fail_error_ne_none f18 _ .insufficientLength)

/-- **Reverse Soundness of `mv3FnOps_89` (`ROLE_T0` per-query fold-vs-final-eval check, `ip = 224..230`):**
    Error-free execution of the 3 `OP_NUMEQUALVERIFY` checks inside Loop 6 forces `lhs = rhs` in `F_{p^3}`! -/
theorem cert_mv3_fn89_fold_eval_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (lhs rhs : EF3) (rest : List ByteArray) (hlhsC : lhs.canonical) (hrhsC : rhs.canonical)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := mv3FnOps_89, ip := 224, codeSep := cs,
        stack := encodeScriptNum lhs.c2 :: encodeScriptNum lhs.c1 :: encodeScriptNum lhs.c0 ::
                 encodeScriptNum rhs.c2 :: encodeScriptNum rhs.c1 :: encodeScriptNum rhs.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    lhs = rhs := by
  have h1 : RunsTo 2
      { ops := mv3FnOps_89, ip := 224, codeSep := cs,
        stack := encodeScriptNum lhs.c2 :: encodeScriptNum lhs.c1 :: encodeScriptNum lhs.c0 ::
                 encodeScriptNum rhs.c2 :: encodeScriptNum rhs.c1 :: encodeScriptNum rhs.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 226, codeSep := cs,
        stack := encodeScriptNum rhs.c2 :: encodeScriptNum lhs.c2 ::
                 encodeScriptNum lhs.c1 :: encodeScriptNum lhs.c0 ::
                 encodeScriptNum rhs.c1 :: encodeScriptNum rhs.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_smallInt 3 hact (ip89 224 (by decide)) (mv3Fn89_op_c5 24 (by decide))
    apply rt_roll hcfg hact (ip89 225 (by decide)) (mv3Fn89_op_c5 25 (by decide)) (fitsNum_small 3 (by decide)) rfl
    exact runsTo_refl _
  have hok226 := (runsTo_sound_fwd h1 hok).1
  rcases check_numEqualVerify_encode_sound hcfg (mv3s_fitsNum_canon hlhsC.2.2) (mv3s_fitsNum_canon hrhsC.2.2) rfl hact
    (by dsimp only; exact ip89 226 (by decide)) (by dsimp only; exact mv3Fn89_op_c5 26 (by decide)) rfl hok226 with ⟨hc2, f227, _, hok227, _⟩
  have h2 : RunsTo 1
      { ops := mv3FnOps_89, ip := 227, codeSep := cs,
        stack := encodeScriptNum lhs.c1 :: encodeScriptNum lhs.c0 ::
                 encodeScriptNum rhs.c1 :: encodeScriptNum rhs.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_89, ip := 228, codeSep := cs,
        stack := encodeScriptNum rhs.c1 :: encodeScriptNum lhs.c1 ::
                 encodeScriptNum lhs.c0 :: encodeScriptNum rhs.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 0) (by decide)
    apply rt_rot hact (ip89 227 (by decide)) (mv3Fn89_op_c5 27 (by decide))
    exact runsTo_refl _
  have hok228 := (runsTo_sound_fwd h2 hok227).1
  rcases check_numEqualVerify_encode_sound hcfg (mv3s_fitsNum_canon hlhsC.2.1) (mv3s_fitsNum_canon hrhsC.2.1) rfl hact
    (by dsimp only; exact ip89 228 (by decide)) (by dsimp only; exact mv3Fn89_op_c5 28 (by decide)) rfl hok228 with ⟨hc1, f229, _, hok229, _⟩
  rcases check_numEqualVerify_encode_sound hcfg (mv3s_fitsNum_canon hrhsC.1) (mv3s_fitsNum_canon hlhsC.1) rfl hact
    (by dsimp only; exact ip89 229 (by decide)) (by dsimp only; exact mv3Fn89_op_c5 29 (by decide)) rfl hok229 with ⟨hc0, _, _, _, _⟩
  cases lhs; cases rhs
  dsimp only at hc0 hc1 hc2
  rw [hc0, hc1, hc2]

end CashVM.MiniVmV3Sound
