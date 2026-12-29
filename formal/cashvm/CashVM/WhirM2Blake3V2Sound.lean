import CashVM.HoareSound
import CashVM.WhirM2Blake3V2Cert

/-!
# CashVM.WhirM2Blake3V2Sound

Reverse-direction / **soundness** theorems (`(runLoop fuel st0).error = none → ...`) for the
shipped zero-Poseidon STARK board leader **`whir-m2-blake3-v2`**
(`stark/submission/private-spend-blake3.open-system.bch-2026.128/whir-m2-blake3-v2`,
`77,484 B`, `1` tx, `8` inputs, `18,842 B` deployed bytecode across `R.hex` + `blob1..blob4`):

1. **8-Input Covenant Pinning & Role Dispatch (`R.hex` + `blob1.hex`):**
   - `whirM2V2_R_pinning_sound`: `AcceptsTx tx cfg fuel` forces `tx.inputs.size = 8`,
     `tx.sourceOutputs.size = 8`, identical `whirM2V2_R` locking bytecode across all 8 inputs,
     and `Sha256.sha256 codeBlob = whirM2V2_blob1Hash` on IN 1.
   - `whirM2V2_R_dispatch_sound`: Error-free execution of `whirM2V2_R_ops` at `inputIdx < 8`
     transports error-free execution directly to `m2v2ExpectedRoleBody inputIdx` with the full
     95-entry `whirM2V2_fnTable` installed.
2. **Cryptographic & Structural Primitive Reverse Soundness:**
   - `cert_m2v2_fn60_UNP_F_sound` (`FpCanon` range check),
   - `cert_m2v2_fn61_UNP_EF_sound` (`EF3.canonical` check),
   - `cert_m2v2_fn50_UNP_EF_PK17_sound` (3-limb `< P` canonical pack check),
   - `cert_m2v2_fn65_CHK_POW_sound` (SHA-256 PoW grinding check),
   - `cert_m2v2_fn30_CHECK_ZEROPAD_sound` & `cert_m2v2_fn85_SPLIT_CHECK_ZEROPAD_sound`
     (non-malleable zero-tail checks),
   - `cert_m2v2_fn84_MERKLE_PRUNED_N_sound` (multi-buffer height-23 Merkle root equality +
     zero trailing sibling bytes, proved in `WhirM2Blake3V2CertMerkle` and bundled here).
3. **All 8 Input Roles Reverse Soundness (including ALL 3 secondary blob SHA-256 hash pins!):**
   - **IN 0 (`fn89`, `ROLE_HEAD`)**: 4-item witness framing (`32 B` `nfBytes`, `5008 B` `proofHead`,
     `3072 B` `fpHi`, `1151 B` `shared`) + terminal WHIR binding equality & clean-stack check.
   - **IN 1 (`fn90`, `ROLE_CODE_W0`)**: 3-item framing (`736 B` `t0Sib2`, `24 B` `aux24Mask`) +
     terminal `aux24Mask` equality & clean-stack check.
   - **IN 2 (`fn91`, `ROLE_CODE_AIR`)**: 4-item framing (`256 B` `t0Sib4`, `3072 B` `fpLo`,
     `96 B` `aux96`) + **unconditional `Sha256.sha256 blob2 = whirM2V2_blob2Hash` pin** +
     terminal `aux96` equality & clean-stack check.
   - **IN 3 (`fn92`, `ROLE_GKR4`)**: 3-item framing +
     **unconditional `Sha256.sha256 blob3 = whirM2V2_blob3Hash` pin** +
     terminal `witPart` (`aux96[72..96)`) equality & clean-stack check.
   - **IN 4 (`fn93`, `ROLE_T0` `idx = 4`)**: 3-item framing (`3712 B`, `5808 B`, `400 B`) +
     terminal `out4[0..24)` equality & clean-stack check.
   - **IN 5 (`fn93`, `ROLE_T0` `idx = 5`)**: 4-item framing (`24 B` `sumSBB`, `4224 B` `leavesB`,
     `2 B` `sCount2`).
   - **IN 6 (`fn94`, `ROLE_T1` `idx = 6`)**: 5-item framing (`2016 B` `mk0Shard3`, `1472 B`
     `mk1Shard1`) + **unconditional `Sha256.sha256 blob4 = whirM2V2_blob4Hash` pin**.
   - **IN 7 (`fn94`, `ROLE_T1` `idx = 7`)**: 3-item framing (`2800 B` `leaves1B`, `2 B` `s1Count2`).
   - **IN 6/7 Shared Epilogue (`fn94`)**: per-query `EF3` fold-vs-final-polynomial equality check.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.WhirM2Blake3V2Sound

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.HoareSound
open CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirM2Blake3V2Bytes CashVM.WhirM2Blake3V2Decode
open CashVM.WhirM2Blake3V2Spec CashVM.WhirM2Blake3V2Cert

/-! ## Local Helpers -/

private theorem m2v2s_size_of_numEq {cfg : VmConfig} (hcfg : OkCfg cfg)
    {bs : ByteArray} {k : Nat} (hk : FitsNum (Int.ofNat k))
    (h : ∃ av bv : Int, decodeNum cfg (encodeScriptNum (Int.ofNat bs.data.size)) = .ok av ∧
                        decodeNum cfg (encodeScriptNum (Int.ofNat k)) = .ok bv ∧ av = bv) :
    bs.size = k := by
  rcases h with ⟨av, bv, hav, hbv, heq⟩
  rw [decodeNum_okCfg_encode hcfg hk] at hbv
  cases hbv
  unfold decodeNum at hav
  split at hav
  · cases hav
  · split at hav
    · cases hav
    · rw [decode_encode_id] at hav
      cases hav
      exact Int.ofNat.inj heq

private theorem m2v2s_empty_of_depth_not_verify {cfg : VmConfig} (hcfg : OkCfg cfg)
    {ops : Array Opcode} (ip : Nat) {cs fuel : Nat} {sk alt : List ByteArray}
    {ctrl : List ControlEntry} {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat}
    (hact : executionIsActive ctrl = true)
    (hip0 : ip < ops.size) (hop0 : ops[ip]'hip0 = .opDepth)
    (hip1 : ip + 1 < ops.size) (hop1 : ops[ip + 1]'hip1 = .opNot)
    (hip2 : ip + 2 < ops.size) (hop2 : ops[ip + 2]'hip2 = .opVerify)
    (hLenFit : FitsNum (Int.ofNat sk.length))
    (hok : (runLoop fuel
      { ops := ops, ip := ip, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    sk = [] := by
  have h01 : RunsTo 2
      { ops := ops, ip := ip, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := ops, ip := ip + 2, codeSep := cs,
        stack := encodeScriptNum (if (Int.ofNat sk.length == 0) = true then 1 else 0) :: sk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_depth hact hip0 hop0
    apply rt_not hcfg hact hip1 hop1 hLenFit
    exact runsTo_refl _
  have hok2 := (runsTo_sound_fwd h01 hok).1
  have htb := (check_verify_sound rfl hact hip2 hop2 rfl hok2).1
  cases sk with
  | nil => rfl
  | cons x xs =>
    have hne : (Int.ofNat (x :: xs).length == 0) = false :=
      beq_false_of_ne (Int.ofNat_ne_zero.mpr (by simp))
    rw [hne] at htb
    simp [toBool, encodeScriptNum, encodeScriptNumBytes, toBoolBytes] at htb

private theorem m2v2s_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem m2v2s_enc_32 : ByteArray.mk #[0x20] = encodeScriptNum (Int.ofNat 32) :=
  (encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem m2v2s_enc_72 : ByteArray.mk #[0x48] = encodeScriptNum (Int.ofNat 72) :=
  (encodeScriptNum_of_pos_bytes 72 [0x48] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem m2v2s_enc_96 : ByteArray.mk #[0x60] = encodeScriptNum (Int.ofNat 96) :=
  (encodeScriptNum_of_pos_bytes 96 [0x60] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem m2v2s_enc_256 : ByteArray.mk #[0x00, 0x01] = encodeScriptNum (Int.ofNat 256) :=
  (encodeScriptNum_of_pos_bytes 256 [0x00, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem m2v2s_enc_400 : ByteArray.mk #[0x90, 0x01] = encodeScriptNum (Int.ofNat 400) :=
  (encodeScriptNum_of_pos_bytes 400 [0x90, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem m2v2s_enc_736 : ByteArray.mk #[0xe0, 0x02] = encodeScriptNum (Int.ofNat 736) :=
  (encodeScriptNum_of_pos_bytes 736 [0xe0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem m2v2s_enc_1151 : ByteArray.mk #[0x7f, 0x04] = encodeScriptNum (Int.ofNat 1151) :=
  (encodeScriptNum_of_pos_bytes 1151 [0x7f, 0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem m2v2s_enc_1472 : ByteArray.mk #[0xc0, 0x05] = encodeScriptNum (Int.ofNat 1472) :=
  (encodeScriptNum_of_pos_bytes 1472 [0xc0, 0x05] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem m2v2s_enc_2016 : ByteArray.mk #[0xe0, 0x07] = encodeScriptNum (Int.ofNat 2016) :=
  (encodeScriptNum_of_pos_bytes 2016 [0xe0, 0x07] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem m2v2s_enc_2800 : ByteArray.mk #[0xf0, 0x0a] = encodeScriptNum (Int.ofNat 2800) :=
  (encodeScriptNum_of_pos_bytes 2800 [0xf0, 0x0a] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem m2v2s_enc_3072 : ByteArray.mk #[0x00, 0x0c] = encodeScriptNum (Int.ofNat 3072) :=
  (encodeScriptNum_of_pos_bytes 3072 [0x00, 0x0c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem m2v2s_enc_3712 : ByteArray.mk #[0x80, 0x0e] = encodeScriptNum (Int.ofNat 3712) :=
  (encodeScriptNum_of_pos_bytes 3712 [0x80, 0x0e] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem m2v2s_enc_4224 : ByteArray.mk #[0x80, 0x10] = encodeScriptNum (Int.ofNat 4224) :=
  (encodeScriptNum_of_pos_bytes 4224 [0x80, 0x10] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem m2v2s_enc_5008 : ByteArray.mk #[0x90, 0x13] = encodeScriptNum (Int.ofNat 5008) :=
  (encodeScriptNum_of_pos_bytes 5008 [0x90, 0x13] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem m2v2s_enc_5808 : ByteArray.mk #[0xb0, 0x16] = encodeScriptNum (Int.ofNat 5808) :=
  (encodeScriptNum_of_pos_bytes 5808 [0xb0, 0x16] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

/-! ### Fast O(log N) Opcode Accessors for `fn89..fn94` -/

private theorem snd_fn90_c0 (i : Nat) (hi : i < 40) :
    m2v2FnOps_90[i]'(by rw [m2v2FnOps_90_size]; omega) = m2v2Fn_90__c0[i]'(by rw [m2v2Fn_90__sz_c0]; omega) := by
  simp only [m2v2FnOps_90]; rw [Array.getElem_append_left (by rw [m2v2Fn_90__sz_c0]; omega)]

private theorem snd_fn90_c1 (i : Nat) (hi : i < 6) :
    m2v2FnOps_90[40 + i]'(by rw [m2v2FnOps_90_size]; omega) = m2v2Fn_90__c1[i]'(by rw [m2v2Fn_90__sz_c1]; omega) := by
  simp only [m2v2FnOps_90]
  rw [Array.getElem_append_right (by rw [m2v2Fn_90__sz_c0]; omega)]
  simp only [m2v2Fn_90__sz_c0, Nat.add_sub_cancel_left]

private theorem snd_fn91_c0 (i : Nat) (hi : i < 40) :
    m2v2FnOps_91[i]'(by rw [m2v2FnOps_91_size]; omega) = m2v2Fn_91__c0[i]'(by rw [m2v2Fn_91__sz_c0]; omega) := by
  simp only [m2v2FnOps_91]
  rw [Array.getElem_append_left (by rw [m2v2Fn_91__sz_t0_0]; omega)]
  simp only [m2v2Fn_91__t0_0]; rw [Array.getElem_append_left (by rw [m2v2Fn_91__sz_c0]; omega)]

private theorem snd_fn91_c2 (i : Nat) (hi : i < 15) :
    m2v2FnOps_91[80 + i]'(by rw [m2v2FnOps_91_size]; omega) = m2v2Fn_91__c2[i]'(by rw [m2v2Fn_91__sz_c2]; omega) := by
  simp only [m2v2FnOps_91]
  rw [Array.getElem_append_right (by rw [m2v2Fn_91__sz_t0_0]; omega)]
  simp only [m2v2Fn_91__sz_t0_0, Nat.add_sub_cancel_left]

private theorem snd_fn92_c0 (i : Nat) (hi : i < 40) :
    m2v2FnOps_92[i]'(by rw [m2v2FnOps_92_size]; omega) = m2v2Fn_92__c0[i]'(by rw [m2v2Fn_92__sz_c0]; omega) := by
  simp only [m2v2FnOps_92]
  rw [Array.getElem_append_left (by rw [m2v2Fn_92__sz_t0_0]; omega)]
  simp only [m2v2Fn_92__t0_0]; rw [Array.getElem_append_left (by rw [m2v2Fn_92__sz_c0]; omega)]

private theorem snd_fn92_c2 (i : Nat) (hi : i < 21) :
    m2v2FnOps_92[80 + i]'(by rw [m2v2FnOps_92_size]; omega) = m2v2Fn_92__c2[i]'(by rw [m2v2Fn_92__sz_c2]; omega) := by
  simp only [m2v2FnOps_92]
  rw [Array.getElem_append_right (by rw [m2v2Fn_92__sz_t0_0]; omega)]
  simp only [m2v2Fn_92__sz_t0_0, Nat.add_sub_cancel_left]

/-! ## Section 1: Locking Script `R.hex` Pinning & 8-Input Dispatch Reverse Soundness -/

/-- **Reverse Soundness of `R.hex` (`70 B`, 8-Input Covenant Pinning & `SHA256(blob1)` Lock):**
    Any transaction accepted by `R.hex` on input 0 MUST have exactly 8 inputs, identical
    `whirM2V2_R` locking bytecode across all 8 inputs, and a code blob on IN 1 whose SHA-256
    equals `whirM2V2_blob1Hash`! -/
theorem whirM2V2_R_pinning_sound
    (tx : Tx) (cfg : VmConfig) (fuel : Nat)
    (hcfg : OkCfg cfg) (hpos : 0 < tx.inputs.size)
    (hlock0 : ∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = whirM2V2_R)
    (hacc : AcceptsTx tx cfg fuel) :
    WhirM2V2CrossInputBinding tx whirM2V2_R whirM2V2_blob1Hash :=
  whirM2V2_R_e2e_pinning tx cfg fuel hcfg hpos hlock0 hacc

/-- **Reverse Soundness of `R.hex` + `blob1.hex` 8-Input Role Dispatch:**
    Error-free execution of `whirM2V2_R_ops` at any `inputIdx < 8` with shipped `blob1` on IN 1
    transports error-free execution directly to `m2v2ExpectedRoleBody inputIdx` (`fn89..fn94`)
    with all 95 `blob1` functions installed in `fnTable`! -/
theorem whirM2V2_R_dispatch_sound
    (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray) (roleOps : Array Opcode)
    (hN8 : tx.inputs.size = 8) (hSrc8 : tx.sourceOutputs.size = 8) (hidx : inputIdx < 8)
    (hAllR : ∀ k : Nat, (hk : k < 8) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirM2V2_R)
    (u1Tail : ByteArray)
    (hU1 : (tx.inputs[1]'(by omega)).unlockingBytecode =
      ByteArray.mk #[0x4d, 0xc8, 0x22] ++ whirM2V2_blob1 ++ u1Tail)
    (hU1Sz : (tx.inputs[1]'(by omega)).unlockingBytecode.size ≤ 10000)
    (hdecRole : decodeBytecode (m2v2ExpectedRoleBody inputIdx) = some roleOps)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := whirM2V2_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }).error = none) :
    (runLoop fuel
      { ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [
          .callFrame whirM2V2_blob1_ops 302 0,
          .callFrame whirM2V2_R_ops 33 0
        ],
        fnTable := whirM2V2_fnTable ++ [(ByteArray.mk #[0x81], whirM2V2_blob1)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }).error = none :=
  (runsTo_sound_fwd (whirM2V2_R_e2e_dispatch tx inputIdx cfg hcfg sk roleOps hN8 hSrc8 hidx hAllR u1Tail hU1 hU1Sz hdecRole) hok).1

/-! ## Section 2: Cryptographic & Structural Primitive Reverse Soundness -/

/-- Reverse soundness of `fn60` (`UNP_F`): error-free execution forces canonical `F_p` (`0 ≤ x < P`). -/
theorem cert_m2v2_fn60_UNP_F_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray))
    (bs : ByteArray) (hbsSz : bs.size = 8) (rest : List ByteArray)
    (fuel : Nat) (hfuel : fuel ≥ 7)
    (hok : (runLoop fuel
      { ops := m2v2FnOps_60, ip := 0, codeSep := 0, stack := bs :: rest, altStack := [],
        controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none)
    (hstk : (runLoop fuel
      { ops := m2v2FnOps_60, ip := 0, codeSep := 0, stack := bs :: rest, altStack := [],
        controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).stack =
      encodeScriptNum (Int.ofNat (decodeNatLE bs.data.toList)) :: rest) :
    FpCanon (Int.ofNat (decodeNatLE bs.data.toList)) :=
  (cert_m2v2_fn60_UNP_F_iff tx idx cfg hcfg fn bs hbsSz rest fuel hfuel).mp ⟨hok, hstk⟩

/-- Reverse soundness of `fn61` (`UNP_EF`): error-free execution forces canonical `EF3`. -/
theorem cert_m2v2_fn61_UNP_EF_sound
    (bs : ByteArray) (rest : List ByteArray) (tx : Tx) (idx : Nat)
    (cfg : VmConfig) (hcfg : OkCfg cfg) (hsz : bs.size = 24) (fuel : Nat) (hfuel : fuel ≥ 24)
    (hok : (evalOps m2v2FnOps_61 (bs :: rest) tx idx cfg fuel).error = none)
    (hstk : (evalOps m2v2FnOps_61 (bs :: rest) tx idx cfg fuel).stack =
      encodeScriptNum (decodeEF3_24 bs).c2 :: encodeScriptNum (decodeEF3_24 bs).c1 ::
      encodeScriptNum (decodeEF3_24 bs).c0 :: rest) :
    (decodeEF3_24 bs).canonical :=
  (cert_m2v2_fn61_UNP_EF_iff bs rest tx idx cfg hcfg hsz fuel hfuel).mp ⟨hok, hstk⟩

/-- Reverse soundness of `fn50` (`UNP_EF_PK17`): error-free execution forces all 3 limbs `< P`. -/
theorem cert_m2v2_fn50_UNP_EF_PK17_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat)
    (bs : ByteArray) (rest : List ByteArray) (hbs : bs.size = 24)
    (hok : (runLoop 30
      { ops := m2v2FnOps_50, ip := 0, codeSep := cs, stack := bs :: rest, altStack := alt,
        controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    decodeScriptNum (bs.extract 0 8 ++ ByteArray.mk #[0x00]) < P ∧
    decodeScriptNum (bs.extract 8 16 ++ ByteArray.mk #[0x00]) < P ∧
    decodeScriptNum (bs.extract 16 24 ++ ByteArray.mk #[0x00]) < P :=
  (cert_m2v2_fn50_UNP_EF_PK17_iff tx idx cfg hcfg fn alt cs bs rest hbs).1.mp hok

/-- Reverse soundness of `fn65` (`CHK_POW`): error-free execution forces `chkPowValid state nonce bound`. -/
theorem cert_m2v2_fn65_CHK_POW_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray))
    (nonce state : ByteArray) (hstSz : state.size ≤ 64) (hnoSz : nonce.size ≤ 64)
    (bound : Int) (hbdFit : FitsNum bound) (rest : List ByteArray) (fuel : Nat) (hfuel : fuel ≥ 16)
    (hok : (runLoop fuel
      { ops := m2v2FnOps_65, ip := 0, codeSep := 0,
        stack := encodeScriptNum bound :: nonce :: state :: rest,
        altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none)
    (hstk : (runLoop fuel
      { ops := m2v2FnOps_65, ip := 0, codeSep := 0,
        stack := encodeScriptNum bound :: nonce :: state :: rest,
        altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).stack =
      chkPowNext state nonce :: rest) :
    chkPowValid state nonce bound :=
  (cert_m2v2_fn65_CHK_POW_iff tx idx cfg hcfg fn nonce state hstSz hnoSz bound hbdFit rest fuel hfuel).mp ⟨hok, hstk⟩

/-- Reverse soundness of `fn30` (`CHECK_ZEROPAD`): error-free execution forces zero-filled tail. -/
theorem cert_m2v2_fn30_CHECK_ZEROPAD_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat)
    (buf : ByteArray) (n : Nat) (hnLe : n ≤ buf.size) (hbufMax : buf.size ≤ 10000)
    (rest : List ByteArray)
    (hok : (runLoop 13
      { ops := m2v2FnOps_30, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: buf :: rest,
        altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    buf.extract n buf.size = m2v2ZeroBytes (buf.size - n) :=
  (cert_m2v2_fn30_CHECK_ZEROPAD_iff tx idx cfg hcfg fn alt cs buf n hnLe hbufMax rest).1.mp hok

/-- Reverse soundness of `fn85` (`SPLIT_CHECK_ZEROPAD`): error-free execution forces exact length & zero tail. -/
theorem cert_m2v2_fn85_SPLIT_CHECK_ZEROPAD_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn)
    (alt : List ByteArray) (cs : Nat)
    (buf : ByteArray) (target n : Nat) (hbufMax : buf.size ≤ 10000) (htMax : target ≤ 10000) (hnMax : n ≤ 10000)
    (rest : List ByteArray)
    (hok : (runLoop 26
      { ops := m2v2FnOps_85, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat target) :: buf :: rest,
        altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    buf.size = target ∧ n ≤ target ∧ buf.extract n target = m2v2ZeroBytes (target - n) :=
  (cert_m2v2_fn85_SPLIT_CHECK_ZEROPAD_iff tx idx cfg hcfg fn htbl alt cs buf target n hbufMax htMax hnMax rest).1.mp hok

/-! ## Section 3: IN 0 (`fn89`, `ROLE_HEAD`) Reverse Soundness -/

/-- **Reverse Soundness of `fn89` (`ROLE_HEAD` header, `ip = 0..25`):**
    Error-free execution on ANY input stack `sk` forces exact arity 4
    (`sk = [shared, fpHi, proofHead, nfBytes]`) and exact witness sizes
    `nfBytes.size = 32`, `proofHead.size = 5040`, `fpHi.size = 3072`, `shared.size = 1151`. -/
theorem cert_m2v2_fn89_header_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (sk : List ByteArray) (hLenFit : FitsNum (Int.ofNat sk.length))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := m2v2FnOps_89, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    ∃ shared fpHi proofHead nfBytes : ByteArray,
      sk = [shared, fpHi, proofHead, nfBytes] ∧
      nfBytes.size = 32 ∧ proofHead.size = 5008 ∧ fpHi.size = 3072 ∧ shared.size = 1151 := by
  have h01 : RunsTo 2
      { ops := m2v2FnOps_89, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 2, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 4) :: encodeScriptNum (Int.ofNat sk.length) :: sk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_depth hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 0 (by decide)]; rfl)
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 1 (by decide)]; rfl)
    exact runsTo_refl _
  have hok2 := (runsTo_sound_fwd h01 hok).1
  rcases check_numEqualVerify_encode_sound hcfg hLenFit (fitsNum_small 4 (by decide)) rfl hact
    (by dsimp only; rw [m2v2FnOps_89_size]; omega) (by dsimp only; rw [fn89_op_c0 2 (by decide)]; rfl) rfl hok2 with ⟨hSkLen, f3, _, hok3, _⟩
  have hSkLenNat : sk.length = 4 := Int.ofNat.inj hSkLen
  rcases sk with _ | ⟨shared, sk1⟩; · simp at hSkLenNat
  rcases sk1 with _ | ⟨fpHi, sk2⟩; · simp at hSkLenNat
  rcases sk2 with _ | ⟨proofHead, sk3⟩; · simp at hSkLenNat
  rcases sk3 with _ | ⟨nfBytes, sk4⟩; · simp at hSkLenNat
  have hnil : sk4 = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hSkLenNat; omega)
  subst hnil
  -- `3..8`: `nfBytes.size = 32`
  have h37 : RunsTo 5
      { ops := m2v2FnOps_89, ip := 3, codeSep := cs, stack := [shared, fpHi, proofHead, nfBytes], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 8, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 32) :: encodeScriptNum (Int.ofNat nfBytes.data.size) :: [shared, fpHi, proofHead, nfBytes],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 3 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 4 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_size hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 5 (by decide)]; rfl)
    apply rt_nip hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 6 (by decide)]; rfl)
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 7 (by decide)]; rfl) (by decide) (by decide)
    rw [m2v2s_enc_32]; exact runsTo_refl _
  have hok8 := (runsTo_sound_fwd h37 hok3).1
  rcases check_numEqualVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_89_size]; omega)
    (by dsimp only; rw [fn89_op_c0 8 (by decide)]; rfl) rfl hok8 with ⟨hNf, f9, _, hok9, _⟩
  have hNfSz : nfBytes.size = 32 := m2v2s_size_of_numEq hcfg (fitsNum_small 32 (by decide)) hNf
  -- `9..14`: `proofHead.size = 5008`
  have h913 : RunsTo 5
      { ops := m2v2FnOps_89, ip := 9, codeSep := cs, stack := [shared, fpHi, proofHead, nfBytes], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 14, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 5008) :: encodeScriptNum (Int.ofNat proofHead.data.size) :: [shared, fpHi, proofHead, nfBytes],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_smallInt 2 hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 9 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 10 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    apply rt_size hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 11 (by decide)]; rfl)
    apply rt_nip hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 12 (by decide)]; rfl)
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 13 (by decide)]; rfl) (by decide) (by decide)
    rw [m2v2s_enc_5008]; exact runsTo_refl _
  have hok14 := (runsTo_sound_fwd h913 hok9).1
  rcases check_numEqualVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_89_size]; omega)
    (by dsimp only; rw [fn89_op_c0 14 (by decide)]; rfl) rfl hok14 with ⟨hPh, f15, _, hok15, _⟩
  have hPhSz : proofHead.size = 5008 := m2v2s_size_of_numEq hcfg (fitsNum_small 5008 (by decide)) hPh
  -- `15..20`: `fpHi.size = 3072`
  have h1519 : RunsTo 5
      { ops := m2v2FnOps_89, ip := 15, codeSep := cs, stack := [shared, fpHi, proofHead, nfBytes], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 20, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 3072) :: encodeScriptNum (Int.ofNat fpHi.data.size) :: [shared, fpHi, proofHead, nfBytes],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_smallInt 1 hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 15 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 16 (by decide)]; rfl) (fitsNum_small 1 (by decide)) rfl
    apply rt_size hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 17 (by decide)]; rfl)
    apply rt_nip hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 18 (by decide)]; rfl)
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 19 (by decide)]; rfl) (by decide) (by decide)
    rw [m2v2s_enc_3072]; exact runsTo_refl _
  have hok20 := (runsTo_sound_fwd h1519 hok15).1
  rcases check_numEqualVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_89_size]; omega)
    (by dsimp only; rw [fn89_op_c0 20 (by decide)]; rfl) rfl hok20 with ⟨hFp, f21, _, hok21, _⟩
  have hFpSz : fpHi.size = 3072 := m2v2s_size_of_numEq hcfg (fitsNum_small 3072 (by decide)) hFp
  -- `21..25`: `shared.size = 1151`
  have h2124 : RunsTo 4
      { ops := m2v2FnOps_89, ip := 21, codeSep := cs, stack := [shared, fpHi, proofHead, nfBytes], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 25, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 1151) :: encodeScriptNum (Int.ofNat shared.data.size) :: [shared, fpHi, proofHead, nfBytes],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
    apply rt_dup hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 21 (by decide)]; rfl)
    apply rt_size hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 22 (by decide)]; rfl)
    apply rt_nip hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 23 (by decide)]; rfl)
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c0 24 (by decide)]; rfl) (by decide) (by decide)
    rw [m2v2s_enc_1151]; exact runsTo_refl _
  have hok25 := (runsTo_sound_fwd h2124 hok21).1
  rcases check_numEqualVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_89_size]; omega)
    (by dsimp only; rw [fn89_op_c0 25 (by decide)]; rfl) rfl hok25 with ⟨hSh, _⟩
  exact ⟨shared, fpHi, proofHead, nfBytes, rfl, hNfSz, hPhSz, hFpSz, m2v2s_size_of_numEq hcfg (fitsNum_small 1151 (by decide)) hSh⟩

/-- **Reverse Soundness of `fn89` (`ROLE_HEAD` terminal WHIR binding check, `ip = 673..678`):**
    Error-free execution of the final verification epilogue forces exact byte equality `lhs = rhs`
    (i.e. `encodeEF3_24 (EF3.mul mleVal w0) = encodeEF3_24 clFin`) AND empty residual stack `rest = []`! -/
theorem cert_m2v2_fn89_whir_final_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (rhs lhs : ByteArray) (rest : List ByteArray) (hLenFit : FitsNum (Int.ofNat rest.length))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := m2v2FnOps_89, ip := 673, codeSep := cs, stack := rhs :: lhs :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    lhs = rhs ∧ rest = [] := by
  rcases check_equalVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_89_size]; omega)
    (by dsimp only; rw [fn89_op_c16 33 (by decide)]; rfl) rfl hok with ⟨heq, f1, _, hok1, _⟩
  have hEmp := m2v2s_empty_of_depth_not_verify hcfg 674 hact
    (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c16 34 (by decide)]; rfl)
    (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c16 35 (by decide)]; rfl)
    (by rw [m2v2FnOps_89_size]; omega) (by rw [fn89_op_c16 36 (by decide)]; rfl) hLenFit hok1
  exact ⟨heq, hEmp⟩

/-! ## Section 4: IN 1 (`fn90`, `ROLE_CODE_W0`) Reverse Soundness -/

/-- **Reverse Soundness of `fn90` (`ROLE_CODE_W0` header, `ip = 0..12`):**
    Error-free execution forces exact arity 3 (`sk = [t0Sib2, aux24Mask, codeBlob1]`) and
    exact witness sizes `t0Sib2.size = 736` and `aux24Mask.size = 24`. -/
theorem cert_m2v2_fn90_header_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (sk : List ByteArray) (hLenFit : FitsNum (Int.ofNat sk.length))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := m2v2FnOps_90, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    ∃ t0Sib2 aux24Mask codeBlob1 : ByteArray,
      sk = [t0Sib2, aux24Mask, codeBlob1] ∧ t0Sib2.size = 736 ∧ aux24Mask.size = 24 := by
  have h01 : RunsTo 2
      { ops := m2v2FnOps_90, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_90, ip := 2, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum (Int.ofNat sk.length) :: sk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_depth hact (by rw [m2v2FnOps_90_size]; omega) (by rw [snd_fn90_c0 0 (by decide)]; rfl)
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_90_size]; omega) (by rw [snd_fn90_c0 1 (by decide)]; rfl)
    exact runsTo_refl _
  have hok2 := (runsTo_sound_fwd h01 hok).1
  rcases check_numEqualVerify_encode_sound hcfg hLenFit (fitsNum_small 3 (by decide)) rfl hact
    (by dsimp only; rw [m2v2FnOps_90_size]; omega) (by dsimp only; rw [snd_fn90_c0 2 (by decide)]; rfl) rfl hok2 with ⟨hSkLen, f3, _, hok3, _⟩
  have hSkLenNat : sk.length = 3 := Int.ofNat.inj hSkLen
  rcases sk with _ | ⟨t0Sib2, sk1⟩; · simp at hSkLenNat
  rcases sk1 with _ | ⟨aux24Mask, sk2⟩; · simp at hSkLenNat
  rcases sk2 with _ | ⟨codeBlob1, sk3⟩; · simp at hSkLenNat
  have hnil : sk3 = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hSkLenNat; omega)
  subst hnil
  have h34 : RunsTo 2
      { ops := m2v2FnOps_90, ip := 3, codeSep := cs, stack := [t0Sib2, aux24Mask, codeBlob1], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_90, ip := 5, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 736) :: encodeScriptNum (Int.ofNat t0Sib2.data.size) :: [t0Sib2, aux24Mask, codeBlob1],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_size hact (by rw [m2v2FnOps_90_size]; omega) (by rw [snd_fn90_c0 3 (by decide)]; rfl)
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_90_size]; omega) (by rw [snd_fn90_c0 4 (by decide)]; rfl) (by decide) (by decide)
    rw [m2v2s_enc_736]; exact runsTo_refl _
  have hok5 := (runsTo_sound_fwd h34 hok3).1
  rcases check_numEqualVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_90_size]; omega)
    (by dsimp only; rw [snd_fn90_c0 5 (by decide)]; rfl) rfl hok5 with ⟨hSib, f6, _, hok6, _⟩
  have hSibSz : t0Sib2.size = 736 := m2v2s_size_of_numEq hcfg (fitsNum_small 736 (by decide)) hSib
  have h611 : RunsTo 6
      { ops := m2v2FnOps_90, ip := 6, codeSep := cs, stack := [t0Sib2, aux24Mask, codeBlob1], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_90, ip := 12, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 24) :: encodeScriptNum (Int.ofNat aux24Mask.data.size) :: [aux24Mask],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
    apply rt_drop hact (by rw [m2v2FnOps_90_size]; omega) (by rw [snd_fn90_c0 6 (by decide)]; rfl)
    apply rt_nip hact (by rw [m2v2FnOps_90_size]; omega) (by rw [snd_fn90_c0 7 (by decide)]; rfl)
    apply rt_dup hact (by rw [m2v2FnOps_90_size]; omega) (by rw [snd_fn90_c0 8 (by decide)]; rfl)
    apply rt_size hact (by rw [m2v2FnOps_90_size]; omega) (by rw [snd_fn90_c0 9 (by decide)]; rfl)
    apply rt_nip hact (by rw [m2v2FnOps_90_size]; omega) (by rw [snd_fn90_c0 10 (by decide)]; rfl)
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_90_size]; omega) (by rw [snd_fn90_c0 11 (by decide)]; rfl) (by decide) (by decide)
    rw [m2v2s_enc_24]; exact runsTo_refl _
  have hok12 := (runsTo_sound_fwd h611 hok6).1
  rcases check_numEqualVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_90_size]; omega)
    (by dsimp only; rw [snd_fn90_c0 12 (by decide)]; rfl) rfl hok12 with ⟨hAux, _⟩
  exact ⟨t0Sib2, aux24Mask, codeBlob1, rfl, hSibSz, m2v2s_size_of_numEq hcfg (fitsNum_small 24 (by decide)) hAux⟩

/-- **Reverse Soundness of `fn90` (`ROLE_CODE_W0` terminal `aux24Mask` check, `ip = 40..46`):**
    Error-free execution forces `computedMask24 = aux24Mask` AND empty residual stack `rest = []`. -/
theorem cert_m2v2_fn90_mask_check_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (computedMask24 shared aux24Mask : ByteArray) (rest : List ByteArray) (hLenFit : FitsNum (Int.ofNat rest.length))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := m2v2FnOps_90, ip := 40, codeSep := cs, stack := computedMask24 :: shared :: aux24Mask :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    computedMask24 = aux24Mask ∧ rest = [] := by
  have h40 : RunsTo 1
      { ops := m2v2FnOps_90, ip := 40, codeSep := cs, stack := computedMask24 :: shared :: aux24Mask :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_90, ip := 41, codeSep := cs, stack := computedMask24 :: aux24Mask :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 0) (by decide)
    apply rt_nip hact (by rw [m2v2FnOps_90_size]; omega) (by rw [snd_fn90_c1 0 (by decide)]; rfl)
    exact runsTo_refl _
  have hok41 := (runsTo_sound_fwd h40 hok).1
  rcases check_equalVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_90_size]; omega)
    (by dsimp only; rw [snd_fn90_c1 1 (by decide)]; rfl) rfl hok41 with ⟨heq, f42, _, hok42, _⟩
  have hEmp := m2v2s_empty_of_depth_not_verify hcfg 42 hact
    (by rw [m2v2FnOps_90_size]; omega) (by rw [snd_fn90_c1 2 (by decide)]; rfl)
    (by rw [m2v2FnOps_90_size]; omega) (by rw [snd_fn90_c1 3 (by decide)]; rfl)
    (by rw [m2v2FnOps_90_size]; omega) (by rw [snd_fn90_c1 4 (by decide)]; rfl) hLenFit hok42
  exact ⟨heq.symm, hEmp⟩

/-! ## Section 5: IN 2 (`fn91`, `ROLE_CODE_AIR` — `SHA256(blob2)` Pin!) Reverse Soundness -/

/-- **Reverse Soundness of `fn91` (`ROLE_CODE_AIR` framing & `SHA256(blob2)` authentication, `ip = 0..22`):**
    Error-free execution on ANY input stack `sk` forces exact arity 4
    (`sk = [t0Sib4, fpLo, aux96, blob2]`), exact sizes `t0Sib4.size = 256`, `fpLo.size = 3072`,
    `aux96.size = 96`, AND **unconditional `Sha256.sha256 blob2 = whirM2V2_blob2Hash`**! -/
theorem cert_m2v2_fn91_blob2_auth_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (sk : List ByteArray) (hLenFit : FitsNum (Int.ofNat sk.length))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := m2v2FnOps_91, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    ∃ t0Sib4 fpLo aux96 blob2 : ByteArray,
      sk = [t0Sib4, fpLo, aux96, blob2] ∧
      t0Sib4.size = 256 ∧ fpLo.size = 3072 ∧ aux96.size = 96 ∧
      Sha256.sha256 blob2 = whirM2V2_blob2Hash := by
  have h01 : RunsTo 2
      { ops := m2v2FnOps_91, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_91, ip := 2, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 4) :: encodeScriptNum (Int.ofNat sk.length) :: sk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_depth hact (by rw [m2v2FnOps_91_size]; omega) (by rw [snd_fn91_c0 0 (by decide)]; rfl)
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_91_size]; omega) (by rw [snd_fn91_c0 1 (by decide)]; rfl)
    exact runsTo_refl _
  have hok2 := (runsTo_sound_fwd h01 hok).1
  rcases check_numEqualVerify_encode_sound hcfg hLenFit (fitsNum_small 4 (by decide)) rfl hact
    (by dsimp only; rw [m2v2FnOps_91_size]; omega) (by dsimp only; rw [snd_fn91_c0 2 (by decide)]; rfl) rfl hok2 with ⟨hSkLen, f3, _, hok3, _⟩
  have hSkLenNat : sk.length = 4 := Int.ofNat.inj hSkLen
  rcases sk with _ | ⟨t0Sib4, sk1⟩; · simp at hSkLenNat
  rcases sk1 with _ | ⟨fpLo, sk2⟩; · simp at hSkLenNat
  rcases sk2 with _ | ⟨aux96, sk3⟩; · simp at hSkLenNat
  rcases sk3 with _ | ⟨blob2, sk4⟩; · simp at hSkLenNat
  have hnil : sk4 = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hSkLenNat; omega)
  subst hnil
  -- `3..5`: `t0Sib4.size = 256`
  have h34 : RunsTo 2
      { ops := m2v2FnOps_91, ip := 3, codeSep := cs, stack := [t0Sib4, fpLo, aux96, blob2], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_91, ip := 5, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 256) :: encodeScriptNum (Int.ofNat t0Sib4.data.size) :: [t0Sib4, fpLo, aux96, blob2],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_size hact (by rw [m2v2FnOps_91_size]; omega) (by rw [snd_fn91_c0 3 (by decide)]; rfl)
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_91_size]; omega) (by rw [snd_fn91_c0 4 (by decide)]; rfl) (by decide) (by decide)
    rw [m2v2s_enc_256]; exact runsTo_refl _
  have hok5 := (runsTo_sound_fwd h34 hok3).1
  rcases check_numEqualVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_91_size]; omega)
    (by dsimp only; rw [snd_fn91_c0 5 (by decide)]; rfl) rfl hok5 with ⟨hSib, f6, _, hok6, _⟩
  have hSibSz : t0Sib4.size = 256 := m2v2s_size_of_numEq hcfg (fitsNum_small 256 (by decide)) hSib
  -- `6..11`: `fpLo.size = 3072`
  have h610 : RunsTo 5
      { ops := m2v2FnOps_91, ip := 6, codeSep := cs, stack := [t0Sib4, fpLo, aux96, blob2], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_91, ip := 11, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 3072) :: encodeScriptNum (Int.ofNat fpLo.data.size) :: [fpLo, aux96, blob2],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_drop hact (by rw [m2v2FnOps_91_size]; omega) (by rw [snd_fn91_c0 6 (by decide)]; rfl)
    apply rt_dup hact (by rw [m2v2FnOps_91_size]; omega) (by rw [snd_fn91_c0 7 (by decide)]; rfl)
    apply rt_size hact (by rw [m2v2FnOps_91_size]; omega) (by rw [snd_fn91_c0 8 (by decide)]; rfl)
    apply rt_nip hact (by rw [m2v2FnOps_91_size]; omega) (by rw [snd_fn91_c0 9 (by decide)]; rfl)
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_91_size]; omega) (by rw [snd_fn91_c0 10 (by decide)]; rfl) (by decide) (by decide)
    rw [m2v2s_enc_3072]; exact runsTo_refl _
  have hok11 := (runsTo_sound_fwd h610 hok6).1
  rcases check_numEqualVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_91_size]; omega)
    (by dsimp only; rw [snd_fn91_c0 11 (by decide)]; rfl) rfl hok11 with ⟨hFp, f12, _, hok12, _⟩
  have hFpSz : fpLo.size = 3072 := m2v2s_size_of_numEq hcfg (fitsNum_small 3072 (by decide)) hFp
  -- `12..16`: `aux96.size = 96`
  have h1215 : RunsTo 4
      { ops := m2v2FnOps_91, ip := 12, codeSep := cs, stack := [fpLo, aux96, blob2], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_91, ip := 16, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 96) :: encodeScriptNum (Int.ofNat aux96.data.size) :: [fpLo, aux96, blob2],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
    apply rt_over hact (by rw [m2v2FnOps_91_size]; omega) (by rw [snd_fn91_c0 12 (by decide)]; rfl)
    apply rt_size hact (by rw [m2v2FnOps_91_size]; omega) (by rw [snd_fn91_c0 13 (by decide)]; rfl)
    apply rt_nip hact (by rw [m2v2FnOps_91_size]; omega) (by rw [snd_fn91_c0 14 (by decide)]; rfl)
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_91_size]; omega) (by rw [snd_fn91_c0 15 (by decide)]; rfl) (by decide) (by decide)
    rw [m2v2s_enc_96]; exact runsTo_refl _
  have hok16 := (runsTo_sound_fwd h1215 hok12).1
  rcases check_numEqualVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_91_size]; omega)
    (by dsimp only; rw [snd_fn91_c0 16 (by decide)]; rfl) rfl hok16 with ⟨hAux, f17, _, hok17, _⟩
  have hAuxSz : aux96.size = 96 := m2v2s_size_of_numEq hcfg (fitsNum_small 96 (by decide)) hAux
  -- `17..21`: `TOALT`, `OVER`, `SHA256`, `PUSH blob2Hash`, `EQUALVERIFY`
  have h1720 : RunsTo 4
      { ops := m2v2FnOps_91, ip := 17, codeSep := cs, stack := [fpLo, aux96, blob2], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_91, ip := 21, codeSep := cs,
        stack := whirM2V2_blob2Hash :: Sha256.sha256 blob2 :: [aux96, blob2], altStack := fpLo :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
    apply rt_toAlt hact (by rw [m2v2FnOps_91_size]; omega) (by rw [snd_fn91_c0 17 (by decide)]; rfl)
    apply rt_over hact (by rw [m2v2FnOps_91_size]; omega) (by rw [snd_fn91_c0 18 (by decide)]; rfl)
    apply rt_sha256 hact (by rw [m2v2FnOps_91_size]; omega) (by rw [snd_fn91_c0 19 (by decide)]; rfl)
    apply rt_push (.direct 32) whirM2V2_blob2Hash hcfg hact (by rw [m2v2FnOps_91_size]; omega)
      (by rw [snd_fn91_c0 20 (by decide)]; rfl) (by decide) (by decide)
    exact runsTo_refl _
  have hok21 := (runsTo_sound_fwd h1720 hok17).1
  have hHash := (check_equalVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_91_size]; omega)
    (by dsimp only; rw [snd_fn91_c0 21 (by decide)]; rfl) rfl hok21).1
  exact ⟨t0Sib4, fpLo, aux96, blob2, rfl, hSibSz, hFpSz, hAuxSz, hHash⟩

/-- **Reverse Soundness of `fn91` (`ROLE_CODE_AIR` terminal `aux96` check, `ip = 89..95`):**
    Error-free execution forces `computedAux96 = aux96` AND empty residual stack `rest = []`. -/
theorem cert_m2v2_fn91_aux96_check_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (computedAux96 shared aux96 : ByteArray) (rest : List ByteArray) (hLenFit : FitsNum (Int.ofNat rest.length))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := m2v2FnOps_91, ip := 89, codeSep := cs, stack := computedAux96 :: shared :: aux96 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    computedAux96 = aux96 ∧ rest = [] := by
  have h89 : RunsTo 1
      { ops := m2v2FnOps_91, ip := 89, codeSep := cs, stack := computedAux96 :: shared :: aux96 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_91, ip := 90, codeSep := cs, stack := computedAux96 :: aux96 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 0) (by decide)
    apply rt_nip hact (by rw [m2v2FnOps_91_size]; omega) (by rw [snd_fn91_c2 9 (by decide)]; rfl)
    exact runsTo_refl _
  have hok90 := (runsTo_sound_fwd h89 hok).1
  rcases check_equalVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_91_size]; omega)
    (by dsimp only; rw [snd_fn91_c2 10 (by decide)]; rfl) rfl hok90 with ⟨heq, f91, _, hok91, _⟩
  have hEmp := m2v2s_empty_of_depth_not_verify hcfg 91 hact
    (by rw [m2v2FnOps_91_size]; omega) (by rw [snd_fn91_c2 11 (by decide)]; rfl)
    (by rw [m2v2FnOps_91_size]; omega) (by rw [snd_fn91_c2 12 (by decide)]; rfl)
    (by rw [m2v2FnOps_91_size]; omega) (by rw [snd_fn91_c2 13 (by decide)]; rfl) hLenFit hok91
  exact ⟨heq.symm, hEmp⟩

/-! ## Section 6: IN 3 (`fn92`, `ROLE_GKR4` — `SHA256(blob3)` Pin!) Reverse Soundness -/

/-- **Reverse Soundness of `fn92` (`ROLE_GKR4` framing & `SHA256(blob3)` authentication, `ip = 0..7`):**
    Error-free execution on ANY input stack `sk` forces exact arity 3
    (`sk = [blob3, gkrProof, gkrAux]`) AND **unconditional `Sha256.sha256 blob3 = whirM2V2_blob3Hash`**! -/
theorem cert_m2v2_fn92_blob3_auth_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (sk : List ByteArray) (hLenFit : FitsNum (Int.ofNat sk.length))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := m2v2FnOps_92, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    ∃ blob3 gkrProof gkrAux : ByteArray,
      sk = [blob3, gkrProof, gkrAux] ∧ Sha256.sha256 blob3 = whirM2V2_blob3Hash := by
  have h01 : RunsTo 2
      { ops := m2v2FnOps_92, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_92, ip := 2, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum (Int.ofNat sk.length) :: sk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_depth hact (by rw [m2v2FnOps_92_size]; omega) (by rw [snd_fn92_c0 0 (by decide)]; rfl)
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_92_size]; omega) (by rw [snd_fn92_c0 1 (by decide)]; rfl)
    exact runsTo_refl _
  have hok2 := (runsTo_sound_fwd h01 hok).1
  rcases check_numEqualVerify_encode_sound hcfg hLenFit (fitsNum_small 3 (by decide)) rfl hact
    (by dsimp only; rw [m2v2FnOps_92_size]; omega) (by dsimp only; rw [snd_fn92_c0 2 (by decide)]; rfl) rfl hok2 with ⟨hSkLen, f3, _, hok3, _⟩
  have hSkLenNat : sk.length = 3 := Int.ofNat.inj hSkLen
  rcases sk with _ | ⟨blob3, sk1⟩; · simp at hSkLenNat
  rcases sk1 with _ | ⟨gkrProof, sk2⟩; · simp at hSkLenNat
  rcases sk2 with _ | ⟨gkrAux, sk3⟩; · simp at hSkLenNat
  have hnil : sk3 = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hSkLenNat; omega)
  subst hnil
  have h35 : RunsTo 3
      { ops := m2v2FnOps_92, ip := 3, codeSep := cs, stack := [blob3, gkrProof, gkrAux], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_92, ip := 6, codeSep := cs,
        stack := whirM2V2_blob3Hash :: Sha256.sha256 blob3 :: [blob3, gkrProof, gkrAux],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_dup hact (by rw [m2v2FnOps_92_size]; omega) (by rw [snd_fn92_c0 3 (by decide)]; rfl)
    apply rt_sha256 hact (by rw [m2v2FnOps_92_size]; omega) (by rw [snd_fn92_c0 4 (by decide)]; rfl)
    apply rt_push (.direct 32) whirM2V2_blob3Hash hcfg hact (by rw [m2v2FnOps_92_size]; omega)
      (by rw [snd_fn92_c0 5 (by decide)]; rfl) (by decide) (by decide)
    exact runsTo_refl _
  have hok6 := (runsTo_sound_fwd h35 hok3).1
  have hHash := (check_equalVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_92_size]; omega)
    (by dsimp only; rw [snd_fn92_c0 6 (by decide)]; rfl) rfl hok6).1
  exact ⟨blob3, gkrProof, gkrAux, rfl, hHash⟩

/-- **Reverse Soundness of `fn92` (`ROLE_GKR4` terminal `witPart` check, `ip = 93..101`):**
    Error-free execution forces `computedWit24 = aux96.extract 72 aux96.size` AND empty residual stack `rest = []`. -/
theorem cert_m2v2_fn92_witPart_check_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (aux96 computedWit24 : ByteArray) (rest : List ByteArray)
    (hAuxGe : 72 ≤ aux96.size) (hLenFit : FitsNum (Int.ofNat rest.length))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := m2v2FnOps_92, ip := 93, codeSep := cs, stack := aux96 :: computedWit24 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    computedWit24 = aux96.extract 72 aux96.size ∧ rest = [] := by
  have h93 : RunsTo 3
      { ops := m2v2FnOps_92, ip := 93, codeSep := cs, stack := aux96 :: computedWit24 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_92, ip := 96, codeSep := cs,
        stack := aux96.extract 72 aux96.size :: computedWit24 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_92_size]; omega) (by rw [snd_fn92_c2 13 (by decide)]; rfl) (by decide) (by decide)
    rw [m2v2s_enc_72]
    apply rt_split hcfg hact (by rw [m2v2FnOps_92_size]; omega) (by rw [snd_fn92_c2 14 (by decide)]; rfl) (fitsNum_small 72 (by decide)) hAuxGe
    apply rt_nip hact (by rw [m2v2FnOps_92_size]; omega) (by rw [snd_fn92_c2 15 (by decide)]; rfl)
    exact runsTo_refl _
  have hok96 := (runsTo_sound_fwd h93 hok).1
  rcases check_equalVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_92_size]; omega)
    (by dsimp only; rw [snd_fn92_c2 16 (by decide)]; rfl) rfl hok96 with ⟨heq, f97, _, hok97, _⟩
  have hEmp := m2v2s_empty_of_depth_not_verify hcfg 97 hact
    (by rw [m2v2FnOps_92_size]; omega) (by rw [snd_fn92_c2 17 (by decide)]; rfl)
    (by rw [m2v2FnOps_92_size]; omega) (by rw [snd_fn92_c2 18 (by decide)]; rfl)
    (by rw [m2v2FnOps_92_size]; omega) (by rw [snd_fn92_c2 19 (by decide)]; rfl) hLenFit hok97
  exact ⟨heq, hEmp⟩

/-! ## Section 7: IN 4 & IN 5 (`fn93`, `ROLE_T0`) Reverse Soundness -/

/-- **Reverse Soundness of `fn93` (IN 4 `T0-A` header, `ip = 0..21`):**
    Error-free execution at `idx = 4` on ANY stack `sk` forces exact arity 3
    (`sk = [mk0Shard1, leavesA, out4]`) and exact witness sizes
    `mk0Shard1.size = 3712`, `leavesA.size = 5808`, `out4.size = 400`. -/
theorem cert_m2v2_fn93_in4_header_sound
    (tx : Tx) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (sk : List ByteArray) (hLenFit : FitsNum (Int.ofNat sk.length))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := m2v2FnOps_93, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := 4, cfg := cfg, error := none }).error = none) :
    ∃ mk0Shard1 leavesA out4 : ByteArray,
      sk = [mk0Shard1, leavesA, out4] ∧
      mk0Shard1.size = 3712 ∧ leavesA.size = 5808 ∧ out4.size = 400 := by
  have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
  have h05 : RunsTo 6
      { ops := m2v2FnOps_93, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := 4, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 6, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum (Int.ofNat sk.length) :: sk,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := 4, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
    apply rt_inputIndex hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c0 0 (by decide)]; rfl)
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c0 1 (by decide)]; rfl)
    apply rt_numEq hcfg hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c0 2 (by decide)]; rfl)
      (fitsNum_small 4 (by decide)) (fitsNum_small 4 (by decide))
    apply t0_rt_if hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c0 3 (by decide)]; rfl)
    rw [show toBool (encodeBool (decide (Int.ofNat 4 = Int.ofNat 4))) = true by decide]
    apply rt_depth hactT (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c0 4 (by decide)]; rfl)
    apply rt_smallInt 3 hactT (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c0 5 (by decide)]; rfl)
    exact runsTo_refl _
  have hok6 := (runsTo_sound_fwd h05 hok).1
  rcases check_numEqualVerify_encode_sound hcfg hLenFit (fitsNum_small 3 (by decide)) rfl hactT
    (by dsimp only; rw [m2v2FnOps_93_size]; omega) (by dsimp only; rw [fn93_op_c0 6 (by decide)]; rfl) rfl hok6 with ⟨hSkLen, f7, _, hok7, _⟩
  have hSkLenNat : sk.length = 3 := Int.ofNat.inj hSkLen
  rcases sk with _ | ⟨mk0Shard1, sk1⟩; · simp at hSkLenNat
  rcases sk1 with _ | ⟨leavesA, sk2⟩; · simp at hSkLenNat
  rcases sk2 with _ | ⟨out4, sk3⟩; · simp at hSkLenNat
  have hnil : sk3 = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hSkLenNat; omega)
  subst hnil
  -- `7..9`: `mk0Shard1.size = 3712`
  have h78 : RunsTo 2
      { ops := m2v2FnOps_93, ip := 7, codeSep := cs, stack := [mk0Shard1, leavesA, out4], altStack := alt,
        controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := 4, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 9, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 3712) :: encodeScriptNum (Int.ofNat mk0Shard1.data.size) :: [mk0Shard1, leavesA, out4],
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := 4, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_size hactT (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c0 7 (by decide)]; rfl)
    apply rt_push (.direct 2) _ hcfg hactT (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c0 8 (by decide)]; rfl) (by decide) (by decide)
    rw [m2v2s_enc_3712]; exact runsTo_refl _
  have hok9 := (runsTo_sound_fwd h78 hok7).1
  rcases check_numEqualVerify_sound rfl hactT (by dsimp only; rw [m2v2FnOps_93_size]; omega)
    (by dsimp only; rw [fn93_op_c0 9 (by decide)]; rfl) rfl hok9 with ⟨hMk, f10, _, hok10, _⟩
  have hMkSz : mk0Shard1.size = 3712 := m2v2s_size_of_numEq hcfg (fitsNum_small 3712 (by decide)) hMk
  -- `10..15`: `leavesA.size = 5808`
  have h1014 : RunsTo 5
      { ops := m2v2FnOps_93, ip := 10, codeSep := cs, stack := [mk0Shard1, leavesA, out4], altStack := alt,
        controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := 4, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 15, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 5808) :: encodeScriptNum (Int.ofNat leavesA.data.size) :: [leavesA, out4],
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := 4, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_drop hactT (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c0 10 (by decide)]; rfl)
    apply rt_dup hactT (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c0 11 (by decide)]; rfl)
    apply rt_size hactT (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c0 12 (by decide)]; rfl)
    apply rt_nip hactT (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c0 13 (by decide)]; rfl)
    apply rt_push (.direct 2) _ hcfg hactT (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c0 14 (by decide)]; rfl) (by decide) (by decide)
    rw [m2v2s_enc_5808]; exact runsTo_refl _
  have hok15 := (runsTo_sound_fwd h1014 hok10).1
  rcases check_numEqualVerify_sound rfl hactT (by dsimp only; rw [m2v2FnOps_93_size]; omega)
    (by dsimp only; rw [fn93_op_c0 15 (by decide)]; rfl) rfl hok15 with ⟨hLA, f16, _, hok16, _⟩
  have hLASz : leavesA.size = 5808 := m2v2s_size_of_numEq hcfg (fitsNum_small 5808 (by decide)) hLA
  -- `16..20`: `out4.size = 400`
  have h1619 : RunsTo 4
      { ops := m2v2FnOps_93, ip := 16, codeSep := cs, stack := [leavesA, out4], altStack := alt,
        controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := 4, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 20, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 400) :: encodeScriptNum (Int.ofNat out4.data.size) :: [leavesA, out4],
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := 4, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
    apply rt_over hactT (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c0 16 (by decide)]; rfl)
    apply rt_size hactT (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c0 17 (by decide)]; rfl)
    apply rt_nip hactT (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c0 18 (by decide)]; rfl)
    apply rt_push (.direct 2) _ hcfg hactT (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c0 19 (by decide)]; rfl) (by decide) (by decide)
    rw [m2v2s_enc_400]; exact runsTo_refl _
  have hok20 := (runsTo_sound_fwd h1619 hok16).1
  rcases check_numEqualVerify_sound rfl hactT (by dsimp only; rw [m2v2FnOps_93_size]; omega)
    (by dsimp only; rw [fn93_op_c0 20 (by decide)]; rfl) rfl hok20 with ⟨hOut, _⟩
  exact ⟨mk0Shard1, leavesA, out4, rfl, hMkSz, hLASz, m2v2s_size_of_numEq hcfg (fitsNum_small 400 (by decide)) hOut⟩

/-- **Reverse Soundness of `fn93` (IN 5 `T0-B+MK0` header, `ip = 415..436`):**
    Error-free execution at the IN 5 branch entry forces exact arity 4
    (`sk = [mk0Shard0, sCount2, leavesB, sumSBB]`) and exact sizes
    `sumSBB.size = 24`, `leavesB.size = 4224`, `sCount2.size = 2`. -/
theorem cert_m2v2_fn93_in5_header_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (sk : List ByteArray) (hLenFit : FitsNum (Int.ofNat sk.length))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := m2v2FnOps_93, ip := 415, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    ∃ mk0Shard0 sCount2 leavesB sumSBB : ByteArray,
      sk = [mk0Shard0, sCount2, leavesB, sumSBB] ∧
      sumSBB.size = 24 ∧ leavesB.size = 4224 ∧ sCount2.size = 2 := by
  have h01 : RunsTo 2
      { ops := m2v2FnOps_93, ip := 415, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 417, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 4) :: encodeScriptNum (Int.ofNat sk.length) :: sk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_depth hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 15 (by decide)]; rfl)
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 16 (by decide)]; rfl)
    exact runsTo_refl _
  have hok17 := (runsTo_sound_fwd h01 hok).1
  rcases check_numEqualVerify_encode_sound hcfg hLenFit (fitsNum_small 4 (by decide)) rfl hact
    (by dsimp only; rw [m2v2FnOps_93_size]; omega) (by dsimp only; rw [fn93_op_c10 17 (by decide)]; rfl) rfl hok17 with ⟨hSkLen, f18, _, hok18, _⟩
  have hSkLenNat : sk.length = 4 := Int.ofNat.inj hSkLen
  rcases sk with _ | ⟨mk0Shard0, sk1⟩; · simp at hSkLenNat
  rcases sk1 with _ | ⟨sCount2, sk2⟩; · simp at hSkLenNat
  rcases sk2 with _ | ⟨leavesB, sk3⟩; · simp at hSkLenNat
  rcases sk3 with _ | ⟨sumSBB, sk4⟩; · simp at hSkLenNat
  have hnil : sk4 = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hSkLenNat; omega)
  subst hnil
  -- `418..423`: `sumSBB.size = 24`
  have h1822 : RunsTo 5
      { ops := m2v2FnOps_93, ip := 418, codeSep := cs, stack := [mk0Shard0, sCount2, leavesB, sumSBB], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 423, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 24) :: encodeScriptNum (Int.ofNat sumSBB.data.size) :: [mk0Shard0, sCount2, leavesB, sumSBB],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 18 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 19 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_size hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 20 (by decide)]; rfl)
    apply rt_nip hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 21 (by decide)]; rfl)
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 22 (by decide)]; rfl) (by decide) (by decide)
    rw [m2v2s_enc_24]; exact runsTo_refl _
  have hok23 := (runsTo_sound_fwd h1822 hok18).1
  rcases check_numEqualVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_93_size]; omega)
    (by dsimp only; rw [fn93_op_c10 23 (by decide)]; rfl) rfl hok23 with ⟨hSbb, f24, _, hok24, _⟩
  have hSbbSz : sumSBB.size = 24 := m2v2s_size_of_numEq hcfg (fitsNum_small 24 (by decide)) hSbb
  -- `424..429`: `leavesB.size = 4224`
  have h2428 : RunsTo 5
      { ops := m2v2FnOps_93, ip := 424, codeSep := cs, stack := [mk0Shard0, sCount2, leavesB, sumSBB], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 429, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 4224) :: encodeScriptNum (Int.ofNat leavesB.data.size) :: [mk0Shard0, sCount2, leavesB, sumSBB],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_smallInt 2 hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 24 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 25 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    apply rt_size hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 26 (by decide)]; rfl)
    apply rt_nip hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 27 (by decide)]; rfl)
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 28 (by decide)]; rfl) (by decide) (by decide)
    rw [m2v2s_enc_4224]; exact runsTo_refl _
  have hok29 := (runsTo_sound_fwd h2428 hok24).1
  rcases check_numEqualVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_93_size]; omega)
    (by dsimp only; rw [fn93_op_c10 29 (by decide)]; rfl) rfl hok29 with ⟨hLB, f30, _, hok30, _⟩
  have hLBSz : leavesB.size = 4224 := m2v2s_size_of_numEq hcfg (fitsNum_small 4224 (by decide)) hLB
  -- `430..435`: `sCount2.size = 2`
  have h3034 : RunsTo 5
      { ops := m2v2FnOps_93, ip := 430, codeSep := cs, stack := [mk0Shard0, sCount2, leavesB, sumSBB], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 435, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum (Int.ofNat sCount2.data.size) :: [mk0Shard0, sCount2, leavesB, sumSBB],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_smallInt 1 hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 30 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 31 (by decide)]; rfl) (fitsNum_small 1 (by decide)) rfl
    apply rt_size hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 32 (by decide)]; rfl)
    apply rt_nip hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 33 (by decide)]; rfl)
    apply rt_smallInt 2 hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 34 (by decide)]; rfl)
    exact runsTo_refl _
  have hok35 := (runsTo_sound_fwd h3034 hok30).1
  rcases check_numEqualVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_93_size]; omega)
    (by dsimp only; rw [fn93_op_c10 35 (by decide)]; rfl) rfl hok35 with ⟨hSc, _⟩
  exact ⟨mk0Shard0, sCount2, leavesB, sumSBB, rfl, hSbbSz, hLBSz, m2v2s_size_of_numEq hcfg (fitsNum_small 2 (by decide)) hSc⟩

/-- **Reverse Soundness of `fn93` (IN 4 terminal `out4[0..24)` check, `ip = 401..413`):**
    Error-free execution forces `computedSum24 = out4.extract 0 24` AND empty residual stack `rest = []`. -/
theorem cert_m2v2_fn93_in4_out4_check_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (computedSum24 x1 x2 x3 x4 out4 : ByteArray) (rest : List ByteArray)
    (hOutGe : 24 ≤ out4.size) (hLenFit : FitsNum (Int.ofNat rest.length))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := m2v2FnOps_93, ip := 401, codeSep := cs,
        stack := computedSum24 :: x1 :: x2 :: x3 :: x4 :: out4 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    computedSum24 = out4.extract 0 24 ∧ rest = [] := by
  have h401 : RunsTo 5
      { ops := m2v2FnOps_93, ip := 401, codeSep := cs,
        stack := computedSum24 :: x1 :: x2 :: x3 :: x4 :: out4 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 406, codeSep := cs,
        stack := out4.extract 0 24 :: computedSum24 :: x1 :: x2 :: x3 :: x4 :: out4 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_smallInt 5 hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 1 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 2 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 3 (by decide)]; rfl) (by decide) (by decide)
    rw [m2v2s_enc_24]
    apply rt_split hcfg hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 4 (by decide)]; rfl) (fitsNum_small 24 (by decide)) hOutGe
    apply rt_drop hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 5 (by decide)]; rfl)
    exact runsTo_refl _
  have hok406 := (runsTo_sound_fwd h401 hok).1
  rcases check_equalVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_93_size]; omega)
    (by dsimp only; rw [fn93_op_c10 6 (by decide)]; rfl) rfl hok406 with ⟨heq, f407, _, hok407, _⟩
  have hDrop5 : RunsTo 3
      { ops := m2v2FnOps_93, ip := 407, codeSep := cs, stack := x1 :: x2 :: x3 :: x4 :: out4 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 410, codeSep := cs, stack := rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_2drop hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 7 (by decide)]; rfl)
    apply rt_2drop hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 8 (by decide)]; rfl)
    apply rt_drop hact (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 9 (by decide)]; rfl)
    exact runsTo_refl _
  have hok410 := (runsTo_sound_fwd hDrop5 hok407).1
  have hEmp := m2v2s_empty_of_depth_not_verify hcfg 410 hact
    (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 10 (by decide)]; rfl)
    (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 11 (by decide)]; rfl)
    (by rw [m2v2FnOps_93_size]; omega) (by rw [fn93_op_c10 12 (by decide)]; rfl) hLenFit hok410
  exact ⟨heq, hEmp⟩

/-! ## Section 8: IN 6 & IN 7 (`fn94`, `ROLE_T1` — `SHA256(blob4)` Pin & Epilogue Check!) Reverse Soundness -/

/-- **Reverse Soundness of `fn94` (IN 6 `T1-A+CODE_FIN` framing & `SHA256(blob4)` authentication, `ip = 0..19`):**
    Error-free execution at `idx = 6` on ANY stack `sk` forces exact arity 5
    (`sk = [mk0Shard3, mk1Shard1, blob4, leaves1A, out6]`), exact shard sizes
    `mk0Shard3.size = 2016`, `mk1Shard1.size = 1472`, AND
    **unconditional `Sha256.sha256 blob4 = whirM2V2_blob4Hash`**! -/
theorem cert_m2v2_fn94_in6_blob4_auth_sound
    (tx : Tx) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (sk : List ByteArray) (hLenFit : FitsNum (Int.ofNat sk.length))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := m2v2FnOps_94, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := 6, cfg := cfg, error := none }).error = none) :
    ∃ mk0Shard3 mk1Shard1 blob4 leaves1A out6 : ByteArray,
      sk = [mk0Shard3, mk1Shard1, blob4, leaves1A, out6] ∧
      mk0Shard3.size = 2016 ∧ mk1Shard1.size = 1472 ∧
      Sha256.sha256 blob4 = whirM2V2_blob4Hash := by
  have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
  have h05 : RunsTo 6
      { ops := m2v2FnOps_94, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := 6, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 6, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum (Int.ofNat sk.length) :: sk,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := 6, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
    apply rt_inputIndex hact (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c0 0 (by decide)]; rfl)
    apply rt_smallInt 6 hact (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c0 1 (by decide)]; rfl)
    apply rt_numEq hcfg hact (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c0 2 (by decide)]; rfl)
      (fitsNum_small 6 (by decide)) (fitsNum_small 6 (by decide))
    apply t0_rt_if hact (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c0 3 (by decide)]; rfl)
    rw [show toBool (encodeBool (decide (Int.ofNat 6 = Int.ofNat 6))) = true by decide]
    apply rt_depth hactT (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c0 4 (by decide)]; rfl)
    apply rt_smallInt 5 hactT (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c0 5 (by decide)]; rfl)
    exact runsTo_refl _
  have hok6 := (runsTo_sound_fwd h05 hok).1
  rcases check_numEqualVerify_encode_sound hcfg hLenFit (fitsNum_small 5 (by decide)) rfl hactT
    (by dsimp only; rw [m2v2FnOps_94_size]; omega) (by dsimp only; rw [fn94_op_c0 6 (by decide)]; rfl) rfl hok6 with ⟨hSkLen, f7, _, hok7, _⟩
  have hSkLenNat : sk.length = 5 := Int.ofNat.inj hSkLen
  rcases sk with _ | ⟨mk0Shard3, sk1⟩; · simp at hSkLenNat
  rcases sk1 with _ | ⟨mk1Shard1, sk2⟩; · simp at hSkLenNat
  rcases sk2 with _ | ⟨blob4, sk3⟩; · simp at hSkLenNat
  rcases sk3 with _ | ⟨leaves1A, sk4⟩; · simp at hSkLenNat
  rcases sk4 with _ | ⟨out6, sk5⟩; · simp at hSkLenNat
  have hnil : sk5 = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hSkLenNat; omega)
  subst hnil
  -- `7..9`: `mk0Shard3.size = 2016`
  have h78 : RunsTo 2
      { ops := m2v2FnOps_94, ip := 7, codeSep := cs, stack := [mk0Shard3, mk1Shard1, blob4, leaves1A, out6], altStack := alt,
        controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := 6, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 9, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 2016) :: encodeScriptNum (Int.ofNat mk0Shard3.data.size) :: [mk0Shard3, mk1Shard1, blob4, leaves1A, out6],
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := 6, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_size hactT (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c0 7 (by decide)]; rfl)
    apply rt_push (.direct 2) _ hcfg hactT (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c0 8 (by decide)]; rfl) (by decide) (by decide)
    rw [m2v2s_enc_2016]; exact runsTo_refl _
  have hok9 := (runsTo_sound_fwd h78 hok7).1
  rcases check_numEqualVerify_sound rfl hactT (by dsimp only; rw [m2v2FnOps_94_size]; omega)
    (by dsimp only; rw [fn94_op_c0 9 (by decide)]; rfl) rfl hok9 with ⟨hMk0, f10, _, hok10, _⟩
  have hMk0Sz : mk0Shard3.size = 2016 := m2v2s_size_of_numEq hcfg (fitsNum_small 2016 (by decide)) hMk0
  -- `10..13`: `mk1Shard1.size = 1472`
  have h1012 : RunsTo 3
      { ops := m2v2FnOps_94, ip := 10, codeSep := cs, stack := [mk0Shard3, mk1Shard1, blob4, leaves1A, out6], altStack := alt,
        controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := 6, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 13, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 1472) :: encodeScriptNum (Int.ofNat mk1Shard1.data.size) :: [mk1Shard1, blob4, leaves1A, out6],
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := 6, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_drop hactT (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c0 10 (by decide)]; rfl)
    apply rt_size hactT (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c0 11 (by decide)]; rfl)
    apply rt_push (.direct 2) _ hcfg hactT (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c0 12 (by decide)]; rfl) (by decide) (by decide)
    rw [m2v2s_enc_1472]; exact runsTo_refl _
  have hok13 := (runsTo_sound_fwd h1012 hok10).1
  rcases check_numEqualVerify_sound rfl hactT (by dsimp only; rw [m2v2FnOps_94_size]; omega)
    (by dsimp only; rw [fn94_op_c0 13 (by decide)]; rfl) rfl hok13 with ⟨hMk1, f14, _, hok14, _⟩
  have hMk1Sz : mk1Shard1.size = 1472 := m2v2s_size_of_numEq hcfg (fitsNum_small 1472 (by decide)) hMk1
  -- `14..18`: `DROP`, `DUP`, `SHA256`, `PUSH blob4Hash`, `EQUALVERIFY`
  have h1417 : RunsTo 4
      { ops := m2v2FnOps_94, ip := 14, codeSep := cs, stack := [mk1Shard1, blob4, leaves1A, out6], altStack := alt,
        controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := 6, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 18, codeSep := cs,
        stack := whirM2V2_blob4Hash :: Sha256.sha256 blob4 :: [blob4, leaves1A, out6], altStack := alt,
        controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := 6, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
    apply rt_drop hactT (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c0 14 (by decide)]; rfl)
    apply rt_dup hactT (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c0 15 (by decide)]; rfl)
    apply rt_sha256 hactT (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c0 16 (by decide)]; rfl)
    apply rt_push (.direct 32) whirM2V2_blob4Hash hcfg hactT (by rw [m2v2FnOps_94_size]; omega)
      (by rw [fn94_op_c0 17 (by decide)]; rfl) (by decide) (by decide)
    exact runsTo_refl _
  have hok18 := (runsTo_sound_fwd h1417 hok14).1
  have hHash := (check_equalVerify_sound rfl hactT (by dsimp only; rw [m2v2FnOps_94_size]; omega)
    (by dsimp only; rw [fn94_op_c0 18 (by decide)]; rfl) rfl hok18).1
  exact ⟨mk0Shard3, mk1Shard1, blob4, leaves1A, out6, rfl, hMk0Sz, hMk1Sz, hHash⟩

/-- **Reverse Soundness of `fn94` (IN 7 `T1-B+MK1` header, `ip = 318..333`):**
    Error-free execution at the IN 7 branch entry forces exact arity 3
    (`sk = [mk1Shard0, s1Count2, leaves1B]`) and exact sizes `leaves1B.size = 2800`, `s1Count2.size = 2`. -/
theorem cert_m2v2_fn94_in7_header_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (sk : List ByteArray) (hLenFit : FitsNum (Int.ofNat sk.length))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := m2v2FnOps_94, ip := 318, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    ∃ mk1Shard0 s1Count2 leaves1B : ByteArray,
      sk = [mk1Shard0, s1Count2, leaves1B] ∧ leaves1B.size = 2800 ∧ s1Count2.size = 2 := by
  have h01 : RunsTo 2
      { ops := m2v2FnOps_94, ip := 318, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 320, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum (Int.ofNat sk.length) :: sk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_depth hact (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c7 38 (by decide)]; rfl)
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c7 39 (by decide)]; rfl)
    exact runsTo_refl _
  have hok20 := (runsTo_sound_fwd h01 hok).1
  rcases check_numEqualVerify_encode_sound hcfg hLenFit (fitsNum_small 3 (by decide)) rfl hact
    (by dsimp only; rw [m2v2FnOps_94_size]; omega) (by dsimp only; rw [fn94_op_c8 0 (by decide)]; rfl) rfl hok20 with ⟨hSkLen, f21, _, hok21, _⟩
  have hSkLenNat : sk.length = 3 := Int.ofNat.inj hSkLen
  rcases sk with _ | ⟨mk1Shard0, sk1⟩; · simp at hSkLenNat
  rcases sk1 with _ | ⟨s1Count2, sk2⟩; · simp at hSkLenNat
  rcases sk2 with _ | ⟨leaves1B, sk3⟩; · simp at hSkLenNat
  have hnil : sk3 = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hSkLenNat; omega)
  subst hnil
  -- `321..326`: `leaves1B.size = 2800`
  have h2125 : RunsTo 5
      { ops := m2v2FnOps_94, ip := 321, codeSep := cs, stack := [mk1Shard0, s1Count2, leaves1B], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 326, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 2800) :: encodeScriptNum (Int.ofNat leaves1B.data.size) :: [mk1Shard0, s1Count2, leaves1B],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_smallInt 2 hact (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c8 1 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c8 2 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    apply rt_size hact (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c8 3 (by decide)]; rfl)
    apply rt_nip hact (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c8 4 (by decide)]; rfl)
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c8 5 (by decide)]; rfl) (by decide) (by decide)
    rw [m2v2s_enc_2800]; exact runsTo_refl _
  have hok26 := (runsTo_sound_fwd h2125 hok21).1
  rcases check_numEqualVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_94_size]; omega)
    (by dsimp only; rw [fn94_op_c8 6 (by decide)]; rfl) rfl hok26 with ⟨hL1B, f27, _, hok27, _⟩
  have hL1BSz : leaves1B.size = 2800 := m2v2s_size_of_numEq hcfg (fitsNum_small 2800 (by decide)) hL1B
  -- `327..332`: `s1Count2.size = 2`
  have h2731 : RunsTo 5
      { ops := m2v2FnOps_94, ip := 327, codeSep := cs, stack := [mk1Shard0, s1Count2, leaves1B], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 332, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum (Int.ofNat s1Count2.data.size) :: [mk1Shard0, s1Count2, leaves1B],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_smallInt 1 hact (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c8 7 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c8 8 (by decide)]; rfl) (fitsNum_small 1 (by decide)) rfl
    apply rt_size hact (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c8 9 (by decide)]; rfl)
    apply rt_nip hact (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c8 10 (by decide)]; rfl)
    apply rt_smallInt 2 hact (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c8 11 (by decide)]; rfl)
    exact runsTo_refl _
  have hok32 := (runsTo_sound_fwd h2731 hok27).1
  rcases check_numEqualVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_94_size]; omega)
    (by dsimp only; rw [fn94_op_c8 12 (by decide)]; rfl) rfl hok32 with ⟨hS1, _⟩
  exact ⟨mk1Shard0, s1Count2, leaves1B, rfl, hL1BSz, m2v2s_size_of_numEq hcfg (fitsNum_small 2 (by decide)) hS1⟩

/-- **Reverse Soundness of `fn94` (IN 6/7 shared epilogue per-query `FOLD_EXT_K4` vs `EVAL_FINAL_POLY_256` check, `ip = 648..654`):**
    Error-free execution of the 3 `OP_NUMEQUALVERIFY` checks inside the epilogue query loop
    forces exact `EF3` equality `lhs = rhs` in `F_{p^3}`! -/
theorem cert_m2v2_fn94_fold_eval_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (lhs rhs : EF3) (rest : List ByteArray) (hlhsC : lhs.canonical) (hrhsC : rhs.canonical)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := m2v2FnOps_94, ip := 648, codeSep := cs,
        stack := encodeScriptNum lhs.c2 :: encodeScriptNum lhs.c1 :: encodeScriptNum lhs.c0 ::
                 encodeScriptNum rhs.c2 :: encodeScriptNum rhs.c1 :: encodeScriptNum rhs.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    lhs = rhs := by
  have h1 : RunsTo 2
      { ops := m2v2FnOps_94, ip := 648, codeSep := cs,
        stack := encodeScriptNum lhs.c2 :: encodeScriptNum lhs.c1 :: encodeScriptNum lhs.c0 ::
                 encodeScriptNum rhs.c2 :: encodeScriptNum rhs.c1 :: encodeScriptNum rhs.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 650, codeSep := cs,
        stack := encodeScriptNum rhs.c2 :: encodeScriptNum lhs.c2 ::
                 encodeScriptNum lhs.c1 :: encodeScriptNum lhs.c0 ::
                 encodeScriptNum rhs.c1 :: encodeScriptNum rhs.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c16 8 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c16 9 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    exact runsTo_refl _
  have hok650 := (runsTo_sound_fwd h1 hok).1
  rcases check_numEqualVerify_encode_sound hcfg (m2v2_fitsNum_canon hlhsC.2.2) (m2v2_fitsNum_canon hrhsC.2.2) rfl hact
    (by dsimp only; rw [m2v2FnOps_94_size]; omega) (by dsimp only; rw [fn94_op_c16 10 (by decide)]; rfl) rfl hok650 with ⟨hc2, f651, _, hok651, _⟩
  have h2 : RunsTo 1
      { ops := m2v2FnOps_94, ip := 651, codeSep := cs,
        stack := encodeScriptNum lhs.c1 :: encodeScriptNum lhs.c0 ::
                 encodeScriptNum rhs.c1 :: encodeScriptNum rhs.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 652, codeSep := cs,
        stack := encodeScriptNum rhs.c1 :: encodeScriptNum lhs.c1 ::
                 encodeScriptNum lhs.c0 :: encodeScriptNum rhs.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 0) (by decide)
    apply rt_rot hact (by rw [m2v2FnOps_94_size]; omega) (by rw [fn94_op_c16 11 (by decide)]; rfl)
    exact runsTo_refl _
  have hok652 := (runsTo_sound_fwd h2 hok651).1
  rcases check_numEqualVerify_encode_sound hcfg (m2v2_fitsNum_canon hlhsC.2.1) (m2v2_fitsNum_canon hrhsC.2.1) rfl hact
    (by dsimp only; rw [m2v2FnOps_94_size]; omega) (by dsimp only; rw [fn94_op_c16 12 (by decide)]; rfl) rfl hok652 with ⟨hc1, f653, _, hok653, _⟩
  rcases check_numEqualVerify_encode_sound hcfg (m2v2_fitsNum_canon hrhsC.1) (m2v2_fitsNum_canon hlhsC.1) rfl hact
    (by dsimp only; rw [m2v2FnOps_94_size]; omega) (by dsimp only; rw [fn94_op_c16 13 (by decide)]; rfl) rfl hok653 with ⟨hc0, _, _, _, _⟩
  cases lhs; cases rhs
  dsimp only at hc0 hc1 hc2
  rw [hc0, hc1, hc2]

end CashVM.WhirM2Blake3V2Sound
