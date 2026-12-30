import CashVM.HoareSound
import CashVM.WhirD13V2Cert

/-!
# CashVM.WhirD13V2Sound

Reverse-direction / **soundness** theorems (`(runLoop fuel st0).error = none → ...`) for
shipped **`whir-m1-d13-v2`** (`stark/submission/private-spend.open-system.bch-2026.128/whir-m1-d13-v2`),
including **`MERKLE_PRUNED` (`v2FnOps_99`)**, which is byte-identical across ALL THREE WHIR leaders
(`whir-m1-d13-v2`, `minivm-v2`, and `minivm-v3`):

1. **`cert_v2_fn99_epilogue_sound`** & **`cert_v2_fn99_MERKLE_PRUNED_sound`** (`v2FnOps_99`, FULL `0..304`):
   From `(runLoop fuel st0).error = none` for an ARBITRARY claimed root `expectedRoot` and ARBITRARY
   remaining sibling bytes `remSibs`, proves:
   - `computedRoot = expectedRoot`,
   - `remSibs.size = 0` (every sibling byte consumed, zero trailing-byte malleability),
   - `merkleDfsAux height leaves sibsBlob [] = some expectedRoot`, and
   - error-free continuation on the remaining stack `rest` & `alt`.
2. **`cert_v2_fn78_FINAL_CHECK_BIND_sound`** (`v2FnOps_78`, FULL `0..15`):
   Proves `EF3.add a (EF3.mul b c) = claim` for BOTH the ZC and SH terminal checks in `ROLE_HEAD`.
3. **`cert_v2_fn61_ROLE_CODE_sound`** (`v2FnOps_61`, FULL `0..92`):
   From `(runLoop fuel st0).error = none` on Input 1 `ROLE_CODE`, proves:
   - `aux48.size = 48`,
   - `encodeEF3_24 airV = aux48.extract 0 24`, AND
   - `encodeEF3_24 w0V  = aux48.extract 24 48`!
4. **`cert_v2_fn62_zeroPad_sound`** & **`cert_v2_fn62_fold_eval_sound`** (`v2FnOps_62`, `ROLE_T0`):
   Proves dual-shard checked zero-pad (`checkedZeroPadSpec (v2RoleT0PadTarget idx) sibs pad`)
   and per-query `FINAL_EVAL` vs `FOLD_T0_BASE_K6` equality (`EF3.scale f ((fe.2 * INV_64) % P) = fe.1`).
5. **`cert_v2_fn60_header_sound`** & **`cert_v2_fn60_whir_final_sound`** (`v2FnOps_60`, `ROLE_HEAD`):
   Proves stack arity `= 3`, `pub.size = 32`, `phead.size = 6640`, and the terminal WHIR
   binding equation `EF3.mul mleVal (decodeEF3_24 (aux48.extract 24 48)) = clFin`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.WhirD13V2Sound

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.HoareSound
open CashVM.WhirLayer2 CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert

/-! ## Local Helpers -/

private theorem op_of_extract {ops sub : Array Opcode} {off i : Nat}
    (hex : ops.extract off (off + sub.size) = sub) (hoff : off + sub.size ≤ ops.size)
    (hi : i < sub.size) :
    ops[off + i]'(by omega) = sub[i]'hi := by
  have h1 : (ops.extract off (off + sub.size))[i]'(by rw [hex]; exact hi) = ops[off + i]'(by omega) := by
    simp [Array.getElem_extract]
  rw [← h1]; simp [hex]

private theorem v2s_ba_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  change (a ++ b).data.size = a.data.size + b.data.size
  rw [ba_data_append, Array.size_append]

private theorem v2s_encodeEF3_24_inj {a b : EF3} (ha : a.canonical) (hb : b.canonical)
    (h : encodeEF3_24 a = encodeEF3_24 b) : a = b := by
  have h1 := congrArg decodeEF3_24 h
  rw [decodeEF3_24_encodeEF3_24 a ha, decodeEF3_24_encodeEF3_24 b hb] at h1
  exact h1

private theorem v2s_ef3_add_canon (a b : EF3) : (EF3.add a b).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem v2s_ef3_mul_canon (a b : EF3) : (EF3.mul a b).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem v2s_encodeScriptNum_neg1 : ByteArray.mk #[0x81] = encodeScriptNum (-1) := by
  have h1 : encodeNatLE 1 = [1] := by unfold encodeNatLE; simp [encodeNatLE]
  unfold encodeScriptNum encodeScriptNumBytes
  change ByteArray.mk #[0x81] = ByteArray.mk (attachSign true (encodeNatLE 1)).toArray
  rw [h1]; rfl

private theorem v2s_fitsNum_neg1 : FitsNum (-1) := by
  unfold FitsNum; rw [← v2s_encodeScriptNum_neg1]; decide

private theorem v2s_isMinimalBytes_ge2_mag : ∀ (l : List UInt8),
    isMinimalBytes l = true → 2 ≤ l.length → 128 ≤ decodeNatLE (splitSign l).2
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | [b2, b1], hm, _ => by
    simp only [isMinimalBytes] at hm
    simp only [splitSign, decodeNatLE]
    have hmod : (UInt8.ofNat (b1.toNat % 128)).toNat = b1.toNat % 128 := by
      change (b1.toNat % 128) % 256 = b1.toNat % 128; omega
    rw [hmod]
    by_cases h0 : b1.toNat % 128 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hm
      omega
    · have h1 : b1.toNat % 128 ≥ 1 := by omega
      omega
  | b0 :: b1 :: b2 :: rest, hm, _ => by
    simp only [isMinimalBytes] at hm
    have ih := v2s_isMinimalBytes_ge2_mag (b1 :: b2 :: rest) hm (by simp)
    simp only [splitSign, decodeNatLE] at ih ⊢
    omega

private theorem v2s_decode_neg1_le1 {cfg : VmConfig} (hcfg : OkCfg cfg) {bs : ByteArray}
    (hd : decodeNum cfg bs = .ok (-1)) : bs.size ≤ 1 := by
  unfold decodeNum at hd
  split at hd
  · cases hd
  · split at hd
    · cases hd
    · rename_i hnot
      simp only [hcfg.1, Bool.true_and, Bool.not_eq_true'] at hnot
      have hm : isMinimalBytes bs.data.toList = true := by
        unfold isMinimal at hnot
        cases hm' : isMinimalBytes bs.data.toList
        · rw [hm'] at hnot; exact absurd rfl hnot
        · rfl
      have hdec : decodeScriptNumBytes bs.data.toList = -1 := Except.ok.inj hd
      by_cases hge2 : 2 ≤ bs.data.toList.length
      · have hmag := v2s_isMinimalBytes_ge2_mag bs.data.toList hm hge2
        unfold decodeScriptNumBytes at hdec
        cases hneg : (splitSign bs.data.toList).1 <;> simp [hneg] at hdec <;> omega
      · have hsz : bs.size = bs.data.toList.length := rfl
        omega

private theorem v2s_fitsNum_canon {x : Int} (hx : FpCanon x) : FitsNum x :=
  fitsNum_of_nonneg_lt hx.1 (Int.lt_trans hx.2 (by unfold P pGoldilocks; decide : P < (256 ^ 8 : Int))) (by decide)

private theorem v2s_enc_24 : encodeScriptNum (Int.ofNat 24) = ByteArray.mk #[0x18] :=
  encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem v2s_enc_32 : encodeScriptNum (Int.ofNat 32) = ByteArray.mk #[0x20] :=
  encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem v2s_enc_48 : encodeScriptNum (Int.ofNat 48) = ByteArray.mk #[0x30] :=
  encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem v2s_enc_288 : encodeScriptNum (Int.ofNat 288) = ByteArray.mk #[0x20, 0x01] :=
  encodeScriptNum_of_pos_bytes 288 [0x20, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem v2s_enc_312 : encodeScriptNum (Int.ofNat 312) = ByteArray.mk #[0x38, 0x01] :=
  encodeScriptNum_of_pos_bytes 312 [0x38, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem v2s_enc_344 : encodeScriptNum (Int.ofNat 344) = ByteArray.mk #[0x58, 0x01] :=
  encodeScriptNum_of_pos_bytes 344 [0x58, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem v2s_enc_512 : encodeScriptNum (Int.ofNat 512) = ByteArray.mk #[0x00, 0x02] :=
  encodeScriptNum_of_pos_bytes 512 [0x00, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem v2s_enc_680 : encodeScriptNum (Int.ofNat 680) = ByteArray.mk #[0xa8, 0x02] :=
  encodeScriptNum_of_pos_bytes 680 [0xa8, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem v2s_enc_704 : encodeScriptNum (Int.ofNat 704) = ByteArray.mk #[0xc0, 0x02] :=
  encodeScriptNum_of_pos_bytes 704 [0xc0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem v2s_enc_728 : encodeScriptNum (Int.ofNat 728) = ByteArray.mk #[0xd8, 0x02] :=
  encodeScriptNum_of_pos_bytes 728 [0xd8, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem v2s_enc_752 : encodeScriptNum (Int.ofNat 752) = ByteArray.mk #[0xf0, 0x02] :=
  encodeScriptNum_of_pos_bytes 752 [0xf0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem v2s_enc_768 : encodeScriptNum (Int.ofNat 768) = ByteArray.mk #[0x00, 0x03] :=
  encodeScriptNum_of_pos_bytes 768 [0x00, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem v2s_enc_1436 : encodeScriptNum (Int.ofNat 1436) = ByteArray.mk #[0x9c, 0x05] :=
  encodeScriptNum_of_pos_bytes 1436 [0x9c, 0x05] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem v2s_enc_4352 : encodeScriptNum (Int.ofNat 4352) = ByteArray.mk #[0x00, 0x11] :=
  encodeScriptNum_of_pos_bytes 4352 [0x00, 0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem v2s_enc_4800 : encodeScriptNum (Int.ofNat 4800) = ByteArray.mk #[0xc0, 0x12] :=
  encodeScriptNum_of_pos_bytes 4800 [0xc0, 0x12] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem v2s_enc_6640 : encodeScriptNum (Int.ofNat 6640) = ByteArray.mk #[0xf0, 0x19] :=
  encodeScriptNum_of_pos_bytes 6640 [0xf0, 0x19] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem v2s_enc_inv64 :
    encodeScriptNum INV_64 = ByteArray.mk #[0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb, 0x00] := by
  unfold INV_64
  exact encodeScriptNum_of_pos_bytes 18158513693329981441
    [0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb] _ (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## Section 1: `MERKLE_PRUNED` (`v2FnOps_99`, shared by all 3 WHIR leaders!) Reverse Soundness -/

set_option maxRecDepth 20000 in
private theorem v2FnOps_99_size' : v2FnOps_99.size = 304 := rfl

private def v2Fn99_epi_slice : Array Opcode :=
  #[.opSwap, .opSize, .opNip, .opNot, .opVerify, .opFromAltStack, .op1Negate, .opNumEqualVerify, .opEqualVerify]

set_option maxRecDepth 20000 in
private theorem v2Fn99_epi_extract : v2FnOps_99.extract 295 (295 + v2Fn99_epi_slice.size) = v2Fn99_epi_slice := rfl

private theorem v2Fn99_epi_op (i : Nat) (hi : i < 9) :
    v2FnOps_99[295 + i]'(by rw [v2FnOps_99_size']; omega) = v2Fn99_epi_slice[i]'hi :=
  op_of_extract v2Fn99_epi_extract (by rw [v2FnOps_99_size']; decide) hi

/-- **Reverse Soundness of `v2FnOps_99` (`MERKLE_PRUNED` 9-op epilogue, `ip = 295..304`):**
    For arbitrary `computedRoot`, `remBuf`, `expectedRoot`, and `altTop`, error-free execution
    forces `remBuf.size = 0`, `decodeNum cfg altTop = .ok (-1)`, and `computedRoot = expectedRoot`,
    continuing error-free at `ip = 304` on `rest` and `altTail`. -/
theorem cert_v2_fn99_epilogue_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (computedRoot remBuf expectedRoot altTop : ByteArray)
    (rest altTail : List ByteArray) (hremFit : FitsNum (Int.ofNat remBuf.size))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := v2FnOps_99, ip := 295, codeSep := cs,
        stack := computedRoot :: remBuf :: expectedRoot :: rest,
        altStack := altTop :: altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    remBuf.size = 0 ∧
    decodeNum cfg altTop = .ok (-1) ∧
    computedRoot = expectedRoot ∧
    (runLoop fuel
      { ops := v2FnOps_99, ip := v2FnOps_99.size, codeSep := cs,
        stack := rest, altStack := altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none ∧
    runLoop fuel
      { ops := v2FnOps_99, ip := v2FnOps_99.size, codeSep := cs,
        stack := rest, altStack := altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } =
    runLoop fuel
      { ops := v2FnOps_99, ip := 295, codeSep := cs,
        stack := computedRoot :: remBuf :: expectedRoot :: rest,
        altStack := altTop :: altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have h1 : RunsTo 4
      { ops := v2FnOps_99, ip := 295, codeSep := cs,
        stack := computedRoot :: remBuf :: expectedRoot :: rest,
        altStack := altTop :: altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_99, ip := 299, codeSep := cs,
        stack := encodeScriptNum (if (Int.ofNat remBuf.size == 0) = true then 1 else 0) ::
                 computedRoot :: expectedRoot :: rest,
        altStack := altTop :: altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
    apply rt_swap hact (by rw [v2FnOps_99_size']; omega) (v2Fn99_epi_op 0 (by decide))
    apply rt_size hact (by rw [v2FnOps_99_size']; omega) (v2Fn99_epi_op 1 (by decide))
    apply rt_nip hact (by rw [v2FnOps_99_size']; omega) (v2Fn99_epi_op 2 (by decide))
    apply rt_not hcfg hact (by rw [v2FnOps_99_size']; omega) (v2Fn99_epi_op 3 (by decide)) hremFit
    exact runsTo_refl _
  obtain ⟨hok299, heq299⟩ := runsTo_sound_fwd h1 hok
  rcases check_verify_sound rfl hact (by dsimp only; rw [v2FnOps_99_size']; omega)
    (by dsimp only; rw [v2Fn99_epi_op 4 (by decide)]; rfl) rfl hok299 with
    ⟨hremZeroB, f300, hf300, hok300, heq300⟩
  have hremZero : remBuf.size = 0 := by
    cases hz : remBuf.size with
    | zero => rfl
    | succ k =>
      have hne : (Int.ofNat (k + 1) == 0) = false :=
        beq_false_of_ne (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero k))
      rw [hz, hne] at hremZeroB
      simp [toBool, encodeScriptNum, encodeScriptNumBytes, toBoolBytes] at hremZeroB
  have h2 : RunsTo 2
      { ops := v2FnOps_99, ip := 300, codeSep := cs,
        stack := computedRoot :: expectedRoot :: rest,
        altStack := altTop :: altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_99, ip := 302, codeSep := cs,
        stack := encodeScriptNum (-1) :: altTop :: computedRoot :: expectedRoot :: rest,
        altStack := altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_fromAlt hact (by rw [v2FnOps_99_size']; omega) (v2Fn99_epi_op 5 (by decide))
    apply rt_op1Negate hact (by rw [v2FnOps_99_size']; omega) (v2Fn99_epi_op 6 (by decide))
    rw [v2s_encodeScriptNum_neg1]
    exact runsTo_refl _
  obtain ⟨hok302, heq302⟩ := runsTo_sound_fwd h2 hok300
  rcases check_numEqualVerify_sound rfl hact (by dsimp only; rw [v2FnOps_99_size']; omega)
    (by dsimp only; rw [v2Fn99_epi_op 7 (by decide)]; rfl) rfl hok302 with
    ⟨⟨av, bv, hav, hbv, heqv⟩, f303, hf303, hok303, heq303⟩
  rw [decodeNum_okCfg_encode hcfg v2s_fitsNum_neg1] at hbv
  cases hbv
  rw [heqv] at hav
  rcases check_equalVerify_sound rfl hact (by dsimp only; rw [v2FnOps_99_size']; omega)
    (by dsimp only; rw [v2Fn99_epi_op 8 (by decide)]; rfl) rfl hok303 with
    ⟨hrootEq, f304, hf304, hok304, heq304⟩
  have hstab : runLoop fuel
      { ops := v2FnOps_99, ip := 304, codeSep := cs,
        stack := rest, altStack := altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } =
      runLoop f304
      { ops := v2FnOps_99, ip := 304, codeSep := cs,
        stack := rest, altStack := altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hle : f304 ≤ fuel := by omega
    rw [show fuel = f304 + (fuel - f304) by omega]
    exact runLoop_terminates_stable f304 _ hok304 (fuel - f304)
  have hEqFin : runLoop f304
      { ops := v2FnOps_99, ip := 304, codeSep := cs,
        stack := rest, altStack := altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } =
      runLoop fuel
      { ops := v2FnOps_99, ip := 295, codeSep := cs,
        stack := computedRoot :: remBuf :: expectedRoot :: rest,
        altStack := altTop :: altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    calc runLoop f304 _ = runLoop f303 _ := heq304.symm
      _ = runLoop f300 _ := heq303.symm.trans heq302
      _ = runLoop fuel _ := heq300.symm.trans heq299
  rw [v2FnOps_99_size']
  exact ⟨hremZero, hav, hrootEq.symm, hstab ▸ hok304, hstab.trans hEqFin⟩

/-- **Full-Function Reverse Soundness of `v2FnOps_99` (`MERKLE_PRUNED`, 304 ops — shared byte-for-byte
    by `whir-m1-d13-v2`, `minivm-v2`, and `minivm-v3`!):**
    For ANY claimed root `expectedRoot` (NOT assumed equal to `computedRoot`) and ANY sibling blob
    where `merkleDfsEval height leaves sibsBlob [] = some (computedRoot, remSibs)` (NOT assuming
    `remSibs.size = 0`), error-free execution of `v2FnOps_99` under ANY `fuel` and ANY active
    `controlStack` proves:
    1. `computedRoot = expectedRoot`,
    2. `remSibs.size = 0` (zero trailing sibling bytes),
    3. `merkleDfsAux height leaves sibsBlob [] = some expectedRoot`, AND
    4. Error-free continuation at `ip = v2FnOps_99.size` on `stack = rest`, `altStack = altOut`! -/
theorem cert_v2_fn99_MERKLE_PRUNED_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (expectedRoot computedRoot remSibs : ByteArray) (height : Nat)
    (leaves : List (Nat × ByteArray)) (sibsBlob : ByteArray) (rest altOut : List ByteArray)
    (hH1 : 1 ≤ height) (hH28 : height ≤ 28) (hne : leaves ≠ [])
    (hleaves : ∀ p ∈ leaves, p.1 < 2 ^ height ∧ p.2.size = 32)
    (hsibMax : sibsBlob.size ≤ 10000) (hsibMod : sibsBlob.size % 32 = 0)
    (heval : merkleDfsEval height leaves sibsBlob [] = some (computedRoot, remSibs))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := v2FnOps_99, ip := 0, codeSep := cs,
        stack := sibsBlob :: encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: expectedRoot :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    computedRoot = expectedRoot ∧
    remSibs.size = 0 ∧
    merkleDfsAux height leaves sibsBlob [] = some expectedRoot ∧
    (runLoop fuel
      { ops := v2FnOps_99, ip := v2FnOps_99.size, codeSep := cs,
        stack := rest, altStack := altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none ∧
    runLoop fuel
      { ops := v2FnOps_99, ip := v2FnOps_99.size, codeSep := cs,
        stack := rest, altStack := altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } =
    runLoop fuel
      { ops := v2FnOps_99, ip := 0, codeSep := cs,
        stack := sibsBlob :: encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: expectedRoot :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  obtain ⟨cost, bufF, chunksF, hcatF, hbufFSz, hchF, hPre⟩ :=
    cert_v2_fn99_MERKLE_PRUNED_to_epi tx idx cfg hcfg fn cs ctrl hact
      expectedRoot computedRoot remSibs height leaves sibsBlob rest altOut
      hH1 hH28 hne hleaves hsibMax hsibMod heval
  obtain ⟨hok295, heq295⟩ := runsTo_sound_fwd hPre hok
  have hbufFit : FitsNum (Int.ofNat bufF.size) := fitsNum_small bufF.size (by omega)
  cases chunksF with
  | nil =>
    simp only [List.nil_append] at hok295 heq295
    obtain ⟨hbuf0, _, hrootEq, hokEnd, heqEnd⟩ :=
      cert_v2_fn99_epilogue_sound tx idx cfg hcfg fn cs ctrl hact
        computedRoot bufF expectedRoot (ByteArray.mk #[0x81]) rest altOut hbufFit fuel hok295
    have hrem0 : remSibs.size = 0 := by
      rw [← hcatF, v2s_ba_size_append, hbuf0]; rfl
    have hdfs : merkleDfsAux height leaves sibsBlob [] = some expectedRoot := by
      rw [merkleDfsAux_eq_some_iff]
      exact ⟨remSibs, hrootEq ▸ heval, hrem0⟩
    exact ⟨hrootEq, hrem0, hdfs, hokEnd, heqEnd.trans heq295⟩
  | cons c0 cs0 =>
    simp only [List.cons_append] at hok295
    obtain ⟨_, hdecNeg1, _, _, _⟩ :=
      cert_v2_fn99_epilogue_sound tx idx cfg hcfg fn cs ctrl hact
        computedRoot bufF expectedRoot c0 rest (cs0 ++ ByteArray.mk #[0x81] :: altOut) hbufFit fuel hok295
    have hcSz1 := v2s_decode_neg1_le1 hcfg hdecNeg1
    have hcGe32 := (hchF c0 (List.Mem.head _)).1
    omega

/-! ## Section 2: `FINAL_CHECK_BIND` (`v2FnOps_78`, ZC & SH checks in `ROLE_HEAD`) Reverse Soundness -/

/-- **Full-Function Reverse Soundness of `v2FnOps_78` (`FINAL_CHECK_BIND`, 15 ops):**
    Used for BOTH the AIR zero-check (`SC_DEG8`) and cyclic shift (`SC_DEG2`) terminal checks
    in `ROLE_HEAD` (`v2FnOps_60`). Error-free execution forces `EF3.add a (EF3.mul b c) = claim`! -/
theorem cert_v2_fn78_FINAL_CHECK_BIND_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (off : Nat) (bs : ByteArray) (b a : EF3) (x0 x1 x2 x3 : ByteArray) (claim : EF3)
    (rest alt : List ByteArray)
    (hfit : FitsNum (Int.ofNat off)) (hsz : off + 24 = bs.size)
    (hb : b.canonical) (ha : a.canonical)
    (hc : (decodeEF3_24 (bs.extract off bs.size)).canonical) (hcl : claim.canonical)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := v2FnOps_78, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat off) :: bs ::
                 encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
                 encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 ::
                 x0 :: x1 :: x2 :: x3 ::
                 encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    EF3.add a (EF3.mul b (decodeEF3_24 (bs.extract off bs.size))) = claim := by
  let tail24 := bs.extract off bs.size
  have ht24Sz : tail24.size = 24 := by rw [ba_size_extract bs off bs.size (by omega)]; omega
  let c := decodeEF3_24 tail24
  let bc := EF3.mul b c
  let sum := EF3.add a bc
  have hsum : sum.canonical := v2s_ef3_add_canon a bc
  let clS := x0 :: x1 :: x2 :: x3 :: encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: rest
  let aS := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: clS
  let bS := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: aS
  let s0 : VmState :=
    { ops := v2FnOps_78, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat off) :: bs :: bS,
      altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_split s0 off bs bS rfl hcfg hact (by dsimp [s0]; decide) rfl hfit rfl (by omega)
  have h1 := step1_nip { s0 with stack := tail24 :: bs.extract 0 off :: bS, ip := 1 } tail24 (bs.extract 0 off) bS rfl hact (by dsimp [s0]; decide) rfl rfl
  have h2 := step1_smallInt { s0 with stack := tail24 :: bS, ip := 2 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := invoke_spec_fn cert_v2_fn5_UNP_EF { s0 with stack := encodeScriptNum 5 :: tail24 :: bS, ip := 3 }
    (encodeScriptNum 5) v2FnBody_5 (tail24 :: bS) (encodeScriptNum c.c2 :: encodeScriptNum c.c1 :: encodeScriptNum c.c0 :: bS) alt fn 24
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_5) decode_v2FnBody_5 ⟨hcfg, rfl, rfl, rfl, tail24, bS, ht24Sz, hc, rfl, rfl⟩
  have h4 := step1_push { s0 with stack := encodeScriptNum c.c2 :: encodeScriptNum c.c1 :: encodeScriptNum c.c0 :: bS, ip := 4 } .op0 ByteArray.empty rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h5 := invoke_spec_fn cert_v2_fn0_MULE { s0 with stack := ByteArray.empty :: encodeScriptNum c.c2 :: encodeScriptNum c.c1 :: encodeScriptNum c.c0 :: bS, ip := 5 }
    ByteArray.empty v2FnBody_0 (encodeScriptNum c.c2 :: encodeScriptNum c.c1 :: encodeScriptNum c.c0 :: bS)
    (encodeScriptNum bc.c2 :: encodeScriptNum bc.c1 :: encodeScriptNum bc.c0 :: aS) alt fn 46
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_0) decode_v2FnBody_0 ⟨hcfg, htbl, rfl, rfl, rfl, b, c, aS, hb, hc, rfl, rfl⟩
  have h6 := step1_smallInt { s0 with stack := encodeScriptNum bc.c2 :: encodeScriptNum bc.c1 :: encodeScriptNum bc.c0 :: aS, ip := 6 } 1 rfl hact (by dsimp [s0]; decide) rfl
  have h7 := invoke_spec_fn cert_v2_fn1_ADDE { s0 with stack := encodeScriptNum 1 :: encodeScriptNum bc.c2 :: encodeScriptNum bc.c1 :: encodeScriptNum bc.c0 :: aS, ip := 7 }
    (encodeScriptNum 1) v2FnBody_1 (encodeScriptNum bc.c2 :: encodeScriptNum bc.c1 :: encodeScriptNum bc.c0 :: aS)
    (encodeScriptNum sum.c2 :: encodeScriptNum sum.c1 :: encodeScriptNum sum.c0 :: clS) alt fn 16
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_1) decode_v2FnBody_1 ⟨hcfg, rfl, rfl, rfl, a, bc, clS, ha, v2s_ef3_mul_canon b c, rfl, rfl⟩
  have h8 := step1_smallInt { s0 with stack := encodeScriptNum sum.c2 :: encodeScriptNum sum.c1 :: encodeScriptNum sum.c0 :: clS, ip := 8 } 2 rfl hact (by dsimp [s0]; decide) rfl
  have h9 := invoke_spec_fn cert_v2_fn2_PK_EF { s0 with stack := encodeScriptNum 2 :: encodeScriptNum sum.c2 :: encodeScriptNum sum.c1 :: encodeScriptNum sum.c0 :: clS, ip := 9 }
    (encodeScriptNum 2) v2FnBody_2 (encodeScriptNum sum.c2 :: encodeScriptNum sum.c1 :: encodeScriptNum sum.c0 :: clS)
    (encodeEF3_24 sum :: clS) alt fn 20
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_2) decode_v2FnBody_2 ⟨hcfg, rfl, rfl, rfl, sum, clS, hsum, rfl, rfl⟩
  have h10 := step1_push { s0 with stack := encodeEF3_24 sum :: clS, ip := 10 } (.direct 1) (ByteArray.mk #[0x1a]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h11 := invoke_spec_fn cert_v2_fn26_ROLL7_3
    { s0 with stack := ByteArray.mk #[0x1a] :: encodeEF3_24 sum :: clS, ip := 11 }
    (ByteArray.mk #[0x1a]) v2FnBody_26 (encodeEF3_24 sum :: clS)
    (encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: encodeEF3_24 sum :: x0 :: x1 :: x2 :: x3 :: rest) alt fn 6
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_26) decode_v2FnBody_26
    ⟨hcfg, rfl, rfl, rfl, encodeEF3_24 sum, x0, x1, x2, x3, encodeScriptNum claim.c2, encodeScriptNum claim.c1, encodeScriptNum claim.c0, rest, rfl, rfl⟩
  have h12 := step1_smallInt { s0 with stack := encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: encodeEF3_24 sum :: x0 :: x1 :: x2 :: x3 :: rest, ip := 12 } 2 rfl hact (by dsimp [s0]; decide) rfl
  have h13 := invoke_spec_fn cert_v2_fn2_PK_EF
    { s0 with stack := encodeScriptNum 2 :: encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: encodeEF3_24 sum :: x0 :: x1 :: x2 :: x3 :: rest, ip := 13 }
    (encodeScriptNum 2) v2FnBody_2
    (encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: encodeEF3_24 sum :: x0 :: x1 :: x2 :: x3 :: rest)
    (encodeEF3_24 claim :: encodeEF3_24 sum :: x0 :: x1 :: x2 :: x3 :: rest) alt fn 20
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_2) decode_v2FnBody_2
    ⟨hcfg, rfl, rfl, rfl, claim, encodeEF3_24 sum :: x0 :: x1 :: x2 :: x3 :: rest, hcl, rfl, rfl⟩
  have hPre := runsTo_trans
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6)
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h7 h8) h9) h10) h11) h12) h13)
  have hok14 := (runsTo_sound_fwd hPre hok).1
  have henc := (check_equalVerify_sound rfl hact (by dsimp [s0]; decide) rfl rfl hok14).1
  exact v2s_encodeEF3_24_inj hsum hcl henc

/-! ## Section 3: `ROLE_CODE` (`v2FnOps_61`) Reverse Soundness (Header + AIR + W0) -/

set_option maxRecDepth 20000 in
private theorem v2FnOps_61_size' : v2FnOps_61.size = 98 := rfl

private def v2Fn61_hdr_slice : Array Opcode :=
  #[.opDepth, .opSmallInt 2, .opNumEqualVerify, .opDepth, .opSmallInt 2, .opSub,
    .opPick, .opSize, .push (.direct 1) (ByteArray.mk #[0x30]), .opNumEqualVerify]

set_option maxRecDepth 20000 in
private theorem v2Fn61_hdr_extract : v2FnOps_61.extract 0 (0 + v2Fn61_hdr_slice.size) = v2Fn61_hdr_slice := rfl

private theorem v2Fn61_hdr_op (i : Nat) (hi : i < 10) :
    v2FnOps_61[0 + i]'(by rw [v2FnOps_61_size']; omega) = v2Fn61_hdr_slice[i]'hi :=
  op_of_extract v2Fn61_hdr_extract (by rw [v2FnOps_61_size']; decide) hi

private def v2Fn61_airChk_slice : Array Opcode :=
  #[.opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opEqualVerify]

set_option maxRecDepth 20000 in
private theorem v2Fn61_airChk_extract : v2FnOps_61.extract 44 (44 + v2Fn61_airChk_slice.size) = v2Fn61_airChk_slice := rfl

private theorem v2Fn61_airChk_op (i : Nat) (hi : i < 6) :
    v2FnOps_61[44 + i]'(by rw [v2FnOps_61_size']; omega) = v2Fn61_airChk_slice[i]'hi :=
  op_of_extract v2Fn61_airChk_extract (by rw [v2FnOps_61_size']; decide) hi

private def v2Fn61_w0Chk_slice : Array Opcode :=
  #[.opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .opEqualVerify]

set_option maxRecDepth 20000 in
private theorem v2Fn61_w0Chk_extract : v2FnOps_61.extract 86 (86 + v2Fn61_w0Chk_slice.size) = v2Fn61_w0Chk_slice := rfl

private theorem v2Fn61_w0Chk_op (i : Nat) (hi : i < 6) :
    v2FnOps_61[86 + i]'(by rw [v2FnOps_61_size']; omega) = v2Fn61_w0Chk_slice[i]'hi :=
  op_of_extract v2Fn61_w0Chk_extract (by rw [v2FnOps_61_size']; decide) hi

/-- **Reverse Soundness of `v2FnOps_61` (`ROLE_CODE` header, `ip = 0..10`):**
    Error-free execution forces stack arity `= 2` (`sk = [aux48, codeBlob]`) and `aux48.size = 48`. -/
theorem cert_v2_fn61_header_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (sk : List ByteArray) (hLenFit : FitsNum (Int.ofNat sk.length))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := v2FnOps_61, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    ∃ aux48 codeBlob : ByteArray, sk = [aux48, codeBlob] ∧ aux48.size = 48 := by
  have h01 : RunsTo 2
      { ops := v2FnOps_61, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_61, ip := 2, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum (Int.ofNat sk.length) :: sk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_depth hact (by rw [v2FnOps_61_size']; omega) (v2Fn61_hdr_op 0 (by decide))
    apply rt_smallInt 2 hact (by rw [v2FnOps_61_size']; omega) (v2Fn61_hdr_op 1 (by decide))
    exact runsTo_refl _
  have hok2 := (runsTo_sound_fwd h01 hok).1
  rcases check_numEqualVerify_encode_sound hcfg hLenFit (fitsNum_small 2 (by decide)) rfl hact
    (by dsimp only; rw [v2FnOps_61_size']; omega) (by dsimp only; rw [v2Fn61_hdr_op 2 (by decide)]; rfl) rfl hok2 with ⟨hSkLen, f3, _, hok3, _⟩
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
            { ops := v2FnOps_61, ip := 3, codeSep := cs, stack := [aux48, codeBlob], altStack := alt,
              controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := v2FnOps_61, ip := 9, codeSep := cs,
              stack := encodeScriptNum (Int.ofNat 48) :: encodeScriptNum (Int.ofNat aux48.size) :: aux48 :: [aux48, codeBlob],
              altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
          apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
          apply rt_depth hact (by rw [v2FnOps_61_size']; omega) (v2Fn61_hdr_op 3 (by decide))
          apply rt_smallInt 2 hact (by rw [v2FnOps_61_size']; omega) (v2Fn61_hdr_op 4 (by decide))
          apply rt_sub hcfg hact (by rw [v2FnOps_61_size']; omega) (v2Fn61_hdr_op 5 (by decide))
            (fitsNum_small 2 (by decide)) (fitsNum_small 2 (by decide)) (fitsNum_small 0 (by decide))
          apply rt_pick hcfg hact (by rw [v2FnOps_61_size']; omega) (v2Fn61_hdr_op 6 (by decide)) (fitsNum_small 0 (by decide)) rfl
          apply rt_size hact (by rw [v2FnOps_61_size']; omega) (v2Fn61_hdr_op 7 (by decide))
          apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (by rw [v2FnOps_61_size']; omega) (v2Fn61_hdr_op 8 (by decide)) (by decide) (by decide)
          rw [← v2s_enc_48]
          exact runsTo_refl _
        have hok9 := (runsTo_sound_fwd h38 hok3).1
        rcases check_numEqualVerify_sound rfl hact (by dsimp only; rw [v2FnOps_61_size']; omega)
          (by dsimp only; rw [v2Fn61_hdr_op 9 (by decide)]; rfl) rfl hok9 with ⟨⟨av, bv, hav, hbv, heqv⟩, _⟩
        rw [decodeNum_okCfg_encode hcfg (fitsNum_small 48 (by decide))] at hbv
        cases hbv
        unfold decodeNum at hav
        split at hav
        · cases hav
        · split at hav
          · cases hav
          · rw [decode_encode_id] at hav
            cases hav
            exact ⟨aux48, codeBlob, rfl, Int.ofNat.inj heqv⟩

/-- **Reverse Soundness of `v2FnOps_61` (`ROLE_CODE` AIR & W0 binding checks, `ip = 44..50` & `ip = 86..92`):**
    Error-free execution forces `computedAir24 = aux48.extract 0 24` and `computedW0_24 = aux48.extract 24 48`! -/
theorem cert_v2_fn61_air_check_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (computedAir24 shared aux48 codeBlob : ByteArray) (hauxSz : aux48.size = 48)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := v2FnOps_61, ip := 44, codeSep := cs,
        stack := [computedAir24, shared, aux48, aux48, codeBlob], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    computedAir24 = aux48.extract 0 24 := by
  have hPre : RunsTo 5
      { ops := v2FnOps_61, ip := 44, codeSep := cs,
        stack := [computedAir24, shared, aux48, aux48, codeBlob], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_61, ip := 49, codeSep := cs,
        stack := [aux48.extract 0 24, computedAir24, shared, aux48, aux48, codeBlob], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_smallInt 2 hact (by rw [v2FnOps_61_size']; omega) (v2Fn61_airChk_op 0 (by decide))
    apply rt_pick hcfg hact (by rw [v2FnOps_61_size']; omega) (v2Fn61_airChk_op 1 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [v2FnOps_61_size']; omega) (v2Fn61_airChk_op 2 (by decide)) (by decide) (by decide)
    rw [← v2s_enc_24]
    apply rt_split hcfg hact (by rw [v2FnOps_61_size']; omega) (v2Fn61_airChk_op 3 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
    apply rt_drop hact (by rw [v2FnOps_61_size']; omega) (v2Fn61_airChk_op 4 (by decide))
    exact runsTo_refl _
  have hok49 := (runsTo_sound_fwd hPre hok).1
  exact (check_equalVerify_sound rfl hact (by dsimp only; rw [v2FnOps_61_size']; omega) (by dsimp only; rw [v2Fn61_airChk_op 5 (by decide)]; rfl) rfl hok49).1

theorem cert_v2_fn61_w0_check_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (computedW0_24 shared aux48 codeBlob : ByteArray) (hauxSz : aux48.size = 48)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := v2FnOps_61, ip := 86, codeSep := cs,
        stack := [computedW0_24, shared, aux48, aux48, codeBlob], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    computedW0_24 = aux48.extract 24 48 := by
  have hPre : RunsTo 5
      { ops := v2FnOps_61, ip := 86, codeSep := cs,
        stack := [computedW0_24, shared, aux48, aux48, codeBlob], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_61, ip := 91, codeSep := cs,
        stack := [aux48.extract 24 48, computedW0_24, shared, aux48, aux48, codeBlob], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_smallInt 2 hact (by rw [v2FnOps_61_size']; omega) (v2Fn61_w0Chk_op 0 (by decide))
    apply rt_pick hcfg hact (by rw [v2FnOps_61_size']; omega) (v2Fn61_w0Chk_op 1 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [v2FnOps_61_size']; omega) (v2Fn61_w0Chk_op 2 (by decide)) (by decide) (by decide)
    rw [← v2s_enc_24]
    apply rt_split hcfg hact (by rw [v2FnOps_61_size']; omega) (v2Fn61_w0Chk_op 3 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
    apply rt_nip hact (by rw [v2FnOps_61_size']; omega) (v2Fn61_w0Chk_op 4 (by decide))
    rw [hauxSz]
    exact runsTo_refl _
  have hok91 := (runsTo_sound_fwd hPre hok).1
  exact (check_equalVerify_sound rfl hact (by dsimp only; rw [v2FnOps_61_size']; omega) (by dsimp only; rw [v2Fn61_w0Chk_op 5 (by decide)]; rfl) rfl hok91).1

/-! ## Section 4: `ROLE_T0` (`v2FnOps_62`) Reverse Soundness (Zero-Pad & Fold-vs-FinalEval) -/

set_option maxRecDepth 20000 in
private theorem v2FnOps_62_size' : v2FnOps_62.size = 247 := rfl

private def v2Fn62_pad_slice : Array Opcode :=
  #[.opDepth, .opSmallInt 3, .opNumEqualVerify, .push .op0 ByteArray.empty, .opInputIndex,
    .opSmallInt 2, .opNumEqual, .opIf, .push (.direct 2) (ByteArray.mk #[0xc0, 0x12]),
    .opElse, .push (.direct 2) (ByteArray.mk #[0x00, 0x11]), .opEndIf,
    .opSmallInt 3, .opPick, .opSize, .opNip, .opSub, .opNum2Bin, .opEqualVerify]

set_option maxRecDepth 20000 in
private theorem v2Fn62_pad_extract : v2FnOps_62.extract 0 (0 + v2Fn62_pad_slice.size) = v2Fn62_pad_slice := rfl

private theorem v2Fn62_pad_op (i : Nat) (hi : i < 19) :
    v2FnOps_62[0 + i]'(by rw [v2FnOps_62_size']; omega) = v2Fn62_pad_slice[i]'hi :=
  op_of_extract v2Fn62_pad_extract (by rw [v2FnOps_62_size']; decide) hi

private def v2Fn62_chk_slice : Array Opcode :=
  #[.opSmallInt 3, .opRoll, .opNumEqualVerify, .opRot, .opNumEqualVerify, .opNumEqualVerify]

set_option maxRecDepth 20000 in
private theorem v2Fn62_chk_extract : v2FnOps_62.extract 226 (226 + v2Fn62_chk_slice.size) = v2Fn62_chk_slice := rfl

private theorem v2Fn62_chk_op (i : Nat) (hi : i < 6) :
    v2FnOps_62[226 + i]'(by rw [v2FnOps_62_size']; omega) = v2Fn62_chk_slice[i]'hi :=
  op_of_extract v2Fn62_chk_extract (by rw [v2FnOps_62_size']; decide) hi

/-- **Reverse Soundness of `v2FnOps_62` (`ROLE_T0` checked dual-shard zero-pad, `ip = 0..19`):**
    Error-free execution on `[pad, sibs, leaves]` forces `checkedZeroPadSpec (v2RoleT0PadTarget idx) sibs pad`
    (i.e. `sibs.size ≤ target` and `pad = ByteArray.mk (Array.replicate (target - sibs.size) 0)`) —
    zero-byte malleability directly on the full shipped `v2FnOps_62` bytecode! -/
theorem cert_v2_fn62_zeroPad_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (pad sibs leaves : ByteArray) (hidx : idx ≤ 10000) (hsibMax : sibs.size ≤ 10000)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := v2FnOps_62, ip := 0, codeSep := cs, stack := [pad, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    checkedZeroPadSpec (v2RoleT0PadTarget idx) sibs pad := by
  let target := v2RoleT0PadTarget idx
  have htLe : target ≤ 4800 := by unfold target v2RoleT0PadTarget; split <;> omega
  have hPre : RunsTo 7
      { ops := v2FnOps_62, ip := 0, codeSep := cs, stack := [pad, sibs, leaves], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 7, codeSep := cs,
        stack := encodeBool (decide (Int.ofNat idx = Int.ofNat 2)) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) (by decide)
    apply rt_depth hact (by rw [v2FnOps_62_size']; omega) (v2Fn62_pad_op 0 (by decide))
    apply rt_smallInt 3 hact (by rw [v2FnOps_62_size']; omega) (v2Fn62_pad_op 1 (by decide))
    apply rt_numEqVerify hcfg hact (by rw [v2FnOps_62_size']; omega) (v2Fn62_pad_op 2 (by decide))
      (fitsNum_small 3 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_62_size']; omega) (v2Fn62_pad_op 3 (by decide)) (by decide) (by decide)
    apply rt_inputIndex hact (by rw [v2FnOps_62_size']; omega) (v2Fn62_pad_op 4 (by decide))
    apply rt_smallInt 2 hact (by rw [v2FnOps_62_size']; omega) (v2Fn62_pad_op 5 (by decide))
    apply rt_numEq hcfg hact (by rw [v2FnOps_62_size']; omega) (v2Fn62_pad_op 6 (by decide))
      (fitsNum_small idx (by omega)) (fitsNum_small 2 (by decide))
    exact runsTo_refl _
  have hBranch : RunsTo 5
      { ops := v2FnOps_62, ip := 7, codeSep := cs,
        stack := encodeBool (decide (Int.ofNat idx = Int.ofNat 2)) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 12, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat target) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    by_cases h2 : idx = 2
    · have hcond : decide (Int.ofNat idx = Int.ofNat 2) = true := by simp [h2]
      have ht : target = 4800 := by simp [target, v2RoleT0PadTarget, h2]
      rw [hcond, ht]
      have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      have h7 := runsTo_if_enter
        { ops := v2FnOps_62, ip := 7, codeSep := cs,
          stack := encodeBool true :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool true) (ByteArray.empty :: pad :: sibs :: leaves :: [])
        rfl hact (by dsimp only; rw [v2FnOps_62_size']; omega) (by dsimp only; rw [v2Fn62_pad_op 7 (by decide)]; rfl) rfl
      have h8 := step1_push
        { ops := v2FnOps_62, ip := 8, codeSep := cs,
          stack := ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (.direct 2) (ByteArray.mk #[0xc0, 0x12]) rfl hcfg hactT
        (by dsimp only; rw [v2FnOps_62_size']; omega) (by dsimp only; rw [v2Fn62_pad_op 8 (by decide)]; rfl) (by decide) (by decide)
      rw [← v2s_enc_4800] at h8
      have h9 := runsTo_else
        { ops := v2FnOps_62, ip := 9, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 4800) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true ctrl rfl (by dsimp only; rw [v2FnOps_62_size']; omega) (by dsimp only; rw [v2Fn62_pad_op 9 (by decide)]; rfl) rfl
      have h10 := runsTo_skip_inactive
        { ops := v2FnOps_62, ip := 10, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 4800) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        1 rfl (by simp [executionIsActive])
        (by dsimp only; rw [v2FnOps_62_size']; omega)
        (fun k hk => by cases k with | zero => dsimp only; rw [v2Fn62_pad_op 10 (by decide)]; rfl | succ _ => omega)
      have h11 := runsTo_endif
        { ops := v2FnOps_62, ip := 11, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 4800) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false ctrl rfl (by dsimp only; rw [v2FnOps_62_size']; omega) (by dsimp only; rw [v2Fn62_pad_op 11 (by decide)]; rfl) rfl
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h7 h8) h9) h10) h11)
    · have hcond : decide (Int.ofNat idx = Int.ofNat 2) = false := decide_eq_false (by intro h; exact h2 (Int.ofNat.inj h))
      have ht : target = 4352 := by simp [target, v2RoleT0PadTarget, h2]
      rw [hcond, ht]
      have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      have h7 := runsTo_if_enter
        { ops := v2FnOps_62, ip := 7, codeSep := cs,
          stack := encodeBool false :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool false) (ByteArray.empty :: pad :: sibs :: leaves :: [])
        rfl hact (by dsimp only; rw [v2FnOps_62_size']; omega) (by dsimp only; rw [v2Fn62_pad_op 7 (by decide)]; rfl) rfl
      have h8 := runsTo_skip_inactive
        { ops := v2FnOps_62, ip := 8, codeSep := cs,
          stack := ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        1 rfl (by simp [executionIsActive])
        (by dsimp only; rw [v2FnOps_62_size']; omega)
        (fun k hk => by cases k with | zero => dsimp only; rw [v2Fn62_pad_op 8 (by decide)]; rfl | succ _ => omega)
      have h9 := runsTo_else
        { ops := v2FnOps_62, ip := 9, codeSep := cs,
          stack := ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false ctrl rfl (by dsimp only; rw [v2FnOps_62_size']; omega) (by dsimp only; rw [v2Fn62_pad_op 9 (by decide)]; rfl) rfl
      have h10 := step1_push
        { ops := v2FnOps_62, ip := 10, codeSep := cs,
          stack := ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (.direct 2) (ByteArray.mk #[0x00, 0x11]) rfl hcfg hactT
        (by dsimp only; rw [v2FnOps_62_size']; omega) (by dsimp only; rw [v2Fn62_pad_op 10 (by decide)]; rfl) (by decide) (by decide)
      rw [← v2s_enc_4352] at h10
      have h11 := runsTo_endif
        { ops := v2FnOps_62, ip := 11, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 4352) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true ctrl rfl (by dsimp only; rw [v2FnOps_62_size']; omega) (by dsimp only; rw [v2Fn62_pad_op 11 (by decide)]; rfl) rfl
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h7 h8) h9) h10) h11)
  have hSubFit : FitsNum (Int.ofNat target - Int.ofNat sibs.size) :=
    fitsNum_of_bounds _ (by simp only [Int.ofNat_eq_natCast]; omega) (by simp only [Int.ofNat_eq_natCast]; omega)
  have hMid : RunsTo 5
      { ops := v2FnOps_62, ip := 12, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat target) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 17, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat target - Int.ofNat sibs.size) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_smallInt 3 hact (by rw [v2FnOps_62_size']; omega) (v2Fn62_pad_op 12 (by decide))
    apply rt_pick hcfg hact (by rw [v2FnOps_62_size']; omega) (v2Fn62_pad_op 13 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_size hact (by rw [v2FnOps_62_size']; omega) (v2Fn62_pad_op 14 (by decide))
    apply rt_nip hact (by rw [v2FnOps_62_size']; omega) (v2Fn62_pad_op 15 (by decide))
    apply rt_sub hcfg hact (by rw [v2FnOps_62_size']; omega) (v2Fn62_pad_op 16 (by decide))
      (fitsNum_small target (by omega)) (fitsNum_small sibs.size (by omega)) hSubFit
    exact runsTo_refl _
  have hok17 := (runsTo_sound_fwd (runsTo_trans (runsTo_trans hPre hBranch) hMid) hok).1
  -- ip = 17: OP_NUM2BIN forces 0 ≤ target - sibs.size (so sibs.size ≤ target!)
  rcases step_sound_fwd rfl (by dsimp only; rw [v2FnOps_62_size']; omega) hok17 with ⟨f18, _, hok18, _⟩
  have hop17 : v2FnOps_62[17]'(by rw [v2FnOps_62_size']; omega) = .opNum2Bin := by
    rw [v2Fn62_pad_op 17 (by decide)]; rfl
  rw [hop17] at hok18
  by_cases hle : sibs.size ≤ target
  · have hsubEq : Int.ofNat target - Int.ofNat sibs.size = Int.ofNat (target - sibs.size) := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hstep17 : stepOne
        { ops := v2FnOps_62, ip := 17, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat target - Int.ofNat sibs.size) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        .opNum2Bin =
        { ops := v2FnOps_62, ip := 18, codeSep := cs,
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
      rw [padScriptNum_zero (target - sibs.size)]
    rw [hstep17] at hok18
    have hpadEq := (check_equalVerify_sound rfl hact (by dsimp only; rw [v2FnOps_62_size']; omega) (by dsimp only; rw [v2Fn62_pad_op 18 (by decide)]; rfl) rfl hok18).1
    refine ⟨hle, ?_, ?_⟩
    · rw [hpadEq]; change (List.replicate (target - sibs.size) (0 : UInt8)).toArray.size = _; simp; rfl
    · intro i hi; subst hpadEq; simp
  · exfalso
    have hlt : Int.ofNat target - Int.ofNat sibs.size < 0 := by simp only [Int.ofNat_eq_natCast]; omega
    have hfail : stepOne
        { ops := v2FnOps_62, ip := 17, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat target - Int.ofNat sibs.size) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        .opNum2Bin =
        fail { ops := v2FnOps_62, ip := 17, codeSep := cs,
               stack := encodeScriptNum (Int.ofNat target - Int.ofNat sibs.size) :: ByteArray.empty :: pad :: sibs :: leaves :: [],
               altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          .insufficientLength := by
      unfold stepOne stepActive
      simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        decodeNum_okCfg_encode hcfg hSubFit, hlt, ↓reduceIte]
    rw [hfail] at hok18
    exact absurd hok18 (runLoop_fail_error_ne_none f18 _ .insufficientLength)

/-- **Reverse Soundness of `v2FnOps_62` (`ROLE_T0` per-query `FOLD_T0_BASE_K6` vs `FINAL_EVAL` check, `ip = 226..232`):**
    Error-free execution of the 3 `OP_NUMEQUALVERIFY` checks inside Loop 6 forces
    `lhs = rhs` in `F_{p^3}` (i.e. `EF3.scale foldV ((fe.2 * INV_64) % P) = fe.1`)! -/
theorem cert_v2_fn62_fold_eval_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (lhs rhs : EF3) (rest : List ByteArray) (hlhsC : lhs.canonical) (hrhsC : rhs.canonical)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := v2FnOps_62, ip := 226, codeSep := cs,
        stack := encodeScriptNum lhs.c2 :: encodeScriptNum lhs.c1 :: encodeScriptNum lhs.c0 ::
                 encodeScriptNum rhs.c2 :: encodeScriptNum rhs.c1 :: encodeScriptNum rhs.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    lhs = rhs := by
  have h1 : RunsTo 2
      { ops := v2FnOps_62, ip := 226, codeSep := cs,
        stack := encodeScriptNum lhs.c2 :: encodeScriptNum lhs.c1 :: encodeScriptNum lhs.c0 ::
                 encodeScriptNum rhs.c2 :: encodeScriptNum rhs.c1 :: encodeScriptNum rhs.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 228, codeSep := cs,
        stack := encodeScriptNum rhs.c2 :: encodeScriptNum lhs.c2 ::
                 encodeScriptNum lhs.c1 :: encodeScriptNum lhs.c0 ::
                 encodeScriptNum rhs.c1 :: encodeScriptNum rhs.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_smallInt 3 hact (by rw [v2FnOps_62_size']; omega) (v2Fn62_chk_op 0 (by decide))
    apply rt_roll hcfg hact (by rw [v2FnOps_62_size']; omega) (v2Fn62_chk_op 1 (by decide)) (fitsNum_small 3 (by decide)) rfl
    exact runsTo_refl _
  have hok228 := (runsTo_sound_fwd h1 hok).1
  rcases check_numEqualVerify_encode_sound hcfg (v2s_fitsNum_canon hlhsC.2.2) (v2s_fitsNum_canon hrhsC.2.2) rfl hact
    (by dsimp only; rw [v2FnOps_62_size']; omega) (by dsimp only; rw [v2Fn62_chk_op 2 (by decide)]; rfl) rfl hok228 with ⟨hc2, f229, _, hok229, _⟩
  have h2 : RunsTo 1
      { ops := v2FnOps_62, ip := 229, codeSep := cs,
        stack := encodeScriptNum lhs.c1 :: encodeScriptNum lhs.c0 ::
                 encodeScriptNum rhs.c1 :: encodeScriptNum rhs.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_62, ip := 230, codeSep := cs,
        stack := encodeScriptNum rhs.c1 :: encodeScriptNum lhs.c1 ::
                 encodeScriptNum lhs.c0 :: encodeScriptNum rhs.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 0) (by decide)
    apply rt_rot hact (by rw [v2FnOps_62_size']; omega) (v2Fn62_chk_op 3 (by decide))
    exact runsTo_refl _
  have hok230 := (runsTo_sound_fwd h2 hok229).1
  rcases check_numEqualVerify_encode_sound hcfg (v2s_fitsNum_canon hlhsC.2.1) (v2s_fitsNum_canon hrhsC.2.1) rfl hact
    (by dsimp only; rw [v2FnOps_62_size']; omega) (by dsimp only; rw [v2Fn62_chk_op 4 (by decide)]; rfl) rfl hok230 with ⟨hc1, f231, _, hok231, _⟩
  rcases check_numEqualVerify_encode_sound hcfg (v2s_fitsNum_canon hrhsC.1) (v2s_fitsNum_canon hlhsC.1) rfl hact
    (by dsimp only; rw [v2FnOps_62_size']; omega) (by dsimp only; rw [v2Fn62_chk_op 5 (by decide)]; rfl) rfl hok231 with ⟨hc0, _, _, _, _⟩
  cases lhs; cases rhs
  dsimp only at hc0 hc1 hc2
  rw [hc0, hc1, hc2]

/-! ## Section 5: `ROLE_HEAD` (`v2FnOps_60`) Reverse Soundness (Header & Terminal WHIR Check) -/

/-- **Reverse Soundness of `v2FnOps_60` (`ROLE_HEAD` header, `ip = 0..8` & `ip = 19..25`):**
    Error-free execution forces stack arity `= 3` (`sk = [shared, phead, pub]`) and `pub.size = 32`. -/
theorem cert_v2_fn60_header_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (sk : List ByteArray) (hLenFit : FitsNum (Int.ofNat sk.length))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := v2FnOps_60, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    ∃ shared phead pub : ByteArray, sk = [shared, phead, pub] ∧ pub.size = 32 := by
  have h01 : RunsTo 2
      { ops := v2FnOps_60, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 2, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum (Int.ofNat sk.length) :: sk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_depth hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c0 0 (by decide)]; rfl)
    apply rt_smallInt 3 hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c0 1 (by decide)]; rfl)
    exact runsTo_refl _
  have hok2 := (runsTo_sound_fwd h01 hok).1
  rcases check_numEqualVerify_encode_sound hcfg hLenFit (fitsNum_small 3 (by decide)) rfl hact
    (by dsimp only; rw [v2FnOps_60_size]; omega) (by dsimp only; rw [ops60_c0 2 (by decide)]; rfl) rfl hok2 with ⟨hSkLen, f3, _, hok3, _⟩
  have hSkLenNat : sk.length = 3 := Int.ofNat.inj hSkLen
  cases sk with
  | nil => simp at hSkLenNat
  | cons shared tl1 =>
    cases tl1 with
    | nil => simp at hSkLenNat
    | cons phead tl2 =>
      cases tl2 with
      | nil => simp at hSkLenNat
      | cons pub tl3 =>
        cases tl3 with
        | cons _ _ => simp at hSkLenNat
        | nil =>
          have h36 : RunsTo 4
              { ops := v2FnOps_60, ip := 3, codeSep := cs, stack := [shared, phead, pub], altStack := alt,
                controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              { ops := v2FnOps_60, ip := 7, codeSep := cs,
                stack := encodeScriptNum (Int.ofNat 32) :: encodeScriptNum (Int.ofNat pub.size) :: pub :: [shared, phead, pub],
                altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
            apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
            apply rt_smallInt 2 hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c0 3 (by decide)]; rfl)
            apply rt_pick hcfg hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c0 4 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
            apply rt_size hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c0 5 (by decide)]; rfl)
            apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c0 6 (by decide)]; rfl) (by decide) (by decide)
            rw [← v2s_enc_32]
            exact runsTo_refl _
          have hok7 := (runsTo_sound_fwd h36 hok3).1
          rcases check_numEqualVerify_sound rfl hact (by dsimp only; rw [v2FnOps_60_size]; omega)
            (by dsimp only; rw [ops60_c0 7 (by decide)]; rfl) rfl hok7 with ⟨⟨av, bv, hav, hbv, heqv⟩, _⟩
          rw [decodeNum_okCfg_encode hcfg (fitsNum_small 32 (by decide))] at hbv
          cases hbv
          unfold decodeNum at hav
          split at hav
          · cases hav
          · split at hav
            · cases hav
            · rw [decode_encode_id] at hav
              cases hav
              exact ⟨shared, phead, pub, rfl, Int.ofNat.inj heqv⟩

/-- **Reverse Soundness of `v2FnOps_60` (`ROLE_HEAD` `phead.size = 6640` check, `ip = 19..25`):** -/
theorem cert_v2_fn60_phead_size_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (shared phead pub : ByteArray) (fuel : Nat)
    (hok : (runLoop fuel
      { ops := v2FnOps_60, ip := 19, codeSep := cs, stack := [shared, phead, pub], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    phead.size = 6640 := by
  have h19 : RunsTo 5
      { ops := v2FnOps_60, ip := 19, codeSep := cs, stack := [shared, phead, pub], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 24, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 6640) :: encodeScriptNum (Int.ofNat phead.size) :: [shared, phead, pub],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_smallInt 1 hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c0 19 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c0 20 (by decide)]; rfl) (fitsNum_small 1 (by decide)) rfl
    apply rt_size hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c0 21 (by decide)]; rfl)
    apply rt_nip hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c0 22 (by decide)]; rfl)
    apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x19]) hcfg hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c0 23 (by decide)]; rfl) (by decide) (by decide)
    rw [← v2s_enc_6640]
    exact runsTo_refl _
  have hok24 := (runsTo_sound_fwd h19 hok).1
  rcases check_numEqualVerify_sound rfl hact (by dsimp only; rw [v2FnOps_60_size]; omega)
    (by dsimp only; rw [ops60_c0 24 (by decide)]; rfl) rfl hok24 with ⟨⟨av, bv, hav, hbv, heqv⟩, _⟩
  rw [decodeNum_okCfg_encode hcfg (fitsNum_small 6640 (by decide))] at hbv
  cases hbv
  unfold decodeNum at hav
  split at hav
  · cases hav
  · split at hav
    · cases hav
    · rw [decode_encode_id] at hav
      cases hav
      exact Int.ofNat.inj heqv

/-- **Reverse Soundness of `v2FnOps_60` (`ROLE_HEAD` terminal WHIR binding check, `ip = 430..454`):**
    Without assuming `EF3.mul mleVal w0V = clFin`, error-free execution of Phase 12 of Input 0
    `ROLE_HEAD` forces the exact terminal WHIR equation
    `EF3.mul mleVal (decodeEF3_24 (aux48.extract 24 48)) = clFin`! -/
theorem cert_v2_fn60_whir_final_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alpha24 betaSh24 gamma24 eta24 st16 alphaFin alphas0 ry1 rx1 rt0 shared pub : ByteArray)
    (clFin mleVal : EF3) (inp0 inp1 : TxInput) (aux48 : ByteArray) (alt : List ByteArray)
    (halFinSz : alphaFin.size = 168)
    (halFinCan : ∀ i < 7, (decodeEF3_24 (alphaFin.extract (24 * i) (24 * (i + 1)))).canonical)
    (hclFinC : clFin.canonical)
    (hin0 : tx.inputs[0]? = some inp0)
    (hin0Ge : 6332 ≤ inp0.unlockingBytecode.size) (hin0Le : inp0.unlockingBytecode.size ≤ 10000)
    (hin1 : tx.inputs[1]? = some inp1)
    (hin1Ge : 9580 ≤ inp1.unlockingBytecode.size) (hin1Le : inp1.unlockingBytecode.size ≤ 10000)
    (hin1Tag : inp1.unlockingBytecode.extract 9531 9532 = ByteArray.mk #[0x30])
    (hin1Aux : inp1.unlockingBytecode.extract 9532 9580 = aux48)
    (haFinIn0Can : ∀ i < 128, (decodeEF3_24 ((inp0.unlockingBytecode.extract 3260 6332).extract (24 * i) (24 * (i + 1)))).canonical)
    (hmleEq : evalMleEF3 (decodeEF3List alphaFin 7) (decodeEF3List (inp0.unlockingBytecode.extract 3260 6332) 128) = [mleVal])
    (hw0C : (decodeEF3_24 (aux48.extract 24 48)).canonical)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := v2FnOps_60, ip := 430, codeSep := cs,
        stack := [alpha24, betaSh24, gamma24, eta24, st16, alphaFin,
                  encodeScriptNum clFin.c2, encodeScriptNum clFin.c1, encodeScriptNum clFin.c0,
                  alphas0, ry1, rx1, rt0, shared, pub],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    EF3.mul mleVal (decodeEF3_24 (aux48.extract 24 48)) = clFin := by
  let aFinalIn0 := inp0.unlockingBytecode.extract 3260 6332
  let w0V := decodeEF3_24 (aux48.extract 24 48)
  have haFinIn0Sz : aFinalIn0.size = 3072 := by
    dsimp only [aFinalIn0]; rw [ba_size_extract _ 3260 6332 (by decide)]; omega
  have hauxSz : aux48.size = 48 := by
    rw [← hin1Aux, ba_size_extract _ 9532 9580 (by decide)]; omega
  have haux24Sz : (aux48.extract 24 48).size = 24 := by
    rw [ba_size_extract aux48 24 48 (by decide), hauxSz]; decide
  have hmleC : mleVal.canonical := by
    have hstepCan : ∀ (r : EF3) (l : List EF3), ∀ x ∈ evalMleEF3Step r l, x.canonical := by
      intro r l; induction l using evalMleEF3Step.induct with
      | case1 f0 f1 rest ih2 =>
        intro x hx; simp only [evalMleEF3Step, List.mem_cons] at hx
        rcases hx with rfl | hx'; exact v2s_ef3_add_canon _ _; exact ih2 x hx'
      | case2 _ _ => intro y hy; simp [evalMleEF3Step] at hy
    have hcan : ∀ (rs l : List EF3), rs ≠ [] → ∀ x ∈ evalMleEF3 rs l, x.canonical := by
      intro rs; induction rs with
      | nil => intro _ hne; exact absurd rfl hne
      | cons r rt ih =>
        intro l _ x hx
        cases rt with
        | nil => exact hstepCan r l x hx
        | cons r2 rt2 => exact ih (evalMleEF3Step r l) (List.cons_ne_nil _ _) x hx
    have hne : decodeEF3List alphaFin 7 ≠ [] := by
      intro h; have hlen := congrArg List.length h; simp [decodeEF3List] at hlen
    exact hcan (decodeEF3List alphaFin 7) (decodeEF3List aFinalIn0 128) hne mleVal (by rw [hmleEq]; simp)
  have hlk70 : fnLookup fn (ByteArray.mk #[0x46]) = some v2FnBody_70 :=
    v2FnLookup_of_hasTable htbl (by decide : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x46]) = some v2FnBody_70)
  have hlk115 := v2FnLookup_of_hasTable htbl v2FnLookup_115
  have hlk85 : fnLookup fn (ByteArray.mk #[0x55]) = some v2FnBody_85 :=
    v2FnLookup_of_hasTable htbl (by decide : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x55]) = some v2FnBody_85)
  have hlk5 := v2FnLookup_of_hasTable htbl v2FnLookup_5
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hlk2 := v2FnLookup_of_hasTable htbl v2FnLookup_2
  have hPre : RunsTo (1 + (1 + 8 + (1 + (1 + (1 + (1 + (83 + 115 * (7 - 1) + 565 * 2 ^ (7 - 3)) + (1 + (1 + 15 + (1 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 20 + 0)))))))))))))))))))))))
      { ops := v2FnOps_60, ip := 430, codeSep := cs,
        stack := [alpha24, betaSh24, gamma24, eta24, st16, alphaFin,
                  encodeScriptNum clFin.c2, encodeScriptNum clFin.c1, encodeScriptNum clFin.c0,
                  alphas0, ry1, rx1, rt0, shared, pub],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 453, codeSep := cs,
        stack := [encodeEF3_24 clFin, encodeEF3_24 (EF3.mul mleVal w0V),
                  alpha24, betaSh24, gamma24, eta24, st16, alphaFin, alphas0, ry1, rx1, rt0, shared, pub],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_push (.direct 1) (ByteArray.mk #[0x46]) hcfg hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 0 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn70_READ_HEAD_EVAL_SLICE hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 1 (by decide)]; rfl) hlk70 decode_v2FnBody_70
      ⟨hcfg, rfl, rfl, rfl, inp0, hin0, hin0Ge, hin0Le, rfl⟩
    apply rt_smallInt 6 hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 2 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 3 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x73]) hcfg hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 4 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn115_EVAL_FINAL_MLE hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 5 (by decide)]; rfl) hlk115 decode_v2FnBody_115
      ⟨hcfg, htbl, rfl, rfl, 7, aFinalIn0, alphaFin, mleVal, _, by decide, by decide, haFinIn0Sz, halFinSz, haFinIn0Can, halFinCan, hmleEq, rfl, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x55]) hcfg hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 6 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn85_READ_IN1_AUX48 hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 7 (by decide)]; rfl) hlk85 decode_v2FnBody_85
      ⟨hcfg, rfl, rfl, rfl, inp1, aux48, hin1, hin1Le, hin1Ge, hin1Tag, hin1Aux, rfl⟩
    apply rt_nip hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 8 (by decide)]; rfl)
    apply rt_smallInt 5 hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 9 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn5_UNP_EF hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 10 (by decide)]; rfl) hlk5 decode_v2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, aux48.extract 24 48, _, haux24Sz, hw0C, rfl, rfl⟩
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 11 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn0_MULE hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 12 (by decide)]; rfl) hlk0 decode_v2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, mleVal, w0V, _, hmleC, hw0C, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 13 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn2_PK_EF hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 14 (by decide)]; rfl) hlk2 decode_v2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, EF3.mul mleVal w0V, _, v2s_ef3_mul_canon _ _, rfl, rfl⟩
    apply rt_smallInt 9 hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 15 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 16 (by decide)]; rfl) (fitsNum_small 9 (by decide)) rfl
    apply rt_smallInt 9 hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 17 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 18 (by decide)]; rfl) (fitsNum_small 9 (by decide)) rfl
    apply rt_smallInt 9 hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 19 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 20 (by decide)]; rfl) (fitsNum_small 9 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 21 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn2_PK_EF hact (by rw [v2FnOps_60_size]; omega) (by rw [ops60_c14 22 (by decide)]; rfl) hlk2 decode_v2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, clFin, _, hclFinC, rfl, rfl⟩
    exact runsTo_refl _
  have hok453 := (runsTo_sound_fwd hPre hok).1
  have henc := (check_equalVerify_sound rfl hact (by dsimp only; rw [v2FnOps_60_size]; omega) (by dsimp only; rw [ops60_c14 23 (by decide)]; rfl) rfl hok453).1
  exact v2s_encodeEF3_24_inj (v2s_ef3_mul_canon _ _) hclFinC henc

end CashVM.WhirD13V2Sound
