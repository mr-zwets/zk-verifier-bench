import CashVM.HoareSound
import CashVM.Plonky3D28Cert

/-!
# CashVM.Plonky3D28Sound

Reverse-direction / **soundness** theorems (`(runLoop fuel st0).error = none → ...`) for
the critical on-chain security checks of shipped **`d28-p2-1tx-cap5`**
(`stark/submission/private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5`):

1. **`cert_p3_fn83_sound`** (`FS_FP`, `p3FnOps_83`): error-free execution forces the squeezed
   64-bit Fiat-Shamir word to be canonical (`< P`, `p3FsFpValid dig buf`).
2. **`cert_p3_fn58_sound`** (`FS_POW28`, `p3FnOps_58`): error-free execution forces the 28-bit
   grinding proof-of-work (`p3Pow28Valid dig nonce`, trailing 64-bit word `% 2^28 = 0`).
3. **`cert_p3_fn15_cap_sound`** (`MERKLE_CAP5_PATH`, `p3FnOps_15` suffix `ip = 39..61`):
   error-free execution forces path exhaustion (`pathMid = empty`) AND equality of the computed
   Merkle cap-5 root node against the committed 32-byte entry in `capBytes`.
4. **`cert_p3_fn0_aux24_sound`** (`ROLE_CODE`, `p3FnOps_0` `ip = 317..320`):
   error-free execution forces `computedAux24 = aux24` (cross-input AIR-part-0 handoff).
5. **`cert_p3_fn1_header_sound`** (`ROLE_HEAD`, `p3FnOps_1` `ip = 0..6`):
   error-free execution forces stack depth `= 1` and HEAD witness length `= 9,803 B`.
6. **`cert_p3_fn1_ctx_sound`** (`ROLE_HEAD`, `p3FnOps_1` `ip = 60..90`):
   error-free execution forces `f6` to equal the exact 4×7B zero-padded `SHA256(serializeOutputsVm tx.outputs)`
   transaction-output context commitment.
7. **`cert_p3_fn1_z1024_nondeg_sound`** (`ROLE_HEAD`, `p3FnOps_1` `ip = 228..266`):
   error-free execution forces `zeta^1024 ≠ (1, 0, 0)` AND `zeta^1024 ≠ (-1, 0, 0)`.
8. **`cert_p3_fn1_terminal_air_sound`** (`ROLE_HEAD`, `p3FnOps_1` `ip = 547..556`):
   error-free execution forces the terminal Plonky3 STARK AIR-vs-Quotient identity
   `lhs.c0 = rhs.c0 ∧ lhs.c1 = rhs.c1 ∧ lhs.c2 = rhs.c2` (hence `lhs = rhs`).
9. **`cert_p3_fn2_fri_final_sound`** (`ROLE_QRY_STEP`, `p3FnOps_2` `ip = 450..467`):
   error-free execution forces all 3 coordinates of the FRI final-polynomial Horner evaluation
   to match `(sc0, sc1, sc2)`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.Plonky3D28Sound

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.HoareSound
open CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.Plonky3D28Bytes CashVM.Plonky3D28Spec CashVM.Plonky3D28Decode CashVM.Plonky3D28Cert

/-! ## Local Helpers -/

private theorem p3s_fn0_lt (ip : Nat) (h : ip < 326) : ip < p3FnOps_0.size := by
  rw [p3FnOps_0_size]; exact h

private theorem p3s_fn1_lt (ip : Nat) (h : ip < 562) : ip < p3FnOps_1.size := by
  rw [p3FnOps_1_size]; exact h

private theorem p3s_fn2_lt (ip : Nat) (h : ip < 500) : ip < p3FnOps_2.size := by
  rw [p3FnOps_2_size]; exact h

private theorem p3s_fn15_lt (ip : Nat) (h : ip < 61) : ip < p3FnOps_15.size := by
  rw [p3FnOps_15_size]; exact h

private theorem p3s_canon_fits {x : Int} (hx : FpCanon x) : FitsNum x :=
  fitsNum_of_nonneg_lt hx.1 (Int.lt_trans hx.2 (by unfold P pGoldilocks; decide : P < (256 ^ 8 : Int))) (by decide)

private theorem p3s_enc_32 : ByteArray.mk #[0x20] = encodeScriptNum (Int.ofNat 32) :=
  (encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem p3s_enc_139 : ByteArray.mk #[0x8b, 0x00] = encodeScriptNum (Int.ofNat 139) :=
  (encodeScriptNum_of_pos_bytes 139 [0x8b] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem p3s_enc_9803 : ByteArray.mk #[0x4b, 0x26] = encodeScriptNum (Int.ofNat 9803) :=
  (encodeScriptNum_of_pos_bytes 9803 [0x4b, 0x26] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem p3s_enc_P : ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum P :=
  (encodeScriptNum_of_pos_bytes 18446744069414584321 [0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem p3s_rem_app (l1 l2 : List ByteArray) (k : Nat) (x : ByteArray) (l2' : List ByteArray)
    (h : removeAt k l2 = some (x, l2')) : removeAt (l1.length + k) (l1 ++ l2) = some (x, l1 ++ l2') := by
  induction l1 with
  | nil => simpa using h
  | cons a t ih => simp only [List.length_cons, List.cons_append, Nat.succ_add, removeAt, ih]

private theorem p3s_modP_canon {x : Int} : FpCanon (x % P) :=
  ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide),
   Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩

/-! ## Section 1: Fiat-Shamir `FS_FP` (`fn[83]`) & `FS_POW28` (`fn[58]`) Reverse Soundness -/

/-- **Reverse Soundness of `fn[83]` (`FS_FP`):**
    If `p3FnOps_83` terminates without error under any `fuel`, the squeezed 64-bit word
    MUST be canonical (`< P`, i.e., `p3FsFpValid dig buf`). -/
theorem cert_p3_fn83_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (dig buf : ByteArray) (r : List ByteArray)
    (hbuf : buf.size = 0 ∨ (8 ≤ buf.size ∧ buf.size ≤ 10000))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := p3FnOps_83, ip := 0, codeSep := cs,
        stack := buf :: dig :: r, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    p3FsFpValid dig buf := by
  exact Classical.byContradiction fun hbad => by
    obtain ⟨stErr, hrun, herr⟩ := cert_p3_fn83_rejects_ge_P tx idx cfg hcfg fn htbl alt cs ctrl hact dig buf r hbuf hbad
    have h1 := (runsTo_sound_fwd hrun hok).1
    rw [runLoop_error_some fuel stErr .failedVerify herr, herr] at h1
    cases h1

/-- **Reverse Soundness of `fn[58]` (`FS_POW28`):**
    If `p3FnOps_58` terminates without error under any `fuel`, the rolled nonce MUST satisfy
    the 28-bit proof-of-work check `p3Pow28Valid dig nonce`. -/
theorem cert_p3_fn58_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (k : Nat) (dig nonce : ByteArray) (r r' : List ByteArray)
    (hkLt : k < 256 ^ 9) (hcatSz : dig.size + nonce.size ≤ 10000)
    (hrem : removeAt k (dig :: r) = some (nonce, dig :: r'))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := p3FnOps_58, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat k) :: dig :: r, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    p3Pow28Valid dig nonce := by
  exact Classical.byContradiction fun hbad => by
    obtain ⟨stErr, hrun, herr⟩ :=
      cert_p3_fn58_rejects_invalid tx idx cfg hcfg fn htbl alt cs ctrl hact k dig nonce r r' hkLt hcatSz hrem hbad
    have h1 := (runsTo_sound_fwd hrun hok).1
    rw [runLoop_error_some fuel stErr .failedVerify herr, herr] at h1
    cases h1

/-! ## Section 2: `MERKLE_CAP5_PATH` (`fn[15]`) Suffix Reverse Soundness -/

/-- **Reverse Soundness of `fn[15]` (`MERKLE_CAP5_PATH`, suffix `ip = 39..61`):**
    After the `k` paired climbs reach `(idxMid, nodeMid, pathMid)`, error-free execution of the
    final 2-level step + cap lookup in `p3FnOps_15` forces:
    1. Exact path exhaustion (`(p3Merkle2Step idxMid nodeMid pathMid).2.2 = ByteArray.empty`),
    2. Valid cap index bounds (`capOff + (rf.1 - 32) * 32 + 32 ≤ capBytes.size`), and
    3. Exact Merkle cap-5 root match:
       `rf.2.1 = (capBytes.extract (capOff + (rf.1 - 32) * 32) capBytes.size).extract 0 32`! -/
theorem cert_p3_fn15_cap_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (idxMid : Nat) (nodeMid pathMid proofsRem leavesRem capBytes : ByteArray)
    (capOff qIdx : Nat) (r : List ByteArray)
    (hIdxLt : idxMid < 256 ^ 9) (hnSz : nodeMid.size = 32) (hpSz : 64 ≤ pathMid.size)
    (hCapOff : capOff < 256 ^ 8)
    (hCapGe : 32 ≤ (p3Merkle2Step idxMid nodeMid pathMid).1)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := p3FnOps_15, ip := 39, codeSep := cs,
        stack := encodeScriptNum 0 :: pathMid :: nodeMid :: encodeScriptNum (Int.ofNat idxMid) ::
          proofsRem :: leavesRem :: encodeScriptNum (Int.ofNat capOff) :: capBytes ::
          encodeScriptNum (Int.ofNat qIdx) :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    let rf := p3Merkle2Step idxMid nodeMid pathMid
    rf.2.2 = ByteArray.empty ∧
    capOff + (rf.1 - 32) * 32 + 32 ≤ capBytes.size ∧
    rf.2.1 = (capBytes.extract (capOff + (rf.1 - 32) * 32) capBytes.size).extract 0 32 := by
  let rf := p3Merkle2Step idxMid nodeMid pathMid
  have hrf1Le : rf.1 ≤ idxMid := by
    dsimp [rf, p3Merkle2Step]; omega
  have hfitIdxF : FitsNum (Int.ofNat rf.1) := fitsNum_small rf.1 (by omega)
  have hfitSub : FitsNum (Int.ofNat (rf.1 - 32)) := fitsNum_small (rf.1 - 32) (by omega)
  have hsub32 : Int.ofNat rf.1 - Int.ofNat 32 = Int.ofNat (rf.1 - 32) := by
    have hge : 32 ≤ rf.1 := hCapGe
    simp only [Int.ofNat_eq_natCast]; omega
  have hfitMul : FitsNum (Int.ofNat ((rf.1 - 32) * 32)) :=
    fitsNum_of_nat ((rf.1 - 32) * 32) (by
      have h1 : 256 ^ 9 * 32 < 256 ^ 100 := by decide
      omega)
  have hfitCapOff : FitsNum (Int.ofNat capOff) := fitsNum_small capOff (by omega)
  have hfitOff : FitsNum (Int.ofNat (capOff + (rf.1 - 32) * 32)) :=
    fitsNum_of_nat (capOff + (rf.1 - 32) * 32) (by
      have h1 : 256 ^ 8 + 256 ^ 9 * 32 < 256 ^ 100 := by decide
      omega)
  -- Prefix 39..42 (DROP, PUSH fn25, INVOKE fn25, PUSH 0)
  have hPre1 : RunsTo 45
      { ops := p3FnOps_15, ip := 39, codeSep := cs,
        stack := encodeScriptNum 0 :: pathMid :: nodeMid :: encodeScriptNum (Int.ofNat idxMid) ::
          proofsRem :: leavesRem :: encodeScriptNum (Int.ofNat capOff) :: capBytes ::
          encodeScriptNum (Int.ofNat qIdx) :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_15, ip := 43, codeSep := cs,
        stack := ByteArray.empty :: rf.2.2 :: rf.2.1 :: encodeScriptNum (Int.ofNat rf.1) ::
          proofsRem :: leavesRem :: encodeScriptNum (Int.ofNat capOff) :: capBytes ::
          encodeScriptNum (Int.ofNat qIdx) :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + (1 + (1 + 41 + (1 + 0))) = 45)
    apply rt_drop hact (p3s_fn15_lt _ (by decide)) (p3Fn15_op_c0 39 (by decide))
    apply rt_push (.direct 1) p3FnId_25 hcfg hact (p3s_fn15_lt _ (by decide)) (p3Fn15_op_c1 0 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_p3_fn25 hact (p3s_fn15_lt _ (by decide)) (p3Fn15_op_c1 1 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_25) decode_p3FnBody_25
      ⟨hcfg, rfl, rfl, rfl, idxMid, nodeMid, pathMid,
        proofsRem :: leavesRem :: encodeScriptNum (Int.ofNat capOff) :: capBytes :: encodeScriptNum (Int.ofNat qIdx) :: r,
        hIdxLt, hnSz, by omega, rfl, rfl⟩
    apply rt_push .op0 ByteArray.empty hcfg hact (p3s_fn15_lt _ (by decide)) (p3Fn15_op_c1 2 (by decide)) (by decide) (by decide)
    exact runsTo_refl _
  have hok43 := (runsTo_sound_fwd hPre1 hok).1
  -- ip = 43: OP_EQUALVERIFY forces rf.2.2 = ByteArray.empty
  rcases check_equalVerify_sound rfl hact (p3s_fn15_lt 43 (by decide))
    (by rw [p3Fn15_op_c1 3 (by decide)]; rfl) rfl hok43 with ⟨hpathEmpty, f44, _, hok44, _⟩
  -- Mid 44..54 (compute offset `capOff + (rf.1 - 32) * 32` on top of `capBytes`)
  have hMid : RunsTo 11
      { ops := p3FnOps_15, ip := 44, codeSep := cs,
        stack := rf.2.1 :: encodeScriptNum (Int.ofNat rf.1) ::
          proofsRem :: leavesRem :: encodeScriptNum (Int.ofNat capOff) :: capBytes ::
          encodeScriptNum (Int.ofNat qIdx) :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_15, ip := 55, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (capOff + (rf.1 - 32) * 32)) :: capBytes :: rf.2.1 ::
          proofsRem :: leavesRem :: encodeScriptNum (Int.ofNat qIdx) :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))) (by decide)
    apply rt_smallInt 5 hact (p3s_fn15_lt _ (by decide)) (p3Fn15_op_c1 4 (by decide))
    apply rt_roll hcfg hact (p3s_fn15_lt _ (by decide)) (p3Fn15_op_c1 5 (by decide)) (fitsNum_small 5 (by decide)) (item := capBytes) rfl
    apply rt_rot hact (p3s_fn15_lt _ (by decide)) (p3Fn15_op_c1 6 (by decide))
    apply rt_smallInt 5 hact (p3s_fn15_lt _ (by decide)) (p3Fn15_op_c1 7 (by decide))
    apply rt_roll hcfg hact (p3s_fn15_lt _ (by decide)) (p3Fn15_op_c1 8 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum (Int.ofNat capOff)) rfl
    apply rt_swap hact (p3s_fn15_lt _ (by decide)) (p3Fn15_op_c1 9 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (p3s_fn15_lt _ (by decide)) (p3Fn15_op_c1 10 (by decide)) (by decide) (by decide)
    rw [p3s_enc_32]
    apply rt_sub hcfg hact (p3s_fn15_lt _ (by decide)) (p3Fn15_op_c1 11 (by decide)) hfitIdxF (fitsNum_small 32 (by decide))
      (by rw [hsub32]; exact hfitSub)
    rw [hsub32]
    apply rt_push (.direct 1) _ hcfg hact (p3s_fn15_lt _ (by decide)) (p3Fn15_op_c1 12 (by decide)) (by decide) (by decide)
    rw [p3s_enc_32]
    apply rt_mul hcfg hact (p3s_fn15_lt _ (by decide)) (p3Fn15_op_c1 13 (by decide)) hfitSub (fitsNum_small 32 (by decide))
      (by change FitsNum (Int.ofNat ((rf.1 - 32) * 32)); exact hfitMul)
    rw [show Int.ofNat (rf.1 - 32) * Int.ofNat 32 = Int.ofNat ((rf.1 - 32) * 32) from rfl]
    apply rt_add hcfg hact (p3s_fn15_lt _ (by decide)) (p3Fn15_op_c1 14 (by decide)) hfitCapOff hfitMul
      (by change FitsNum (Int.ofNat (capOff + (rf.1 - 32) * 32)); exact hfitOff)
    rw [show Int.ofNat capOff + Int.ofNat ((rf.1 - 32) * 32) = Int.ofNat (capOff + (rf.1 - 32) * 32) from rfl]
    exact runsTo_refl _
  have hok55 := (runsTo_sound_fwd hMid hok44).1
  -- ip = 55: OP_SPLIT at capOff + (rf.1 - 32) * 32
  rcases check_split_nat_sound hcfg hfitOff rfl hact (p3s_fn15_lt 55 (by decide))
    (by rw [p3Fn15_op_c1 15 (by decide)]; rfl) rfl hok55 with ⟨hOffLe, f56, _, hok56, _⟩
  -- ip = 56..57 (NIP, PUSH 32)
  have h56 : RunsTo 2
      { ops := p3FnOps_15, ip := 56, codeSep := cs,
        stack := capBytes.extract (capOff + (rf.1 - 32) * 32) capBytes.size ::
          capBytes.extract 0 (capOff + (rf.1 - 32) * 32) :: rf.2.1 ::
          proofsRem :: leavesRem :: encodeScriptNum (Int.ofNat qIdx) :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_15, ip := 58, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 32) ::
          capBytes.extract (capOff + (rf.1 - 32) * 32) capBytes.size :: rf.2.1 ::
          proofsRem :: leavesRem :: encodeScriptNum (Int.ofNat qIdx) :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + (1 + 0) = 2)
    apply rt_nip hact (p3s_fn15_lt _ (by decide)) (p3Fn15_op_c1 16 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (p3s_fn15_lt _ (by decide)) (p3Fn15_op_c1 17 (by decide)) (by decide) (by decide)
    rw [p3s_enc_32]
    exact runsTo_refl _
  have hok58 := (runsTo_sound_fwd h56 hok56).1
  -- ip = 58: OP_SPLIT at 32
  rcases check_split_nat_sound hcfg (fitsNum_small 32 (by decide)) rfl hact (p3s_fn15_lt 58 (by decide))
    (by rw [p3Fn15_op_c1 18 (by decide)]; rfl) rfl hok58 with ⟨hRem32, f59, _, hok59, _⟩
  have hCapBnd : capOff + (rf.1 - 32) * 32 + 32 ≤ capBytes.size := by
    rw [ba_size_extract capBytes (capOff + (rf.1 - 32) * 32) capBytes.size hOffLe] at hRem32
    omega
  -- ip = 59: DROP
  have h59 : RunsTo 1
      { ops := p3FnOps_15, ip := 59, codeSep := cs,
        stack := (capBytes.extract (capOff + (rf.1 - 32) * 32) capBytes.size).extract 32
                   (capBytes.extract (capOff + (rf.1 - 32) * 32) capBytes.size).size ::
                 (capBytes.extract (capOff + (rf.1 - 32) * 32) capBytes.size).extract 0 32 ::
                 rf.2.1 :: proofsRem :: leavesRem :: encodeScriptNum (Int.ofNat qIdx) :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_15, ip := 60, codeSep := cs,
        stack := (capBytes.extract (capOff + (rf.1 - 32) * 32) capBytes.size).extract 0 32 ::
                 rf.2.1 :: proofsRem :: leavesRem :: encodeScriptNum (Int.ofNat qIdx) :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + 0 = 1)
    apply rt_drop hact (p3s_fn15_lt _ (by decide)) (p3Fn15_op_c1 19 (by decide))
    exact runsTo_refl _
  have hok60 := (runsTo_sound_fwd h59 hok59).1
  -- ip = 60: OP_EQUALVERIFY forces rf.2.1 = capEntry
  rcases check_equalVerify_sound rfl hact (p3s_fn15_lt 60 (by decide))
    (by rw [p3Fn15_op_c1 20 (by decide)]; rfl) rfl hok60 with ⟨hCapEq, _, _, _, _⟩
  exact ⟨hpathEmpty, hCapBnd, hCapEq⟩

/-! ## Section 3: `ROLE_CODE` (`fn[0]`) `aux24` Cross-Input Binding Soundness -/

/-- **Reverse Soundness of `fn[0]` (`ROLE_CODE`, `ip = 317..320`):**
    Error-free execution of the `aux24` verification check in Input 1 `ROLE_CODE` forces
    exact equality `computedAux24 = aux24` between the computed AIR-part-0 × M4 encoding and
    the cross-input `aux24` commitment witnessed on Input 1. -/
theorem cert_p3_fn0_aux24_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (computedAux24 aux24 codeBlob : ByteArray) (alpha : P3EF3) (mid : List ByteArray)
    (hmid : mid.length = 135)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := p3FnOps_0, ip := 317, codeSep := cs,
        stack := computedAux24 :: (mid ++ pushP3EF3 alpha [aux24, codeBlob]),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    computedAux24 = aux24 := by
  have hrm139 : removeAt 139 (computedAux24 :: (mid ++ pushP3EF3 alpha [aux24, codeBlob])) =
      some (aux24, computedAux24 :: (mid ++ pushP3EF3 alpha [codeBlob])) := by
    rw [show (139 : Nat) = (computedAux24 :: mid).length + 3 from by simp only [List.length_cons, hmid]]
    exact p3s_rem_app (computedAux24 :: mid) _ 3 _ _ rfl
  have hPre : RunsTo 2
      { ops := p3FnOps_0, ip := 317, codeSep := cs,
        stack := computedAux24 :: (mid ++ pushP3EF3 alpha [aux24, codeBlob]),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_0, ip := 319, codeSep := cs,
        stack := aux24 :: computedAux24 :: (mid ++ pushP3EF3 alpha [codeBlob]),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + (1 + 0) = 2)
    apply rt_push (.direct 2) (ByteArray.mk #[0x8b, 0x00]) hcfg hact (p3s_fn0_lt _ (by decide)) (p3Fn0_op_c14 36 (by decide)) (by decide) (by decide)
    rw [p3s_enc_139]
    apply rt_roll hcfg hact (p3s_fn0_lt _ (by decide)) (p3Fn0_op_c14 37 (by decide)) (fitsNum_small 139 (by decide)) hrm139
    exact runsTo_refl _
  have hok319 := (runsTo_sound_fwd hPre hok).1
  exact (check_equalVerify_sound rfl hact (p3s_fn0_lt 319 (by decide))
    (by rw [p3Fn0_op_c14 38 (by decide)]; rfl) rfl hok319).1

/-! ## Section 4: `ROLE_HEAD` (`fn[1]`) Critical On-Chain Checks Reverse Soundness -/

/-- **Reverse Soundness of `fn[1]` (`ROLE_HEAD` header, `ip = 0..6`):**
    Error-free execution of Input 0 `ROLE_HEAD` forces stack arity `= 1` (`sk = [h]`) and
    exact HEAD witness size `h.size = 9803`. -/
theorem cert_p3_fn1_header_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (sk : List ByteArray) (hLenFit : FitsNum (Int.ofNat sk.length))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := p3FnOps_1, ip := 0, codeSep := cs,
        stack := sk, altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    ∃ h : ByteArray, sk = [h] ∧ h.size = 9803 := by
  have h01 : RunsTo 2
      { ops := p3FnOps_1, ip := 0, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 2, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 1) :: encodeScriptNum (Int.ofNat sk.length) :: sk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + (1 + 0) = 2)
    apply rt_depth hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c0 0 (by decide))
    apply rt_smallInt 1 hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c0 1 (by decide))
    exact runsTo_refl _
  have hok2 := (runsTo_sound_fwd h01 hok).1
  rcases check_numEqualVerify_encode_sound hcfg hLenFit (fitsNum_small 1 (by decide)) rfl hact
    (p3s_fn1_lt 2 (by decide)) (by rw [p3Fn1_op_c0 2 (by decide)]; rfl) rfl hok2 with ⟨hSkLen, f3, _, hok3, _⟩
  have hSkLenNat : sk.length = 1 := Int.ofNat.inj hSkLen
  cases sk with
  | nil => simp at hSkLenNat
  | cons h tl =>
    cases tl with
    | cons _ _ => simp at hSkLenNat
    | nil =>
      have h34 : RunsTo 2
          { ops := p3FnOps_1, ip := 3, codeSep := cs, stack := [h], altStack := alt,
            controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := p3FnOps_1, ip := 5, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat 9803) :: encodeScriptNum (Int.ofNat h.size) :: [h],
            altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (by decide : 1 + (1 + 0) = 2)
        apply rt_size hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c0 3 (by decide))
        apply rt_push (.direct 2) (ByteArray.mk #[0x4b, 0x26]) hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c0 4 (by decide)) (by decide) (by decide)
        rw [p3s_enc_9803]
        exact runsTo_refl _
      have hok5 := (runsTo_sound_fwd h34 hok3).1
      rcases check_numEqualVerify_sound rfl hact (p3s_fn1_lt 5 (by decide))
        (by rw [p3Fn1_op_c0 5 (by decide)]; rfl) rfl hok5 with ⟨⟨av, bv, hav, hbv, heqv⟩, _⟩
      rw [decodeNum_okCfg_encode hcfg (fitsNum_small 9803 (by decide))] at hbv
      cases hbv
      unfold decodeNum at hav
      split at hav
      · cases hav
      · split at hav
        · cases hav
        · rw [decode_encode_id] at hav
          cases hav
          exact ⟨h, rfl, Int.ofNat.inj heqv⟩

/-- **Reverse Soundness of `fn[1]` (`ROLE_HEAD` `CTX` transaction-output binding, `ip = 60..90`):**
    After the transaction-output serialization loop produces `serializeOutputsVm tx.outputs`,
    error-free execution forces `f6` to equal the exact 4×7B zero-padded `SHA-256` digest
    of `serializeOutputsVm tx.outputs`! -/
theorem cert_p3_fn1_ctx_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (f6 : ByteArray) (split10 : List ByteArray)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := p3FnOps_1, ip := 60, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat tx.outputs.size) :: encodeScriptNum (Int.ofNat tx.outputs.size) ::
                 serializeOutputsVm tx.outputs :: f6 :: split10,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    let dig := Sha256.sha256 (serializeOutputsVm tx.outputs)
    let r0 := dig.extract 7 dig.size
    let r1 := r0.extract 7 r0.size
    let r2 := r1.extract 7 r1.size
    f6 = (dig.extract 0 7 ++ zeroByte) ++
      ((r0.extract 0 7 ++ zeroByte) ++ ((r1.extract 0 7 ++ zeroByte) ++ (r2.extract 0 7 ++ zeroByte))) := by
  let dig := Sha256.sha256 (serializeOutputsVm tx.outputs)
  have hdigSz : dig.size = 32 := sha256_size _
  let r0 := dig.extract 7 dig.size
  let r1 := r0.extract 7 r0.size
  let r2 := r1.extract 7 r1.size
  have hr0Sz : r0.size = 25 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hr1Sz : r1.size = 18 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hr2Sz : r2.size = 11 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs0Sz : (dig.extract 0 7).size = 7 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hs1Sz : (r0.extract 0 7).size = 7 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hs2Sz : (r1.extract 0 7).size = 7 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hs3Sz : (r2.extract 0 7).size = 7 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hsz_add : ∀ x y : ByteArray, (x ++ y).size = x.size + y.size := fun x y => by
    change (x ++ y).data.size = x.data.size + y.data.size; rw [ba_data_append, Array.size_append]
  have hPre : RunsTo 29
      { ops := p3FnOps_1, ip := 60, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat tx.outputs.size) :: encodeScriptNum (Int.ofNat tx.outputs.size) ::
                 serializeOutputsVm tx.outputs :: f6 :: split10,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 89, codeSep := cs,
        stack := ((dig.extract 0 7 ++ zeroByte) ++
                  ((r0.extract 0 7 ++ zeroByte) ++ ((r1.extract 0 7 ++ zeroByte) ++ (r2.extract 0 7 ++ zeroByte)))) ::
                 f6 :: split10,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))))))) (by decide)
    apply rt_drop hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c1 20 (by decide))
    apply rt_drop hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c1 21 (by decide))
    apply rt_sha256 hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c1 22 (by decide))
    apply rt_smallInt 7 hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c1 23 (by decide))
    apply rt_split hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c1 24 (by decide)) (fitsNum_small 7 (by decide)) (by change 7 ≤ dig.size; omega)
    apply rt_smallInt 7 hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c1 25 (by decide))
    apply rt_split hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c1 26 (by decide)) (fitsNum_small 7 (by decide)) (by change 7 ≤ r0.size; omega)
    apply rt_smallInt 7 hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c1 27 (by decide))
    apply rt_split hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c1 28 (by decide)) (fitsNum_small 7 (by decide)) (by change 7 ≤ r1.size; omega)
    apply rt_smallInt 7 hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c1 29 (by decide))
    apply rt_split hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c1 30 (by decide)) (fitsNum_small 7 (by decide)) (by change 7 ≤ r2.size; omega)
    apply rt_drop hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c1 31 (by decide))
    apply rt_push (.direct 1) zeroByte hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c1 32 (by decide)) (by decide) (by decide)
    apply rt_cat hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c1 33 (by decide)) (by change (r2.extract 0 7 ++ zeroByte).size ≤ 10000; rw [hsz_add]; have : zeroByte.size = 1 := rfl; omega)
    apply rt_swap hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c1 34 (by decide))
    apply rt_push (.direct 1) zeroByte hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c1 35 (by decide)) (by decide) (by decide)
    apply rt_cat hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c1 36 (by decide)) (by change (r1.extract 0 7 ++ zeroByte).size ≤ 10000; rw [hsz_add]; have : zeroByte.size = 1 := rfl; omega)
    apply rt_swap hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c1 37 (by decide))
    apply rt_cat hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c1 38 (by decide)) (by change ((r1.extract 0 7 ++ zeroByte) ++ (r2.extract 0 7 ++ zeroByte)).size ≤ 10000; simp only [hsz_add]; have : zeroByte.size = 1 := rfl; omega)
    apply rt_swap hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c1 39 (by decide))
    apply rt_push (.direct 1) zeroByte hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c2 0 (by decide)) (by decide) (by decide)
    apply rt_cat hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c2 1 (by decide)) (by change (r0.extract 0 7 ++ zeroByte).size ≤ 10000; rw [hsz_add]; have : zeroByte.size = 1 := rfl; omega)
    apply rt_swap hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c2 2 (by decide))
    apply rt_cat hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c2 3 (by decide)) (by change ((r0.extract 0 7 ++ zeroByte) ++ ((r1.extract 0 7 ++ zeroByte) ++ (r2.extract 0 7 ++ zeroByte))).size ≤ 10000; simp only [hsz_add]; have : zeroByte.size = 1 := rfl; omega)
    apply rt_swap hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c2 4 (by decide))
    apply rt_push (.direct 1) zeroByte hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c2 5 (by decide)) (by decide) (by decide)
    apply rt_cat hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c2 6 (by decide)) (by change (dig.extract 0 7 ++ zeroByte).size ≤ 10000; rw [hsz_add]; have : zeroByte.size = 1 := rfl; omega)
    apply rt_swap hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c2 7 (by decide))
    apply rt_cat hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c2 8 (by decide))
      (by change ((dig.extract 0 7 ++ zeroByte) ++ ((r0.extract 0 7 ++ zeroByte) ++ ((r1.extract 0 7 ++ zeroByte) ++ (r2.extract 0 7 ++ zeroByte)))).size ≤ 10000
          simp only [hsz_add]; have : zeroByte.size = 1 := rfl; omega)
    exact runsTo_refl _
  have hok89 := (runsTo_sound_fwd hPre hok).1
  exact (check_equalVerify_sound rfl hact (p3s_fn1_lt 89 (by decide))
    (by rw [p3Fn1_op_c2 9 (by decide)]; rfl) rfl hok89).1

/-- **Reverse Soundness of `fn[1]` (`ROLE_HEAD` `z1024 ≠ ±1` non-degeneracy checks, `ip = 230..246`):**
    Error-free execution forces BOTH `z1024 ≠ (1, 0, 0)` (i.e. `fpSub z1024.c0 1 ≠ 0 ∨ z1024.c1 ≠ 0 ∨ z1024.c2 ≠ 0`)
    AND `z1024 ≠ (-1, 0, 0)` (i.e. `(z1024.c0 + 1) % P ≠ 0 ∨ z1024.c1 ≠ 0 ∨ z1024.c2 ≠ 0`). -/
theorem cert_p3_fn1_z1024_nondeg_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (z1024 : P3EF3) (rest : List ByteArray) (hz1024C : z1024.canonical)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := p3FnOps_1, ip := 230, codeSep := cs,
        stack := encodeScriptNum (fpSub z1024.c0 1) :: encodeScriptNum z1024.c2 :: encodeScriptNum z1024.c1 ::
                 encodeScriptNum (fpSub z1024.c0 1) :: pushP3EF3 z1024 rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    (fpSub z1024.c0 1 ≠ 0 ∨ z1024.c1 ≠ 0 ∨ z1024.c2 ≠ 0) ∧
    ((z1024.c0 + 1) % P ≠ 0 ∨ z1024.c1 ≠ 0 ∨ z1024.c2 ≠ 0) := by
  have hPpos : (0 : Int) < P := by unfold P pGoldilocks; decide
  have hz1024m1C : FpCanon (fpSub z1024.c0 1) :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hPpos⟩
  have hz1024p1C : FpCanon ((z1024.c0 + 1) % P) :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hPpos⟩
  have hEncBool : ∀ b : Bool, encodeBool b = encodeScriptNum (if b then 1 else 0) := fun b => by
    cases b
    · rfl
    · exact (encodeScriptNum_of_pos_bytes 1 [1] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have hFitsBool : ∀ b : Bool, FitsNum (if b then 1 else 0) := fun b => by
    cases b
    · simpa using fitsNum_small 0 (by decide)
    · simpa using fitsNum_small 1 (by decide)
  -- ip = 230..234: PICK 2, BOOLOR, OVER, BOOLOR
  have hPre1 : RunsTo 5
      { ops := p3FnOps_1, ip := 230, codeSep := cs,
        stack := encodeScriptNum (fpSub z1024.c0 1) :: encodeScriptNum z1024.c2 :: encodeScriptNum z1024.c1 ::
                 encodeScriptNum (fpSub z1024.c0 1) :: pushP3EF3 z1024 rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 235, codeSep := cs,
        stack := encodeBool (((if (fpSub z1024.c0 1 != 0 || z1024.c1 != 0) then (1 : Int) else 0) != 0) || (z1024.c2 != 0)) ::
                 encodeScriptNum z1024.c2 :: encodeScriptNum z1024.c1 ::
                 encodeScriptNum (fpSub z1024.c0 1) :: pushP3EF3 z1024 rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + 0)))) = 5)
    apply rt_smallInt 2 hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c5 30 (by decide))
    apply rt_pick hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c5 31 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_boolOr hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c5 32 (by decide)) (p3s_canon_fits hz1024m1C) (p3s_canon_fits hz1024C.2.1)
    rw [hEncBool]
    apply rt_over hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c5 33 (by decide))
    apply rt_boolOr hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c5 34 (by decide)) (hFitsBool _) (p3s_canon_fits hz1024C.2.2)
    exact runsTo_refl _
  have hok235 := (runsTo_sound_fwd hPre1 hok).1
  -- ip = 235: OP_VERIFY forces z1024 ≠ (1, 0, 0)
  rcases check_verify_sound rfl hact (p3s_fn1_lt 235 (by decide))
    (by rw [p3Fn1_op_c5 35 (by decide)]; rfl) rfl hok235 with ⟨hne1B, f236, _, hok236, _⟩
  -- ip = 236..244: PUSH 5, INVOKE fn64 (add 1 mod P), PICK 5, BOOLOR, PICK 4, BOOLOR
  have hPre2 : RunsTo 14
      { ops := p3FnOps_1, ip := 236, codeSep := cs,
        stack := encodeScriptNum z1024.c2 :: encodeScriptNum z1024.c1 ::
                 encodeScriptNum (fpSub z1024.c0 1) :: pushP3EF3 z1024 rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 245, codeSep := cs,
        stack := encodeBool (((if (((z1024.c0 + 1) % P != 0) || (z1024.c1 != 0)) then (1 : Int) else 0) != 0) || (z1024.c2 != 0)) ::
                 encodeScriptNum z1024.c2 :: encodeScriptNum z1024.c1 ::
                 encodeScriptNum (fpSub z1024.c0 1) :: pushP3EF3 z1024 rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 5 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))) (by decide)
    apply rt_smallInt 5 hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c5 36 (by decide))
    apply rt_push (.direct 1) p3FnId_64 hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c5 37 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_p3_fn64 hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c5 38 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_64) decode_p3FnBody_64
      ⟨hcfg, rfl, rfl, rfl, 5, z1024.c0,
       encodeScriptNum z1024.c2 :: encodeScriptNum z1024.c1 :: encodeScriptNum (fpSub z1024.c0 1) :: pushP3EF3 z1024 rest,
       by decide, rfl, p3s_canon_fits hz1024C.1,
       fitsNum_of_nonneg_lt (by have := hz1024C.1.1; omega)
         (by have := hz1024C.1.2; have hP : P + 1 < (256 ^ 9 : Int) := by unfold P pGoldilocks; decide
             omega : z1024.c0 + 1 < (256 ^ 9 : Int)) (by decide),
       by have := hz1024C.1.1; omega, rfl, rfl⟩
    apply rt_smallInt 5 hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c5 39 (by decide))
    apply rt_pick hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c6 0 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_boolOr hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c6 1 (by decide)) (p3s_canon_fits hz1024p1C) (p3s_canon_fits hz1024C.2.1)
    rw [hEncBool]
    apply rt_smallInt 4 hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c6 2 (by decide))
    apply rt_pick hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c6 3 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_boolOr hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c6 4 (by decide)) (hFitsBool _) (p3s_canon_fits hz1024C.2.2)
    exact runsTo_refl _
  have hok245 := (runsTo_sound_fwd hPre2 hok236).1
  -- ip = 245: OP_VERIFY forces z1024 ≠ (-1, 0, 0)
  rcases check_verify_sound rfl hact (p3s_fn1_lt 245 (by decide))
    (by rw [p3Fn1_op_c6 5 (by decide)]; rfl) rfl hok245 with ⟨hnem1B, _, _, _, _⟩
  have hExtract : ∀ (x y z : Int),
      toBool (encodeBool (((if (x != 0 || y != 0) then (1 : Int) else 0) != 0) || (z != 0))) = true →
      x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
    intro x y z h
    have htb : ∀ b : Bool, toBool (encodeBool b) = b := fun b => by cases b <;> decide
    rw [htb] at h
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · by_cases hz : z = 0
        · simp [hx, hy, hz] at h
        · exact Or.inr (Or.inr hz)
      · exact Or.inr (Or.inl hy)
    · exact Or.inl hx
  exact ⟨hExtract _ _ _ hne1B, hExtract _ _ _ hnem1B⟩

/-- **Reverse Soundness of `fn[1]` (`ROLE_HEAD` terminal Plonky3 STARK AIR-vs-Quotient identity, `ip = 547..556`):**
    Error-free execution of the 3 final `OP_NUMEQUALVERIFY` checks in Input 0 `ROLE_HEAD` forces
    `lhs.c0 = rhs.c0 ∧ lhs.c1 = rhs.c1 ∧ lhs.c2 = rhs.c2`, i.e., `lhs = rhs` in `F_{p^3}`! -/
theorem cert_p3_fn1_terminal_air_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (lhs rhs : P3EF3) (rem : List ByteArray)
    (hlhsC : lhs.canonical) (hrhsC : rhs.canonical)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := p3FnOps_1, ip := 547, codeSep := cs,
        stack := encodeScriptNum lhs.c2 :: encodeScriptNum lhs.c1 :: encodeScriptNum lhs.c0 ::
                 encodeScriptNum rhs.c2 :: encodeScriptNum rhs.c1 :: encodeScriptNum rhs.c0 :: rem,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    lhs = rhs := by
  have h1 : RunsTo 3
      { ops := p3FnOps_1, ip := 547, codeSep := cs,
        stack := encodeScriptNum lhs.c2 :: encodeScriptNum lhs.c1 :: encodeScriptNum lhs.c0 ::
                 encodeScriptNum rhs.c2 :: encodeScriptNum rhs.c1 :: encodeScriptNum rhs.c0 :: rem,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 550, codeSep := cs,
        stack := encodeScriptNum rhs.c0 :: encodeScriptNum lhs.c0 ::
                 encodeScriptNum lhs.c2 :: encodeScriptNum lhs.c1 ::
                 encodeScriptNum rhs.c2 :: encodeScriptNum rhs.c1 :: rem,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + (1 + (1 + 0)) = 3)
    apply rt_rot hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c14 12 (by decide))
    apply rt_smallInt 5 hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c14 13 (by decide))
    apply rt_roll hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c14 14 (by decide)) (fitsNum_small 5 (by decide)) rfl
    exact runsTo_refl _
  have hok550 := (runsTo_sound_fwd h1 hok).1
  rcases check_numEqualVerify_encode_sound hcfg (p3s_canon_fits hlhsC.1) (p3s_canon_fits hrhsC.1) rfl hact
    (p3s_fn1_lt 550 (by decide)) (by rw [p3Fn1_op_c14 15 (by decide)]; rfl) rfl hok550 with ⟨hc0, f551, _, hok551, _⟩
  have h2 : RunsTo 3
      { ops := p3FnOps_1, ip := 551, codeSep := cs,
        stack := encodeScriptNum lhs.c2 :: encodeScriptNum lhs.c1 ::
                 encodeScriptNum rhs.c2 :: encodeScriptNum rhs.c1 :: rem,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_1, ip := 554, codeSep := cs,
        stack := encodeScriptNum rhs.c1 :: encodeScriptNum lhs.c1 ::
                 encodeScriptNum lhs.c2 :: encodeScriptNum rhs.c2 :: rem,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + (1 + (1 + 0)) = 3)
    apply rt_swap hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c14 16 (by decide))
    apply rt_smallInt 3 hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c14 17 (by decide))
    apply rt_roll hcfg hact (p3s_fn1_lt _ (by decide)) (p3Fn1_op_c14 18 (by decide)) (fitsNum_small 3 (by decide)) rfl
    exact runsTo_refl _
  have hok554 := (runsTo_sound_fwd h2 hok551).1
  rcases check_numEqualVerify_encode_sound hcfg (p3s_canon_fits hlhsC.2.1) (p3s_canon_fits hrhsC.2.1) rfl hact
    (p3s_fn1_lt 554 (by decide)) (by rw [p3Fn1_op_c14 19 (by decide)]; rfl) rfl hok554 with ⟨hc1, f555, _, hok555, _⟩
  rcases check_numEqualVerify_encode_sound hcfg (p3s_canon_fits hrhsC.2.2) (p3s_canon_fits hlhsC.2.2) rfl hact
    (p3s_fn1_lt 555 (by decide)) (by rw [p3Fn1_op_c14 20 (by decide)]; rfl) rfl hok555 with ⟨hc2, _, _, _, _⟩
  cases lhs; cases rhs
  dsimp only at hc0 hc1 hc2
  rw [hc0, hc1, hc2]

/-! ## Section 5: `ROLE_QRY_STEP` (`fn[2]`) FRI Final-Polynomial Identity Soundness -/

/-- **Reverse Soundness of `fn[2]` (`ROLE_QRY_STEP` FRI final-polynomial identity, `ip = 450..467`):**
    Error-free execution of the 3 `OP_NUMEQUALVERIFY` checks in `p3FnOps_2` forces all 3 EF3
    coordinates of the Horner-evaluated final polynomial `(e0_3, e1_3, e2_3)` to equal the
    folded FRI query evaluation `(sc0, sc1, sc2)` modulo `P`! -/
theorem cert_p3_fn2_fri_final_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (p16_32 e0_3 e1_3 e2_3 sc0 sc1 sc2 : Int) (rest : List ByteArray)
    (he03C : FpCanon e0_3) (he13C : FpCanon e1_3) (he23C : FpCanon e2_3)
    (hsc0C : FpCanon sc0) (hsc1C : FpCanon sc1) (hsc2C : FpCanon sc2)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := p3FnOps_2, ip := 450, codeSep := cs,
        stack := encodeScriptNum p16_32 ::
                 encodeScriptNum e2_3 :: encodeScriptNum e1_3 :: encodeScriptNum e0_3 ::
                 encodeScriptNum sc2 :: encodeScriptNum sc1 :: encodeScriptNum sc0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    e0_3 = sc0 ∧ e1_3 = sc1 ∧ e2_3 = sc2 := by
  have h1 : RunsTo 6
      { ops := p3FnOps_2, ip := 450, codeSep := cs,
        stack := encodeScriptNum p16_32 ::
                 encodeScriptNum e2_3 :: encodeScriptNum e1_3 :: encodeScriptNum e0_3 ::
                 encodeScriptNum sc2 :: encodeScriptNum sc1 :: encodeScriptNum sc0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_2, ip := 456, codeSep := cs,
        stack := encodeScriptNum sc0 :: encodeScriptNum (e0_3 % P) ::
                 encodeScriptNum e2_3 :: encodeScriptNum e1_3 ::
                 encodeScriptNum sc2 :: encodeScriptNum sc1 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + 0))))) = 6)
    apply rt_drop hact (p3s_fn2_lt _ (by decide)) (p3Fn2_op_c11 10 (by decide))
    apply rt_rot hact (p3s_fn2_lt _ (by decide)) (p3Fn2_op_c11 11 (by decide))
    apply rt_push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]) hcfg hact (p3s_fn2_lt _ (by decide)) (p3Fn2_op_c11 12 (by decide)) (by decide) (by decide)
    rw [p3s_enc_P]
    apply rt_modP hcfg hact (p3s_fn2_lt _ (by decide)) (p3Fn2_op_c11 13 (by decide)) (p3s_canon_fits he03C) he03C.1
    apply rt_smallInt 5 hact (p3s_fn2_lt _ (by decide)) (p3Fn2_op_c11 14 (by decide))
    apply rt_roll hcfg hact (p3s_fn2_lt _ (by decide)) (p3Fn2_op_c11 15 (by decide)) (fitsNum_small 5 (by decide)) rfl
    exact runsTo_refl _
  have hok456 := (runsTo_sound_fwd h1 hok).1
  rcases check_numEqualVerify_encode_sound hcfg (p3s_canon_fits p3s_modP_canon) (p3s_canon_fits hsc0C) rfl hact
    (p3s_fn2_lt 456 (by decide)) (by rw [p3Fn2_op_c11 16 (by decide)]; rfl) rfl hok456 with ⟨hc0, f457, _, hok457, _⟩
  have h2 : RunsTo 5
      { ops := p3FnOps_2, ip := 457, codeSep := cs,
        stack := encodeScriptNum e2_3 :: encodeScriptNum e1_3 ::
                 encodeScriptNum sc2 :: encodeScriptNum sc1 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_2, ip := 462, codeSep := cs,
        stack := encodeScriptNum sc1 :: encodeScriptNum (e1_3 % P) ::
                 encodeScriptNum e2_3 :: encodeScriptNum sc2 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + 0)))) = 5)
    apply rt_swap hact (p3s_fn2_lt _ (by decide)) (p3Fn2_op_c11 17 (by decide))
    apply rt_push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]) hcfg hact (p3s_fn2_lt _ (by decide)) (p3Fn2_op_c11 18 (by decide)) (by decide) (by decide)
    rw [p3s_enc_P]
    apply rt_modP hcfg hact (p3s_fn2_lt _ (by decide)) (p3Fn2_op_c11 19 (by decide)) (p3s_canon_fits he13C) he13C.1
    apply rt_smallInt 3 hact (p3s_fn2_lt _ (by decide)) (p3Fn2_op_c11 20 (by decide))
    apply rt_roll hcfg hact (p3s_fn2_lt _ (by decide)) (p3Fn2_op_c11 21 (by decide)) (fitsNum_small 3 (by decide)) rfl
    exact runsTo_refl _
  have hok462 := (runsTo_sound_fwd h2 hok457).1
  rcases check_numEqualVerify_encode_sound hcfg (p3s_canon_fits p3s_modP_canon) (p3s_canon_fits hsc1C) rfl hact
    (p3s_fn2_lt 462 (by decide)) (by rw [p3Fn2_op_c11 22 (by decide)]; rfl) rfl hok462 with ⟨hc1, f463, _, hok463, _⟩
  have h3 : RunsTo 3
      { ops := p3FnOps_2, ip := 463, codeSep := cs,
        stack := encodeScriptNum e2_3 :: encodeScriptNum sc2 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_2, ip := 466, codeSep := cs,
        stack := encodeScriptNum sc2 :: encodeScriptNum (e2_3 % P) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + (1 + (1 + 0)) = 3)
    apply rt_push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]) hcfg hact (p3s_fn2_lt _ (by decide)) (p3Fn2_op_c11 23 (by decide)) (by decide) (by decide)
    rw [p3s_enc_P]
    apply rt_modP hcfg hact (p3s_fn2_lt _ (by decide)) (p3Fn2_op_c11 24 (by decide)) (p3s_canon_fits he23C) he23C.1
    apply rt_swap hact (p3s_fn2_lt _ (by decide)) (p3Fn2_op_c11 25 (by decide))
    exact runsTo_refl _
  have hok466 := (runsTo_sound_fwd h3 hok463).1
  rcases check_numEqualVerify_encode_sound hcfg (p3s_canon_fits p3s_modP_canon) (p3s_canon_fits hsc2C) rfl hact
    (p3s_fn2_lt 466 (by decide)) (by rw [p3Fn2_op_c11 26 (by decide)]; rfl) rfl hok466 with ⟨hc2, _, _, _, _⟩
  rw [Int.emod_eq_of_lt he03C.1 he03C.2] at hc0
  rw [Int.emod_eq_of_lt he13C.1 he13C.2] at hc1
  rw [Int.emod_eq_of_lt he23C.1 he23C.2] at hc2
  exact ⟨hc0, hc1, hc2⟩

end CashVM.Plonky3D28Sound
