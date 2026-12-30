import CashVM.WhirM2Blake3V2CertArith

/-!
# CashVM.WhirM2Blake3V2CertReaders

Direct zero-`sorry` separate-spec CashVM Hoare certifications for **14 cross-input reader,
role-dispatch, and transcript-wrapper `OP_DEFINE` functions** of shipped
`whir-m2-blake3-v2/code/blob1.hex`:

- `fn2`  (`0x96`, `ROLL5_5X`, 10 ops): moves top stack element down to depth 5
- `fn3`  (`0x97`, `READ_IN6_T1A_OUT`, 12 ops): extracts `in6[2..250)` (`248 B`, prefix `4c f8`) split at `24`
- `fn7`  (`0x9b`, `READ_IN2_AUX96`, 13 ops): extracts `in2[5433..5529)` (`96 B`, prefix `4c 60`)
- `fn10` (`0x9e`, `PICK_SLICE_288_288`, 7 ops): picks stack item `d` and extracts `[288..576)`
- `fn13` (`0xa1`, `SQZ_EF_PK24`, 4 ops): squeezes canonical `EF3` and encodes to 24 bytes
- `fn15` (`0xa3`, `SPLIT_MIN_ZEROPAD`, 7 ops): splits `min(total, cap)` active bytes with checked zero-tail
- `fn17` (`0xa5`, `SLICE_576_264`, 6 ops): extracts `blob[576..840)` (`264 B`)
- `fn19` (`0xa7`, `READ_FP_3072`, 10 ops): extracts 3,072-byte `OP_PUSHDATA2` final-poly chunk (`4d 00 0c`)
- `fn20` (`0xa8`, `READ_IN4_T0A_OUT`, 10 ops): extracts `in4[3..403)` (`400 B`, prefix `4d 90 01`)
- `fn21` (`0xa9`, `READ_IN3_GKR_AUX`, 10 ops): extracts `in3[3..1523)` (`1,520 B`, prefix `4d f0 05`)
- `fn23` (`0xab`, `UNP_ADDE`, 4 ops): canonical `UNP_EF` followed by `ADDE`
- `fn35` (`0xb7`, `PARSE_T1_QLIST`, 27 ops): parses `SHARED[1080..)` (`1 ≤ m1 ≤ 14`), verifies `56 B` zero-tail
- `fn37` (`0xb9`, `READ_HEAD_SHARED`, 13 ops): extracts `in0[8122..9273)` (`1,151 B` `SHARED`, prefix `4d 7f 04`)
- `fn40` (`0xbc`, `PARSE_T0_QLIST`, 29 ops): parses `SHARED[984..1080)` (`1 ≤ m0 ≤ 19`), verifies `76 B` zero-tail

Brings certified separate-spec coverage to **45 / 190 `OP_DEFINE` functions**.

**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**, **ZERO oracle placeholders**.
-/

namespace CashVM.WhirM2Blake3V2Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV3Cert
open CashVM.WhirM2Blake3V2Bytes CashVM.WhirM2Blake3V2Decode
open CashVM.WhirM2Blake3V2Spec

/-! ## Section 0: Byte Encoding Constants -/

theorem m2v2_enc_19 : ByteArray.mk #[0x13] = encodeScriptNum (Int.ofNat 19) :=
  (encodeScriptNum_of_pos_bytes 19 [0x13] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_enc_56 : ByteArray.mk #[0x38] = encodeScriptNum (Int.ofNat 56) :=
  (encodeScriptNum_of_pos_bytes 56 [0x38] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_enc_76 : ByteArray.mk #[0x4c] = encodeScriptNum (Int.ofNat 76) :=
  (encodeScriptNum_of_pos_bytes 76 [0x4c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_enc_96 : ByteArray.mk #[0x60] = encodeScriptNum (Int.ofNat 96) :=
  (encodeScriptNum_of_pos_bytes 96 [0x60] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_enc_248 : ByteArray.mk #[0xf8, 0x00] = encodeScriptNum (Int.ofNat 248) :=
  (encodeScriptNum_of_pos_bytes 248 [0xf8] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_enc_264 : ByteArray.mk #[0x08, 0x01] = encodeScriptNum (Int.ofNat 264) :=
  (encodeScriptNum_of_pos_bytes 264 [0x08, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_enc_288 : ByteArray.mk #[0x20, 0x01] = encodeScriptNum (Int.ofNat 288) :=
  (encodeScriptNum_of_pos_bytes 288 [0x20, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_enc_400 : ByteArray.mk #[0x90, 0x01] = encodeScriptNum (Int.ofNat 400) :=
  (encodeScriptNum_of_pos_bytes 400 [0x90, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_enc_576 : ByteArray.mk #[0x40, 0x02] = encodeScriptNum (Int.ofNat 576) :=
  (encodeScriptNum_of_pos_bytes 576 [0x40, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_enc_984 : ByteArray.mk #[0xd8, 0x03] = encodeScriptNum (Int.ofNat 984) :=
  (encodeScriptNum_of_pos_bytes 984 [0xd8, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_enc_1080 : ByteArray.mk #[0x38, 0x04] = encodeScriptNum (Int.ofNat 1080) :=
  (encodeScriptNum_of_pos_bytes 1080 [0x38, 0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_enc_1151 : ByteArray.mk #[0x7f, 0x04] = encodeScriptNum (Int.ofNat 1151) :=
  (encodeScriptNum_of_pos_bytes 1151 [0x7f, 0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_enc_1520 : ByteArray.mk #[0xf0, 0x05] = encodeScriptNum (Int.ofNat 1520) :=
  (encodeScriptNum_of_pos_bytes 1520 [0xf0, 0x05] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_enc_3072 : ByteArray.mk #[0x00, 0x0c] = encodeScriptNum (Int.ofNat 3072) :=
  (encodeScriptNum_of_pos_bytes 3072 [0x00, 0x0c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_enc_5431 : ByteArray.mk #[0x37, 0x15] = encodeScriptNum (Int.ofNat 5431) :=
  (encodeScriptNum_of_pos_bytes 5431 [0x37, 0x15] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_enc_8119 : ByteArray.mk #[0xb7, 0x1f] = encodeScriptNum (Int.ofNat 8119) :=
  (encodeScriptNum_of_pos_bytes 8119 [0xb7, 0x1f] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem m2v2_extract_tail_prefix (bs : ByteArray) (a b : Nat) (hle : a + b ≤ bs.size) :
    (bs.extract a bs.size).extract 0 b = bs.extract a (a + b) := by
  have h := ba_extract_extract bs a bs.size 0 b (by omega) (by omega)
  simpa [Nat.add_zero] using h

private theorem m2v2_extract_tail_suffix (bs : ByteArray) (a b : Nat) (hle : a + b ≤ bs.size) :
    (bs.extract a bs.size).extract b (bs.size - a) = bs.extract (a + b) bs.size := by
  have h := ba_extract_extract bs a bs.size b (bs.size - a - b) (by omega) (by omega)
  have h1 : b + (bs.size - a - b) = bs.size - a := by omega
  have h2 : a + b + (bs.size - a - b) = bs.size := by omega
  rw [h1, h2] at h; exact h

/-! ## Section 1: Pure Stack / Slice / Wrapper Functions (`fn2`, `fn10`, `fn13`, `fn15`, `fn17`, `fn23`) -/

/-- **Certified `m2v2FnOps_2` (`id=0x96`, `ROLL5_5X`, 10 ops):**
    Rotates the top 6 stack items `[a, b, c, d, e, f]` into `[b, c, d, e, f, a]`. -/
theorem cert_m2v2_fn2_ROLL5_5X :
    FnSpec m2v2FnOps_2 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 10 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b c d e f : ByteArray) (rest : List ByteArray),
        sin = a :: b :: c :: d :: e :: f :: rest ∧
        sout = b :: c :: d :: e :: f :: a :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, a, b, c, d, e, f, rest, rfl, rfl⟩
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))) (by decide)
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_10` (`id=0x9e`, `PICK_SLICE_288_288`, 7 ops):**
    Picks `blob` at stack depth `d` and extracts `blob[288..576)` (`288 B`). -/
theorem cert_m2v2_fn10_PICK_SLICE_288_288 :
    FnSpec m2v2FnOps_10 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 7 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (d : Nat) (blob : ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat d) ∧ rest[d]? = some blob ∧ 576 ≤ blob.size ∧
        sin = encodeScriptNum (Int.ofNat d) :: rest ∧
        sout = blob.extract 288 576 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, d, blob, rest, hdFit, hpick, hsz, rfl, rfl⟩
  have h1 : 288 ≤ blob.size := by omega
  have hszT : (blob.extract 288 blob.size).size = blob.size - 288 := by
    rw [ba_size_extract blob 288 blob.size (by omega)]; omega
  have h2 : 288 ≤ (blob.extract 288 blob.size).size := by omega
  have hext : (blob.extract 288 blob.size).extract 0 288 = blob.extract 288 576 :=
    m2v2_extract_tail_prefix blob 288 288 (by omega)
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+0))))))) (by decide)
  apply rt_pick hcfg hact (by decide) rfl hdFit hpick
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_288]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 288 (by decide)) h1
  apply rt_nip hact (by decide) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_288]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 288 (by decide)) h2
  apply rt_drop hact (by decide) rfl
  rw [hext]; exact runsTo_refl _

/-- **Certified `m2v2FnOps_17` (`id=0xa5`, `SLICE_576_264`, 6 ops):**
    Extracts `blob[576..840)` (`264 B`). -/
theorem cert_m2v2_fn17_SLICE_576_264 :
    FnSpec m2v2FnOps_17 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 6 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob : ByteArray) (rest : List ByteArray),
        840 ≤ blob.size ∧
        sin = blob :: rest ∧
        sout = blob.extract 576 840 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, blob, rest, hsz, rfl, rfl⟩
  have h1 : 576 ≤ blob.size := by omega
  have hszT : (blob.extract 576 blob.size).size = blob.size - 576 := by
    rw [ba_size_extract blob 576 blob.size (by omega)]; omega
  have h2 : 264 ≤ (blob.extract 576 blob.size).size := by omega
  have hext : (blob.extract 576 blob.size).extract 0 264 = blob.extract 576 840 :=
    m2v2_extract_tail_prefix blob 576 264 (by omega)
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+0)))))) (by decide)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_576]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 576 (by decide)) h1
  apply rt_nip hact (by decide) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_264]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 264 (by decide)) h2
  apply rt_drop hact (by decide) rfl
  rw [hext]; exact runsTo_refl _

/-- `FnSpec` wrapper for `fn61` (`UNP_EF`). -/
abbrev cert_m2v2_fn61_UNP_EF := m2v2_ops_61_eq.symm ▸ cert_v2_fn5_UNP_EF

/-- `FnSpec` wrapper for `fn30` (`CHECK_ZEROPAD`, uniform cost 13). -/
theorem cert_m2v2_fn30_CHECK_ZEROPAD_fnSpec :
    FnSpec m2v2FnOps_30 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 13 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (buf : ByteArray) (n : Nat) (rest : List ByteArray),
        n ≤ buf.size ∧ buf.size ≤ 10000 ∧
        buf.extract n buf.size = m2v2ZeroBytes (buf.size - n) ∧
        sin = encodeScriptNum (Int.ofNat n) :: buf :: rest ∧
        sout = buf.extract 0 n :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, buf, n, rest, hn, hsz, hpad, rfl, rfl⟩
  exact cert_m2v2_fn30_CHECK_ZEROPAD_runsTo tx idx cfg hcfg fnOut altOut cs ctrl hact buf n hn hsz rest hpad

/-- `FnSpec` wrapper for `fn85` (`SPLIT_CHECK_ZEROPAD`, uniform cost 26). -/
theorem cert_m2v2_fn85_SPLIT_CHECK_ZEROPAD_fnSpec :
    FnSpec m2v2FnOps_85 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 26 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (buf : ByteArray) (n target : Nat) (rest : List ByteArray),
        buf.size = target ∧ target ≤ 10000 ∧ n ≤ target ∧
        buf.extract n target = m2v2ZeroBytes (target - n) ∧
        sin = encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat target) :: buf :: rest ∧
        sout = buf.extract 0 n :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, buf, n, target, rest, hbsz, htSz, hnLe, hpad, rfl, rfl⟩
  have hlk30 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_30
  have hbufSz : buf.size ≤ 10000 := by omega
  have hfT : FitsNum (Int.ofNat target) := fitsNum_small target (by omega)
  have hfN : FitsNum (Int.ofNat n) := fitsNum_small n (by omega)
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1 + 13 + 0))))))))))))) (by decide)
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  apply rt_size hact (by decide) rfl
  apply rt_nip hact (by decide) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  have hbsz' : buf.data.size = target := hbsz
  apply rt_numEqVerify hcfg hact (by decide) rfl (by rw [hbsz']; exact hfT) hfT (by rw [hbsz'])
  apply rt_dup hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_le hcfg hact (by decide) rfl hfN hfT
  rw [show decide (Int.ofNat n ≤ Int.ofNat target) = true from decide_eq_true (Int.ofNat_le.mpr hnLe)]
  apply rt_verify hact (by decide) rfl rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0xb2]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn30_CHECK_ZEROPAD_fnSpec hact (by decide) rfl hlk30 decode_m2v2FnBody_30
    ⟨hcfg, rfl, rfl, rfl, buf, n, rest, by omega, hbufSz, by rw [hbsz]; exact hpad, rfl, rfl⟩
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_13` (`id=0xa1`, `SQZ_EF_PK24`, 4 ops):**
    Calls `SQZ_EF` (`fn63`) followed by `PK_EF` (`fn62`), returning `encodeEF3_24 e :: newState`. -/
theorem cert_m2v2_fn13_SQZ_EF_PK24 :
    FnSpec m2v2FnOps_13 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (st : ByteArray) (rest : List ByteArray),
        st.size ≤ 9999 ∧ SqzAcceptsAt k st ∧
        cost = 4 + (1 + 39 * (k + 1)) + 20 ∧
        let (st', a) := sqzEfIter k st
        sin = st :: rest ∧
        sout = encodeEF3_24 a :: st' :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, k, st, rest, hstSz, hacc, rfl, hsin, hsout⟩
  subst hsin; subst hsout
  have hlk63 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_63
  have hlk62 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_62
  have heCanon : (sqzEfIter k st).2.canonical := sqzEfIter_canonical k st hacc
  apply rt_cast_cost (c1 := 1 + (1 + (1 + 39 * (k + 1)) + (1 + (1 + 20 + 0)))) (by omega)
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn63_SQZ_EF hact (by decide) rfl hlk63 decode_m2v2FnBody_63
    ⟨hcfg, rfl, rfl, k, st, rest, hstSz, hacc, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x17]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn62_PK_EF hact (by decide) rfl hlk62 decode_m2v2FnBody_62
    ⟨hcfg, rfl, rfl, rfl, (sqzEfIter k st).2, (sqzEfIter k st).1 :: rest, heCanon, rfl, rfl⟩
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_23` (`id=0xab`, `UNP_ADDE`, 4 ops, total cost 44):**
    Unpacks a canonical 24-byte `EF3` (`fn61`) and adds it to the underlying `EF3` (`fn57`). -/
theorem cert_m2v2_fn23_UNP_ADDE :
    FnSpec m2v2FnOps_23 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 44 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (a : EF3) (rest : List ByteArray),
        bs.size = 24 ∧ (decodeEF3_24 bs).canonical ∧ a.canonical ∧
        sin = bs :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        let s := EF3.add a (decodeEF3_24 bs)
        sout = encodeScriptNum s.c2 :: encodeScriptNum s.c1 :: encodeScriptNum s.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, bs, a, rest, hbsSz, hbCanon, haCanon, rfl, rfl⟩
  have hlk61 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_61
  have hlk57 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_57
  apply rt_cast_cost (c1 := 1 + (1 + 24 + (1 + (1 + 16 + 0)))) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn61_UNP_EF hact (by decide) rfl hlk61 decode_m2v2FnBody_61
    ⟨hcfg, rfl, rfl, rfl, bs, _, hbsSz, hbCanon, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn57_ADDE hact (by decide) rfl hlk57 decode_m2v2FnBody_57
    ⟨hcfg, rfl, rfl, rfl, a, decodeEF3_24 bs, rest, haCanon, hbCanon, rfl, rfl⟩
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_15` (`id=0xa3`, `SPLIT_MIN_ZEROPAD`, 7 ops, total cost 33):**
    Computes `take = min(total, cap)`, pushes `total - take` onto `altStack`, and validates
    `blob` of exact length `maxLen` via `fn85` (`SPLIT_CHECK_ZEROPAD`) returning `blob[0..take)`. -/
theorem cert_m2v2_fn15_SPLIT_MIN_ZEROPAD :
    FnSpec m2v2FnOps_15 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 33 ∧ fnOut = fn ∧
      ∃ (cap total maxLen : Nat) (blob : ByteArray) (rest : List ByteArray),
        cap ≤ 10000 ∧ total ≤ 10000 ∧ maxLen ≤ 10000 ∧
        blob.size = maxLen ∧ min total cap ≤ maxLen ∧
        blob.extract (min total cap) maxLen = m2v2ZeroBytes (maxLen - min total cap) ∧
        sin = encodeScriptNum (Int.ofNat cap) :: encodeScriptNum (Int.ofNat total) ::
              encodeScriptNum (Int.ofNat total) :: encodeScriptNum (Int.ofNat maxLen) :: blob :: rest ∧
        sout = blob.extract 0 (min total cap) :: rest ∧
        altOut = encodeScriptNum (Int.ofNat (total - min total cap)) :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, cap, total, maxLen, blob, rest, hcap, htot, hmax, hbsz, hminLe, hzero, rfl, rfl, rfl⟩
  have hlk85 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_85
  have hfCap : FitsNum (Int.ofNat cap) := fitsNum_small cap (by omega)
  have hfTot : FitsNum (Int.ofNat total) := fitsNum_small total (by omega)
  have hfMin : FitsNum (Int.ofNat (min total cap)) := fitsNum_small (min total cap) (by omega)
  have hfDiff : FitsNum (Int.ofNat (total - min total cap)) := fitsNum_small (total - min total cap) (by omega)
  have hminEq : (if Int.ofNat total < Int.ofNat cap then Int.ofNat total else Int.ofNat cap) = Int.ofNat (min total cap) := by
    by_cases h : total < cap
    · have h1 : Int.ofNat total < Int.ofNat cap := Int.ofNat_lt.mpr h
      rw [ite_eq_left h1, Nat.min_eq_left (Nat.le_of_lt h)]
    · have h1 : ¬ (Int.ofNat total < Int.ofNat cap) := fun hc => h (Int.ofNat_lt.mp hc)
      rw [ite_eq_right h1, Nat.min_eq_right (by omega)]
  have hsubEq : Int.ofNat total - Int.ofNat (min total cap) = Int.ofNat (total - min total cap) :=
    (Int.ofNat_sub (Nat.min_le_left total cap)).symm
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1 + 26 + 0))))))) (by decide)
  apply rt_min hcfg hact (by decide) rfl hfTot hfCap
  rw [hminEq]
  apply rt_swap hact (by decide) rfl
  apply rt_over hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl hfTot hfMin (by rw [hsubEq]; exact hfDiff)
  rw [hsubEq]
  apply rt_toAlt hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x34]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn85_SPLIT_CHECK_ZEROPAD_fnSpec hact (by decide) rfl hlk85 decode_m2v2FnBody_85
    ⟨hcfg, htbl, rfl, rfl, rfl, blob, min total cap, maxLen, rest, hbsz, hmax, hminLe, hzero, rfl, rfl⟩
  exact runsTo_refl _

/-! ## Section 2: Cross-Input Push-Prefix & Payload Readers (`fn3`, `fn7`, `fn19`, `fn20`, `fn21`, `fn37`) -/

/-- **Certified `m2v2FnOps_37` (`id=0xb9`, `READ_HEAD_SHARED`, 13 ops):**
    Reads Input 0 unlocking bytecode at offset `8119`, verifies `OP_PUSHDATA2 1151` (`4d 7f 04`),
    and returns the 1,151-byte `SHARED` payload. -/
theorem cert_m2v2_fn37_READ_HEAD_SHARED :
    FnSpec m2v2FnOps_37 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 13 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (inp0 : TxInput) (rest : List ByteArray),
        tx.inputs[0]? = some inp0 ∧
        9273 ≤ inp0.unlockingBytecode.size ∧ inp0.unlockingBytecode.size ≤ 10000 ∧
        inp0.unlockingBytecode.extract 8119 8122 = ByteArray.mk #[0x4d, 0x7f, 0x04] ∧
        sin = rest ∧
        sout = inp0.unlockingBytecode.extract 8122 9273 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, inp0, rest, hIn0, hSz, hSzMax, hPref, rfl, rfl⟩
  have huSz1 : (inp0.unlockingBytecode.extract 8119 inp0.unlockingBytecode.size).size = inp0.unlockingBytecode.size - 8119 := by
    rw [ba_size_extract inp0.unlockingBytecode 8119 inp0.unlockingBytecode.size (by omega)]; omega
  have huPref : (inp0.unlockingBytecode.extract 8119 inp0.unlockingBytecode.size).extract 0 3 = ByteArray.mk #[0x4d, 0x7f, 0x04] := by
    rw [m2v2_extract_tail_prefix inp0.unlockingBytecode 8119 3 (by omega)]; exact hPref
  have huTail : (inp0.unlockingBytecode.extract 8119 inp0.unlockingBytecode.size).extract 3 (inp0.unlockingBytecode.size - 8119) = inp0.unlockingBytecode.extract 8122 inp0.unlockingBytecode.size :=
    m2v2_extract_tail_suffix inp0.unlockingBytecode 8119 3 (by omega)
  have huSz2 : (inp0.unlockingBytecode.extract 8122 inp0.unlockingBytecode.size).size = inp0.unlockingBytecode.size - 8122 := by
    rw [ba_size_extract inp0.unlockingBytecode 8122 inp0.unlockingBytecode.size (by omega)]; omega
  have huPay : (inp0.unlockingBytecode.extract 8122 inp0.unlockingBytecode.size).extract 0 1151 = inp0.unlockingBytecode.extract 8122 9273 :=
    m2v2_extract_tail_prefix inp0.unlockingBytecode 8122 1151 (by omega)
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_inputBytecode hcfg hact (by decide) rfl (fitsNum_small 0 (by decide)) hIn0 hSzMax
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_8119]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 8119 (by decide)) (by omega)
  apply rt_nip hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (by omega)
  rw [huSz1, huPref, huTail]
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 3) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_eqVerify hact (by decide) rfl rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_1151]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 1151 (by decide)) (by omega)
  apply rt_drop hact (by decide) rfl
  rw [huPay]; exact runsTo_refl _

/-- **Certified `m2v2FnOps_21` (`id=0xa9`, `READ_IN3_GKR_AUX`, 10 ops):**
    Reads Input 3 unlocking bytecode, verifies `OP_PUSHDATA2 1520` (`4d f0 05`),
    and returns `in3[3..1523)` (`1,520 B` `auxGkr`). -/
theorem cert_m2v2_fn21_READ_IN3_GKR_AUX :
    FnSpec m2v2FnOps_21 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 10 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (inp3 : TxInput) (rest : List ByteArray),
        tx.inputs[3]? = some inp3 ∧
        1523 ≤ inp3.unlockingBytecode.size ∧ inp3.unlockingBytecode.size ≤ 10000 ∧
        inp3.unlockingBytecode.extract 0 3 = ByteArray.mk #[0x4d, 0xf0, 0x05] ∧
        sin = rest ∧
        sout = inp3.unlockingBytecode.extract 3 1523 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, inp3, rest, hIn3, hSz, hSzMax, hPref, rfl, rfl⟩
  have huSz : (inp3.unlockingBytecode.extract 3 inp3.unlockingBytecode.size).size = inp3.unlockingBytecode.size - 3 := by
    rw [ba_size_extract inp3.unlockingBytecode 3 inp3.unlockingBytecode.size (by omega)]; omega
  have huPay : (inp3.unlockingBytecode.extract 3 inp3.unlockingBytecode.size).extract 0 1520 = inp3.unlockingBytecode.extract 3 1523 :=
    m2v2_extract_tail_prefix inp3.unlockingBytecode 3 1520 (by omega)
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))) (by decide)
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_inputBytecode hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) hIn3 hSzMax
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (by omega)
  rw [hPref]
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 3) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_eqVerify hact (by decide) rfl rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_1520]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 1520 (by decide)) (by omega)
  apply rt_drop hact (by decide) rfl
  rw [huPay]; exact runsTo_refl _

/-- **Certified `m2v2FnOps_20` (`id=0xa8`, `READ_IN4_T0A_OUT`, 10 ops):**
    Reads Input 4 unlocking bytecode, verifies `OP_PUSHDATA2 400` (`4d 90 01`),
    and returns `in4[3..403)` (`400 B` `outT0A`). -/
theorem cert_m2v2_fn20_READ_IN4_T0A_OUT :
    FnSpec m2v2FnOps_20 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 10 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (inp4 : TxInput) (rest : List ByteArray),
        tx.inputs[4]? = some inp4 ∧
        403 ≤ inp4.unlockingBytecode.size ∧ inp4.unlockingBytecode.size ≤ 10000 ∧
        inp4.unlockingBytecode.extract 0 3 = ByteArray.mk #[0x4d, 0x90, 0x01] ∧
        sin = rest ∧
        sout = inp4.unlockingBytecode.extract 3 403 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, inp4, rest, hIn4, hSz, hSzMax, hPref, rfl, rfl⟩
  have huSz : (inp4.unlockingBytecode.extract 3 inp4.unlockingBytecode.size).size = inp4.unlockingBytecode.size - 3 := by
    rw [ba_size_extract inp4.unlockingBytecode 3 inp4.unlockingBytecode.size (by omega)]; omega
  have huPay : (inp4.unlockingBytecode.extract 3 inp4.unlockingBytecode.size).extract 0 400 = inp4.unlockingBytecode.extract 3 403 :=
    m2v2_extract_tail_prefix inp4.unlockingBytecode 3 400 (by omega)
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))) (by decide)
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_inputBytecode hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) hIn4 hSzMax
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (by omega)
  rw [hPref]
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 3) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_eqVerify hact (by decide) rfl rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_400]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 400 (by decide)) (by omega)
  apply rt_drop hact (by decide) rfl
  rw [huPay]; exact runsTo_refl _

/-- **Certified `m2v2FnOps_7` (`id=0x9b`, `READ_IN2_AUX96`, 13 ops):**
    Reads Input 2 unlocking bytecode at offset `5431`, verifies `OP_PUSHDATA1 96` (`4c 60`),
    and returns `in2[5433..5529)` (`96 B` `aux96Alfw`). -/
theorem cert_m2v2_fn7_READ_IN2_AUX96 :
    FnSpec m2v2FnOps_7 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 13 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (inp2 : TxInput) (rest : List ByteArray),
        tx.inputs[2]? = some inp2 ∧
        5529 ≤ inp2.unlockingBytecode.size ∧ inp2.unlockingBytecode.size ≤ 10000 ∧
        inp2.unlockingBytecode.extract 5431 5433 = ByteArray.mk #[0x4c, 0x60] ∧
        sin = rest ∧
        sout = inp2.unlockingBytecode.extract 5433 5529 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, inp2, rest, hIn2, hSz, hSzMax, hPref, rfl, rfl⟩
  have huSz1 : (inp2.unlockingBytecode.extract 5431 inp2.unlockingBytecode.size).size = inp2.unlockingBytecode.size - 5431 := by
    rw [ba_size_extract inp2.unlockingBytecode 5431 inp2.unlockingBytecode.size (by omega)]; omega
  have huPref : (inp2.unlockingBytecode.extract 5431 inp2.unlockingBytecode.size).extract 0 2 = ByteArray.mk #[0x4c, 0x60] := by
    rw [m2v2_extract_tail_prefix inp2.unlockingBytecode 5431 2 (by omega)]; exact hPref
  have huTail : (inp2.unlockingBytecode.extract 5431 inp2.unlockingBytecode.size).extract 2 (inp2.unlockingBytecode.size - 5431) = inp2.unlockingBytecode.extract 5433 inp2.unlockingBytecode.size :=
    m2v2_extract_tail_suffix inp2.unlockingBytecode 5431 2 (by omega)
  have huSz2 : (inp2.unlockingBytecode.extract 5433 inp2.unlockingBytecode.size).size = inp2.unlockingBytecode.size - 5433 := by
    rw [ba_size_extract inp2.unlockingBytecode 5433 inp2.unlockingBytecode.size (by omega)]; omega
  have huPay : (inp2.unlockingBytecode.extract 5433 inp2.unlockingBytecode.size).extract 0 96 = inp2.unlockingBytecode.extract 5433 5529 :=
    m2v2_extract_tail_prefix inp2.unlockingBytecode 5433 96 (by omega)
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))) (by decide)
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_inputBytecode hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) hIn2 hSzMax
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_5431]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 5431 (by decide)) (by omega)
  apply rt_nip hact (by decide) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) (by omega)
  rw [huSz1, huPref, huTail]
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_eqVerify hact (by decide) rfl rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_96]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 96 (by decide)) (by omega)
  apply rt_drop hact (by decide) rfl
  rw [huPay]; exact runsTo_refl _

/-- **Certified `m2v2FnOps_3` (`id=0x97`, `READ_IN6_T1A_OUT`, 12 ops):**
    Reads Input 6 unlocking bytecode, verifies `OP_PUSHDATA1 248` (`4c f8`), extracts `in6[2..250)`,
    and splits at `24` into `(in6[26..250), in6[2..26))`. -/
theorem cert_m2v2_fn3_READ_IN6_T1A_OUT :
    FnSpec m2v2FnOps_3 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 12 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (inp6 : TxInput) (rest : List ByteArray),
        tx.inputs[6]? = some inp6 ∧
        250 ≤ inp6.unlockingBytecode.size ∧ inp6.unlockingBytecode.size ≤ 10000 ∧
        inp6.unlockingBytecode.extract 0 2 = ByteArray.mk #[0x4c, 0xf8] ∧
        sin = rest ∧
        sout = inp6.unlockingBytecode.extract 26 250 ::
               inp6.unlockingBytecode.extract 2 26 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, inp6, rest, hIn6, hSz, hSzMax, hPref, rfl, rfl⟩
  have huSz : (inp6.unlockingBytecode.extract 2 inp6.unlockingBytecode.size).size = inp6.unlockingBytecode.size - 2 := by
    rw [ba_size_extract inp6.unlockingBytecode 2 inp6.unlockingBytecode.size (by omega)]; omega
  have huPay : (inp6.unlockingBytecode.extract 2 inp6.unlockingBytecode.size).extract 0 248 = inp6.unlockingBytecode.extract 2 250 :=
    m2v2_extract_tail_prefix inp6.unlockingBytecode 2 248 (by omega)
  have hpSz : (inp6.unlockingBytecode.extract 2 250).size = 248 := by
    rw [ba_size_extract inp6.unlockingBytecode 2 250 (by omega)]; omega
  have hp1 : (inp6.unlockingBytecode.extract 2 250).extract 0 24 = inp6.unlockingBytecode.extract 2 26 := by
    have h := ba_extract_extract inp6.unlockingBytecode 2 250 0 24 (by omega) (by omega); simpa [Nat.add_zero] using h
  have hp2 : (inp6.unlockingBytecode.extract 2 250).extract 24 248 = inp6.unlockingBytecode.extract 26 250 := by
    have h := ba_extract_extract inp6.unlockingBytecode 2 250 24 224 (by omega) (by omega); simpa using h
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))))) (by decide)
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_inputBytecode hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) hIn6 hSzMax
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) (by omega)
  rw [hPref]
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_eqVerify hact (by decide) rfl rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_248]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 248 (by decide)) (by omega)
  apply rt_drop hact (by decide) rfl
  rw [huPay]
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_24]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 24 (by decide)) (by omega)
  rw [hpSz, hp1, hp2]; exact runsTo_refl _

/-- **Certified `m2v2FnOps_19` (`id=0xa7`, `READ_FP_3072`, 10 ops):**
    Extracts a 3,072-byte `OP_PUSHDATA2` (`4d 00 0c`) final-poly chunk at offset `off`. -/
theorem cert_m2v2_fn19_READ_FP_3072 :
    FnSpec m2v2FnOps_19 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 10 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob : ByteArray) (off : Nat) (rest : List ByteArray),
        FitsNum (Int.ofNat off) ∧ off + 3075 ≤ blob.size ∧
        blob.extract off (off + 3) = ByteArray.mk #[0x4d, 0x00, 0x0c] ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: rest ∧
        sout = blob.extract (off + 3) (off + 3075) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, blob, off, rest, hoff, hSz, hPref, rfl, rfl⟩
  have hsz1 : (blob.extract off blob.size).size = blob.size - off := by
    rw [ba_size_extract blob off blob.size (by omega)]; omega
  have huPref : (blob.extract off blob.size).extract 0 3 = ByteArray.mk #[0x4d, 0x00, 0x0c] := by
    rw [m2v2_extract_tail_prefix blob off 3 (by omega)]; exact hPref
  have huTail : (blob.extract off blob.size).extract 3 (blob.size - off) = blob.extract (off + 3) blob.size :=
    m2v2_extract_tail_suffix blob off 3 (by omega)
  have hsz2 : (blob.extract (off + 3) blob.size).size = blob.size - (off + 3) := by
    rw [ba_size_extract blob (off + 3) blob.size (by omega)]; omega
  have huPay : (blob.extract (off + 3) blob.size).extract 0 3072 = blob.extract (off + 3) (off + 3075) := by
    have h := m2v2_extract_tail_prefix blob (off + 3) 3072 (by omega)
    simpa [Nat.add_assoc] using h
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))) (by decide)
  apply rt_split hcfg hact (by decide) rfl hoff (by omega)
  apply rt_nip hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (by omega)
  rw [hsz1, huPref, huTail]
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 3) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_eqVerify hact (by decide) rfl rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_3072]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 3072 (by decide)) (by omega)
  apply rt_drop hact (by decide) rfl
  rw [huPay]; exact runsTo_refl _

/-! ## Section 3: Query-List Parsers with Checked Zero-Tail (`fn35` T1 & `fn40` T0) -/

/-- **Certified `m2v2FnOps_40` (`id=0xbc`, `PARSE_T0_QLIST`, 29 ops):**
    Parses `SHARED[984..1080)` (`96 B`): reads `m0 = SHARED[984]`, verifies `1 ≤ m0 ≤ 19`,
    splits the 76-byte `q0Raw = SHARED[985..1061)` with checked zero-tail beyond `4 * m0`,
    pushes `SHARED[1061..1080)` (`19 B` `pow0` / metadata) onto `altStack`, and returns
    `q0Active = SHARED[985 .. 985 + 4*m0)`. -/
theorem cert_m2v2_fn40_PARSE_T0_QLIST :
    FnSpec m2v2FnOps_40 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 42 ∧ fnOut = fn ∧
      ∃ (shared : ByteArray) (m0 : Nat) (rest : List ByteArray),
        1080 ≤ shared.size ∧ 1 ≤ m0 ∧ m0 ≤ 19 ∧
        decodeNatLE (shared.extract 984 985).data.toList = m0 ∧
        shared.extract (985 + 4 * m0) 1061 = m2v2ZeroBytes (76 - 4 * m0) ∧
        sin = shared :: rest ∧
        sout = shared.extract 985 (985 + 4 * m0) :: rest ∧
        altOut = shared.extract 1061 1080 :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, shared, m0, rest, hsz, hm1, hm19, hmDec, hzero, rfl, rfl, rfl⟩
  have hlk30 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_30
  have hsz1 : (shared.extract 984 shared.size).size = shared.size - 984 := by
    rw [ba_size_extract shared 984 shared.size (by omega)]; omega
  have h96 : (shared.extract 984 shared.size).extract 0 96 = shared.extract 984 1080 :=
    m2v2_extract_tail_prefix shared 984 96 (by omega)
  have hs96Sz : (shared.extract 984 1080).size = 96 := by rw [ba_size_extract shared 984 1080 (by omega)]; omega
  have hb0 : (shared.extract 984 1080).extract 0 1 = shared.extract 984 985 := by
    have h := ba_extract_extract shared 984 1080 0 1 (by omega) (by omega); simpa [Nat.add_zero] using h
  have hs95 : (shared.extract 984 1080).extract 1 96 = shared.extract 985 1080 := by
    have h := ba_extract_extract shared 984 1080 1 95 (by omega) (by omega); simpa using h
  have hb0Sz : (shared.extract 984 985).size = 1 := by rw [ba_size_extract shared 984 985 (by omega)]; omega
  have hb02Sz : (shared.extract 984 985 ++ ByteArray.mk #[0x00]).data.size ≤ 10000 := by
    change (shared.extract 984 985 ++ ByteArray.mk #[0x00]).size ≤ 10000
    rw [m2v2_ba_size_append, hb0Sz]; decide
  have hmDecEq : decodeScriptNum (shared.extract 984 985 ++ ByteArray.mk #[0x00]) = Int.ofNat m0 := by
    rw [decodeScriptNum_append_zeroByte, hmDec]
  have hfM0 : FitsNum (Int.ofNat m0) := fitsNum_small m0 (by omega)
  have hf4M0 : FitsNum (Int.ofNat (4 * m0)) := fitsNum_small (4 * m0) (by omega)
  have h4eq : Int.ofNat m0 * Int.ofNat (2 ^ 2) = Int.ofNat (4 * m0) := by
    change Int.ofNat (m0 * 4) = Int.ofNat (4 * m0); rw [Nat.mul_comm]
  have hs95Sz : (shared.extract 985 1080).size = 95 := by rw [ba_size_extract shared 985 1080 (by omega)]; omega
  have hq76 : (shared.extract 985 1080).extract 0 76 = shared.extract 985 1061 := by
    have h := ba_extract_extract shared 985 1080 0 76 (by omega) (by omega); simpa [Nat.add_zero] using h
  have htail19 : (shared.extract 985 1080).extract 76 95 = shared.extract 1061 1080 := by
    have h := ba_extract_extract shared 985 1080 76 19 (by omega) (by omega); simpa using h
  have hq76Sz : (shared.extract 985 1061).size = 76 := by rw [ba_size_extract shared 985 1061 (by omega)]; omega
  have hqAct : (shared.extract 985 1061).extract 0 (4 * m0) = shared.extract 985 (985 + 4 * m0) := by
    have h := ba_extract_extract shared 985 1061 0 (4 * m0) (by omega) (by omega); simpa [Nat.add_zero] using h
  have hqZero : (shared.extract 985 1061).extract (4 * m0) 76 = m2v2ZeroBytes (76 - 4 * m0) := by
    have h := ba_extract_extract shared 985 1061 (4 * m0) (76 - 4 * m0) (by omega) (by omega)
    have h1 : 4 * m0 + (76 - 4 * m0) = 76 := by omega
    have h2 : 985 + 4 * m0 + (76 - 4 * m0) = 1061 := by omega
    rw [h1, h2] at h; rw [h]; exact hzero
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+
    (1+(1+(1+(1+(1+(1+(1+(1+(1 + 13 + 0))))))))))))))))))))))))))))) (by decide)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_984]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 984 (by decide)) (by omega)
  apply rt_nip hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_96]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 96 (by decide)) (by omega)
  apply rt_drop hact (by decide) rfl; rw [h96]
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) (by omega)
  rw [hs96Sz, hb0, hs95]
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_cat hcfg hact (by decide) rfl hb02Sz
  apply rt_bin2num hcfg hact (by decide) rfl hb02Sz (by rw [hmDecEq]; exact hfM0)
  rw [hmDecEq]
  apply rt_dup hact (by decide) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_gt hcfg hact (by decide) rfl hfM0 (fitsNum_small 0 (by decide))
  rw [show decide (Int.ofNat m0 > Int.ofNat 0) = true from decide_eq_true (Int.ofNat_lt.mpr (by omega))]
  apply rt_verify hact (by decide) rfl rfl
  apply rt_dup hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_19]
  apply rt_le hcfg hact (by decide) rfl hfM0 (fitsNum_small 19 (by decide))
  rw [show decide (Int.ofNat m0 ≤ Int.ofNat 19) = true from decide_eq_true (Int.ofNat_le.mpr hm19)]
  apply rt_verify hact (by decide) rfl rfl
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_76]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 76 (by decide)) (by omega)
  rw [hs95Sz, hq76, htail19]
  apply rt_toAlt hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_lshift hcfg hact (by decide) rfl hfM0 (fitsNum_small 2 (by decide)) (by decide) (by rw [h4eq]; exact hf4M0)
  rw [h4eq]
  apply rt_push (.direct 1) (ByteArray.mk #[0xb2]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn30_CHECK_ZEROPAD_fnSpec hact (by decide) rfl hlk30 decode_m2v2FnBody_30
    ⟨hcfg, rfl, rfl, rfl, shared.extract 985 1061, 4 * m0, rest, by omega, by rw [hq76Sz]; decide, by rw [hq76Sz]; exact hqZero, rfl, rfl⟩
  rw [hqAct]; exact runsTo_refl _

/-- **Certified `m2v2FnOps_35` (`id=0xb7`, `PARSE_T1_QLIST`, 27 ops, total cost 40):**
    Parses `SHARED[1080..)` (`71 B`): reads `m1 = SHARED[1080]`, verifies `1 ≤ m1 ≤ 14`,
    splits `q1Raw = SHARED[1081..1137)` (`56 B`) with checked zero-tail beyond `4 * m1`,
    and returns `SHARED[1137..)` (`14 B` tail) :: `q1Active = SHARED[1081 .. 1081 + 4*m1)`. -/
theorem cert_m2v2_fn35_PARSE_T1_QLIST :
    FnSpec m2v2FnOps_35 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 40 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (shared : ByteArray) (m1 : Nat) (rest : List ByteArray),
        1137 ≤ shared.size ∧ 1 ≤ m1 ∧ m1 ≤ 14 ∧
        decodeNatLE (shared.extract 1080 1081).data.toList = m1 ∧
        shared.extract (1081 + 4 * m1) 1137 = m2v2ZeroBytes (56 - 4 * m1) ∧
        sin = shared :: rest ∧
        sout = shared.extract 1137 shared.size ::
               shared.extract 1081 (1081 + 4 * m1) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, shared, m1, rest, hsz, hm1, hm14, hmDec, hzero, rfl, rfl⟩
  have hlk30 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_30
  have hsz1 : (shared.extract 1080 shared.size).size = shared.size - 1080 := by
    rw [ba_size_extract shared 1080 shared.size (by omega)]; omega
  have hb0 : (shared.extract 1080 shared.size).extract 0 1 = shared.extract 1080 1081 :=
    m2v2_extract_tail_prefix shared 1080 1 (by omega)
  have hrem : (shared.extract 1080 shared.size).extract 1 (shared.size - 1080) = shared.extract 1081 shared.size :=
    m2v2_extract_tail_suffix shared 1080 1 (by omega)
  have hb0Sz : (shared.extract 1080 1081).size = 1 := by rw [ba_size_extract shared 1080 1081 (by omega)]; omega
  have hb02Sz : (shared.extract 1080 1081 ++ ByteArray.mk #[0x00]).data.size ≤ 10000 := by
    change (shared.extract 1080 1081 ++ ByteArray.mk #[0x00]).size ≤ 10000
    rw [m2v2_ba_size_append, hb0Sz]; decide
  have hmDecEq : decodeScriptNum (shared.extract 1080 1081 ++ ByteArray.mk #[0x00]) = Int.ofNat m1 := by
    rw [decodeScriptNum_append_zeroByte, hmDec]
  have hfM1 : FitsNum (Int.ofNat m1) := fitsNum_small m1 (by omega)
  have hf4M1 : FitsNum (Int.ofNat (4 * m1)) := fitsNum_small (4 * m1) (by omega)
  have h4eq : Int.ofNat m1 * Int.ofNat (2 ^ 2) = Int.ofNat (4 * m1) := by
    change Int.ofNat (m1 * 4) = Int.ofNat (4 * m1); rw [Nat.mul_comm]
  have hremSz : (shared.extract 1081 shared.size).size = shared.size - 1081 := by
    rw [ba_size_extract shared 1081 shared.size (by omega)]; omega
  have hq56 : (shared.extract 1081 shared.size).extract 0 56 = shared.extract 1081 1137 :=
    m2v2_extract_tail_prefix shared 1081 56 (by omega)
  have htail : (shared.extract 1081 shared.size).extract 56 (shared.size - 1081) = shared.extract 1137 shared.size :=
    m2v2_extract_tail_suffix shared 1081 56 (by omega)
  have hq56Sz : (shared.extract 1081 1137).size = 56 := by rw [ba_size_extract shared 1081 1137 (by omega)]; omega
  have hqAct : (shared.extract 1081 1137).extract 0 (4 * m1) = shared.extract 1081 (1081 + 4 * m1) := by
    have h := ba_extract_extract shared 1081 1137 0 (4 * m1) (by omega) (by omega); simpa [Nat.add_zero] using h
  have hqZero : (shared.extract 1081 1137).extract (4 * m1) 56 = m2v2ZeroBytes (56 - 4 * m1) := by
    have h := ba_extract_extract shared 1081 1137 (4 * m1) (56 - 4 * m1) (by omega) (by omega)
    have h1 : 4 * m1 + (56 - 4 * m1) = 56 := by omega
    have h2 : 1081 + 4 * m1 + (56 - 4 * m1) = 1137 := by omega
    rw [h1, h2] at h; rw [h]; exact hzero
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+
    (1+(1+(1+(1+(1+(1 + 13 + (1+0))))))))))))))))))))))))))) (by decide)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_1080]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 1080 (by decide)) (by omega)
  apply rt_nip hact (by decide) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) (by omega)
  rw [hsz1, hb0, hrem]
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_cat hcfg hact (by decide) rfl hb02Sz
  apply rt_bin2num hcfg hact (by decide) rfl hb02Sz (by rw [hmDecEq]; exact hfM1)
  rw [hmDecEq]
  apply rt_dup hact (by decide) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_gt hcfg hact (by decide) rfl hfM1 (fitsNum_small 0 (by decide))
  rw [show decide (Int.ofNat m1 > Int.ofNat 0) = true from decide_eq_true (Int.ofNat_lt.mpr (by omega))]
  apply rt_verify hact (by decide) rfl rfl
  apply rt_dup hact (by decide) rfl
  apply rt_smallInt 14 hact (by decide) rfl
  apply rt_le hcfg hact (by decide) rfl hfM1 (fitsNum_small 14 (by decide))
  rw [show decide (Int.ofNat m1 ≤ Int.ofNat 14) = true from decide_eq_true (Int.ofNat_le.mpr hm14)]
  apply rt_verify hact (by decide) rfl rfl
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_56]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 56 (by decide)) (by omega)
  rw [hremSz, hq56, htail]
  apply rt_toAlt hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_lshift hcfg hact (by decide) rfl hfM1 (fitsNum_small 2 (by decide)) (by decide) (by rw [h4eq]; exact hf4M1)
  rw [h4eq]
  apply rt_push (.direct 1) (ByteArray.mk #[0xb2]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn30_CHECK_ZEROPAD_fnSpec hact (by decide) rfl hlk30 decode_m2v2FnBody_30
    ⟨hcfg, rfl, rfl, rfl, shared.extract 1081 1137, 4 * m1, rest, by omega, by rw [hq56Sz]; decide, by rw [hq56Sz]; exact hqZero, rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  rw [hqAct]; exact runsTo_refl _

end CashVM.WhirM2Blake3V2Cert
