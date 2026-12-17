/-
  Plonky3D28CertTranscript.lean — Formal CashVM Certification of Fiat-Shamir Transcript,
  Proof-of-Work & Merkle Cap-5 Functions for `d28-p2-1tx-cap5` (Module D, 11 functions).

  Certifies `11 / 102` `OP_DEFINE` functions:
    `fn[81]` (`0x08`), `fn[53]` (`0x36`), `fn[34]` (`0x30`), `fn[51]` (`0x17`, `FS_WORD`),
    `fn[83]` (`0x07`, `FS_FP` + bidirectional `< P` `iff`), `fn[58]` (`0x3b`, `FS_POW28` + bidirectional `iff`),
    `fn[25]` (`0x18`, `MERKLE_2STEP`), `fn[15]` (`0x41`, `MERKLE_CAP5_PATH`),
    `fn[61]` (`0x1c`, `MERKLE_CAP5_H9`), `fn[3]` (`0x4e`, `PLONKY3_TRANSCRIPT`),
    `fn[42]` (`0x31`, `TRANSCRIPT_WRAP`).

  Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/
import CashVM.Plonky3D28CertPack
import CashVM.WhirLayer2

namespace CashVM.Plonky3D28Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.Plonky3D28Bytes CashVM.Plonky3D28Spec CashVM.Plonky3D28Decode

private theorem p3_enc_260 : ByteArray.mk #[0x04, 0x01] = encodeScriptNum (Int.ofNat 260) :=
  (encodeScriptNum_of_pos_bytes 260 [0x04, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3_enc_16384 : ByteArray.mk #[0x00, 0x40] = encodeScriptNum (Int.ofNat 16384) :=
  (encodeScriptNum_of_pos_bytes 16384 [0x00, 0x40] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3_enc_8388608 : ByteArray.mk #[0x00, 0x00, 0x80, 0x00] = encodeScriptNum (Int.ofNat 8388608) :=
  (encodeScriptNum_of_pos_bytes 8388608 [0x00, 0x00, 0x80] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3_enc_268435456 : ByteArray.mk #[0x00, 0x00, 0x00, 0x10] = encodeScriptNum (Int.ofNat 268435456) :=
  (encodeScriptNum_of_pos_bytes 268435456 [0x00, 0x00, 0x00, 0x10] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3_enc_35 : ByteArray.mk #[0x23] = encodeScriptNum (Int.ofNat 35) :=
  (encodeScriptNum_of_pos_bytes 35 [0x23] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3_enc_37 : ByteArray.mk #[0x25] = encodeScriptNum (Int.ofNat 37) :=
  (encodeScriptNum_of_pos_bytes 37 [0x25] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3_enc_55 : ByteArray.mk #[0x37] = encodeScriptNum (Int.ofNat 55) :=
  (encodeScriptNum_of_pos_bytes 55 [0x37] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3_enc_60 : ByteArray.mk #[0x3c] = encodeScriptNum (Int.ofNat 60) :=
  (encodeScriptNum_of_pos_bytes 60 [0x3c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3_enc_64 : ByteArray.mk #[0x40] = encodeScriptNum (Int.ofNat 64) :=
  (encodeScriptNum_of_pos_bytes 64 [0x40] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3_enc_65 : ByteArray.mk #[0x41] = encodeScriptNum (Int.ofNat 65) :=
  (encodeScriptNum_of_pos_bytes 65 [0x41] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private def p3ZeroN (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0x00)
private theorem p3_pad_z4 : padScriptNum (encodeScriptNum 0) 4 = some (p3ZeroN 4) := by decide
private theorem p3_pad_z5 : padScriptNum (encodeScriptNum 0) 5 = some (p3ZeroN 5) := by decide
private theorem p3_pad_z6 : padScriptNum (encodeScriptNum 0) 6 = some (p3ZeroN 6) := by decide
private theorem p3_pad_z7 : padScriptNum (encodeScriptNum 0) 7 = some (p3ZeroN 7) := by decide
private theorem p3_pad_z8 : padScriptNum (encodeScriptNum 0) 8 = some (p3ZeroN 8) := by decide
private theorem p3_pad_z9 : padScriptNum (encodeScriptNum 0) 9 = some (p3ZeroN 9) := by decide
private theorem p3_pad_z23 : padScriptNum (encodeScriptNum 0) 23 = some (p3ZeroN 23) := by decide
private theorem p3_pad_z55 : padScriptNum (encodeScriptNum 0) 55 = some (p3ZeroN 55) := by decide
private theorem p3_pad_z60 : padScriptNum (encodeScriptNum 0) 60 = some (p3ZeroN 60) := by decide
private theorem p3_pad_z65 : padScriptNum (encodeScriptNum 0) 65 = some (p3ZeroN 65) := by decide

private theorem p3_zeroN_size (n : Nat) : (p3ZeroN n).data.size = n := by
  simp [p3ZeroN]

private theorem p3_sha256_size (bs : ByteArray) : (Sha256.sha256 bs).size = 32 :=
  sha256_size bs

private theorem p3_sha256_data_size (bs : ByteArray) : (Sha256.sha256 bs).data.size = 32 :=
  p3_sha256_size bs

private theorem p3_wordBE_eq (bs : ByteArray) :
    decodeScriptNum (ByteArray.mk bs.data.reverse ++ ByteArray.mk #[0x00]) = p3WordBE bs := by
  simpa [p3WordBE, reverseBA, zeroByte] using decodeScriptNum_append_zero (ByteArray.mk bs.data.reverse)

private theorem p3_wordBE_nonneg (bs : ByteArray) : 0 ≤ p3WordBE bs := by
  unfold p3WordBE; exact Int.ofNat_zero_le _

private theorem p3_wordBE_fits (bs : ByteArray) (hsz : bs.size = 8) : FitsNum (p3WordBE bs) := by
  rw [← p3_wordBE_eq]
  apply p3_fits_decode_le100
  rw [ba_data_append, Array.size_append, Array.size_reverse]
  change bs.size + 1 ≤ 100; omega

private theorem p3_enc_1 : ByteArray.mk #[0x01] = encodeScriptNum (Int.ofNat 1) :=
  (encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3_enc_7 : ByteArray.mk #[0x07] = encodeScriptNum (Int.ofNat 7) :=
  (encodeScriptNum_of_pos_bytes 7 [0x07] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3_enc_8 : ByteArray.mk #[0x08] = encodeScriptNum (Int.ofNat 8) :=
  (encodeScriptNum_of_pos_bytes 8 [0x08] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3_fits_P : FitsNum P :=
  fitsNum_of_nonneg_lt (show 0 ≤ P from by unfold P pGoldilocks; decide)
    (show P < (256 ^ 9 : Int) from by unfold P pGoldilocks; decide) (by decide)
private theorem p3_tmod_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) : Int.tmod a b = a % b := by
  have _ := hb
  exact Int.tmod_eq_emod_of_nonneg ha

private theorem p3_fdiv_ofNat (n s : Nat) :
    Int.fdiv (Int.ofNat n) (Int.ofNat (2 ^ s)) = Int.ofNat (n / 2 ^ s) :=
  (Int.ofNat_fdiv n (2 ^ s)).symm

private theorem p3_fdiv2_ofNat (n : Nat) :
    Int.fdiv (Int.ofNat n) (Int.ofNat (2 ^ 1)) = Int.ofNat (n / 2) := by
  simpa using p3_fdiv_ofNat n 1

/-! ## Section 1: Transcript Domain-Separation Pad Helpers (`fn[81]`, `fn[53]`, `fn[34]`) -/

def p3FsPad8 (a b : ByteArray) : ByteArray :=
  (((a ++ b) ++ p3ZeroN 4) ++ encodeScriptNum (Int.ofNat 8)) ++ p3ZeroN 8

def p3FsPad36 (a b : ByteArray) : ByteArray :=
  (((a ++ b) ++ p3ZeroN 4) ++ ByteArray.mk #[0x24, 0x00, 0x00, 0x00, 0x08]) ++ p3ZeroN 8

def p3FsPad30 (a b : ByteArray) : ByteArray :=
  ((((p3FsPad8 (p3FsPad8 a b) (encodeScriptNum (Int.ofNat 1)) ++
      ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0x08]) ++ p3ZeroN 9) ++
      ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0x08]) ++ p3ZeroN 8)

private theorem p3FsPad8_size (a b : ByteArray) : (p3FsPad8 a b).data.size = a.data.size + b.data.size + 13 := by
  unfold p3FsPad8
  simp only [ba_data_append, Array.size_append, p3_zeroN_size, ← p3_enc_8]; change a.data.size + b.data.size + 4 + 1 + 8 = _; omega

private theorem p3FsPad36_size (a b : ByteArray) : (p3FsPad36 a b).data.size = a.data.size + b.data.size + 17 := by
  unfold p3FsPad36
  simp only [ba_data_append, Array.size_append, p3_zeroN_size]; change a.data.size + b.data.size + 4 + 5 + 8 = _; omega

private theorem p3FsPad30_size (a b : ByteArray) : (p3FsPad30 a b).data.size = a.data.size + b.data.size + 54 := by
  unfold p3FsPad30
  simp only [ba_data_append, Array.size_append, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1]; change a.data.size + b.data.size + 13 + 1 + 13 + 5 + 9 + 5 + 8 = _; omega

/-- **Certified `fn[81]` (`id=0x08`, `FS_PAD_TAG8`, 11 steps):** appends `b || 0^4 || 0x08 || 0^8` to `a`. -/
theorem cert_p3_fn81 :
    FnSpec p3FnOps_81 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 11 ∧
      ∃ (a b : ByteArray) (r : List ByteArray),
        a.size + b.size + 13 ≤ 10000 ∧
        sin = b :: a :: r ∧
        sout = p3FsPad8 a b :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, a, b, r, hsz, rfl, rfl⟩
  change a.data.size + b.data.size + 13 ≤ 10000 at hsz
  have h8 : (encodeScriptNum (Int.ofNat 8)).data.size = 1 := by rw [← p3_enc_8]; rfl
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))) = 11)
  apply rt_cat hcfg hact (by decide) rfl (by rw [ba_data_append, Array.size_append]; omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_smallInt 4 hact (by decide) rfl
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z4
  apply rt_cat hcfg hact (by decide) rfl (by simp only [ba_data_append, Array.size_append, p3_zeroN_size]; omega)
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_cat hcfg hact (by decide) rfl (by simp only [ba_data_append, Array.size_append, p3_zeroN_size, h8]; omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_smallInt 8 hact (by decide) rfl
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z8
  apply rt_cat hcfg hact (by decide) rfl (by simp only [ba_data_append, Array.size_append, p3_zeroN_size, h8]; omega)
  exact runsTo_refl _

/-- **Certified `fn[53]` (`id=0x36`, `FS_PAD_TAG36`, 11 steps):** appends `b || 0^4 || 2400000008 || 0^8` to `a`. -/
theorem cert_p3_fn53 :
    FnSpec p3FnOps_53 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 11 ∧
      ∃ (a b : ByteArray) (r : List ByteArray),
        a.size + b.size + 17 ≤ 10000 ∧
        sin = b :: a :: r ∧
        sout = p3FsPad36 a b :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, a, b, r, hsz, rfl, rfl⟩
  change a.data.size + b.data.size + 17 ≤ 10000 at hsz
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))) = 11)
  apply rt_cat hcfg hact (by decide) rfl (by rw [ba_data_append, Array.size_append]; omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_smallInt 4 hact (by decide) rfl
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z4
  apply rt_cat hcfg hact (by decide) rfl (by simp only [ba_data_append, Array.size_append, p3_zeroN_size]; omega)
  apply rt_push (.direct 5) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_cat hcfg hact (by decide) rfl (by simp only [ba_data_append, Array.size_append, p3_zeroN_size]; change a.data.size + b.data.size + 4 + 5 ≤ 10000; omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_smallInt 8 hact (by decide) rfl
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z8
  apply rt_cat hcfg hact (by decide) rfl (by simp only [ba_data_append, Array.size_append, p3_zeroN_size]; change a.data.size + b.data.size + 4 + 5 + 8 ≤ 10000; omega)
  exact runsTo_refl _

/-- **Certified `fn[34]` (`id=0x30`, `FS_PAD_PCS`, 39 steps):** composes two `fn[81]` calls and PCS suffix padding. -/
theorem cert_p3_fn34 :
    FnSpec p3FnOps_34 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 39 ∧
      ∃ (a b : ByteArray) (r : List ByteArray),
        a.size + b.size + 54 ≤ 10000 ∧
        sin = b :: a :: r ∧
        sout = p3FsPad30 a b :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, a, b, r, hsz, rfl, rfl⟩
  change a.data.size + b.data.size + 54 ≤ 10000 at hsz
  have h1sz : (encodeScriptNum (Int.ofNat 1)).data.size = 1 := by rw [← p3_enc_1]; rfl
  have hx1 : (p3FsPad8 a b).data.size = a.data.size + b.data.size + 13 := p3FsPad8_size a b
  have hx2 : (p3FsPad8 (p3FsPad8 a b) (encodeScriptNum (Int.ofNat 1))).data.size = a.data.size + b.data.size + 27 := by
    rw [p3FsPad8_size, hx1, h1sz]
  apply rt_cast_cost (by decide : 1 + (1 + 11 + (1 + (1 + (1 + 11 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))) = 39)
  apply rt_smallInt 8 hact (by decide) rfl
  rw [show encodeScriptNum (Int.ofNat 8) = p3FnId_81 from p3_enc_8.symm]
  apply rt_invoke cert_p3_fn81 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_81) decode_p3FnBody_81
    ⟨hcfg, rfl, rfl, rfl, a, b, r, by change a.data.size + b.data.size + 13 ≤ 10000; omega, rfl, rfl⟩
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_smallInt 8 hact (by decide) rfl
  rw [show encodeScriptNum (Int.ofNat 8) = p3FnId_81 from p3_enc_8.symm]
  apply rt_invoke cert_p3_fn81 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_81) decode_p3FnBody_81
    ⟨hcfg, rfl, rfl, rfl, p3FsPad8 a b, encodeScriptNum (Int.ofNat 1), r, by change (p3FsPad8 a b).data.size + (encodeScriptNum (Int.ofNat 1)).data.size + 13 ≤ 10000; omega, rfl, rfl⟩
  apply rt_push (.direct 5) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_cat hcfg hact (by decide) rfl (by rw [ba_data_append, Array.size_append, hx2]; change _ + 5 ≤ 10000; omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_smallInt 9 hact (by decide) rfl
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 9 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z9
  apply rt_cat hcfg hact (by decide) rfl (by simp only [ba_data_append, Array.size_append, hx2, p3_zeroN_size]; change _ + 5 + 9 ≤ 10000; omega)
  apply rt_push (.direct 5) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_cat hcfg hact (by decide) rfl (by simp only [ba_data_append, Array.size_append, hx2, p3_zeroN_size]; change _ + 5 + 9 + 5 ≤ 10000; omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_smallInt 8 hact (by decide) rfl
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z8
  apply rt_cat hcfg hact (by decide) rfl (by simp only [ba_data_append, Array.size_append, hx2, p3_zeroN_size]; change _ + 5 + 9 + 5 + 8 ≤ 10000; omega)
  exact runsTo_refl _

/-! ## Section 2: Fiat-Shamir Challenger (`fn[51]` `FS_WORD`, `fn[83]` `FS_FP`, `fn[58]` `FS_POW28`) -/

private theorem p3_ba_data_append' (a b : ByteArray) : (a.append b).data = a.data ++ b.data := ba_data_append a b

private theorem p3_reverseBytes_eq_reverseBA_8 (bs : ByteArray) (hsz : bs.size = 8) :
    reverseBytes bs = reverseBA bs := by
  rcases bs with ⟨⟨l⟩⟩
  match l, hsz with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    unfold reverseBytes reverseBA
    dsimp only [Id.run, ByteArray.size, Array.size, List.length_cons, List.length_nil]
    rw [Std.Range.forIn_eq_forIn_range']
    simp [Std.Range.size, List.range', forIn, forIn', List.forIn', List.forIn'.loop,
      ByteArray.emptyWithCapacity, ByteArray.push, ByteArray.get!, ByteArray.get]

private theorem p3_fn51_tail (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (buf' dig' : ByteArray) (r : List ByteArray) (h8 : 8 ≤ buf'.size) (hmax : buf'.size ≤ 10000) :
    RunsTo 8
      { ops := p3FnOps_51, ip := 7, codeSep := cs,
        stack := buf' :: dig' :: r, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_51, ip := p3FnOps_51.size, codeSep := cs,
        stack := encodeScriptNum (p3WordBE (buf'.extract (buf'.size - 8) buf'.size)) ::
                 buf'.extract 0 (buf'.size - 8) :: dig' :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hfitSz : FitsNum (Int.ofNat buf'.data.size) := fitsNum_small _ (by change buf'.size < _; omega)
  have hsubEq : Int.ofNat buf'.data.size - Int.ofNat 8 = Int.ofNat (buf'.data.size - 8) := by
    simp only [Int.ofNat_eq_coe]; change ((buf'.size : Int) - 8 = ((buf'.size - 8 : Nat) : Int)); omega
  have hfitSub : FitsNum (Int.ofNat (buf'.data.size - 8)) := fitsNum_small _ (by change buf'.size - 8 < _; omega)
  have hlast8Sz : (buf'.extract (buf'.data.size - 8) buf'.data.size).data.size = 8 := by
    change (buf'.extract (buf'.size - 8) buf'.size).size = 8
    rw [ba_size_extract _ _ _ (by omega)]; omega
  have hrevSz : (ByteArray.mk (buf'.extract (buf'.data.size - 8) buf'.data.size).data.reverse).data.size = 8 := by
    simp [hlast8Sz]
  have hcatSz : (ByteArray.mk (buf'.extract (buf'.data.size - 8) buf'.data.size).data.reverse ++ ByteArray.mk #[0x00]).data.size = 9 := by
    rw [ba_data_append, Array.size_append, hrevSz]; decide
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) = 8)
  apply rt_size hact (by decide) rfl
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl hfitSz (fitsNum_small 8 (by decide)) (by rw [hsubEq]; exact hfitSub)
  rw [hsubEq]
  apply rt_split hcfg hact (by decide) rfl hfitSub (by change buf'.size - 8 ≤ buf'.size; omega)
  apply rt_reverseBytes hact (by decide) rfl
  rw [show buf'.size = buf'.data.size from rfl]
  rw [p3_reverseBytes_eq_reverseBA_8 _ hlast8Sz]
  unfold reverseBA
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_cat hcfg hact (by decide) rfl (by rw [hcatSz]; decide)
  apply rt_bin2num hcfg hact (by decide) rfl (by rw [hcatSz]; decide) (p3_fits_decode_le100 _ (by rw [hcatSz]; decide))
  rw [p3_wordBE_eq]
  exact runsTo_refl _

/-- **Certified `fn[51]` (`id=0x17`, `FS_WORD`, 15 steps):** squeezes the next 64-bit big-endian word
    from the SHA-256 digest-chain challenger (`p3FsWord`), refilling via `OP_SHA256` when `buf` is empty. -/
theorem cert_p3_fn51 :
    FnSpec p3FnOps_51 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 15 ∧
      ∃ (dig buf : ByteArray) (r : List ByteArray),
        (buf.size = 0 ∨ (8 ≤ buf.size ∧ buf.size ≤ 10000)) ∧
        sin = buf :: dig :: r ∧
        let res := p3FsWord dig buf
        sout = encodeScriptNum res.2.2 :: res.2.1 :: res.1 :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, dig, buf, r, hbuf, rfl, rfl⟩
  rcases hbuf with h0 | ⟨h8, hmax⟩
  · have hEmpty : buf = ByteArray.empty := p3_ba_eq_empty_of_size_zero h0
    subst hEmpty
    have hact1 : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
    have hbody : RunsTo 3
        { ops := p3FnOps_51, ip := 3, codeSep := cs,
          stack := ByteArray.empty :: dig :: r, altStack := altOut,
          controlStack := .cond true :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_51, ip := 6, codeSep := cs,
          stack := Sha256.sha256 dig :: Sha256.sha256 dig :: r, altStack := altOut,
          controlStack := .cond true :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by decide : 1 + (1 + (1 + 0)) = 3)
      apply rt_drop hact1 (by decide) rfl
      apply rt_sha256 hact1 (by decide) rfl
      apply rt_dup hact1 (by decide) rfl
      exact runsTo_refl _
    have hif : RunsTo 5
        { ops := p3FnOps_51, ip := 2, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) :: ByteArray.empty :: dig :: r,
          altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_51, ip := 7, codeSep := cs,
          stack := Sha256.sha256 dig :: Sha256.sha256 dig :: r,
          altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
      if_true_spec
        { ops := p3FnOps_51, ip := 2, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) :: ByteArray.empty :: dig :: r,
          altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        _ _ _ 6 3 rfl hact (by dsimp only; decide) rfl rfl p3_not_zero_toBool hbody rfl rfl (by dsimp only; decide) rfl rfl
    have htail := p3_fn51_tail tx idx cfg hcfg fnOut altOut cs ctrl hact (Sha256.sha256 dig) (Sha256.sha256 dig) r
      (by rw [p3_sha256_size]; omega) (by rw [p3_sha256_size]; omega)
    have hfs : p3FsWord dig ByteArray.empty =
        (Sha256.sha256 dig, (Sha256.sha256 dig).extract 0 ((Sha256.sha256 dig).size - 8),
         p3WordBE ((Sha256.sha256 dig).extract ((Sha256.sha256 dig).size - 8) (Sha256.sha256 dig).size)) := by
      simp [p3FsWord, ByteArray.empty, ByteArray.emptyWithCapacity, ByteArray.size]
    rw [hfs]
    apply rt_cast_cost (by decide : 1 + (1 + (5 + 8)) = 15)
    apply rt_size hact (by decide) rfl
    rw [show ByteArray.empty.data.size = 0 from rfl]
    apply rt_not hcfg hact (by decide) rfl (fitsNum_small 0 (by decide))
    exact runsTo_trans hif htail
  · have hne0 : (buf.size == 0) = false := by
      cases hsz : buf.size with
      | zero => omega
      | succ k => rfl
    have hif : RunsTo 5
        { ops := p3FnOps_51, ip := 2, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat buf.data.size == 0) = true then 1 else 0) :: buf :: dig :: r,
          altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_51, ip := 7, codeSep := cs,
          stack := buf :: dig :: r,
          altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
      if_false_spec _ _ _ 3 rfl hact (by show 2 + 1 + 3 < p3FnOps_51.size; decide) rfl rfl (by
        change 8 ≤ buf.data.size at h8
        rw [show buf.data.size = (buf.data.size - 1) + 1 from by omega]
        exact p3_not_succ_toBool (buf.data.size - 1))
        (fun k hk => by
          match k with
          | 0 => rfl
          | 1 => rfl
          | 2 => rfl
          | k + 3 => omega)
        rfl
    have htail := p3_fn51_tail tx idx cfg hcfg fnOut altOut cs ctrl hact buf dig r h8 hmax
    have hfs : p3FsWord dig buf =
        (dig, buf.extract 0 (buf.size - 8), p3WordBE (buf.extract (buf.size - 8) buf.size)) := by
      unfold p3FsWord; simp [hne0]
    rw [hfs]
    apply rt_cast_cost (by decide : 1 + (1 + (5 + 8)) = 15)
    apply rt_size hact (by decide) rfl
    apply rt_not hcfg hact (by decide) rfl (fitsNum_small _ (by change buf.size < _; omega))
    exact runsTo_trans hif htail

/-- **Certified `fn[83]` (`id=0x07`, `FS_FP`, 25 steps):** squeezes one `u64` via `fn[51]` (`0x17`),
    enforces `< P` via `fn[78]` (`0x14`) + `OP_LESSTHAN` + `OP_VERIFY`, and rotates `(rem, dig', w)`. -/
theorem cert_p3_fn83 :
    FnSpec p3FnOps_83 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 25 ∧
      ∃ (dig buf : ByteArray) (r : List ByteArray),
        (buf.size = 0 ∨ (8 ≤ buf.size ∧ buf.size ≤ 10000)) ∧
        p3FsFpValid dig buf ∧
        sin = buf :: dig :: r ∧
        let res := p3FsWord dig buf
        sout = res.2.1 :: res.1 :: encodeScriptNum res.2.2 :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, dig, buf, r, hbuf, hltP, rfl, rfl⟩
  have hfitW : FitsNum (p3FsWord dig buf).2.2 := by
    rcases hbuf with h0 | ⟨h8, _⟩
    · have hEmpty : buf = ByteArray.empty := p3_ba_eq_empty_of_size_zero h0
      subst hEmpty
      have hsz : ((Sha256.sha256 dig).extract ((Sha256.sha256 dig).size - 8) (Sha256.sha256 dig).size).size = 8 := by
        rw [ba_size_extract _ _ _ (by rw [p3_sha256_size]; omega), p3_sha256_size]; decide
      simpa [p3FsWord, ByteArray.size] using p3_wordBE_fits _ hsz
    · have hne0 : (buf.size == 0) = false := by cases h : buf.size with | zero => omega | succ _ => rfl
      have hsz : (buf.extract (buf.size - 8) buf.size).size = 8 := by
        rw [ba_size_extract _ _ _ (by omega)]; omega
      have : (p3FsWord dig buf).2.2 = p3WordBE (buf.extract (buf.size - 8) buf.size) := by
        unfold p3FsWord; simp [hne0]
      rw [this]; exact p3_wordBE_fits _ hsz
  have hltBool : decide ((p3FsWord dig buf).2.2 < P) = true := decide_eq_true hltP
  apply rt_cast_cost (by decide : 1 + (1 + 15 + (1 + (1 + 2 + (1 + (1 + (1 + (1 + 0))))))) = 25)
  apply rt_push (.direct 1) p3FnId_51 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn51 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_51) decode_p3FnBody_51
    ⟨hcfg, rfl, rfl, rfl, dig, buf, r, hbuf, rfl, rfl⟩
  apply rt_push (.direct 1) p3FnId_78 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn78 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_78) decode_p3FnBody_78
    ⟨hcfg, rfl, rfl, rfl, encodeScriptNum (p3FsWord dig buf).2.2,
      (p3FsWord dig buf).2.1 :: (p3FsWord dig buf).1 :: r, rfl, rfl⟩
  apply rt_lt hcfg hact (by decide) rfl hfitW p3_fits_P
  rw [hltBool]
  apply rt_verify hact (by decide) rfl (by decide)
  apply rt_rot hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  exact runsTo_refl _

/-- **Bidirectional soundness for `fn[83]` (`FS_FP`):** rejects every non-canonical squeezed word `≥ P`
    (terminates cleanly on `p3FnOps_83` iff `p3FsFpValid dig buf`). -/
theorem cert_p3_fn83_rejects_ge_P (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (dig buf : ByteArray) (r : List ByteArray)
    (hbuf : buf.size = 0 ∨ (8 ≤ buf.size ∧ buf.size ≤ 10000))
    (hge : ¬ p3FsFpValid dig buf) :
    ∃ stErr,
      RunsTo 23
        { ops := p3FnOps_83, ip := 0, codeSep := cs,
          stack := buf :: dig :: r, altStack := alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        stErr ∧ stErr.error = some .failedVerify := by
  have hfitW : FitsNum (p3FsWord dig buf).2.2 := by
    rcases hbuf with h0 | ⟨h8, _⟩
    · have hEmpty : buf = ByteArray.empty := p3_ba_eq_empty_of_size_zero h0
      subst hEmpty
      have hsz : ((Sha256.sha256 dig).extract ((Sha256.sha256 dig).size - 8) (Sha256.sha256 dig).size).size = 8 := by
        rw [ba_size_extract _ _ _ (by rw [p3_sha256_size]; omega), p3_sha256_size]; decide
      simpa [p3FsWord, ByteArray.size] using p3_wordBE_fits _ hsz
    · have hne0 : (buf.size == 0) = false := by cases h : buf.size with | zero => omega | succ _ => rfl
      have hsz : (buf.extract (buf.size - 8) buf.size).size = 8 := by
        rw [ba_size_extract _ _ _ (by omega)]; omega
      have : (p3FsWord dig buf).2.2 = p3WordBE (buf.extract (buf.size - 8) buf.size) := by
        unfold p3FsWord; simp [hne0]
      rw [this]; exact p3_wordBE_fits _ hsz
  have hltFalse : decide ((p3FsWord dig buf).2.2 < P) = false := decide_eq_false hge
  have hpre22 : RunsTo 22
      { ops := p3FnOps_83, ip := 0, codeSep := cs,
        stack := buf :: dig :: r, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_83, ip := 5, codeSep := cs,
        stack := encodeBool false :: encodeScriptNum (p3FsWord dig buf).2.2 ::
          (p3FsWord dig buf).2.1 :: (p3FsWord dig buf).1 :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + (1 + 15 + (1 + (1 + 2 + (1 + 0)))) = 22)
    apply rt_push (.direct 1) p3FnId_51 hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_p3_fn51 hact (by decide) rfl
      (p3FnLookup_of_hasTable htbl p3FnLookup_51) decode_p3FnBody_51
      ⟨hcfg, rfl, rfl, rfl, dig, buf, r, hbuf, rfl, rfl⟩
    apply rt_push (.direct 1) p3FnId_78 hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_p3_fn78 hact (by decide) rfl
      (p3FnLookup_of_hasTable htbl p3FnLookup_78) decode_p3FnBody_78
      ⟨hcfg, rfl, rfl, rfl, encodeScriptNum (p3FsWord dig buf).2.2,
        (p3FsWord dig buf).2.1 :: (p3FsWord dig buf).1 :: r, rfl, rfl⟩
    apply rt_lt hcfg hact (by decide) rfl hfitW p3_fits_P
    rw [hltFalse]
    exact runsTo_refl _
  let st5 : VmState :=
    { ops := p3FnOps_83, ip := 5, codeSep := cs,
      stack := encodeBool false :: encodeScriptNum (p3FsWord dig buf).2.2 ::
        (p3FsWord dig buf).2.1 :: (p3FsWord dig buf).1 :: r,
      altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  refine ⟨{ st5 with error := some .failedVerify },
    rt_cast_cost (by decide : 22 + 1 = 23) (runsTo_trans hpre22
      (runsTo_step_eq st5 _ .opVerify rfl (by dsimp [st5]; decide) rfl (by
        unfold stepOne stepActive; simp [st5, hact, encodeBool, toBool, toBoolBytes, fail]; decide))), rfl⟩

/-- **Certified `fn[58]` (`id=0x3b`, `FS_POW28`, 25 steps):** rolls nonce from depth `k`, hashes `dig || nonce`,
    squeezes the trailing 64-bit BE word, and verifies `w % 2^28 = 0` (`p3Pow28Valid`). -/
theorem cert_p3_fn58 :
    FnSpec p3FnOps_58 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 25 ∧
      ∃ (k : Nat) (dig nonce : ByteArray) (r r' : List ByteArray),
        k < 256 ^ 9 ∧ 1 ≤ k ∧ dig.size + nonce.size ≤ 10000 ∧
        removeAt k (dig :: r) = some (nonce, dig :: r') ∧
        p3Pow28Valid dig nonce ∧
        sin = encodeScriptNum (Int.ofNat k) :: dig :: r ∧
        let nxt := p3Pow28Next dig nonce
        sout = nxt.2 :: nxt.1 :: r') := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, k, dig, nonce, r, r', hkLt, _, hcatSz, hrem, hpow, rfl, rfl⟩
  let h := Sha256.sha256 (dig ++ nonce)
  have hhSz : h.size = 32 := p3_sha256_size _
  have hfsEq : p3FsWord h h = (h, h.extract 0 24, p3WordBE (h.extract 24 32)) := by
    unfold p3FsWord; simp [hhSz]
  have hfitW : FitsNum (p3WordBE (h.extract 24 32)) :=
    p3_wordBE_fits _ (by rw [ba_size_extract _ _ _ (by decide), hhSz]; decide)
  have hnnW : 0 ≤ p3WordBE (h.extract 24 32) := p3_wordBE_nonneg _
  have hmodEq : Int.tmod (p3WordBE (h.extract 24 32)) (Int.ofNat 268435456) = 0 := by
    rw [p3_tmod_nonneg _ _ hnnW (by decide)]
    exact hpow
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + 15 + (1 + (1 + (1 + (1 + 0))))))))) = 25)
  apply rt_roll hcfg hact (by decide) rfl
    (fitsNum_small k (by have : 256 ^ 9 < 256 ^ 10 := by decide
                         omega)) hrem
  apply rt_cat hcfg hact (by decide) rfl (by rw [ba_data_append, Array.size_append]; exact hcatSz)
  apply rt_sha256 hact (by decide) rfl
  apply rt_dup hact (by decide) rfl
  apply rt_push (.direct 1) p3FnId_51 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn51 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_51) decode_p3FnBody_51
    ⟨hcfg, rfl, rfl, rfl, h, h, r', Or.inr ⟨by omega, by omega⟩, rfl, rfl⟩
  rw [hfsEq]
  apply rt_push (.direct 4) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_268435456]
  apply rt_mod hcfg hact (by decide) rfl hfitW (fitsNum_small 268435456 (by decide)) (by decide)
    (by rw [hmodEq]; exact fitsNum_small 0 (by decide))
  rw [hmodEq]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_numEqVerify hcfg hact (by decide) rfl (fitsNum_small 0 (by decide)) (fitsNum_small 0 (by decide)) rfl
  exact runsTo_refl _

/-- **Bidirectional soundness for `fn[58]` (`FS_POW28`):** rejects every nonce failing `p3Pow28Valid`. -/
theorem cert_p3_fn58_rejects_invalid (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (k : Nat) (dig nonce : ByteArray) (r r' : List ByteArray)
    (hkLt : k < 256 ^ 9) (hcatSz : dig.size + nonce.size ≤ 10000)
    (hrem : removeAt k (dig :: r) = some (nonce, dig :: r'))
    (hbad : ¬ p3Pow28Valid dig nonce) :
    ∃ stErr,
      RunsTo 25
        { ops := p3FnOps_58, ip := 0, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat k) :: dig :: r, altStack := alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        stErr ∧ stErr.error = some .failedVerify := by
  let h := Sha256.sha256 (dig ++ nonce)
  have hhSz : h.size = 32 := p3_sha256_size _
  have hfsEq : p3FsWord h h = (h, h.extract 0 24, p3WordBE (h.extract 24 32)) := by
    unfold p3FsWord; simp [hhSz]
  have hfitW : FitsNum (p3WordBE (h.extract 24 32)) :=
    p3_wordBE_fits _ (by rw [ba_size_extract _ _ _ (by decide), hhSz]; decide)
  have hnnW : 0 ≤ p3WordBE (h.extract 24 32) := p3_wordBE_nonneg _
  have hmodEq : Int.tmod (p3WordBE (h.extract 24 32)) (Int.ofNat 268435456) =
      p3WordBE (h.extract 24 32) % 268435456 :=
    p3_tmod_nonneg _ _ hnnW (by decide)
  have hfitM : FitsNum (Int.tmod (p3WordBE (h.extract 24 32)) (Int.ofNat 268435456)) := by
    rw [hmodEq]
    have h0 : 0 ≤ p3WordBE (h.extract 24 32) % 268435456 := Int.emod_nonneg _ (by decide)
    have hlt : p3WordBE (h.extract 24 32) % 268435456 < 268435456 := Int.emod_lt_of_pos _ (by decide)
    exact fitsNum_of_nonneg_lt h0 hlt (by decide)
  have hne : (p3WordBE (h.extract 24 32) % 268435456 == 0) = false := by
    cases hb : (p3WordBE (h.extract 24 32) % 268435456 == 0)
    · rfl
    · exfalso; exact hbad (beq_iff_eq.mp hb)
  have hpre24 : RunsTo 24
      { ops := p3FnOps_58, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat k) :: dig :: r, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_58, ip := 9, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum (p3WordBE (h.extract 24 32) % 268435456) ::
          h.extract 0 24 :: h :: r',
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + 15 + (1 + (1 + (1 + 0)))))))) = 24)
    apply rt_roll hcfg hact (by decide) rfl
      (fitsNum_small k (by have : 256 ^ 9 < 256 ^ 10 := by decide
                           omega)) hrem
    apply rt_cat hcfg hact (by decide) rfl (by rw [ba_data_append, Array.size_append]; exact hcatSz)
    apply rt_sha256 hact (by decide) rfl
    apply rt_dup hact (by decide) rfl
    apply rt_push (.direct 1) p3FnId_51 hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_p3_fn51 hact (by decide) rfl
      (p3FnLookup_of_hasTable htbl p3FnLookup_51) decode_p3FnBody_51
      ⟨hcfg, rfl, rfl, rfl, h, h, r', Or.inr ⟨by omega, by omega⟩, rfl, rfl⟩
    rw [hfsEq]
    apply rt_push (.direct 4) _ hcfg hact (by decide) rfl (by decide) (by decide)
    rw [p3_enc_268435456]
    apply rt_mod hcfg hact (by decide) rfl hfitW (fitsNum_small 268435456 (by decide)) (by decide) hfitM
    rw [hmodEq]
    apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
    exact runsTo_refl _
  let st9 : VmState :=
    { ops := p3FnOps_58, ip := 9, codeSep := cs,
      stack := encodeScriptNum 0 :: encodeScriptNum (p3WordBE (h.extract 24 32) % 268435456) ::
        h.extract 0 24 :: h :: r',
      altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  refine ⟨{ st9 with error := some .failedVerify },
    rt_cast_cost (by decide : 24 + 1 = 25) (runsTo_trans hpre24
      (runsTo_step_eq st9 _ .opNumEqualVerify rfl (by dsimp [st9]; decide) rfl (by
        unfold stepOne stepActive
        have hfit0 : FitsNum 0 := fitsNum_small 0 (by decide)
        have hfitM' : FitsNum (p3WordBE (h.extract 24 32) % 268435456) := by rw [← hmodEq]; exact hfitM
        simp only [st9, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          decodeNum_okCfg_encode hcfg hfit0, decodeNum_okCfg_encode hcfg hfitM', hne, fail]))), rfl⟩

/-! ## Section 3: Merkle Cap-5 Verification (`fn[25]`, `fn[15]`, `fn[61]`) -/

private theorem p3_merkle_half_step (ops : Array Opcode) (ip0 : Nat)
    (hsz : ip0 + 17 ≤ ops.size)
    (h0 : ops[ip0]'(by omega) = .opFromAltStack)
    (h1 : ops[ip0 + 1]'(by omega) = .opDup)
    (h2 : ops[ip0 + 2]'(by omega) = .opSmallInt 2)
    (h3 : ops[ip0 + 3]'(by omega) = .opMod)
    (h4 : ops[ip0 + 4]'(by omega) = .opSwap)
    (h5 : ops[ip0 + 5]'(by omega) = .opSmallInt 1)
    (h6 : ops[ip0 + 6]'(by omega) = .opRShiftNum)
    (h7 : ops[ip0 + 7]'(by omega) = .opFromAltStack)
    (h8 : ops[ip0 + 8]'(by omega) = .push (.direct 1) (ByteArray.mk #[0x20]))
    (h9 : ops[ip0 + 9]'(by omega) = .opSplit)
    (h10 : ops[ip0 + 10]'(by omega) = .opToAltStack)
    (h11 : ops[ip0 + 11]'(by omega) = .opSwap)
    (h12 : ops[ip0 + 12]'(by omega) = .opToAltStack)
    (h13 : ops[ip0 + 13]'(by omega) = .opSwap)
    (h14 : ops[ip0 + 14]'(by omega) = .opRoll)
    (h15 : ops[ip0 + 15]'(by omega) = .opCat)
    (h16 : ops[ip0 + 16]'(by omega) = .opSha256)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (mIdx : Nat) (node path : ByteArray) (r : List ByteArray)
    (hmLt : mIdx < 256 ^ 9) (hnSz : node.size = 32) (hpSz : 32 ≤ path.size) :
    RunsTo 17
      { ops := ops, ip := ip0, codeSep := cs,
        stack := node :: r, altStack := encodeScriptNum (Int.ofNat mIdx) :: path :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := ops, ip := ip0 + 17, codeSep := cs,
        stack := p3MerkleStep mIdx node (path.extract 0 32) :: r,
        altStack := encodeScriptNum (Int.ofNat (mIdx / 2)) :: path.extract 32 path.size :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hfitM : FitsNum (Int.ofNat mIdx) := fitsNum_small mIdx (by have : 256 ^ 9 < 256 ^ 10 := by decide
                                                                  omega)
  have hmodEq : Int.tmod (Int.ofNat mIdx) (Int.ofNat 2) = Int.ofNat (mIdx % 2) := by
    rw [p3_tmod_nonneg (Int.ofNat mIdx) (Int.ofNat 2) (Int.ofNat_zero_le _) (by decide)]; rfl
  have hfitBit : FitsNum (Int.ofNat (mIdx % 2)) := fitsNum_small (mIdx % 2) (by
    have : mIdx % 2 < 2 := Nat.mod_lt _ (by decide)
    have : 2 < 256 ^ 10 := by decide
    omega)
  have hfitHalf : FitsNum (Int.ofNat (mIdx / 2)) := fitsNum_small (mIdx / 2) (by
    have : mIdx / 2 ≤ mIdx := Nat.div_le_self _ _
    have : 256 ^ 9 < 256 ^ 10 := by decide
    omega)
  have hs0Sz : (path.extract 0 32).data.size = 32 := by
    change (path.extract 0 32).size = 32; rw [ba_size_extract _ _ _ (by decide)]; omega
  have hpre14 : RunsTo 14
      { ops := ops, ip := ip0, codeSep := cs,
        stack := node :: r, altStack := encodeScriptNum (Int.ofNat mIdx) :: path :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := ops, ip := ip0 + 14, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (mIdx % 2)) :: path.extract 0 32 :: node :: r,
        altStack := encodeScriptNum (Int.ofNat (mIdx / 2)) :: path.extract 32 path.size :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) = 14)
    apply rt_fromAlt hact (by omega) h0
    apply rt_dup hact (by omega) (by simpa [Nat.add_assoc] using h1)
    apply rt_smallInt 2 hact (by omega) (by simpa [Nat.add_assoc] using h2)
    apply rt_mod hcfg hact (by omega) (by simpa [Nat.add_assoc] using h3)
      hfitM (fitsNum_small 2 (by decide)) (by decide) (by rw [hmodEq]; exact hfitBit)
    rw [hmodEq]
    apply rt_swap hact (by omega) (by simpa [Nat.add_assoc] using h4)
    apply rt_smallInt 1 hact (by omega) (by simpa [Nat.add_assoc] using h5)
    apply rt_rshift hcfg hact (by omega) (by simpa [Nat.add_assoc] using h6)
      hfitM (fitsNum_small 1 (by decide)) (Int.ofNat_zero_le mIdx) (by rw [p3_fdiv2_ofNat]; exact hfitHalf)
    rw [p3_fdiv2_ofNat]
    apply rt_fromAlt hact (by omega) (by simpa [Nat.add_assoc] using h7)
    apply rt_push (.direct 1) _ hcfg hact (by omega) (by simpa [Nat.add_assoc] using h8) (by decide) (by decide)
    rw [p3_enc_32]
    apply rt_split hcfg hact (by omega) (by simpa [Nat.add_assoc] using h9) (fitsNum_small 32 (by decide)) hpSz
    apply rt_toAlt hact (by omega) (by simpa [Nat.add_assoc] using h10)
    apply rt_swap hact (by omega) (by simpa [Nat.add_assoc] using h11)
    apply rt_toAlt hact (by omega) (by simpa [Nat.add_assoc] using h12)
    apply rt_swap hact (by omega) (by simpa [Nat.add_assoc] using h13)
    rw [show ip0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = ip0 + 14 from by omega]
    exact runsTo_refl _
  apply rt_cast_cost (by decide : 14 + (1 + (1 + (1 + 0))) = 17)
  refine runsTo_trans hpre14 ?_
  have hbit : mIdx % 2 = 0 ∨ mIdx % 2 = 1 := by omega
  rcases hbit with hb0 | hb1
  · rw [hb0]
    unfold p3MerkleStep; simp only [hb0, ↓reduceIte]
    apply rt_roll hcfg hact (by omega) (by simpa [Nat.add_assoc] using h14)
      (fitsNum_small 0 (by decide)) (item := path.extract 0 32) (r' := node :: r) rfl
    apply rt_cat hcfg hact (by omega) (by simpa [Nat.add_assoc] using h15)
      (by rw [ba_data_append, Array.size_append, hs0Sz]; change node.size + 32 ≤ 10000; omega)
    apply rt_sha256 hact (by omega) (by simpa [Nat.add_assoc] using h16)
    rw [show ip0 + 14 + 1 + 1 + 1 = ip0 + 17 from by omega]
    exact runsTo_refl _
  · rw [hb1]
    unfold p3MerkleStep; simp only [hb1, Nat.one_ne_zero, ↓reduceIte]
    apply rt_roll hcfg hact (by omega) (by simpa [Nat.add_assoc] using h14)
      (fitsNum_small 1 (by decide)) (item := node) (r' := path.extract 0 32 :: r) rfl
    apply rt_cat hcfg hact (by omega) (by simpa [Nat.add_assoc] using h15)
      (by rw [ba_data_append, Array.size_append, hs0Sz]; change 32 + node.size ≤ 10000; omega)
    apply rt_sha256 hact (by omega) (by simpa [Nat.add_assoc] using h16)
    rw [show ip0 + 14 + 1 + 1 + 1 = ip0 + 17 from by omega]
    exact runsTo_refl _

/-- **Certified `fn[25]` (`id=0x18`, `MERKLE_2STEP`, 41 steps):** climbs two SHA-256 Merkle levels
    (`p3Merkle2Step`), consuming 64 bytes of sibling path. -/
theorem cert_p3_fn25 :
    FnSpec p3FnOps_25 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 41 ∧
      ∃ (mIdx : Nat) (node path : ByteArray) (r : List ByteArray),
        mIdx < 256 ^ 9 ∧ node.size = 32 ∧ 64 ≤ path.size ∧
        sin = path :: node :: encodeScriptNum (Int.ofNat mIdx) :: r ∧
        let res := p3Merkle2Step mIdx node path
        sout = res.2.2 :: res.2.1 :: encodeScriptNum (Int.ofNat res.1) :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, mIdx, node, path, r, hmLt, hnSz, hpSz, rfl, rfl⟩
  have h1 := p3_merkle_half_step p3FnOps_25 3 (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    tx idx cfg hcfg fnOut altOut cs ctrl hact mIdx node path r hmLt hnSz (by omega)
  have hp1Sz : 32 ≤ (path.extract 32 path.size).size := by
    rw [ba_size_extract _ _ _ (by omega)]; omega
  have h2 := p3_merkle_half_step p3FnOps_25 20 (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    tx idx cfg hcfg fnOut altOut cs ctrl hact (mIdx / 2)
    (p3MerkleStep mIdx node (path.extract 0 32)) (path.extract 32 path.size) r
    (by have : mIdx / 2 ≤ mIdx := Nat.div_le_self _ _; omega) (p3_sha256_size _) hp1Sz
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (17 + (17 + (1 + (1 + (1 + (1 + 0)))))))) = 41)
  apply rt_toAlt hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_toAlt hact (by decide) rfl
  apply runsTo_trans h1
  apply runsTo_trans h2
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  exact runsTo_refl _

private theorem p3_fn15_lt (i : Nat) (hi : i < 61) : i < p3FnOps_15.size := by
  rw [p3FnOps_15_size]; exact hi

private theorem p3MerkleClimbPairs_succ (k mIdx : Nat) (node path : ByteArray) :
    p3MerkleClimbPairs (k + 1) mIdx node path =
      let r := p3Merkle2Step mIdx node path
      p3MerkleClimbPairs k r.1 r.2.1 r.2.2 := rfl

private theorem p3Merkle2Step_sizes (mIdx : Nat) (node path : ByteArray) (hp : 64 ≤ path.size) :
    (p3Merkle2Step mIdx node path).1 = mIdx / 4 ∧
    (p3Merkle2Step mIdx node path).2.1.size = 32 ∧
    (p3Merkle2Step mIdx node path).2.2.size = path.size - 64 := by
  unfold p3Merkle2Step
  refine ⟨Nat.div_div_eq_div_mul mIdx 2 2, p3_sha256_size _, ?_⟩
  have hp1 : (path.extract 32 path.size).size = path.size - 32 := by
    rw [ba_size_extract _ _ _ (by omega)]; omega
  rw [ba_size_extract _ _ _ (by rw [hp1]; omega), hp1]; omega

private theorem p3_fn15_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true) :
    ∀ (k mIdx : Nat) (node path : ByteArray) (r : List ByteArray),
      1 ≤ k → k < 256 ^ 9 → mIdx < 256 ^ 9 → node.size = 32 → 128 * k ≤ path.size →
      RunsTo (92 * k)
        { ops := p3FnOps_15, ip := 29, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat k) :: path :: node :: encodeScriptNum (Int.ofNat mIdx) :: r,
          altStack := alt, controlStack := .loop 28 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_15, ip := 39, codeSep := cs,
          stack := let res := p3MerkleClimbPairs (2 * k) mIdx node path
                   encodeScriptNum 0 :: res.2.2 :: res.2.1 :: encodeScriptNum (Int.ofNat res.1) :: r,
          altStack := alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 28 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hop38 : p3FnOps_15[38]'(p3_fn15_lt 38 (by decide)) = .opUntil := p3Fn15_op_c0 38 (by decide)
  intro k
  induction k with
  | zero => intro _ _ _ _ h1; omega
  | succ m ih =>
    intro mIdx node path r _ hmLt hIdxLt hnSz hpSz
    let r1 := p3Merkle2Step mIdx node path
    have hr1 := p3Merkle2Step_sizes mIdx node path (by omega)
    have hr1_1 : r1.1 = mIdx / 4 := hr1.1
    have hr1_s : r1.2.2.size = path.size - 64 := hr1.2.2
    let r2 := p3Merkle2Step r1.1 r1.2.1 r1.2.2
    have hr2 := p3Merkle2Step_sizes r1.1 r1.2.1 r1.2.2 (by omega)
    have hr2_1 : r2.1 = r1.1 / 4 := hr2.1
    have hr2_s : r2.2.2.size = r1.2.2.size - 64 := hr2.2.2
    have hsub : Int.ofNat (m + 1) - 1 = Int.ofNat m := by simp only [Int.ofNat_eq_coe]; omega
    have hfitM1 : FitsNum (Int.ofNat (m + 1)) := fitsNum_small _ (by have : 256 ^ 9 < 256 ^ 10 := by decide
                                                                     omega)
    have hfitM : FitsNum (Int.ofNat m) := fitsNum_small m (by have : 256 ^ 9 < 256 ^ 10 := by decide
                                                              omega)
    have hstep : RunsTo 91
        { ops := p3FnOps_15, ip := 29, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (m + 1)) :: path :: node :: encodeScriptNum (Int.ofNat mIdx) :: r,
          altStack := alt, controlStack := .loop 28 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_15, ip := 38, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat m == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat m) :: r2.2.2 :: r2.2.1 :: encodeScriptNum (Int.ofNat r2.1) :: r,
          altStack := alt, controlStack := .loop 28 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by decide : 1 + (1 + (1 + 41 + (1 + (1 + 41 + (1 + (1 + (1 + (1 + 0)))))))) = 91)
      apply rt_toAlt hact1 (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 29 (by decide))
      apply rt_push (.direct 1) p3FnId_25 hcfg hact1 (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 30 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_p3_fn25 hact1 (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 31 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_25) decode_p3FnBody_25
        ⟨hcfg, rfl, rfl, rfl, mIdx, node, path, r, hIdxLt, hnSz, by omega, rfl, rfl⟩
      apply rt_push (.direct 1) p3FnId_25 hcfg hact1 (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 32 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_p3_fn25 hact1 (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 33 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_25) decode_p3FnBody_25
        ⟨hcfg, rfl, rfl, rfl, r1.1, r1.2.1, r1.2.2, r, by omega, hr1.2.1, by omega, rfl, rfl⟩
      apply rt_fromAlt hact1 (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 34 (by decide))
      apply rt_1sub hcfg hact1 (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 35 (by decide)) hfitM1 (by rw [hsub]; exact hfitM)
      rw [hsub]
      apply rt_dup hact1 (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 36 (by decide))
      apply rt_not hcfg hact1 (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 37 (by decide)) hfitM
      exact runsTo_refl _
    cases m with
    | zero =>
      have hexit : RunsTo 1
          { ops := p3FnOps_15, ip := 38, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat 0) :: r2.2.2 :: r2.2.1 :: encodeScriptNum (Int.ofNat r2.1) :: r,
            altStack := alt, controlStack := .loop 28 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := p3FnOps_15, ip := 39, codeSep := cs,
            stack := encodeScriptNum 0 :: r2.2.2 :: r2.2.1 :: encodeScriptNum (Int.ofNat r2.1) :: r,
            altStack := alt, controlStack := ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        runsTo_until_exit _ 28 ctrl _ _ rfl hact (p3_fn15_lt 38 (by decide)) hop38 rfl rfl p3_not_zero_toBool
      have hclim : p3MerkleClimbPairs (2 * 1) mIdx node path = r2 := rfl
      rw [hclim]
      exact rt_cast_cost (by decide : 91 + 1 = 92 * 1) (runsTo_trans hstep hexit)
    | succ m' =>
      have hcont : RunsTo 1
          { ops := p3FnOps_15, ip := 38, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (m' + 1) == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat (m' + 1)) :: r2.2.2 :: r2.2.1 :: encodeScriptNum (Int.ofNat r2.1) :: r,
            altStack := alt, controlStack := .loop 28 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := p3FnOps_15, ip := 29, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat (m' + 1)) :: r2.2.2 :: r2.2.1 :: encodeScriptNum (Int.ofNat r2.1) :: r,
            altStack := alt, controlStack := .loop 28 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        runsTo_until_continue _ 28 ctrl _ _ rfl hact (p3_fn15_lt 38 (by decide)) hop38 rfl rfl (p3_not_succ_toBool m')
      have hrest := ih r2.1 r2.2.1 r2.2.2 r (by omega) (by omega) (by omega) hr2.2.1 (by omega)
      have hclim : p3MerkleClimbPairs (2 * (m' + 1 + 1)) mIdx node path =
          p3MerkleClimbPairs (2 * (m' + 1)) r2.1 r2.2.1 r2.2.2 := by
        rw [show 2 * (m' + 1 + 1) = (2 * (m' + 1) + 1) + 1 from by omega]
        rw [p3MerkleClimbPairs_succ, p3MerkleClimbPairs_succ]
      rw [hclim]
      exact rt_cast_cost (by omega : 91 + (1 + 92 * (m' + 1)) = 92 * (m' + 1 + 1))
        (runsTo_trans hstep (runsTo_trans hcont hrest))

private theorem p3_fn15_prefix (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (nPairs idxOff idxShift capOff qIdx : Nat) (capBytes proofs leaves : ByteArray) (r : List ByteArray)
    (hnOdd : nPairs = 2 * (nPairs / 2) + 1) (hnLt : nPairs < 256 ^ 6)
    (hOffLt : idxOff < 256 ^ 8) (hShLt : idxShift < 64) (hqLt : qIdx < 256 ^ 8)
    (hLeaves : 32 ≤ leaves.size) (hProofs : nPairs * 64 ≤ proofs.size) :
    RunsTo 29
      { ops := p3FnOps_15, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat nPairs) :: encodeScriptNum (Int.ofNat idxOff) ::
          encodeScriptNum (Int.ofNat idxShift) :: encodeScriptNum (Int.ofNat capOff) ::
          capBytes :: proofs :: leaves :: encodeScriptNum (Int.ofNat qIdx) :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_15, ip := 29, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (nPairs / 2)) ::
          proofs.extract 0 (nPairs * 64) :: leaves.extract 0 32 ::
          encodeScriptNum (Int.ofNat (qIdx / 2 ^ idxShift + idxOff)) ::
          proofs.extract (nPairs * 64) proofs.size :: leaves.extract 32 leaves.size ::
          encodeScriptNum (Int.ofNat capOff) :: capBytes :: encodeScriptNum (Int.ofNat qIdx) :: r,
        altStack := alt, controlStack := .loop 28 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hfitQ : FitsNum (Int.ofNat qIdx) := fitsNum_small _ (by have : 256 ^ 8 < 256 ^ 10 := by decide
                                                               omega)
  have hfitSh : FitsNum (Int.ofNat idxShift) := fitsNum_small _ (by have : 64 < 256 ^ 10 := by decide
                                                                    omega)
  have hfitShQ : FitsNum (Int.ofNat (qIdx / 2 ^ idxShift)) := fitsNum_small _ (by
    have : qIdx / 2 ^ idxShift ≤ qIdx := Nat.div_le_self _ _
    have : 256 ^ 8 < 256 ^ 10 := by decide
    omega)
  have hfitOff : FitsNum (Int.ofNat idxOff) := fitsNum_small _ (by have : 256 ^ 8 < 256 ^ 10 := by decide
                                                                   omega)
  have hfitIdx0 : FitsNum (Int.ofNat (qIdx / 2 ^ idxShift + idxOff)) := fitsNum_small _ (by
    have : qIdx / 2 ^ idxShift ≤ qIdx := Nat.div_le_self _ _
    have : 256 ^ 8 + 256 ^ 8 < 256 ^ 10 := by decide
    omega)
  have hfitN : FitsNum (Int.ofNat nPairs) := fitsNum_small _ (by have : 256 ^ 6 < 256 ^ 10 := by decide
                                                                 omega)
  have hfitN64 : FitsNum (Int.ofNat (nPairs * 64)) := fitsNum_small _ (by
    have : 256 ^ 6 * 64 < 256 ^ 10 := by decide
    omega)
  have hfitHalf : FitsNum (Int.ofNat (nPairs / 2)) := fitsNum_small _ (by
    have : nPairs / 2 ≤ nPairs := Nat.div_le_self _ _
    have : 256 ^ 6 < 256 ^ 10 := by decide
    omega)
  have _ := hnOdd
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))))))))))))))))))))) = 29)
  apply rt_smallInt 6 hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 0 (by decide))
  apply rt_roll hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 1 (by decide)) (fitsNum_small 6 (by decide)) (item := leaves) rfl
  apply rt_push (.direct 1) _ hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 2 (by decide)) (by decide) (by decide)
  rw [p3_enc_32]
  apply rt_split hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 3 (by decide)) (fitsNum_small 32 (by decide)) hLeaves
  apply rt_smallInt 8 hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 4 (by decide))
  apply rt_pick hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 5 (by decide)) (fitsNum_small 8 (by decide)) (item := encodeScriptNum (Int.ofNat qIdx)) rfl
  apply rt_smallInt 5 hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 6 (by decide))
  apply rt_roll hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 7 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum (Int.ofNat idxShift)) rfl
  apply rt_rshift hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 8 (by decide)) hfitQ hfitSh (Int.ofNat_zero_le qIdx)
    (by rw [p3_fdiv_ofNat]; exact hfitShQ)
  rw [p3_fdiv_ofNat]
  apply rt_smallInt 4 hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 9 (by decide))
  apply rt_roll hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 10 (by decide)) (fitsNum_small 4 (by decide)) (item := encodeScriptNum (Int.ofNat idxOff)) rfl
  apply rt_add hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 11 (by decide)) hfitShQ hfitOff
    (by change FitsNum (Int.ofNat (qIdx / 2 ^ idxShift + idxOff)); exact hfitIdx0)
  rw [show Int.ofNat (qIdx / 2 ^ idxShift) + Int.ofNat idxOff = Int.ofNat (qIdx / 2 ^ idxShift + idxOff) from rfl]
  apply rt_smallInt 6 hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 12 (by decide))
  apply rt_roll hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 13 (by decide)) (fitsNum_small 6 (by decide)) (item := proofs) rfl
  apply rt_smallInt 4 hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 14 (by decide))
  apply rt_pick hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 15 (by decide)) (fitsNum_small 4 (by decide)) (item := encodeScriptNum (Int.ofNat nPairs)) rfl
  apply rt_push (.direct 1) _ hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 16 (by decide)) (by decide) (by decide)
  rw [p3_enc_64]
  apply rt_mul hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 17 (by decide)) hfitN (fitsNum_small 64 (by decide))
    (by change FitsNum (Int.ofNat (nPairs * 64)); exact hfitN64)
  rw [show Int.ofNat nPairs * Int.ofNat 64 = Int.ofNat (nPairs * 64) from rfl]
  apply rt_split hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 18 (by decide)) hfitN64 hProofs
  apply rt_rot hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 19 (by decide))
  apply rt_smallInt 4 hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 20 (by decide))
  apply rt_roll hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 21 (by decide)) (fitsNum_small 4 (by decide)) (item := leaves.extract 0 32) rfl
  apply rt_smallInt 3 hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 22 (by decide))
  apply rt_roll hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 23 (by decide)) (fitsNum_small 3 (by decide)) (item := proofs.extract 0 (nPairs * 64)) rfl
  apply rt_smallInt 5 hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 24 (by decide))
  apply rt_roll hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 25 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum (Int.ofNat nPairs)) rfl
  apply rt_smallInt 1 hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 26 (by decide))
  apply rt_rshift hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 27 (by decide)) hfitN (fitsNum_small 1 (by decide)) (Int.ofNat_zero_le nPairs)
    (by rw [p3_fdiv2_ofNat]; exact hfitHalf)
  rw [p3_fdiv2_ofNat]
  exact runsTo_begin _ rfl hact (p3_fn15_lt 28 (by decide)) (p3Fn15_op_c0 28 (by decide))

private theorem p3_fn15_suffix (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (idxMid : Nat) (nodeMid pathMid proofsRem leavesRem capBytes : ByteArray)
    (capOff qIdx : Nat) (r : List ByteArray)
    (hIdxLt : idxMid < 256 ^ 9) (hnSz : nodeMid.size = 32) (hpSz : pathMid.size = 64)
    (hCapOff : capOff < 256 ^ 8)
    (hCapGe : 32 ≤ (p3Merkle2Step idxMid nodeMid pathMid).1)
    (hCapBounds : capOff + ((p3Merkle2Step idxMid nodeMid pathMid).1 - 32) * 32 + 32 ≤ capBytes.size)
    (hCapEq : (p3Merkle2Step idxMid nodeMid pathMid).2.1 =
      (capBytes.extract (capOff + ((p3Merkle2Step idxMid nodeMid pathMid).1 - 32) * 32) capBytes.size).extract 0 32) :
    RunsTo 63
      { ops := p3FnOps_15, ip := 39, codeSep := cs,
        stack := encodeScriptNum 0 :: pathMid :: nodeMid :: encodeScriptNum (Int.ofNat idxMid) ::
          proofsRem :: leavesRem :: encodeScriptNum (Int.ofNat capOff) :: capBytes ::
          encodeScriptNum (Int.ofNat qIdx) :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_15, ip := p3FnOps_15.size, codeSep := cs,
        stack := proofsRem :: leavesRem :: encodeScriptNum (Int.ofNat qIdx) :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let rf := p3Merkle2Step idxMid nodeMid pathMid
  have hrf := p3Merkle2Step_sizes idxMid nodeMid pathMid (by omega)
  have hrf1 : rf.1 = idxMid / 4 := hrf.1
  have hrfS : rf.2.2.size = pathMid.size - 64 := hrf.2.2
  have hpathEmpty : rf.2.2 = ByteArray.empty := p3_ba_eq_empty_of_size_zero (by change rf.2.2.size = 0; omega)
  have hfitIdxF : FitsNum (Int.ofNat rf.1) := fitsNum_small rf.1 (by have : 256 ^ 9 < 256 ^ 10 := by decide
                                                                     omega)
  have hsub32 : Int.ofNat rf.1 - Int.ofNat 32 = Int.ofNat (rf.1 - 32) := by
    simp only [Int.ofNat_eq_coe]; change ((rf.1 : Int) - 32 = ((rf.1 - 32 : Nat) : Int)); omega
  have hfitSub : FitsNum (Int.ofNat (rf.1 - 32)) := fitsNum_small (rf.1 - 32) (by
    have : 256 ^ 9 < 256 ^ 10 := by decide
    omega)
  have hfitMul : FitsNum (Int.ofNat ((rf.1 - 32) * 32)) := fitsNum_small _ (by
    have : rf.1 ≤ idxMid := by omega
    have : 256 ^ 9 * 32 < 256 ^ 10 := by decide
    omega)
  have hfitCapOff : FitsNum (Int.ofNat capOff) := fitsNum_small _ (by have : 256 ^ 8 < 256 ^ 10 := by decide
                                                                      omega)
  have hfitOff : FitsNum (Int.ofNat (capOff + (rf.1 - 32) * 32)) := fitsNum_small _ (by
    have : rf.1 ≤ idxMid := by omega
    have : 256 ^ 8 + 256 ^ 9 * 32 < 256 ^ 10 := by decide
    omega)
  have hremCapSz : 32 ≤ (capBytes.extract (capOff + (rf.1 - 32) * 32) capBytes.size).size := by
    rw [ba_size_extract _ _ _ (by change capOff + (rf.1 - 32) * 32 ≤ capBytes.size; omega)]
    change min capBytes.size capBytes.size - (capOff + (rf.1 - 32) * 32) ≥ 32; omega
  apply rt_cast_cost (by decide : 1 + (1 + (1 + 41 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))) = 63)
  apply rt_drop hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c0 39 (by decide))
  apply rt_push (.direct 1) p3FnId_25 hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 0 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn25 hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 1 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_25) decode_p3FnBody_25
    ⟨hcfg, rfl, rfl, rfl, idxMid, nodeMid, pathMid,
      proofsRem :: leavesRem :: encodeScriptNum (Int.ofNat capOff) :: capBytes :: encodeScriptNum (Int.ofNat qIdx) :: r,
      hIdxLt, hnSz, by omega, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 2 (by decide)) (by decide) (by decide)
  apply rt_eqVerify hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 3 (by decide)) hpathEmpty
  apply rt_smallInt 5 hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 4 (by decide))
  apply rt_roll hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 5 (by decide)) (fitsNum_small 5 (by decide)) (item := capBytes) rfl
  apply rt_rot hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 6 (by decide))
  apply rt_smallInt 5 hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 7 (by decide))
  apply rt_roll hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 8 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum (Int.ofNat capOff)) rfl
  apply rt_swap hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 9 (by decide))
  apply rt_push (.direct 1) _ hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 10 (by decide)) (by decide) (by decide)
  rw [p3_enc_32]
  apply rt_sub hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 11 (by decide)) hfitIdxF (fitsNum_small 32 (by decide))
    (by rw [hsub32]; exact hfitSub)
  rw [hsub32]
  apply rt_push (.direct 1) _ hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 12 (by decide)) (by decide) (by decide)
  rw [p3_enc_32]
  apply rt_mul hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 13 (by decide)) hfitSub (fitsNum_small 32 (by decide))
    (by change FitsNum (Int.ofNat ((rf.1 - 32) * 32)); exact hfitMul)
  rw [show Int.ofNat (rf.1 - 32) * Int.ofNat 32 = Int.ofNat ((rf.1 - 32) * 32) from rfl]
  apply rt_add hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 14 (by decide)) hfitCapOff hfitMul
    (by change FitsNum (Int.ofNat (capOff + (rf.1 - 32) * 32)); exact hfitOff)
  rw [show Int.ofNat capOff + Int.ofNat ((rf.1 - 32) * 32) = Int.ofNat (capOff + (rf.1 - 32) * 32) from rfl]
  apply rt_split hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 15 (by decide)) hfitOff (by change capOff + (rf.1 - 32) * 32 ≤ capBytes.size; omega)
  apply rt_nip hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 16 (by decide))
  apply rt_push (.direct 1) _ hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 17 (by decide)) (by decide) (by decide)
  rw [p3_enc_32]
  apply rt_split hcfg hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 18 (by decide)) (fitsNum_small 32 (by decide)) hremCapSz
  apply rt_drop hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 19 (by decide))
  apply rt_eqVerify hact (p3_fn15_lt _ (by decide)) (p3Fn15_op_c1 20 (by decide)) hCapEq
  exact runsTo_refl _

private theorem p3MerkleClimbPairs_sizes :
    ∀ (steps mIdx : Nat) (node path : ByteArray),
      node.size = 32 → 64 * steps ≤ path.size →
      (p3MerkleClimbPairs steps mIdx node path).1 ≤ mIdx ∧
      (p3MerkleClimbPairs steps mIdx node path).2.1.size = 32 ∧
      (p3MerkleClimbPairs steps mIdx node path).2.2.size = path.size - 64 * steps
  | 0, mIdx, node, path, hn, _ => ⟨Nat.le_refl _, hn, by simp [p3MerkleClimbPairs]⟩
  | k + 1, mIdx, node, path, hn, hp => by
    rw [p3MerkleClimbPairs_succ]
    have h1 := p3Merkle2Step_sizes mIdx node path (by omega)
    have h1_1 : (p3Merkle2Step mIdx node path).1 = mIdx / 4 := h1.1
    have h1_s : (p3Merkle2Step mIdx node path).2.2.size = path.size - 64 := h1.2.2
    have ih := p3MerkleClimbPairs_sizes k (p3Merkle2Step mIdx node path).1
      (p3Merkle2Step mIdx node path).2.1 (p3Merkle2Step mIdx node path).2.2 h1.2.1 (by omega)
    exact ⟨Nat.le_trans ih.1 (by omega), ih.2.1, by rw [ih.2.2, h1_s]; omega⟩

private theorem p3MerkleClimbPairs_add :
    ∀ (a b mIdx : Nat) (node path : ByteArray),
      p3MerkleClimbPairs (a + b) mIdx node path =
        let r := p3MerkleClimbPairs a mIdx node path
        p3MerkleClimbPairs b r.1 r.2.1 r.2.2
  | 0, b, mIdx, node, path => by simp [p3MerkleClimbPairs]
  | a + 1, b, mIdx, node, path => by
    rw [Nat.succ_add, p3MerkleClimbPairs_succ, p3MerkleClimbPairs_succ]
    exact p3MerkleClimbPairs_add a b _ _ _

/-- **Certified `fn[15]` (`id=0x41`, `MERKLE_CAP5_PATH`, `92 + 92 * k` steps):**
    verifies a complete Merkle cap-5 authentication path of `2 * (2 * k + 1)` SHA-256 levels
    against the 32-entry cap slice inside `capBytes` at byte offset `capOff`. -/
theorem cert_p3_fn15 :
    FnSpec p3FnOps_15 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k idxOff idxShift capOff qIdx : Nat) (capBytes proofs leaves : ByteArray) (r : List ByteArray),
        let nPairs := 2 * k + 1
        let idx0 := qIdx / 2 ^ idxShift + idxOff
        let final := p3MerkleClimbPairs nPairs idx0 (leaves.extract 0 32) (proofs.extract 0 (nPairs * 64))
        cost = 92 + 92 * k ∧
        1 ≤ k ∧ nPairs < 256 ^ 6 ∧
        idxOff < 256 ^ 8 ∧ idxShift < 64 ∧ capOff < 256 ^ 8 ∧ qIdx < 256 ^ 8 ∧
        32 ≤ leaves.size ∧ nPairs * 64 ≤ proofs.size ∧
        32 ≤ final.1 ∧
        capOff + (final.1 - 32) * 32 + 32 ≤ capBytes.size ∧
        final.2.1 = (capBytes.extract (capOff + (final.1 - 32) * 32) capBytes.size).extract 0 32 ∧
        sin = encodeScriptNum (Int.ofNat nPairs) :: encodeScriptNum (Int.ofNat idxOff) ::
          encodeScriptNum (Int.ofNat idxShift) :: encodeScriptNum (Int.ofNat capOff) ::
          capBytes :: proofs :: leaves :: encodeScriptNum (Int.ofNat qIdx) :: r ∧
        sout = proofs.extract (nPairs * 64) proofs.size :: leaves.extract 32 leaves.size ::
          encodeScriptNum (Int.ofNat qIdx) :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, k, idxOff, idxShift, capOff, qIdx, capBytes, proofs, leaves, r,
    rfl, hk1, hnLt, hOffLt, hShLt, hCapOff, hqLt, hLeaves, hProofs, hCapGe, hCapBnd, hCapEq, rfl, rfl⟩
  let nPairs := 2 * k + 1
  have hdiv : nPairs / 2 = k := by omega
  have hleafSz : (leaves.extract 0 32).size = 32 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hpathSz : (proofs.extract 0 (nPairs * 64)).size = nPairs * 64 := by
    rw [ba_size_extract _ _ _ (by omega)]; omega
  have hidx0Lt : qIdx / 2 ^ idxShift + idxOff < 256 ^ 9 := by
    have : qIdx / 2 ^ idxShift ≤ qIdx := Nat.div_le_self _ _
    have : 256 ^ 8 + 256 ^ 8 < 256 ^ 9 := by decide
    omega
  have hmid := p3MerkleClimbPairs_sizes (2 * k) (qIdx / 2 ^ idxShift + idxOff)
    (leaves.extract 0 32) (proofs.extract 0 (nPairs * 64)) hleafSz (by omega)
  have hsplitFinal : p3MerkleClimbPairs nPairs (qIdx / 2 ^ idxShift + idxOff)
      (leaves.extract 0 32) (proofs.extract 0 (nPairs * 64)) =
      let m := p3MerkleClimbPairs (2 * k) (qIdx / 2 ^ idxShift + idxOff)
        (leaves.extract 0 32) (proofs.extract 0 (nPairs * 64))
      p3Merkle2Step m.1 m.2.1 m.2.2 := by
    change p3MerkleClimbPairs (2 * k + 1) _ _ _ = _
    rw [p3MerkleClimbPairs_add]
    rfl
  rw [hsplitFinal] at hCapGe hCapBnd hCapEq
  have hpreRun := p3_fn15_prefix tx idx cfg hcfg fnOut altOut cs ctrl hact
    nPairs idxOff idxShift capOff qIdx capBytes proofs leaves r
    (by omega) hnLt hOffLt hShLt hqLt hLeaves hProofs
  rw [hdiv] at hpreRun
  have hloopRun := p3_fn15_loop tx idx cfg hcfg fnOut htbl altOut cs ctrl hact
    k (qIdx / 2 ^ idxShift + idxOff) (leaves.extract 0 32) (proofs.extract 0 (nPairs * 64))
    (proofs.extract (nPairs * 64) proofs.size :: leaves.extract 32 leaves.size ::
      encodeScriptNum (Int.ofNat capOff) :: capBytes :: encodeScriptNum (Int.ofNat qIdx) :: r)
    hk1 (by omega) hidx0Lt hleafSz (by omega)
  have hsufRun := p3_fn15_suffix tx idx cfg hcfg fnOut htbl altOut cs ctrl hact
    (p3MerkleClimbPairs (2 * k) (qIdx / 2 ^ idxShift + idxOff) (leaves.extract 0 32) (proofs.extract 0 (nPairs * 64))).1
    (p3MerkleClimbPairs (2 * k) (qIdx / 2 ^ idxShift + idxOff) (leaves.extract 0 32) (proofs.extract 0 (nPairs * 64))).2.1
    (p3MerkleClimbPairs (2 * k) (qIdx / 2 ^ idxShift + idxOff) (leaves.extract 0 32) (proofs.extract 0 (nPairs * 64))).2.2
    (proofs.extract (nPairs * 64) proofs.size) (leaves.extract 32 leaves.size) capBytes capOff qIdx r
    (by omega) hmid.2.1 (by omega) hCapOff hCapGe hCapBnd hCapEq
  exact rt_cast_cost (by omega : 29 + (92 * k + 63) = 92 + 92 * k)
    (runsTo_trans hpreRun (runsTo_trans hloopRun hsufRun))

/-- **Certified `fn[61]` (`id=0x1c`, `MERKLE_CAP5_H9`, 467 steps):** verifies an 18-level (`nPairs = 9`,
    `idxShift = 0`, `idxOff = 2^23`) Merkle cap-5 path via `fn[15]` and picks stack depth `260`. -/
theorem cert_p3_fn61 :
    FnSpec p3FnOps_61 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 467 ∧
      ∃ (capOff qIdx : Nat) (capBytes proofs leaves picked : ByteArray) (r : List ByteArray),
        let idx0 := qIdx + 8388608
        let final := p3MerkleClimbPairs 9 idx0 (leaves.extract 0 32) (proofs.extract 0 576)
        capOff < 256 ^ 8 ∧ qIdx < 256 ^ 8 ∧
        32 ≤ leaves.size ∧ 576 ≤ proofs.size ∧
        32 ≤ final.1 ∧
        capOff + (final.1 - 32) * 32 + 32 ≤ capBytes.size ∧
        final.2.1 = (capBytes.extract (capOff + (final.1 - 32) * 32) capBytes.size).extract 0 32 ∧
        (proofs.extract 576 proofs.size :: leaves.extract 32 leaves.size ::
          encodeScriptNum (Int.ofNat qIdx) :: r)[260]? = some picked ∧
        sin = encodeScriptNum (Int.ofNat capOff) :: capBytes :: proofs :: leaves ::
          encodeScriptNum (Int.ofNat qIdx) :: r ∧
        sout = picked :: proofs.extract 576 proofs.size :: leaves.extract 32 leaves.size ::
          encodeScriptNum (Int.ofNat qIdx) :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, capOff, qIdx, capBytes, proofs, leaves, picked, r,
    hCapOff, hqLt, hLeaves, hProofs, hCapGe, hCapBnd, hCapEq, hpick, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + 460 + (1 + (1 + 0)))))) = 467)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_push (.direct 4) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_8388608]
  apply rt_smallInt 9 hact (by decide) rfl
  apply rt_push (.direct 1) p3FnId_15 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn15 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_15) decode_p3FnBody_15
    ⟨hcfg, htbl, rfl, rfl, 4, 8388608, 0, capOff, qIdx, capBytes, proofs, leaves, r,
      by decide, by decide, by decide, by decide, by decide, hCapOff, hqLt,
      hLeaves, hProofs, by simpa using hCapGe, by simpa using hCapBnd, by simpa using hCapEq, rfl, rfl⟩
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_260]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 260 (by decide)) hpick
  exact runsTo_refl _

/-! ## Section 4: Full Plonky3 Transcript (`fn[3]`, `0x4e`, 274 ops) & Wrapper (`fn[42]`, `0x31`) -/

private theorem p3_fn3_lt (i : Nat) (hi : i < 274) : i < p3FnOps_3.size := by
  rw [p3FnOps_3_size]; exact hi

private theorem p3_fn3_get_eq {ops : Array Opcode} {i j : Nat} (h : i = j)
    (hi : i < ops.size) (hj : j < ops.size)
    (op : Opcode) (hop : ops[j]'hj = op) : ops[i]'hi = op := by
  subst h; exact hop

/-- Fixed domain-separation prefix #1 (`p3-batch-stark` + AIR/preprocessed metadata) assembled by `fn[3]` ops `36..76`. -/
def p3Fn3Dom1 : ByteArray :=
  let a := (((ByteArray.mk #[0x89] ++ p3ZeroN 7) ++
    ByteArray.mk #[0x01, 0x70, 0x33, 0x2d, 0x62, 0x61, 0x74, 0x00, 0x63, 0x68, 0x2d, 0x73, 0x74, 0x61, 0x72, 0x00, 0x6b]) ++
    p3ZeroN 55)
  let b := p3FsPad36 a (ByteArray.mk #[0x0e, 0x86, 0x2a, 0x1a, 0x46, 0xd7, 0xb3, 0x00, 0x3c, 0x21, 0x9c, 0xb2, 0xa4, 0x1b, 0x8f, 0x00, 0x68, 0x12, 0xff, 0x58, 0x41, 0x53, 0xb0, 0x00, 0xcd, 0x87, 0x2e, 0xb2, 0xea, 0xdf, 0x5b, 0x00, 0xb1, 0x5c, 0xe0, 0x7d, 0x81])
  let c := p3FsPad8 b (encodeScriptNum (Int.ofNat 1))
  ((((((((c ++ ByteArray.mk #[0x11]) ++ p3ZeroN 4) ++ encodeScriptNum (Int.ofNat 8)) ++ p3ZeroN 9) ++
    ByteArray.mk #[0x80]) ++ p3ZeroN 4) ++ encodeScriptNum (Int.ofNat 11)) ++ p3ZeroN 23)

def p3Fn3VkDigest : ByteArray :=
  ByteArray.mk #[0x24, 0x97, 0x55, 0x08, 0x83, 0x3b, 0x89, 0x32, 0x0f, 0x7b, 0x8a, 0x2a, 0x70, 0x86, 0xbb, 0xca, 0x90, 0xba, 0x9e, 0xfe, 0x3f, 0xd0, 0x71, 0xd9, 0x56, 0x12, 0x64, 0x23, 0xf7, 0xa9, 0x2e, 0xb7]

/-- Fixed domain-separation prefix #3 (`p3-fri-pcs` metadata) assembled by `fn[3]` ops `119..171`. -/
def p3Fn3Dom3 : ByteArray :=
  let a := (((((((ByteArray.mk #[0x0d, 0x01] ++ p3ZeroN 6) ++
    ByteArray.mk #[0x01, 0x70, 0x33, 0x2d, 0x66, 0x72, 0x69, 0x00, 0x2d, 0x70, 0x63, 0x73]) ++
    p3ZeroN 60) ++
    ByteArray.mk #[0x0a, 0x92, 0x57, 0x15, 0x86, 0xe3, 0x1a, 0x00, 0x4b, 0x9c, 0x69, 0x7e, 0xb4, 0xd1, 0x43, 0x00, 0x99, 0x59, 0x1d, 0xae, 0xa2, 0xd5, 0x06, 0x00, 0x3a, 0x09, 0xb2, 0x03, 0x7c, 0xff, 0xa1, 0x00, 0xdf, 0xd8, 0x4a, 0x2f, 0xa5]) ++
    p3ZeroN 4) ++ ByteArray.mk #[0xa8, 0x00, 0x00, 0x00, 0x08]) ++ p3ZeroN 8)
  let b := p3FsPad30 a (encodeScriptNum (Int.ofNat 3))
  let c := p3FsPad8 b (encodeScriptNum (Int.ofNat 2))
  let d := p3FsPad8 c (encodeScriptNum (Int.ofNat 8))
  let e := (d ++ ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0x08]) ++ p3ZeroN 8
  let f := p3FsPad30 e (encodeScriptNum (Int.ofNat 1))
  let g := p3FsPad8 f (encodeScriptNum (Int.ofNat 1))
  let h := p3FsPad8 g (encodeScriptNum (Int.ofNat 1))
  (h ++ ByteArray.mk #[0x01, 0x80]) ++ p3ZeroN 5

/-- Fixed domain-separation prefix #4 (`p3-fri` metadata) assembled by `fn[3]` ops `194..219`. -/
def p3Fn3Dom4 : ByteArray :=
  let a := (((ByteArray.mk #[0x89] ++ p3ZeroN 7) ++
    ByteArray.mk #[0x01, 0x70, 0x33, 0x2d, 0x66, 0x72, 0x69]) ++ p3ZeroN 65)
  let b := p3FsPad36 a (ByteArray.mk #[0x06, 0x77, 0x7e, 0x12, 0x1f, 0x63, 0xbb, 0x00, 0xed, 0xfc, 0xf6, 0xa8, 0xbe, 0x11, 0x3b, 0x00, 0xcf, 0x6d, 0x9b, 0x17, 0xb5, 0x8a, 0xf7, 0x00, 0x36, 0xe0, 0x73, 0x8c, 0xf9, 0xcf, 0xae, 0x00, 0x9e, 0x04, 0xaa, 0xc4, 0x39])
  let c := p3FsPad8 b (encodeScriptNum (Int.ofNat 12))
  let d := p3FsPad8 c (encodeScriptNum (Int.ofNat 4))
  (d ++ ByteArray.mk #[0x04, 0x80]) ++ p3ZeroN 4

private theorem p3_enc_2 : ByteArray.mk #[0x02] = encodeScriptNum (Int.ofNat 2) :=
  (encodeScriptNum_of_pos_bytes 2 [0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3_enc_3 : ByteArray.mk #[0x03] = encodeScriptNum (Int.ofNat 3) :=
  (encodeScriptNum_of_pos_bytes 3 [0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3_enc_4 : ByteArray.mk #[0x04] = encodeScriptNum (Int.ofNat 4) :=
  (encodeScriptNum_of_pos_bytes 4 [0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3_enc_11 : ByteArray.mk #[0x0b] = encodeScriptNum (Int.ofNat 11) :=
  (encodeScriptNum_of_pos_bytes 11 [0x0b] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3_enc_12 : ByteArray.mk #[0x0c] = encodeScriptNum (Int.ofNat 12) :=
  (encodeScriptNum_of_pos_bytes 12 [0x0c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem p3Fn3Dom1_size : p3Fn3Dom1.data.size = 192 := by
  unfold p3Fn3Dom1
  simp only [ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad8_size, p3_zeroN_size,
    ← p3_enc_1, ← p3_enc_8, ← p3_enc_11]; decide
private theorem p3Fn3Dom3_size : p3Fn3Dom3.data.size = 320 := by
  unfold p3Fn3Dom3
  simp only [ba_data_append, Array.size_append, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size,
    ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_8]; decide
private theorem p3Fn3Dom4_size : p3Fn3Dom4.data.size = 168 := by
  unfold p3Fn3Dom4
  simp only [ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad8_size, p3_zeroN_size,
    ← p3_enc_4, ← p3_enc_12]; decide
private theorem p3Fn3VkDigest_size : p3Fn3VkDigest.data.size = 32 := by decide

/-- Unpack `n` 8-byte LE `u64`s onto stack (`fn[3]` Loop 1). -/
def p3TrUnpackU64Push : ByteArray → Nat → List ByteArray → List ByteArray
  | _, 0, acc => acc
  | bs, k + 1, acc =>
    let v := encodeScriptNum (Int.ofNat (decodeNatLE (bs.extract 0 8).data.toList))
    p3TrUnpackU64Push (bs.extract 8 bs.size) k (v :: acc)

private theorem p3TrUnpackU64Push_succ (bs : ByteArray) (k : Nat) (acc : List ByteArray) :
    p3TrUnpackU64Push bs (k + 1) acc =
      p3TrUnpackU64Push (bs.extract 8 bs.size) k
        (encodeScriptNum (Int.ofNat (decodeNatLE (bs.extract 0 8).data.toList)) :: acc) := rfl

/-- All `n` 8-byte LE `u64`s in `bs` are `< P`. -/
def p3AllU64LtP : Nat → ByteArray → Prop
  | 0, _ => True
  | k + 1, bs =>
    Int.ofNat (decodeNatLE (bs.extract 0 8).data.toList) < P ∧
    p3AllU64LtP k (bs.extract 8 bs.size)

/-- Every 8th byte (`offset 7, 15, ...`) in `n` 8-byte blocks of `bs` is `0x00`. -/
def p3All8thByteZero : Nat → ByteArray → Prop
  | 0, _ => True
  | k + 1, bs =>
    (bs.extract 7 bs.size).extract 0 1 = ByteArray.mk #[0x00] ∧
    p3All8thByteZero k ((bs.extract 7 bs.size).extract 1 (bs.extract 7 bs.size).size)

/-- Squeeze `n` query indices (`mod 2^23 = 8388608`) from `(dig, buf)` via `p3FsWord`. -/
def p3SqueezeQueries : Nat → ByteArray → ByteArray → List ByteArray → ByteArray × ByteArray × List ByteArray
  | 0, dig, buf, acc => (dig, buf, acc)
  | k + 1, dig, buf, acc =>
    let res := p3FsWord dig buf
    let q := encodeScriptNum (res.2.2 % 8388608)
    p3SqueezeQueries k res.1 res.2.1 (q :: acc)

private theorem p3SqueezeQueries_succ (k : Nat) (dig buf : ByteArray) (acc : List ByteArray) :
    p3SqueezeQueries (k + 1) dig buf acc =
      let res := p3FsWord dig buf
      p3SqueezeQueries k res.1 res.2.1 (encodeScriptNum (res.2.2 % 8388608) :: acc) := rfl

/-- Three consecutive `FS_FP` squeezes producing a `P3EF3` challenge `(c0, c1, c2)` and updated `(dig, buf)`. -/
def p3SqueezeEF3 (dig buf : ByteArray) : ByteArray × ByteArray × Int × Int × Int :=
  let r1 := p3FsWord dig buf
  let r2 := p3FsWord r1.1 r1.2.1
  let r3 := p3FsWord r2.1 r2.2.1
  (r3.1, r3.2.1, r1.2.2, r2.2.2, r3.2.2)

/-- Validity predicate for 3 consecutive `FS_FP` squeezes (`< P`). -/
def p3SqueezeEF3Valid (dig buf : ByteArray) : Prop :=
  let r1 := p3FsWord dig buf
  let r2 := p3FsWord r1.1 r1.2.1
  p3FsFpValid dig buf ∧ p3FsFpValid r1.1 r1.2.1 ∧ p3FsFpValid r2.1 r2.2.1

/-- Complete specification of the Plonky3 STARK Fiat-Shamir transcript (`fn[3]`, `0x4e`):
    returns `(hFinal, allValid, [fp1..fp12, q0..q16])` from the 9 input blobs `(f0, f2, f7, f3, f8, f1, f9, f5, f6)`. -/
structure P3TranscriptOut where
  h1 : ByteArray
  h2 : ByteArray
  h3 : ByteArray
  pow1Dig : ByteArray
  pow1Buf : ByteArray
  h4 : ByteArray
  h5 : ByteArray
  h6 : ByteArray
  pow2Dig : ByteArray
  pow2Buf : ByteArray
  alpha : P3EF3
  zeta : P3EF3
  beta0 : P3EF3
  beta1 : P3EF3
  qDig : ByteArray
  qBuf : ByteArray
  qStack : List ByteArray

def p3TranscriptEval (f0 f2 f7 f3 f8 f1 f9 f5 f6 : ByteArray) (baseAcc : List ByteArray) : P3TranscriptOut :=
  let h1 := Sha256.sha256 ((((p3Fn3Dom1 ++ f0.extract 0 1024) ++ p3Fn3VkDigest) ++ f5) ++ f6)
  let e1 := p3SqueezeEF3 h1 h1
  let h2 := Sha256.sha256 (e1.1 ++ f0.extract 1024 f0.size)
  let e2 := p3SqueezeEF3 h2 h2
  let h3 := Sha256.sha256 ((e2.1 ++ p3Fn3Dom3) ++ f2)
  let p1 := p3Pow28Next h3 f7
  let e3 := p3SqueezeEF3 p1.1 p1.2
  let h4 := Sha256.sha256 ((e3.1 ++ p3Fn3Dom4) ++ f3)
  let h5 := Sha256.sha256 (h4 ++ f8)
  let w5 := p3FsWord h5 h5
  let e4 := p3SqueezeEF3 w5.1 w5.2.1
  let h6 := Sha256.sha256 (e4.1 ++ f1)
  let p2 := p3Pow28Next h6 f9
  let baseAfterFps : List ByteArray :=
    encodeScriptNum e4.2.2.2.2 :: encodeScriptNum e4.2.2.2.1 :: encodeScriptNum e4.2.2.1 ::
    encodeScriptNum e3.2.2.2.2 :: encodeScriptNum e3.2.2.2.1 :: encodeScriptNum e3.2.2.1 ::
    encodeScriptNum e2.2.2.2.2 :: encodeScriptNum e2.2.2.2.1 :: encodeScriptNum e2.2.2.1 ::
    encodeScriptNum e1.2.2.2.2 :: encodeScriptNum e1.2.2.2.1 :: encodeScriptNum e1.2.2.1 :: baseAcc
  let qs := p3SqueezeQueries 17 p2.1 p2.2 baseAfterFps
  { h1 := h1, h2 := h2, h3 := h3, pow1Dig := p1.1, pow1Buf := p1.2,
    h4 := h4, h5 := h5, h6 := h6, pow2Dig := p2.1, pow2Buf := p2.2,
    alpha := ⟨e1.2.2.1, e1.2.2.2.1, e1.2.2.2.2⟩,
    zeta := ⟨e2.2.2.1, e2.2.2.2.1, e2.2.2.2.2⟩,
    beta0 := ⟨e3.2.2.1, e3.2.2.2.1, e3.2.2.2.2⟩,
    beta1 := ⟨e4.2.2.1, e4.2.2.2.1, e4.2.2.2.2⟩,
    qDig := qs.1, qBuf := qs.2.1, qStack := qs.2.2 }

def p3TranscriptValid (f0 f2 f7 f3 f8 f1 f9 f5 f6 : ByteArray) : Prop :=
  let h1 := Sha256.sha256 ((((p3Fn3Dom1 ++ f0.extract 0 1024) ++ p3Fn3VkDigest) ++ f5) ++ f6)
  let e1 := p3SqueezeEF3 h1 h1
  let h2 := Sha256.sha256 (e1.1 ++ f0.extract 1024 f0.size)
  let e2 := p3SqueezeEF3 h2 h2
  let h3 := Sha256.sha256 ((e2.1 ++ p3Fn3Dom3) ++ f2)
  let p1 := p3Pow28Next h3 f7
  let e3 := p3SqueezeEF3 p1.1 p1.2
  let h4 := Sha256.sha256 ((e3.1 ++ p3Fn3Dom4) ++ f3)
  let h5 := Sha256.sha256 (h4 ++ f8)
  let w5 := p3FsWord h5 h5
  let e4 := p3SqueezeEF3 w5.1 w5.2.1
  let h6 := Sha256.sha256 (e4.1 ++ f1)
  p3AllU64LtP 4 f5 ∧
  p3All8thByteZero 4 f6 ∧
  p3SqueezeEF3Valid h1 h1 ∧
  p3SqueezeEF3Valid h2 h2 ∧
  p3Pow28Valid h3 f7 ∧
  p3SqueezeEF3Valid p1.1 p1.2 ∧
  p3Pow14Valid h4 f8 ∧
  p3SqueezeEF3Valid w5.1 w5.2.1 ∧
  p3Pow28Valid h6 f9

private theorem p3_fsWord_buf_ok (dig buf : ByteArray) (m : Nat) (hm : m ≤ 4) (hsz : buf.size = 8 * m) :
    (buf.size = 0 ∨ (8 ≤ buf.size ∧ buf.size ≤ 10000)) ∧
    ∃ m', m' ≤ 4 ∧ (p3FsWord dig buf).2.1.size = 8 * m' ∧
      (p3FsWord dig buf).1.size = (if m = 0 then 32 else dig.size) ∧
      FitsNum (p3FsWord dig buf).2.2 ∧ 0 ≤ (p3FsWord dig buf).2.2 := by
  cases m with
  | zero =>
    have h0 : buf.size = 0 := by omega
    have hbeq : (buf.size == 0) = true := by simp [h0]
    refine ⟨Or.inl h0, 3, by decide, ?_, ?_, ?_, ?_⟩
    · unfold p3FsWord; simp only [hbeq, ↓reduceIte]
      rw [ba_size_extract _ _ _ (by rw [p3_sha256_size]; omega), p3_sha256_size]; decide
    · unfold p3FsWord; simp only [hbeq, ↓reduceIte]; exact p3_sha256_size _
    · unfold p3FsWord; simp only [hbeq, ↓reduceIte]
      exact p3_wordBE_fits _ (by rw [ba_size_extract _ _ _ (by rw [p3_sha256_size]; omega), p3_sha256_size]; decide)
    · unfold p3FsWord; simp only [hbeq, ↓reduceIte]; exact p3_wordBE_nonneg _
  | succ m' =>
    have h8 : 8 ≤ buf.size := by omega
    have hbeq : (buf.size == 0) = false := by cases h : buf.size with | zero => omega | succ _ => rfl
    refine ⟨Or.inr ⟨h8, by omega⟩, m', by omega, ?_, ?_, ?_, ?_⟩
    · unfold p3FsWord; simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [ba_size_extract _ _ _ (by omega)]; omega
    · unfold p3FsWord; simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    · unfold p3FsWord; simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact p3_wordBE_fits _ (by rw [ba_size_extract _ _ _ (by omega)]; omega)
    · unfold p3FsWord; simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; exact p3_wordBE_nonneg _

private theorem p3_fsWord_dig_size (dig buf : ByteArray) (hd : dig.size = 32) :
    (p3FsWord dig buf).1.size = 32 := by
  unfold p3FsWord
  cases h0 : (buf.size == 0) <;> simp [h0, p3_sha256_size, hd]

private theorem p3_squeezeEF3_dig_size (dig buf : ByteArray) (hd : dig.size = 32) :
    (p3SqueezeEF3 dig buf).1.size = 32 := by
  unfold p3SqueezeEF3
  dsimp only
  have h1 := p3_fsWord_dig_size dig buf hd
  have h2 := p3_fsWord_dig_size (p3FsWord dig buf).1 (p3FsWord dig buf).2.1 h1
  exact p3_fsWord_dig_size _ _ h2

private theorem p3_fn3_loop1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true) :
    ∀ (n : Nat) (bs : ByteArray) (acc : List ByteArray),
      1 ≤ n → n ≤ 100 → bs.size = 8 * n → p3AllU64LtP n bs →
      RunsTo (16 * n)
        { ops := p3FnOps_3, ip := 2, codeSep := cs,
          stack := bs :: acc, altStack := alt,
          controlStack := .loop 1 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_3, ip := 16, codeSep := cs,
          stack := ByteArray.empty :: p3TrUnpackU64Push bs n acc, altStack := alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 1 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hop15 := p3Fn3_op_c0 15 (by decide)
  intro n
  induction n with
  | zero => intro _ _ h1; omega
  | succ m ih =>
    intro bs acc _ hle hsz hall
    rcases hall with ⟨hltP, hrestAll⟩
    let v := Int.ofNat (decodeNatLE (bs.extract 0 8).data.toList)
    have h8le : 8 ≤ bs.data.size := by change 8 ≤ bs.size; omega
    have hb0Sz : (bs.extract 0 8).data.size = 8 := by
      change (bs.extract 0 8).size = 8; rw [ba_size_extract _ _ _ (by decide)]; omega
    have hcatSz : (bs.extract 0 8 ++ ByteArray.mk #[0x00]).data.size = 9 := by
      rw [ba_data_append, Array.size_append, hb0Sz]; decide
    have hdec : decodeScriptNum (bs.extract 0 8 ++ ByteArray.mk #[0x00]) = v := by
      simpa [zeroByte] using decodeScriptNum_append_zero (bs.extract 0 8)
    have hfitV : FitsNum v := by rw [← hdec]; exact p3_fits_decode_le100 _ (by omega)
    have hltBool : decide (v < P) = true := decide_eq_true hltP
    have hremSz : (bs.extract 8 bs.size).data.size = 8 * m := by
      change (bs.extract 8 bs.size).size = 8 * m; rw [ba_size_extract _ _ _ (by omega), hsz]; omega
    have hstep : RunsTo 15
        { ops := p3FnOps_3, ip := 2, codeSep := cs,
          stack := bs :: acc, altStack := alt,
          controlStack := .loop 1 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_3, ip := 15, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (8 * m) == 0) = true then 1 else 0) ::
            bs.extract 8 bs.size :: encodeScriptNum v :: acc,
          altStack := alt, controlStack := .loop 1 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 2 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))) = 15)
      apply rt_smallInt 8 hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 2 (by decide))
      apply rt_split hcfg hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 3 (by decide)) (fitsNum_small 8 (by decide)) h8le
      apply rt_swap hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 4 (by decide))
      apply rt_push (.direct 1) _ hcfg hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 5 (by decide)) (by decide) (by decide)
      apply rt_cat hcfg hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 6 (by decide)) (by omega)
      apply rt_bin2num hcfg hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 7 (by decide)) (by omega) (by rw [hdec]; exact hfitV)
      rw [hdec]
      apply rt_push (.direct 1) p3FnId_78 hcfg hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 8 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_p3_fn78 hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 9 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_78) decode_p3FnBody_78
        ⟨hcfg, rfl, rfl, rfl, encodeScriptNum v, bs.extract 8 bs.size :: acc, rfl, rfl⟩
      apply rt_lt hcfg hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 10 (by decide)) hfitV p3_fits_P
      rw [hltBool]
      apply rt_verify hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 11 (by decide)) (by decide)
      apply rt_swap hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 12 (by decide))
      apply rt_size hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 13 (by decide))
      rw [hremSz]
      apply rt_not hcfg hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 14 (by decide)) (fitsNum_small (8 * m) (by omega))
      exact runsTo_refl _
    cases m with
    | zero =>
      have hremEmpty : bs.extract 8 bs.size = ByteArray.empty := p3_ba_eq_empty_of_size_zero hremSz
      rw [hremEmpty, Nat.mul_zero] at hstep
      have hpush : p3TrUnpackU64Push bs 1 acc = encodeScriptNum v :: acc := rfl
      rw [hpush]
      have hexit : RunsTo 1
          { ops := p3FnOps_3, ip := 15, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
              ByteArray.empty :: encodeScriptNum v :: acc,
            altStack := alt, controlStack := .loop 1 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := p3FnOps_3, ip := 16, codeSep := cs,
            stack := ByteArray.empty :: encodeScriptNum v :: acc,
            altStack := alt, controlStack := ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        runsTo_until_exit _ 1 ctrl _ _ rfl hact (p3_fn3_lt 15 (by decide)) hop15 rfl rfl p3_not_zero_toBool
      exact rt_cast_cost (by decide : 15 + 1 = 16 * 1) (runsTo_trans hstep hexit)
    | succ m' =>
      have hcont : RunsTo 1
          { ops := p3FnOps_3, ip := 15, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (8 * (m' + 1)) == 0) = true then 1 else 0) ::
              bs.extract 8 bs.size :: encodeScriptNum v :: acc,
            altStack := alt, controlStack := .loop 1 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := p3FnOps_3, ip := 2, codeSep := cs,
            stack := bs.extract 8 bs.size :: encodeScriptNum v :: acc,
            altStack := alt, controlStack := .loop 1 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        runsTo_until_continue _ 1 ctrl _ _ rfl hact (p3_fn3_lt 15 (by decide)) hop15 rfl rfl (by
          rw [show 8 * (m' + 1) = (8 * m' + 7) + 1 from by omega]
          exact p3_not_succ_toBool (8 * m' + 7))
      have hrest := ih (bs.extract 8 bs.size) (encodeScriptNum v :: acc) (by omega) (by omega) hremSz hrestAll
      rw [p3TrUnpackU64Push_succ bs (m' + 1) acc]
      exact rt_cast_cost (by omega : 15 + (1 + 16 * (m' + 1)) = 16 * (m' + 1 + 1))
        (runsTo_trans hstep (runsTo_trans hcont hrest))

private theorem p3_fn3_loop2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true) :
    ∀ (n : Nat) (bs : ByteArray) (acc : List ByteArray),
      1 ≤ n → n ≤ 100 → bs.size = 8 * n → p3All8thByteZero n bs →
      RunsTo (11 * n)
        { ops := p3FnOps_3, ip := 24, codeSep := cs,
          stack := bs :: acc, altStack := alt,
          controlStack := .loop 23 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_3, ip := 35, codeSep := cs,
          stack := ByteArray.empty :: acc, altStack := alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 23 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hop34 := p3Fn3_op_c0 34 (by decide)
  intro n
  induction n with
  | zero => intro _ _ h1; omega
  | succ m ih =>
    intro bs acc _ hle hsz hall
    rcases hall with ⟨hb7, hrestAll⟩
    have h7le : 7 ≤ bs.data.size := by change 7 ≤ bs.size; omega
    have hmidSz : (bs.extract 7 bs.size).data.size = 8 * m + 1 := by
      change (bs.extract 7 bs.size).size = 8 * m + 1; rw [ba_size_extract _ _ _ (by omega), hsz]; omega
    let rem := (bs.extract 7 bs.size).extract 1 (bs.extract 7 bs.size).size
    have hremSz : rem.data.size = 8 * m := by
      change rem.size = 8 * m
      rw [ba_size_extract _ _ _ (by change 1 ≤ (bs.extract 7 bs.size).data.size; omega)]
      change min (bs.extract 7 bs.size).data.size (bs.extract 7 bs.size).data.size - 1 = 8 * m; omega
    have hstep : RunsTo 10
        { ops := p3FnOps_3, ip := 24, codeSep := cs,
          stack := bs :: acc, altStack := alt,
          controlStack := .loop 23 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_3, ip := 34, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (8 * m) == 0) = true then 1 else 0) :: rem :: acc,
          altStack := alt, controlStack := .loop 23 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))) = 10)
      apply rt_smallInt 7 hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 24 (by decide))
      apply rt_split hcfg hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 25 (by decide)) (fitsNum_small 7 (by decide)) h7le
      apply rt_nip hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 26 (by decide))
      apply rt_smallInt 1 hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 27 (by decide))
      apply rt_split hcfg hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 28 (by decide)) (fitsNum_small 1 (by decide)) (by change 1 ≤ (bs.extract 7 bs.size).data.size; omega)
      apply rt_swap hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 29 (by decide))
      apply rt_push (.direct 1) _ hcfg hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 30 (by decide)) (by decide) (by decide)
      apply rt_eqVerify hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 31 (by decide)) hb7
      apply rt_size hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 32 (by decide))
      rw [hremSz]
      apply rt_not hcfg hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 33 (by decide)) (fitsNum_small (8 * m) (by omega))
      exact runsTo_refl _
    cases m with
    | zero =>
      have hremEmpty : rem = ByteArray.empty := p3_ba_eq_empty_of_size_zero hremSz
      rw [hremEmpty, Nat.mul_zero] at hstep
      have hexit : RunsTo 1
          { ops := p3FnOps_3, ip := 34, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) :: ByteArray.empty :: acc,
            altStack := alt, controlStack := .loop 23 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := p3FnOps_3, ip := 35, codeSep := cs,
            stack := ByteArray.empty :: acc, altStack := alt, controlStack := ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        runsTo_until_exit _ 23 ctrl _ _ rfl hact (p3_fn3_lt 34 (by decide)) hop34 rfl rfl p3_not_zero_toBool
      exact rt_cast_cost (by decide : 10 + 1 = 11 * 1) (runsTo_trans hstep hexit)
    | succ m' =>
      have hcont : RunsTo 1
          { ops := p3FnOps_3, ip := 34, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (8 * (m' + 1)) == 0) = true then 1 else 0) :: rem :: acc,
            altStack := alt, controlStack := .loop 23 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := p3FnOps_3, ip := 24, codeSep := cs,
            stack := rem :: acc, altStack := alt, controlStack := .loop 23 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        runsTo_until_continue _ 23 ctrl _ _ rfl hact (p3_fn3_lt 34 (by decide)) hop34 rfl rfl (by
          rw [show 8 * (m' + 1) = (8 * m' + 7) + 1 from by omega]
          exact p3_not_succ_toBool (8 * m' + 7))
      have hrest := ih rem acc (by omega) (by omega) hremSz hrestAll
      exact rt_cast_cost (by omega : 10 + (1 + 11 * (m' + 1)) = 11 * (m' + 1 + 1))
        (runsTo_trans hstep (runsTo_trans hcont hrest))

private theorem p3_fn3_loop3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true) :
    ∀ (n : Nat) (dig buf : ByteArray) (m : Nat) (acc : List ByteArray),
      1 ≤ n → n ≤ 100 → m ≤ 4 → buf.size = 8 * m →
      RunsTo (27 * n)
        { ops := p3FnOps_3, ip := 259, codeSep := cs,
          stack := buf :: dig :: acc,
          altStack := encodeScriptNum (Int.ofNat n) :: alt,
          controlStack := .loop 258 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_3, ip := 271, codeSep := cs,
          stack := let qs := p3SqueezeQueries n dig buf acc
                   qs.2.1 :: qs.1 :: qs.2.2,
          altStack := encodeScriptNum (Int.ofNat 0) :: alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 258 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hop270 := p3Fn3_op_c6 30 (by decide)
  intro n
  induction n with
  | zero => intro _ _ _ _ h1; omega
  | succ k ih =>
    intro dig buf m acc _ hle hm hbufSz
    have hok := p3_fsWord_buf_ok dig buf m hm hbufSz
    rcases hok with ⟨hbufValid, m', hm', hremSz, _, hfitW, hnnW⟩
    let res := p3FsWord dig buf
    have hmodEq : Int.tmod res.2.2 (Int.ofNat 8388608) = res.2.2 % 8388608 :=
      p3_tmod_nonneg _ _ hnnW (by decide)
    have hfitMod : FitsNum (res.2.2 % 8388608) := by
      have h0 : 0 ≤ res.2.2 % 8388608 := Int.emod_nonneg _ (by decide)
      have hlt : res.2.2 % 8388608 < 8388608 := Int.emod_lt_of_pos _ (by decide)
      exact fitsNum_of_nonneg_lt h0 hlt (by decide)
    have hsub : Int.ofNat (k + 1) - 1 = Int.ofNat k := by simp only [Int.ofNat_eq_coe]; omega
    have hstep : RunsTo 26
        { ops := p3FnOps_3, ip := 259, codeSep := cs,
          stack := buf :: dig :: acc,
          altStack := encodeScriptNum (Int.ofNat (k + 1)) :: alt,
          controlStack := .loop 258 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_3, ip := 270, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat k == 0) = true then 1 else 0) ::
            res.2.1 :: res.1 :: encodeScriptNum (res.2.2 % 8388608) :: acc,
          altStack := encodeScriptNum (Int.ofNat k) :: alt,
          controlStack := .loop 258 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by decide : 1 + (1 + 15 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))) = 26)
      apply rt_push (.direct 1) p3FnId_51 hcfg hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 19 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_p3_fn51 hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 20 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_51) decode_p3FnBody_51
        ⟨hcfg, rfl, rfl, rfl, dig, buf, acc, hbufValid, rfl, rfl⟩
      apply rt_push (.direct 4) _ hcfg hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 21 (by decide)) (by decide) (by decide)
      rw [p3_enc_8388608]
      apply rt_mod hcfg hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 22 (by decide)) hfitW (fitsNum_small 8388608 (by decide)) (by decide)
        (by rw [hmodEq]; exact hfitMod)
      rw [hmodEq]
      apply rt_rot hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 23 (by decide))
      apply rt_rot hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 24 (by decide))
      apply rt_fromAlt hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 25 (by decide))
      apply rt_1sub hcfg hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 26 (by decide)) (fitsNum_small (k + 1) (by omega))
        (by rw [hsub]; exact fitsNum_small k (by omega))
      rw [hsub]
      apply rt_dup hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 27 (by decide))
      apply rt_toAlt hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 28 (by decide))
      apply rt_not hcfg hact1 (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 29 (by decide)) (fitsNum_small k (by omega))
      exact runsTo_refl _
    cases k with
    | zero =>
      have hexit : RunsTo 1
          { ops := p3FnOps_3, ip := 270, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
              res.2.1 :: res.1 :: encodeScriptNum (res.2.2 % 8388608) :: acc,
            altStack := encodeScriptNum (Int.ofNat 0) :: alt,
            controlStack := .loop 258 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := p3FnOps_3, ip := 271, codeSep := cs,
            stack := res.2.1 :: res.1 :: encodeScriptNum (res.2.2 % 8388608) :: acc,
            altStack := encodeScriptNum (Int.ofNat 0) :: alt,
            controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        runsTo_until_exit _ 258 ctrl _ _ rfl hact (p3_fn3_lt 270 (by decide)) hop270 rfl rfl p3_not_zero_toBool
      exact rt_cast_cost (by decide : 26 + 1 = 27 * 1) (runsTo_trans hstep hexit)
    | succ k' =>
      have hcont : RunsTo 1
          { ops := p3FnOps_3, ip := 270, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (k' + 1) == 0) = true then 1 else 0) ::
              res.2.1 :: res.1 :: encodeScriptNum (res.2.2 % 8388608) :: acc,
            altStack := encodeScriptNum (Int.ofNat (k' + 1)) :: alt,
            controlStack := .loop 258 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := p3FnOps_3, ip := 259, codeSep := cs,
            stack := res.2.1 :: res.1 :: encodeScriptNum (res.2.2 % 8388608) :: acc,
            altStack := encodeScriptNum (Int.ofNat (k' + 1)) :: alt,
            controlStack := .loop 258 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        runsTo_until_continue _ 258 ctrl _ _ rfl hact (p3_fn3_lt 270 (by decide)) hop270 rfl rfl (p3_not_succ_toBool k')
      have hrest := ih res.1 res.2.1 m' (encodeScriptNum (res.2.2 % 8388608) :: acc) (by omega) (by omega) hm' hremSz
      rw [p3SqueezeQueries_succ (k' + 1) dig buf acc]
      exact rt_cast_cost (by omega : 26 + (1 + 27 * (k' + 1)) = 27 * (k' + 1 + 1))
        (runsTo_trans hstep (runsTo_trans hcont hrest))

private theorem p3_fn3_build_dom1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (s : List ByteArray) :
    RunsTo 63
      { ops := p3FnOps_3, ip := 36, codeSep := cs,
        stack := s, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_3, ip := 77, codeSep := cs,
        stack := p3Fn3Dom1 :: s, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 11 + (1 + (1 + (1 + 11 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))) = 63)
  apply rt_push (.direct 1) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 36 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 37 (by decide)) (by decide) (by decide)
  apply rt_smallInt 7 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 38 (by decide))
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 39 (by decide)) (fitsNum_small 7 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z7
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 0 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_push (.direct 17) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 1 (by decide)) (by decide) (by decide)
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 2 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 3 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 4 (by decide)) (by decide) (by decide)
  rw [p3_enc_55, show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 5 (by decide)) (fitsNum_small 55 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z55
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 6 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_push (.direct 37) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 7 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) p3FnId_53 hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 8 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn53 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 9 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_53) decode_p3FnBody_53
    ⟨hcfg, rfl, rfl, rfl, _, _, s, (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega), rfl, rfl⟩
  apply rt_smallInt 1 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 10 (by decide))
  apply rt_smallInt 8 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 11 (by decide))
  rw [show encodeScriptNum (Int.ofNat 8) = p3FnId_81 from p3_enc_8.symm]
  apply rt_invoke cert_p3_fn81 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 12 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_81) decode_p3FnBody_81
    ⟨hcfg, rfl, rfl, rfl, _, _, s, (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega), rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 13 (by decide)) (by decide) (by decide)
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 14 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 15 (by decide)) (by decide) (by decide)
  apply rt_smallInt 4 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 16 (by decide))
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 17 (by decide)) (fitsNum_small 4 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z4
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 18 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_smallInt 8 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 19 (by decide))
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 20 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 21 (by decide)) (by decide) (by decide)
  apply rt_smallInt 9 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 22 (by decide))
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 23 (by decide)) (fitsNum_small 9 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z9
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 24 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_push (.direct 1) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 25 (by decide)) (by decide) (by decide)
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 26 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 27 (by decide)) (by decide) (by decide)
  apply rt_smallInt 4 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 28 (by decide))
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 29 (by decide)) (fitsNum_small 4 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z4
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 30 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_smallInt 11 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 31 (by decide))
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 32 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 33 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 34 (by decide)) (by decide) (by decide)
  rw [p3_enc_23, show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 35 (by decide)) (fitsNum_small 23 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z23
  unfold p3Fn3Dom1; dsimp only
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 36 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  exact runsTo_refl _

private theorem p3_fn3_build_dom3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (s : List ByteArray) :
    RunsTo 175
      { ops := p3FnOps_3, ip := 119, codeSep := cs,
        stack := s, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_3, ip := 172, codeSep := cs,
        stack := p3Fn3Dom3 :: s, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 39 + (1 + (1 + (1 + 11 + (1 + (1 + (1 + 11 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 39 + (1 + (1 + (1 + 11 + (1 + (1 + (1 + 11 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))) = 175)
  apply rt_push (.direct 2) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 39 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 0 (by decide)) (by decide) (by decide)
  apply rt_smallInt 6 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 1 (by decide))
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 2 (by decide)) (fitsNum_small 6 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z6
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 3 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_push (.direct 12) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 4 (by decide)) (by decide) (by decide)
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 5 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 6 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 7 (by decide)) (by decide) (by decide)
  rw [p3_enc_60, show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 8 (by decide)) (fitsNum_small 60 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z60
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 9 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_push (.direct 37) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 10 (by decide)) (by decide) (by decide)
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 11 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 12 (by decide)) (by decide) (by decide)
  apply rt_smallInt 4 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 13 (by decide))
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 14 (by decide)) (fitsNum_small 4 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z4
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 15 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_push (.direct 5) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 16 (by decide)) (by decide) (by decide)
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 17 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 18 (by decide)) (by decide) (by decide)
  apply rt_smallInt 8 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 19 (by decide))
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 20 (by decide)) (fitsNum_small 8 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z8
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 21 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_smallInt 3 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 22 (by decide))
  apply rt_push (.direct 1) p3FnId_34 hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 23 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn34 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 24 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_34) decode_p3FnBody_34
    ⟨hcfg, htbl, rfl, rfl, rfl, _, _, s, (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega), rfl, rfl⟩
  apply rt_smallInt 2 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 25 (by decide))
  apply rt_smallInt 8 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 26 (by decide))
  rw [show encodeScriptNum (Int.ofNat 8) = p3FnId_81 from p3_enc_8.symm]
  apply rt_invoke cert_p3_fn81 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 27 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_81) decode_p3FnBody_81
    ⟨hcfg, rfl, rfl, rfl, _, _, s, (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega), rfl, rfl⟩
  apply rt_smallInt 8 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 28 (by decide))
  apply rt_smallInt 8 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 29 (by decide))
  have hlu81 : fnLookup fn (encodeScriptNum (Int.ofNat 8)) = some p3FnBody_81 := by
    rw [← p3_enc_8]; exact p3FnLookup_of_hasTable htbl p3FnLookup_81
  apply rt_invoke cert_p3_fn81 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 30 (by decide))
    hlu81 decode_p3FnBody_81
    ⟨hcfg, rfl, rfl, rfl, _, _, s, (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega), rfl, rfl⟩
  apply rt_push (.direct 5) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 31 (by decide)) (by decide) (by decide)
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 32 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 33 (by decide)) (by decide) (by decide)
  apply rt_smallInt 8 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 34 (by decide))
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 35 (by decide)) (fitsNum_small 8 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z8
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 36 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_smallInt 1 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 37 (by decide))
  apply rt_push (.direct 1) p3FnId_34 hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 38 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn34 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c3 39 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_34) decode_p3FnBody_34
    ⟨hcfg, htbl, rfl, rfl, rfl, _, _, s, (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega), rfl, rfl⟩
  apply rt_smallInt 1 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 0 (by decide))
  apply rt_smallInt 8 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 1 (by decide))
  apply rt_invoke cert_p3_fn81 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 2 (by decide))
    hlu81 decode_p3FnBody_81
    ⟨hcfg, rfl, rfl, rfl, _, _, s, (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega), rfl, rfl⟩
  apply rt_smallInt 1 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 3 (by decide))
  apply rt_smallInt 8 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 4 (by decide))
  apply rt_invoke cert_p3_fn81 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 5 (by decide))
    hlu81 decode_p3FnBody_81
    ⟨hcfg, rfl, rfl, rfl, _, _, s, (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega), rfl, rfl⟩
  apply rt_push (.direct 2) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 6 (by decide)) (by decide) (by decide)
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 7 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 8 (by decide)) (by decide) (by decide)
  apply rt_smallInt 5 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 9 (by decide))
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 10 (by decide)) (fitsNum_small 5 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z5
  unfold p3Fn3Dom3; dsimp only
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 11 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  exact runsTo_refl _

private theorem p3_fn3_build_dom4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (s : List ByteArray) :
    RunsTo 59
      { ops := p3FnOps_3, ip := 194, codeSep := cs,
        stack := s, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_3, ip := 220, codeSep := cs,
        stack := p3Fn3Dom4 :: s, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 11 + (1 + (1 + (1 + 11 + (1 + (1 + (1 + 11 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))) = 59)
  apply rt_push (.direct 1) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 34 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 35 (by decide)) (by decide) (by decide)
  apply rt_smallInt 7 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 36 (by decide))
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 37 (by decide)) (fitsNum_small 7 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z7
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 38 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_push (.direct 7) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 39 (by decide)) (by decide) (by decide)
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 0 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 1 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 2 (by decide)) (by decide) (by decide)
  rw [p3_enc_65, show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 3 (by decide)) (fitsNum_small 65 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z65
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 4 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_push (.direct 37) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 5 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) p3FnId_53 hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 6 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn53 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 7 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_53) decode_p3FnBody_53
    ⟨hcfg, rfl, rfl, rfl, _, _, s, (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega), rfl, rfl⟩
  apply rt_smallInt 12 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 8 (by decide))
  apply rt_smallInt 8 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 9 (by decide))
  rw [show encodeScriptNum (Int.ofNat 8) = p3FnId_81 from p3_enc_8.symm]
  apply rt_invoke cert_p3_fn81 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 10 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_81) decode_p3FnBody_81
    ⟨hcfg, rfl, rfl, rfl, _, _, s, (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega), rfl, rfl⟩
  apply rt_smallInt 4 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 11 (by decide))
  apply rt_smallInt 8 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 12 (by decide))
  rw [show encodeScriptNum (Int.ofNat 8) = p3FnId_81 from p3_enc_8.symm]
  apply rt_invoke cert_p3_fn81 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 13 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_81) decode_p3FnBody_81
    ⟨hcfg, rfl, rfl, rfl, _, _, s, (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega), rfl, rfl⟩
  apply rt_push (.direct 2) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 14 (by decide)) (by decide) (by decide)
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 15 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 16 (by decide)) (by decide) (by decide)
  apply rt_smallInt 4 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 17 (by decide))
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 18 (by decide)) (fitsNum_small 4 (by decide)) (by decide) (fitsNum_small 0 (by decide)) p3_pad_z4
  unfold p3Fn3Dom4; dsimp only
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 19 (by decide)) (by simp only [ByteArray.size, p3_ba_data_append', ba_data_append, Array.size_append, p3FsPad36_size, p3FsPad30_size, p3FsPad8_size, p3_zeroN_size, ← p3_enc_1, ← p3_enc_2, ← p3_enc_3, ← p3_enc_4, ← p3_enc_8, ← p3_enc_11, ← p3_enc_12]; simp only [Array.size, List.length_cons, List.length_nil]; omega)
  exact runsTo_refl _

private theorem p3_fn3_squeeze3 (ops : Array Opcode) (ip0 : Nat) (hip : ip0 + 6 ≤ ops.size)
    (h0 : ops[ip0]'(by omega) = .opSmallInt 7)
    (h1 : ops[ip0 + 1]'(by omega) = .opInvoke)
    (h2 : ops[ip0 + 2]'(by omega) = .opSmallInt 7)
    (h3 : ops[ip0 + 3]'(by omega) = .opInvoke)
    (h4 : ops[ip0 + 4]'(by omega) = .opSmallInt 7)
    (h5 : ops[ip0 + 5]'(by omega) = .opInvoke)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (dig buf : ByteArray) (m : Nat) (hm : m ≤ 4) (hbufSz : buf.size = 8 * m)
    (hvalid : p3SqueezeEF3Valid dig buf) (s : List ByteArray) :
    RunsTo 81
      { ops := ops, ip := ip0, codeSep := cs,
        stack := buf :: dig :: s, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := ops, ip := ip0 + 6, codeSep := cs,
        stack := let e := p3SqueezeEF3 dig buf
                 e.2.1 :: e.1 :: encodeScriptNum e.2.2.2.2 :: encodeScriptNum e.2.2.2.1 :: encodeScriptNum e.2.2.1 :: s,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only [p3SqueezeEF3, p3SqueezeEF3Valid] at hvalid ⊢
  rcases hvalid with ⟨hv1, hv2, hv3⟩
  have hok1 := p3_fsWord_buf_ok dig buf m hm hbufSz
  rcases hok1 with ⟨hb1, m1, hm1, hsz1, _, _, _⟩
  have hok2 := p3_fsWord_buf_ok (p3FsWord dig buf).1 (p3FsWord dig buf).2.1 m1 hm1 hsz1
  rcases hok2 with ⟨hb2, m2, hm2, hsz2, _, _, _⟩
  have hok3 := p3_fsWord_buf_ok (p3FsWord (p3FsWord dig buf).1 (p3FsWord dig buf).2.1).1
    (p3FsWord (p3FsWord dig buf).1 (p3FsWord dig buf).2.1).2.1 m2 hm2 hsz2
  rcases hok3 with ⟨hb3, _, _, _, _, _, _⟩
  generalize hr1 : p3FsWord dig buf = r1 at hb2 hsz1 hv2 hv3 hb3 ⊢
  generalize hr2 : p3FsWord r1.1 r1.2.1 = r2 at hb3 hv3 ⊢
  generalize hr3 : p3FsWord r2.1 r2.2.1 = r3
  apply rt_cast_cost (by decide : 1 + (1 + 25 + (1 + (1 + 25 + (1 + (1 + 25 + 0))))) = 81)
  apply rt_smallInt 7 hact (by omega) h0
  rw [show encodeScriptNum (Int.ofNat 7) = p3FnId_83 from p3_enc_7.symm]
  apply rt_invoke cert_p3_fn83 hact (by omega) h1
    (p3FnLookup_of_hasTable htbl p3FnLookup_83) decode_p3FnBody_83
    ⟨hcfg, htbl, rfl, rfl, rfl, dig, buf, s, hb1, hv1, rfl, rfl⟩
  rw [hr1, show ip0 + 1 + 1 = ip0 + 2 from by omega]
  apply rt_smallInt 7 hact (by omega) h2
  rw [show encodeScriptNum (Int.ofNat 7) = p3FnId_83 from p3_enc_7.symm]
  apply rt_invoke cert_p3_fn83 hact (by omega) (by simpa [Nat.add_assoc] using h3)
    (p3FnLookup_of_hasTable htbl p3FnLookup_83) decode_p3FnBody_83
    ⟨hcfg, htbl, rfl, rfl, rfl, r1.1, r1.2.1, encodeScriptNum r1.2.2 :: s, hb2, hv2, rfl, rfl⟩
  rw [hr2, show ip0 + 2 + 1 + 1 = ip0 + 4 from by omega]
  apply rt_smallInt 7 hact (by omega) h4
  rw [show encodeScriptNum (Int.ofNat 7) = p3FnId_83 from p3_enc_7.symm]
  apply rt_invoke cert_p3_fn83 hact (by omega) (by simpa [Nat.add_assoc] using h5)
    (p3FnLookup_of_hasTable htbl p3FnLookup_83) decode_p3FnBody_83
    ⟨hcfg, htbl, rfl, rfl, rfl, r2.1, r2.2.1, encodeScriptNum r2.2.2 :: encodeScriptNum r1.2.2 :: s, hb3, hv3, rfl, rfl⟩
  rw [hr3, show ip0 + 4 + 1 + 1 = ip0 + 6 from by omega]
  exact runsTo_refl _

private theorem p3_fn3_segA (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (f0 f2 f7 f3 f8 f1 f9 f5 f6 : ByteArray) (r : List ByteArray)
    (hf0 : 1024 ≤ f0.size ∧ f0.size ≤ 9000) (hf5 : f5.size = 32) (hf6 : f6.size = 32)
    (hu5 : p3AllU64LtP 4 f5) (hz6 : p3All8thByteZero 4 f6)
    (hv1 : p3SqueezeEF3Valid
      (Sha256.sha256 ((((p3Fn3Dom1 ++ f0.extract 0 1024) ++ p3Fn3VkDigest) ++ f5) ++ f6))
      (Sha256.sha256 ((((p3Fn3Dom1 ++ f0.extract 0 1024) ++ p3Fn3VkDigest) ++ f5) ++ f6)))
    (hv2 : let h1 := Sha256.sha256 ((((p3Fn3Dom1 ++ f0.extract 0 1024) ++ p3Fn3VkDigest) ++ f5) ++ f6)
           let e1 := p3SqueezeEF3 h1 h1
           let h2 := Sha256.sha256 (e1.1 ++ f0.extract 1024 f0.size)
           p3SqueezeEF3Valid h2 h2) :
    RunsTo 370
      { ops := p3FnOps_3, ip := 0, codeSep := cs,
        stack := f6 :: f5 :: f9 :: f1 :: f8 :: f3 :: f7 :: f2 :: f0 :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_3, ip := 115, codeSep := cs,
        stack := let h1 := Sha256.sha256 ((((p3Fn3Dom1 ++ f0.extract 0 1024) ++ p3Fn3VkDigest) ++ f5) ++ f6)
                 let e1 := p3SqueezeEF3 h1 h1
                 let h2 := Sha256.sha256 (e1.1 ++ f0.extract 1024 f0.size)
                 let e2 := p3SqueezeEF3 h2 h2
                 e2.2.1 :: e2.1 ::
                   encodeScriptNum e2.2.2.2.2 :: encodeScriptNum e2.2.2.2.1 :: encodeScriptNum e2.2.2.1 ::
                   encodeScriptNum e1.2.2.2.2 :: encodeScriptNum e1.2.2.2.1 :: encodeScriptNum e1.2.2.1 ::
                   p3TrUnpackU64Push f5 4 (f9 :: f1 :: f8 :: f3 :: f7 :: f2 :: f0 :: r),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let v0 := encodeScriptNum (Int.ofNat (decodeNatLE (f5.extract 0 8).data.toList))
  let f5_1 := f5.extract 8 f5.size
  let v1 := encodeScriptNum (Int.ofNat (decodeNatLE (f5_1.extract 0 8).data.toList))
  let f5_2 := f5_1.extract 8 f5_1.size
  let v2 := encodeScriptNum (Int.ofNat (decodeNatLE (f5_2.extract 0 8).data.toList))
  let f5_3 := f5_2.extract 8 f5_2.size
  let v3 := encodeScriptNum (Int.ofNat (decodeNatLE (f5_3.extract 0 8).data.toList))
  have hvEq : ∀ s, p3TrUnpackU64Push f5 4 s = v3 :: v2 :: v1 :: v0 :: s := fun _ => rfl
  dsimp only at hv1 hv2 ⊢
  have hh1Sz : (Sha256.sha256 ((((p3Fn3Dom1 ++ f0.extract 0 1024) ++ p3Fn3VkDigest) ++ f5) ++ f6)).size = 32 := p3_sha256_size _
  generalize hh1Eq : Sha256.sha256 ((((p3Fn3Dom1 ++ f0.extract 0 1024) ++ p3Fn3VkDigest) ++ f5) ++ f6) = h1 at hh1Sz hv1 hv2 ⊢
  have he1Dig : (p3SqueezeEF3 h1 h1).1.size = 32 := p3_squeezeEF3_dig_size h1 h1 hh1Sz
  generalize he1Eq : p3SqueezeEF3 h1 h1 = e1 at he1Dig hv2 ⊢
  have hh2Sz : (Sha256.sha256 (e1.1 ++ f0.extract 1024 f0.size)).size = 32 := p3_sha256_size _
  generalize hh2Eq : Sha256.sha256 (e1.1 ++ f0.extract 1024 f0.size) = h2 at hh2Sz hv2 ⊢
  have hf0Lo : (f0.extract 0 1024).data.size = 1024 := by
    change (f0.extract 0 1024).size = 1024; rw [ba_size_extract _ _ _ (by decide)]; omega
  have hf0Hi : (f0.extract 1024 f0.size).data.size ≤ 9000 := by
    change (f0.extract 1024 f0.size).size ≤ 9000; rw [ba_size_extract _ _ _ (by omega)]; omega
  have hbeg1 : RunsTo 1
      { ops := p3FnOps_3, ip := 1, codeSep := cs,
        stack := f5 :: f6 :: f5 :: f9 :: f1 :: f8 :: f3 :: f7 :: f2 :: f0 :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_3, ip := 2, codeSep := cs,
        stack := f5 :: f6 :: f5 :: f9 :: f1 :: f8 :: f3 :: f7 :: f2 :: f0 :: r,
        altStack := alt, controlStack := .loop 1 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
    runsTo_begin _ rfl hact (p3_fn3_lt 1 (by decide)) (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c0 1 (by decide)))
  have hbeg2 : RunsTo 1
      { ops := p3FnOps_3, ip := 23, codeSep := cs,
        stack := f6 :: f6 :: v3 :: v2 :: v1 :: v0 :: f5 :: f9 :: f1 :: f8 :: f3 :: f7 :: f2 :: f0 :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_3, ip := 24, codeSep := cs,
        stack := f6 :: f6 :: v3 :: v2 :: v1 :: v0 :: f5 :: f9 :: f1 :: f8 :: f3 :: f7 :: f2 :: f0 :: r,
        altStack := alt, controlStack := .loop 23 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
    runsTo_begin _ rfl hact (p3_fn3_lt 23 (by decide)) (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c0 23 (by decide)))
  have hloop1 := p3_fn3_loop1 tx idx cfg hcfg fn htbl alt cs ctrl hact 4 f5
    (f6 :: f5 :: f9 :: f1 :: f8 :: f3 :: f7 :: f2 :: f0 :: r) (by decide) (by decide) hf5 hu5
  have hloop2 := p3_fn3_loop2 tx idx cfg hcfg fn alt cs ctrl hact 4 f6
    (f6 :: v3 :: v2 :: v1 :: v0 :: f5 :: f9 :: f1 :: f8 :: f3 :: f7 :: f2 :: f0 :: r) (by decide) (by decide) hf6 hz6
  have hdom1 := p3_fn3_build_dom1 tx idx cfg hcfg fn htbl alt cs ctrl hact
    (f6 :: v3 :: v2 :: v1 :: v0 :: f5 :: f9 :: f1 :: f8 :: f3 :: f7 :: f2 :: f0 :: r)
  have hsq1 := p3_fn3_squeeze3 p3FnOps_3 92 (by rw [p3FnOps_3_size]; decide)
    (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c2 12 (by decide))) (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c2 13 (by decide)))
    (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c2 14 (by decide))) (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c2 15 (by decide)))
    (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c2 16 (by decide))) (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c2 17 (by decide)))
    tx idx cfg hcfg fn htbl alt cs ctrl hact h1 h1 4 (by decide) hh1Sz hv1
    (v3 :: v2 :: v1 :: v0 :: f9 :: f1 :: f8 :: f3 :: f7 :: f2 :: f0 :: r)
  rw [he1Eq] at hsq1
  have hsq2 := p3_fn3_squeeze3 p3FnOps_3 109 (by rw [p3FnOps_3_size]; decide)
    (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c2 29 (by decide))) (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c2 30 (by decide)))
    (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c2 31 (by decide))) (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c2 32 (by decide)))
    (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c2 33 (by decide))) (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c2 34 (by decide)))
    tx idx cfg hcfg fn htbl alt cs ctrl hact h2 h2 4 (by decide) hh2Sz hv2
    (encodeScriptNum e1.2.2.2.2 :: encodeScriptNum e1.2.2.2.1 :: encodeScriptNum e1.2.2.1 ::
      v3 :: v2 :: v1 :: v0 :: f9 :: f1 :: f8 :: f3 :: f7 :: f2 :: f0 :: r)
  apply rt_cast_cost (by decide : 1 + (1 + (64 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (44 + (1 + (63 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (81 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 81)))))))))))))))))))))))))))))))))))))))) = 370)
  apply rt_over hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 0 (by decide))
  apply runsTo_trans hbeg1
  apply runsTo_trans hloop1
  rw [hvEq]
  apply rt_drop hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 16 (by decide))
  apply rt_smallInt 4 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 17 (by decide))
  apply rt_roll hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 18 (by decide)) (fitsNum_small 4 (by decide)) (item := f6) rfl
  apply rt_size hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 19 (by decide))
  rw [show f6.data.size = 32 from hf6]
  apply rt_push (.direct 1) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 20 (by decide)) (by decide) (by decide)
  rw [p3_enc_32]
  apply rt_numEqVerify hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 21 (by decide)) (fitsNum_small 32 (by decide)) (fitsNum_small 32 (by decide)) rfl
  apply rt_dup hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 22 (by decide))
  apply runsTo_trans hbeg2
  apply runsTo_trans hloop2
  apply rt_drop hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c0 35 (by decide))
  apply runsTo_trans hdom1
  apply rt_smallInt 13 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 37 (by decide))
  apply rt_pick hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 38 (by decide)) (fitsNum_small 13 (by decide)) (item := f0) rfl
  apply rt_push (.direct 2) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c1 39 (by decide)) (by decide) (by decide)
  rw [p3_enc_1024]
  apply rt_split hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 0 (by decide)) (fitsNum_small 1024 (by decide)) (by change 1024 ≤ f0.size; omega)
  apply rt_drop hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 1 (by decide))
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 2 (by decide)) (by rw [ba_data_append, Array.size_append, p3Fn3Dom1_size, hf0Lo]; decide)
  apply rt_push (.direct 32) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 3 (by decide)) (by decide) (by decide)
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 4 (by decide)) (by simp only [ba_data_append, Array.size_append, p3Fn3Dom1_size, hf0Lo, p3Fn3VkDigest_size]; decide)
  apply rt_smallInt 6 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 5 (by decide))
  apply rt_roll hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 6 (by decide)) (fitsNum_small 6 (by decide)) (item := f5) rfl
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 7 (by decide)) (by simp only [p3_ba_data_append', ba_data_append, Array.size_append, p3Fn3Dom1_size, hf0Lo, p3Fn3VkDigest_size, show f5.data.size = 32 from hf5, Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_swap hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 8 (by decide))
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 9 (by decide)) (by simp only [p3_ba_data_append', ba_data_append, Array.size_append, p3Fn3Dom1_size, hf0Lo, p3Fn3VkDigest_size, show f5.data.size = 32 from hf5, show f6.data.size = 32 from hf6, Array.size, List.length_cons, List.length_nil]; omega)
  apply rt_sha256 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 10 (by decide))
  rw [show ByteArray.mk #[0x24, 0x97, 0x55, 0x08, 0x83, 0x3b, 0x89, 0x32, 0x0f, 0x7b, 0x8a, 0x2a, 0x70, 0x86, 0xbb, 0xca, 0x90, 0xba, 0x9e, 0xfe, 0x3f, 0xd0, 0x71, 0xd9, 0x56, 0x12, 0x64, 0x23, 0xf7, 0xa9, 0x2e, 0xb7] = p3Fn3VkDigest from rfl]
  rw [hh1Eq]
  apply rt_dup hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 11 (by decide))
  apply runsTo_trans hsq1
  apply rt_smallInt 15 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 18 (by decide))
  apply rt_pick hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 19 (by decide)) (fitsNum_small 15 (by decide)) (item := f0) rfl
  apply rt_push (.direct 2) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 20 (by decide)) (by decide) (by decide)
  rw [p3_enc_1024]
  apply rt_split hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 21 (by decide)) (fitsNum_small 1024 (by decide)) (by change 1024 ≤ f0.size; omega)
  apply rt_nip hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 22 (by decide))
  apply rt_nip hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 23 (by decide))
  apply rt_swap hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 24 (by decide))
  apply rt_swap hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 25 (by decide))
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 26 (by decide)) (by rw [ba_data_append, Array.size_append, show e1.1.data.size = 32 from he1Dig]; omega)
  apply rt_sha256 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 27 (by decide))
  rw [hh2Eq]
  apply rt_dup hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 28 (by decide))
  exact hsq2

private theorem p3_fn3_segB (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (e2Dig e2Buf : ByteArray) (fp6 fp5 fp4 fp3 fp2 fp1 v3 v2 v1 v0 f9 f1 f8 f3 f7 f2 f0 : ByteArray)
    (r : List ByteArray)
    (he2Dig : e2Dig.size = 32)
    (hf2 : f2.size ≤ 9000) (hf7 : f7.size ≤ 100) (hf3 : f3.size ≤ 9000)
    (hf8 : f8.size ≤ 100) (hf1 : f1.size ≤ 9000) (hf9 : f9.size ≤ 100)
    (hpow1 : p3Pow28Valid (Sha256.sha256 ((e2Dig ++ p3Fn3Dom3) ++ f2)) f7)
    (hv3 : let p1 := p3Pow28Next (Sha256.sha256 ((e2Dig ++ p3Fn3Dom3) ++ f2)) f7
           p3SqueezeEF3Valid p1.1 p1.2)
    (hpow14 : let p1 := p3Pow28Next (Sha256.sha256 ((e2Dig ++ p3Fn3Dom3) ++ f2)) f7
              let e3 := p3SqueezeEF3 p1.1 p1.2
              let h4 := Sha256.sha256 ((e3.1 ++ p3Fn3Dom4) ++ f3)
              p3Pow14Valid h4 f8)
    (hv4 : let p1 := p3Pow28Next (Sha256.sha256 ((e2Dig ++ p3Fn3Dom3) ++ f2)) f7
           let e3 := p3SqueezeEF3 p1.1 p1.2
           let h4 := Sha256.sha256 ((e3.1 ++ p3Fn3Dom4) ++ f3)
           let h5 := Sha256.sha256 (h4 ++ f8)
           let w5 := p3FsWord h5 h5
           p3SqueezeEF3Valid w5.1 w5.2.1)
    (hpow2 : let p1 := p3Pow28Next (Sha256.sha256 ((e2Dig ++ p3Fn3Dom3) ++ f2)) f7
             let e3 := p3SqueezeEF3 p1.1 p1.2
             let h4 := Sha256.sha256 ((e3.1 ++ p3Fn3Dom4) ++ f3)
             let h5 := Sha256.sha256 (h4 ++ f8)
             let w5 := p3FsWord h5 h5
             let e4 := p3SqueezeEF3 w5.1 w5.2.1
             let h6 := Sha256.sha256 (e4.1 ++ f1)
             p3Pow28Valid h6 f9) :
    RunsTo 976
      { ops := p3FnOps_3, ip := 115, codeSep := cs,
        stack := e2Buf :: e2Dig :: fp6 :: fp5 :: fp4 :: fp3 :: fp2 :: fp1 :: v3 :: v2 :: v1 :: v0 ::
          f9 :: f1 :: f8 :: f3 :: f7 :: f2 :: f0 :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_3, ip := p3FnOps_3.size, codeSep := cs,
        stack := let h3 := Sha256.sha256 ((e2Dig ++ p3Fn3Dom3) ++ f2)
                 let p1 := p3Pow28Next h3 f7
                 let e3 := p3SqueezeEF3 p1.1 p1.2
                 let h4 := Sha256.sha256 ((e3.1 ++ p3Fn3Dom4) ++ f3)
                 let h5 := Sha256.sha256 (h4 ++ f8)
                 let w5 := p3FsWord h5 h5
                 let e4 := p3SqueezeEF3 w5.1 w5.2.1
                 let h6 := Sha256.sha256 (e4.1 ++ f1)
                 let p2 := p3Pow28Next h6 f9
                 let base :=
                   encodeScriptNum e4.2.2.2.2 :: encodeScriptNum e4.2.2.2.1 :: encodeScriptNum e4.2.2.1 ::
                   encodeScriptNum e3.2.2.2.2 :: encodeScriptNum e3.2.2.2.1 :: encodeScriptNum e3.2.2.1 ::
                   fp6 :: fp5 :: fp4 :: fp3 :: fp2 :: fp1 :: v3 :: v2 :: v1 :: v0 :: f1 :: f3 :: f2 :: f0 :: r
                 let qs := p3SqueezeQueries 17 p2.1 p2.2 base
                 qs.1 :: qs.2.2,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only at hpow1 hv3 hpow14 hv4 hpow2 ⊢
  have hh3Sz : (Sha256.sha256 ((e2Dig ++ p3Fn3Dom3) ++ f2)).size = 32 := p3_sha256_size _
  generalize hh3Eq : Sha256.sha256 ((e2Dig ++ p3Fn3Dom3) ++ f2) = h3 at hh3Sz hpow1 hv3 hpow14 hv4 hpow2 ⊢
  have hp1Dig : (p3Pow28Next h3 f7).1.size = 32 := p3_sha256_size _
  have hp1Buf : (p3Pow28Next h3 f7).2.size = 24 := by
    change ((Sha256.sha256 (h3 ++ f7)).extract 0 24).size = 24
    rw [ba_size_extract _ _ _ (by decide), p3_sha256_size]; decide
  generalize hp1Eq : p3Pow28Next h3 f7 = p1 at hp1Dig hp1Buf hv3 hpow14 hv4 hpow2 ⊢
  have he3Dig : (p3SqueezeEF3 p1.1 p1.2).1.size = 32 := p3_squeezeEF3_dig_size p1.1 p1.2 hp1Dig
  generalize he3Eq : p3SqueezeEF3 p1.1 p1.2 = e3 at he3Dig hpow14 hv4 hpow2 ⊢
  have hh4Sz : (Sha256.sha256 ((e3.1 ++ p3Fn3Dom4) ++ f3)).size = 32 := p3_sha256_size _
  generalize hh4Eq : Sha256.sha256 ((e3.1 ++ p3Fn3Dom4) ++ f3) = h4 at hh4Sz hpow14 hv4 hpow2 ⊢
  have hh5Sz : (Sha256.sha256 (h4 ++ f8)).size = 32 := p3_sha256_size _
  have hw5Eq0 : p3FsWord (Sha256.sha256 (h4 ++ f8)) (Sha256.sha256 (h4 ++ f8)) =
      (Sha256.sha256 (h4 ++ f8), (Sha256.sha256 (h4 ++ f8)).extract 0 24,
       p3WordBE ((Sha256.sha256 (h4 ++ f8)).extract 24 32)) := by
    unfold p3FsWord; simp [hh5Sz]
  generalize hh5Eq : Sha256.sha256 (h4 ++ f8) = h5 at hh5Sz hw5Eq0 hv4 hpow2 ⊢
  have hw5Dig : (p3FsWord h5 h5).1.size = 32 := by rw [hw5Eq0]; exact hh5Sz
  have hw5Buf : (p3FsWord h5 h5).2.1.size = 24 := by
    rw [hw5Eq0]; rw [ba_size_extract _ _ _ (by decide), hh5Sz]; decide
  have hw5Fit : FitsNum (p3FsWord h5 h5).2.2 := by
    rw [hw5Eq0]; exact p3_wordBE_fits _ (by rw [ba_size_extract _ _ _ (by decide), hh5Sz]; decide)
  have hw5Mod : Int.tmod (p3FsWord h5 h5).2.2 (Int.ofNat 16384) = 0 := by
    rw [hw5Eq0, p3_tmod_nonneg _ _ (p3_wordBE_nonneg _) (by decide)]
    dsimp only [p3Pow14Valid] at hpow14
    rw [hh5Eq] at hpow14
    exact hpow14
  generalize hw5Eq : p3FsWord h5 h5 = w5 at hw5Dig hw5Buf hw5Fit hw5Mod hv4 hpow2 ⊢
  have he4Dig : (p3SqueezeEF3 w5.1 w5.2.1).1.size = 32 := p3_squeezeEF3_dig_size w5.1 w5.2.1 hw5Dig
  generalize he4Eq : p3SqueezeEF3 w5.1 w5.2.1 = e4 at he4Dig hpow2 ⊢
  have hh6Sz : (Sha256.sha256 (e4.1 ++ f1)).size = 32 := p3_sha256_size _
  generalize hh6Eq : Sha256.sha256 (e4.1 ++ f1) = h6 at hh6Sz hpow2 ⊢
  have hp2Buf : (p3Pow28Next h6 f9).2.size = 24 := by
    change ((Sha256.sha256 (h6 ++ f9)).extract 0 24).size = 24
    rw [ba_size_extract _ _ _ (by decide), p3_sha256_size]; decide
  generalize hp2Eq : p3Pow28Next h6 f9 = p2 at hp2Buf ⊢
  have hdom3 := p3_fn3_build_dom3 tx idx cfg hcfg fn htbl alt cs ctrl hact
    (e2Dig :: f2 :: fp6 :: fp5 :: fp4 :: fp3 :: fp2 :: fp1 :: v3 :: v2 :: v1 :: v0 ::
      f9 :: f1 :: f8 :: f3 :: f7 :: f2 :: f0 :: r)
  have hsq3 := p3_fn3_squeeze3 p3FnOps_3 181 (by rw [p3FnOps_3_size]; decide)
    (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c4 21 (by decide))) (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c4 22 (by decide)))
    (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c4 23 (by decide))) (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c4 24 (by decide)))
    (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c4 25 (by decide))) (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c4 26 (by decide)))
    tx idx cfg hcfg fn htbl alt cs ctrl hact p1.1 p1.2 3 (by decide) hp1Buf hv3
    (fp6 :: fp5 :: fp4 :: fp3 :: fp2 :: fp1 :: v3 :: v2 :: v1 :: v0 :: f9 :: f1 :: f8 :: f3 :: f2 :: f0 :: r)
  rw [he3Eq] at hsq3
  have hdom4 := p3_fn3_build_dom4 tx idx cfg hcfg fn htbl alt cs ctrl hact
    (e3.1 :: f3 :: f8 ::
      encodeScriptNum e3.2.2.2.2 :: encodeScriptNum e3.2.2.2.1 :: encodeScriptNum e3.2.2.1 ::
      fp6 :: fp5 :: fp4 :: fp3 :: fp2 :: fp1 :: v3 :: v2 :: v1 :: v0 :: f9 :: f1 :: f3 :: f2 :: f0 :: r)
  have hsq4 := p3_fn3_squeeze3 p3FnOps_3 238 (by rw [p3FnOps_3_size]; decide)
    (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c5 38 (by decide))) (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c5 39 (by decide)))
    (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c6 0 (by decide))) (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c6 1 (by decide)))
    (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c6 2 (by decide))) (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c6 3 (by decide)))
    tx idx cfg hcfg fn htbl alt cs ctrl hact w5.1 w5.2.1 3 (by decide) hw5Buf hv4
    (encodeScriptNum e3.2.2.2.2 :: encodeScriptNum e3.2.2.2.1 :: encodeScriptNum e3.2.2.1 ::
      fp6 :: fp5 :: fp4 :: fp3 :: fp2 :: fp1 :: v3 :: v2 :: v1 :: v0 :: f9 :: f1 :: f3 :: f2 :: f0 :: r)
  rw [he4Eq] at hsq4
  let base :=
    encodeScriptNum e4.2.2.2.2 :: encodeScriptNum e4.2.2.2.1 :: encodeScriptNum e4.2.2.1 ::
    encodeScriptNum e3.2.2.2.2 :: encodeScriptNum e3.2.2.2.1 :: encodeScriptNum e3.2.2.1 ::
    fp6 :: fp5 :: fp4 :: fp3 :: fp2 :: fp1 :: v3 :: v2 :: v1 :: v0 :: f1 :: f3 :: f2 :: f0 :: r
  have hbeg3 : RunsTo 1
      { ops := p3FnOps_3, ip := 258, codeSep := cs,
        stack := p2.2 :: p2.1 :: base,
        altStack := encodeScriptNum (Int.ofNat 17) :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_3, ip := 259, codeSep := cs,
        stack := p2.2 :: p2.1 :: base,
        altStack := encodeScriptNum (Int.ofNat 17) :: alt,
        controlStack := .loop 258 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
    runsTo_begin _ rfl hact (p3_fn3_lt 258 (by decide)) (p3_fn3_get_eq rfl _ _ _ (p3Fn3_op_c6 18 (by decide)))
  have hloop3 := p3_fn3_loop3 tx idx cfg hcfg fn htbl alt cs ctrl hact 17 p2.1 p2.2 3 base
    (by decide) (by decide) (by decide) hp2Buf
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (175 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 25 + (81 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (59 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 15 + (1 + (1 + (1 + (1 + (81 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 25 + (1 + (1 + (1 + (459 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 976)
  apply rt_push (.direct 1) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 35 (by decide)) (by decide) (by decide)
  rw [p3_enc_17]
  apply rt_pick hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 36 (by decide)) (fitsNum_small 17 (by decide)) (item := f2) rfl
  apply rt_nip hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 37 (by decide))
  apply rt_swap hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c2 38 (by decide))
  apply runsTo_trans hdom3
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 12 (by decide)) (by rw [ba_data_append, Array.size_append, p3Fn3Dom3_size]; change e2Dig.size + 320 ≤ 10000; omega)
  apply rt_swap hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 13 (by decide))
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 14 (by decide)) (by simp only [ba_data_append, Array.size_append, p3Fn3Dom3_size]; change e2Dig.size + 320 + f2.size ≤ 10000; omega)
  apply rt_sha256 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 15 (by decide))
  rw [hh3Eq]
  apply rt_dup hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 16 (by decide))
  apply rt_drop hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 17 (by decide))
  apply rt_smallInt 15 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 18 (by decide))
  apply rt_push (.direct 1) p3FnId_58 hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 19 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn58 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 20 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_58) decode_p3FnBody_58
    ⟨hcfg, htbl, rfl, rfl, rfl, 15, h3, f7,
      fp6 :: fp5 :: fp4 :: fp3 :: fp2 :: fp1 :: v3 :: v2 :: v1 :: v0 :: f9 :: f1 :: f8 :: f3 :: f7 :: f2 :: f0 :: r,
      fp6 :: fp5 :: fp4 :: fp3 :: fp2 :: fp1 :: v3 :: v2 :: v1 :: v0 :: f9 :: f1 :: f8 :: f3 :: f2 :: f0 :: r,
      by decide, by decide, by omega, rfl, hpow1, rfl, rfl⟩
  rw [hp1Eq]
  apply runsTo_trans hsq3
  apply rt_push (.direct 1) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 27 (by decide)) (by decide) (by decide)
  rw [p3_enc_17]
  apply rt_roll hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 28 (by decide)) (fitsNum_small 17 (by decide)) (item := f8) rfl
  apply rt_push (.direct 1) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 29 (by decide)) (by decide) (by decide)
  rw [p3_enc_18]
  apply rt_pick hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 30 (by decide)) (fitsNum_small 18 (by decide)) (item := f3) rfl
  apply rt_rot hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 31 (by decide))
  apply rt_drop hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 32 (by decide))
  apply rt_rot hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c4 33 (by decide))
  apply runsTo_trans hdom4
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 20 (by decide)) (by rw [ba_data_append, Array.size_append, p3Fn3Dom4_size, show e3.1.data.size = 32 from he3Dig]; decide)
  apply rt_swap hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 21 (by decide))
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 22 (by decide)) (by simp only [ba_data_append, Array.size_append, p3Fn3Dom4_size, show e3.1.data.size = 32 from he3Dig]; change 32 + 168 + f3.size ≤ 10000; omega)
  apply rt_sha256 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 23 (by decide))
  rw [hh4Eq]
  apply rt_dup hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 24 (by decide))
  apply rt_rot hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 25 (by decide))
  apply rt_nip hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 26 (by decide))
  apply rt_swap hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 27 (by decide))
  apply rt_swap hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 28 (by decide))
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 29 (by decide)) (by rw [ba_data_append, Array.size_append, show h4.data.size = 32 from hh4Sz]; change 32 + f8.size ≤ 10000; omega)
  apply rt_sha256 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 30 (by decide))
  rw [hh5Eq]
  apply rt_dup hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 31 (by decide))
  apply rt_push (.direct 1) p3FnId_51 hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 32 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn51 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 33 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_51) decode_p3FnBody_51
    ⟨hcfg, rfl, rfl, rfl, h5, h5,
      encodeScriptNum e3.2.2.2.2 :: encodeScriptNum e3.2.2.2.1 :: encodeScriptNum e3.2.2.1 ::
        fp6 :: fp5 :: fp4 :: fp3 :: fp2 :: fp1 :: v3 :: v2 :: v1 :: v0 :: f9 :: f1 :: f3 :: f2 :: f0 :: r,
      Or.inr ⟨by omega, by omega⟩, rfl, rfl⟩
  rw [hw5Eq]
  apply rt_push (.direct 2) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 34 (by decide)) (by decide) (by decide)
  rw [p3_enc_16384]
  apply rt_mod hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 35 (by decide)) hw5Fit (fitsNum_small 16384 (by decide)) (by decide)
    (by rw [hw5Mod]; exact fitsNum_small 0 (by decide))
  rw [hw5Mod]
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 36 (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_numEqVerify hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c5 37 (by decide)) (fitsNum_small 0 (by decide)) (fitsNum_small 0 (by decide)) rfl
  apply runsTo_trans hsq4
  apply rt_push (.direct 1) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 4 (by decide)) (by decide) (by decide)
  rw [p3_enc_19]
  apply rt_pick hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 5 (by decide)) (fitsNum_small 19 (by decide)) (item := f1) rfl
  apply rt_nip hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 6 (by decide))
  apply rt_swap hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 7 (by decide))
  apply rt_swap hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 8 (by decide))
  apply rt_cat hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 9 (by decide)) (by rw [ba_data_append, Array.size_append, show e4.1.data.size = 32 from he4Dig]; change 32 + f1.size ≤ 10000; omega)
  apply rt_sha256 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 10 (by decide))
  rw [hh6Eq]
  apply rt_dup hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 11 (by decide))
  apply rt_drop hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 12 (by decide))
  apply rt_push (.direct 1) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 13 (by decide)) (by decide) (by decide)
  rw [p3_enc_17]
  apply rt_push (.direct 1) p3FnId_58 hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 14 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn58 hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 15 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_58) decode_p3FnBody_58
    ⟨hcfg, htbl, rfl, rfl, rfl, 17, h6, f9,
      encodeScriptNum e4.2.2.2.2 :: encodeScriptNum e4.2.2.2.1 :: encodeScriptNum e4.2.2.1 ::
        encodeScriptNum e3.2.2.2.2 :: encodeScriptNum e3.2.2.2.1 :: encodeScriptNum e3.2.2.1 ::
        fp6 :: fp5 :: fp4 :: fp3 :: fp2 :: fp1 :: v3 :: v2 :: v1 :: v0 :: f9 :: f1 :: f3 :: f2 :: f0 :: r,
      base,
      by decide, by decide, by omega, rfl, hpow2, rfl, rfl⟩
  rw [hp2Eq]
  apply rt_push (.direct 1) _ hcfg hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 16 (by decide)) (by decide) (by decide)
  rw [p3_enc_17]
  apply rt_toAlt hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 17 (by decide))
  apply runsTo_trans hbeg3
  apply runsTo_trans hloop3
  apply rt_fromAlt hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 31 (by decide))
  apply rt_drop hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 32 (by decide))
  apply rt_drop hact (p3_fn3_lt _ (by decide)) (p3Fn3_op_c6 33 (by decide))
  rw [p3FnOps_3_size]
  exact runsTo_refl _

/-- **Certified `fn[3]` (`id=0x4e`, `PLONKY3_TRANSCRIPT`, 1346 steps):** verifies canonical `f5` `< P`,
    `f6` zero-padded 8th bytes, two 28-bit PoWs (`f7`, `f9`), one 14-bit Commit PoW (`f8`),
    and derives all 12 `Fp` challenges (`alpha, zeta, beta0, beta1`) + 17 query indices (`q0..q16`)
    + final transcript digest (`qDig`) via the exact Plonky3 SHA-256 Fiat-Shamir chain. -/
theorem cert_p3_fn3 :
    FnSpec p3FnOps_3 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 1346 ∧
      ∃ (f0 f2 f7 f3 f8 f1 f9 f5 f6 : ByteArray) (r : List ByteArray),
        1024 ≤ f0.size ∧ f0.size ≤ 9000 ∧
        f2.size ≤ 9000 ∧ f7.size ≤ 100 ∧ f3.size ≤ 9000 ∧
        f8.size ≤ 100 ∧ f1.size ≤ 9000 ∧ f9.size ≤ 100 ∧
        f5.size = 32 ∧ f6.size = 32 ∧
        p3TranscriptValid f0 f2 f7 f3 f8 f1 f9 f5 f6 ∧
        sin = f6 :: f5 :: f9 :: f1 :: f8 :: f3 :: f7 :: f2 :: f0 :: r ∧
        let tr := p3TranscriptEval f0 f2 f7 f3 f8 f1 f9 f5 f6
          (p3TrUnpackU64Push f5 4 (f1 :: f3 :: f2 :: f0 :: r))
        sout = tr.qDig :: tr.qStack) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, f0, f2, f7, f3, f8, f1, f9, f5, f6, r,
    hf0Lo, hf0Hi, hf2, hf7, hf3, hf8, hf1, hf9, hf5, hf6, hvalid, rfl, rfl⟩
  rcases hvalid with ⟨hu5, hz6, hv1, hv2, hpow1, hv3, hpow14, hv4, hpow2⟩
  have hA := p3_fn3_segA tx idx cfg hcfg fnOut htbl altOut cs ctrl hact
    f0 f2 f7 f3 f8 f1 f9 f5 f6 r ⟨hf0Lo, hf0Hi⟩ hf5 hf6 hu5 hz6 hv1 hv2
  let v0 := encodeScriptNum (Int.ofNat (decodeNatLE (f5.extract 0 8).data.toList))
  let f5_1 := f5.extract 8 f5.size
  let v1 := encodeScriptNum (Int.ofNat (decodeNatLE (f5_1.extract 0 8).data.toList))
  let f5_2 := f5_1.extract 8 f5_1.size
  let v2 := encodeScriptNum (Int.ofNat (decodeNatLE (f5_2.extract 0 8).data.toList))
  let f5_3 := f5_2.extract 8 f5_2.size
  let v3 := encodeScriptNum (Int.ofNat (decodeNatLE (f5_3.extract 0 8).data.toList))
  have hvEq : ∀ s, p3TrUnpackU64Push f5 4 s = v3 :: v2 :: v1 :: v0 :: s := fun _ => rfl
  rw [hvEq] at hA
  unfold p3TranscriptEval; dsimp only at hA hpow1 hv3 hpow14 hv4 hpow2 ⊢; rw [hvEq]
  have hh2Sz : (Sha256.sha256 ((p3SqueezeEF3 (Sha256.sha256 ((((p3Fn3Dom1 ++ f0.extract 0 1024) ++ p3Fn3VkDigest) ++ f5) ++ f6)) (Sha256.sha256 ((((p3Fn3Dom1 ++ f0.extract 0 1024) ++ p3Fn3VkDigest) ++ f5) ++ f6))).1 ++ f0.extract 1024 f0.size)).size = 32 := p3_sha256_size _
  have he2Dig : (p3SqueezeEF3 (Sha256.sha256 ((p3SqueezeEF3 (Sha256.sha256 ((((p3Fn3Dom1 ++ f0.extract 0 1024) ++ p3Fn3VkDigest) ++ f5) ++ f6)) (Sha256.sha256 ((((p3Fn3Dom1 ++ f0.extract 0 1024) ++ p3Fn3VkDigest) ++ f5) ++ f6))).1 ++ f0.extract 1024 f0.size)) (Sha256.sha256 ((p3SqueezeEF3 (Sha256.sha256 ((((p3Fn3Dom1 ++ f0.extract 0 1024) ++ p3Fn3VkDigest) ++ f5) ++ f6)) (Sha256.sha256 ((((p3Fn3Dom1 ++ f0.extract 0 1024) ++ p3Fn3VkDigest) ++ f5) ++ f6))).1 ++ f0.extract 1024 f0.size))).1.size = 32 :=
    p3_squeezeEF3_dig_size _ _ hh2Sz
  generalize he1Eq : p3SqueezeEF3 (Sha256.sha256 ((((p3Fn3Dom1 ++ f0.extract 0 1024) ++ p3Fn3VkDigest) ++ f5) ++ f6)) (Sha256.sha256 ((((p3Fn3Dom1 ++ f0.extract 0 1024) ++ p3Fn3VkDigest) ++ f5) ++ f6)) = e1 at hA he2Dig hpow1 hv3 hpow14 hv4 hpow2 ⊢
  generalize he2Eq : p3SqueezeEF3 (Sha256.sha256 (e1.1 ++ f0.extract 1024 f0.size)) (Sha256.sha256 (e1.1 ++ f0.extract 1024 f0.size)) = e2 at hA he2Dig hpow1 hv3 hpow14 hv4 hpow2 ⊢
  have hB := p3_fn3_segB tx idx cfg hcfg fnOut htbl altOut cs ctrl hact
    e2.1 e2.2.1
    (encodeScriptNum e2.2.2.2.2) (encodeScriptNum e2.2.2.2.1) (encodeScriptNum e2.2.2.1)
    (encodeScriptNum e1.2.2.2.2) (encodeScriptNum e1.2.2.2.1) (encodeScriptNum e1.2.2.1)
    v3 v2 v1 v0 f9 f1 f8 f3 f7 f2 f0 r he2Dig hf2 hf7 hf3 hf8 hf1 hf9 hpow1 hv3 hpow14 hv4 hpow2
  exact rt_cast_cost (by decide : 370 + 976 = 1346) (runsTo_trans hA hB)

private theorem p3_squeezeQueries_append :
    ∀ (n : Nat) (dig buf : ByteArray) (acc tail : List ByteArray),
      let r1 := p3SqueezeQueries n dig buf acc
      let r2 := p3SqueezeQueries n dig buf (acc ++ tail)
      r2.1 = r1.1 ∧ r2.2.1 = r1.2.1 ∧ r2.2.2 = r1.2.2 ++ tail
  | 0, _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | k + 1, dig, buf, acc, tail => by
    rw [p3SqueezeQueries_succ, p3SqueezeQueries_succ]
    simpa [List.cons_append] using p3_squeezeQueries_append k (p3FsWord dig buf).1 (p3FsWord dig buf).2.1
      (encodeScriptNum ((p3FsWord dig buf).2.2 % 8388608) :: acc) tail

private theorem p3_squeezeQueries_len :
    ∀ (n : Nat) (dig buf : ByteArray) (acc : List ByteArray),
      (p3SqueezeQueries n dig buf acc).2.2.length = n + acc.length
  | 0, _, _, acc => by simp [p3SqueezeQueries]
  | k + 1, dig, buf, acc => by
    rw [p3SqueezeQueries_succ, p3_squeezeQueries_len]; simp; omega

private theorem p3_trUnpackU64Push_append :
    ∀ (n : Nat) (bs : ByteArray) (acc tail : List ByteArray),
      p3TrUnpackU64Push bs n (acc ++ tail) = p3TrUnpackU64Push bs n acc ++ tail
  | 0, _, _, _ => rfl
  | k + 1, bs, acc, tail => by
    rw [p3TrUnpackU64Push_succ, p3TrUnpackU64Push_succ]
    simpa [List.cons_append] using p3_trUnpackU64Push_append k (bs.extract 8 bs.size)
      (encodeScriptNum (Int.ofNat (decodeNatLE (bs.extract 0 8).data.toList)) :: acc) tail

private theorem p3_transcriptEval_append (f0 f2 f7 f3 f8 f1 f9 f5 f6 : ByteArray)
    (acc tail : List ByteArray) :
    let r1 := p3TranscriptEval f0 f2 f7 f3 f8 f1 f9 f5 f6 acc
    let r2 := p3TranscriptEval f0 f2 f7 f3 f8 f1 f9 f5 f6 (acc ++ tail)
    r2.qDig = r1.qDig ∧ r2.qStack = r1.qStack ++ tail := by
  unfold p3TranscriptEval
  dsimp only
  refine let h := p3_squeezeQueries_append 17 _ _ _ tail; ⟨h.1, h.2.2⟩

private theorem p3_removeAt_append_idx (pre : List ByteArray) (x : ByteArray) (post : List ByteArray) :
    removeAt pre.length (pre ++ x :: post) = some (x, pre ++ post) := by
  induction pre with
  | nil => rfl
  | cons hd tl ih => simp [removeAt, ih]

/-- **Certified `fn[42]` (`id=0x31`, `TRANSCRIPT_WRAP`, 1364 steps):** rolls the 4 header blobs into
    canonical `fn[3]` input order, runs `cert_p3_fn3`, and drops the 3 cap blobs (`f0`, `f3`, `f1`)
    leaving `f2` (openings), `v0..v3`, `alpha/zeta/beta0/beta1`, `q0..q16`, and `qDig`. -/
theorem cert_p3_fn42 :
    FnSpec p3FnOps_42 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 1364 ∧
      ∃ (k : Nat) (f0 f2 f7 f3 f8 f1 f9 f5 f6 : ByteArray) (s0 r : List ByteArray),
        k < 256 ^ 9 ∧
        removeAt k (f8 :: f3 :: f7 :: f2 :: f0 :: f9 :: f6 :: f5 :: s0) =
          some (f1, f8 :: f3 :: f7 :: f2 :: f0 :: f9 :: f6 :: f5 :: r) ∧
        1024 ≤ f0.size ∧ f0.size ≤ 9000 ∧
        f2.size ≤ 9000 ∧ f7.size ≤ 100 ∧ f3.size ≤ 9000 ∧
        f8.size ≤ 100 ∧ f1.size ≤ 9000 ∧ f9.size ≤ 100 ∧
        f5.size = 32 ∧ f6.size = 32 ∧
        p3TranscriptValid f0 f2 f7 f3 f8 f1 f9 f5 f6 ∧
        sin = encodeScriptNum (Int.ofNat k) :: f8 :: f3 :: f7 :: f2 :: f0 :: f9 :: f6 :: f5 :: s0 ∧
        let tr := p3TranscriptEval f0 f2 f7 f3 f8 f1 f9 f5 f6
          (p3TrUnpackU64Push f5 4 (f2 :: r))
        sout = tr.qDig :: tr.qStack) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, k, f0, f2, f7, f3, f8, f1, f9, f5, f6, s0, r,
    hkLt, hremK, hf0Lo, hf0Hi, hf2, hf7, hf3, hf8, hf1, hf9, hf5, hf6, hvalid, rfl, rfl⟩
  let baseEmpty := p3TranscriptEval f0 f2 f7 f3 f8 f1 f9 f5 f6 (p3TrUnpackU64Push f5 4 [])
  let trFull := p3TranscriptEval f0 f2 f7 f3 f8 f1 f9 f5 f6 (p3TrUnpackU64Push f5 4 (f1 :: f3 :: f2 :: f0 :: r))
  let trOut := p3TranscriptEval f0 f2 f7 f3 f8 f1 f9 f5 f6 (p3TrUnpackU64Push f5 4 (f2 :: r))
  have htrFull : trFull.qDig = baseEmpty.qDig ∧
      trFull.qStack = baseEmpty.qStack ++ (f1 :: f3 :: f2 :: f0 :: r) := by
    have hu : p3TrUnpackU64Push f5 4 (f1 :: f3 :: f2 :: f0 :: r) =
        p3TrUnpackU64Push f5 4 [] ++ (f1 :: f3 :: f2 :: f0 :: r) :=
      p3_trUnpackU64Push_append 4 f5 [] (f1 :: f3 :: f2 :: f0 :: r)
    simpa [trFull, baseEmpty, hu] using
      p3_transcriptEval_append f0 f2 f7 f3 f8 f1 f9 f5 f6 (p3TrUnpackU64Push f5 4 []) (f1 :: f3 :: f2 :: f0 :: r)
  have htrOut : trOut.qDig = baseEmpty.qDig ∧
      trOut.qStack = baseEmpty.qStack ++ (f2 :: r) := by
    have hu : p3TrUnpackU64Push f5 4 (f2 :: r) = p3TrUnpackU64Push f5 4 [] ++ (f2 :: r) :=
      p3_trUnpackU64Push_append 4 f5 [] (f2 :: r)
    simpa [trOut, baseEmpty, hu] using
      p3_transcriptEval_append f0 f2 f7 f3 f8 f1 f9 f5 f6 (p3TrUnpackU64Push f5 4 []) (f2 :: r)
  have hlenBase : baseEmpty.qStack.length = 33 := by
    change (p3SqueezeQueries 17 _ _ _).2.2.length = 33
    rw [p3_squeezeQueries_len]; rfl
  have hrem37 : removeAt 37 (trFull.qDig :: trFull.qStack) =
      some (f0, trFull.qDig :: baseEmpty.qStack ++ (f1 :: f3 :: f2 :: r)) := by
    rw [htrFull.2]
    have h := p3_removeAt_append_idx ((trFull.qDig :: baseEmpty.qStack) ++ [f1, f3, f2]) f0 r
    have hlen : ((trFull.qDig :: baseEmpty.qStack) ++ [f1, f3, f2]).length = 37 := by
      simp [hlenBase]
    rw [hlen] at h
    simpa [List.append_assoc] using h
  have hrem35 : removeAt 35 (trFull.qDig :: baseEmpty.qStack ++ (f1 :: f3 :: f2 :: r)) =
      some (f3, trFull.qDig :: baseEmpty.qStack ++ (f1 :: f2 :: r)) := by
    have h := p3_removeAt_append_idx ((trFull.qDig :: baseEmpty.qStack) ++ [f1]) f3 (f2 :: r)
    have hlen : ((trFull.qDig :: baseEmpty.qStack) ++ [f1]).length = 35 := by
      simp [hlenBase]
    rw [hlen] at h
    simpa [List.append_assoc] using h
  have hrem34 : removeAt 34 (trFull.qDig :: baseEmpty.qStack ++ (f1 :: f2 :: r)) =
      some (f1, trFull.qDig :: baseEmpty.qStack ++ (f2 :: r)) := by
    have h := p3_removeAt_append_idx (trFull.qDig :: baseEmpty.qStack) f1 (f2 :: r)
    have hlen : (trFull.qDig :: baseEmpty.qStack).length = 34 := by
      simp [hlenBase]
    rw [hlen] at h
    simpa [List.append_assoc] using h
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1346 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))) = 1364)
  apply rt_roll hcfg hact (by decide) rfl
    (fitsNum_small k (by have : 256 ^ 9 < 256 ^ 10 := by decide
                         omega)) hremK
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := f9) rfl
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) (item := f5) rfl
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) (item := f6) rfl
  apply rt_push (.direct 1) p3FnId_3 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn3 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_3) decode_p3FnBody_3
    ⟨hcfg, htbl, rfl, rfl, rfl, f0, f2, f7, f3, f8, f1, f9, f5, f6, r,
      hf0Lo, hf0Hi, hf2, hf7, hf3, hf8, hf1, hf9, hf5, hf6, hvalid, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_37]
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 37 (by decide)) hrem37
  apply rt_drop hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_35]
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 35 (by decide)) hrem35
  apply rt_drop hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_34]
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 34 (by decide)) hrem34
  apply rt_drop hact (by decide) rfl
  rw [htrOut.2, htrFull.1, ← htrOut.1]
  exact runsTo_refl _

end CashVM.Plonky3D28Cert
