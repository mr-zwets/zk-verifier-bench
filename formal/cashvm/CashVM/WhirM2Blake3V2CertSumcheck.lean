import CashVM.HoareStep
import CashVM.WhirM2Blake3V2Spec
import CashVM.WhirM2Blake3V2CertArith
import CashVM.WhirM2Blake3V2CertSqzQ
import CashVM.WhirD13V2CertWhirCore
import CashVM.MiniVmV3CertAirCore

/-!
# CashVM.WhirM2Blake3V2CertSumcheck

Direct zero-`sorry` pure-kernel Lean 4 CashVM separate-spec certifications of **6 sumcheck &
Horner/EQ functions** from shipped `whir-m2-blake3-v2/code/blob1.hex`:

1. `m2v2FnBody_71` (`EQ_POLY_LOOP`, `0x1e`, `39 ops`): `∏_i (2 a_i b_i - a_i - b_i + 1)` packed-17B
2. `m2v2FnBody_73` (`BATCH_EVAL_24`, `0x20`, `55 ops`): chunked 96B-per-outer / 24B-per-inner Horner
3. `m2v2FnBody_72` (`SC_DEG2`, `0x1f`, `118 ops`): multi-round degree-2 WHIR sumcheck with optional PoW
4. `m2v2FnBody_70` (`SC_DEG9`, `0x1d`, `127 ops`): multi-round degree-9 BLAKE3-v2 AIR zero-check sumcheck
5. `m2v2FnBody_11` (`MUL_PICK4`, `0x9f`, `9 ops`): unpacks depth-4 24B element and multiplies via `MULE`
6. `m2v2FnBody_14` (`SC_DEG2_WRAP`, `0xa2`, `11 ops`): argument-marshalling wrapper around `SC_DEG2`

Plus `cert_m2v2_fn46_MULE_PK_unred_2x4` (reusable generalized unreduced `MULE_PK` for `2*PNat × 4*PNat`).

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.WhirM2Blake3V2Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec
open CashVM.WhirD13Cert hiding merkleHeapClimb
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV3Cert
open CashVM.WhirM2Blake3V2Bytes CashVM.WhirM2Blake3V2Decode
open CashVM.WhirM2Blake3V2Spec

/-! ## Section 0: Shared Helpers, `FnSpec` for `fn50`/`fn65`, & Unreduced `MULE_PK` (`2*P × 4*P`) -/

private theorem sc_ba_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  change (a ++ b).data.size = a.data.size + b.data.size
  rw [ba_data_append, Array.size_append]

private theorem sc_ba_empty_of_size_zero {bs : ByteArray} (h : bs.size = 0) : bs = ByteArray.empty := by
  apply ba_ext; apply Array.ext
  · change bs.size = 0; exact h
  · intro i hi; change i < bs.size at hi; omega

private theorem sc_ba_extract_append_left (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  apply ba_ext; rw [ba_data_extract (a ++ b) 0 a.size (Nat.zero_le _), ba_data_append]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, Array.toList_append, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  exact List.take_left' rfl

private theorem sc_ba_extract_append_right (a b : ByteArray) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  apply ba_ext; rw [ba_data_extract (a ++ b) a.size (a ++ b).size (by rw [sc_ba_size_append]; omega), ba_data_append]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, Array.toList_append, List.extract_eq_take_drop]
  rw [List.drop_left' (by rfl), List.take_of_length_le (by change b.size ≤ (a ++ b).size - a.size; rw [sc_ba_size_append]; omega)]

private theorem sc_lt_pow51_of_128 {n : Nat} (h : n < 128 * 256 ^ 50) : n < 256 ^ 51 := by
  have : 128 * 256 ^ 50 < 256 ^ 51 := by decide
  omega

private theorem sc_lt_pow34_of_128 {n : Nat} (h : n < 128 * 256 ^ 33) : n < 256 ^ 34 := by
  have : 128 * 256 ^ 33 < 256 ^ 34 := by decide
  omega

private theorem sc_fitsNum_lo_hi85 {lo hi : Nat} (hlo : lo < 128 * 256 ^ 50) (hhi : hi < 128 * 256 ^ 33) :
    FitsNum (Int.ofNat (lo + 256 ^ 51 * hi)) := by
  have h1 : lo < 256 ^ 51 := sc_lt_pow51_of_128 hlo
  have h2 : hi < 256 ^ 34 := sc_lt_pow34_of_128 hhi
  have hlt : lo + 256 ^ 51 * hi < 256 ^ 85 := by
    have hle : hi + 1 ≤ 256 ^ 34 := by omega
    have hm := Nat.mul_le_mul_left (256 ^ 51) hle
    rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add] at hm
    omega
  exact fitsNum_of_natAbs_lt (Int.ofNat (lo + 256 ^ 51 * hi)) 85 (by decide) hlt

theorem m2v2_ops_65_eq : m2v2FnOps_65 = fnOps_68 :=
  m2v2_ops_eq_of_body_eq (by decide) decode_m2v2FnBody_65 decode_fnBody_68

abbrev cert_m2v2_fn65_CHK_POW := m2v2_ops_65_eq.symm ▸ cert_fn68_CHK_POW

private theorem sc_fn50_fitsNum_u64 (bs : ByteArray) (hbs : bs.size = 8) :
    FitsNum (decodeScriptNum (bs ++ ByteArray.mk #[0x00])) := by
  change FitsNum (decodeScriptNum (bs ++ zeroByte))
  rw [decodeScriptNum_append_zero]
  have hlen : bs.data.toList.length = 8 := hbs
  have hlt : decodeNatLE bs.data.toList < 256 ^ 8 := by
    have hgen : ∀ l : List UInt8, decodeNatLE l < 256 ^ l.length := by
      intro l; induction l with
      | nil => decide
      | cons b tl ih =>
        simp only [decodeNatLE, List.length_cons, Nat.pow_succ]
        have := UInt8.toNat_lt b; omega
    rw [← hlen]; exact hgen bs.data.toList
  exact fitsNum_of_natAbs_lt _ 8 (by decide) hlt

private theorem sc_fn50_fitsNum_max {a b : Int} (ha : FitsNum a) (hb : FitsNum b) : FitsNum (max a b) := by
  change FitsNum (if a ≤ b then b else a); split <;> assumption

private theorem sc_pack17_step_fits (e : EF3) (he : e.canonical) :
    FitsNum (e.c2 * B136) ∧
    FitsNum (e.c1 + e.c2 * B136) ∧
    FitsNum ((e.c1 + e.c2 * B136) * B136) ∧
    e.c0 + (e.c1 + e.c2 * B136) * B136 = pack17 e := by
  have hB2 : B136 * B136 = B272 := by unfold B136 B272; decide
  have h0C : FpCanon 0 := ⟨by decide, pGoldilocks_pos⟩
  have h1 : FitsNum (e.c2 * B136) := by
    have h := packedBound_fitsNum (M := PNat) (by decide) (pack17_packedBound ⟨0, e.c2, 0⟩ ⟨h0C, he.2.2, h0C⟩)
    have heq : pack17 ⟨0, e.c2, 0⟩ = e.c2 * B136 := by
      unfold pack17; rw [Int.zero_add, Int.zero_mul, Int.add_zero]
    rwa [heq] at h
  have h2 : FitsNum (e.c1 + e.c2 * B136) := by
    have h := packedBound_fitsNum (M := PNat) (by decide) (pack17_packedBound ⟨e.c1, e.c2, 0⟩ ⟨he.2.1, he.2.2, h0C⟩)
    have heq : pack17 ⟨e.c1, e.c2, 0⟩ = e.c1 + e.c2 * B136 := by
      unfold pack17; rw [Int.zero_mul, Int.add_zero]
    rwa [heq] at h
  have h3 : FitsNum ((e.c1 + e.c2 * B136) * B136) := by
    have h := packedBound_fitsNum (M := PNat) (by decide) (pack17_packedBound ⟨0, e.c1, e.c2⟩ ⟨h0C, he.2.1, he.2.2⟩)
    have heq : pack17 ⟨0, e.c1, e.c2⟩ = (e.c1 + e.c2 * B136) * B136 := by
      unfold pack17; rw [Int.zero_add, Int.add_mul, Int.mul_assoc, hB2]
    rwa [heq] at h
  have h4 : e.c0 + (e.c1 + e.c2 * B136) * B136 = pack17 e := by
    unfold pack17; rw [Int.add_mul, Int.mul_assoc, hB2, Int.add_assoc]
  exact ⟨h1, h2, h3, h4⟩

private theorem fn50_from_limbs (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (s0 s1 s2 : ByteArray) (rest : List ByteArray)
    (hsz0 : s0.size = 8) (hsz1 : s1.size = 8) (hsz2 : s2.size = 8)
    (hc0 : FpCanon (decodeScriptNum (s0 ++ ByteArray.mk #[0x00])))
    (hc1 : FpCanon (decodeScriptNum (s1 ++ ByteArray.mk #[0x00])))
    (hc2 : FpCanon (decodeScriptNum (s2 ++ ByteArray.mk #[0x00]))) :
    let e : EF3 := ⟨decodeScriptNum (s0 ++ ByteArray.mk #[0x00]),
                    decodeScriptNum (s1 ++ ByteArray.mk #[0x00]),
                    decodeScriptNum (s2 ++ ByteArray.mk #[0x00])⟩
    RunsTo 26
      { ops := m2v2FnOps_50, ip := 4, codeSep := cs, stack := s2 :: s1 :: s0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_50, ip := 30, codeSep := cs, stack := encodeScriptNum (pack17 e) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hcatSz : ∀ s : ByteArray, s.size = 8 → (s ++ ByteArray.mk #[0x00]).data.size = 9 := fun s hs => by
    change (s ++ ByteArray.mk #[0x00]).size = 9; rw [sc_ba_size_append, hs]; rfl
  have hfit0 : FitsNum (decodeScriptNum (s0 ++ ByteArray.mk #[0x00])) := sc_fn50_fitsNum_u64 s0 hsz0
  have hfit1 : FitsNum (decodeScriptNum (s1 ++ ByteArray.mk #[0x00])) := sc_fn50_fitsNum_u64 s1 hsz1
  have hfit2 : FitsNum (decodeScriptNum (s2 ++ ByteArray.mk #[0x00])) := sc_fn50_fitsNum_u64 s2 hsz2
  have hPre12 : RunsTo 12
      { ops := m2v2FnOps_50, ip := 4, codeSep := cs, stack := s2 :: s1 :: s0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_50, ip := 16, codeSep := cs,
        stack := encodeScriptNum (decodeScriptNum (s2 ++ ByteArray.mk #[0x00])) ::
                 encodeScriptNum (decodeScriptNum (s1 ++ ByteArray.mk #[0x00])) ::
                 encodeScriptNum (decodeScriptNum (s0 ++ ByteArray.mk #[0x00])) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))) = 12)
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_cat hcfg hact (by decide) rfl (by rw [hcatSz _ hsz2]; decide)
    apply rt_bin2num hcfg hact (by decide) rfl (by rw [hcatSz _ hsz2]; decide) hfit2
    apply rt_rot hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_cat hcfg hact (by decide) rfl (by rw [hcatSz _ hsz0]; decide)
    apply rt_bin2num hcfg hact (by decide) rfl (by rw [hcatSz _ hsz0]; decide) hfit0
    apply rt_rot hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_cat hcfg hact (by decide) rfl (by rw [hcatSz _ hsz1]; decide)
    apply rt_bin2num hcfg hact (by decide) rfl (by rw [hcatSz _ hsz1]; decide) hfit1
    apply rt_rot hact (by decide) rfl
    exact runsTo_refl _
  generalize hc0G : decodeScriptNum (s0 ++ ByteArray.mk #[0x00]) = c0 at hc0 hfit0 hPre12 ⊢
  generalize hc1G : decodeScriptNum (s1 ++ ByteArray.mk #[0x00]) = c1 at hc1 hfit1 hPre12 ⊢
  generalize hc2G : decodeScriptNum (s2 ++ ByteArray.mk #[0x00]) = c2 at hc2 hfit2 hPre12 ⊢
  let m12 : Int := if c1 > c2 then c1 else c2
  let m012 : Int := if m12 > c0 then m12 else c0
  have hfitM12 : FitsNum m12 := by dsimp only [m12]; split <;> assumption
  have hfitM012 : FitsNum m012 := by dsimp only [m012]; split <;> assumption
  have hltTrue : decide (m012 < P) = true := decide_eq_true (by
    have h0 := hc0.2; have h1 := hc1.2; have h2 := hc2.2
    dsimp only [m012, m12]; split <;> split <;> omega)
  have hsh : Int.ofNat (2 ^ 136) = B136 := by unfold B136; decide
  have ⟨h1, h2, h3, h4⟩ := sc_pack17_step_fits ⟨c0, c1, c2⟩ ⟨hc0, hc1, hc2⟩
  have hfPkE := packedBound_fitsNum (M := PNat) (by decide) (pack17_packedBound ⟨c0, c1, c2⟩ ⟨hc0, hc1, hc2⟩)
  have hPost14 : RunsTo 14
      { ops := m2v2FnOps_50, ip := 16, codeSep := cs,
        stack := encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_50, ip := 30, codeSep := cs,
        stack := encodeScriptNum (pack17 ⟨c0, c1, c2⟩) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))) = 14)
    apply rt_2dup hact (by decide) rfl
    apply rt_max hcfg hact (by decide) rfl hfit1 hfit2
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
    apply rt_max hcfg hact (by decide) rfl hfitM12 hfit0
    apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
    rw [m2v2_enc_P]
    apply rt_lt hcfg hact (by decide) rfl hfitM012 m2v2_fitsNum_P
    rw [hltTrue]
    apply rt_verify hact (by decide) rfl (by decide)
    apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
    rw [m2v2_enc_136]
    apply rt_lshift hcfg hact (by decide) rfl hfit2 (fitsNum_small 136 (by decide)) (by decide) (by rw [hsh]; exact h1)
    rw [hsh]
    apply rt_add hcfg hact (by decide) rfl hfit1 h1 h2
    apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
    rw [m2v2_enc_136]
    apply rt_lshift hcfg hact (by decide) rfl h2 (fitsNum_small 136 (by decide)) (by decide) (by rw [hsh]; exact h3)
    rw [hsh]
    apply rt_add hcfg hact (by decide) rfl hfit0 h3 (by rw [h4]; exact hfPkE)
    rw [h4]
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans hPre12 hPost14)

/-- **Compositional `FnSpec` for `m2v2FnBody_50` (`UNP_EF_PK17`, `0x04`, `30 ops`):**
    validates canonical `< P` on all 3 LE64 limbs of a 24B `EF3` and packs into `pack17 e`! -/
theorem cert_m2v2_fn50_UNP_EF_PK17 :
    FnSpec m2v2FnOps_50 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 30 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        bs.size = 24 ∧ (decodeEF3_24 bs).canonical ∧
        sin = bs :: rest ∧
        sout = encodeScriptNum (pack17 (decodeEF3_24 bs)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, bs, rest, hbs, heC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have h8le24 : 8 ≤ bs.size := by omega
  have hrem1 : (bs.extract 8 bs.size).size = 16 := by rw [ba_size_extract _ 8 _ (by omega)]; omega
  have h8le16 : 8 ≤ (bs.extract 8 bs.size).size := by omega
  have hseg1 : (bs.extract 8 bs.size).extract 0 8 = bs.extract 8 16 := by
    have h := ba_extract_extract bs 8 bs.size 0 8 (by omega) (by omega); simpa using h
  have hseg2 : (bs.extract 8 bs.size).extract 8 (bs.extract 8 bs.size).size = bs.extract 16 24 := by
    rw [hrem1]; have h := ba_extract_extract bs 8 bs.size 8 8 (by omega) (by omega); simpa [hbs] using h
  have hsz0 : (bs.extract 0 8).size = 8 := by rw [ba_size_extract _ 0 8 (by omega)]; omega
  have hsz1 : (bs.extract 8 16).size = 8 := by rw [ba_size_extract _ 8 16 (by omega)]; omega
  have hsz2 : (bs.extract 16 24).size = 8 := by rw [ba_size_extract _ 16 24 (by omega)]; omega
  have hPre4 : RunsTo 4
      { ops := m2v2FnOps_50, ip := 0, codeSep := cs, stack := bs :: rest, altStack := altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_50, ip := 4, codeSep := cs,
        stack := bs.extract 16 24 :: bs.extract 8 16 :: bs.extract 0 8 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1+(1+(1+(1+0))) = 4)
    apply rt_smallInt 8 hact (by decide) rfl
    apply rt_split hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) h8le24
    apply rt_smallInt 8 hact (by decide) rfl
    apply rt_split hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) h8le16
    rw [hseg1, hseg2]
    exact runsTo_refl _
  unfold decodeEF3_24 at heC ⊢
  dsimp only [EF3.canonical] at heC
  rw [m2v2FnOps_50_size]
  have hTail := fn50_from_limbs tx idx cfg hcfg fnOut altOut cs ctrl hact
    (bs.extract 0 8) (bs.extract 8 16) (bs.extract 16 24) rest hsz0 hsz1 hsz2 heC.1 heC.2.1 heC.2.2
  exact rt_cast_cost (by decide) (runsTo_trans hPre4 hTail)

private theorem sc_encodeNotInt_nat (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum 1 = ByteArray.mk #[1]
    exact encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by simp [BEq.beq]; omega
    have h2 : (m + 1 == 0) = false := by simp [BEq.beq]
    rw [h1, h2]; rfl

private theorem sc_enc_96 : ByteArray.mk #[0x60] = encodeScriptNum (Int.ofNat 96) :=
  (encodeScriptNum_of_pos_bytes 96 [0x60] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem sc_enc_48 : ByteArray.mk #[0x30] = encodeScriptNum (Int.ofNat 48) :=
  (encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem sc_enc_216 : ByteArray.mk #[0xd8, 0x00] = encodeScriptNum (Int.ofNat 216) :=
  (encodeScriptNum_of_pos_bytes 216 [0xd8] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem sc_p3Bytes_eq :
    ByteArray.mk #[0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02,
                   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                   0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02,
                   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                   0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02] =
    encodeScriptNum (3 * P_PACKED) := by
  have hv : (3 * P_PACKED : Int) = Int.ofNat (3 * PNat + 256 ^ 17 * (3 * PNat + 256 ^ 17 * (3 * PNat))) := by
    unfold P_PACKED PNat P pGoldilocks B136 B272; decide
  rw [hv]
  exact (encodeScriptNum_of_pos_bytes
    (3 * PNat + 256 ^ 17 * (3 * PNat + 256 ^ 17 * (3 * PNat)))
    [0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02,
     0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02,
     0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem sc_p10Bytes_eq :
    ByteArray.mk #[0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09,
                   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                   0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09,
                   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                   0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09] =
    encodeScriptNum (10 * P_PACKED) := by
  have hv : (10 * P_PACKED : Int) = Int.ofNat (10 * PNat + 256 ^ 17 * (10 * PNat + 256 ^ 17 * (10 * PNat))) := by
    unfold P_PACKED PNat P pGoldilocks B136 B272; decide
  rw [hv]
  exact (encodeScriptNum_of_pos_bytes
    (10 * PNat + 256 ^ 17 * (10 * PNat + 256 ^ 17 * (10 * PNat)))
    [0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09,
     0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09,
     0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem sc_ef3_mul_canon (a b : EF3) : (EF3.mul a b).canonical := by
  unfold EF3.mul EF3.canonical FpCanon
  exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

theorem sc_ef3_add_canon (a b : EF3) : (EF3.add a b).canonical := by
  unfold EF3.add fAdd EF3.canonical FpCanon
  exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

theorem sc_ef3_sub_canon (a b : EF3) : (EF3.sub a b).canonical := by
  unfold EF3.sub fSub EF3.canonical FpCanon
  exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

theorem sc_ef3_one_canon : EF3.one.canonical := by
  unfold EF3.one EF3.canonical FpCanon P pGoldilocks; decide

theorem sc_ef3_zero_canon : EF3.zero.canonical := by
  unfold EF3.zero EF3.canonical FpCanon P pGoldilocks; decide

theorem sc_pack17_one : pack17 EF3.one = 1 := by
  unfold pack17 EF3.one; simp

theorem sc_packedBound_add {M1 M2 : Nat} {u v : Int}
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) : PackedBound (M1 + M2) (u + v) := by
  rcases hu with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  rcases hv with ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩
  refine ⟨x0 + y0, x1 + y1, x2 + y2, by omega, by omega, by omega, ?_⟩
  have hnat : ∀ (B : Nat),
      (x0 + B * (x1 + B * x2)) + (y0 + B * (y1 + B * y2)) =
      (x0 + y0) + B * ((x1 + y1) + B * (x2 + y2)) := fun B => by
    simp only [Nat.mul_add, Nat.add_mul]; omega
  simpa only [Int.ofNat_eq_natCast, Int.natCast_add] using congrArg Int.ofNat (hnat (256 ^ 17))

theorem sc_packedBound_mono {M1 M2 : Nat} {u : Int} (hle : M1 ≤ M2) (hu : PackedBound M1 u) :
    PackedBound M2 u := by
  rcases hu with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  exact ⟨x0, x1, x2, by omega, by omega, by omega, rfl⟩

theorem sc_packedBound_zero (M : Nat) (hM : 0 < M) : PackedBound M 0 :=
  ⟨0, 0, 0, hM, hM, hM, rfl⟩

theorem sc_unpack17_zero : unpack17 0 = EF3.zero := by
  have h := unpack17_of_packed (x0 := 0) (x1 := 0) (x2 := 0) (by decide) (by decide) (by decide)
  simpa [EF3.zero] using h

theorem sc_unpack17_pack17 {a : EF3} (ha : a.canonical) : unpack17 (pack17 a) = a := by
  have ⟨x0, x1, x2, hx0, hx1, hx2, heq⟩ := pack17_packedBound a ha
  have hPlt : PNat < 256 ^ 17 := by decide
  rw [heq, unpack17_of_packed (by omega) (by omega) (by omega)]
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  have heq' : a.c0.toNat + 256 ^ 17 * (a.c1.toNat + 256 ^ 17 * a.c2.toNat) =
              x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2) := by
    apply Int.ofNat.inj; rw [← heq]; unfold pack17
    conv => rhs; rw [hB1, hB2, ← ofNat_toNat_eq ha.1.1, ← ofNat_toNat_eq ha.2.1.1, ← ofNat_toNat_eq ha.2.2.1]
    simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul, ← Int.natCast_add]; congr 1
    have c1 : a.c1.toNat * 256 ^ 17 = 256 ^ 17 * a.c1.toNat := Nat.mul_comm _ _
    have c2 : a.c2.toNat * (256 ^ 17 * 256 ^ 17) = 256 ^ 17 * (256 ^ 17 * a.c2.toNat) := by
      rw [Nat.mul_comm, Nat.mul_assoc]
    rw [Nat.mul_add, c1, c2, Nat.add_assoc]
  have ha0 := fpCanon_toNat_lt ha.1; have ha1 := fpCanon_toNat_lt ha.2.1; have ha2 := fpCanon_toNat_lt ha.2.2
  have h0 : a.c0.toNat = x0 := by
    have h := congrArg (· % 256 ^ 17) heq'
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; exact h
  have hd : a.c1.toNat + 256 ^ 17 * a.c2.toNat = x1 + 256 ^ 17 * x2 := by
    have h := congrArg (· / 256 ^ 17) heq'
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.zero_add] at h; exact h
  have h1 : a.c1.toNat = x1 := by
    have h := congrArg (· % 256 ^ 17) hd
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; exact h
  have h2 : a.c2.toNat = x2 := by
    have h := congrArg (· / 256 ^ 17) hd
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.zero_add] at h; exact h
  rw [← h0, ← h1, ← h2, ofNat_toNat_eq ha.1.1, ofNat_toNat_eq ha.2.1.1, ofNat_toNat_eq ha.2.2.1,
      Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2]

theorem sc_unpack17_add {M1 M2 : Nat} {u v : Int}
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) (hsum : M1 + M2 ≤ 256 ^ 17) :
    unpack17 (u + v) = EF3.add (unpack17 u) (unpack17 v) := by
  rcases hu with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  rcases hv with ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩
  have hadd : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) + Int.ofNat (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2)) =
      Int.ofNat ((x0 + y0) + 256 ^ 17 * ((x1 + y1) + 256 ^ 17 * (x2 + y2))) := by
    have hnat : ∀ (B : Nat),
        (x0 + B * (x1 + B * x2)) + (y0 + B * (y1 + B * y2)) =
        (x0 + y0) + B * ((x1 + y1) + B * (x2 + y2)) := fun B => by simp only [Nat.mul_add, Nat.add_mul]; omega
    simpa only [Int.ofNat_eq_natCast, Int.natCast_add] using congrArg Int.ofNat (hnat (256 ^ 17))
  rw [hadd, unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.add fAdd; dsimp only
  have hm : ∀ a b : Nat, Int.ofNat (a + b) % P = (Int.ofNat a % P + Int.ofNat b % P) % P := fun a b => by
    rw [show Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b by rfl, Int.add_emod]
  rw [hm x0 y0, hm x1 y1, hm x2 y2]

theorem sc_mulCol17Pk_packedBound (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    PackedBound (3 * PNat * PNat) (mulCol17Pk (colsk a) b) := by
  have hw1 : FpCanon ((7 * a.c1) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw2 : FpCanon ((7 * a.c2) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hml : ∀ u v : Nat, u < PNat → v < PNat → u * v < PNat * PNat := fun u v hu hv => by
    have h1 : u * v ≤ (PNat - 1) * v := Nat.mul_le_mul_right v (by omega)
    have h2 : (PNat - 1) * v ≤ (PNat - 1) * (PNat - 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (PNat - 1) * (PNat - 1) < PNat * PNat := by decide
    omega
  let a0 := a.c0.toNat; let a1 := a.c1.toNat; let a2 := a.c2.toNat
  let u1 := ((7 * a.c1) % P).toNat; let u2 := ((7 * a.c2) % P).toNat
  let b0 := b.c0.toNat; let b1 := b.c1.toNat; let b2 := b.c2.toNat
  have ha0 := fpCanon_toNat_lt ha.1; have ha1 := fpCanon_toNat_lt ha.2.1; have ha2 := fpCanon_toNat_lt ha.2.2
  have hu1 := fpCanon_toNat_lt hw1; have hu2 := fpCanon_toNat_lt hw2
  have hb0 := fpCanon_toNat_lt hb.1; have hb1 := fpCanon_toNat_lt hb.2.1; have hb2 := fpCanon_toNat_lt hb.2.2
  have h3p : 3 * PNat * PNat = 3 * (PNat * PNat) := Nat.mul_assoc 3 PNat PNat
  refine ⟨b0 * a0 + b1 * u2 + b2 * u1, b0 * a1 + b1 * a0 + b2 * u2, b0 * a2 + b1 * a1 + b2 * a0, ?_, ?_, ?_, ?_⟩
  · have := hml b0 a0 hb0 ha0; have := hml b1 u2 hb1 hu2; have := hml b2 u1 hb2 hu1; omega
  · have := hml b0 a1 hb0 ha1; have := hml b1 a0 hb1 ha0; have := hml b2 u2 hb2 hu2; omega
  · have := hml b0 a2 hb0 ha2; have := hml b1 a1 hb1 ha1; have := hml b2 a0 hb2 ha0; omega
  · unfold mulCol17Pk colsk; dsimp only
    have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
    rw [hB1, hB2]
    have hnat : ∀ B : Nat,
        b0 * (a0 + a1 * B + a2 * (B * B)) + b1 * (u2 + a0 * B + a1 * (B * B)) + b2 * (u1 + u2 * B + a0 * (B * B)) =
        (b0 * a0 + b1 * u2 + b2 * u1) + B * ((b0 * a1 + b1 * a0 + b2 * u2) + B * (b0 * a2 + b1 * a1 + b2 * a0)) := by
      intro B
      have h1 : ∀ x y z : Nat, x * (y * z) = z * (x * y) := fun x y z => by rw [← Nat.mul_assoc, Nat.mul_comm]
      have h2 : ∀ x y z : Nat, x * (y * (z * z)) = z * (z * (x * y)) := fun x y z => by
        rw [← Nat.mul_assoc, Nat.mul_comm _ (z * z), Nat.mul_assoc]
      simp only [Nat.mul_add]
      rw [h1 b2 u2 B, h2 b2 a0 B, h1 b1 a0 B, h2 b1 a1 B, h1 b0 a1 B, h2 b0 a2 B]
      generalize b0 * a0 = A0; generalize b1 * u2 = A1; generalize b2 * u1 = A2
      generalize B * (b0 * a1) = B0; generalize B * (b1 * a0) = B1; generalize B * (b2 * u2) = B2
      generalize B * (B * (b0 * a2)) = C0; generalize B * (B * (b1 * a1)) = C1; generalize B * (B * (b2 * a0)) = C2
      omega
    have hcast := congrArg Int.ofNat (hnat (256 ^ 17))
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hcast
    dsimp only [a0, a1, a2, u1, u2, b0, b1, b2] at hcast
    conv at hcast => lhs; rw [
      Int.toNat_of_nonneg hw1.1, Int.toNat_of_nonneg hw2.1,
      Int.toNat_of_nonneg ha.1.1, Int.toNat_of_nonneg ha.2.1.1, Int.toNat_of_nonneg ha.2.2.1,
      Int.toNat_of_nonneg hb.1.1, Int.toNat_of_nonneg hb.2.1.1, Int.toNat_of_nonneg hb.2.2.1]
    exact hcast

theorem mule_fold85_algebra_2x4P (a0 a1 a2 b0 b1 b2 : Nat)
    (ha0 : a0 < 2 * PNat) (ha1 : a1 < 2 * PNat) (ha2 : a2 < 2 * PNat)
    (hb0 : b0 < 4 * PNat) (hb1 : b1 < 4 * PNat) (hb2 : b2 < 4 * PNat) :
    let s0 := a0 * b0
    let s1 := a0 * b1 + a1 * b0
    let s2 := a0 * b2 + a1 * b1 + a2 * b0
    let s3 := a1 * b2 + a2 * b1
    let s4 := a2 * b2
    let lo := s0 + 256 ^ 17 * (s1 + 256 ^ 17 * s2)
    let hi := s3 + 256 ^ 17 * s4
    let r0 := s0 + 7 * s3
    let r1 := s1 + 7 * s4
    let r2 := s2
    lo < 128 * 256 ^ 50 ∧ hi < 128 * 256 ^ 33 ∧
    r0 < 120 * PNat ^ 2 ∧ r1 < 120 * PNat ^ 2 ∧ r2 < 120 * PNat ^ 2 ∧
    Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) *
      Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) =
      Int.ofNat (lo + 256 ^ 51 * hi) ∧
    Int.ofNat lo + Int.ofNat hi * 7 =
      Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) ∧
    Int.ofNat r0 % P = (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
                                ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩).c0 ∧
    Int.ofNat r1 % P = (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
                                ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩).c1 ∧
    Int.ofNat r2 % P = (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
                                ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩).c2 := by
  have hmul : ∀ x y : Nat, x < 2 * PNat → y < 4 * PNat → x * y < 8 * PNat ^ 2 := fun x y hx hy => by
    have h1 : x * y ≤ (2 * PNat - 1) * (4 * PNat - 1) :=
      Nat.le_trans (Nat.mul_le_mul_right y (by omega)) (Nat.mul_le_mul_left _ (by omega))
    have h2 : (2 * PNat - 1) * (4 * PNat - 1) < 8 * PNat ^ 2 := by unfold PNat; decide
    omega
  have h00 := hmul a0 b0 ha0 hb0; have h01 := hmul a0 b1 ha0 hb1; have h02 := hmul a0 b2 ha0 hb2
  have h10 := hmul a1 b0 ha1 hb0; have h11 := hmul a1 b1 ha1 hb1; have h12 := hmul a1 b2 ha1 hb2
  have h20 := hmul a2 b0 ha2 hb0; have h21 := hmul a2 b1 ha2 hb1; have h22 := hmul a2 b2 ha2 hb2
  have hB1 : 120 * PNat ^ 2 < 128 * 256 ^ 16 := by unfold PNat; decide
  have hB2 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hpow33 : 256 ^ 17 * (128 * 256 ^ 16) = 128 * 256 ^ 33 := by decide
  have hpow50 : 256 ^ 17 * (256 ^ 17 * (128 * 256 ^ 16)) = 128 * 256 ^ 50 := by decide
  have hpow51 : 256 ^ 51 = 256 ^ 17 * (256 ^ 17 * 256 ^ 17) := by decide
  have hs2 : a0 * b2 + a1 * b1 + a2 * b0 < 120 * PNat ^ 2 := by omega
  have hr0 : a0 * b0 + 7 * (a1 * b2 + a2 * b1) < 120 * PNat ^ 2 := by omega
  have hr1 : a0 * b1 + a1 * b0 + 7 * (a2 * b2) < 120 * PNat ^ 2 := by omega
  have hlo : a0 * b0 + 256 ^ 17 * (a0 * b1 + a1 * b0 + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0)) < 128 * 256 ^ 50 := by
    have hlt2 : a0 * b2 + a1 * b1 + a2 * b0 + 1 ≤ 128 * 256 ^ 16 := by omega
    have hstep1 : a0 * b1 + a1 * b0 + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0) < 256 ^ 17 * (128 * 256 ^ 16) := by
      have := Nat.mul_le_mul_left (256 ^ 17) hlt2; rw [Nat.mul_add, Nat.mul_one] at this; omega
    have hstep2 : a0 * b0 + 256 ^ 17 * (a0 * b1 + a1 * b0 + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0)) <
        256 ^ 17 * (256 ^ 17 * (128 * 256 ^ 16)) := by
      have hle : a0 * b1 + a1 * b0 + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0) + 1 ≤ 256 ^ 17 * (128 * 256 ^ 16) := by omega
      have := Nat.mul_le_mul_left (256 ^ 17) hle; rw [Nat.mul_add, Nat.mul_one] at this; omega
    rw [← hpow50]; exact hstep2
  have hhi : a1 * b2 + a2 * b1 + 256 ^ 17 * (a2 * b2) < 128 * 256 ^ 33 := by
    have hle : a2 * b2 + 1 ≤ 128 * 256 ^ 16 := by omega
    have := Nat.mul_le_mul_left (256 ^ 17) hle; rw [Nat.mul_add, Nat.mul_one] at this; rw [← hpow33]; omega
  have hprodNat : (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) * (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) =
      (a0 * b0 + 256 ^ 17 * (a0 * b1 + a1 * b0 + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0))) +
      256 ^ 51 * (a1 * b2 + a2 * b1 + 256 ^ 17 * (a2 * b2)) := by
    rw [hpow51]; generalize (256 ^ 17 : Nat) = B
    simp only [Nat.mul_add, Nat.add_mul]
    have t1 : a0 * (B * b1) = B * (a0 * b1) := Nat.mul_left_comm _ _ _
    have t2 : a0 * (B * (B * b2)) = B * (B * (a0 * b2)) := by
      rw [Nat.mul_left_comm a0 B (B * b2), Nat.mul_left_comm a0 B b2]
    have t3 : B * a1 * b0 = B * (a1 * b0) := Nat.mul_assoc _ _ _
    have t4 : B * a1 * (B * b1) = B * (B * (a1 * b1)) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm a1 B b1]
    have t5 : B * a1 * (B * (B * b2)) = B * (B * (B * (a1 * b2))) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm a1 B (B * b2), Nat.mul_left_comm a1 B b2]
    have t6 : B * (B * a2) * b0 = B * (B * (a2 * b0)) := by rw [Nat.mul_assoc, Nat.mul_assoc]
    have t7 : B * (B * a2) * (B * b1) = B * (B * (B * (a2 * b1))) := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm a2 B b1]
    have t8 : B * (B * a2) * (B * (B * b2)) = B * (B * (B * (B * (a2 * b2)))) := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm a2 B (B * b2), Nat.mul_left_comm a2 B b2]
    have t9 : B * (B * B) * (a1 * b2) = B * (B * (B * (a1 * b2))) := by rw [Nat.mul_assoc, Nat.mul_assoc]
    have t10 : B * (B * B) * (a2 * b1) = B * (B * (B * (a2 * b1))) := by rw [Nat.mul_assoc, Nat.mul_assoc]
    have t11 : B * (B * B) * (B * (a2 * b2)) = B * (B * (B * (B * (a2 * b2)))) := by rw [Nat.mul_assoc, Nat.mul_assoc]
    rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11]
    omega
  have hfoldNat : (a0 * b0 + 256 ^ 17 * (a0 * b1 + a1 * b0 + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0))) +
      (a1 * b2 + a2 * b1 + 256 ^ 17 * (a2 * b2)) * 7 =
      (a0 * b0 + 7 * (a1 * b2 + a2 * b1)) +
      256 ^ 17 * ((a0 * b1 + a1 * b0 + 7 * (a2 * b2)) + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0)) := by
    generalize (256 ^ 17 : Nat) = B
    generalize a0 * b0 = S0; generalize a0 * b1 + a1 * b0 = S1
    generalize a0 * b2 + a1 * b1 + a2 * b0 = S2; generalize a1 * b2 + a2 * b1 = S3; generalize a2 * b2 = S4
    simp only [Nat.mul_add, Nat.add_mul]
    rw [Nat.mul_comm S3 7, Nat.mul_comm (B * S4) 7, ← Nat.mul_assoc 7 B S4, Nat.mul_comm 7 B, Nat.mul_assoc B 7 S4]
    omega
  have hc0 : Int.ofNat (a0 * b0 + 7 * (a1 * b2 + a2 * b1)) % P =
      (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
               ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩).c0 := by
    unfold EF3.mul; dsimp only
    have h7 : ((7 : Nat) : Int) = 7 := rfl
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, h7, Int.add_emod, Int.mul_emod, Int.emod_emod]
  have hc1 : Int.ofNat (a0 * b1 + a1 * b0 + 7 * (a2 * b2)) % P =
      (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
               ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩).c1 := by
    unfold EF3.mul; dsimp only
    have h7 : ((7 : Nat) : Int) = 7 := rfl
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, h7, Int.add_emod, Int.mul_emod, Int.emod_emod]
  have hc2 : Int.ofNat (a0 * b2 + a1 * b1 + a2 * b0) % P =
      (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
               ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩).c2 := by
    unfold EF3.mul; dsimp only
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.add_emod, Int.mul_emod, Int.emod_emod]
  exact ⟨hlo, hhi, hr0, hr1, hs2,
    by simpa only [Int.ofNat_eq_natCast, Int.natCast_mul] using congrArg Int.ofNat hprodNat,
    by simpa only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, show ((7 : Nat) : Int) = 7 from rfl] using congrArg Int.ofNat hfoldNat,
    hc0, hc1, hc2⟩

theorem cert_m2v2_fn46_MULE_PK_unred_2x4 :
    FnSpec m2v2FnOps_46 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 34 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (wa wb : Int) (rest : List ByteArray),
        PackedBound (2 * PNat) wa ∧ PackedBound (4 * PNat) wb ∧
        sin = encodeScriptNum wb :: encodeScriptNum wa :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.mul (unpack17 wa) (unpack17 wb))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, wa, wb, rest, hwa, hwb, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  rw [m2v2_ops_46_eq]
  rcases hwa with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  rcases hwb with ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  have h4Plt : 4 * PNat < 256 ^ 17 := by decide
  have hua : unpack17 (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) =
      ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ :=
    unpack17_of_packed (by omega) (by omega) (by omega)
  have hub : unpack17 (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) =
      ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩ :=
    unpack17_of_packed (by omega) (by omega) (by omega)
  rw [hua, hub]
  have ⟨hlo, hhi, hr0, hr1, hr2, hprod, hfold, hc0, hc1, hc2⟩ :=
    mule_fold85_algebra_2x4P a0 a1 a2 b0 b1 b2 ha0 ha1 ha2 hb0 hb1 hb2
  let s0 := a0 * b0; let s1 := a0 * b1 + a1 * b0; let s2 := a0 * b2 + a1 * b1 + a2 * b0
  let s3 := a1 * b2 + a2 * b1; let s4 := a2 * b2
  let lo := s0 + 256 ^ 17 * (s1 + 256 ^ 17 * s2)
  let hi := s3 + 256 ^ 17 * s4
  let r0 := s0 + 7 * s3; let r1 := s1 + 7 * s4; let r2 := s2
  have h120lt : 120 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
  have hr0' : r0 < 128 * 256 ^ 16 := by omega
  have hr1' : r1 < 128 * 256 ^ 16 := by omega
  have hr2' : r2 < 128 * 256 ^ 16 := by omega
  have hpkFitsA : FitsNum (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) :=
    packedBound_fitsNum (M := 2 * PNat) (by decide) ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  have hpkFitsB : FitsNum (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) :=
    packedBound_fitsNum (M := 4 * PNat) (by decide) ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  have hprodFits : FitsNum (Int.ofNat (lo + 256 ^ 51 * hi)) := sc_fitsNum_lo_hi85 hlo hhi
  have hresFits : FitsNum (Int.ofNat lo + Int.ofNat hi * 7) := by
    rw [hfold]; exact packedBound_fitsNum (M := 120 * PNat ^ 2) (by decide) ⟨r0, r1, r2, hr0, hr1, hr2, rfl⟩
  have ⟨hpad85, hsz85, hexLo, hexHi, hdecLo, hdecHi⟩ := split85_at_51 lo hi hlo hhi
  have hloFits : FitsNum (Int.ofNat lo) :=
    fitsNum_of_natAbs_lt (Int.ofNat lo) 51 (by decide) (sc_lt_pow51_of_128 hlo)
  have hhiFits : FitsNum (Int.ofNat hi) :=
    fitsNum_of_natAbs_lt (Int.ofNat hi) 34 (by decide) (sc_lt_pow34_of_128 hhi)
  have hhi7Fits : FitsNum (Int.ofNat hi * 7) := by
    have hlt : hi * 7 < 256 ^ 35 := by
      have h1 : hi * 7 < 128 * 256 ^ 33 * 7 := Nat.mul_lt_mul_of_pos_right hhi (by decide)
      have h2 : 128 * 256 ^ 33 * 7 < 256 ^ 35 := by
        rw [Nat.mul_right_comm, show 256 ^ 35 = 256 ^ 2 * 256 ^ 33 by rw [← Nat.pow_add]]
        exact Nat.mul_lt_mul_of_pos_right (by decide : 128 * 7 < 256 ^ 2) (Nat.pow_pos (by decide : 0 < 256))
      exact Nat.lt_trans h1 h2
    exact fitsNum_of_natAbs_lt (Int.ofNat hi * 7) 35 (by decide) hlt
  have hPre : RunsTo 11
      { ops := fnOps_28, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) ::
                 encodeScriptNum (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := fnOps_28, ip := 11, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))) (by decide)
    apply rt_mul hcfg hact (by decide) rfl hpkFitsA hpkFitsB (by rw [hprod]; exact hprodFits); rw [hprod]
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_85]
    apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 85 (by decide)) (by decide) hprodFits hpad85
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_51]
    apply rt_split hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by rw [hsz85]; decide); rw [hsz85, hexLo, hexHi]
    apply rt_bin2num hcfg hact (by decide) rfl (by rw [show (ByteArray.mk (encodeNatFixed 34 hi).toArray).data.size = 34 by simp [encodeNatFixed_length]]; decide) (by rw [hdecHi]; exact hhiFits); rw [hdecHi]
    apply rt_smallInt 7 hact (by decide) rfl
    apply rt_mul hcfg hact (by decide) rfl hhiFits (fitsNum_small 7 (by decide)) hhi7Fits
    apply rt_swap hact (by decide) rfl
    apply rt_bin2num hcfg hact (by decide) rfl (by rw [show (ByteArray.mk (encodeNatFixed 51 lo).toArray).data.size = 51 by simp [encodeNatFixed_length]]; decide) (by rw [hdecLo]; exact hloFits); rw [hdecLo]
    apply rt_add hcfg hact (by decide) rfl hhi7Fits hloFits (by rw [Int.add_comm]; exact hresFits); rw [Int.add_comm, hfold]
    exact runsTo_refl _
  have hCan := run_canon17_block fnOps_28 11 (by decide)
    (fun k hk => by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
                k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
                k = 20 ∨ k = 21 ∨ k = 22 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    { ops := fnOps_28, ip := 11, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest,
      altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    r0 r1 r2 rest hr0' hr1' hr2' rfl hcfg hact rfl rfl rfl
  dsimp only at hCan
  have hresEq : pack17 ⟨Int.ofNat r0 % P, Int.ofNat r1 % P, Int.ofNat r2 % P⟩ =
      pack17 (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
                      ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩) := by
    rw [hc0, hc1, hc2]
  rw [hresEq] at hCan
  exact rt_cast_cost (by decide) (runsTo_trans hPre hCan)

/-! ## Section 1: `m2v2FnBody_71` (`EQ_POLY_LOOP`, `0x1e`, `39 ops`) -/

private theorem sc_packed_natAbs_lt {M : Nat} {u : Int} (hM : M ≤ 256 ^ 16) (hu : PackedBound M u) :
    u.natAbs < 256 ^ 50 := by
  rcases hu with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  change x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2) < 256 ^ 50
  have h16 : 256 ^ 16 < 256 ^ 17 := by decide
  have h1 : x1 + 256 ^ 17 * x2 < 256 ^ 17 * 256 ^ 16 := by
    have : x2 + 1 ≤ 256 ^ 16 := by omega
    have := Nat.mul_le_mul_left (256 ^ 17) this; rw [Nat.mul_add, Nat.mul_one] at this; omega
  have h2 : x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2) < 256 ^ 17 * (256 ^ 17 * 256 ^ 16) := by
    have : x1 + 256 ^ 17 * x2 + 1 ≤ 256 ^ 17 * 256 ^ 16 := by omega
    have := Nat.mul_le_mul_left (256 ^ 17) this; rw [Nat.mul_add, Nat.mul_one] at this; omega
  have hpow : 256 ^ 17 * (256 ^ 17 * 256 ^ 16) = 256 ^ 50 := by decide
  omega

private theorem sc_fitsNum_sub_of_natAbs {a b : Int} (ha : a.natAbs < 256 ^ 51) (hb : b.natAbs < 256 ^ 51) :
    FitsNum (a - b) := by
  have hpow : 256 ^ 51 + 256 ^ 51 < 256 ^ 52 := by decide
  exact fitsNum_of_natAbs_lt _ 52 (by decide) (by have := Int.natAbs_sub_le a b; omega)

private theorem sc_pack17_eq_nat (e : EF3) (he : e.canonical) :
    pack17 e = Int.ofNat (e.c0.toNat + 256 ^ 17 * (e.c1.toNat + 256 ^ 17 * e.c2.toNat)) := by
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  unfold pack17
  conv => lhs; rw [hB1, hB2, ← ofNat_toNat_eq he.1.1, ← ofNat_toNat_eq he.2.1.1, ← ofNat_toNat_eq he.2.2.1]
  simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul, ← Int.natCast_add]; congr 1
  have c1 : e.c1.toNat * 256 ^ 17 = 256 ^ 17 * e.c1.toNat := Nat.mul_comm _ _
  have c2 : e.c2.toNat * (256 ^ 17 * 256 ^ 17) = 256 ^ 17 * (256 ^ 17 * e.c2.toNat) := by
    rw [Nat.mul_comm, Nat.mul_assoc]
  rw [Nat.mul_add, c1, c2, Nat.add_assoc]

private theorem eqFactor_packed_algebra (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    let ab := EF3.mul a b
    let t := (pack17 ab + pack17 ab) - pack17 b - pack17 a + (P_PACKED + P_PACKED) + 1
    FitsNum (pack17 ab + pack17 ab) ∧
    FitsNum ((pack17 ab + pack17 ab) - pack17 b) ∧
    FitsNum ((pack17 ab + pack17 ab) - pack17 b - pack17 a) ∧
    FitsNum (P_PACKED + P_PACKED) ∧
    FitsNum ((pack17 ab + pack17 ab) - pack17 b - pack17 a + (P_PACKED + P_PACKED)) ∧
    FitsNum t ∧
    PackedBound (4 * PNat) t ∧
    unpack17 t = EF3.eqFactor a b := by
  have hab : (EF3.mul a b).canonical := sc_ef3_mul_canon a b
  dsimp only
  generalize habDef : EF3.mul a b = ab at hab ⊢
  have ha0 := fpCanon_toNat_lt ha.1; have ha1 := fpCanon_toNat_lt ha.2.1; have ha2 := fpCanon_toNat_lt ha.2.2
  have hb0 := fpCanon_toNat_lt hb.1; have hb1 := fpCanon_toNat_lt hb.2.1; have hb2 := fpCanon_toNat_lt hb.2.2
  have hab0 := fpCanon_toNat_lt hab.1; have hab1 := fpCanon_toNat_lt hab.2.1; have hab2 := fpCanon_toNat_lt hab.2.2
  let u0 := 2 * ab.c0.toNat + 2 * PNat - b.c0.toNat - a.c0.toNat + 1
  let u1 := 2 * ab.c1.toNat + 2 * PNat - b.c1.toNat - a.c1.toNat
  let u2 := 2 * ab.c2.toNat + 2 * PNat - b.c2.toNat - a.c2.toNat
  have hu0 : u0 < 4 * PNat := by dsimp only [u0]; omega
  have hu1 : u1 < 4 * PNat := by dsimp only [u1]; omega
  have hu2 : u2 < 4 * PNat := by dsimp only [u2]; omega
  have hPP : P_PACKED = Int.ofNat (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) := by
    unfold P_PACKED PNat P pGoldilocks B136 B272; decide
  have h4Plt : 4 * PNat < 256 ^ 17 := by decide
  have htEq : (pack17 ab + pack17 ab) - pack17 b - pack17 a + (P_PACKED + P_PACKED) + 1 =
      Int.ofNat (u0 + 256 ^ 17 * (u1 + 256 ^ 17 * u2)) := by
    rw [sc_pack17_eq_nat ab hab, sc_pack17_eq_nat a ha, sc_pack17_eq_nat b hb, hPP]
    have hnat : ∀ (B : Nat),
        (u0 + B * (u1 + B * u2)) + (b.c0.toNat + B * (b.c1.toNat + B * b.c2.toNat)) +
        (a.c0.toNat + B * (a.c1.toNat + B * a.c2.toNat)) =
        (ab.c0.toNat + B * (ab.c1.toNat + B * ab.c2.toNat)) +
        (ab.c0.toNat + B * (ab.c1.toNat + B * ab.c2.toNat)) +
        ((PNat + B * (PNat + B * PNat)) + (PNat + B * (PNat + B * PNat))) + 1 := fun B => by
      dsimp only [u0, u1, u2]
      have h0 : 2 * ab.c0.toNat + 2 * PNat - b.c0.toNat - a.c0.toNat + 1 + b.c0.toNat + a.c0.toNat =
                ab.c0.toNat + ab.c0.toNat + (PNat + PNat) + 1 := by omega
      have h1 : 2 * ab.c1.toNat + 2 * PNat - b.c1.toNat - a.c1.toNat + b.c1.toNat + a.c1.toNat =
                ab.c1.toNat + ab.c1.toNat + (PNat + PNat) := by omega
      have h2 : 2 * ab.c2.toNat + 2 * PNat - b.c2.toNat - a.c2.toNat + b.c2.toNat + a.c2.toNat =
                ab.c2.toNat + ab.c2.toNat + (PNat + PNat) := by omega
      simp only [Nat.mul_add]
      have h1B := congrArg (fun z => B * z) h1; simp only [Nat.mul_add] at h1B
      have h2B := congrArg (fun z => B * (B * z)) h2; simp only [Nat.mul_add] at h2B; omega
    have hcast := congrArg Int.ofNat (hnat (256 ^ 17))
    simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hcast ⊢
    omega
  have hpb : PackedBound (4 * PNat) ((pack17 ab + pack17 ab) - pack17 b - pack17 a + (P_PACKED + P_PACKED) + 1) :=
    ⟨u0, u1, u2, hu0, hu1, hu2, htEq⟩
  have hpb2ab := sc_packedBound_add (pack17_packedBound ab hab) (pack17_packedBound ab hab)
  have hFits2ab : FitsNum (pack17 ab + pack17 ab) := packedBound_fitsNum (M := PNat + PNat) (by decide) hpb2ab
  have hFits2P : FitsNum (P_PACKED + P_PACKED) :=
    packedBound_fitsNum (M := 2 * PNat + 2) (by decide)
      (sc_packedBound_mono (by omega)
        (sc_packedBound_add (M1 := PNat + 1) (M2 := PNat + 1)
          ⟨PNat, PNat, PNat, by omega, by omega, by omega, hPP⟩
          ⟨PNat, PNat, PNat, by omega, by omega, by omega, hPP⟩))
  have hna2ab : (pack17 ab + pack17 ab).natAbs < 256 ^ 50 := sc_packed_natAbs_lt (by decide) hpb2ab
  have hnab : (pack17 b).natAbs < 256 ^ 50 := sc_packed_natAbs_lt (by decide) (pack17_packedBound b hb)
  have hnaa : (pack17 a).natAbs < 256 ^ 50 := sc_packed_natAbs_lt (by decide) (pack17_packedBound a ha)
  have hpow50 : 256 ^ 50 + 256 ^ 50 < 256 ^ 51 := by decide
  have hpow51 : 256 ^ 51 < 256 ^ 52 := by decide
  have hnaSub1 : ((pack17 ab + pack17 ab) - pack17 b).natAbs < 256 ^ 51 := by
    have := Int.natAbs_sub_le (pack17 ab + pack17 ab) (pack17 b); omega
  have hFitsSub1 : FitsNum ((pack17 ab + pack17 ab) - pack17 b) := fitsNum_of_natAbs_lt _ 51 (by decide) hnaSub1
  have hFitsSub2 : FitsNum ((pack17 ab + pack17 ab) - pack17 b - pack17 a) :=
    sc_fitsNum_sub_of_natAbs hnaSub1 (by omega : (pack17 a).natAbs < 256 ^ 51)
  have hFitsT : FitsNum ((pack17 ab + pack17 ab) - pack17 b - pack17 a + (P_PACKED + P_PACKED) + 1) :=
    packedBound_fitsNum (M := 4 * PNat) (by decide) hpb
  have hFitsPre : FitsNum ((pack17 ab + pack17 ab) - pack17 b - pack17 a + (P_PACKED + P_PACKED)) := by
    have hnaT : ((pack17 ab + pack17 ab) - pack17 b - pack17 a + (P_PACKED + P_PACKED) + 1).natAbs < 256 ^ 50 :=
      sc_packed_natAbs_lt (by decide) hpb
    have hposT : 1 ≤ (pack17 ab + pack17 ab) - pack17 b - pack17 a + (P_PACKED + P_PACKED) + 1 := by
      rw [htEq]; have hu0Pos : 1 ≤ u0 := by dsimp only [u0]; omega
      exact Int.ofNat_le.mpr (Nat.le_add_right_of_le hu0Pos)
    have hle : ((pack17 ab + pack17 ab) - pack17 b - pack17 a + (P_PACKED + P_PACKED)).natAbs ≤
        ((pack17 ab + pack17 ab) - pack17 b - pack17 a + (P_PACKED + P_PACKED) + 1).natAbs := by omega
    exact fitsNum_of_natAbs_lt _ 50 (by decide) (Nat.lt_of_le_of_lt hle hnaT)
  have hunp : unpack17 ((pack17 ab + pack17 ab) - pack17 b - pack17 a + (P_PACKED + P_PACKED) + 1) = EF3.eqFactor a b := by
    rw [htEq, unpack17_of_packed (by omega) (by omega) (by omega)]
    have hSubInt : ∀ (x y z : Int) (hx : FpCanon x) (hy : FpCanon y) (hz : FpCanon z),
        Int.ofNat (2 * x.toNat + 2 * PNat - y.toNat - z.toNat) = 2 * x - y - z + 2 * P := fun x y z hx hy hz => by
      have hxn := fpCanon_toNat_lt hx; have hyn := fpCanon_toNat_lt hy; have hzn := fpCanon_toNat_lt hz
      have h1 : 2 * x.toNat + 2 * PNat - y.toNat - z.toNat + y.toNat + z.toNat = 2 * x.toNat + 2 * PNat := by omega
      have h2 := congrArg Int.ofNat h1
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at h2 ⊢
      rw [Int.toNat_of_nonneg hx.1, Int.toNat_of_nonneg hy.1, Int.toNat_of_nonneg hz.1,
          show (PNat : Int) = P from rfl] at h2
      omega
    have hu0Int : Int.ofNat u0 = 2 * ab.c0 - b.c0 - a.c0 + 2 * P + 1 := by
      dsimp only [u0]; rw [show Int.ofNat (_ + 1) = Int.ofNat _ + 1 by rfl, hSubInt _ _ _ hab.1 hb.1 ha.1]
    have hu1Int : Int.ofNat u1 = 2 * ab.c1 - b.c1 - a.c1 + 2 * P := hSubInt _ _ _ hab.2.1 hb.2.1 ha.2.1
    have hu2Int : Int.ofNat u2 = 2 * ab.c2 - b.c2 - a.c2 + 2 * P := hSubInt _ _ _ hab.2.2 hb.2.2 ha.2.2
    rw [hu0Int, hu1Int, hu2Int, ← habDef]
    have h2P : (2 * P) % P = 0 := by unfold P pGoldilocks; decide
    have hNorm : ∀ x y : Int, (x + 2 * P + y) % P = (x + y) % P := fun x y => by
      rw [Int.add_emod (x + 2 * P), Int.add_emod x (2 * P), h2P, Int.add_zero, Int.emod_emod, ← Int.add_emod]
    have hNorm0 : ∀ x : Int, (x + 2 * P) % P = x % P := fun x => by
      rw [Int.add_emod x (2 * P), h2P, Int.add_zero, Int.emod_emod]
    unfold EF3.eqFactor EF3.oneMinus EF3.add EF3.mul EF3.one fAdd
    unfold EF3.sub fSub
    simp only [EF3.mk.injEq, Int.zero_sub, Int.zero_add, Int.add_zero, hNorm, hNorm0]
    have haddP : ∀ x : Int, (x + P) % P = x % P := fun x => Int.add_emod_right x P
    have h1 : ∀ x y : Int, (x % P + y % P) % P = (x + y) % P := fun x y => (Int.add_emod x y P).symm
    have h2 : ∀ x y : Int, (x % P * (y % P)) % P = (x * y) % P := fun x y => (Int.mul_emod x y P).symm
    have h4 : ∀ x y : Int, (x % P + y) % P = (x + y) % P := fun x y => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have h5 : ∀ x y : Int, (x + y % P) % P = (x + y) % P := fun x y => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have h6 : ∀ x : Int, (7 * (x % P)) % P = (7 * x) % P := fun x => by rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h7 : ∀ x y : Int, ((x + P) % P * ((y + P) % P)) % P = (x * y) % P := fun x y => by rw [haddP, haddP, h2]
    have hPol1 : ∀ x y z : Int, (2 * (x % P) - y - z + 1) % P = (2 * x - y - z + 1) % P := fun x y z => by
      have hm2 : (2 * (x % P)) % P = (2 * x) % P := by rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have hs1 : (2 * (x % P) - y) % P = (2 * x - y) % P := by rw [Int.sub_emod, hm2, ← Int.sub_emod]
      have hs2 : (2 * (x % P) - y - z) % P = (2 * x - y - z) % P := by rw [Int.sub_emod, hs1, ← Int.sub_emod]
      rw [Int.add_emod, hs2, ← Int.add_emod]
    have hPol0 : ∀ x y z : Int, (2 * (x % P) - y - z) % P = (2 * x - y - z) % P := fun x y z => by
      have hm2 : (2 * (x % P)) % P = (2 * x) % P := by rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have hs1 : (2 * (x % P) - y) % P = (2 * x - y) % P := by rw [Int.sub_emod, hm2, ← Int.sub_emod]
      rw [Int.sub_emod, hs1, ← Int.sub_emod]
    have hR0 : ((1 - a.c0 + P) % P * ((1 - b.c0 + P) % P) +
        7 * ((-a.c1 + P) % P * ((-b.c2 + P) % P) + (-a.c2 + P) % P * ((-b.c1 + P) % P))) % P =
        ((1 - a.c0) * (1 - b.c0) + 7 * ((-a.c1) * (-b.c2) + (-a.c2) * (-b.c1))) % P := by
      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod, haddP]
    have hR1 : ((1 - a.c0 + P) % P * ((-b.c1 + P) % P) + (-a.c1 + P) % P * ((1 - b.c0 + P) % P) +
        7 * ((-a.c2 + P) % P * ((-b.c2 + P) % P))) % P =
        ((1 - a.c0) * (-b.c1) + (-a.c1) * (1 - b.c0) + 7 * ((-a.c2) * (-b.c2))) % P := by
      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod, haddP]
    have hR2 : ((1 - a.c0 + P) % P * ((-b.c2 + P) % P) + (-a.c1 + P) % P * ((-b.c1 + P) % P) +
        (-a.c2 + P) % P * ((1 - b.c0 + P) % P)) % P =
        ((1 - a.c0) * (-b.c2) + (-a.c1) * (-b.c1) + (-a.c2) * (1 - b.c0)) % P := by
      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod, haddP]
    refine ⟨?_, ?_, ?_⟩
    · rw [hPol1, hR0, h1]
      congr 1; simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_one, Int.neg_mul, Int.mul_neg]; omega
    · rw [hPol0, hR1, h1]
      congr 1; simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_one, Int.neg_mul, Int.mul_neg]; omega
    · rw [hPol0, hR2, h1]
      congr 1; simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_one, Int.neg_mul, Int.mul_neg]; omega
  exact ⟨hFits2ab, hFitsSub1, hFitsSub2, hFits2P, hFitsPre, hFitsT, hpb, hunp⟩

private theorem ef3_mul_assoc_sc (a b c : EF3) : EF3.mul (EF3.mul a b) c = EF3.mul a (EF3.mul b c) :=
  mv3_air_ef3_mul_assoc a b c

private theorem ef3_mul_comm_sc (a b : EF3) : EF3.mul a b = EF3.mul b a := by
  cases a; cases b; unfold EF3.mul; simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> (congr 1; simp only [Int.mul_comm]; omega)

private theorem ef3_mul_one_left_sc (a : EF3) (ha : a.canonical) : EF3.mul EF3.one a = a := by
  cases a; unfold EF3.mul EF3.one; simp only [Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_zero, EF3.mk.injEq]
  exact ⟨Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2⟩

private theorem ef3_mul_one_right_sc (a : EF3) (ha : a.canonical) : EF3.mul a EF3.one = a := by
  cases a; unfold EF3.mul EF3.one; simp only [Int.mul_one, Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_zero, EF3.mk.injEq]
  exact ⟨Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2⟩

private theorem ef3EqBit_eq_eqFactor (a b : EF3) : ef3EqBit a b = EF3.eqFactor a b := by
  cases a with | mk a0 a1 a2 =>
  cases b with | mk b0 b1 b2 =>
  rfl

private theorem ef3EqBit_canon (a b : EF3) : (ef3EqBit a b).canonical := by
  unfold ef3EqBit; exact sc_ef3_add_canon _ _

private theorem m2v2EvalEqList_foldl_shift (as bs : List EF3) (acc : EF3) (hacc : acc.canonical) :
    (as.zip bs).foldl (fun a (x, y) => EF3.mul a (ef3EqBit x y)) acc =
    EF3.mul acc (m2v2EvalEqList as bs) := by
  unfold m2v2EvalEqList
  induction as generalizing bs acc with
  | nil => simp [ef3_mul_one_right_sc acc hacc]
  | cons a as ih =>
    cases bs with
    | nil => simp [ef3_mul_one_right_sc acc hacc]
    | cons b bs =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      rw [ih bs (EF3.mul acc (ef3EqBit a b)) (sc_ef3_mul_canon _ _),
          ih bs (EF3.mul EF3.one (ef3EqBit a b)) (sc_ef3_mul_canon _ _),
          ef3_mul_one_left_sc _ (ef3EqBit_canon _ _),
          ef3_mul_assoc_sc]

private theorem m2v2EvalEqList_cons (a b : EF3) (as bs : List EF3) :
    m2v2EvalEqList (a :: as) (b :: bs) = EF3.mul (EF3.eqFactor a b) (m2v2EvalEqList as bs) := by
  unfold m2v2EvalEqList
  simp only [List.zip_cons_cons, List.foldl_cons]
  rw [ef3_mul_one_left_sc _ (ef3EqBit_canon _ _),
      m2v2EvalEqList_foldl_shift as bs (ef3EqBit a b) (ef3EqBit_canon _ _),
      ef3EqBit_eq_eqFactor]
  rfl

private theorem m2v2EvalEqList_canon (as bs : List EF3) : (m2v2EvalEqList as bs).canonical := by
  cases as with
  | nil => exact sc_ef3_one_canon
  | cons a as => cases bs with
    | nil => exact sc_ef3_one_canon
    | cons b bs => rw [m2v2EvalEqList_cons]; exact sc_ef3_mul_canon _ _

private theorem sc_decodeEF3List_cons (bs : ByteArray) (n : Nat) (hsz : 24 * (n + 1) ≤ bs.size) :
    decodeEF3List bs (n + 1) = decodeEF3_24 (bs.extract 0 24) :: decodeEF3List (bs.extract 24 bs.size) n := by
  have haux : ∀ k, k ≤ n →
      decodeEF3List bs (k + 1) = decodeEF3_24 (bs.extract 0 24) :: decodeEF3List (bs.extract 24 bs.size) k := by
    intro k hk
    induction k with
    | zero => simp [decodeEF3List]
    | succ j ih =>
      have h1 : decodeEF3List bs (j + 1 + 1) =
          decodeEF3List bs (j + 1) ++ [decodeEF3_24 (bs.extract (24 * (j + 1)) (24 * (j + 1 + 1)))] := rfl
      have h2 : decodeEF3List (bs.extract 24 bs.size) (j + 1) =
          decodeEF3List (bs.extract 24 bs.size) j ++ [decodeEF3_24 ((bs.extract 24 bs.size).extract (24 * j) (24 * (j + 1)))] := rfl
      have h := ba_extract_extract bs 24 bs.size (24 * j) 24 (by omega) (by omega)
      rw [show 24 + 24 * j = 24 * (j + 1) by omega,
          show 24 * j + 24 = 24 * (j + 1) by omega,
          show 24 * (j + 1) + 24 = 24 * (j + 1 + 1) by omega] at h
      rw [h1, ih (by omega), h2, List.cons_append, h]
  exact haux n (Nat.le_refl n)

private theorem fn71_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (rest alt : List ByteArray) :
    ∀ (n : Nat) (aBlob bBlob : ByteArray) (acc : EF3),
      1 ≤ n → n ≤ 400 → aBlob.size = 24 * n → bBlob.size = 24 * n → acc.canonical →
      (∀ i < n, (decodeEF3_24 (aBlob.extract (24 * i) (24 * (i + 1)))).canonical) →
      (∀ i < n, (decodeEF3_24 (bBlob.extract (24 * i) (24 * (i + 1)))).canonical) →
      RunsTo (163 * n)
        { ops := m2v2FnOps_71, ip := 4, codeSep := cs,
          stack := bBlob :: aBlob :: encodeScriptNum (pack17 acc) :: rest,
          altStack := alt, controlStack := .loop 3 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_71, ip := 38, codeSep := cs,
          stack := ByteArray.empty :: ByteArray.empty ::
                   encodeScriptNum (pack17 (EF3.mul acc (m2v2EvalEqList (decodeEF3List aBlob n) (decodeEF3List bBlob n)))) :: rest,
          altStack := alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 3 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk0 := m2v2_lk_0 htbl
  have hlk2 := m2v2_lk_small htbl 2 0x02 m2v2FnBody_48 (mv3_enc_small 2 (by decide) (by decide)) m2v2FnLookup_48
  have hlk4 := m2v2_lk_small htbl 4 0x04 m2v2FnBody_50 (mv3_enc_small 4 (by decide) (by decide)) m2v2FnLookup_50
  intro n
  induction n with
  | zero => intro _ _ _ hn; omega
  | succ m ih =>
    intro aBlob bBlob acc _ hnLe haSz hbSz hacc haC hbC
    let a0 := decodeEF3_24 (aBlob.extract 0 24)
    let b0 := decodeEF3_24 (bBlob.extract 0 24)
    let aTail := aBlob.extract 24 aBlob.size
    let bTail := bBlob.extract 24 bBlob.size
    have ha0C : a0.canonical := haC 0 (by omega)
    have hb0C : b0.canonical := hbC 0 (by omega)
    have ha0Sz : (aBlob.extract 0 24).size = 24 := by rw [ba_size_extract _ 0 24 (by omega)]; omega
    have hb0Sz : (bBlob.extract 0 24).size = 24 := by rw [ba_size_extract _ 0 24 (by omega)]; omega
    have haTailSz : aTail.size = 24 * m := by rw [ba_size_extract _ 24 _ (by omega)]; omega
    have hbTailSz : bTail.size = 24 * m := by rw [ba_size_extract _ 24 _ (by omega)]; omega
    have hA : RunsTo 72
        { ops := m2v2FnOps_71, ip := 4, codeSep := cs,
          stack := bBlob :: aBlob :: encodeScriptNum (pack17 acc) :: rest,
          altStack := alt, controlStack := .loop 3 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_71, ip := 16, codeSep := cs,
          stack := encodeScriptNum (pack17 b0) :: encodeScriptNum (pack17 a0) :: encodeScriptNum (pack17 acc) :: rest,
          altStack := aTail :: bTail :: alt, controlStack := .loop 3 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+30+(1+(1+(1+30+0)))))))))))) (by decide)
      apply rt_push (.direct 1) _ hcfg hactL (by decide) rfl (by decide) (by decide); rw [m2v2_enc_24]
      apply rt_split hcfg hactL (by decide) rfl (fitsNum_small 24 (by decide)) (by omega)
      apply rt_toAlt hactL (by decide) rfl
      apply rt_swap hactL (by decide) rfl
      apply rt_push (.direct 1) _ hcfg hactL (by decide) rfl (by decide) (by decide); rw [m2v2_enc_24]
      apply rt_split hcfg hactL (by decide) rfl (fitsNum_small 24 (by decide)) (by omega)
      apply rt_toAlt hactL (by decide) rfl
      apply rt_smallInt 4 hactL (by decide) rfl
      apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hactL (by decide) rfl hlk4 decode_m2v2FnBody_50
        ⟨hcfg, rfl, rfl, rfl, aBlob.extract 0 24, _, ha0Sz, ha0C, rfl, rfl⟩
      apply rt_swap hactL (by decide) rfl
      apply rt_smallInt 4 hactL (by decide) rfl
      apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hactL (by decide) rfl hlk4 decode_m2v2FnBody_50
        ⟨hcfg, rfl, rfl, rfl, bBlob.extract 0 24, _, hb0Sz, hb0C, rfl, rfl⟩
      exact runsTo_refl _
    have ⟨hf2ab, hfSub1, hfSub2, hf2P, hfPre, hfT, hpbT, hunpT⟩ := eqFactor_packed_algebra a0 b0 ha0C hb0C
    have hfb : FitsNum (pack17 b0) := packedBound_fitsNum (M := PNat) (by decide) (pack17_packedBound b0 hb0C)
    have hfa : FitsNum (pack17 a0) := packedBound_fitsNum (M := PNat) (by decide) (pack17_packedBound a0 ha0C)
    have hfab : FitsNum (pack17 (EF3.mul a0 b0)) := packedBound_fitsNum (M := PNat) (by decide) (pack17_packedBound _ (sc_ef3_mul_canon a0 b0))
    have hfPP : FitsNum P_PACKED := packedBound_fitsNum (M := PNat + 1) (by decide) ⟨PNat, PNat, PNat, by omega, by omega, by omega, by unfold P_PACKED PNat P pGoldilocks B136 B272; decide⟩
    let eqF := EF3.eqFactor a0 b0
    have hB : RunsTo 90
        { ops := m2v2FnOps_71, ip := 16, codeSep := cs,
          stack := encodeScriptNum (pack17 b0) :: encodeScriptNum (pack17 a0) :: encodeScriptNum (pack17 acc) :: rest,
          altStack := aTail :: bTail :: alt, controlStack := .loop 3 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_71, ip := 37, codeSep := cs,
          stack := encodeBool (bTail.size == 0) :: bTail :: aTail ::
                   encodeScriptNum (pack17 (EF3.mul acc eqF)) :: rest,
          altStack := alt, controlStack := .loop 3 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1+(1+(1+34+(1+(1+(1+(1+(1+(1+(1+(1+1+(1+(1+(1+(1+(1+(1+34+(1+(1+(1+(1+0))))))))))))))))))))) (by decide)
      apply rt_2dup hactL (by decide) rfl
      apply rt_push .op0 ByteArray.empty hcfg hactL (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn46_MULE_PK hactL (by decide) rfl hlk0 decode_m2v2FnBody_46
        ⟨hcfg, rfl, rfl, rfl, a0, b0, _, ha0C, hb0C, rfl, rfl⟩
      apply rt_dup hactL (by decide) rfl
      apply rt_add hcfg hactL (by decide) rfl hfab hfab hf2ab
      apply rt_swap hactL (by decide) rfl
      apply rt_sub hcfg hactL (by decide) rfl hf2ab hfb hfSub1
      apply rt_swap hactL (by decide) rfl
      apply rt_sub hcfg hactL (by decide) rfl hfSub1 hfa hfSub2
      apply rt_smallInt 2 hactL (by decide) rfl
      apply rt_invoke cert_m2v2_fn48_P_PK hactL (by decide) rfl hlk2 decode_m2v2FnBody_48 ⟨hcfg, rfl, rfl, rfl, rfl⟩
      apply rt_dup hactL (by decide) rfl
      apply rt_add hcfg hactL (by decide) rfl hfPP hfPP hf2P
      apply rt_add hcfg hactL (by decide) rfl hfSub2 hf2P hfPre
      apply rt_1add hcfg hactL (by decide) rfl hfPre hfT
      apply rt_push .op0 ByteArray.empty hcfg hactL (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn46_MULE_PK_unred_2x4 hactL (by decide) rfl hlk0 decode_m2v2FnBody_46
        ⟨hcfg, rfl, rfl, rfl, pack17 acc, _, rest,
         sc_packedBound_mono (by omega) (pack17_packedBound acc hacc), hpbT, rfl,
         by rw [sc_unpack17_pack17 hacc, hunpT]⟩
      apply rt_fromAlt hactL (by decide) rfl
      apply rt_fromAlt hactL (by decide) rfl
      apply rt_size hactL (by decide) rfl
      apply rt_not hcfg hactL (by decide) rfl (fitsNum_small bTail.size (by omega))
      rw [sc_encodeNotInt_nat]
      exact runsTo_refl _
    have hAB := runsTo_trans hA hB
    rw [sc_decodeEF3List_cons aBlob m (by omega), sc_decodeEF3List_cons bBlob m (by omega), m2v2EvalEqList_cons]
    cases m with
    | zero =>
      have haE : aTail = ByteArray.empty := sc_ba_empty_of_size_zero haTailSz
      have hbE : bTail = ByteArray.empty := sc_ba_empty_of_size_zero hbTailSz
      have hbeq : (bTail.size == 0) = true := by rw [hbTailSz]; rfl
      rw [hbeq, haE, hbE] at hAB
      simp only [decodeEF3List, m2v2EvalEqList, List.zip_nil_left, List.foldl_nil]
      rw [ef3_mul_one_right_sc eqF (sc_ef3_add_canon _ _)]
      refine rt_cast_cost (c1 := 72 + 90 + 1) (by decide) (runsTo_trans hAB ?_)
      exact runsTo_until_exit _ 3 ctrl (encodeBool true) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
    | succ m' =>
      have hbeq : (bTail.size == 0) = false := by rw [hbTailSz]; simp [BEq.beq]
      rw [hbeq] at hAB
      have haTC : ∀ i < m' + 1, (decodeEF3_24 (aTail.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
        have h := ba_extract_extract aBlob 24 aBlob.size (24 * i) 24 (by omega) (by omega)
        rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
            show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at h
        rw [h]; exact haC (i + 1) (by omega)
      have hbTC : ∀ i < m' + 1, (decodeEF3_24 (bTail.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
        have h := ba_extract_extract bBlob 24 bBlob.size (24 * i) 24 (by omega) (by omega)
        rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
            show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at h
        rw [h]; exact hbC (i + 1) (by omega)
      have hrec := ih aTail bTail (EF3.mul acc eqF) (by omega) (by omega) haTailSz hbTailSz (sc_ef3_mul_canon _ _) haTC hbTC
      rw [ef3_mul_assoc_sc] at hrec
      refine rt_cast_cost (c1 := 72 + 90 + 1 + 163 * (m' + 1)) (by omega) (runsTo_trans (runsTo_trans hAB ?_) hrec)
      exact runsTo_until_continue _ 3 ctrl (encodeBool false) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)

/-- **Certified `m2v2FnBody_71` (`EQ_POLY_LOOP`, `0x1e`, `39 ops`):**
    computes `pack17 (m2v2EvalEqList (decodeEF3List aBlob n) (decodeEF3List bBlob n))`
    at exact cost `5 + 163 * n` for any `1 ≤ n ≤ 400`. -/
theorem cert_m2v2_fn71_EQ_POLY_LOOP :
    FnSpec m2v2FnOps_71 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (aBlob bBlob : ByteArray) (rest : List ByteArray),
        1 ≤ n ∧ n ≤ 400 ∧ aBlob.size = 24 * n ∧ bBlob.size = 24 * n ∧
        (∀ i < n, (decodeEF3_24 (aBlob.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < n, (decodeEF3_24 (bBlob.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        cost = 5 + 163 * n ∧
        sin = bBlob :: aBlob :: rest ∧
        sout = encodeScriptNum (pack17 (m2v2EvalEqList (decodeEF3List aBlob n) (decodeEF3List bBlob n))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, n, aBlob, bBlob, rest, hn1, hn400, haSz, hbSz, haC, hbC, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hPre : RunsTo 4
      { ops := m2v2FnOps_71, ip := 0, codeSep := cs, stack := bBlob :: aBlob :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_71, ip := 4, codeSep := cs, stack := bBlob :: aBlob :: encodeScriptNum (pack17 EF3.one) :: rest,
        altStack := altOut, controlStack := .loop 3 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+1))) (by decide)
    apply rt_smallInt 1 hact (by decide) rfl
    rw [show Int.ofNat 1 = pack17 EF3.one from sc_pack17_one.symm]
    apply rt_rot hact (by decide) rfl
    apply rt_rot hact (by decide) rfl
    exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
  have hL := fn71_loop tx idx cfg hcfg fnOut htbl cs ctrl hact rest altOut n aBlob bBlob EF3.one
    hn1 hn400 haSz hbSz sc_ef3_one_canon haC hbC
  rw [ef3_mul_one_left_sc _ (m2v2EvalEqList_canon _ _)] at hL
  have hEnd : RunsTo 1
      { ops := m2v2FnOps_71, ip := 38, codeSep := cs,
        stack := ByteArray.empty :: ByteArray.empty ::
                 encodeScriptNum (pack17 (m2v2EvalEqList (decodeEF3List aBlob n) (decodeEF3List bBlob n))) :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_71, ip := 39, codeSep := cs,
        stack := encodeScriptNum (pack17 (m2v2EvalEqList (decodeEF3List aBlob n) (decodeEF3List bBlob n))) :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 0) (by decide)
    apply rt_2drop hact (by decide) rfl
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hL) hEnd)

/-! ## Section 2: `m2v2FnBody_73` (`BATCH_EVAL_24`, `0x20`, `55 ops`) -/

private theorem fn73_c0 (i : Nat) (hi : i < 40) :
    m2v2FnOps_73[i]'(by rw [m2v2FnOps_73_size]; omega) = m2v2Fn_73__c0[i]'(by rw [m2v2Fn_73__sz_c0]; omega) := by
  simp only [m2v2FnOps_73]; rw [Array.getElem_append_left (by rw [m2v2Fn_73__sz_c0]; omega)]

private theorem fn73_c1 (i : Nat) (hi1 : 40 ≤ i) (hi2 : i < 55) :
    m2v2FnOps_73[i]'(by rw [m2v2FnOps_73_size]; omega) = m2v2Fn_73__c1[i - 40]'(by rw [m2v2Fn_73__sz_c1]; omega) := by
  simp only [m2v2FnOps_73]; rw [Array.getElem_append_right (by rw [m2v2Fn_73__sz_c0]; omega)]; simp only [m2v2Fn_73__sz_c0]

/-- Reverse-order Horner step accumulator `acc_new = elem + alpha * acc` over a byte buffer of `k` 24B elements. -/
private def hornerRevAcc (alpha : EF3) (buf : ByteArray) : Nat → Int → Int
  | 0, acc => acc
  | k + 1, acc =>
    let e := decodeEF3_24 (buf.extract (24 * k) (24 * (k + 1)))
    hornerRevAcc alpha buf k (mulCol17Pk (colsk alpha) (unpack17 acc) + pack17 e)

private theorem hornerRevAcc_props (alpha : EF3) (ha : alpha.canonical) (buf : ByteArray) :
    ∀ (k : Nat) (acc : Int),
      24 * k ≤ buf.size →
      (∀ i < k, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) →
      PackedBound (PNat + 3 * PNat * PNat) acc →
      PackedBound (PNat + 3 * PNat * PNat) (hornerRevAcc alpha buf k acc) ∧
      unpack17 (hornerRevAcc alpha buf k acc) =
        (decodeEF3List buf k).foldr (fun c a => EF3.add c (EF3.mul alpha a)) (unpack17 acc) := by
  intro k
  induction k with
  | zero => intro acc _ _ hacc; exact ⟨hacc, rfl⟩
  | succ m ih =>
    intro acc hsz hcan hacc
    let e := decodeEF3_24 (buf.extract (24 * m) (24 * (m + 1)))
    have heC : e.canonical := hcan m (by omega)
    have huAccC : (unpack17 acc).canonical := by
      unfold unpack17 EF3.canonical FpCanon
      exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
             ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
             ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
    have hmulB : PackedBound (3 * PNat * PNat) (mulCol17Pk (colsk alpha) (unpack17 acc)) :=
      sc_mulCol17Pk_packedBound alpha (unpack17 acc) ha huAccC
    have hpkB : PackedBound PNat (pack17 e) := pack17_packedBound e heC
    have hnextB : PackedBound (PNat + 3 * PNat * PNat) (mulCol17Pk (colsk alpha) (unpack17 acc) + pack17 e) :=
      sc_packedBound_mono (by omega) (sc_packedBound_add hmulB hpkB)
    have hunpNext : unpack17 (mulCol17Pk (colsk alpha) (unpack17 acc) + pack17 e) =
        EF3.add e (EF3.mul alpha (unpack17 acc)) := by
      rw [sc_unpack17_add hmulB hpkB (by decide), unpack17_mulCol17Pk alpha (unpack17 acc) ha huAccC,
          sc_unpack17_pack17 heC]
      unfold EF3.add fAdd; simp only [Int.add_comm]
    have ⟨hbFin, huFin⟩ := ih (mulCol17Pk (colsk alpha) (unpack17 acc) + pack17 e) (by omega) (fun i hi => hcan i (by omega)) hnextB
    rw [hunpNext] at huFin
    refine ⟨hbFin, ?_⟩
    simp only [hornerRevAcc, decodeEF3List, List.foldr_append, List.foldr_cons, List.foldr_nil]
    exact huFin

private theorem hornerEF3_eq_foldr (alpha : EF3) (xs : List EF3) :
    hornerEF3 alpha xs = xs.foldr (fun c a => EF3.add c (EF3.mul alpha a)) EF3.zero := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [hornerEF3, List.foldr_cons, ih]

private theorem fn73_inner_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (alpha : EF3) (ha : alpha.canonical) (rest altBase : List ByteArray) :
    ∀ (k : Nat) (chunk : ByteArray) (acc : Int),
      1 ≤ k → k ≤ 4 → chunk.size = 24 * k →
      (∀ i < k, (decodeEF3_24 (chunk.extract (24 * i) (24 * (i + 1)))).canonical) →
      PackedBound (PNat + 3 * PNat * PNat) acc →
      RunsTo (82 * k)
        { ops := m2v2FnOps_73, ip := 13, codeSep := cs,
          stack := chunk :: encodeScriptNum acc ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := altBase, controlStack := .loop 12 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_73, ip := 38, codeSep := cs,
          stack := ByteArray.empty :: encodeScriptNum (hornerRevAcc alpha chunk k acc) ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := altBase, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 12 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk4 := m2v2_lk_small htbl 4 0x04 m2v2FnBody_50 (mv3_enc_small 4 (by decide) (by decide)) m2v2FnLookup_50
  have hlk29 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_69
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ m ih =>
    intro chunk acc _ hk4 hsz hcan hacc
    let eBytes := chunk.extract (24 * m) (24 * (m + 1))
    let e := decodeEF3_24 eBytes
    let cPref := chunk.extract 0 (24 * m)
    have heC : e.canonical := hcan m (by omega)
    have heSz : eBytes.size = 24 := by rw [ba_size_extract _ _ _ (by omega)]; omega
    have hcPrefSz : cPref.size = 24 * m := by rw [ba_size_extract _ 0 _ (by omega)]; omega
    have hsubEq : Int.ofNat chunk.size - Int.ofNat 24 = Int.ofNat (24 * m) := by
      rw [hsz]; simp only [Int.ofNat_eq_natCast]; omega
    rcases hacc with ⟨x0, x1, x2, hx0, hx1, hx2, haccEq⟩
    have hB128 : PNat + 3 * PNat * PNat < 128 * 256 ^ 16 := by decide
    have hx0' : x0 < 128 * 256 ^ 16 := by omega
    have hx1' : x1 < 128 * 256 ^ 16 := by omega
    have hx2' : x2 < 128 * 256 ^ 16 := by omega
    have huAccEq : unpack17 acc = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
      rw [haccEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
    have huAccC : (unpack17 acc).canonical := by
      unfold unpack17 EF3.canonical FpCanon
      exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
             ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
             ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
    have hmulB := sc_mulCol17Pk_packedBound alpha (unpack17 acc) ha huAccC
    have hpkB := pack17_packedBound e heC
    have hnextB : PackedBound (PNat + 3 * PNat * PNat) (mulCol17Pk (colsk alpha) (unpack17 acc) + pack17 e) :=
      sc_packedBound_mono (by omega) (sc_packedBound_add hmulB hpkB)
    have hfMul : FitsNum (mulCol17Pk (colsk alpha) (unpack17 acc)) := packedBound_fitsNum (M := 3 * PNat * PNat) (by decide) hmulB
    have hfPk : FitsNum (pack17 e) := packedBound_fitsNum (M := PNat) (by decide) hpkB
    have hfNext : FitsNum (mulCol17Pk (colsk alpha) (unpack17 acc) + pack17 e) :=
      packedBound_fitsNum (M := PNat + 3 * PNat * PNat) (by decide) hnextB
    have hA : RunsTo 39
        { ops := m2v2FnOps_73, ip := 13, codeSep := cs,
          stack := chunk :: encodeScriptNum acc ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := altBase, controlStack := .loop 12 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_73, ip := 22, codeSep := cs,
          stack := encodeScriptNum acc ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := encodeScriptNum (pack17 e) :: cPref :: altBase, controlStack := .loop 12 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+30+(1+0))))))))) (by decide)
      apply rt_size hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 13 (by decide)]; rfl)
      apply rt_push (.direct 1) _ hcfg hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 14 (by decide)]; rfl) (by decide) (by decide); rw [m2v2_enc_24]
      apply rt_sub hcfg hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 15 (by decide)]; rfl) (fitsNum_small chunk.size (by omega)) (fitsNum_small 24 (by decide)) (by rw [hsubEq]; exact fitsNum_small (24 * m) (by omega))
      rw [hsubEq]
      apply rt_split hcfg hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 16 (by decide)]; rfl) (fitsNum_small (24 * m) (by omega)) (by omega)
      rw [hsz]
      apply rt_swap hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 17 (by decide)]; rfl)
      apply rt_toAlt hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 18 (by decide)]; rfl)
      apply rt_smallInt 4 hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 19 (by decide)]; rfl)
      apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 20 (by decide)]; rfl) hlk4 decode_m2v2FnBody_50
        ⟨hcfg, rfl, rfl, rfl, eBytes, _, heSz, heC, rfl, rfl⟩
      apply rt_toAlt hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 21 (by decide)]; rfl)
      exact runsTo_refl _
    have hB : RunsTo 42
        { ops := m2v2FnOps_73, ip := 22, codeSep := cs,
          stack := encodeScriptNum acc ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := encodeScriptNum (pack17 e) :: cPref :: altBase, controlStack := .loop 12 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_73, ip := 37, codeSep := cs,
          stack := encodeBool (cPref.size == 0) :: cPref ::
                   encodeScriptNum (mulCol17Pk (colsk alpha) (unpack17 acc) + pack17 e) ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := altBase, controlStack := .loop 12 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+27+(1+(1+(1+(1+(1+0))))))))))))))) (by decide)
      apply rt_smallInt 3 hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 22 (by decide)]; rfl)
      apply rt_pick hcfg hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 23 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
      apply rt_smallInt 3 hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 24 (by decide)]; rfl)
      apply rt_pick hcfg hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 25 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
      apply rt_smallInt 3 hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 26 (by decide)]; rfl)
      apply rt_pick hcfg hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 27 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
      apply rt_smallInt 3 hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 28 (by decide)]; rfl)
      apply rt_roll hcfg hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 29 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
      apply rt_push (.direct 1) _ hcfg hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 30 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn69_MUL_COL17_PK hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 31 (by decide)]; rfl) hlk29 decode_m2v2FnBody_69
        ⟨hcfg, rfl, rfl, rfl, alpha, x0, x1, x2, _, ha, hx0', hx1', hx2', by rw [haccEq], by rw [← huAccEq]⟩
      apply rt_fromAlt hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 32 (by decide)]; rfl)
      apply rt_add hcfg hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 33 (by decide)]; rfl) hfMul hfPk hfNext
      apply rt_fromAlt hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 34 (by decide)]; rfl)
      apply rt_size hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 35 (by decide)]; rfl)
      apply rt_not hcfg hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 36 (by decide)]; rfl) (fitsNum_small cPref.size (by omega))
      rw [sc_encodeNotInt_nat]
      exact runsTo_refl _
    have hAB := runsTo_trans hA hB
    cases m with
    | zero =>
      have hcE : cPref = ByteArray.empty := sc_ba_empty_of_size_zero hcPrefSz
      have hbeq : (cPref.size == 0) = true := by rw [hcPrefSz]; rfl
      rw [hbeq, hcE] at hAB
      refine rt_cast_cost (c1 := 39 + 42 + 1) (by decide) (runsTo_trans hAB ?_)
      exact runsTo_until_exit _ 12 ctrl (encodeBool true) _ rfl hact (by dsimp only; rw [m2v2FnOps_73_size]; omega) (by dsimp only; rw [fn73_c0 37 (by decide)]; rfl) rfl rfl (by decide)
    | succ m' =>
      have hbeq : (cPref.size == 0) = false := by rw [hcPrefSz]; simp [BEq.beq]
      rw [hbeq] at hAB
      have hsubExt : ∀ i < m' + 1, cPref.extract (24 * i) (24 * (i + 1)) = chunk.extract (24 * i) (24 * (i + 1)) := fun i hi => by
        have h := ba_extract_extract chunk 0 (24 * (m' + 1)) (24 * i) 24 (by omega) (by omega)
        rw [show 0 + 24 * i = 24 * i by omega, show 24 * i + 24 = 24 * (i + 1) by omega] at h; exact h
      have hcPrefCan : ∀ i < m' + 1, (decodeEF3_24 (cPref.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
        rw [hsubExt i hi]; exact hcan i (by omega)
      have hrec := ih cPref (mulCol17Pk (colsk alpha) (unpack17 acc) + pack17 e) (by omega) (by omega) hcPrefSz hcPrefCan hnextB
      have haccEq' : hornerRevAcc alpha cPref (m' + 1) (mulCol17Pk (colsk alpha) (unpack17 acc) + pack17 e) =
          hornerRevAcc alpha chunk (m' + 1 + 1) acc := by
        simp only [hornerRevAcc]
        have hgen : ∀ j ≤ m' + 1, ∀ a, hornerRevAcc alpha cPref j a = hornerRevAcc alpha chunk j a := by
          intro j hj
          induction j with
          | zero => intro _; rfl
          | succ jj ihj =>
            intro a; simp only [hornerRevAcc]; rw [hsubExt jj (by omega)]; exact ihj (by omega) _
        exact hgen (m' + 1) (Nat.le_refl _) _
      rw [haccEq'] at hrec
      refine rt_cast_cost (c1 := 39 + 42 + 1 + 82 * (m' + 1)) (by omega) (runsTo_trans (runsTo_trans hAB ?_) hrec)
      exact runsTo_until_continue _ 12 ctrl (encodeBool false) _ rfl hact (by dsimp only; rw [m2v2FnOps_73_size]; omega) (by dsimp only; rw [fn73_c0 37 (by decide)]; rfl) rfl rfl (by decide)

private theorem fn73_outer_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (alpha : EF3) (ha : alpha.canonical) (rest altOut : List ByteArray) :
    ∀ (nChunks : Nat) (blob : ByteArray) (acc : Int),
      1 ≤ nChunks → nChunks ≤ 100 → blob.size = 96 * nChunks →
      (∀ i < 4 * nChunks, (decodeEF3_24 (blob.extract (24 * i) (24 * (i + 1)))).canonical) →
      PackedBound (PNat + 3 * PNat * PNat) acc →
      RunsTo (343 * nChunks)
        { ops := m2v2FnOps_73, ip := 5, codeSep := cs,
          stack := encodeScriptNum acc ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := blob :: altOut, controlStack := .loop 4 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_73, ip := 45, codeSep := cs,
          stack := encodeScriptNum (hornerRevAcc alpha blob (4 * nChunks) acc) ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := ByteArray.empty :: altOut, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 4 false :: ctrl) = true := by simp [executionIsActive, hact]
  intro nChunks
  induction nChunks with
  | zero => intro _ _ hn; omega
  | succ m ih =>
    intro blob acc _ hnLe hsz hcan hacc
    let bPref := blob.extract 0 (96 * m)
    let chunk := blob.extract (96 * m) (96 * (m + 1))
    have hbPrefSz : bPref.size = 96 * m := by rw [ba_size_extract _ 0 _ (by omega)]; omega
    have hchunkSz : chunk.size = 96 := by rw [ba_size_extract _ _ _ (by omega)]; omega
    have hsubEq : Int.ofNat blob.size - Int.ofNat 96 = Int.ofNat (96 * m) := by
      rw [hsz]; simp only [Int.ofNat_eq_natCast]; omega
    have hPre : RunsTo 8
        { ops := m2v2FnOps_73, ip := 5, codeSep := cs,
          stack := encodeScriptNum acc ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := blob :: altOut, controlStack := .loop 4 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_73, ip := 13, codeSep := cs,
          stack := chunk :: encodeScriptNum acc ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := bPref :: altOut, controlStack := .loop 12 false :: .loop 4 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+1))))))) (by decide)
      apply rt_fromAlt hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 5 (by decide)]; rfl)
      apply rt_size hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 6 (by decide)]; rfl)
      apply rt_push (.direct 1) _ hcfg hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 7 (by decide)]; rfl) (by decide) (by decide); rw [sc_enc_96]
      apply rt_sub hcfg hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 8 (by decide)]; rfl) (fitsNum_small blob.size (by omega)) (fitsNum_small 96 (by decide)) (by rw [hsubEq]; exact fitsNum_small (96 * m) (by omega))
      rw [hsubEq]
      apply rt_split hcfg hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 9 (by decide)]; rfl) (fitsNum_small (96 * m) (by omega)) (by omega)
      rw [hsz]
      apply rt_swap hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 10 (by decide)]; rfl)
      apply rt_toAlt hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 11 (by decide)]; rfl)
      exact runsTo_begin _ rfl hactL (by dsimp only; rw [m2v2FnOps_73_size]; omega) (by dsimp only; rw [fn73_c0 12 (by decide)]; rfl)
    have hchExt : ∀ i < 4, chunk.extract (24 * i) (24 * (i + 1)) = blob.extract (24 * (4 * m + i)) (24 * (4 * m + i + 1)) := fun i hi => by
      have h := ba_extract_extract blob (96 * m) (96 * (m + 1)) (24 * i) 24 (by omega) (by omega)
      rw [show 96 * m + 24 * i = 24 * (4 * m + i) by omega,
          show 24 * i + 24 = 24 * (i + 1) by omega,
          show 24 * (4 * m + i) + 24 = 24 * (4 * m + i + 1) by omega] at h; exact h
    have hchCan : ∀ i < 4, (decodeEF3_24 (chunk.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
      rw [hchExt i hi]; exact hcan (4 * m + i) (by omega)
    have hIn := fn73_inner_loop tx idx cfg hcfg fn htbl cs (.loop 4 false :: ctrl) hactL alpha ha rest (bPref :: altOut)
      4 chunk acc (by decide) (by decide) (by omega) hchCan hacc
    let acc' := hornerRevAcc alpha chunk 4 acc
    have hacc'B : PackedBound (PNat + 3 * PNat * PNat) acc' :=
      (hornerRevAcc_props alpha ha chunk 4 acc (by omega) hchCan hacc).1
    have hTail : RunsTo 6
        { ops := m2v2FnOps_73, ip := 38, codeSep := cs,
          stack := ByteArray.empty :: encodeScriptNum acc' ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := bPref :: altOut, controlStack := .loop 4 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_73, ip := 44, codeSep := cs,
          stack := encodeBool (bPref.size == 0) :: encodeScriptNum acc' ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := bPref :: altOut, controlStack := .loop 4 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+0)))))) (by decide)
      apply rt_drop hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 38 (by decide)]; rfl)
      apply rt_fromAlt hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 39 (by decide)]; rfl)
      apply rt_size hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c1 40 (by decide) (by decide)]; rfl)
      apply rt_not hcfg hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c1 41 (by decide) (by decide)]; rfl) (fitsNum_small bPref.size (by omega))
      rw [sc_encodeNotInt_nat]
      apply rt_swap hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c1 42 (by decide) (by decide)]; rfl)
      apply rt_toAlt hactL (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c1 43 (by decide) (by decide)]; rfl)
      exact runsTo_refl _
    have hStep := runsTo_trans (runsTo_trans hPre hIn) hTail
    have hAcc4 : hornerRevAcc alpha blob (4 * (m + 1)) acc = hornerRevAcc alpha blob (4 * m) acc' := by
      rw [show 4 * (m + 1) = 4 * m + 4 by omega]
      simp only [hornerRevAcc, acc']
      rw [hchExt 3 (by decide), hchExt 2 (by decide), hchExt 1 (by decide), hchExt 0 (by decide)]
      simp only [Nat.add_zero]
    cases m with
    | zero =>
      have hbE : bPref = ByteArray.empty := sc_ba_empty_of_size_zero hbPrefSz
      have hbeq : (bPref.size == 0) = true := by rw [hbPrefSz]; rfl
      rw [hbeq, hbE] at hStep
      rw [hAcc4]; simp only [Nat.mul_zero, hornerRevAcc]
      refine rt_cast_cost (c1 := 8 + 82 * 4 + 6 + 1) (by decide) (runsTo_trans hStep ?_)
      exact runsTo_until_exit _ 4 ctrl (encodeBool true) _ rfl hact (by dsimp only; rw [m2v2FnOps_73_size]; omega) (by dsimp only; rw [fn73_c1 44 (by decide) (by decide)]; rfl) rfl rfl (by decide)
    | succ m' =>
      have hbeq : (bPref.size == 0) = false := by rw [hbPrefSz]; simp [BEq.beq]
      rw [hbeq] at hStep
      have hbExt : ∀ i < 4 * (m' + 1), bPref.extract (24 * i) (24 * (i + 1)) = blob.extract (24 * i) (24 * (i + 1)) := fun i hi => by
        have h := ba_extract_extract blob 0 (96 * (m' + 1)) (24 * i) 24 (by omega) (by omega)
        rw [show 0 + 24 * i = 24 * i by omega, show 24 * i + 24 = 24 * (i + 1) by omega] at h; exact h
      have hbCan : ∀ i < 4 * (m' + 1), (decodeEF3_24 (bPref.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
        rw [hbExt i hi]; exact hcan i (by omega)
      have hrec := ih bPref acc' (by omega) (by omega) hbPrefSz hbCan hacc'B
      have hPrefEq : hornerRevAcc alpha bPref (4 * (m' + 1)) acc' = hornerRevAcc alpha blob (4 * (m' + 1)) acc' := by
        have hgen : ∀ j ≤ 4 * (m' + 1), ∀ a, hornerRevAcc alpha bPref j a = hornerRevAcc alpha blob j a := by
          intro j hj; induction j with
          | zero => intro _; rfl
          | succ jj ihj => intro a; simp only [hornerRevAcc]; rw [hbExt jj (by omega)]; exact ihj (by omega) _
        exact hgen (4 * (m' + 1)) (Nat.le_refl _) _
      rw [hPrefEq, ← hAcc4] at hrec
      refine rt_cast_cost (c1 := 8 + 82 * 4 + 6 + 1 + 343 * (m' + 1)) (by omega) (runsTo_trans (runsTo_trans hStep ?_) hrec)
      exact runsTo_until_continue _ 4 ctrl (encodeBool false) _ rfl hact (by dsimp only; rw [m2v2FnOps_73_size]; omega) (by dsimp only; rw [fn73_c1 44 (by decide) (by decide)]; rfl) rfl rfl (by decide)

/-- **Certified `m2v2FnBody_73` (`BATCH_EVAL_24`, `0x20`, `55 ops`):**
    evaluates `encodeEF3_24 (hornerEF3 alpha (decodeEF3List blob (4 * nChunks)))`
    at exact cost `59 + 343 * nChunks` for any `1 ≤ nChunks ≤ 100`. -/
theorem cert_m2v2_fn73_BATCH_EVAL_24 :
    FnSpec m2v2FnOps_73 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (alpha : EF3) (nChunks : Nat) (blob : ByteArray) (rest : List ByteArray),
        alpha.canonical ∧ 1 ≤ nChunks ∧ nChunks ≤ 100 ∧ blob.size = 96 * nChunks ∧
        (∀ i < 4 * nChunks, (decodeEF3_24 (blob.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        cost = 59 + 343 * nChunks ∧
        sin = encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
              encodeScriptNum (colsk alpha).1 :: blob :: rest ∧
        sout = encodeEF3_24 (hornerEF3 alpha (decodeEF3List blob (4 * nChunks))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, alpha, nChunks, blob, rest, ha, hn1, hn100, hsz, hcan, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hlk1 := m2v2_lk_small htbl 1 0x01 m2v2FnBody_47 (mv3_enc_small 1 (by decide) (by decide)) m2v2FnLookup_47
  have hlk5 := m2v2_lk_small htbl 5 0x05 m2v2FnBody_51 (mv3_enc_small 5 (by decide) (by decide)) m2v2FnLookup_51
  have hPre : RunsTo 5
      { ops := m2v2FnOps_73, ip := 0, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: blob :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_73, ip := 5, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: rest,
        altStack := blob :: altOut, controlStack := .loop 4 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+1)))) (by decide)
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 0 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 1 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_toAlt hact (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 2 (by decide)]; rfl)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c0 3 (by decide)]; rfl) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
    exact runsTo_begin _ rfl hact (by dsimp only; rw [m2v2FnOps_73_size]; omega) (by dsimp only; rw [fn73_c0 4 (by decide)]; rfl)
  have hL := fn73_outer_loop tx idx cfg hcfg fnOut htbl cs ctrl hact alpha ha rest altOut
    nChunks blob 0 hn1 hn100 hsz hcan (sc_packedBound_zero _ (by decide))
  have ⟨hresB, hresUnp⟩ := hornerRevAcc_props alpha ha blob (4 * nChunks) 0 (by omega) hcan (sc_packedBound_zero _ (by decide))
  rw [sc_unpack17_zero, ← hornerEF3_eq_foldr] at hresUnp
  rcases hresB with ⟨r0, r1, r2, hr0, hr1, hr2, hresEq⟩
  have hB128 : PNat + 3 * PNat * PNat < 128 * 256 ^ 16 := by decide
  have hr0' : r0 < 128 * 256 ^ 16 := by omega
  have hr1' : r1 < 128 * 256 ^ 16 := by omega
  have hr2' : r2 < 128 * 256 ^ 16 := by omega
  have hhornerEq : ⟨Int.ofNat r0 % P, Int.ofNat r1 % P, Int.ofNat r2 % P⟩ = hornerEF3 alpha (decodeEF3List blob (4 * nChunks)) := by
    rw [← hresUnp, hresEq, unpack17_of_packed (by omega) (by omega) (by omega)]
  have hhornerC : (hornerEF3 alpha (decodeEF3List blob (4 * nChunks))).canonical := by
    rw [← hhornerEq]; unfold EF3.canonical FpCanon
    exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have hEpi : RunsTo 54
      { ops := m2v2FnOps_73, ip := 45, codeSep := cs,
        stack := encodeScriptNum (hornerRevAcc alpha blob (4 * nChunks) 0) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
        altStack := ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_73, ip := 55, codeSep := cs,
        stack := encodeEF3_24 (hornerEF3 alpha (decodeEF3List blob (4 * nChunks))) :: rest,
        altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+23+(1+(1+21+0)))))))))) (by decide)
    apply rt_fromAlt hact (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c1 45 (by decide) (by decide)]; rfl)
    apply rt_drop hact (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c1 46 (by decide) (by decide)]; rfl)
    apply rt_toAlt hact (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c1 47 (by decide) (by decide)]; rfl)
    apply rt_2drop hact (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c1 48 (by decide) (by decide)]; rfl)
    apply rt_drop hact (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c1 49 (by decide) (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c1 50 (by decide) (by decide)]; rfl)
    apply rt_smallInt 1 hact (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c1 51 (by decide) (by decide)]; rfl)
    apply rt_invoke cert_m2v2_fn47_CANON17 hact (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c1 52 (by decide) (by decide)]; rfl) hlk1 decode_m2v2FnBody_47
      ⟨hcfg, rfl, rfl, rfl, r0, r1, r2, rest, hr0', hr1', hr2', by rw [hresEq], by rw [hhornerEq]⟩
    apply rt_smallInt 5 hact (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c1 53 (by decide) (by decide)]; rfl)
    apply rt_invoke cert_m2v2_fn51_PK_EF17 hact (by rw [m2v2FnOps_73_size]; omega) (by rw [fn73_c1 54 (by decide) (by decide)]; rfl) hlk5 decode_m2v2FnBody_51
      ⟨hcfg, rfl, rfl, rfl, hornerEF3 alpha (decodeEF3List blob (4 * nChunks)), rest, hhornerC, rfl, rfl⟩
    exact runsTo_refl _
  rw [m2v2FnOps_73_size]
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hL) hEpi)

/-! ## Section 3: `m2v2FnBody_72` (`SC_DEG2`, `0x1f`, `118 ops`) -/

/-- Single degree-2 sumcheck round witness (`48 B` = `[p0, p2]`, optional `8 B` PoW nonce, squeeze count `sqzK`). -/
structure M2V2ScDeg2Witness where
  msg48 : ByteArray
  nonce8 : ByteArray
  sqzK : Nat

/-- Single degree-2 sumcheck round algebraic transition:
    `p1 = claim - (2*p0 + p2)` and `claim' = p0 + r * (p1 + r * p2)`. -/
def m2v2ScDeg2RoundEval (claim p0 p2 r : EF3) : EF3 :=
  let p1 := EF3.sub claim (EF3.add (EF3.add p0 p0) p2)
  EF3.add p0 (EF3.mul r (EF3.add p1 (EF3.mul r p2)))

/-- Single round validity & state transition for `SC_DEG2` (with PoW target `powLimit`: `0` disables PoW). -/
def m2v2ScDeg2Step (powLimit : Int) (st : ByteArray) (claim : EF3) (chals : ByteArray)
    (w : M2V2ScDeg2Witness) : Prop × (ByteArray × EF3 × ByteArray) :=
  let stObs := obsSpec st w.msg48
  let stAfterPow := if powLimit = 0 then stObs else chkPowNext stObs w.nonce8
  let (stNext, r) := sqzEfIter w.sqzK stAfterPow
  let p0 := decodeEF3_24 (w.msg48.extract 0 24)
  let p2 := decodeEF3_24 (w.msg48.extract 24 48)
  let claimNext := m2v2ScDeg2RoundEval claim p0 p2 r
  let chalsNext := chals ++ encodeEF3_24 r
  let valid :=
    w.msg48.size = 48 ∧ p0.canonical ∧ p2.canonical ∧
    (powLimit ≠ 0 → w.nonce8.size = 8 ∧ chkPowValid stObs w.nonce8 powLimit) ∧
    SqzAcceptsAt w.sqzK stAfterPow ∧
    chalsNext.size ≤ 10000
  (valid, (stNext, claimNext, chalsNext))

/-- Serialized proof stream consumed by `SC_DEG2` (`48 B` or `56 B` per round depending on `powLimit`). -/
def m2v2ScDeg2Stream (powLimit : Int) : List M2V2ScDeg2Witness → ByteArray
  | [] => ByteArray.empty
  | w :: ws => (if powLimit = 0 then w.msg48 else w.msg48 ++ w.nonce8) ++ m2v2ScDeg2Stream powLimit ws

/-- Multi-round `SC_DEG2` validity, final state `(st', claim', chals')`, and total VM cost. -/
def m2v2ScDeg2Spec (powLimit : Int) : List M2V2ScDeg2Witness → ByteArray → EF3 → ByteArray →
    Prop × (ByteArray × EF3 × ByteArray) × Nat
  | [], st, claim, chals => (True, (st, claim, chals), 0)
  | w :: ws, st, claim, chals =>
    let (ok1, (st1, cl1, ch1)) := m2v2ScDeg2Step powLimit st claim chals w
    let (okRest, res, cRest) := m2v2ScDeg2Spec powLimit ws st1 cl1 ch1
    let powCost := if powLimit = 0 then 0 else 16
    let roundCost := 299 + powCost + 39 * (w.sqzK + 1)
    (ok1 ∧ okRest, res, roundCost + cRest)

private theorem fn72_c0 (i : Nat) (hi : i < 40) :
    m2v2FnOps_72[i]'(by rw [m2v2FnOps_72_size]; omega) = m2v2Fn_72__c0[i]'(by rw [m2v2Fn_72__sz_c0]; omega) := by
  simp only [m2v2FnOps_72, m2v2Fn_72__t0_0]
  rw [Array.getElem_append_left (by simp only [Array.size_append, m2v2Fn_72__sz_c0, m2v2Fn_72__sz_c1]; omega)]
  rw [Array.getElem_append_left (by rw [m2v2Fn_72__sz_c0]; omega)]

private theorem fn72_c1 (i : Nat) (hi1 : 40 ≤ i) (hi2 : i < 80) :
    m2v2FnOps_72[i]'(by rw [m2v2FnOps_72_size]; omega) = m2v2Fn_72__c1[i - 40]'(by rw [m2v2Fn_72__sz_c1]; omega) := by
  simp only [m2v2FnOps_72, m2v2Fn_72__t0_0]
  rw [Array.getElem_append_left (by simp only [Array.size_append, m2v2Fn_72__sz_c0, m2v2Fn_72__sz_c1]; omega)]
  rw [Array.getElem_append_right (by rw [m2v2Fn_72__sz_c0]; omega)]; simp only [m2v2Fn_72__sz_c0]

private theorem fn72_c2 (i : Nat) (hi1 : 80 ≤ i) (hi2 : i < 118) :
    m2v2FnOps_72[i]'(by rw [m2v2FnOps_72_size]; omega) = m2v2Fn_72__c2[i - 80]'(by rw [m2v2Fn_72__sz_c2]; omega) := by
  simp only [m2v2FnOps_72, m2v2Fn_72__t0_0]
  rw [Array.getElem_append_right (by simp only [Array.size_append, m2v2Fn_72__sz_c0, m2v2Fn_72__sz_c1]; omega)]
  simp only [Array.size_append, m2v2Fn_72__sz_c0, m2v2Fn_72__sz_c1]

private theorem fn72_pow_skip :
    ∀ k (hk : k < 9), isNonControlOp (m2v2FnOps_72[20 + k]'(by rw [m2v2FnOps_72_size]; omega)) = true := by
  have h : ∀ j : Fin 9, isNonControlOp (m2v2Fn_72__c0[20 + j.val]'(by have := j.isLt; rw [m2v2Fn_72__sz_c0]; omega)) = true := by decide
  intro k hk; rw [fn72_c0 (20 + k) (by omega)]; exact h ⟨k, hk⟩

private theorem scDeg2_p1_algebra (claim p0 p2 : EF3) (hc : claim.canonical) (h0 : p0.canonical) (h2 : p2.canonical) :
    let t := pack17 claim - (pack17 p0 + pack17 p0) - pack17 p2 + 3 * P_PACKED
    FitsNum (pack17 p0 + pack17 p0) ∧
    FitsNum (pack17 claim - (pack17 p0 + pack17 p0)) ∧
    FitsNum (pack17 claim - (pack17 p0 + pack17 p0) - pack17 p2) ∧
    FitsNum (3 * P_PACKED) ∧
    FitsNum t ∧
    PackedBound (4 * PNat) t ∧
    unpack17 t = EF3.sub claim (EF3.add (EF3.add p0 p0) p2) := by
  have hc0 := fpCanon_toNat_lt hc.1; have hc1 := fpCanon_toNat_lt hc.2.1; have hc2 := fpCanon_toNat_lt hc.2.2
  have h00 := fpCanon_toNat_lt h0.1; have h01 := fpCanon_toNat_lt h0.2.1; have h02 := fpCanon_toNat_lt h0.2.2
  have h20 := fpCanon_toNat_lt h2.1; have h21 := fpCanon_toNat_lt h2.2.1; have h22 := fpCanon_toNat_lt h2.2.2
  let u0 := claim.c0.toNat + 3 * PNat - 2 * p0.c0.toNat - p2.c0.toNat
  let u1 := claim.c1.toNat + 3 * PNat - 2 * p0.c1.toNat - p2.c1.toNat
  let u2 := claim.c2.toNat + 3 * PNat - 2 * p0.c2.toNat - p2.c2.toNat
  have hu0 : u0 < 4 * PNat := by dsimp only [u0]; omega
  have hu1 : u1 < 4 * PNat := by dsimp only [u1]; omega
  have hu2 : u2 < 4 * PNat := by dsimp only [u2]; omega
  have h3P : 3 * P_PACKED = Int.ofNat (3 * PNat + 256 ^ 17 * (3 * PNat + 256 ^ 17 * (3 * PNat))) := by
    unfold P_PACKED PNat P pGoldilocks B136 B272; decide
  have htEq : pack17 claim - (pack17 p0 + pack17 p0) - pack17 p2 + 3 * P_PACKED =
      Int.ofNat (u0 + 256 ^ 17 * (u1 + 256 ^ 17 * u2)) := by
    rw [sc_pack17_eq_nat claim hc, sc_pack17_eq_nat p0 h0, sc_pack17_eq_nat p2 h2, h3P]
    have hnat : ∀ (B : Nat),
        (u0 + B * (u1 + B * u2)) + ((p0.c0.toNat + B * (p0.c1.toNat + B * p0.c2.toNat)) +
          (p0.c0.toNat + B * (p0.c1.toNat + B * p0.c2.toNat))) +
        (p2.c0.toNat + B * (p2.c1.toNat + B * p2.c2.toNat)) =
        (claim.c0.toNat + B * (claim.c1.toNat + B * claim.c2.toNat)) +
        (3 * PNat + B * (3 * PNat + B * (3 * PNat))) := fun B => by
      dsimp only [u0, u1, u2]
      have ha : claim.c0.toNat + 3 * PNat - 2 * p0.c0.toNat - p2.c0.toNat + (p0.c0.toNat + p0.c0.toNat) + p2.c0.toNat =
                claim.c0.toNat + 3 * PNat := by omega
      have hb : claim.c1.toNat + 3 * PNat - 2 * p0.c1.toNat - p2.c1.toNat + (p0.c1.toNat + p0.c1.toNat) + p2.c1.toNat =
                claim.c1.toNat + 3 * PNat := by omega
      have hc' : claim.c2.toNat + 3 * PNat - 2 * p0.c2.toNat - p2.c2.toNat + (p0.c2.toNat + p0.c2.toNat) + p2.c2.toNat =
                claim.c2.toNat + 3 * PNat := by omega
      simp only [Nat.mul_add]
      have h1B := congrArg (fun z => B * z) hb; simp only [Nat.mul_add] at h1B
      have h2B := congrArg (fun z => B * (B * z)) hc'; simp only [Nat.mul_add] at h2B; omega
    have hcast := congrArg Int.ofNat (hnat (256 ^ 17))
    simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hcast ⊢
    omega
  have hpb : PackedBound (4 * PNat) (pack17 claim - (pack17 p0 + pack17 p0) - pack17 p2 + 3 * P_PACKED) :=
    ⟨u0, u1, u2, hu0, hu1, hu2, htEq⟩
  have hpb2p0 := sc_packedBound_add (pack17_packedBound p0 h0) (pack17_packedBound p0 h0)
  have hFits2p0 := packedBound_fitsNum (M := PNat + PNat) (by decide) hpb2p0
  have hna2p0 := sc_packed_natAbs_lt (by decide) hpb2p0
  have hnaC := sc_packed_natAbs_lt (by decide) (pack17_packedBound claim hc)
  have hnaP2 := sc_packed_natAbs_lt (by decide) (pack17_packedBound p2 h2)
  have hpow50 : 256 ^ 50 + 256 ^ 50 < 256 ^ 51 := by decide
  have hnaSub1 : (pack17 claim - (pack17 p0 + pack17 p0)).natAbs < 256 ^ 51 := by
    have := Int.natAbs_sub_le (pack17 claim) (pack17 p0 + pack17 p0); omega
  have hFitsSub1 := fitsNum_of_natAbs_lt _ 51 (by decide) hnaSub1
  have hFitsSub2 := sc_fitsNum_sub_of_natAbs hnaSub1 (by omega : (pack17 p2).natAbs < 256 ^ 51)
  have hFits3P : FitsNum (3 * P_PACKED) :=
    packedBound_fitsNum (M := 3 * PNat + 1) (by decide) ⟨3 * PNat, 3 * PNat, 3 * PNat, by omega, by omega, by omega, h3P⟩
  have hFitsT := packedBound_fitsNum (M := 4 * PNat) (by decide) hpb
  have hunp : unpack17 (pack17 claim - (pack17 p0 + pack17 p0) - pack17 p2 + 3 * P_PACKED) =
      EF3.sub claim (EF3.add (EF3.add p0 p0) p2) := by
    have h4Plt : 4 * PNat < 256 ^ 17 := by decide
    rw [htEq, unpack17_of_packed (by omega) (by omega) (by omega)]
    unfold EF3.sub EF3.add fSub fAdd
    have hSub : ∀ (c x y : Int) (hc' : FpCanon c) (hx' : FpCanon x) (hy' : FpCanon y),
        Int.ofNat (c.toNat + 3 * PNat - 2 * x.toNat - y.toNat) % P = (c - ((x + x) % P + y) % P + P) % P := by
      intro c x y hc' hx' hy'
      have hcn := fpCanon_toNat_lt hc'; have hxn := fpCanon_toNat_lt hx'; have hyn := fpCanon_toNat_lt hy'
      have h1 : c.toNat + 3 * PNat - 2 * x.toNat - y.toNat + 2 * x.toNat + y.toNat = c.toNat + 3 * PNat := by omega
      have h2 := congrArg Int.ofNat h1
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at h2
      rw [Int.toNat_of_nonneg hc'.1, Int.toNat_of_nonneg hx'.1, Int.toNat_of_nonneg hy'.1,
          show (PNat : Int) = P from rfl] at h2
      have h3 : Int.ofNat (c.toNat + 3 * PNat - 2 * x.toNat - y.toNat) = c - 2 * x - y + 3 * P := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [h3, Int.add_emod _ (3 * P), show (3 * P) % P = 0 by unfold P pGoldilocks; decide, Int.add_zero, Int.emod_emod]
      rw [Int.add_emod_right, Int.sub_emod c (((x + x) % P + y) % P), Int.emod_emod, ← Int.sub_emod,
          Int.sub_emod c ((x + x) % P + y), Int.add_emod ((x + x) % P) y, Int.emod_emod, ← Int.add_emod, ← Int.sub_emod]
      congr 1; omega
    congr 1
    · exact hSub claim.c0 p0.c0 p2.c0 hc.1 h0.1 h2.1
    · exact hSub claim.c1 p0.c1 p2.c1 hc.2.1 h0.2.1 h2.2.1
    · exact hSub claim.c2 p0.c2 p2.c2 hc.2.2 h0.2.2 h2.2.2
  exact ⟨hFits2p0, hFitsSub1, hFitsSub2, hFits3P, hFitsT, hpb, hunp⟩

set_option maxRecDepth 2000 in
private theorem fn72_round (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (powLimit : Int) (n : Nat) (st tailMsg chals : ByteArray) (claim : EF3) (w : M2V2ScDeg2Witness) (rest altOut : List ByteArray)
    (hpowFits : FitsNum powLimit) (hn1 : 1 ≤ n) (hnLe : n ≤ 64) (hstSz : st.size ≤ 64) (hclaim : claim.canonical)
    (hvalid : (m2v2ScDeg2Step powLimit st claim chals w).1) :
    let (_, (stNext, claimNext, chalsNext)) := m2v2ScDeg2Step powLimit st claim chals w
    let powCost := if powLimit = 0 then 0 else 16
    let msgHead := if powLimit = 0 then w.msg48 else w.msg48 ++ w.nonce8
    RunsTo (298 + powCost + 39 * (w.sqzK + 1))
      { ops := m2v2FnOps_72, ip := 5, codeSep := cs,
        stack := encodeScriptNum (pack17 claim) :: st :: (msgHead ++ tailMsg) ::
                 encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
        altStack := chals :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_72, ip := 108, codeSep := cs,
        stack := encodeBool (n - 1 == 0) :: encodeScriptNum (pack17 claimNext) :: stNext :: tailMsg ::
                 encodeScriptNum (Int.ofNat (n - 1)) :: encodeScriptNum powLimit :: rest,
        altStack := chalsNext :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  rcases hvalid with ⟨hmsgSz, hp0C, hp2C, hpowOk, hsqzAcc, hchSz⟩
  have hlk0 := m2v2_lk_0 htbl
  have hlk1 := m2v2_lk_small htbl 1 0x01 m2v2FnBody_47 (mv3_enc_small 1 (by decide) (by decide)) m2v2FnLookup_47
  have hlk4 := m2v2_lk_small htbl 4 0x04 m2v2FnBody_50 (mv3_enc_small 4 (by decide) (by decide)) m2v2FnLookup_50
  have hlk17 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_62
  have hlk18 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_63
  have hlk19 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_65
  let msgHead := if powLimit = 0 then w.msg48 else w.msg48 ++ w.nonce8
  let postSplitTail := if powLimit = 0 then tailMsg else w.nonce8 ++ tailMsg
  let stObs := obsSpec st w.msg48
  let stAfterPow := if powLimit = 0 then stObs else chkPowNext stObs w.nonce8
  have hstObsSz : stObs.size = 32 := sha256_size _
  have hsplit48 : (msgHead ++ tailMsg).extract 0 48 = w.msg48 ∧
      (msgHead ++ tailMsg).extract 48 (msgHead ++ tailMsg).size = postSplitTail := by
    by_cases hp : powLimit = 0
    · simp only [msgHead, postSplitTail, hp, ↓reduceIte]
      have h1 : (w.msg48 ++ tailMsg).extract 0 48 = w.msg48 := by
        rw [← hmsgSz]; exact sc_ba_extract_append_left w.msg48 tailMsg
      have h2 : (w.msg48 ++ tailMsg).extract 48 (w.msg48 ++ tailMsg).size = tailMsg := by
        rw [← hmsgSz]; exact sc_ba_extract_append_right w.msg48 tailMsg
      exact ⟨h1, h2⟩
    · simp only [msgHead, postSplitTail, hp, ↓reduceIte]
      have hassoc : (w.msg48 ++ w.nonce8) ++ tailMsg = w.msg48 ++ (w.nonce8 ++ tailMsg) := by
        apply ba_ext; simp only [ba_data_append, Array.append_assoc]
      rw [hassoc]
      exact ⟨by rw [← hmsgSz]; exact sc_ba_extract_append_left w.msg48 _,
             by rw [← hmsgSz]; exact sc_ba_extract_append_right w.msg48 _⟩
  have hmsg48Le : 48 ≤ (msgHead ++ tailMsg).size := by
    by_cases hp : powLimit = 0
    · simp only [msgHead, hp, ↓reduceIte]; rw [sc_ba_size_append, hmsgSz]; omega
    · simp only [msgHead, hp, ↓reduceIte]; rw [sc_ba_size_append, sc_ba_size_append, hmsgSz]; omega
  -- Chunk A (ip 5..17, cost 12): split 48B, observe into transcript
  have hA : RunsTo 12
      { ops := m2v2FnOps_72, ip := 5, codeSep := cs,
        stack := encodeScriptNum (pack17 claim) :: st :: (msgHead ++ tailMsg) ::
                 encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
        altStack := chals :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_72, ip := 17, codeSep := cs,
        stack := stObs :: postSplitTail :: w.msg48 :: encodeScriptNum (pack17 claim) ::
                 encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
        altStack := chals :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))))) (by decide)
    apply rt_smallInt 2 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 5 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 6 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 7 (by decide)]; rfl) (by decide) (by decide); rw [sc_enc_48]
    apply rt_split hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 8 (by decide)]; rfl) (fitsNum_small 48 (by decide)) hmsg48Le
    rw [hsplit48.1, hsplit48.2]
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 9 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 10 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 11 (by decide)]; rfl) (by decide) (by decide)
    apply rt_cat hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 12 (by decide)]; rfl) (by change (st ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [sc_ba_size_append]; change st.size + 1 ≤ 10000; omega)
    apply rt_smallInt 2 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 13 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 14 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    apply rt_cat hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 15 (by decide)]; rfl) (by change ((st ++ ByteArray.mk #[0x00]) ++ w.msg48).size ≤ 10000; rw [sc_ba_size_append, sc_ba_size_append, hmsgSz]; change st.size + 1 + 48 ≤ 10000; omega)
    apply rt_sha256 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 16 (by decide)]; rfl)
    exact runsTo_refl _
  -- Chunk B (ip 17..30, cost 13 + powCost): optional PoW check
  have hB : RunsTo (13 + if powLimit = 0 then 0 else 16)
      { ops := m2v2FnOps_72, ip := 17, codeSep := cs,
        stack := stObs :: postSplitTail :: w.msg48 :: encodeScriptNum (pack17 claim) ::
                 encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
        altStack := chals :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_72, ip := 30, codeSep := cs,
        stack := stAfterPow :: tailMsg :: w.msg48 :: encodeScriptNum (pack17 claim) ::
                 encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
        altStack := chals :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hPick : RunsTo 2
        { ops := m2v2FnOps_72, ip := 17, codeSep := cs,
          stack := stObs :: postSplitTail :: w.msg48 :: encodeScriptNum (pack17 claim) ::
                   encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
          altStack := chals :: altOut, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_72, ip := 19, codeSep := cs,
          stack := encodeScriptNum powLimit :: stObs :: postSplitTail :: w.msg48 :: encodeScriptNum (pack17 claim) ::
                   encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
          altStack := chals :: altOut, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1+(1+0)) (by decide)
      apply rt_smallInt 5 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 17 (by decide)]; rfl)
      apply rt_pick hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 18 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
      exact runsTo_refl _
    by_cases hp : powLimit = 0
    · simp only [hp, ↓reduceIte, Nat.add_zero] at hPick ⊢
      have htb : toBool (encodeScriptNum 0) = false := by decide
      have hIf := runsTo_if_enter
        { ops := m2v2FnOps_72, ip := 19, codeSep := cs,
          stack := encodeScriptNum 0 :: stObs :: tailMsg :: w.msg48 :: encodeScriptNum (pack17 claim) ::
                   encodeScriptNum (Int.ofNat n) :: encodeScriptNum 0 :: rest,
          altStack := chals :: altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeScriptNum 0) _ rfl hact (by dsimp only; rw [m2v2FnOps_72_size]; omega) (by dsimp only; rw [fn72_c0 19 (by decide)]; rfl) rfl
      rw [htb] at hIf; dsimp only at hIf; rw [show 19 + 1 = 20 by decide] at hIf
      have hSkip := runsTo_skip_inactive
        { ops := m2v2FnOps_72, ip := 20, codeSep := cs,
          stack := stObs :: tailMsg :: w.msg48 :: encodeScriptNum (pack17 claim) ::
                   encodeScriptNum (Int.ofNat n) :: encodeScriptNum 0 :: rest,
          altStack := chals :: altOut, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        9 rfl (by simp [executionIsActive]) (by dsimp only; rw [m2v2FnOps_72_size]; omega) fn72_pow_skip
      dsimp only at hSkip; rw [show 20 + 9 = 29 by decide] at hSkip
      have hEnd := runsTo_endif
        { ops := m2v2FnOps_72, ip := 29, codeSep := cs,
          stack := stObs :: tailMsg :: w.msg48 :: encodeScriptNum (pack17 claim) ::
                   encodeScriptNum (Int.ofNat n) :: encodeScriptNum 0 :: rest,
          altStack := chals :: altOut, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false ctrl rfl (by dsimp only; rw [m2v2FnOps_72_size]; omega) (by dsimp only; rw [fn72_c0 29 (by decide)]; rfl) rfl
      dsimp only at hEnd; rw [show 29 + 1 = 30 by decide] at hEnd
      have hpostEq : postSplitTail = tailMsg := by simp [postSplitTail, hp]
      have hstEq : stAfterPow = stObs := by simp [stAfterPow, hp]
      rw [hpostEq] at hPick ⊢; rw [hstEq]
      exact rt_cast_cost (c1 := 2 + 1 + 9 + 1) (by decide) (runsTo_trans (runsTo_trans (runsTo_trans hPick hIf) hSkip) hEnd)
    · have ⟨hnonceSz, hpowV⟩ := hpowOk hp
      have htb : toBool (encodeScriptNum powLimit) = true :=
        (toBool_encode_iff powLimit).mpr hp
      have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      have hpostEq : postSplitTail = w.nonce8 ++ tailMsg := by simp [postSplitTail, hp]
      have hstEq : stAfterPow = chkPowNext stObs w.nonce8 := by simp [stAfterPow, hp]
      rw [hpostEq] at hPick ⊢
      have hIf := runsTo_if_enter
        { ops := m2v2FnOps_72, ip := 19, codeSep := cs,
          stack := encodeScriptNum powLimit :: stObs :: (w.nonce8 ++ tailMsg) :: w.msg48 :: encodeScriptNum (pack17 claim) ::
                   encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
          altStack := chals :: altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeScriptNum powLimit) _ rfl hact (by dsimp only; rw [m2v2FnOps_72_size]; omega) (by dsimp only; rw [fn72_c0 19 (by decide)]; rfl) rfl
      rw [htb] at hIf; dsimp only at hIf; rw [show 19 + 1 = 20 by decide] at hIf
      have hBody : RunsTo 25
          { ops := m2v2FnOps_72, ip := 20, codeSep := cs,
            stack := stObs :: (w.nonce8 ++ tailMsg) :: w.msg48 :: encodeScriptNum (pack17 claim) ::
                     encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
            altStack := chals :: altOut, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_72, ip := 29, codeSep := cs,
            stack := stAfterPow :: tailMsg :: w.msg48 :: encodeScriptNum (pack17 claim) ::
                     encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
            altStack := chals :: altOut, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+16+0))))))))) (by decide)
        apply rt_swap hactT (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 20 (by decide)]; rfl)
        apply rt_smallInt 8 hactT (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 21 (by decide)]; rfl)
        apply rt_split hcfg hactT (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 22 (by decide)]; rfl) (fitsNum_small 8 (by decide)) (by rw [sc_ba_size_append, hnonceSz]; omega)
        rw [show (w.nonce8 ++ tailMsg).extract 0 8 = w.nonce8 by rw [← hnonceSz]; exact sc_ba_extract_append_left w.nonce8 tailMsg,
            show (w.nonce8 ++ tailMsg).extract 8 (w.nonce8 ++ tailMsg).size = tailMsg by rw [← hnonceSz]; exact sc_ba_extract_append_right w.nonce8 tailMsg]
        apply rt_rot hactT (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 23 (by decide)]; rfl)
        apply rt_rot hactT (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 24 (by decide)]; rfl)
        apply rt_smallInt 6 hactT (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 25 (by decide)]; rfl)
        apply rt_pick hcfg hactT (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 26 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
        apply rt_push (.direct 1) _ hcfg hactT (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 27 (by decide)]; rfl) (by decide) (by decide)
        apply rt_invoke cert_m2v2_fn65_CHK_POW hactT (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 28 (by decide)]; rfl) hlk19 decode_m2v2FnBody_65
          ⟨hcfg, rfl, rfl, rfl, powLimit, w.nonce8, stObs, _, hpowFits, by rw [hstObsSz, hnonceSz]; decide, hpowV, rfl, rfl⟩
        rw [← hstEq]
        exact runsTo_refl _
      have hEnd := runsTo_endif
        { ops := m2v2FnOps_72, ip := 29, codeSep := cs,
          stack := stAfterPow :: tailMsg :: w.msg48 :: encodeScriptNum (pack17 claim) ::
                   encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
          altStack := chals :: altOut, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true ctrl rfl (by dsimp only; rw [m2v2FnOps_72_size]; omega) (by dsimp only; rw [fn72_c0 29 (by decide)]; rfl) rfl
      dsimp only at hEnd; rw [show 29 + 1 = 30 by decide] at hEnd
      simp only [hp, ↓reduceIte]
      exact rt_cast_cost (c1 := 2 + 1 + 25 + 1) (by decide) (runsTo_trans (runsTo_trans (runsTo_trans hPick hIf) hBody) hEnd)
  -- Chunk C (ip 30..53, cost 44 + 39*(sqzK+1)): squeeze r, append to chals, pack r, stash rPk/stNext/tailMsg
  have hstAfterSz : stAfterPow.size ≤ 9999 := by
    by_cases hp : powLimit = 0
    · simp only [stAfterPow, hp, ↓reduceIte]; rw [hstObsSz]; decide
    · simp only [stAfterPow, hp, ↓reduceIte]; unfold chkPowNext; rw [sha256_size]; decide
  let stNext := (sqzEfIter w.sqzK stAfterPow).1
  let r := (sqzEfIter w.sqzK stAfterPow).2
  have hrC : r.canonical := sqzEfIter_canonical w.sqzK stAfterPow hsqzAcc
  let chalsNext := chals ++ encodeEF3_24 r
  have hC1 : RunsTo (35 + 39 * (w.sqzK + 1))
      { ops := m2v2FnOps_72, ip := 30, codeSep := cs,
        stack := stAfterPow :: tailMsg :: w.msg48 :: encodeScriptNum (pack17 claim) ::
                 encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
        altStack := chals :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_72, ip := 44, codeSep := cs,
        stack := encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 ::
                 stNext :: tailMsg :: w.msg48 :: encodeScriptNum (pack17 claim) ::
                 encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
        altStack := chalsNext :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+((1+(1+39*(w.sqzK+1)))+(1+(1+(1+(1+(1+(1+(1+(1+20+(1+(1+(1+(1+0)))))))))))))) (by omega)
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 30 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn63_SQZ_EF hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 31 (by decide)]; rfl) hlk18 decode_m2v2FnBody_63
      ⟨hcfg, rfl, rfl, w.sqzK, stAfterPow, _, hstAfterSz, hsqzAcc, rfl, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 32 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 33 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 34 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 35 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 36 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 37 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 38 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn62_PK_EF hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 39 (by decide)]; rfl) hlk17 decode_m2v2FnBody_62
      ⟨hcfg, rfl, rfl, rfl, r, _, hrC, rfl, rfl⟩
    apply rt_fromAlt hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 40 (by decide) (by decide)]; rfl)
    apply rt_swap hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 41 (by decide) (by decide)]; rfl)
    apply rt_cat hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 42 (by decide) (by decide)]; rfl) hchSz
    apply rt_toAlt hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 43 (by decide) (by decide)]; rfl)
    exact runsTo_refl _
  have hC2 : RunsTo 9
      { ops := m2v2FnOps_72, ip := 44, codeSep := cs,
        stack := encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 ::
                 stNext :: tailMsg :: w.msg48 :: encodeScriptNum (pack17 claim) ::
                 encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
        altStack := chalsNext :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_72, ip := 53, codeSep := cs,
        stack := w.msg48 :: encodeScriptNum (pack17 claim) ::
                 encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
        altStack := tailMsg :: stNext :: encodeScriptNum (pack17 r) :: chalsNext :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hf2 := m2v2_fitsNum_canon hrC.2.2; have hf1 := m2v2_fitsNum_canon hrC.2.1; have hf0 := m2v2_fitsNum_canon hrC.1
    have hsh : Int.ofNat (2 ^ 136) = B136 := by
      rw [show B136 = Int.ofNat (256 ^ 17) by decide]
    have ⟨h1, h2, h3, h4⟩ := sc_pack17_step_fits r hrC
    have hfPkR := packedBound_fitsNum (M := PNat) (by decide) (pack17_packedBound r hrC)
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))) (by decide)
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 44 (by decide) (by decide)]; rfl) (by decide) (by decide); rw [m2v2_enc_136]
    apply rt_lshift hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 45 (by decide) (by decide)]; rfl) hf2 (fitsNum_small 136 (by decide)) (by decide) (by rw [hsh]; exact h1)
    rw [hsh]
    apply rt_add hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 46 (by decide) (by decide)]; rfl) hf1 h1 h2
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 47 (by decide) (by decide)]; rfl) (by decide) (by decide); rw [m2v2_enc_136]
    apply rt_lshift hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 48 (by decide) (by decide)]; rfl) h2 (fitsNum_small 136 (by decide)) (by decide) (by rw [hsh]; exact h3)
    rw [hsh]
    apply rt_add hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 49 (by decide) (by decide)]; rfl) hf0 h3 (by rw [h4]; exact hfPkR)
    rw [h4]
    apply rt_toAlt hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 50 (by decide) (by decide)]; rfl)
    apply rt_toAlt hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 51 (by decide) (by decide)]; rfl)
    apply rt_toAlt hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 52 (by decide) (by decide)]; rfl)
    exact runsTo_refl _
  -- Chunk D (ip 53..78, cost 85): unpack p0, p2, compute p1Unred, restore rPk, stash stNext/tailMsg
  let p0 := decodeEF3_24 (w.msg48.extract 0 24)
  let p2 := decodeEF3_24 (w.msg48.extract 24 48)
  let p1T := pack17 claim - (pack17 p0 + pack17 p0) - pack17 p2 + 3 * P_PACKED
  have ⟨hf2p0, hfSub1, hfSub2, hf3P, hfP1T, hpbP1T, hunpP1T⟩ := scDeg2_p1_algebra claim p0 p2 hclaim hp0C hp2C
  have hfp0 := packedBound_fitsNum (M := PNat) (by decide) (pack17_packedBound p0 hp0C)
  have hfp2 := packedBound_fitsNum (M := PNat) (by decide) (pack17_packedBound p2 hp2C)
  have hfCl := packedBound_fitsNum (M := PNat) (by decide) (pack17_packedBound claim hclaim)
  have hD : RunsTo 85
      { ops := m2v2FnOps_72, ip := 53, codeSep := cs,
        stack := w.msg48 :: encodeScriptNum (pack17 claim) ::
                 encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
        altStack := tailMsg :: stNext :: encodeScriptNum (pack17 r) :: chalsNext :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_72, ip := 78, codeSep := cs,
        stack := encodeScriptNum (pack17 r) :: encodeScriptNum p1T :: encodeScriptNum (pack17 p2) :: encodeScriptNum (pack17 p0) ::
                 encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
        altStack := stNext :: tailMsg :: chalsNext :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hD1 : RunsTo 69
        { ops := m2v2FnOps_72, ip := 53, codeSep := cs,
          stack := w.msg48 :: encodeScriptNum (pack17 claim) ::
                   encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
          altStack := tailMsg :: stNext :: encodeScriptNum (pack17 r) :: chalsNext :: altOut, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_72, ip := 62, codeSep := cs,
          stack := encodeScriptNum (pack17 claim) :: encodeScriptNum (pack17 p2) :: encodeScriptNum (pack17 p0) ::
                   encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
          altStack := tailMsg :: stNext :: encodeScriptNum (pack17 r) :: chalsNext :: altOut, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1+(1+(1+(1+30+(1+(1+(1+30+(1+(1+0))))))))) (by decide)
      apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 53 (by decide) (by decide)]; rfl) (by decide) (by decide); rw [m2v2_enc_24]
      apply rt_split hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 54 (by decide) (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by omega)
      rw [hmsgSz]
      apply rt_smallInt 4 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 55 (by decide) (by decide)]; rfl)
      apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 56 (by decide) (by decide)]; rfl) hlk4 decode_m2v2FnBody_50
        ⟨hcfg, rfl, rfl, rfl, w.msg48.extract 24 48, _, by rw [ba_size_extract _ 24 48 (by omega)]; omega, hp2C, rfl, rfl⟩
      apply rt_swap hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 57 (by decide) (by decide)]; rfl)
      apply rt_smallInt 4 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 58 (by decide) (by decide)]; rfl)
      apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 59 (by decide) (by decide)]; rfl) hlk4 decode_m2v2FnBody_50
        ⟨hcfg, rfl, rfl, rfl, w.msg48.extract 0 24, _, by rw [ba_size_extract _ 0 24 (by omega)]; omega, hp0C, rfl, rfl⟩
      apply rt_swap hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 60 (by decide) (by decide)]; rfl)
      apply rt_rot hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 61 (by decide) (by decide)]; rfl)
      exact runsTo_refl _
    have hD2 : RunsTo 16
        { ops := m2v2FnOps_72, ip := 62, codeSep := cs,
          stack := encodeScriptNum (pack17 claim) :: encodeScriptNum (pack17 p2) :: encodeScriptNum (pack17 p0) ::
                   encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
          altStack := tailMsg :: stNext :: encodeScriptNum (pack17 r) :: chalsNext :: altOut, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_72, ip := 78, codeSep := cs,
          stack := encodeScriptNum (pack17 r) :: encodeScriptNum p1T :: encodeScriptNum (pack17 p2) :: encodeScriptNum (pack17 p0) ::
                   encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
          altStack := stNext :: tailMsg :: chalsNext :: altOut, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))))))))) (by decide)
      apply rt_smallInt 2 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 62 (by decide) (by decide)]; rfl)
      apply rt_pick hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 63 (by decide) (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
      apply rt_dup hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 64 (by decide) (by decide)]; rfl)
      apply rt_add hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 65 (by decide) (by decide)]; rfl) hfp0 hfp0 hf2p0
      apply rt_sub hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 66 (by decide) (by decide)]; rfl) hfCl hf2p0 hfSub1
      apply rt_over hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 67 (by decide) (by decide)]; rfl)
      apply rt_sub hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 68 (by decide) (by decide)]; rfl) hfSub1 hfp2 hfSub2
      apply rt_push (.direct 43) _ hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 69 (by decide) (by decide)]; rfl) (by decide) (by decide); rw [sc_p3Bytes_eq]
      apply rt_add hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 70 (by decide) (by decide)]; rfl) hfSub2 hf3P hfP1T
      apply rt_fromAlt hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 71 (by decide) (by decide)]; rfl)
      apply rt_fromAlt hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 72 (by decide) (by decide)]; rfl)
      apply rt_fromAlt hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 73 (by decide) (by decide)]; rfl)
      apply rt_rot hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 74 (by decide) (by decide)]; rfl)
      apply rt_toAlt hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 75 (by decide) (by decide)]; rfl)
      apply rt_swap hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 76 (by decide) (by decide)]; rfl)
      apply rt_toAlt hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 77 (by decide) (by decide)]; rfl)
      exact runsTo_refl _
    exact rt_cast_cost (by decide) (runsTo_trans hD1 hD2)
  -- Chunk E (ip 78..108, cost 144): Horner p0 + r*(p1 + r*p2), decrement n, rotate state
  let p1 := EF3.sub claim (EF3.add (EF3.add p0 p0) p2)
  let h1 := EF3.add p1 (EF3.mul r p2)
  let claimNext := m2v2ScDeg2RoundEval claim p0 p2 r
  have hh1C : h1.canonical := sc_ef3_add_canon _ _
  have hrp2C : (EF3.mul r p2).canonical := sc_ef3_mul_canon r p2
  have hrh1C : (EF3.mul r h1).canonical := sc_ef3_mul_canon r h1
  have hpbS1 : PackedBound (5 * PNat) (pack17 (EF3.mul r p2) + p1T) :=
    sc_packedBound_mono (by omega) (sc_packedBound_add (pack17_packedBound _ hrp2C) hpbP1T)
  have hpbS2 : PackedBound (2 * PNat) (pack17 (EF3.mul r h1) + pack17 p0) :=
    sc_packedBound_mono (by omega) (sc_packedBound_add (pack17_packedBound _ hrh1C) (pack17_packedBound p0 hp0C))
  have hunpS1 : unpack17 (pack17 (EF3.mul r p2) + p1T) = h1 := by
    rw [sc_unpack17_add (pack17_packedBound _ hrp2C) hpbP1T (by decide), sc_unpack17_pack17 hrp2C, hunpP1T]
    change EF3.add (EF3.mul r p2) p1 = EF3.add p1 (EF3.mul r p2)
    cases EF3.mul r p2; cases p1; unfold EF3.add fAdd; simp only [Int.add_comm]
  have hunpS2 : unpack17 (pack17 (EF3.mul r h1) + pack17 p0) = claimNext := by
    rw [sc_unpack17_add (pack17_packedBound _ hrh1C) (pack17_packedBound p0 hp0C) (by decide),
        sc_unpack17_pack17 hrh1C, sc_unpack17_pack17 hp0C]
    change EF3.add (EF3.mul r h1) p0 = EF3.add p0 (EF3.mul r h1)
    cases EF3.mul r h1; cases p0; unfold EF3.add fAdd; simp only [Int.add_comm]
  rcases hpbS1 with ⟨s10, s11, s12, hs10, hs11, hs12, hs1Eq⟩
  rcases hpbS2 with ⟨s20, s21, s22, hs20, hs21, hs22, hs2Eq⟩
  have h5Plt : 5 * PNat < 128 * 256 ^ 16 := by decide
  have hE1 : RunsTo 127
      { ops := m2v2FnOps_72, ip := 78, codeSep := cs,
        stack := encodeScriptNum (pack17 r) :: encodeScriptNum p1T :: encodeScriptNum (pack17 p2) :: encodeScriptNum (pack17 p0) ::
                 encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
        altStack := stNext :: tailMsg :: chalsNext :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_72, ip := 91, codeSep := cs,
        stack := encodeScriptNum (pack17 claimNext) :: encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
        altStack := stNext :: tailMsg :: chalsNext :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hfrp2 := packedBound_fitsNum (M := PNat) (by decide) (pack17_packedBound _ hrp2C)
    have hfrh1 := packedBound_fitsNum (M := PNat) (by decide) (pack17_packedBound _ hrh1C)
    have hfS1 := packedBound_fitsNum (M := 5 * PNat) (by decide) ⟨s10, s11, s12, hs10, hs11, hs12, hs1Eq⟩
    have hfS2 := packedBound_fitsNum (M := 2 * PNat) (by decide) ⟨s20, s21, s22, hs20, hs21, hs22, hs2Eq⟩
    have h1Eq : ⟨Int.ofNat s10 % P, Int.ofNat s11 % P, Int.ofNat s12 % P⟩ = h1 := by
      rw [← hunpS1, hs1Eq, unpack17_of_packed (by omega) (by omega) (by omega)]
    have h2Eq : ⟨Int.ofNat s20 % P, Int.ofNat s21 % P, Int.ofNat s22 % P⟩ = claimNext := by
      rw [← hunpS2, hs2Eq, unpack17_of_packed (by omega) (by omega) (by omega)]
    apply rt_cast_cost (c1 := 1+(1+(1+(1+34+(1+(1+(1+(1+23+(1+(1+34+(1+(1+(1+23+0))))))))))))) (by decide)
    apply rt_rot hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 78 (by decide) (by decide)]; rfl)
    apply rt_over hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c1 79 (by decide) (by decide)]; rfl)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 80 (by decide) (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 81 (by decide) (by decide)]; rfl) hlk0 decode_m2v2FnBody_46
      ⟨hcfg, rfl, rfl, rfl, p2, r, _, hp2C, hrC, rfl, by rw [ef3_mul_comm_sc p2 r]⟩
    apply rt_rot hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 82 (by decide) (by decide)]; rfl)
    apply rt_add hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 83 (by decide) (by decide)]; rfl) hfrp2 hfP1T hfS1
    apply rt_smallInt 1 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 84 (by decide) (by decide)]; rfl)
    apply rt_invoke cert_m2v2_fn47_CANON17 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 85 (by decide) (by decide)]; rfl) hlk1 decode_m2v2FnBody_47
      ⟨hcfg, rfl, rfl, rfl, s10, s11, s12, _, by omega, by omega, by omega, by rw [hs1Eq], by rw [h1Eq]⟩
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 86 (by decide) (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 87 (by decide) (by decide)]; rfl) hlk0 decode_m2v2FnBody_46
      ⟨hcfg, rfl, rfl, rfl, r, h1, _, hrC, hh1C, rfl, rfl⟩
    apply rt_add hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 88 (by decide) (by decide)]; rfl) hfp0 hfrh1 (by rw [Int.add_comm]; exact hfS2)
    rw [Int.add_comm (pack17 p0)]
    apply rt_smallInt 1 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 89 (by decide) (by decide)]; rfl)
    apply rt_invoke cert_m2v2_fn47_CANON17 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 90 (by decide) (by decide)]; rfl) hlk1 decode_m2v2FnBody_47
      ⟨hcfg, rfl, rfl, rfl, s20, s21, s22, _, by omega, by omega, by omega, by rw [hs2Eq], by rw [h2Eq]⟩
    exact runsTo_refl _
  have hE2 : RunsTo 17
      { ops := m2v2FnOps_72, ip := 91, codeSep := cs,
        stack := encodeScriptNum (pack17 claimNext) :: encodeScriptNum (Int.ofNat n) :: encodeScriptNum powLimit :: rest,
        altStack := stNext :: tailMsg :: chalsNext :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_72, ip := 108, codeSep := cs,
        stack := encodeBool (n - 1 == 0) :: encodeScriptNum (pack17 claimNext) :: stNext :: tailMsg ::
                 encodeScriptNum (Int.ofNat (n - 1)) :: encodeScriptNum powLimit :: rest,
        altStack := chalsNext :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have h1sub : Int.ofNat n - 1 = Int.ofNat (n - 1) := by simp only [Int.ofNat_eq_natCast]; omega
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))))) (by decide)
    apply rt_fromAlt hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 91 (by decide) (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 92 (by decide) (by decide)]; rfl)
    apply rt_swap hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 93 (by decide) (by decide)]; rfl)
    apply rt_rot hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 94 (by decide) (by decide)]; rfl)
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 95 (by decide) (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 96 (by decide) (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_1sub hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 97 (by decide) (by decide)]; rfl) (fitsNum_small n (by omega)) (by rw [h1sub]; exact fitsNum_small (n - 1) (by omega))
    rw [h1sub]
    apply rt_dup hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 98 (by decide) (by decide)]; rfl)
    apply rt_not hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 99 (by decide) (by decide)]; rfl) (fitsNum_small (n - 1) (by omega))
    rw [sc_encodeNotInt_nat]
    apply rt_toAlt hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 100 (by decide) (by decide)]; rfl)
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 101 (by decide) (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 102 (by decide) (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 103 (by decide) (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 104 (by decide) (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 105 (by decide) (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 106 (by decide) (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_fromAlt hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 107 (by decide) (by decide)]; rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by omega)
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hA hB) hC1) hC2) hD) (runsTo_trans hE1 hE2))

private theorem sc_sqzEfIter_size (k : Nat) (st : ByteArray) : (sqzEfIter k st).1.size = 32 := by
  induction k generalizing st with
  | zero => exact sha256_size _
  | succ m ih => exact ih _

private theorem fn72_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (powLimit : Int) (hpowFits : FitsNum powLimit)
    (tailMsg : ByteArray) (rest altOut : List ByteArray) :
    ∀ (ws : List M2V2ScDeg2Witness) (st chals : ByteArray) (claim : EF3),
      1 ≤ ws.length → ws.length ≤ 64 → st.size ≤ 64 → claim.canonical →
      let (ok, (st', claim', chals'), runCost) := m2v2ScDeg2Spec powLimit ws st claim chals
      ok →
      RunsTo runCost
        { ops := m2v2FnOps_72, ip := 5, codeSep := cs,
          stack := encodeScriptNum (pack17 claim) :: st :: (m2v2ScDeg2Stream powLimit ws ++ tailMsg) ::
                   encodeScriptNum (Int.ofNat ws.length) :: encodeScriptNum powLimit :: rest,
          altStack := chals :: altOut, controlStack := .loop 4 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_72, ip := 109, codeSep := cs,
          stack := encodeScriptNum (pack17 claim') :: st' :: tailMsg ::
                   encodeScriptNum (Int.ofNat 0) :: encodeScriptNum powLimit :: rest,
          altStack := chals' :: altOut, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 4 false :: ctrl) = true := by simp [executionIsActive, hact]
  intro ws
  induction ws with
  | nil => intro _ _ _ h1; simp at h1
  | cons w ws ih =>
    intro st chals claim _ hle hstSz hclaim hok
    unfold m2v2ScDeg2Spec at hok ⊢; dsimp only at hok ⊢
    rcases hok with ⟨hok1, hokRest⟩
    have hassoc : m2v2ScDeg2Stream powLimit (w :: ws) ++ tailMsg =
        (if powLimit = 0 then w.msg48 else w.msg48 ++ w.nonce8) ++ (m2v2ScDeg2Stream powLimit ws ++ tailMsg) := by
      simp only [m2v2ScDeg2Stream]; apply ba_ext; simp only [ba_data_append, Array.append_assoc]
    have hR := fn72_round tx idx cfg hcfg fn htbl cs (.loop 4 false :: ctrl) hactL
      powLimit (w :: ws).length st (m2v2ScDeg2Stream powLimit ws ++ tailMsg) chals claim w rest altOut
      hpowFits (by simp) hle hstSz hclaim hok1
    dsimp only at hR
    rw [← hassoc] at hR
    cases ws with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, m2v2ScDeg2Stream,
                 m2v2ScDeg2Spec, Nat.add_zero] at hR ⊢
      have hbaE : ByteArray.empty ++ tailMsg = tailMsg := by apply ba_ext; simp [ba_data_append, ByteArray.empty, ByteArray.emptyWithCapacity]; rfl
      rw [hbaE] at hR
      refine rt_cast_cost (c1 := (298 + if powLimit = 0 then 0 else 16) + 39 * (w.sqzK + 1) + 1) (by omega)
        (runsTo_trans hR ?_)
      exact runsTo_until_exit _ 4 ctrl (encodeBool true) _ rfl hact (by dsimp only; rw [m2v2FnOps_72_size]; omega) (by dsimp only; rw [fn72_c2 108 (by decide) (by decide)]; rfl) rfl rfl (by decide)
    | cons w2 ws' =>
      have hlenSub : (w :: w2 :: ws').length - 1 = (w2 :: ws').length := rfl
      have hbeq : ((w :: w2 :: ws').length - 1 == 0) = false := by rw [hlenSub]; rfl
      rw [hbeq, hlenSub] at hR
      have hst1Sz : (m2v2ScDeg2Step powLimit st claim chals w).2.1.size ≤ 64 := by
        dsimp only [m2v2ScDeg2Step]; rw [sc_sqzEfIter_size]; decide
      have hcl1C : (m2v2ScDeg2Step powLimit st claim chals w).2.2.1.canonical := sc_ef3_add_canon _ _
      have hle' : (w2 :: ws').length ≤ 64 := by simp only [List.length_cons] at hle ⊢; omega
      have hrec := ih (m2v2ScDeg2Step powLimit st claim chals w).2.1
        (m2v2ScDeg2Step powLimit st claim chals w).2.2.2
        (m2v2ScDeg2Step powLimit st claim chals w).2.2.1
        (by simp) hle' hst1Sz hcl1C hokRest
      have hCont := runsTo_until_continue
        { ops := m2v2FnOps_72, ip := 108, codeSep := cs,
          stack := encodeBool false :: encodeScriptNum (pack17 (m2v2ScDeg2Step powLimit st claim chals w).2.2.1) ::
                   (m2v2ScDeg2Step powLimit st claim chals w).2.1 :: (m2v2ScDeg2Stream powLimit (w2 :: ws') ++ tailMsg) ::
                   encodeScriptNum (Int.ofNat (w2 :: ws').length) :: encodeScriptNum powLimit :: rest,
          altStack := (m2v2ScDeg2Step powLimit st claim chals w).2.2.2 :: altOut,
          controlStack := .loop 4 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        4 ctrl (encodeBool false) _ rfl hact (by dsimp only; rw [m2v2FnOps_72_size]; omega)
        (by dsimp only; rw [fn72_c2 108 (by decide) (by decide)]; rfl) rfl rfl (by decide)
      dsimp only [m2v2ScDeg2Step] at hCont hrec ⊢
      exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hR hCont) hrec)

/-- **Certified `m2v2FnBody_72` (`SC_DEG2`, `0x1f`, `118 ops`):**
    verifies multi-round degree-2 WHIR sumcheck with optional per-round PoW grinding
    at exact cost `39 + runCost`! -/
theorem cert_m2v2_fn72_SC_DEG2 :
    FnSpec m2v2FnOps_72 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (powLimit : Int) (ws : List M2V2ScDeg2Witness) (st tailMsg : ByteArray) (claim : EF3) (rest : List ByteArray),
        FitsNum powLimit ∧ 1 ≤ ws.length ∧ ws.length ≤ 64 ∧ st.size ≤ 64 ∧ claim.canonical ∧
        let (ok, (st', claim', chals'), runCost) := m2v2ScDeg2Spec powLimit ws st claim ByteArray.empty
        ok ∧ cost = 39 + runCost ∧
        sin = encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 ::
              st :: (m2v2ScDeg2Stream powLimit ws ++ tailMsg) ::
              encodeScriptNum (Int.ofNat ws.length) :: encodeScriptNum powLimit :: rest ∧
        sout = chals' :: encodeScriptNum claim'.c2 :: encodeScriptNum claim'.c1 :: encodeScriptNum claim'.c0 ::
               st' :: tailMsg :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, powLimit, ws, st, tailMsg, claim, rest, hpowFits, hn1, hn64, hstSz, hclaim, hok, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hlk12 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_12
  have hlk6 := m2v2_lk_small htbl 6 0x06 m2v2FnBody_52 (mv3_enc_small 6 (by decide) (by decide)) m2v2FnLookup_52
  have hPre : RunsTo 11
      { ops := m2v2FnOps_72, ip := 0, codeSep := cs,
        stack := encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 ::
                 st :: (m2v2ScDeg2Stream powLimit ws ++ tailMsg) ::
                 encodeScriptNum (Int.ofNat ws.length) :: encodeScriptNum powLimit :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_72, ip := 5, codeSep := cs,
        stack := encodeScriptNum (pack17 claim) :: st :: (m2v2ScDeg2Stream powLimit ws ++ tailMsg) ::
                 encodeScriptNum (Int.ofNat ws.length) :: encodeScriptNum powLimit :: rest,
        altStack := ByteArray.empty :: altOut, controlStack := .loop 4 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+6+(1+(1+1)))) (by decide)
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 0 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn12_PACK17_3 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 1 (by decide)]; rfl) hlk12 decode_m2v2FnBody_12
      ⟨hcfg, rfl, rfl, rfl, claim, _, hclaim, rfl, rfl⟩
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 2 (by decide)]; rfl) (by decide) (by decide)
    apply rt_toAlt hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c0 3 (by decide)]; rfl)
    exact runsTo_begin _ rfl hact (by dsimp only; rw [m2v2FnOps_72_size]; omega) (by dsimp only; rw [fn72_c0 4 (by decide)]; rfl)
  have hL := fn72_loop tx idx cfg hcfg fnOut htbl cs ctrl hact powLimit hpowFits tailMsg rest altOut
    ws st ByteArray.empty claim hn1 hn64 hstSz hclaim hok
  let st' := (m2v2ScDeg2Spec powLimit ws st claim ByteArray.empty).2.1.1
  let claim' := (m2v2ScDeg2Spec powLimit ws st claim ByteArray.empty).2.1.2.1
  let chals' := (m2v2ScDeg2Spec powLimit ws st claim ByteArray.empty).2.1.2.2
  have hcl'C : claim'.canonical := by
    have hgen : ∀ l s c ch, c.canonical → (m2v2ScDeg2Spec powLimit l s c ch).2.1.2.1.canonical := by
      intro l; induction l with
      | nil => intro _ _ _ hc; exact hc
      | cons w l' ihl => intro s c ch _; exact ihl _ _ _ (sc_ef3_add_canon _ _)
    exact hgen ws st claim ByteArray.empty hclaim
  rcases pack17_packedBound claim' hcl'C with ⟨x0, x1, x2, hx0, hx1, hx2, hxEq⟩
  have hPlt128 : PNat < 128 * 256 ^ 16 := by decide
  have hUnpEq : ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ = claim' := by
    rw [← sc_unpack17_pack17 hcl'C, hxEq, unpack17_of_packed (by omega) (by omega) (by omega)]
  have hEpi : RunsTo 28
      { ops := m2v2FnOps_72, ip := 109, codeSep := cs,
        stack := encodeScriptNum (pack17 claim') :: st' :: tailMsg ::
                 encodeScriptNum (Int.ofNat 0) :: encodeScriptNum powLimit :: rest,
        altStack := chals' :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_72, ip := 118, codeSep := cs,
        stack := chals' :: encodeScriptNum claim'.c2 :: encodeScriptNum claim'.c1 :: encodeScriptNum claim'.c0 ::
                 st' :: tailMsg :: rest,
        altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+19+(1+0))))))))) (by decide)
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 109 (by decide) (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 110 (by decide) (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
    apply rt_drop hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 111 (by decide) (by decide)]; rfl)
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 112 (by decide) (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 113 (by decide) (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_drop hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 114 (by decide) (by decide)]; rfl)
    apply rt_smallInt 6 hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 115 (by decide) (by decide)]; rfl)
    apply rt_invoke cert_m2v2_fn52_UNPK_SK hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 116 (by decide) (by decide)]; rfl) hlk6 decode_m2v2FnBody_52
      ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, _, by omega, by omega, by omega, by rw [hxEq], by
        have hc0 := congrArg EF3.c0 hUnpEq; have hc1 := congrArg EF3.c1 hUnpEq; have hc2 := congrArg EF3.c2 hUnpEq
        dsimp only at hc0 hc1 hc2; rw [hc0, hc1, hc2]⟩
    apply rt_fromAlt hact (by rw [m2v2FnOps_72_size]; omega) (by rw [fn72_c2 117 (by decide) (by decide)]; rfl)
    exact runsTo_refl _
  rw [m2v2FnOps_72_size]
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hL) hEpi)

/-! ## Section 4: `m2v2FnBody_70` (`SC_DEG9`, `0x1d`, `127 ops`) -/

/-- Single degree-9 sumcheck round witness (`216 B` = 9 canonical `EF3` coefficients `[p0, p2..p9]`). -/
structure M2V2ScDeg9Witness where
  msg216 : ByteArray
  sqzK : Nat

/-- Single round validity & state transition for `SC_DEG9`. -/
def m2v2ScDeg9Step (st : ByteArray) (claim : EF3) (chals : ByteArray)
    (w : M2V2ScDeg9Witness) : Prop × (ByteArray × EF3 × ByteArray) :=
  let stObs := obsSpec st w.msg216
  let (stNext, r) := sqzEfIter w.sqzK stObs
  let p0 := decodeEF3_24 (w.msg216.extract 0 24)
  let pTail := decodeEF3List (w.msg216.extract 24 216) 8
  let claimNext := scDeg8RoundSpec claim p0 pTail r
  let chalsNext := chals ++ encodeEF3_24 r
  let valid :=
    w.msg216.size = 216 ∧ p0.canonical ∧
    (∀ i < 8, (decodeEF3_24 (w.msg216.extract (24 * (i + 1)) (24 * (i + 2)))).canonical) ∧
    SqzAcceptsAt w.sqzK stObs ∧
    chalsNext.size ≤ 10000
  (valid, (stNext, claimNext, chalsNext))

/-- Serialized proof stream consumed by `SC_DEG9` (`216 B` per round). -/
def m2v2ScDeg9Stream : List M2V2ScDeg9Witness → ByteArray
  | [] => ByteArray.empty
  | w :: ws => w.msg216 ++ m2v2ScDeg9Stream ws

/-- Multi-round `SC_DEG9` validity, final state `(st', claim', chals')`, and total VM cost. -/
def m2v2ScDeg9Spec : List M2V2ScDeg9Witness → ByteArray → EF3 → ByteArray →
    Prop × (ByteArray × EF3 × ByteArray) × Nat
  | [], st, claim, chals => (True, (st, claim, chals), 0)
  | w :: ws, st, claim, chals =>
    let (ok1, (st1, cl1, ch1)) := m2v2ScDeg9Step st claim chals w
    let (okRest, res, cRest) := m2v2ScDeg9Spec ws st1 cl1 ch1
    let roundCost := 969 + 39 * (w.sqzK + 1)
    (ok1 ∧ okRest, res, roundCost + cRest)

private theorem fn70_c0 (i : Nat) (hi : i < 40) :
    m2v2FnOps_70[i]'(by rw [m2v2FnOps_70_size]; omega) = m2v2Fn_70__c0[i]'(by rw [m2v2Fn_70__sz_c0]; omega) := by
  simp only [m2v2FnOps_70, m2v2Fn_70__t0_0, m2v2Fn_70__t0_1]
  rw [Array.getElem_append_left (by simp only [Array.size_append, m2v2Fn_70__sz_c0, m2v2Fn_70__sz_c1]; omega)]
  rw [Array.getElem_append_left (by rw [m2v2Fn_70__sz_c0]; omega)]

private theorem fn70_c1 (i : Nat) (hi1 : 40 ≤ i) (hi2 : i < 80) :
    m2v2FnOps_70[i]'(by rw [m2v2FnOps_70_size]; omega) = m2v2Fn_70__c1[i - 40]'(by rw [m2v2Fn_70__sz_c1]; omega) := by
  simp only [m2v2FnOps_70, m2v2Fn_70__t0_0, m2v2Fn_70__t0_1]
  rw [Array.getElem_append_left (by simp only [Array.size_append, m2v2Fn_70__sz_c0, m2v2Fn_70__sz_c1]; omega)]
  rw [Array.getElem_append_right (by rw [m2v2Fn_70__sz_c0]; omega)]; simp only [m2v2Fn_70__sz_c0]

private theorem fn70_c2 (i : Nat) (hi1 : 80 ≤ i) (hi2 : i < 120) :
    m2v2FnOps_70[i]'(by rw [m2v2FnOps_70_size]; omega) = m2v2Fn_70__c2[i - 80]'(by rw [m2v2Fn_70__sz_c2]; omega) := by
  simp only [m2v2FnOps_70, m2v2Fn_70__t0_0, m2v2Fn_70__t0_1]
  rw [Array.getElem_append_right (by simp only [Array.size_append, m2v2Fn_70__sz_c0, m2v2Fn_70__sz_c1]; omega)]
  simp only [Array.size_append, m2v2Fn_70__sz_c0, m2v2Fn_70__sz_c1]
  rw [Array.getElem_append_left (by rw [m2v2Fn_70__sz_c2]; omega)]

private theorem fn70_c3 (i : Nat) (hi1 : 120 ≤ i) (hi2 : i < 127) :
    m2v2FnOps_70[i]'(by rw [m2v2FnOps_70_size]; omega) = m2v2Fn_70__c3[i - 120]'(by rw [m2v2Fn_70__sz_c3]; omega) := by
  simp only [m2v2FnOps_70, m2v2Fn_70__t0_0, m2v2Fn_70__t0_1]
  rw [Array.getElem_append_right (by simp only [Array.size_append, m2v2Fn_70__sz_c0, m2v2Fn_70__sz_c1]; omega)]
  simp only [Array.size_append, m2v2Fn_70__sz_c0, m2v2Fn_70__sz_c1]
  rw [Array.getElem_append_right (by rw [m2v2Fn_70__sz_c2]; omega)]
  simp only [m2v2Fn_70__sz_c2]; congr 1

/-- Inner loop accumulator for `SC_DEG9`: tracks `(sumAcc, hornerAcc)` in reverse over `k` elements. -/
private def scDeg9InnerAcc (r : EF3) (buf : ByteArray) : Nat → Int × Int → Int × Int
  | 0, sh => sh
  | k + 1, (s, h) =>
    let e := decodeEF3_24 (buf.extract (24 * k) (24 * (k + 1)))
    scDeg9InnerAcc r buf k (s + pack17 e, mulCol17Pk (colsk r) (unpack17 h) + pack17 e)

private theorem scDeg9InnerAcc_props (r : EF3) (hr : r.canonical) (buf : ByteArray) :
    ∀ (k : Nat) (s h : Int) (Ms : Nat),
      24 * k ≤ buf.size →
      (∀ i < k, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) →
      PackedBound Ms s → PackedBound (PNat + 3 * PNat * PNat) h →
      Ms + k * PNat ≤ 256 ^ 17 →
      PackedBound (Ms + k * PNat) (scDeg9InnerAcc r buf k (s, h)).1 ∧
      PackedBound (PNat + 3 * PNat * PNat) (scDeg9InnerAcc r buf k (s, h)).2 ∧
      unpack17 (scDeg9InnerAcc r buf k (s, h)).1 = EF3.add (sumEF3 (decodeEF3List buf k)) (unpack17 s) ∧
      unpack17 (scDeg9InnerAcc r buf k (s, h)).2 = (decodeEF3List buf k).foldr (fun c a => EF3.add c (EF3.mul r a)) (unpack17 h) := by
  intro k
  induction k with
  | zero =>
    intro s h Ms _ _ hs hh _
    simp only [scDeg9InnerAcc, Nat.zero_mul, Nat.add_zero, decodeEF3List, sumEF3, List.foldr_nil]
    have husC : (unpack17 s).canonical := by
      unfold unpack17 EF3.canonical FpCanon
      exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
             ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
             ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
    have h0add : EF3.add EF3.zero (unpack17 s) = unpack17 s := by
      cases hu : unpack17 s with | mk c0 c1 c2 =>
      rw [hu] at husC; unfold EF3.add EF3.zero fAdd; simp only [Int.zero_add, EF3.mk.injEq]
      exact ⟨Int.emod_eq_of_lt husC.1.1 husC.1.2, Int.emod_eq_of_lt husC.2.1.1 husC.2.1.2, Int.emod_eq_of_lt husC.2.2.1 husC.2.2.2⟩
    exact ⟨hs, hh, h0add.symm, trivial⟩
  | succ m ih =>
    intro s h Ms hsz hcan hs hh hle
    have hsm : (m + 1) * PNat = m * PNat + PNat := Nat.succ_mul m PNat
    let e := decodeEF3_24 (buf.extract (24 * m) (24 * (m + 1)))
    have heC : e.canonical := hcan m (by omega)
    have hpkB := pack17_packedBound e heC
    have hs'B : PackedBound (Ms + PNat) (s + pack17 e) := sc_packedBound_add hs hpkB
    have huHC : (unpack17 h).canonical := by
      unfold unpack17 EF3.canonical FpCanon
      exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
             ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
             ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
    have hmulB := sc_mulCol17Pk_packedBound r (unpack17 h) hr huHC
    have hh'B : PackedBound (PNat + 3 * PNat * PNat) (mulCol17Pk (colsk r) (unpack17 h) + pack17 e) :=
      sc_packedBound_mono (by omega) (sc_packedBound_add hmulB hpkB)
    have hunpS' : unpack17 (s + pack17 e) = EF3.add e (unpack17 s) := by
      rw [sc_unpack17_add hs hpkB (by omega), sc_unpack17_pack17 heC]
      unfold EF3.add fAdd; simp only [Int.add_comm]
    have hunpH' : unpack17 (mulCol17Pk (colsk r) (unpack17 h) + pack17 e) = EF3.add e (EF3.mul r (unpack17 h)) := by
      rw [sc_unpack17_add hmulB hpkB (by decide), unpack17_mulCol17Pk r (unpack17 h) hr huHC, sc_unpack17_pack17 heC]
      unfold EF3.add fAdd; simp only [Int.add_comm]
    have ⟨hsF, hhF, huSF, huHF⟩ := ih (s + pack17 e) (mulCol17Pk (colsk r) (unpack17 h) + pack17 e) (Ms + PNat)
      (by omega) (fun i hi => hcan i (by omega)) hs'B hh'B (by omega)
    have hsumApp : ∀ xs ys, sumEF3 (xs ++ ys) = EF3.add (sumEF3 xs) (sumEF3 ys) := by
      intro xs ys; induction xs with
      | nil =>
        simp only [List.nil_append, sumEF3]
        have hc : (sumEF3 ys).canonical := by cases ys with | nil => exact sc_ef3_zero_canon | cons _ _ => exact sc_ef3_add_canon _ _
        cases hs : sumEF3 ys with | mk c0 c1 c2 =>
        rw [hs] at hc; unfold EF3.add EF3.zero fAdd; simp only [Int.zero_add, EF3.mk.injEq]
        exact ⟨(Int.emod_eq_of_lt hc.1.1 hc.1.2).symm, (Int.emod_eq_of_lt hc.2.1.1 hc.2.1.2).symm, (Int.emod_eq_of_lt hc.2.2.1 hc.2.2.2).symm⟩
      | cons x xs' ihx =>
        simp only [List.cons_append, sumEF3, ihx]
        cases x; cases sumEF3 xs'; cases sumEF3 ys; unfold EF3.add fAdd; simp only [EF3.mk.injEq]
        have haL : ∀ a b : Int, (a % P + b) % P = (a + b) % P := fun a b => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
        have haR : ∀ a b : Int, (a + b % P) % P = (a + b) % P := fun a b => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
        refine ⟨?_, ?_, ?_⟩ <;> (rw [haL, haR, Int.add_assoc])
    have hEF3AddAssoc : ∀ a b c : EF3, EF3.add (EF3.add a b) c = EF3.add a (EF3.add b c) := fun a b c => by
      cases a; cases b; cases c; unfold EF3.add fAdd; simp only [EF3.mk.injEq]
      have haL : ∀ x y : Int, (x % P + y) % P = (x + y) % P := fun x y => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      have haR : ∀ x y : Int, (x + y % P) % P = (x + y) % P := fun x y => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      refine ⟨?_, ?_, ?_⟩ <;> (rw [haL, haR, Int.add_assoc])
    have hsum1 : sumEF3 [e] = e := by
      simp only [sumEF3]; cases he : e with | mk c0 c1 c2 =>
      rw [he] at heC; unfold EF3.add EF3.zero fAdd; simp only [Int.add_zero, EF3.mk.injEq]
      exact ⟨Int.emod_eq_of_lt heC.1.1 heC.1.2, Int.emod_eq_of_lt heC.2.1.1 heC.2.1.2, Int.emod_eq_of_lt heC.2.2.1 heC.2.2.2⟩
    refine ⟨?_, hhF, ?_, ?_⟩
    · exact sc_packedBound_mono (by omega) hsF
    · simp only [scDeg9InnerAcc, decodeEF3List, hsumApp]
      rw [huSF, hunpS', ← hEF3AddAssoc]; dsimp only [e] at hsum1; rw [hsum1]
    · simp only [scDeg9InnerAcc, decodeEF3List, List.foldr_append, List.foldr_cons, List.foldr_nil]
      rw [huHF, hunpH']

set_option maxHeartbeats 600000 in
private theorem fn70_inner_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (r : EF3) (hr : r.canonical) (rStk altBase : List ByteArray) :
    ∀ (k : Nat) (buf : ByteArray) (s h : Int) (Ms : Nat),
      1 ≤ k → k ≤ 8 → buf.size = 24 * k →
      (∀ i < k, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) →
      PackedBound Ms s → Ms + k * PNat ≤ 10 * PNat → PackedBound (PNat + 3 * PNat * PNat) h →
      RunsTo (86 * k)
        { ops := m2v2FnOps_70, ip := 45, codeSep := cs,
          stack := buf :: encodeScriptNum h :: encodeScriptNum s ::
                   encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: rStk,
          altStack := altBase, controlStack := .loop 44 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_70, ip := 74, codeSep := cs,
          stack := ByteArray.empty :: encodeScriptNum (scDeg9InnerAcc r buf k (s, h)).2 :: encodeScriptNum (scDeg9InnerAcc r buf k (s, h)).1 ::
                   encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: rStk,
          altStack := altBase, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 44 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk4 := m2v2_lk_small htbl 4 0x04 m2v2FnBody_50 (mv3_enc_small 4 (by decide) (by decide)) m2v2FnLookup_50
  have hlk29 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_69
  intro k
  induction k with
  | zero => intro _ _ _ _ hk; omega
  | succ m ih =>
    intro buf s h Ms _ hk8 hsz hcan hs hMsLe hh
    let eBytes := buf.extract (24 * m) (24 * (m + 1))
    let e := decodeEF3_24 eBytes
    let pref := buf.extract 0 (24 * m)
    have heC : e.canonical := hcan m (by omega)
    have heSz : eBytes.size = 24 := by rw [ba_size_extract _ _ _ (by omega)]; omega
    have hprefSz : pref.size = 24 * m := by rw [ba_size_extract _ 0 _ (by omega)]; omega
    have hsubEq : Int.ofNat buf.size - Int.ofNat 24 = Int.ofNat (24 * m) := by
      rw [hsz]; simp only [Int.ofNat_eq_natCast]; omega
    have hpkB := pack17_packedBound e heC
    have hs'B : PackedBound (Ms + PNat) (s + pack17 e) := sc_packedBound_add hs hpkB
    have hsm : (m + 1) * PNat = m * PNat + PNat := Nat.succ_mul m PNat
    have h10Plt : 10 * PNat < 128 * 256 ^ 16 := by decide
    have hfS : FitsNum s := packedBound_fitsNum (M := 10 * PNat) (by decide) (sc_packedBound_mono (by omega) hs)
    have hfPk : FitsNum (pack17 e) := packedBound_fitsNum (M := PNat) (by decide) hpkB
    have hfS' : FitsNum (s + pack17 e) := packedBound_fitsNum (M := 10 * PNat) (by decide) (sc_packedBound_mono (by omega) hs'B)
    rcases hh with ⟨x0, x1, x2, hx0, hx1, hx2, hhEq⟩
    have hB128 : PNat + 3 * PNat * PNat < 128 * 256 ^ 16 := by decide
    have hx0' : x0 < 128 * 256 ^ 16 := by omega
    have hx1' : x1 < 128 * 256 ^ 16 := by omega
    have hx2' : x2 < 128 * 256 ^ 16 := by omega
    have huHEq : unpack17 h = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
      rw [hhEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
    have huHC : (unpack17 h).canonical := by
      unfold unpack17 EF3.canonical FpCanon
      exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
             ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
             ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
    have hmulB := sc_mulCol17Pk_packedBound r (unpack17 h) hr huHC
    have hh'B : PackedBound (PNat + 3 * PNat * PNat) (mulCol17Pk (colsk r) (unpack17 h) + pack17 e) :=
      sc_packedBound_mono (by omega) (sc_packedBound_add hmulB hpkB)
    have hfMul := packedBound_fitsNum (M := 3 * PNat * PNat) (by decide) hmulB
    have hfH' := packedBound_fitsNum (M := PNat + 3 * PNat * PNat) (by decide) hh'B
    have hA : RunsTo 44
        { ops := m2v2FnOps_70, ip := 45, codeSep := cs,
          stack := buf :: encodeScriptNum h :: encodeScriptNum s ::
                   encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: rStk,
          altStack := altBase, controlStack := .loop 44 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_70, ip := 59, codeSep := cs,
          stack := encodeScriptNum (pack17 e) :: encodeScriptNum h :: encodeScriptNum (s + pack17 e) ::
                   encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: rStk,
          altStack := pref :: altBase, controlStack := .loop 44 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+30+(1+(1+(1+(1+(1+(1+0)))))))))))))) (by decide)
      apply rt_size hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 45 (by decide) (by decide)]; rfl)
      apply rt_push (.direct 1) _ hcfg hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 46 (by decide) (by decide)]; rfl) (by decide) (by decide); rw [m2v2_enc_24]
      apply rt_sub hcfg hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 47 (by decide) (by decide)]; rfl) (fitsNum_small buf.size (by omega)) (fitsNum_small 24 (by decide)) (by rw [hsubEq]; exact fitsNum_small (24 * m) (by omega))
      rw [hsubEq]
      apply rt_split hcfg hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 48 (by decide) (by decide)]; rfl) (fitsNum_small (24 * m) (by omega)) (by omega)
      rw [hsz]
      apply rt_swap hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 49 (by decide) (by decide)]; rfl)
      apply rt_toAlt hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 50 (by decide) (by decide)]; rfl)
      apply rt_smallInt 4 hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 51 (by decide) (by decide)]; rfl)
      apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 52 (by decide) (by decide)]; rfl) hlk4 decode_m2v2FnBody_50
        ⟨hcfg, rfl, rfl, rfl, eBytes, _, heSz, heC, rfl, rfl⟩
      apply rt_dup hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 53 (by decide) (by decide)]; rfl)
      apply rt_smallInt 3 hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 54 (by decide) (by decide)]; rfl)
      apply rt_roll hcfg hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 55 (by decide) (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
      apply rt_add hcfg hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 56 (by decide) (by decide)]; rfl) hfPk hfS (by rw [Int.add_comm]; exact hfS')
      rw [Int.add_comm (pack17 e) s]
      apply rt_rot hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 57 (by decide) (by decide)]; rfl)
      apply rt_rot hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 58 (by decide) (by decide)]; rfl)
      exact runsTo_refl _
    have hB : RunsTo 41
        { ops := m2v2FnOps_70, ip := 59, codeSep := cs,
          stack := encodeScriptNum (pack17 e) :: encodeScriptNum h :: encodeScriptNum (s + pack17 e) ::
                   encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: rStk,
          altStack := pref :: altBase, controlStack := .loop 44 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_70, ip := 73, codeSep := cs,
          stack := encodeBool (pref.size == 0) :: pref ::
                   encodeScriptNum (mulCol17Pk (colsk r) (unpack17 h) + pack17 e) :: encodeScriptNum (s + pack17 e) ::
                   encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: rStk,
          altStack := altBase, controlStack := .loop 44 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+27+(1+(1+(1+(1+0)))))))))))))) (by decide)
      apply rt_smallInt 5 hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 59 (by decide) (by decide)]; rfl)
      apply rt_pick hcfg hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 60 (by decide) (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
      apply rt_smallInt 5 hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 61 (by decide) (by decide)]; rfl)
      apply rt_pick hcfg hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 62 (by decide) (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
      apply rt_smallInt 5 hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 63 (by decide) (by decide)]; rfl)
      apply rt_pick hcfg hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 64 (by decide) (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
      apply rt_smallInt 4 hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 65 (by decide) (by decide)]; rfl)
      apply rt_roll hcfg hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 66 (by decide) (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
      apply rt_push (.direct 1) _ hcfg hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 67 (by decide) (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn69_MUL_COL17_PK hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 68 (by decide) (by decide)]; rfl) hlk29 decode_m2v2FnBody_69
        ⟨hcfg, rfl, rfl, rfl, r, x0, x1, x2, _, hr, hx0', hx1', hx2', by rw [hhEq], by rw [← huHEq]⟩
      apply rt_add hcfg hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 69 (by decide) (by decide)]; rfl) hfPk hfMul (by rw [Int.add_comm]; exact hfH')
      rw [Int.add_comm (pack17 e)]
      apply rt_fromAlt hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 70 (by decide) (by decide)]; rfl)
      apply rt_size hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 71 (by decide) (by decide)]; rfl)
      apply rt_not hcfg hactL (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 72 (by decide) (by decide)]; rfl) (fitsNum_small pref.size (by omega))
      rw [sc_encodeNotInt_nat]
      exact runsTo_refl _
    have hAB := runsTo_trans hA hB
    cases m with
    | zero =>
      have hpE : pref = ByteArray.empty := sc_ba_empty_of_size_zero hprefSz
      have hbeq : (pref.size == 0) = true := by rw [hprefSz]; rfl
      rw [hbeq, hpE] at hAB
      refine rt_cast_cost (c1 := 44 + 41 + 1) (by decide) (runsTo_trans hAB ?_)
      exact runsTo_until_exit _ 44 ctrl (encodeBool true) _ rfl hact (by dsimp only; rw [m2v2FnOps_70_size]; omega) (by dsimp only; rw [fn70_c1 73 (by decide) (by decide)]; rfl) rfl rfl (by decide)
    | succ m' =>
      have hbeq : (pref.size == 0) = false := by rw [hprefSz]; simp [BEq.beq]
      rw [hbeq] at hAB
      have hsubExt : ∀ i < m' + 1, pref.extract (24 * i) (24 * (i + 1)) = buf.extract (24 * i) (24 * (i + 1)) := fun i hi => by
        have h := ba_extract_extract buf 0 (24 * (m' + 1)) (24 * i) 24 (by omega) (by omega)
        rw [show 0 + 24 * i = 24 * i by omega, show 24 * i + 24 = 24 * (i + 1) by omega] at h; exact h
      have hprefCan : ∀ i < m' + 1, (decodeEF3_24 (pref.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
        rw [hsubExt i hi]; exact hcan i (by omega)
      have hsm : (m' + 1 + 1) * PNat = (m' + 1) * PNat + PNat := Nat.succ_mul (m' + 1) PNat
      have hrec := ih pref (s + pack17 e) (mulCol17Pk (colsk r) (unpack17 h) + pack17 e) (Ms + PNat)
        (by omega) (by omega) hprefSz hprefCan hs'B (by omega) hh'B
      have haccEq' : scDeg9InnerAcc r pref (m' + 1) (s + pack17 e, mulCol17Pk (colsk r) (unpack17 h) + pack17 e) =
          scDeg9InnerAcc r buf (m' + 1 + 1) (s, h) := by
        conv => rhs; unfold scDeg9InnerAcc
        have hgen : ∀ j ≤ m' + 1, ∀ sh, scDeg9InnerAcc r pref j sh = scDeg9InnerAcc r buf j sh := by
          intro j hj; induction j with
          | zero => intro _; rfl
          | succ jj ihj => intro sh; simp only [scDeg9InnerAcc]; rw [hsubExt jj (by omega)]; exact ihj (by omega) _
        exact hgen (m' + 1) (Nat.le_refl _) _
      rw [haccEq'] at hrec
      refine rt_cast_cost (c1 := 44 + 41 + 1 + 86 * (m' + 1)) (by omega) (runsTo_trans (runsTo_trans hAB ?_) hrec)
      exact runsTo_until_continue _ 44 ctrl (encodeBool false) _ rfl hact (by dsimp only; rw [m2v2FnOps_70_size]; omega) (by dsimp only; rw [fn70_c1 73 (by decide) (by decide)]; rfl) rfl rfl (by decide)

private theorem scDeg9_p1_algebra (claim p0 : EF3) (sOther : Int)
    (hc : claim.canonical) (h0 : p0.canonical) (hs : PackedBound (8 * PNat) sOther) :
    let sumAll := sOther + (pack17 p0 + pack17 p0)
    let t := pack17 claim - sumAll + 10 * P_PACKED
    FitsNum (pack17 p0 + pack17 p0) ∧
    FitsNum sumAll ∧
    FitsNum (pack17 claim - sumAll) ∧
    FitsNum (10 * P_PACKED) ∧
    FitsNum t ∧
    PackedBound (11 * PNat) t ∧
    unpack17 t = EF3.sub claim (EF3.add (unpack17 sOther) (EF3.add p0 p0)) := by
  rcases hs with ⟨s0, s1, s2, hs0, hs1, hs2, hsEq⟩
  have hc0 := fpCanon_toNat_lt hc.1; have hc1 := fpCanon_toNat_lt hc.2.1; have hc2 := fpCanon_toNat_lt hc.2.2
  have h00 := fpCanon_toNat_lt h0.1; have h01 := fpCanon_toNat_lt h0.2.1; have h02 := fpCanon_toNat_lt h0.2.2
  let u0 := claim.c0.toNat + 10 * PNat - (s0 + 2 * p0.c0.toNat)
  let u1 := claim.c1.toNat + 10 * PNat - (s1 + 2 * p0.c1.toNat)
  let u2 := claim.c2.toNat + 10 * PNat - (s2 + 2 * p0.c2.toNat)
  have hu0 : u0 < 11 * PNat := by dsimp only [u0]; omega
  have hu1 : u1 < 11 * PNat := by dsimp only [u1]; omega
  have hu2 : u2 < 11 * PNat := by dsimp only [u2]; omega
  have h10P : 10 * P_PACKED = Int.ofNat (10 * PNat + 256 ^ 17 * (10 * PNat + 256 ^ 17 * (10 * PNat))) := by
    unfold P_PACKED PNat P pGoldilocks B136 B272; decide
  have htEq : pack17 claim - (sOther + (pack17 p0 + pack17 p0)) + 10 * P_PACKED =
      Int.ofNat (u0 + 256 ^ 17 * (u1 + 256 ^ 17 * u2)) := by
    rw [sc_pack17_eq_nat claim hc, sc_pack17_eq_nat p0 h0, hsEq, h10P]
    have hnat : ∀ (B : Nat),
        (u0 + B * (u1 + B * u2)) + ((s0 + B * (s1 + B * s2)) +
          ((p0.c0.toNat + B * (p0.c1.toNat + B * p0.c2.toNat)) +
           (p0.c0.toNat + B * (p0.c1.toNat + B * p0.c2.toNat)))) =
        (claim.c0.toNat + B * (claim.c1.toNat + B * claim.c2.toNat)) +
        (10 * PNat + B * (10 * PNat + B * (10 * PNat))) := fun B => by
      dsimp only [u0, u1, u2]
      have ha : claim.c0.toNat + 10 * PNat - (s0 + 2 * p0.c0.toNat) + (s0 + (p0.c0.toNat + p0.c0.toNat)) = claim.c0.toNat + 10 * PNat := by omega
      have hb : claim.c1.toNat + 10 * PNat - (s1 + 2 * p0.c1.toNat) + (s1 + (p0.c1.toNat + p0.c1.toNat)) = claim.c1.toNat + 10 * PNat := by omega
      have hc' : claim.c2.toNat + 10 * PNat - (s2 + 2 * p0.c2.toNat) + (s2 + (p0.c2.toNat + p0.c2.toNat)) = claim.c2.toNat + 10 * PNat := by omega
      simp only [Nat.mul_add]
      have h1B := congrArg (fun z => B * z) hb; simp only [Nat.mul_add] at h1B
      have h2B := congrArg (fun z => B * (B * z)) hc'; simp only [Nat.mul_add] at h2B; omega
    have hcast := congrArg Int.ofNat (hnat (256 ^ 17))
    simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hcast ⊢
    omega
  have hpb : PackedBound (11 * PNat) (pack17 claim - (sOther + (pack17 p0 + pack17 p0)) + 10 * P_PACKED) :=
    ⟨u0, u1, u2, hu0, hu1, hu2, htEq⟩
  have hpb2p0 := sc_packedBound_add (pack17_packedBound p0 h0) (pack17_packedBound p0 h0)
  have hpbSum := sc_packedBound_add ⟨s0, s1, s2, hs0, hs1, hs2, hsEq⟩ hpb2p0
  have hf2p0 := packedBound_fitsNum (M := PNat + PNat) (by decide) hpb2p0
  have hfSum := packedBound_fitsNum (M := 8 * PNat + (PNat + PNat)) (by decide) hpbSum
  have hnaC := sc_packed_natAbs_lt (by decide) (pack17_packedBound claim hc)
  have hnaSum := sc_packed_natAbs_lt (by decide) hpbSum
  have hpow50 : 256 ^ 50 < 256 ^ 51 := by decide
  have hfSub := sc_fitsNum_sub_of_natAbs (by omega : (pack17 claim).natAbs < 256 ^ 51) (by omega : (sOther + (pack17 p0 + pack17 p0)).natAbs < 256 ^ 51)
  have hf10P : FitsNum (10 * P_PACKED) :=
    packedBound_fitsNum (M := 10 * PNat + 1) (by decide) ⟨10 * PNat, 10 * PNat, 10 * PNat, by omega, by omega, by omega, h10P⟩
  have hfT := packedBound_fitsNum (M := 11 * PNat) (by decide) hpb
  have hunp : unpack17 (pack17 claim - (sOther + (pack17 p0 + pack17 p0)) + 10 * P_PACKED) =
      EF3.sub claim (EF3.add (unpack17 sOther) (EF3.add p0 p0)) := by
    have h11Plt : 11 * PNat < 256 ^ 17 := by decide
    rw [htEq, hsEq, unpack17_of_packed (by omega) (by omega) (by omega),
        unpack17_of_packed (by omega) (by omega) (by omega)]
    unfold EF3.sub EF3.add fSub fAdd
    have hSub : ∀ (c x : Int) (sn : Nat) (hc' : FpCanon c) (hx' : FpCanon x) (hsn : sn < 8 * PNat),
        Int.ofNat (c.toNat + 10 * PNat - (sn + 2 * x.toNat)) % P = (c - (Int.ofNat sn % P + (x + x) % P) % P + P) % P := by
      intro c x sn hc' hx' hsn
      have hcn := fpCanon_toNat_lt hc'; have hxn := fpCanon_toNat_lt hx'
      have h1 : c.toNat + 10 * PNat - (sn + 2 * x.toNat) + (sn + 2 * x.toNat) = c.toNat + 10 * PNat := by omega
      have h2 := congrArg Int.ofNat h1
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at h2
      rw [Int.toNat_of_nonneg hc'.1, Int.toNat_of_nonneg hx'.1, show (PNat : Int) = P from rfl] at h2
      have h3 : Int.ofNat (c.toNat + 10 * PNat - (sn + 2 * x.toNat)) = c - Int.ofNat sn - 2 * x + 10 * P := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [h3, Int.add_emod _ (10 * P), show (10 * P) % P = 0 by unfold P pGoldilocks; decide, Int.add_zero, Int.emod_emod]
      have haL : ∀ a b : Int, (a % P + b) % P = (a + b) % P := fun a b => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      have haR : ∀ a b : Int, (a + b % P) % P = (a + b) % P := fun a b => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      rw [Int.add_emod_right, Int.sub_emod c ((Int.ofNat sn % P + (x + x) % P) % P), Int.emod_emod, ← Int.sub_emod,
          Int.sub_emod c (Int.ofNat sn % P + (x + x) % P), haL, haR, ← Int.sub_emod]
      congr 1; omega
    congr 1
    · exact hSub claim.c0 p0.c0 s0 hc.1 h0.1 hs0
    · exact hSub claim.c1 p0.c1 s1 hc.2.1 h0.2.1 hs1
    · exact hSub claim.c2 p0.c2 s2 hc.2.2 h0.2.2 hs2
  exact ⟨hf2p0, hfSum, hfSub, hf10P, hfT, hpb, hunp⟩

private theorem fn70_round_tail (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (n : Nat) (stNext tailMsg chalsNext : ByteArray) (claim p0 r : EF3) (pTail : List EF3)
    (sF hF : Int) (rest altOut : List ByteArray)
    (hn1 : 1 ≤ n) (hnLe : n ≤ 64) (hclaim : claim.canonical) (hp0C : p0.canonical) (hrC : r.canonical)
    (hsFB8 : PackedBound (8 * PNat) sF) (hhFB : PackedBound (PNat + 3 * PNat * PNat) hF)
    (huSF_eq : unpack17 sF = sumEF3 pTail) (huHF_eq : unpack17 hF = hornerEF3 r pTail) :
    let claimNext := scDeg8RoundSpec claim p0 pTail r
    RunsTo 146
      { ops := m2v2FnOps_70, ip := 74, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum hF :: encodeScriptNum sF ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 stNext :: tailMsg :: encodeScriptNum (pack17 claim) :: encodeScriptNum (Int.ofNat n) :: rest,
        altStack := encodeScriptNum (pack17 p0) :: chalsNext :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_70, ip := 120, codeSep := cs,
        stack := encodeBool (n - 1 == 0) :: encodeScriptNum (pack17 claimNext) :: stNext :: tailMsg ::
                 encodeScriptNum (Int.ofNat (n - 1)) :: rest,
        altStack := chalsNext :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk1 := m2v2_lk_small htbl 1 0x01 m2v2FnBody_47 (mv3_enc_small 1 (by decide) (by decide)) m2v2FnLookup_47
  have hlk29 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_69
  have ⟨hf2p0, hfSum, hfSub, hf10P, hfP1T, hpbP1T, hunpP1T⟩ := scDeg9_p1_algebra claim p0 sF hclaim hp0C hsFB8
  have hfp0 := packedBound_fitsNum (M := PNat) (by decide) (pack17_packedBound p0 hp0C)
  have hfCl := packedBound_fitsNum (M := PNat) (by decide) (pack17_packedBound claim hclaim)
  have hfSF := packedBound_fitsNum (M := 8 * PNat) (by decide) hsFB8
  let p1 := EF3.sub claim (EF3.add (sumEF3 pTail) (EF3.add p0 p0))
  have hp1C : p1.canonical := sc_ef3_sub_canon _ _
  rcases hpbP1T with ⟨q0, q1, q2, hq0, hq1, hq2, hqEq⟩
  have h11Plt : 11 * PNat < 128 * 256 ^ 16 := by decide
  have hqUnp : ⟨Int.ofNat q0 % P, Int.ofNat q1 % P, Int.ofNat q2 % P⟩ = p1 := by
    rw [show p1 = EF3.sub claim (EF3.add (unpack17 sF) (EF3.add p0 p0)) by rw [huSF_eq],
        ← hunpP1T, hqEq, unpack17_of_packed (by omega) (by omega) (by omega)]
  have hC1 : RunsTo 39
      { ops := m2v2FnOps_70, ip := 74, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum hF :: encodeScriptNum sF ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 stNext :: tailMsg :: encodeScriptNum (pack17 claim) :: encodeScriptNum (Int.ofNat n) :: rest,
        altStack := encodeScriptNum (pack17 p0) :: chalsNext :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_70, ip := 90, codeSep := cs,
        stack := encodeScriptNum (pack17 p1) :: encodeScriptNum hF ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 stNext :: tailMsg :: encodeScriptNum (Int.ofNat n) :: rest,
        altStack := encodeScriptNum (pack17 p0) :: chalsNext :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+23+0)))))))))))))))) (by decide)
    apply rt_drop hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 74 (by decide) (by decide)]; rfl)
    apply rt_swap hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 75 (by decide) (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 76 (by decide) (by decide)]; rfl)
    apply rt_dup hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 77 (by decide) (by decide)]; rfl)
    apply rt_toAlt hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 78 (by decide) (by decide)]; rfl)
    apply rt_dup hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 79 (by decide) (by decide)]; rfl)
    apply rt_add hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 80 (by decide) (by decide)]; rfl) hfp0 hfp0 hf2p0
    apply rt_add hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 81 (by decide) (by decide)]; rfl) hfSF hf2p0 hfSum
    apply rt_smallInt 7 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 82 (by decide) (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 83 (by decide) (by decide)]; rfl) (fitsNum_small 7 (by decide)) rfl
    apply rt_swap hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 84 (by decide) (by decide)]; rfl)
    apply rt_sub hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 85 (by decide) (by decide)]; rfl) hfCl hfSum hfSub
    apply rt_push (.direct 43) _ hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 86 (by decide) (by decide)]; rfl) (by decide) (by decide); rw [sc_p10Bytes_eq]
    apply rt_add hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 87 (by decide) (by decide)]; rfl) hfSub hf10P hfP1T
    apply rt_smallInt 1 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 88 (by decide) (by decide)]; rfl)
    apply rt_invoke cert_m2v2_fn47_CANON17 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 89 (by decide) (by decide)]; rfl) hlk1 decode_m2v2FnBody_47
      ⟨hcfg, rfl, rfl, rfl, q0, q1, q2, _, by omega, by omega, by omega, by rw [hqEq], by rw [hqUnp]⟩
    exact runsTo_refl _
  rcases hhFB with ⟨h0, h1, h2, hh0, hh1, hh2, hhFEq⟩
  have hB128 : PNat + 3 * PNat * PNat < 128 * 256 ^ 16 := by decide
  have huHFEq : ⟨Int.ofNat h0 % P, Int.ofNat h1 % P, Int.ofNat h2 % P⟩ = hornerEF3 r pTail := by
    rw [← huHF_eq, hhFEq, unpack17_of_packed (by omega) (by omega) (by omega)]
  have hTailHCanon : (hornerEF3 r pTail).canonical := by
    cases pTail with | nil => exact sc_ef3_zero_canon | cons _ _ => exact sc_ef3_add_canon _ _
  have hmul1B := sc_mulCol17Pk_packedBound r (hornerEF3 r pTail) hrC hTailHCanon
  let m1 := mulCol17Pk (colsk r) (hornerEF3 r pTail) + pack17 p1
  have hm1B : PackedBound (PNat + 3 * PNat * PNat) m1 := sc_packedBound_mono (by omega) (sc_packedBound_add hmul1B (pack17_packedBound p1 hp1C))
  have hm1Unp : unpack17 m1 = EF3.add p1 (EF3.mul r (hornerEF3 r pTail)) := by
    rw [sc_unpack17_add hmul1B (pack17_packedBound p1 hp1C) (by decide), unpack17_mulCol17Pk r _ hrC hTailHCanon, sc_unpack17_pack17 hp1C]
    unfold EF3.add fAdd; simp only [Int.add_comm]
  rcases hm1B with ⟨m10, m11, m12, hm10, hm11, hm12, hm1Eq⟩
  have hm1Unp' : ⟨Int.ofNat m10 % P, Int.ofNat m11 % P, Int.ofNat m12 % P⟩ = EF3.add p1 (EF3.mul r (hornerEF3 r pTail)) := by
    rw [← hm1Unp, hm1Eq, unpack17_of_packed (by omega) (by omega) (by omega)]
  let e1 := EF3.add p1 (EF3.mul r (hornerEF3 r pTail))
  have he1C : e1.canonical := sc_ef3_add_canon _ _
  have hmul2B := sc_mulCol17Pk_packedBound r e1 hrC he1C
  let m2 := mulCol17Pk (colsk r) e1 + pack17 p0
  have hm2B : PackedBound (PNat + 3 * PNat * PNat) m2 := sc_packedBound_mono (by omega) (sc_packedBound_add hmul2B (pack17_packedBound p0 hp0C))
  have hm2Unp : unpack17 m2 = scDeg8RoundSpec claim p0 pTail r := by
    rw [sc_unpack17_add hmul2B (pack17_packedBound p0 hp0C) (by decide), unpack17_mulCol17Pk r e1 hrC he1C, sc_unpack17_pack17 hp0C]
    unfold WhirD13V2Spec.scDeg8RoundSpec
    simp only [hornerEF3]
    change EF3.add (EF3.mul r e1) p0 = EF3.add p0 (EF3.mul r e1)
    cases EF3.mul r e1; cases p0; unfold EF3.add fAdd; simp only [Int.add_comm]
  rcases hm2B with ⟨m20, m21, m22, hm20, hm21, hm22, hm2Eq⟩
  have hm2Unp' : ⟨Int.ofNat m20 % P, Int.ofNat m21 % P, Int.ofNat m22 % P⟩ = scDeg8RoundSpec claim p0 pTail r := by
    rw [← hm2Unp, hm2Eq, unpack17_of_packed (by omega) (by omega) (by omega)]
  let claimNext := scDeg8RoundSpec claim p0 pTail r
  have hC2 : RunsTo 94
      { ops := m2v2FnOps_70, ip := 90, codeSep := cs,
        stack := encodeScriptNum (pack17 p1) :: encodeScriptNum hF ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 stNext :: tailMsg :: encodeScriptNum (Int.ofNat n) :: rest,
        altStack := encodeScriptNum (pack17 p0) :: chalsNext :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_70, ip := 107, codeSep := cs,
        stack := encodeScriptNum (pack17 claimNext) :: stNext :: tailMsg :: encodeScriptNum (Int.ofNat n) :: rest,
        altStack := chalsNext :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hfp1 := packedBound_fitsNum (M := PNat) (by decide) (pack17_packedBound p1 hp1C)
    have hfmul1 := packedBound_fitsNum (M := 3 * PNat * PNat) (by decide) hmul1B
    have hfm1 := packedBound_fitsNum (M := PNat + 3 * PNat * PNat) (by decide) ⟨m10, m11, m12, hm10, hm11, hm12, hm1Eq⟩
    have hfmul2 := packedBound_fitsNum (M := 3 * PNat * PNat) (by decide) hmul2B
    have hfm2 := packedBound_fitsNum (M := PNat + 3 * PNat * PNat) (by decide) ⟨m20, m21, m22, hm20, hm21, hm22, hm2Eq⟩
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+27+(1+(1+(1+27+(1+(1+(1+(1+23+0))))))))))))))))) (by decide)
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 90 (by decide) (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 91 (by decide) (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 92 (by decide) (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 93 (by decide) (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 94 (by decide) (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 95 (by decide) (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 96 (by decide) (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 97 (by decide) (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 98 (by decide) (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn69_MUL_COL17_PK hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 99 (by decide) (by decide)]; rfl) hlk29 decode_m2v2FnBody_69
      ⟨hcfg, rfl, rfl, rfl, r, h0, h1, h2, _, hrC, by omega, by omega, by omega, by rw [hhFEq], rfl⟩
    rw [huHFEq]
    apply rt_add hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 100 (by decide) (by decide)]; rfl) hfp1 hfmul1 (by rw [Int.add_comm]; exact hfm1)
    rw [Int.add_comm (pack17 p1)]
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 101 (by decide) (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn69_MUL_COL17_PK hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 102 (by decide) (by decide)]; rfl) hlk29 decode_m2v2FnBody_69
      ⟨hcfg, rfl, rfl, rfl, r, m10, m11, m12, _, hrC, by omega, by omega, by omega, by exact congrArg (fun z => encodeScriptNum z :: _) hm1Eq, rfl⟩
    rw [hm1Unp']
    apply rt_fromAlt hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 103 (by decide) (by decide)]; rfl)
    apply rt_add hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 104 (by decide) (by decide)]; rfl) hfmul2 hfp0 hfm2
    apply rt_smallInt 1 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 105 (by decide) (by decide)]; rfl)
    apply rt_invoke cert_m2v2_fn47_CANON17 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 106 (by decide) (by decide)]; rfl) hlk1 decode_m2v2FnBody_47
      ⟨hcfg, rfl, rfl, rfl, m20, m21, m22, _, by omega, by omega, by omega, by exact congrArg (fun z => encodeScriptNum z :: _) hm2Eq, by rw [hm2Unp']⟩
    exact runsTo_refl _
  have hD : RunsTo 13
      { ops := m2v2FnOps_70, ip := 107, codeSep := cs,
        stack := encodeScriptNum (pack17 claimNext) :: stNext :: tailMsg :: encodeScriptNum (Int.ofNat n) :: rest,
        altStack := chalsNext :: altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_70, ip := 120, codeSep := cs,
        stack := encodeBool (n - 1 == 0) :: encodeScriptNum (pack17 claimNext) :: stNext :: tailMsg ::
                 encodeScriptNum (Int.ofNat (n - 1)) :: rest,
        altStack := chalsNext :: altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have h1sub : Int.ofNat n - 1 = Int.ofNat (n - 1) := by simp only [Int.ofNat_eq_natCast]; omega
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))) (by decide)
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 107 (by decide) (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 108 (by decide) (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_1sub hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 109 (by decide) (by decide)]; rfl) (fitsNum_small n (by omega)) (by rw [h1sub]; exact fitsNum_small (n - 1) (by omega))
    rw [h1sub]
    apply rt_dup hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 110 (by decide) (by decide)]; rfl)
    apply rt_not hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 111 (by decide) (by decide)]; rfl) (fitsNum_small (n - 1) (by omega))
    rw [sc_encodeNotInt_nat]
    apply rt_toAlt hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 112 (by decide) (by decide)]; rfl)
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 113 (by decide) (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 114 (by decide) (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 115 (by decide) (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 116 (by decide) (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 117 (by decide) (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 118 (by decide) (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_fromAlt hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c2 119 (by decide) (by decide)]; rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hC1 hC2) hD)

set_option maxRecDepth 2000 in
private theorem fn70_round (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (n : Nat) (st tailMsg chals : ByteArray) (claim : EF3) (w : M2V2ScDeg9Witness) (rest altOut : List ByteArray)
    (hn1 : 1 ≤ n) (hnLe : n ≤ 64) (hstSz : st.size ≤ 64) (hclaim : claim.canonical)
    (hvalid : (m2v2ScDeg9Step st claim chals w).1) :
    let (_, (stNext, claimNext, chalsNext)) := m2v2ScDeg9Step st claim chals w
    RunsTo (968 + 39 * (w.sqzK + 1))
      { ops := m2v2FnOps_70, ip := 5, codeSep := cs,
        stack := encodeScriptNum (pack17 claim) :: st :: (w.msg216 ++ tailMsg) ::
                 encodeScriptNum (Int.ofNat n) :: rest,
        altStack := chals :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_70, ip := 120, codeSep := cs,
        stack := encodeBool (n - 1 == 0) :: encodeScriptNum (pack17 claimNext) :: stNext :: tailMsg ::
                 encodeScriptNum (Int.ofNat (n - 1)) :: rest,
        altStack := chalsNext :: altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  rcases hvalid with ⟨hmsgSz, hp0C, htailC, hsqzAcc, hchSz⟩
  have hlk4 := m2v2_lk_small htbl 4 0x04 m2v2FnBody_50 (mv3_enc_small 4 (by decide) (by decide)) m2v2FnLookup_50
  have hlk7 := m2v2_lk_small htbl 7 0x07 m2v2FnBody_53 (mv3_enc_small 7 (by decide) (by decide)) m2v2FnLookup_53
  have hlk17 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_62
  have hlk18 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_63
  let stObs := obsSpec st w.msg216
  have hstObsSz : stObs.size = 32 := sha256_size _
  let stNext := (sqzEfIter w.sqzK stObs).1
  let r := (sqzEfIter w.sqzK stObs).2
  have hrC : r.canonical := sqzEfIter_canonical w.sqzK stObs hsqzAcc
  let chalsNext := chals ++ encodeEF3_24 r
  let p0 := decodeEF3_24 (w.msg216.extract 0 24)
  let tail192 := w.msg216.extract 24 216
  have htail192Sz : tail192.size = 192 := by rw [ba_size_extract _ 24 216 (by omega)]; omega
  have htailExt : ∀ i < 8, tail192.extract (24 * i) (24 * (i + 1)) = w.msg216.extract (24 * (i + 1)) (24 * (i + 2)) := fun i hi => by
    have h := ba_extract_extract w.msg216 24 216 (24 * i) 24 (by omega) (by omega)
    rw [show 24 + 24 * i = 24 * (i + 1) by omega, show 24 * i + 24 = 24 * (i + 1) by omega,
        show 24 * (i + 1) + 24 = 24 * (i + 2) by omega] at h; exact h
  have htailCan : ∀ i < 8, (decodeEF3_24 (tail192.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    rw [htailExt i hi]; exact htailC i hi
  have hA1 : RunsTo (47 + 39 * (w.sqzK + 1))
      { ops := m2v2FnOps_70, ip := 5, codeSep := cs,
        stack := encodeScriptNum (pack17 claim) :: st :: (w.msg216 ++ tailMsg) :: encodeScriptNum (Int.ofNat n) :: rest,
        altStack := chals :: altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_70, ip := 31, codeSep := cs,
        stack := encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 ::
                 stNext :: tailMsg :: w.msg216 :: encodeScriptNum (pack17 claim) :: encodeScriptNum (Int.ofNat n) :: rest,
        altStack := chalsNext :: altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+(1+39*(w.sqzK+1)))+(1+(1+(1+(1+(1+(1+(1+(1+20+(1+(1+(1+(1+0)))))))))))))))))))))))))) (by omega)
    apply rt_smallInt 2 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 5 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 6 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 7 (by decide)]; rfl) (by decide) (by decide); rw [sc_enc_216]
    apply rt_split hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 8 (by decide)]; rfl) (fitsNum_small 216 (by decide)) (by rw [sc_ba_size_append, hmsgSz]; omega)
    rw [show (w.msg216 ++ tailMsg).extract 0 216 = w.msg216 by rw [← hmsgSz]; exact sc_ba_extract_append_left w.msg216 tailMsg,
        show (w.msg216 ++ tailMsg).extract 216 (w.msg216 ++ tailMsg).size = tailMsg by rw [← hmsgSz]; exact sc_ba_extract_append_right w.msg216 tailMsg]
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 9 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 10 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 11 (by decide)]; rfl) (by decide) (by decide)
    apply rt_cat hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 12 (by decide)]; rfl) (by change (st ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [sc_ba_size_append]; change st.size + 1 ≤ 10000; omega)
    apply rt_smallInt 2 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 13 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 14 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    apply rt_cat hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 15 (by decide)]; rfl) (by change ((st ++ ByteArray.mk #[0x00]) ++ w.msg216).size ≤ 10000; rw [sc_ba_size_append, sc_ba_size_append, hmsgSz]; change st.size + 1 + 216 ≤ 10000; omega)
    apply rt_sha256 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 16 (by decide)]; rfl)
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 17 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn63_SQZ_EF hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 18 (by decide)]; rfl) hlk18 decode_m2v2FnBody_63
      ⟨hcfg, rfl, rfl, w.sqzK, stObs, _, by rw [hstObsSz]; decide, hsqzAcc, rfl, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 19 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 20 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 21 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 22 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 23 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 24 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 25 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn62_PK_EF hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 26 (by decide)]; rfl) hlk17 decode_m2v2FnBody_62
      ⟨hcfg, rfl, rfl, rfl, r, _, hrC, rfl, rfl⟩
    apply rt_fromAlt hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 27 (by decide)]; rfl)
    apply rt_swap hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 28 (by decide)]; rfl)
    apply rt_cat hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 29 (by decide)]; rfl) hchSz
    apply rt_toAlt hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 30 (by decide)]; rfl)
    exact runsTo_refl _
  have hA2 : RunsTo 87
      { ops := m2v2FnOps_70, ip := 31, codeSep := cs,
        stack := encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 ::
                 stNext :: tailMsg :: w.msg216 :: encodeScriptNum (pack17 claim) :: encodeScriptNum (Int.ofNat n) :: rest,
        altStack := chalsNext :: altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_70, ip := 45, codeSep := cs,
        stack := tail192 :: encodeScriptNum 0 :: encodeScriptNum 0 ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 stNext :: tailMsg :: encodeScriptNum (pack17 claim) :: encodeScriptNum (Int.ofNat n) :: rest,
        altStack := encodeScriptNum (pack17 p0) :: chalsNext :: altOut, controlStack := .loop 44 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+43+(1+(1+(1+(1+(1+(1+(1+30+(1+(1+(1+(1+1))))))))))))) (by decide)
    apply rt_smallInt 7 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 31 (by decide)]; rfl)
    apply rt_invoke cert_m2v2_fn53_COLSK hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 32 (by decide)]; rfl) hlk7 decode_m2v2FnBody_53
      ⟨hcfg, rfl, rfl, rfl, r, _, hrC, rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 33 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 34 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 35 (by decide)]; rfl) (by decide) (by decide); rw [m2v2_enc_24]
    apply rt_split hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 36 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by omega)
    rw [hmsgSz]
    apply rt_swap hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 37 (by decide)]; rfl)
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 38 (by decide)]; rfl)
    apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 39 (by decide)]; rfl) hlk4 decode_m2v2FnBody_50
      ⟨hcfg, rfl, rfl, rfl, w.msg216.extract 0 24, _, by rw [ba_size_extract _ 0 24 (by omega)]; omega, hp0C, rfl, rfl⟩
    apply rt_toAlt hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 40 (by decide) (by decide)]; rfl)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 41 (by decide) (by decide)]; rfl) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 42 (by decide) (by decide)]; rfl) (by decide) (by decide)
    apply rt_rot hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c1 43 (by decide) (by decide)]; rfl)
    exact runsTo_begin _ rfl hact (by dsimp only; rw [m2v2FnOps_70_size]; omega) (by dsimp only; rw [fn70_c1 44 (by decide) (by decide)]; rfl)
  have hIn := fn70_inner_loop tx idx cfg hcfg fn htbl cs ctrl hact r hrC
    (stNext :: tailMsg :: encodeScriptNum (pack17 claim) :: encodeScriptNum (Int.ofNat n) :: rest)
    (encodeScriptNum (pack17 p0) :: chalsNext :: altOut)
    8 tail192 0 0 1 (by decide) (by decide) (by omega) htailCan (sc_packedBound_zero 1 (by decide)) (by decide) (sc_packedBound_zero _ (by decide))
  have hProps := scDeg9InnerAcc_props r hrC tail192 8 0 0 1 (by omega) htailCan
    (sc_packedBound_zero 1 (by decide)) (sc_packedBound_zero _ (by decide)) (by decide)
  have hsFB8 : PackedBound (8 * PNat) (scDeg9InnerAcc r tail192 8 (0, 0)).1 := by
    have hgen : ∀ k (buf : ByteArray), 24 * k ≤ buf.size →
        (∀ i < k, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) →
        ∀ s0 h0 M, (∃ a0 a1 a2, a0 ≤ M ∧ a1 ≤ M ∧ a2 ≤ M ∧ s0 = Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) →
        ∃ b0 b1 b2, b0 ≤ M + k * (PNat - 1) ∧ b1 ≤ M + k * (PNat - 1) ∧ b2 ≤ M + k * (PNat - 1) ∧
          (scDeg9InnerAcc r buf k (s0, h0)).1 = Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) := by
      intro k; induction k with
      | zero => intro _ _ _ s0 _ M ⟨a0, a1, a2, h1, h2, h3, h4⟩; exact ⟨a0, a1, a2, by omega, by omega, by omega, h4⟩
      | succ j ihj =>
        intro buf hsz hcan s0 h0 M ⟨a0, a1, a2, h1, h2, h3, h4⟩
        let e := decodeEF3_24 (buf.extract (24 * j) (24 * (j + 1)))
        have ⟨e0, e1, e2, he0, he1, he2, heEq⟩ := pack17_packedBound e (hcan j (by omega))
        have hadd : s0 + pack17 e = Int.ofNat ((a0 + e0) + 256 ^ 17 * ((a1 + e1) + 256 ^ 17 * (a2 + e2))) := by
          rw [h4, heEq]
          have hnat : ∀ B : Nat, (a0 + B * (a1 + B * a2)) + (e0 + B * (e1 + B * e2)) =
              (a0 + e0) + B * ((a1 + e1) + B * (a2 + e2)) := fun B => by simp only [Nat.mul_add, Nat.add_mul]; omega
          simpa only [Int.ofNat_eq_natCast, Int.natCast_add] using congrArg Int.ofNat (hnat (256 ^ 17))
        obtain ⟨b0, b1, b2, hb0, hb1, hb2, hEq⟩ := ihj buf (by omega) (fun i hi => hcan i (by omega))
          (s0 + pack17 e) _ (M + (PNat - 1)) ⟨a0 + e0, a1 + e1, a2 + e2, by omega, by omega, by omega, hadd⟩
        refine ⟨b0, b1, b2, ?_, ?_, ?_, hEq⟩ <;> (rw [Nat.succ_mul]; omega)
    obtain ⟨b0, b1, b2, hb0, hb1, hb2, hEq⟩ := hgen 8 tail192 (by omega) htailCan 0 0 0 ⟨0, 0, 0, by omega, by omega, by omega, rfl⟩
    have hPpos : 0 < PNat := by unfold PNat; decide
    exact ⟨b0, b1, b2, by omega, by omega, by omega, hEq⟩
  have huSF_eq : unpack17 (scDeg9InnerAcc r tail192 8 (0, 0)).1 = sumEF3 (decodeEF3List tail192 8) := by
    have h1 := hProps.2.2.1; rw [sc_unpack17_zero] at h1; rw [h1]
    have hc : (sumEF3 (decodeEF3List tail192 8)).canonical := sc_ef3_add_canon _ _
    cases hs : sumEF3 (decodeEF3List tail192 8) with | mk c0 c1 c2 =>
    rw [hs] at hc; unfold EF3.add EF3.zero fAdd; simp only [Int.add_zero, EF3.mk.injEq]
    exact ⟨Int.emod_eq_of_lt hc.1.1 hc.1.2, Int.emod_eq_of_lt hc.2.1.1 hc.2.1.2, Int.emod_eq_of_lt hc.2.2.1 hc.2.2.2⟩
  have huHF_eq : unpack17 (scDeg9InnerAcc r tail192 8 (0, 0)).2 = hornerEF3 r (decodeEF3List tail192 8) := by
    have h2 := hProps.2.2.2; rw [sc_unpack17_zero] at h2; rw [h2, hornerEF3_eq_foldr]
  have hTail := fn70_round_tail tx idx cfg hcfg fn htbl cs ctrl hact n stNext tailMsg chalsNext claim p0 r
    (decodeEF3List tail192 8) (scDeg9InnerAcc r tail192 8 (0, 0)).1 (scDeg9InnerAcc r tail192 8 (0, 0)).2
    rest altOut hn1 hnLe hclaim hp0C hrC hsFB8 hProps.2.1 huSF_eq huHF_eq
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans (runsTo_trans hA1 hA2) hIn) hTail)

private theorem fn70_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (tailMsg : ByteArray) (rest altOut : List ByteArray) :
    ∀ (ws : List M2V2ScDeg9Witness) (st chals : ByteArray) (claim : EF3),
      1 ≤ ws.length → ws.length ≤ 64 → st.size ≤ 64 → claim.canonical →
      let (ok, (st', claim', chals'), runCost) := m2v2ScDeg9Spec ws st claim chals
      ok →
      RunsTo runCost
        { ops := m2v2FnOps_70, ip := 5, codeSep := cs,
          stack := encodeScriptNum (pack17 claim) :: st :: (m2v2ScDeg9Stream ws ++ tailMsg) ::
                   encodeScriptNum (Int.ofNat ws.length) :: rest,
          altStack := chals :: altOut, controlStack := .loop 4 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_70, ip := 121, codeSep := cs,
          stack := encodeScriptNum (pack17 claim') :: st' :: tailMsg ::
                   encodeScriptNum (Int.ofNat 0) :: rest,
          altStack := chals' :: altOut, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 4 false :: ctrl) = true := by simp [executionIsActive, hact]
  intro ws
  induction ws with
  | nil => intro _ _ _ h1; simp at h1
  | cons w ws ih =>
    intro st chals claim _ hle hstSz hclaim hok
    unfold m2v2ScDeg9Spec at hok ⊢; dsimp only at hok ⊢
    rcases hok with ⟨hok1, hokRest⟩
    have hassoc : m2v2ScDeg9Stream (w :: ws) ++ tailMsg = w.msg216 ++ (m2v2ScDeg9Stream ws ++ tailMsg) := by
      simp only [m2v2ScDeg9Stream]; apply ba_ext; simp only [ba_data_append, Array.append_assoc]
    have hR := fn70_round tx idx cfg hcfg fn htbl cs (.loop 4 false :: ctrl) hactL
      (w :: ws).length st (m2v2ScDeg9Stream ws ++ tailMsg) chals claim w rest altOut
      (by simp) hle hstSz hclaim hok1
    dsimp only at hR; rw [← hassoc] at hR
    cases ws with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, m2v2ScDeg9Stream,
                 m2v2ScDeg9Spec, Nat.add_zero] at hR ⊢
      have hbaE : ByteArray.empty ++ tailMsg = tailMsg := by apply ba_ext; simp [ba_data_append, ByteArray.empty, ByteArray.emptyWithCapacity]; rfl
      rw [hbaE] at hR
      refine rt_cast_cost (c1 := 968 + 39 * (w.sqzK + 1) + 1) (by omega) (runsTo_trans hR ?_)
      exact runsTo_until_exit _ 4 ctrl (encodeBool true) _ rfl hact (by dsimp only; rw [m2v2FnOps_70_size]; omega) (by dsimp only; rw [fn70_c3 120 (by decide) (by decide)]; rfl) rfl rfl (by decide)
    | cons w2 ws' =>
      have hlenSub : (w :: w2 :: ws').length - 1 = (w2 :: ws').length := rfl
      have hbeq : ((w :: w2 :: ws').length - 1 == 0) = false := by rw [hlenSub]; rfl
      rw [hbeq, hlenSub] at hR
      have hst1Sz : (m2v2ScDeg9Step st claim chals w).2.1.size ≤ 64 := by
        dsimp only [m2v2ScDeg9Step]; rw [sc_sqzEfIter_size]; decide
      have hcl1C : (m2v2ScDeg9Step st claim chals w).2.2.1.canonical := sc_ef3_add_canon _ _
      have hle' : (w2 :: ws').length ≤ 64 := by simp only [List.length_cons] at hle ⊢; omega
      have hrec := ih (m2v2ScDeg9Step st claim chals w).2.1
        (m2v2ScDeg9Step st claim chals w).2.2.2
        (m2v2ScDeg9Step st claim chals w).2.2.1
        (by simp) hle' hst1Sz hcl1C hokRest
      have hCont := runsTo_until_continue
        { ops := m2v2FnOps_70, ip := 120, codeSep := cs,
          stack := encodeBool false :: encodeScriptNum (pack17 (m2v2ScDeg9Step st claim chals w).2.2.1) ::
                   (m2v2ScDeg9Step st claim chals w).2.1 :: (m2v2ScDeg9Stream (w2 :: ws') ++ tailMsg) ::
                   encodeScriptNum (Int.ofNat (w2 :: ws').length) :: rest,
          altStack := (m2v2ScDeg9Step st claim chals w).2.2.2 :: altOut,
          controlStack := .loop 4 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        4 ctrl (encodeBool false) _ rfl hact (by dsimp only; rw [m2v2FnOps_70_size]; omega)
        (by dsimp only; rw [fn70_c3 120 (by decide) (by decide)]; rfl) rfl rfl (by decide)
      dsimp only [m2v2ScDeg9Step] at hCont hrec ⊢
      exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hR hCont) hrec)

/-- **Certified `m2v2FnBody_70` (`SC_DEG9`, `0x1d`, `127 ops`):**
    verifies multi-round degree-9 BLAKE3-v2 AIR zero-check sumcheck at exact cost `36 + runCost`! -/
theorem cert_m2v2_fn70_SC_DEG9 :
    FnSpec m2v2FnOps_70 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (ws : List M2V2ScDeg9Witness) (st tailMsg : ByteArray) (claim : EF3) (rest : List ByteArray),
        1 ≤ ws.length ∧ ws.length ≤ 64 ∧ st.size ≤ 64 ∧ claim.canonical ∧
        let (ok, (st', claim', chals'), runCost) := m2v2ScDeg9Spec ws st claim ByteArray.empty
        ok ∧ cost = 36 + runCost ∧
        sin = encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 ::
              st :: (m2v2ScDeg9Stream ws ++ tailMsg) :: encodeScriptNum (Int.ofNat ws.length) :: rest ∧
        sout = chals' :: encodeScriptNum claim'.c2 :: encodeScriptNum claim'.c1 :: encodeScriptNum claim'.c0 ::
               st' :: tailMsg :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, ws, st, tailMsg, claim, rest, hn1, hn64, hstSz, hclaim, hok, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hlk12 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_12
  have hlk6 := m2v2_lk_small htbl 6 0x06 m2v2FnBody_52 (mv3_enc_small 6 (by decide) (by decide)) m2v2FnLookup_52
  have hPre : RunsTo 11
      { ops := m2v2FnOps_70, ip := 0, codeSep := cs,
        stack := encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 ::
                 st :: (m2v2ScDeg9Stream ws ++ tailMsg) :: encodeScriptNum (Int.ofNat ws.length) :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_70, ip := 5, codeSep := cs,
        stack := encodeScriptNum (pack17 claim) :: st :: (m2v2ScDeg9Stream ws ++ tailMsg) ::
                 encodeScriptNum (Int.ofNat ws.length) :: rest,
        altStack := ByteArray.empty :: altOut, controlStack := .loop 4 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+6+(1+(1+1)))) (by decide)
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 0 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn12_PACK17_3 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 1 (by decide)]; rfl) hlk12 decode_m2v2FnBody_12
      ⟨hcfg, rfl, rfl, rfl, claim, _, hclaim, rfl, rfl⟩
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 2 (by decide)]; rfl) (by decide) (by decide)
    apply rt_toAlt hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c0 3 (by decide)]; rfl)
    exact runsTo_begin _ rfl hact (by dsimp only; rw [m2v2FnOps_70_size]; omega) (by dsimp only; rw [fn70_c0 4 (by decide)]; rfl)
  have hL := fn70_loop tx idx cfg hcfg fnOut htbl cs ctrl hact tailMsg rest altOut ws st ByteArray.empty claim hn1 hn64 hstSz hclaim hok
  let st' := (m2v2ScDeg9Spec ws st claim ByteArray.empty).2.1.1
  let claim' := (m2v2ScDeg9Spec ws st claim ByteArray.empty).2.1.2.1
  let chals' := (m2v2ScDeg9Spec ws st claim ByteArray.empty).2.1.2.2
  have hcl'C : claim'.canonical := by
    have hgen : ∀ l s c ch, c.canonical → (m2v2ScDeg9Spec l s c ch).2.1.2.1.canonical := by
      intro l; induction l with
      | nil => intro _ _ _ hc; exact hc
      | cons w l' ihl => intro s c ch _; exact ihl _ _ _ (sc_ef3_add_canon _ _)
    exact hgen ws st claim ByteArray.empty hclaim
  rcases pack17_packedBound claim' hcl'C with ⟨x0, x1, x2, hx0, hx1, hx2, hxEq⟩
  have hPlt128 : PNat < 128 * 256 ^ 16 := by decide
  have hUnpEq : ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ = claim' := by
    rw [← sc_unpack17_pack17 hcl'C, hxEq, unpack17_of_packed (by omega) (by omega) (by omega)]
  have hEpi : RunsTo 25
      { ops := m2v2FnOps_70, ip := 121, codeSep := cs,
        stack := encodeScriptNum (pack17 claim') :: st' :: tailMsg :: encodeScriptNum (Int.ofNat 0) :: rest,
        altStack := chals' :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_70, ip := 127, codeSep := cs,
        stack := chals' :: encodeScriptNum claim'.c2 :: encodeScriptNum claim'.c1 :: encodeScriptNum claim'.c0 ::
                 st' :: tailMsg :: rest,
        altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+19+(1+0)))))) (by decide)
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c3 121 (by decide) (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c3 122 (by decide) (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_drop hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c3 123 (by decide) (by decide)]; rfl)
    apply rt_smallInt 6 hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c3 124 (by decide) (by decide)]; rfl)
    apply rt_invoke cert_m2v2_fn52_UNPK_SK hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c3 125 (by decide) (by decide)]; rfl) hlk6 decode_m2v2FnBody_52
      ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, _, by omega, by omega, by omega, by rw [hxEq], by
        have hc0 := congrArg EF3.c0 hUnpEq; have hc1 := congrArg EF3.c1 hUnpEq; have hc2 := congrArg EF3.c2 hUnpEq
        dsimp only at hc0 hc1 hc2; rw [hc0, hc1, hc2]⟩
    apply rt_fromAlt hact (by rw [m2v2FnOps_70_size]; omega) (by rw [fn70_c3 126 (by decide) (by decide)]; rfl)
    exact runsTo_refl _
  rw [m2v2FnOps_70_size]
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hL) hEpi)

/-! ## Section 5: `m2v2FnBody_11` (`MUL_PICK4`, `0x9f`, `9 ops`) & `m2v2FnBody_14` (`SC_DEG2_WRAP`, `0xa2`, `11 ops`) -/

/-- **Certified `m2v2FnBody_11` (`MUL_PICK4`, `0x9f`, `9 ops`):**
    unpacks the 24-byte canonical `EF3` element at stack depth 4 via `UNPF_FAST` (`fn74`)
    and multiplies it by `(a.c2, a.c1, a.c0)` via `MULE` (`fn56`) at exact cost `77`. -/
theorem cert_m2v2_fn11_MUL_PICK4 :
    FnSpec m2v2FnOps_11 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 77 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (x3 b24 : ByteArray) (rest : List ByteArray),
        a.canonical ∧ b24.size = 24 ∧ (decodeEF3_24 b24).canonical ∧
        sin = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: x3 :: b24 :: rest ∧
        let p := EF3.mul a (decodeEF3_24 b24)
        sout = encodeScriptNum p.c2 :: encodeScriptNum p.c1 :: encodeScriptNum p.c0 :: x3 :: b24 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, a, x3, b24, rest, ha, hbSz, hbC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk74 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_74
  have hlk56 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_56
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+16+(1+(1+52+0))))))))) (by decide)
  apply rt_rot hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn74_UNPF_FAST hact (by decide) rfl hlk74 decode_m2v2FnBody_74
    ⟨hcfg, rfl, rfl, rfl, b24, _, hbSz, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn56_MULE hact (by decide) rfl hlk56 decode_m2v2FnBody_56
    ⟨hcfg, htbl, rfl, rfl, rfl, a, decodeEF3_24 b24, _, ha, hbC, rfl, rfl⟩
  exact runsTo_refl _

/-- **Certified `m2v2FnBody_14` (`SC_DEG2_WRAP`, `0xa2`, `11 ops`):**
    rolls `st` from depth `k` (`rollList`), rolls `(claim.c0, claim.c1, claim.c2)` from depth 6,
    invokes `SC_DEG2` (`fn72`), and picks the depth-8 item onto the top of the stack! -/
theorem cert_m2v2_fn14_SC_DEG2_WRAP :
    FnSpec m2v2FnOps_14 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (powLimit : Int) (ws : List M2V2ScDeg2Witness) (st tailMsg pick8 : ByteArray) (claim : EF3)
        (preStk rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ FitsNum powLimit ∧ 1 ≤ ws.length ∧ ws.length ≤ 64 ∧ st.size ≤ 64 ∧ claim.canonical ∧
        let (ok, (st', claim', chals'), runCost) := m2v2ScDeg2Spec powLimit ws st claim ByteArray.empty
        ok ∧ cost = 50 + runCost ∧
        let r' := (m2v2ScDeg2Stream powLimit ws ++ tailMsg) ::
                  encodeScriptNum (Int.ofNat ws.length) :: encodeScriptNum powLimit ::
                  encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: rest
        removeAt k preStk = some (st, r') ∧
        (chals' :: encodeScriptNum claim'.c2 :: encodeScriptNum claim'.c1 :: encodeScriptNum claim'.c0 ::
          st' :: tailMsg :: rest)[8]? = some pick8 ∧
        sin = encodeScriptNum (Int.ofNat k) :: preStk ∧
        sout = pick8 :: chals' :: encodeScriptNum claim'.c2 :: encodeScriptNum claim'.c1 ::
               encodeScriptNum claim'.c0 :: st' :: tailMsg :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, k, powLimit, ws, st, tailMsg, pick8, claim, preStk, rest,
     hfk, hpowFit, hn1, hn64, hstSz, hclaim, hok, hcost, hroll, hpick8, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hlk72 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_72
  apply rt_cast_cost (by omega : 1+(1+(1+(1+(1+(1+(1+(1+((1+(39+(m2v2ScDeg2Spec powLimit ws st claim ByteArray.empty).2.2))+(1+(1+0)))))))))) =
      50 + (m2v2ScDeg2Spec powLimit ws st claim ByteArray.empty).2.2)
  apply rt_roll hcfg hact (by decide) rfl hfk hroll
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn72_SC_DEG2 hact (by decide) rfl hlk72 decode_m2v2FnBody_72
    ⟨hcfg, htbl, rfl, rfl, powLimit, ws, st, tailMsg, claim, rest, hpowFit, hn1, hn64, hstSz, hclaim, hok, rfl, rfl, rfl⟩
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) hpick8
  exact runsTo_refl _

end CashVM.WhirM2Blake3V2Cert
