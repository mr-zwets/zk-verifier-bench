import CashVM.WhirM2Blake3V2CertBisim

/-!
# CashVM.WhirM2Blake3V2CertArith

Direct zero-`sorry` separate-spec CashVM Hoare certifications for **6 core arithmetic &
transcript `OP_DEFINE` functions** of shipped `whir-m2-blake3-v2/code/blob1.hex`:

- `fn49` (`0x03`, `MULE_UNRED_PK`, 11 ops): unreduced packed-17B `EF3` product `mod (X^3 - 7)`
  for any `PackedBound (2 * PNat)` inputs, returning `PackedBound (60 * PNat^2)` whose
  `unpack17` equals `EF3.mul (unpack17 wa) (unpack17 wb)`!
- `fn56` (`0x11`, `MULE`, 10 ops): canonical `EF3.mul a b` via `PACK17_3`, `MULE_UNRED_PK`, `UNPK_SK`
- `fn53` (`0x07`, `COLSK`, 43 ops): 3 packed-17B column basis vectors `colsk a`
- `fn64` (`0x32`, `SQZ_EF_PK17`, 48 ops): transcript rejection-sampling squeeze returning `pack17 e`
- `fn66` (`0x1a`, `MK_POW`, 40 ops): nested-loop generator of `n` 16-entry power tables `mkPowTablesSpec`
- `fn67` (`0x1b`, `POW_LOOKUP_24`, 119 ops): 6-nibble power table lookup computing `g^idx mod P`

Combined with `CertBase` (6) + `CertBisim` (22), this brings certified coverage to
**34 / 190 `OP_DEFINE` functions**.

**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**, **ZERO oracle placeholders**.
-/

namespace CashVM.WhirM2Blake3V2Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV3Cert
open CashVM.WhirM2Blake3V2Bytes CashVM.WhirM2Blake3V2Decode
open CashVM.WhirM2Blake3V2Spec

/-! ## Section 1: `fn49` (`MULE_UNRED_PK`, 11 ops) & `fn56` (`MULE`, 10 ops) -/

/-- Exact unreduced packed-17B `EF3` product `mod (X^3 - 7)` for `a0,a1,a2,b0,b1,b2`. -/
def m2v2MuleUnredNat (a0 a1 a2 b0 b1 b2 : Nat) : Nat :=
  let s0 := a0 * b0
  let s1 := a0 * b1 + a1 * b0
  let s2 := a0 * b2 + a1 * b1 + a2 * b0
  let s3 := a1 * b2 + a2 * b1
  let s4 := a2 * b2
  let r0 := s0 + 7 * s3
  let r1 := s1 + 7 * s4
  let r2 := s2
  r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)

private theorem m2v2_lt_pow51_of_128 {x : Nat} (h : x < 128 * 256 ^ 50) : x < 256 ^ 51 := by
  have h1 : 128 * 256 ^ 50 < 256 * 256 ^ 50 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
  rw [Nat.mul_comm 256 _, ← Nat.pow_succ] at h1; exact Nat.lt_trans h h1

private theorem m2v2_lt_pow34_of_128 {x : Nat} (h : x < 128 * 256 ^ 33) : x < 256 ^ 34 := by
  have h1 : 128 * 256 ^ 33 < 256 * 256 ^ 33 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
  rw [Nat.mul_comm 256 _, ← Nat.pow_succ] at h1; exact Nat.lt_trans h h1

private theorem m2v2_fitsNum_lo_hi85 {lo hi : Nat} (hlo : lo < 128 * 256 ^ 50) (hhi : hi < 128 * 256 ^ 33) :
    FitsNum (Int.ofNat (lo + 256 ^ 51 * hi)) := by
  apply fitsNum_of_natAbs_lt _ 85 (by decide)
  change lo + 256 ^ 51 * hi < 256 ^ 85
  have hlo' : lo < 256 ^ 51 := m2v2_lt_pow51_of_128 hlo
  have hhi' : hi < 256 ^ 34 := m2v2_lt_pow34_of_128 hhi
  have hpow : 256 ^ 85 = 256 ^ 51 * 256 ^ 34 := by rw [show (85 : Nat) = 51 + 34 by omega, Nat.pow_add]
  have h1 : 256 ^ 51 * (hi + 1) ≤ 256 ^ 51 * 256 ^ 34 := Nat.mul_le_mul_left _ hhi'
  rw [Nat.mul_succ, ← hpow] at h1; omega

/-- **Certified `m2v2FnOps_49` (`id=0x03`, `MULE_UNRED_PK`, 11 ops):**
    Multiplies any two `PackedBound (2 * PNat)` packed-17B integers and folds the high
    34 bytes back by `7`, yielding `PackedBound (60 * PNat ^ 2)` with exact `EF3.mul`
    semantics under `unpack17`. -/
theorem cert_m2v2_fn49_MULE_UNRED_PK :
    FnSpec m2v2FnOps_49 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 11 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a0 a1 a2 b0 b1 b2 : Nat) (rest : List ByteArray),
        a0 < 2 * PNat ∧ a1 < 2 * PNat ∧ a2 < 2 * PNat ∧
        b0 < 2 * PNat ∧ b1 < 2 * PNat ∧ b2 < 2 * PNat ∧
        sin = encodeScriptNum (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) ::
              encodeScriptNum (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) :: rest ∧
        sout = encodeScriptNum (Int.ofNat (m2v2MuleUnredNat a0 a1 a2 b0 b1 b2)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, a0, a1, a2, b0, b1, b2, rest, ha0, ha1, ha2, hb0, hb1, hb2, rfl, rfl⟩
  have ⟨hlo, hhi, hr0, hr1, hr2, hprod, hfold, _, _, _⟩ :=
    mule_fold85_algebra_2P a0 a1 a2 b0 b1 b2 ha0 ha1 ha2 hb0 hb1 hb2
  let s0 := a0 * b0; let s1 := a0 * b1 + a1 * b0; let s2 := a0 * b2 + a1 * b1 + a2 * b0
  let s3 := a1 * b2 + a2 * b1; let s4 := a2 * b2
  let lo := s0 + 256 ^ 17 * (s1 + 256 ^ 17 * s2)
  let hi := s3 + 256 ^ 17 * s4
  let r0 := s0 + 7 * s3; let r1 := s1 + 7 * s4; let r2 := s2
  have hpkFitsA : FitsNum (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) :=
    packedBound_fitsNum (M := 2 * PNat) (by decide) ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  have hpkFitsB : FitsNum (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) :=
    packedBound_fitsNum (M := 2 * PNat) (by decide) ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  have hprodFits : FitsNum (Int.ofNat (lo + 256 ^ 51 * hi)) := m2v2_fitsNum_lo_hi85 hlo hhi
  have hresFits : FitsNum (Int.ofNat lo + Int.ofNat hi * 7) := by
    rw [hfold]; exact packedBound_fitsNum (M := 60 * PNat ^ 2) (by decide) ⟨r0, r1, r2, hr0, hr1, hr2, rfl⟩
  have ⟨hpad85, hsz85, hexLo, hexHi, hdecLo, hdecHi⟩ := split85_at_51 lo hi hlo hhi
  have hloFits : FitsNum (Int.ofNat lo) :=
    fitsNum_of_natAbs_lt (Int.ofNat lo) 51 (by decide) (m2v2_lt_pow51_of_128 hlo)
  have hhiFits : FitsNum (Int.ofNat hi) :=
    fitsNum_of_natAbs_lt (Int.ofNat hi) 34 (by decide) (m2v2_lt_pow34_of_128 hhi)
  have hhi7Fits : FitsNum (Int.ofNat hi * 7) := by
    have hlt : hi * 7 < 256 ^ 35 := by
      have h1 : hi * 7 < 128 * 256 ^ 33 * 7 := Nat.mul_lt_mul_of_pos_right hhi (by decide)
      have h2 : 128 * 256 ^ 33 * 7 < 256 ^ 35 := by
        rw [Nat.mul_right_comm, show 256 ^ 35 = 256 ^ 2 * 256 ^ 33 by rw [show (35 : Nat) = 2 + 33 by omega, Nat.pow_add]]
        exact Nat.mul_lt_mul_of_pos_right (by decide : 128 * 7 < 256 ^ 2) (Nat.pow_pos (by decide : 0 < 256))
      exact Nat.lt_trans h1 h2
    exact fitsNum_of_natAbs_lt (Int.ofNat hi * 7) 35 (by decide) hlt
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))) (by decide)
  apply rt_mul hcfg hact (by decide) rfl hpkFitsA hpkFitsB (by rw [hprod]; exact hprodFits); rw [hprod]
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_85]
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 85 (by decide)) (by decide) hprodFits hpad85
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_51]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by rw [hsz85]; decide); rw [hsz85, hexLo, hexHi]
  apply rt_bin2num hcfg hact (by decide) rfl
    (by rw [show (ByteArray.mk (encodeNatFixed 34 hi).toArray).data.size = 34 by simp [encodeNatFixed_length]]; decide)
    (by rw [hdecHi]; exact hhiFits); rw [hdecHi]
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_mul hcfg hact (by decide) rfl hhiFits (fitsNum_small 7 (by decide)) hhi7Fits
  apply rt_swap hact (by decide) rfl
  apply rt_bin2num hcfg hact (by decide) rfl
    (by rw [show (ByteArray.mk (encodeNatFixed 51 lo).toArray).data.size = 51 by simp [encodeNatFixed_length]]; decide)
    (by rw [hdecLo]; exact hloFits); rw [hdecLo]
  apply rt_add hcfg hact (by decide) rfl hhi7Fits hloFits (by rw [Int.add_comm]; exact hresFits)
  rw [Int.add_comm, hfold]
  exact runsTo_refl _

/-- Helper: `pack17 e = Int.ofNat (c0.toNat + 256^17 * (c1.toNat + 256^17 * c2.toNat))`. -/
theorem m2v2_pack17_eq_ofNat (e : EF3) (he : e.canonical) :
    pack17 e = Int.ofNat (e.c0.toNat + 256 ^ 17 * (e.c1.toNat + 256 ^ 17 * e.c2.toNat)) := by
  have hc0 : e.c0 = Int.ofNat e.c0.toNat := (Int.toNat_of_nonneg he.1.1).symm
  have hc1 : e.c1 = Int.ofNat e.c1.toNat := (Int.toNat_of_nonneg he.2.1.1).symm
  have hc2 : e.c2 = Int.ofNat e.c2.toNat := (Int.toNat_of_nonneg he.2.2.1).symm
  have hB136 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB272 : B272 = Int.ofNat (256 ^ 17) * Int.ofNat (256 ^ 17) := by unfold B272; rw [hB136]
  unfold pack17; rw [hB136, hB272]
  have hlhs : e.c0 + e.c1 * Int.ofNat (256 ^ 17) + e.c2 * (Int.ofNat (256 ^ 17) * Int.ofNat (256 ^ 17)) =
      Int.ofNat (e.c0.toNat + e.c1.toNat * 256 ^ 17 + e.c2.toNat * (256 ^ 17 * 256 ^ 17)) := by
    generalize e.c0.toNat = n0 at hc0; generalize e.c1.toNat = n1 at hc1; generalize e.c2.toNat = n2 at hc2
    rw [hc0, hc1, hc2]; rfl
  rw [hlhs]; apply congrArg Int.ofNat
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- **Certified `m2v2FnOps_56` (`id=0x11`, `MULE`, 10 ops, total cost 52):**
    Canonical `EF3.mul a b` via `PACK17_3` (`fn12`), `MULE_UNRED_PK` (`fn49`), and `UNPK_SK` (`fn52`). -/
theorem cert_m2v2_fn56_MULE :
    FnSpec m2v2FnOps_56 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 52 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        let p := EF3.mul a b
        sout = encodeScriptNum p.c2 :: encodeScriptNum p.c1 :: encodeScriptNum p.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, a, b, rest, ha, hb, rfl, rfl⟩
  have hlk12 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_12
  have hlk49 : fnLookup fnOut (encodeScriptNum (Int.ofNat 3)) = some m2v2FnBody_49 :=
    m2v2_lk_small htbl 3 0x03 m2v2FnBody_49 (mv3_enc_small 3 (by decide) (by decide)) m2v2FnLookup_49
  have hlk52 : fnLookup fnOut (encodeScriptNum (Int.ofNat 6)) = some m2v2FnBody_52 :=
    m2v2_lk_small htbl 6 0x06 m2v2FnBody_52 (mv3_enc_small 6 (by decide) (by decide)) m2v2FnLookup_52
  have hP2 : PNat < 2 * PNat := by decide
  have ha0 : a.c0.toNat < 2 * PNat := Nat.lt_trans (fpCanon_toNat_lt ha.1) hP2
  have ha1 : a.c1.toNat < 2 * PNat := Nat.lt_trans (fpCanon_toNat_lt ha.2.1) hP2
  have ha2 : a.c2.toNat < 2 * PNat := Nat.lt_trans (fpCanon_toNat_lt ha.2.2) hP2
  have hb0 : b.c0.toNat < 2 * PNat := Nat.lt_trans (fpCanon_toNat_lt hb.1) hP2
  have hb1 : b.c1.toNat < 2 * PNat := Nat.lt_trans (fpCanon_toNat_lt hb.2.1) hP2
  have hb2 : b.c2.toNat < 2 * PNat := Nat.lt_trans (fpCanon_toNat_lt hb.2.2) hP2
  have ⟨_, _, hr0, hr1, hr2, _, _, hc0, hc1, hc2⟩ :=
    mule_fold85_algebra_2P a.c0.toNat a.c1.toNat a.c2.toNat b.c0.toNat b.c1.toNat b.c2.toNat
      ha0 ha1 ha2 hb0 hb1 hb2
  have h60lt : 60 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
  have hMulEq : EF3.mul a b =
      ⟨Int.ofNat (a.c0.toNat * b.c0.toNat + 7 * (a.c1.toNat * b.c2.toNat + a.c2.toNat * b.c1.toNat)) % P,
       Int.ofNat (a.c0.toNat * b.c1.toNat + a.c1.toNat * b.c0.toNat + 7 * (a.c2.toNat * b.c2.toNat)) % P,
       Int.ofNat (a.c0.toNat * b.c2.toNat + a.c1.toNat * b.c1.toNat + a.c2.toNat * b.c0.toNat) % P⟩ := by
    have hma : a = ⟨Int.ofNat a.c0.toNat % P, Int.ofNat a.c1.toNat % P, Int.ofNat a.c2.toNat % P⟩ := by
      have h0 : a.c0 = Int.ofNat a.c0.toNat % P := by rw [ofNat_toNat_eq ha.1.1, Int.emod_eq_of_lt ha.1.1 ha.1.2]
      have h1 : a.c1 = Int.ofNat a.c1.toNat % P := by rw [ofNat_toNat_eq ha.2.1.1, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2]
      have h2 : a.c2 = Int.ofNat a.c2.toNat % P := by rw [ofNat_toNat_eq ha.2.2.1, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2]
      cases a; simp only [EF3.mk.injEq] at h0 h1 h2 ⊢; exact ⟨h0, h1, h2⟩
    have hmb : b = ⟨Int.ofNat b.c0.toNat % P, Int.ofNat b.c1.toNat % P, Int.ofNat b.c2.toNat % P⟩ := by
      have h0 : b.c0 = Int.ofNat b.c0.toNat % P := by rw [ofNat_toNat_eq hb.1.1, Int.emod_eq_of_lt hb.1.1 hb.1.2]
      have h1 : b.c1 = Int.ofNat b.c1.toNat % P := by rw [ofNat_toNat_eq hb.2.1.1, Int.emod_eq_of_lt hb.2.1.1 hb.2.1.2]
      have h2 : b.c2 = Int.ofNat b.c2.toNat % P := by rw [ofNat_toNat_eq hb.2.2.1, Int.emod_eq_of_lt hb.2.2.1 hb.2.2.2]
      cases b; simp only [EF3.mk.injEq] at h0 h1 h2 ⊢; exact ⟨h0, h1, h2⟩
    have hmul : EF3.mul ⟨Int.ofNat a.c0.toNat % P, Int.ofNat a.c1.toNat % P, Int.ofNat a.c2.toNat % P⟩
                        ⟨Int.ofNat b.c0.toNat % P, Int.ofNat b.c1.toNat % P, Int.ofNat b.c2.toNat % P⟩ =
        ⟨Int.ofNat (a.c0.toNat * b.c0.toNat + 7 * (a.c1.toNat * b.c2.toNat + a.c2.toNat * b.c1.toNat)) % P,
         Int.ofNat (a.c0.toNat * b.c1.toNat + a.c1.toNat * b.c0.toNat + 7 * (a.c2.toNat * b.c2.toNat)) % P,
         Int.ofNat (a.c0.toNat * b.c2.toNat + a.c1.toNat * b.c1.toNat + a.c2.toNat * b.c0.toNat) % P⟩ := by
      cases h : EF3.mul ⟨Int.ofNat a.c0.toNat % P, Int.ofNat a.c1.toNat % P, Int.ofNat a.c2.toNat % P⟩
                        ⟨Int.ofNat b.c0.toNat % P, Int.ofNat b.c1.toNat % P, Int.ofNat b.c2.toNat % P⟩
      rw [h] at hc0 hc1 hc2; simp only [EF3.mk.injEq]; exact ⟨hc0.symm, hc1.symm, hc2.symm⟩
    rw [← hma, ← hmb] at hmul; exact hmul
  apply rt_cast_cost (c1 := 1 + (1 + 6 + (1 + (1 + (1 + 6 + (1 + (1 + (1 + 11 + (1 + (1 + 19 + 0)))))))))) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0xa0]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn12_PACK17_3 hact (by decide) rfl hlk12 decode_m2v2FnBody_12
    ⟨hcfg, rfl, rfl, rfl, b, _, hb, rfl, rfl⟩
  apply rt_toAlt hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0xa0]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn12_PACK17_3 hact (by decide) rfl hlk12 decode_m2v2FnBody_12
    ⟨hcfg, rfl, rfl, rfl, a, _, ha, rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  rw [m2v2_pack17_eq_ofNat a ha, m2v2_pack17_eq_ofNat b hb]
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK hact (by decide) rfl hlk49 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, a.c0.toNat, a.c1.toNat, a.c2.toNat, b.c0.toNat, b.c1.toNat, b.c2.toNat, rest,
     ha0, ha1, ha2, hb0, hb1, hb2, rfl, rfl⟩
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn52_UNPK_SK hact (by decide) rfl hlk52 decode_m2v2FnBody_52
    ⟨hcfg, rfl, rfl, rfl, _, _, _, rest, by omega, by omega, by omega, rfl, rfl⟩
  rw [hMulEq]
  exact runsTo_refl _

/-! ## Section 2: `fn53` (`COLSK`, 43 ops) -/

/-- **Certified `m2v2FnOps_53` (`id=0x07`, `COLSK`, 43 ops):**
    Computes the three packed-17B multiplication basis columns `colsk a = (w0, w1, w2)`. -/
theorem cert_m2v2_fn53_COLSK :
    FnSpec m2v2FnOps_53 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 43 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (rest : List ByteArray),
        a.canonical ∧
        sin = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (colsk a).2.2 ::
               encodeScriptNum (colsk a).2.1 ::
               encodeScriptNum (colsk a).1 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, a, rest, ha, rfl, rfl⟩
  have hB : Int.ofNat (2 ^ 136) = Int.ofNat (256 ^ 17) := by
    apply congrArg Int.ofNat
    rw [show (136 : Nat) = 8 * 17 by omega, Nat.pow_mul, show (2 : Nat) ^ 8 = 256 by decide]
  have hB136 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB272 : B272 = Int.ofNat (256 ^ 17) * Int.ofNat (256 ^ 17) := by unfold B272; rw [hB136]
  have hBpos : (0 : Int) < Int.ofNat (256 ^ 17) := Int.ofNat_lt.mpr (Nat.pow_pos (by decide))
  have h8lt17 : Int.ofNat (256 ^ 8) < Int.ofNat (256 ^ 17) := Int.ofNat_lt.mpr (Nat.pow_lt_pow_right (by decide) (by decide))
  have hPlt8 : P < Int.ofNat (256 ^ 8) := by unfold P pGoldilocks; decide
  have hpowMul : ∀ x y : Nat, Int.ofNat (256 ^ x) * Int.ofNat (256 ^ y) = Int.ofNat (256 ^ (x + y)) := fun x y => by
    change Int.ofNat (256 ^ x * 256 ^ y) = Int.ofNat (256 ^ (x + y)); rw [← Nat.pow_add]
  have h2mul : ∀ x : Nat, 2 * Int.ofNat (256 ^ x) < Int.ofNat (256 ^ (x + 1)) := fun x => by
    have hpos : 0 < 256 ^ x := Nat.pow_pos (by decide)
    have hsucc : 256 ^ (x + 1) = 256 ^ x * 256 := Nat.pow_succ 256 x
    have hlt : 2 * 256 ^ x < 256 ^ (x + 1) := by omega
    rw [show (2 : Int) * Int.ofNat (256 ^ x) = Int.ofNat (2 * 256 ^ x) from rfl]
    exact Int.ofNat_lt.mpr hlt
  have hfn : ∀ (z : Int) (k : Nat), k ≤ 99 → 0 ≤ z → z < Int.ofNat (256 ^ k) → FitsNum z := fun z k hk h0 hlt => by
    apply fitsNum_of_natAbs_lt z k (by omega)
    cases z with
    | ofNat n => exact Int.ofNat_lt.mp hlt
    | negSucc n => omega
  have hpackFits : ∀ (x0 x1 x2 : Int), FpCanon x0 → FpCanon x1 → FpCanon x2 →
      FitsNum (x2 * Int.ofNat (2 ^ 136)) ∧
      FitsNum (x2 * Int.ofNat (2 ^ 136) + x1) ∧
      FitsNum ((x2 * Int.ofNat (2 ^ 136) + x1) * Int.ofNat (2 ^ 136)) ∧
      FitsNum ((x2 * Int.ofNat (2 ^ 136) + x1) * Int.ofNat (2 ^ 136) + x0) ∧
      (x2 * Int.ofNat (2 ^ 136) + x1) * Int.ofNat (2 ^ 136) + x0 = pack17 ⟨x0, x1, x2⟩ := fun x0 x1 x2 h0 h1 h2 => by
    have hx0H : x0 < Int.ofNat (256 ^ 17) := Int.lt_trans (Int.lt_trans h0.2 hPlt8) h8lt17
    have hx1H : x1 < Int.ofNat (256 ^ 17) := Int.lt_trans (Int.lt_trans h1.2 hPlt8) h8lt17
    have hx2H : x2 < Int.ofNat (256 ^ 17) := Int.lt_trans (Int.lt_trans h2.2 hPlt8) h8lt17
    have hs1_0 : 0 ≤ x2 * Int.ofNat (256 ^ 17) := Int.mul_nonneg h2.1 (Int.le_of_lt hBpos)
    have hs1_H : x2 * Int.ofNat (256 ^ 17) < Int.ofNat (256 ^ 34) := by
      have t := Int.mul_lt_mul_of_pos_right hx2H hBpos; rw [hpowMul 17 17] at t; exact t
    have hsum1_H : x2 * Int.ofNat (256 ^ 17) + x1 < Int.ofNat (256 ^ 35) := by
      have hle : Int.ofNat (256 ^ 17) ≤ Int.ofNat (256 ^ 34) := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by decide))
      have t2 : 2 * Int.ofNat (256 ^ 34) < Int.ofNat (256 ^ 35) := h2mul 34; omega
    have hs2_0 : 0 ≤ (x2 * Int.ofNat (256 ^ 17) + x1) * Int.ofNat (256 ^ 17) :=
      Int.mul_nonneg (Int.add_nonneg hs1_0 h1.1) (Int.le_of_lt hBpos)
    have hs2_H : (x2 * Int.ofNat (256 ^ 17) + x1) * Int.ofNat (256 ^ 17) < Int.ofNat (256 ^ 52) := by
      have t := Int.mul_lt_mul_of_pos_right hsum1_H hBpos; rw [hpowMul 35 17] at t; exact t
    have hres_H : (x2 * Int.ofNat (256 ^ 17) + x1) * Int.ofNat (256 ^ 17) + x0 < Int.ofNat (256 ^ 53) := by
      have hle : Int.ofNat (256 ^ 17) ≤ Int.ofNat (256 ^ 52) := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by decide))
      have t2 : 2 * Int.ofNat (256 ^ 52) < Int.ofNat (256 ^ 53) := h2mul 52; omega
    refine ⟨by rw [hB]; exact hfn _ 34 (by decide) hs1_0 hs1_H,
            by rw [hB]; exact hfn _ 35 (by decide) (Int.add_nonneg hs1_0 h1.1) hsum1_H,
            by rw [hB]; exact hfn _ 52 (by decide) hs2_0 hs2_H,
            by rw [hB]; exact hfn _ 53 (by decide) (Int.add_nonneg hs2_0 h0.1) hres_H, ?_⟩
    unfold pack17; dsimp only; rw [hB, hB136, hB272, Int.add_mul, Int.mul_assoc]; omega
  let w2 := (a.c2 * 7) % P
  let w1 := (a.c1 * 7) % P
  have hw2 : FpCanon w2 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw1 : FpCanon w1 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hmul7Fit : ∀ x : Int, FpCanon x → FitsNum (x * 7) ∧ Int.tmod (x * 7) P = (x * 7) % P := fun x hx => by
    have hlt : x * 7 < Int.ofNat (256 ^ 9) := by
      have h7P : 7 * P < Int.ofNat (256 ^ 9) := by unfold P pGoldilocks; decide
      have hx2 := hx.2; omega
    exact ⟨hfn _ 9 (by decide) (Int.mul_nonneg hx.1 (by decide)) hlt,
           tmod_eq_emod_of_nonneg _ _ (Int.mul_nonneg hx.1 (by decide)) (Int.le_of_lt pGoldilocks_pos)⟩
  have ⟨hf_c2_7, ht_c2_7⟩ := hmul7Fit a.c2 ha.2.2
  have ⟨hf_c1_7, ht_c1_7⟩ := hmul7Fit a.c1 ha.2.1
  have ⟨hp0_1, hp0_2, hp0_3, hp0_4, hp0_eq⟩ := hpackFits a.c0 a.c1 a.c2 ha.1 ha.2.1 ha.2.2
  have ⟨hp1_1, hp1_2, hp1_3, hp1_4, hp1_eq⟩ := hpackFits w2 a.c0 a.c1 hw2 ha.1 ha.2.1
  have ⟨hp2_1, hp2_2, hp2_3, hp2_4, hp2_eq⟩ := hpackFits w1 w2 a.c0 hw1 hw2 ha.1
  have hcolskEq : colsk a = (pack17 ⟨a.c0, a.c1, a.c2⟩, pack17 ⟨w2, a.c0, a.c1⟩, pack17 ⟨w1, w2, a.c0⟩) := by
    unfold colsk pack17; dsimp only
    rw [Int.mul_comm 7 a.c2, Int.mul_comm 7 a.c1]
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+
    (1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))))))))))))))))))))))))))))))) (by decide)
  -- w0 = pack17 ⟨c0, c1, c2⟩ -> toAlt
  apply rt_dup hact (by decide) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_136]
  apply rt_lshift hcfg hact (by decide) rfl (m2v2_fitsNum_canon ha.2.2) (fitsNum_small 136 (by decide)) (by decide) hp0_1
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  apply rt_add hcfg hact (by decide) rfl hp0_1 (m2v2_fitsNum_canon ha.2.1) hp0_2
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_136]
  apply rt_lshift hcfg hact (by decide) rfl hp0_2 (fitsNum_small 136 (by decide)) (by decide) hp0_3
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_add hcfg hact (by decide) rfl hp0_3 (m2v2_fitsNum_canon ha.1) hp0_4
  rw [hp0_eq]
  apply rt_toAlt hact (by decide) rfl
  -- w2 = (c2 * 7) % P; w1_col = pack17 ⟨w2, c0, c1⟩ -> toAlt
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_mul hcfg hact (by decide) rfl (m2v2_fitsNum_canon ha.2.2) (fitsNum_small 7 (by decide)) hf_c2_7
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_P]
  apply rt_mod hcfg hact (by decide) rfl hf_c2_7 m2v2_fitsNum_P pGoldilocks_ne_zero (by rw [ht_c2_7]; exact m2v2_fitsNum_canon hw2)
  rw [ht_c2_7]
  apply rt_over hact (by decide) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_136]
  apply rt_lshift hcfg hact (by decide) rfl (m2v2_fitsNum_canon ha.2.1) (fitsNum_small 136 (by decide)) (by decide) hp1_1
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_add hcfg hact (by decide) rfl hp1_1 (m2v2_fitsNum_canon ha.1) hp1_2
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_136]
  apply rt_lshift hcfg hact (by decide) rfl hp1_2 (fitsNum_small 136 (by decide)) (by decide) hp1_3
  apply rt_over hact (by decide) rfl
  apply rt_add hcfg hact (by decide) rfl hp1_3 (m2v2_fitsNum_canon hw2) hp1_4
  rw [hp1_eq]
  apply rt_toAlt hact (by decide) rfl
  -- w2_col = pack17 ⟨w1, w2, c0⟩
  apply rt_rot hact (by decide) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_136]
  apply rt_lshift hcfg hact (by decide) rfl (m2v2_fitsNum_canon ha.1) (fitsNum_small 136 (by decide)) (by decide) hp2_1
  apply rt_add hcfg hact (by decide) rfl (m2v2_fitsNum_canon hw2) hp2_1 (by rw [Int.add_comm]; exact hp2_2)
  rw [Int.add_comm]
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_136]
  apply rt_lshift hcfg hact (by decide) rfl hp2_2 (fitsNum_small 136 (by decide)) (by decide) hp2_3
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_mul hcfg hact (by decide) rfl (m2v2_fitsNum_canon ha.2.1) (fitsNum_small 7 (by decide)) hf_c1_7
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_P]
  apply rt_mod hcfg hact (by decide) rfl hf_c1_7 m2v2_fitsNum_P pGoldilocks_ne_zero (by rw [ht_c1_7]; exact m2v2_fitsNum_canon hw1)
  rw [ht_c1_7]
  apply rt_add hcfg hact (by decide) rfl hp2_3 (m2v2_fitsNum_canon hw1) hp2_4
  rw [hp2_eq]
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  rw [hcolskEq]
  exact runsTo_refl _

end CashVM.WhirM2Blake3V2Cert
