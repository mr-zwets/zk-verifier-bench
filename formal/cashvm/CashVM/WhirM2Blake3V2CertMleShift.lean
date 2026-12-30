import CashVM.HoareStep
import CashVM.WhirD13V2CertEqMle
import CashVM.WhirD13V2CertMleSqz
import CashVM.WhirM2Blake3V2CertReaders
import CashVM.WhirM2Blake3V2CertEqQuad

/-!
# CashVM.WhirM2Blake3V2CertMleShift

100% separate-specification Lean 4 CashVM bytecode certification of:
1. `cert_m2v2_fn46_MULE_PK_unred_8x1` — generalized unreduced `MULE_PK` for `8*PNat × PNat`.
2. `fn86` (`0x2b`, `EXPAND_EQ`, 73 ops) — expands `k` (`1 ≤ k ≤ 8`) canonical `EF3` challenges into
   the `2^k`-element equality tensor `eq(r, b)` in 17B-slot Kronecker form (`m2v2ExpandEqSpec`),
   proved equivalent to `m2v2ExpandEqEF3` under `unpack17`.
3. `fn87` (`0x33`, `EVAL_SHIFT`, 66 ops) — splits `51 * k` (`k ≥ 2`) bytes of packed 17B-slot
   `EF3` values and simultaneously updates `(valAcc + ∑ c_i · γ^{i+1}, sumAcc + ∑ c_i)`
   (`m2v2EvalShiftSpec`), proved equivalent to algebraic Horner + sum under `unpack17`.

**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**, **ZERO warnings**.
-/

namespace CashVM.WhirM2Blake3V2Cert

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Spec
open CashVM.WhirD13V2Cert
open CashVM.WhirM2Blake3V2Bytes
open CashVM.WhirM2Blake3V2Decode
open CashVM.WhirM2Blake3V2Spec

/-! ## Section 0: Shared Helpers & `MULE_PK` (`8*PNat × PNat`) -/

private theorem ms_notBool (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum (Int.ofNat 1) = ByteArray.mk #[0x01]
    exact encodeScriptNum_of_pos_bytes 1 [0x01] (ByteArray.mk #[0x01]) (by decide) (by decide) rfl (by omega) rfl
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; exact Nat.succ_ne_zero m (Int.ofNat.inj heq)
    have h2 : ((m + 1) == 0) = false := by
      rw [beq_eq_false_iff_ne]; exact Nat.succ_ne_zero m
    rw [h1, h2]; rfl

private theorem ms_enc_neg1 : encodeScriptNum (-1) = ByteArray.mk #[0x81] := by
  have h1 : encodeNatLE 1 = [0x01] := by
    rw [encodeNatLE.eq_def]; simp; rw [encodeNatLE.eq_def]; simp
  change ByteArray.mk (attachSign true (encodeNatLE 1)).toArray = ByteArray.mk #[0x81]
  rw [h1]; rfl

private theorem ms_enc_1 : encodeScriptNum (Int.ofNat 1) = ByteArray.mk #[0x01] :=
  encodeScriptNum_of_pos_bytes 1 [0x01] (ByteArray.mk #[0x01]) (by decide) (by decide) rfl (by omega) rfl

private theorem ms_decodeEF3List_len (buf : ByteArray) : ∀ n, (decodeEF3List buf n).length = n
  | 0 => rfl
  | n + 1 => by simp [decodeEF3List, ms_decodeEF3List_len buf n]

private theorem ms_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] (ByteArray.mk #[0x18]) (by decide) (by decide) rfl (by omega) rfl).symm

private theorem ms_enc_51 : ByteArray.mk #[0x33] = encodeScriptNum (Int.ofNat 51) :=
  (encodeScriptNum_of_pos_bytes 51 [0x33] (ByteArray.mk #[0x33]) (by decide) (by decide) rfl (by omega) rfl).symm

private theorem ms_fit_small (n : Nat) (hn : n < 1000000) : FitsNum (Int.ofNat n) :=
  fitsNum_of_natAbs_lt (Int.ofNat n) 4 (by decide) (by change n < 256 ^ 4; omega)

private theorem ms_ba_empty_of_size_zero {bs : ByteArray} (h : bs.size = 0) : bs = ByteArray.empty := by
  apply ba_ext; apply Array.ext
  · change bs.size = 0; exact h
  · intro i hi; change i < bs.size at hi; omega

private theorem ms_lt_pow51_of_128 {n : Nat} (h : n < 128 * 256 ^ 50) : n < 256 ^ 51 := by
  have : 128 * 256 ^ 50 < 256 ^ 51 := by decide
  omega

private theorem ms_lt_pow34_of_128 {n : Nat} (h : n < 128 * 256 ^ 33) : n < 256 ^ 34 := by
  have : 128 * 256 ^ 33 < 256 ^ 34 := by decide
  omega

private theorem ms_fitsNum_lo_hi85 {lo hi : Nat} (hlo : lo < 128 * 256 ^ 50) (hhi : hi < 128 * 256 ^ 33) :
    FitsNum (Int.ofNat (lo + 256 ^ 51 * hi)) := by
  have h1 := ms_lt_pow51_of_128 hlo
  have h2 := ms_lt_pow34_of_128 hhi
  have hlt : lo + 256 ^ 51 * hi < 256 ^ 85 := by
    have hle : hi + 1 ≤ 256 ^ 34 := by omega
    have hm := Nat.mul_le_mul_left (256 ^ 51) hle
    rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add] at hm
    omega
  exact fitsNum_of_natAbs_lt (Int.ofNat (lo + 256 ^ 51 * hi)) 85 (by decide) hlt

private theorem ms_mule_8x1_alg (a0 a1 a2 b0 b1 b2 : Nat)
    (ha0 : a0 < 8 * PNat) (ha1 : a1 < 8 * PNat) (ha2 : a2 < 8 * PNat)
    (hb0 : b0 < PNat) (hb1 : b1 < PNat) (hb2 : b2 < PNat) :
    let lo := a0 * b0 + 256 ^ 17 * (a0 * b1 + a1 * b0 + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0))
    let hi := a1 * b2 + a2 * b1 + 256 ^ 17 * (a2 * b2)
    let r0 := a0 * b0 + 7 * (a1 * b2 + a2 * b1)
    let r1 := a0 * b1 + a1 * b0 + 7 * (a2 * b2)
    let r2 := a0 * b2 + a1 * b1 + a2 * b0
    lo < 128 * 256 ^ 50 ∧ hi < 128 * 256 ^ 33 ∧
    r0 < 128 * 256 ^ 16 ∧ r1 < 128 * 256 ^ 16 ∧ r2 < 128 * 256 ^ 16 ∧
    Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) * Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) =
      Int.ofNat (lo + 256 ^ 51 * hi) ∧
    Int.ofNat lo + Int.ofNat hi * 7 = Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) ∧
    Int.ofNat r0 % P = (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
                                 ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩).c0 ∧
    Int.ofNat r1 % P = (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
                                 ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩).c1 ∧
    Int.ofNat r2 % P = (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
                                 ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩).c2 := by
  have hm : ∀ x y : Nat, x < 8 * PNat → y < PNat → x * y < 8 * PNat ^ 2 := fun x y hx hy => by
    have h1 := Nat.mul_lt_mul_of_lt_of_lt hx hy
    simpa [Nat.pow_two, Nat.mul_assoc] using h1
  have h00 := hm a0 b0 ha0 hb0; have h01 := hm a0 b1 ha0 hb1; have h02 := hm a0 b2 ha0 hb2
  have h10 := hm a1 b0 ha1 hb0; have h11 := hm a1 b1 ha1 hb1; have h12 := hm a1 b2 ha1 hb2
  have h20 := hm a2 b0 ha2 hb0; have h21 := hm a2 b1 ha2 hb1; have h22 := hm a2 b2 ha2 hb2
  have h120 : 120 * PNat ^ 2 < 128 * 256 ^ 16 := by unfold PNat; decide
  have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hs0 : a0 * b0 < 256 ^ 17 := by omega
  have hs1 : a0 * b1 + a1 * b0 < 256 ^ 17 := by omega
  have hs2 : a0 * b2 + a1 * b1 + a2 * b0 < 128 * 256 ^ 16 := by omega
  have hs3 : a1 * b2 + a2 * b1 < 256 ^ 17 := by omega
  have hs4 : a2 * b2 < 128 * 256 ^ 16 := by omega
  have hr0 : a0 * b0 + 7 * (a1 * b2 + a2 * b1) < 128 * 256 ^ 16 := by omega
  have hr1 : a0 * b1 + a1 * b0 + 7 * (a2 * b2) < 128 * 256 ^ 16 := by omega
  have hlo : a0 * b0 + 256 ^ 17 * (a0 * b1 + a1 * b0 + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0)) < 128 * 256 ^ 50 := by
    have h1 : a0 * b1 + a1 * b0 + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0) < 128 * 256 ^ 33 := by
      have hm1 := Nat.mul_le_mul_left (256 ^ 17) (by omega : a0 * b2 + a1 * b1 + a2 * b0 + 1 ≤ 128 * 256 ^ 16)
      have hp : 256 ^ 17 * (128 * 256 ^ 16) = 128 * 256 ^ 33 := by decide
      rw [Nat.mul_add, Nat.mul_one, hp] at hm1; omega
    have hm2 := Nat.mul_le_mul_left (256 ^ 17) (by omega : a0 * b1 + a1 * b0 + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0) + 1 ≤ 128 * 256 ^ 33)
    have hp2 : 256 ^ 17 * (128 * 256 ^ 33) = 128 * 256 ^ 50 := by decide
    rw [Nat.mul_add, Nat.mul_one, hp2] at hm2; omega
  have hhi : a1 * b2 + a2 * b1 + 256 ^ 17 * (a2 * b2) < 128 * 256 ^ 33 := by
    have hm1 := Nat.mul_le_mul_left (256 ^ 17) (by omega : a2 * b2 + 1 ≤ 128 * 256 ^ 16)
    have hp : 256 ^ 17 * (128 * 256 ^ 16) = 128 * 256 ^ 33 := by decide
    rw [Nat.mul_add, Nat.mul_one, hp] at hm1; omega
  have hprodNat : (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) * (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) =
      (a0 * b0 + 256 ^ 17 * (a0 * b1 + a1 * b0 + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0))) +
      256 ^ 51 * (a1 * b2 + a2 * b1 + 256 ^ 17 * (a2 * b2)) := by
    have hpow : (256 ^ 51 : Nat) = 256 ^ 17 * (256 ^ 17 * 256 ^ 17) := by decide
    rw [hpow]
    generalize (256 ^ 17 : Nat) = B
    simp only [Nat.mul_add, Nat.add_mul]
    have t1 : a0 * (B * b1) = B * (a0 * b1) := by rw [Nat.mul_left_comm]
    have t2 : a0 * (B * (B * b2)) = B * (B * (a0 * b2)) := by rw [Nat.mul_left_comm, Nat.mul_left_comm a0 B b2]
    have t3 : B * a1 * b0 = B * (a1 * b0) := by rw [Nat.mul_assoc]
    have t4 : B * a1 * (B * b1) = B * (B * (a1 * b1)) := by rw [Nat.mul_assoc, Nat.mul_left_comm a1 B b1]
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
    rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11]; omega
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
    unfold EF3.mul; dsimp only; have h7 : ((7 : Nat) : Int) = 7 := rfl
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, h7, Int.add_emod, Int.mul_emod, Int.emod_emod]
  have hc1 : Int.ofNat (a0 * b1 + a1 * b0 + 7 * (a2 * b2)) % P =
      (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
               ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩).c1 := by
    unfold EF3.mul; dsimp only; have h7 : ((7 : Nat) : Int) = 7 := rfl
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

/-- Generalized unreduced `MULE_PK` (`fn46`) for `PackedBound (8 * PNat) wa × PackedBound PNat wb`. -/
theorem cert_m2v2_fn46_MULE_PK_unred_8x1 :
    FnSpec m2v2FnOps_46 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 34 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (wa wb : Int) (rest : List ByteArray),
        PackedBound (8 * PNat) wa ∧ PackedBound PNat wb ∧
        sin = encodeScriptNum wb :: encodeScriptNum wa :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.mul (unpack17 wa) (unpack17 wb))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, wa, wb, rest, hwa, hwb, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  rw [m2v2_ops_46_eq]
  rcases hwa with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  rcases hwb with ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  have h8Plt : 8 * PNat < 256 ^ 17 := by decide
  have hua : unpack17 (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) =
      ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ :=
    unpack17_of_packed (by omega) (by omega) (by omega)
  have hub : unpack17 (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) =
      ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩ :=
    unpack17_of_packed (by omega) (by omega) (by omega)
  rw [hua, hub]
  have halg := ms_mule_8x1_alg a0 a1 a2 b0 b1 b2 ha0 ha1 ha2 hb0 hb1 hb2
  rcases halg with ⟨hlo, hhi, hr0, hr1, hr2, hprodEq, hfoldEq, hc0, hc1, hc2⟩
  let lo := a0 * b0 + 256 ^ 17 * (a0 * b1 + a1 * b0 + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0))
  let hi := a1 * b2 + a2 * b1 + 256 ^ 17 * (a2 * b2)
  let r0 := a0 * b0 + 7 * (a1 * b2 + a2 * b1)
  let r1 := a0 * b1 + a1 * b0 + 7 * (a2 * b2)
  let r2 := a0 * b2 + a1 * b1 + a2 * b0
  have hfa : FitsNum (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) :=
    packedBound_fitsNum (M := 8 * PNat) (by decide) ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  have hfb : FitsNum (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) :=
    packedBound_fitsNum (M := PNat) (by decide) ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  have hfProd : FitsNum (Int.ofNat (lo + 256 ^ 51 * hi)) := ms_fitsNum_lo_hi85 hlo hhi
  have hfLo : FitsNum (Int.ofNat lo) := fitsNum_of_natAbs_lt (Int.ofNat lo) 51 (by decide) (ms_lt_pow51_of_128 hlo)
  have hfHi : FitsNum (Int.ofNat hi) := fitsNum_of_natAbs_lt (Int.ofNat hi) 34 (by decide) (ms_lt_pow34_of_128 hhi)
  have hfHi7 : FitsNum (Int.ofNat hi * 7) := by
    have h1 : hi * 7 < 256 ^ 35 := by
      have : 7 * (128 * 256 ^ 33) < 256 ^ 35 := by decide
      omega
    exact fitsNum_of_natAbs_lt (Int.ofNat hi * 7) 35 (by decide) (by simpa [Int.natAbs_mul] using h1)
  have hfFold : FitsNum (Int.ofNat lo + Int.ofNat hi * 7) := by
    rw [hfoldEq]
    exact packedBound_fitsNum (M := 128 * 256 ^ 16) (Nat.le_refl _) ⟨r0, r1, r2, hr0, hr1, hr2, rfl⟩
  have ⟨hpad85, hsz85, hexLo, hexHi, hdecLo, hdecHi⟩ := split85_at_51 lo hi hlo hhi
  have h11 : RunsTo 11
      { ops := fnOps_28, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) ::
                 encodeScriptNum (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := fnOps_28, ip := 11, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))) = 11)
    apply rt_mul hcfg hact (by decide) rfl hfa hfb (by rw [hprodEq]; exact hfProd)
    rw [hprodEq]
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
    rw [m2v2_enc_85]
    apply rt_num2bin hcfg hact (by decide) rfl (ms_fit_small 85 (by decide)) (by decide) hfProd hpad85
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
    rw [m2v2_enc_51]
    apply rt_split hcfg hact (by decide) rfl (ms_fit_small 51 (by decide)) (by rw [hsz85]; decide)
    rw [hsz85, hexLo, hexHi]
    apply rt_bin2num hcfg hact (by decide) rfl
      (by rw [show (ByteArray.mk (encodeNatFixed 34 hi).toArray).data.size = 34 by simp [encodeNatFixed_length]]; decide)
      (by rw [hdecHi]; exact hfHi)
    rw [hdecHi]
    apply rt_smallInt 7 hact (by decide) rfl
    apply rt_mul hcfg hact (by decide) rfl hfHi (ms_fit_small 7 (by decide)) hfHi7
    apply rt_swap hact (by decide) rfl
    apply rt_bin2num hcfg hact (by decide) rfl
      (by rw [show (ByteArray.mk (encodeNatFixed 51 lo).toArray).data.size = 51 by simp [encodeNatFixed_length]]; decide)
      (by rw [hdecLo]; exact hfLo)
    rw [hdecLo]
    apply rt_add hcfg hact (by decide) rfl hfHi7 hfLo (by rw [Int.add_comm]; exact hfFold)
    rw [Int.add_comm (Int.ofNat hi * 7), hfoldEq]
    exact runsTo_refl _
  have h23 := run_canon17_block fnOps_28 11 (by decide)
    (fun j hj => by
      have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
                j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨
                j = 20 ∨ j = 21 ∨ j = 22 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    { ops := fnOps_28, ip := 11, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest,
      altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    r0 r1 r2 rest hr0 hr1 hr2 rfl hcfg hact rfl rfl rfl
  dsimp only at h23
  rw [hc0, hc1, hc2] at h23
  rw [show fnOps_28.size = 34 by decide]
  exact rt_cast_cost (rfl : 11 + 23 = 34) (runsTo_trans h11 h23)

/-! ## Section 1: `fn86` (`EXPAND_EQ`, `id = 0x2b`, 73 ops) -/

/-- Exact 1-round expansion step of `EXPAND_EQ` (`fn86`): replaces each packed weight `v`
    with `[pack17 (unpack17 v * r), v + P_PACKED - pack17 (unpack17 v * r)]`. -/
def m2v2ExpandEqStep (r : EF3) (ws : List Int) : List Int :=
  ws.flatMap (fun v =>
    let v1 := pack17 (EF3.mul (unpack17 v) r)
    [v1, v + P_PACKED - v1])

/-- Multi-round packed equality tensor expansion (`rs` processed right-to-left). -/
def m2v2ExpandEqRounds : List EF3 → List Int → List Int
  | [], ws => ws
  | r :: rs, ws => m2v2ExpandEqRounds rs (m2v2ExpandEqStep r ws)

/-- Top-level packed specification of `fn86` (`EXPAND_EQ`): expands `[1]` over `rs.reverse`. -/
def m2v2ExpandEqSpec (rs : List EF3) : List Int :=
  m2v2ExpandEqRounds rs.reverse [1]

/-- Pure `EF3` equality-tensor expansion: `[eq(r, 2^k - 1), ..., eq(r, 0)]`. -/
def m2v2ExpandEqEF3Step (r : EF3) (ws : List EF3) : List EF3 :=
  ws.flatMap (fun v => [EF3.mul v r, EF3.mul v (EF3.oneMinus r)])

def m2v2ExpandEqEF3Rounds : List EF3 → List EF3 → List EF3
  | [], ws => ws
  | r :: rs, ws => m2v2ExpandEqEF3Rounds rs (m2v2ExpandEqEF3Step r ws)

def m2v2ExpandEqEF3 (rs : List EF3) : List EF3 :=
  m2v2ExpandEqEF3Rounds rs.reverse [EF3.one]

private theorem ms_pack_add_P_sub {M : Nat} {v : Int} {p : EF3}
    (hv : PackedBound M v) (hp : p.canonical) (hM : M + PNat < 256 ^ 17) :
    PackedBound (M + PNat) (v + P_PACKED - pack17 p) ∧
    unpack17 (v + P_PACKED - pack17 p) = EF3.sub (unpack17 v) p := by
  rcases hv with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  rcases pack17_packedBound p hp with ⟨p0, p1, p2, hp0, hp1, hp2, hP⟩
  have hPP : P_PACKED = Int.ofNat (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) := by
    unfold P_PACKED PNat B136 B272; decide
  have hhp : P = Int.ofNat PNat := rfl
  have hP' : Int.ofNat p0 = p.c0 ∧ Int.ofNat p1 = p.c1 ∧ Int.ofNat p2 = p.c2 := by
    have hu := sc_unpack17_pack17 hp
    rw [hP, unpack17_of_packed (Nat.lt_trans hp0 (by unfold PNat; decide))
      (Nat.lt_trans hp1 (by unfold PNat; decide)) (Nat.lt_trans hp2 (by unfold PNat; decide))] at hu
    have e0 : Int.ofNat p0 % P = Int.ofNat p0 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr hp0)
    have e1 : Int.ofNat p1 % P = Int.ofNat p1 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr hp1)
    have e2 : Int.ofNat p2 % P = Int.ofNat p2 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr hp2)
    rw [e0, e1, e2] at hu; exact ⟨congrArg EF3.c0 hu, congrArg EF3.c1 hu, congrArg EF3.c2 hu⟩
  let r0 := x0 + PNat - p0; let r1 := x1 + PNat - p1; let r2 := x2 + PNat - p2
  have hW : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) + P_PACKED - pack17 p =
      Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) := by
    rw [hP, hPP]
    have hnat : (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) + (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) =
        (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) + (p0 + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) := by
      simp only [Nat.mul_add]
      have h0 : x0 + PNat = r0 + p0 := by dsimp [r0]; omega
      have h1 : x1 + PNat = r1 + p1 := by dsimp [r1]; omega
      have h2 : x2 + PNat = r2 + p2 := by dsimp [r2]; omega
      have c1 : 256 ^ 17 * x1 + 256 ^ 17 * PNat = 256 ^ 17 * r1 + 256 ^ 17 * p1 := by
        rw [← Nat.mul_add, h1, Nat.mul_add]
      have c2 : 256 ^ 17 * (256 ^ 17 * x2) + 256 ^ 17 * (256 ^ 17 * PNat) =
          256 ^ 17 * (256 ^ 17 * r2) + 256 ^ 17 * (256 ^ 17 * p2) := by
        rw [← Nat.mul_add, ← Nat.mul_add, h2, Nat.mul_add, Nat.mul_add]
      omega
    have hi := congrArg Int.ofNat hnat; simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hi; simp only [Int.ofNat_eq_natCast]; omega
  refine ⟨⟨r0, r1, r2, by dsimp [r0]; omega, by dsimp [r1]; omega, by dsimp [r2]; omega, hW⟩, ?_⟩
  rw [hW, unpack17_of_packed (by dsimp [r0]; omega) (by dsimp [r1]; omega) (by dsimp [r2]; omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.sub fSub; simp only [EF3.mk.injEq]
  have hCast : ∀ (a b : Nat), b < PNat → Int.ofNat (a + PNat - b) = Int.ofNat a - Int.ofNat b + P := fun a b hb => by
    rw [hhp]; simp only [Int.ofNat_eq_natCast]; omega
  rw [hCast x0 p0 hp0, hCast x1 p1 hp1, hCast x2 p2 hp2, hP'.1, hP'.2.1, hP'.2.2]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Int.add_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]

private theorem ms_ef3_sub_mul_eq_mul_oneMinus (v r : EF3) :
    EF3.sub v (EF3.mul v r) = EF3.mul v (EF3.oneMinus r) := by
  unfold EF3.oneMinus EF3.sub EF3.mul EF3.one fSub; simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · have hL : (v.c0 - (v.c0 * r.c0 + 7 * (v.c1 * r.c2 + v.c2 * r.c1)) % P + P) % P =
        (v.c0 - (v.c0 * r.c0 + 7 * (v.c1 * r.c2 + v.c2 * r.c1))) % P := by
      simp only [Int.add_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
    have hR : (v.c0 * ((1 - r.c0 + P) % P) + 7 * (v.c1 * ((0 - r.c2 + P) % P) + v.c2 * ((0 - r.c1 + P) % P))) % P =
        (v.c0 * (1 - r.c0) + 7 * (v.c1 * (-r.c2) + v.c2 * (-r.c1))) % P := by
      simp only [Int.zero_sub, Int.add_emod, Int.mul_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
    rw [hL, hR]; apply congrArg (· % P)
    rw [Int.mul_sub, Int.mul_one, Int.mul_neg, Int.mul_neg]; omega
  · have hL : (v.c1 - (v.c0 * r.c1 + v.c1 * r.c0 + 7 * (v.c2 * r.c2)) % P + P) % P =
        (v.c1 - (v.c0 * r.c1 + v.c1 * r.c0 + 7 * (v.c2 * r.c2))) % P := by
      simp only [Int.add_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
    have hR : (v.c0 * ((0 - r.c1 + P) % P) + v.c1 * ((1 - r.c0 + P) % P) + 7 * (v.c2 * ((0 - r.c2 + P) % P))) % P =
        (v.c0 * (-r.c1) + v.c1 * (1 - r.c0) + 7 * (v.c2 * (-r.c2))) % P := by
      simp only [Int.zero_sub, Int.add_emod, Int.mul_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
    rw [hL, hR]; apply congrArg (· % P)
    rw [Int.mul_sub, Int.mul_one, Int.mul_neg, Int.mul_neg]; omega
  · have hL : (v.c2 - (v.c0 * r.c2 + v.c1 * r.c1 + v.c2 * r.c0) % P + P) % P =
        (v.c2 - (v.c0 * r.c2 + v.c1 * r.c1 + v.c2 * r.c0)) % P := by
      simp only [Int.add_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
    have hR : (v.c0 * ((0 - r.c2 + P) % P) + v.c1 * ((0 - r.c1 + P) % P) + v.c2 * ((1 - r.c0 + P) % P)) % P =
        (v.c0 * (-r.c2) + v.c1 * (-r.c1) + v.c2 * (1 - r.c0)) % P := by
      simp only [Int.zero_sub, Int.add_emod, Int.mul_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
    rw [hL, hR]; apply congrArg (· % P)
    rw [Int.mul_sub, Int.mul_one, Int.mul_neg, Int.mul_neg]; omega

/-- Pure algebraic equivalence: unpacking `m2v2ExpandEqSpec rs` yields the exact `EF3` equality tensor! -/
theorem m2v2ExpandEqSpec_unpack (rs : List EF3) (hLen : rs.length ≤ 8) :
    (m2v2ExpandEqSpec rs).map unpack17 = m2v2ExpandEqEF3 rs := by
  have hStep : ∀ (r : EF3) (M : Nat) (ws : List Int), M + PNat < 256 ^ 17 →
      (∀ v ∈ ws, PackedBound M v) →
      (∀ v ∈ m2v2ExpandEqStep r ws, PackedBound (M + PNat) v) ∧
      (m2v2ExpandEqStep r ws).map unpack17 = m2v2ExpandEqEF3Step r (ws.map unpack17) := by
    intro r M ws hM hws
    induction ws with
    | nil => exact ⟨fun _ h => by simp [m2v2ExpandEqStep] at h, rfl⟩
    | cons v tl ih =>
      have hv := hws v (by simp)
      have htl := ih (fun u hu => hws u (by simp [hu]))
      have hpC : (EF3.mul (unpack17 v) r).canonical := sc_ef3_mul_canon _ _
      have hSub := ms_pack_add_P_sub hv hpC hM
      refine ⟨?_, ?_⟩
      · intro u hu
        simp only [m2v2ExpandEqStep, List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with (rfl | rfl) | hu'
        · exact packedBound_mono (by omega) (pack17_packedBound _ hpC)
        · exact hSub.1
        · exact htl.1 u hu'
      · simp only [m2v2ExpandEqStep, m2v2ExpandEqEF3Step, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil]
        rw [sc_unpack17_pack17 hpC, hSub.2, ms_ef3_sub_mul_eq_mul_oneMinus]
        exact congrArg (_ ++ ·) htl.2
  have hRounds : ∀ (ls : List EF3) (M : Nat) (ws : List Int), M + ls.length * PNat < 256 ^ 17 →
      (∀ v ∈ ws, PackedBound M v) →
      (m2v2ExpandEqRounds ls ws).map unpack17 = m2v2ExpandEqEF3Rounds ls (ws.map unpack17) := by
    intro ls; induction ls with
    | nil => intro _ _ _ _; rfl
    | cons r tl ih =>
      intro M ws hM hws
      simp only [List.length_cons] at hM
      have h1 : M + PNat < 256 ^ 17 := by
        have : 1 * PNat ≤ (tl.length + 1) * PNat := Nat.mul_le_mul_right PNat (by omega)
        omega
      have hs := hStep r M ws h1 hws
      have h2 : (M + PNat) + tl.length * PNat < 256 ^ 17 := by
        rw [Nat.succ_mul] at hM; omega
      simpa only [m2v2ExpandEqRounds, m2v2ExpandEqEF3Rounds, ← hs.2] using ih (M + PNat) _ h2 hs.1
  have hOneU : unpack17 1 = EF3.one := by
    have : (1 : Int) = pack17 EF3.one := by unfold pack17 EF3.one; decide
    rw [this]; exact sc_unpack17_pack17 ⟨⟨by decide, by unfold P; decide⟩, ⟨by decide, pGoldilocks_pos⟩, ⟨by decide, pGoldilocks_pos⟩⟩
  have hOneB : ∀ v ∈ ([1] : List Int), PackedBound PNat v := by
    intro v hv; simp at hv; subst hv
    exact ⟨1, 0, 0, by unfold PNat; decide, by unfold PNat; decide, by unfold PNat; decide, rfl⟩
  have hBound : PNat + rs.reverse.length * PNat < 256 ^ 17 := by
    rw [List.length_reverse]
    have h9 : 9 * PNat < 256 ^ 17 := by unfold PNat; decide
    have hle : rs.length * PNat ≤ 8 * PNat := Nat.mul_le_mul_right PNat hLen
    omega
  simpa only [m2v2ExpandEqSpec, m2v2ExpandEqEF3, List.map_cons, List.map_nil, hOneU] using
    hRounds rs.reverse PNat [1] hBound hOneB

private theorem fn86_size : m2v2FnOps_86.size = 73 := by decide

private theorem fn86_op_of_get {i : Nat} (hi : i < 73) {op : Opcode}
    (h : m2v2FnOps_86[i]'(by rw [fn86_size]; exact hi) = op) :
    m2v2FnOps_86[i]'(by rw [fn86_size]; exact hi) = op := h

private theorem fn86_drain_to_alt (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (rItem : ByteArray) (rest : List ByteArray) :
    ∀ (ws : List Int) (altAcc : List ByteArray),
      (∀ v ∈ ws, 0 ≤ v ∧ FitsNum v) →
      RunsTo (11 * ws.length + 11)
        { ops := m2v2FnOps_86, ip := 22, codeSep := cs,
          stack := rItem :: (ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := altAcc, controlStack := .loop 21 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_86, ip := 33, codeSep := cs,
          stack := rItem :: ByteArray.mk #[0x81] :: rest,
          altStack := ws.reverse.map encodeScriptNum ++ altAcc,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 21 false :: ctrl) = true := by simpa [executionIsActive] using hact
  have hactT : executionIsActive (.cond true :: .loop 21 false :: ctrl) = true := by simpa [executionIsActive] using hactL
  have h0fit : FitsNum 0 := fitsNum_of_natAbs_lt 0 1 (by decide) (by decide)
  have hm1fit : FitsNum (-1) := fitsNum_of_natAbs_lt (-1) 1 (by decide) (by decide)
  have hncThen : ∀ (k : Nat) (hk : k < 1), isNonControlOp (m2v2FnOps_86[25 + 1 + k]'(by rw [fn86_size]; omega)) = true := by
    intro k hk; have : k = 0 := by omega
    subst this; exact rfl
  have hncElse : ∀ (k : Nat) (hk : k < 3), isNonControlOp (m2v2FnOps_86[25 + 1 + 1 + 1 + k]'(by rw [fn86_size]; omega)) = true := by
    intro k hk; match k with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
  intro ws; induction ws with
  | nil =>
    intro altAcc _
    simp only [List.map_nil, List.nil_append, List.reverse_nil, List.length_nil]
    have hPre : RunsTo 3
        { ops := m2v2FnOps_86, ip := 22, codeSep := cs,
          stack := rItem :: ByteArray.mk #[0x81] :: rest,
          altStack := altAcc, controlStack := .loop 21 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_86, ip := 25, codeSep := cs,
          stack := encodeBool true :: rItem :: ByteArray.mk #[0x81] :: rest,
          altStack := altAcc, controlStack := .loop 21 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (rfl : 1+(1+(1+0)) = 3)
      apply rt_over hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_push .op0 ByteArray.empty hcfg hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl) (by decide) (by decide)
      rw [← ms_enc_neg1, show ByteArray.empty = encodeScriptNum 0 from rfl]
      apply rt_lt hcfg hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl) hm1fit h0fit
      exact runsTo_refl _
    have hIf := runsTo_if_enter
      { ops := m2v2FnOps_86, ip := 25, codeSep := cs,
        stack := encodeBool true :: rItem :: ByteArray.mk #[0x81] :: rest,
        altStack := altAcc, controlStack := .loop 21 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (encodeBool true) (rItem :: ByteArray.mk #[0x81] :: rest) rfl hactL
      (by change 25 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 25) (by decide) rfl) rfl
    rw [show toBool (encodeBool true) = true from rfl] at hIf
    have hThen : RunsTo 1
        { ops := m2v2FnOps_86, ip := 26, codeSep := cs,
          stack := rItem :: ByteArray.mk #[0x81] :: rest,
          altStack := altAcc, controlStack := .cond true :: .loop 21 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_86, ip := 27, codeSep := cs,
          stack := ByteArray.mk #[0x01] :: rItem :: ByteArray.mk #[0x81] :: rest,
          altStack := altAcc, controlStack := .cond true :: .loop 21 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (rfl : 1+0 = 1)
      apply rt_smallInt 1 hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      rw [ms_enc_1]; exact runsTo_refl _
    have hElse := runsTo_else
      { ops := m2v2FnOps_86, ip := 27, codeSep := cs,
        stack := ByteArray.mk #[0x01] :: rItem :: ByteArray.mk #[0x81] :: rest,
        altStack := altAcc, controlStack := .cond true :: .loop 21 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true (.loop 21 false :: ctrl) rfl (by change 27 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 27) (by decide) rfl) rfl
    have hSkip := runsTo_skip_inactive
      { ops := m2v2FnOps_86, ip := 28, codeSep := cs,
        stack := ByteArray.mk #[0x01] :: rItem :: ByteArray.mk #[0x81] :: rest,
        altStack := altAcc, controlStack := .cond false :: .loop 21 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      3 rfl rfl (by change 28 + 3 ≤ m2v2FnOps_86.size; rw [fn86_size]; decide) (by simpa using hncElse)
    have hEnd := runsTo_endif
      { ops := m2v2FnOps_86, ip := 31, codeSep := cs,
        stack := ByteArray.mk #[0x01] :: rItem :: ByteArray.mk #[0x81] :: rest,
        altStack := altAcc, controlStack := .cond false :: .loop 21 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false (.loop 21 false :: ctrl) rfl (by change 31 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 31) (by decide) rfl) rfl
    have hExit := runsTo_until_exit
      { ops := m2v2FnOps_86, ip := 32, codeSep := cs,
        stack := ByteArray.mk #[0x01] :: rItem :: ByteArray.mk #[0x81] :: rest,
        altStack := altAcc, controlStack := .loop 21 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      21 ctrl (ByteArray.mk #[0x01]) _ rfl hact
      (by change 32 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 32) (by decide) rfl) rfl rfl rfl
    exact rt_cast_cost (by omega)
      (runsTo_trans hPre (runsTo_trans hIf (runsTo_trans hThen (runsTo_trans hElse (runsTo_trans hSkip (runsTo_trans hEnd hExit))))))
  | cons v tl ih =>
    intro altAcc hws
    have hv := hws v (by simp)
    have hPre : RunsTo 3
        { ops := m2v2FnOps_86, ip := 22, codeSep := cs,
          stack := rItem :: encodeScriptNum v :: (tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := altAcc, controlStack := .loop 21 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_86, ip := 25, codeSep := cs,
          stack := ByteArray.empty :: rItem :: encodeScriptNum v :: (tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := altAcc, controlStack := .loop 21 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      have hltF : decide (v < 0) = false := by simp; omega
      apply rt_cast_cost (rfl : 1+(1+(1+0)) = 3)
      apply rt_over hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_push .op0 ByteArray.empty hcfg hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl) (by decide) (by decide)
      rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
      apply rt_lt hcfg hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl) hv.2 h0fit
      rw [hltF]; exact runsTo_refl _
    have hIf := runsTo_if_enter
      { ops := m2v2FnOps_86, ip := 25, codeSep := cs,
        stack := ByteArray.empty :: rItem :: encodeScriptNum v :: (tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
        altStack := altAcc, controlStack := .loop 21 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      ByteArray.empty _ rfl hactL (by change 25 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 25) (by decide) rfl) rfl
    rw [show toBool ByteArray.empty = false from rfl] at hIf
    have hSkip := runsTo_skip_inactive
      { ops := m2v2FnOps_86, ip := 26, codeSep := cs,
        stack := rItem :: encodeScriptNum v :: (tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
        altStack := altAcc, controlStack := .cond false :: .loop 21 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      1 rfl rfl (by change 26 + 1 ≤ m2v2FnOps_86.size; rw [fn86_size]; decide) (by simpa using hncThen)
    have hElse := runsTo_else
      { ops := m2v2FnOps_86, ip := 27, codeSep := cs,
        stack := rItem :: encodeScriptNum v :: (tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
        altStack := altAcc, controlStack := .cond false :: .loop 21 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false (.loop 21 false :: ctrl) rfl (by change 27 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 27) (by decide) rfl) rfl
    have hBody : RunsTo 3
        { ops := m2v2FnOps_86, ip := 28, codeSep := cs,
          stack := rItem :: encodeScriptNum v :: (tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := altAcc, controlStack := .cond true :: .loop 21 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_86, ip := 31, codeSep := cs,
          stack := ByteArray.empty :: rItem :: (tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := encodeScriptNum v :: altAcc, controlStack := .cond true :: .loop 21 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (rfl : 1+(1+(1+0)) = 3)
      apply rt_swap hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_toAlt hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_push .op0 ByteArray.empty hcfg hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl) (by decide) (by decide)
      exact runsTo_refl _
    have hEnd := runsTo_endif
      { ops := m2v2FnOps_86, ip := 31, codeSep := cs,
        stack := ByteArray.empty :: rItem :: (tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
        altStack := encodeScriptNum v :: altAcc, controlStack := .cond true :: .loop 21 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true (.loop 21 false :: ctrl) rfl (by change 31 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 31) (by decide) rfl) rfl
    have hCont := runsTo_until_continue
      { ops := m2v2FnOps_86, ip := 32, codeSep := cs,
        stack := ByteArray.empty :: rItem :: (tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
        altStack := encodeScriptNum v :: altAcc, controlStack := .loop 21 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      21 ctrl ByteArray.empty _ rfl hact
      (by change 32 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 32) (by decide) rfl) rfl rfl rfl
    have hRec := ih (encodeScriptNum v :: altAcc) (fun u hu => hws u (by simp [hu]))
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
               List.cons_append, List.nil_append, List.length_cons]
    exact rt_cast_cost (by omega)
      (runsTo_trans hPre (runsTo_trans hIf (runsTo_trans hSkip (runsTo_trans hElse (runsTo_trans hBody (runsTo_trans hEnd (runsTo_trans hCont hRec)))))))

private theorem fn86_expand_from_alt (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (r : EF3) (hr : r.canonical) (altTail : List ByteArray) :
    ∀ (M : Nat), M ≤ 8 * PNat →
    ∀ (wsRev : List Int) (stkAcc : List ByteArray),
      (∀ v ∈ wsRev, PackedBound M v) →
      RunsTo (60 * wsRev.length + 25)
        { ops := m2v2FnOps_86, ip := 34, codeSep := cs,
          stack := encodeScriptNum (pack17 r) :: stkAcc,
          altStack := wsRev.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altTail,
          controlStack := .loop 33 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_86, ip := 59, codeSep := cs,
          stack := encodeScriptNum (pack17 r) :: ((m2v2ExpandEqStep r wsRev.reverse).map encodeScriptNum ++ stkAcc),
          altStack := altTail, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 33 false :: ctrl) = true := by simpa [executionIsActive] using hact
  have hactT : executionIsActive (.cond true :: .loop 33 false :: ctrl) = true := by simpa [executionIsActive] using hactL
  have hlk0 : fnLookup fn ByteArray.empty = some m2v2FnBody_46 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_46
  have hlk2 : fnLookup fn (encodeScriptNum 2) = some m2v2FnBody_48 :=
    m2v2_lk_small htbl 2 0x02 m2v2FnBody_48
      (encodeScriptNum_of_pos_bytes 2 [0x02] (ByteArray.mk #[0x02]) (by decide) (by decide) rfl (by omega) rfl)
      m2v2FnLookup_48
  have h0fit : FitsNum 0 := fitsNum_of_natAbs_lt 0 1 (by decide) (by decide)
  have hm1fit : FitsNum (-1) := fitsNum_of_natAbs_lt (-1) 1 (by decide) (by decide)
  have hfPP : FitsNum P_PACKED :=
    packedBound_fitsNum (M := 2 * PNat) (by unfold PNat; decide)
      ⟨PNat, PNat, PNat, by unfold PNat; decide, by unfold PNat; decide, by unfold PNat; decide, by unfold P_PACKED PNat B136 B272; decide⟩
  have hncThen : ∀ (k : Nat) (hk : k < 2), isNonControlOp (m2v2FnOps_86[38 + 1 + k]'(by rw [fn86_size]; omega)) = true := by
    intro k hk; match k with | 0 => rfl | 1 => rfl | _ + 2 => omega
  have hncElse : ∀ (k : Nat) (hk : k < 15), isNonControlOp (m2v2FnOps_86[38 + 1 + 2 + 1 + k]'(by rw [fn86_size]; omega)) = true := by
    intro k hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => rfl
    | _ + 15 => omega
  intro M hM wsRev; induction wsRev with
  | nil =>
    intro stkAcc _
    simp only [List.map_nil, List.nil_append, List.reverse_nil, m2v2ExpandEqStep, List.flatMap_nil, List.length_nil]
    have hPre : RunsTo 4
        { ops := m2v2FnOps_86, ip := 34, codeSep := cs,
          stack := encodeScriptNum (pack17 r) :: stkAcc,
          altStack := ByteArray.mk #[0x81] :: altTail, controlStack := .loop 33 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_86, ip := 38, codeSep := cs,
          stack := encodeBool true :: ByteArray.mk #[0x81] :: encodeScriptNum (pack17 r) :: stkAcc,
          altStack := altTail, controlStack := .loop 33 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (rfl : 1+(1+(1+(1+0))) = 4)
      apply rt_fromAlt hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_dup hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_push .op0 ByteArray.empty hcfg hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl) (by decide) (by decide)
      rw [← ms_enc_neg1, show ByteArray.empty = encodeScriptNum 0 from rfl]
      apply rt_lt hcfg hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl) hm1fit h0fit
      exact runsTo_refl _
    have hIf := runsTo_if_enter
      { ops := m2v2FnOps_86, ip := 38, codeSep := cs,
        stack := encodeBool true :: ByteArray.mk #[0x81] :: encodeScriptNum (pack17 r) :: stkAcc,
        altStack := altTail, controlStack := .loop 33 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (encodeBool true) _ rfl hactL (by change 38 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 38) (by decide) rfl) rfl
    rw [show toBool (encodeBool true) = true from rfl] at hIf
    have hThen : RunsTo 2
        { ops := m2v2FnOps_86, ip := 39, codeSep := cs,
          stack := ByteArray.mk #[0x81] :: encodeScriptNum (pack17 r) :: stkAcc,
          altStack := altTail, controlStack := .cond true :: .loop 33 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_86, ip := 41, codeSep := cs,
          stack := ByteArray.mk #[0x01] :: encodeScriptNum (pack17 r) :: stkAcc,
          altStack := altTail, controlStack := .cond true :: .loop 33 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (rfl : 1+(1+0) = 2)
      apply rt_drop hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_smallInt 1 hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      rw [ms_enc_1]; exact runsTo_refl _
    have hElse := runsTo_else
      { ops := m2v2FnOps_86, ip := 41, codeSep := cs,
        stack := ByteArray.mk #[0x01] :: encodeScriptNum (pack17 r) :: stkAcc,
        altStack := altTail, controlStack := .cond true :: .loop 33 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true (.loop 33 false :: ctrl) rfl (by change 41 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 41) (by decide) rfl) rfl
    have hSkip := runsTo_skip_inactive
      { ops := m2v2FnOps_86, ip := 42, codeSep := cs,
        stack := ByteArray.mk #[0x01] :: encodeScriptNum (pack17 r) :: stkAcc,
        altStack := altTail, controlStack := .cond false :: .loop 33 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      15 rfl rfl (by change 42 + 15 ≤ m2v2FnOps_86.size; rw [fn86_size]; decide) (by simpa using hncElse)
    have hEnd := runsTo_endif
      { ops := m2v2FnOps_86, ip := 57, codeSep := cs,
        stack := ByteArray.mk #[0x01] :: encodeScriptNum (pack17 r) :: stkAcc,
        altStack := altTail, controlStack := .cond false :: .loop 33 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false (.loop 33 false :: ctrl) rfl (by change 57 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 57) (by decide) rfl) rfl
    have hExit := runsTo_until_exit
      { ops := m2v2FnOps_86, ip := 58, codeSep := cs,
        stack := ByteArray.mk #[0x01] :: encodeScriptNum (pack17 r) :: stkAcc,
        altStack := altTail, controlStack := .loop 33 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      33 ctrl (ByteArray.mk #[0x01]) _ rfl hact
      (by change 58 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 58) (by decide) rfl) rfl rfl rfl
    exact rt_cast_cost (by omega)
      (runsTo_trans hPre (runsTo_trans hIf (runsTo_trans hThen (runsTo_trans hElse (runsTo_trans hSkip (runsTo_trans hEnd hExit))))))
  | cons v tl ih =>
    intro stkAcc hws
    have hvM : PackedBound M v := hws v (by simp)
    have hv8 : PackedBound (8 * PNat) v := packedBound_mono hM hvM
    have h8le : 8 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
    have h9le : 9 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
    have h9lt : 9 * PNat < 256 ^ 17 := by unfold PNat; decide
    have hfv : FitsNum v := packedBound_fitsNum h8le hv8
    have hvn : 0 ≤ v := packedBound_nonneg hv8
    let vr := EF3.mul (unpack17 v) r
    have hvrC : vr.canonical := sc_ef3_mul_canon _ _
    let v1 := pack17 vr
    let v0 := v + P_PACKED - v1
    have hfv1 : FitsNum v1 := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound _ hvrC)
    have hSub := ms_pack_add_P_sub hv8 hvrC h9lt
    have hfvP : FitsNum (v + P_PACKED) := by
      have hP2 : PackedBound (2 * PNat) P_PACKED :=
        ⟨PNat, PNat, PNat, by unfold PNat; decide, by unfold PNat; decide, by unfold PNat; decide, by unfold P_PACKED PNat B136 B272; decide⟩
      exact packedBound_fitsNum (M := 10 * PNat) (by unfold PNat; decide)
        (packedBound_mono (by omega) (sc_packedBound_add hv8 hP2))
    have hfv0 : FitsNum v0 := packedBound_fitsNum h9le hSub.1
    have hPre : RunsTo 4
        { ops := m2v2FnOps_86, ip := 34, codeSep := cs,
          stack := encodeScriptNum (pack17 r) :: stkAcc,
          altStack := encodeScriptNum v :: (tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altTail),
          controlStack := .loop 33 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_86, ip := 38, codeSep := cs,
          stack := ByteArray.empty :: encodeScriptNum v :: encodeScriptNum (pack17 r) :: stkAcc,
          altStack := tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altTail,
          controlStack := .loop 33 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      have hltF : decide (v < 0) = false := by simp; omega
      apply rt_cast_cost (rfl : 1+(1+(1+(1+0))) = 4)
      apply rt_fromAlt hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_dup hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_push .op0 ByteArray.empty hcfg hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl) (by decide) (by decide)
      rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
      apply rt_lt hcfg hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl) hfv h0fit
      rw [hltF]; exact runsTo_refl _
    have hIf := runsTo_if_enter
      { ops := m2v2FnOps_86, ip := 38, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum v :: encodeScriptNum (pack17 r) :: stkAcc,
        altStack := tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altTail,
        controlStack := .loop 33 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      ByteArray.empty _ rfl hactL (by change 38 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 38) (by decide) rfl) rfl
    rw [show toBool ByteArray.empty = false from rfl] at hIf
    have hSkip := runsTo_skip_inactive
      { ops := m2v2FnOps_86, ip := 39, codeSep := cs,
        stack := encodeScriptNum v :: encodeScriptNum (pack17 r) :: stkAcc,
        altStack := tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altTail,
        controlStack := .cond false :: .loop 33 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      2 rfl rfl (by change 39 + 2 ≤ m2v2FnOps_86.size; rw [fn86_size]; decide) (by simpa using hncThen)
    have hElse := runsTo_else
      { ops := m2v2FnOps_86, ip := 41, codeSep := cs,
        stack := encodeScriptNum v :: encodeScriptNum (pack17 r) :: stkAcc,
        altStack := tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altTail,
        controlStack := .cond false :: .loop 33 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false (.loop 33 false :: ctrl) rfl (by change 41 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 41) (by decide) rfl) rfl
    have hBody : RunsTo 50
        { ops := m2v2FnOps_86, ip := 42, codeSep := cs,
          stack := encodeScriptNum v :: encodeScriptNum (pack17 r) :: stkAcc,
          altStack := tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altTail,
          controlStack := .cond true :: .loop 33 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_86, ip := 57, codeSep := cs,
          stack := ByteArray.empty :: encodeScriptNum (pack17 r) :: encodeScriptNum v1 :: encodeScriptNum v0 :: stkAcc,
          altStack := tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altTail,
          controlStack := .cond true :: .loop 33 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+34+(1+(1+(1+1+(1+(1+(1+(1+(1+(1+(1+0)))))))))))))) = 50)
      apply rt_dup hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_smallInt 2 hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_pick hcfg hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl) (ms_fit_small 2 (by decide)) rfl
      apply rt_push .op0 ByteArray.empty hcfg hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl) (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn46_MULE_PK_unred_8x1 hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
        hlk0 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, v, pack17 r, _, hv8, pack17_packedBound r hr, rfl, by rw [sc_unpack17_pack17 hr]⟩
      apply rt_swap hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_smallInt 2 hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_invoke cert_m2v2_fn48_P_PK hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
        hlk2 decode_m2v2FnBody_48 ⟨hcfg, rfl, rfl, rfl, rfl⟩
      apply rt_add hcfg hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl) hfv hfPP hfvP
      apply rt_over hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_sub hcfg hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl) hfvP hfv1 hfv0
      apply rt_rot hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_rot hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_swap hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_push .op0 ByteArray.empty hcfg hactT (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl) (by decide) (by decide)
      exact runsTo_refl _
    have hEnd := runsTo_endif
      { ops := m2v2FnOps_86, ip := 57, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum (pack17 r) :: encodeScriptNum v1 :: encodeScriptNum v0 :: stkAcc,
        altStack := tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altTail,
        controlStack := .cond true :: .loop 33 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true (.loop 33 false :: ctrl) rfl (by change 57 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 57) (by decide) rfl) rfl
    have hCont := runsTo_until_continue
      { ops := m2v2FnOps_86, ip := 58, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum (pack17 r) :: encodeScriptNum v1 :: encodeScriptNum v0 :: stkAcc,
        altStack := tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altTail,
        controlStack := .loop 33 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      33 ctrl ByteArray.empty _ rfl hact
      (by change 58 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 58) (by decide) rfl) rfl rfl rfl
    have hRec := ih (encodeScriptNum v1 :: encodeScriptNum v0 :: stkAcc) (fun u hu => hws u (by simp [hu]))
    have hStepEq : (m2v2ExpandEqStep r (v :: tl).reverse).map encodeScriptNum ++ stkAcc =
        (m2v2ExpandEqStep r tl.reverse).map encodeScriptNum ++ encodeScriptNum v1 :: encodeScriptNum v0 :: stkAcc := by
      simp only [List.reverse_cons, m2v2ExpandEqStep, List.flatMap_append, List.flatMap_cons,
                 List.flatMap_nil, List.append_nil, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
                 List.cons_append, List.nil_append, v1, v0, vr]
    rw [hStepEq]; simp only [List.length_cons]
    exact rt_cast_cost (by omega)
      (runsTo_trans hPre (runsTo_trans hIf (runsTo_trans hSkip (runsTo_trans hElse (runsTo_trans hBody (runsTo_trans hEnd (runsTo_trans hCont hRec)))))))

private theorem m2v2ExpandEqStep_length (r : EF3) : ∀ ws : List Int, (m2v2ExpandEqStep r ws).length = 2 * ws.length
  | [] => rfl
  | _ :: tl => by
    simp only [m2v2ExpandEqStep, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
    have ih := m2v2ExpandEqStep_length r tl
    unfold m2v2ExpandEqStep at ih; rw [ih]; omega

private theorem fn86_outer (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (rest alt : List ByteArray) :
    ∀ (m : Nat) (remBuf : ByteArray) (ws : List Int) (M cnt : Nat),
      1 ≤ m → m ≤ 8 → remBuf.size = 24 * m →
      (∀ i < m, (decodeEF3_24 (remBuf.extract (24 * i) (24 * (i + 1)))).canonical) →
      M + (m - 1) * PNat ≤ 8 * PNat → (∀ v ∈ ws, PackedBound M v) →
      cnt = ws.length → cnt * 2 ^ m ≤ 1024 →
      RunsTo (92 * m + 71 * (ws.length * (2 ^ m - 1)))
        { ops := m2v2FnOps_86, ip := 6, codeSep := cs,
          stack := ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
          altStack := remBuf :: encodeScriptNum (Int.ofNat cnt) :: alt,
          controlStack := .loop 5 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_86, ip := 68, codeSep := cs,
          stack := (m2v2ExpandEqRounds (decodeEF3List remBuf m).reverse ws).map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
          altStack := ByteArray.empty :: encodeScriptNum (Int.ofNat (cnt * 2 ^ m)) :: alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 5 false :: ctrl) = true := by simpa [executionIsActive] using hact
  have hlk4 : fnLookup fn (encodeScriptNum 4) = some m2v2FnBody_50 :=
    m2v2_lk_small htbl 4 0x04 m2v2FnBody_50
      (encodeScriptNum_of_pos_bytes 4 [0x04] (ByteArray.mk #[0x04]) (by decide) (by decide) rfl (by omega) rfl)
      m2v2FnLookup_50
  intro m; induction m with
  | zero => intro _ _ _ _ h1; omega
  | succ k ih =>
    intro remBuf ws M cnt _ hkle hsz hcan hM hws hcnt hmaxCnt
    let rRem := remBuf.extract 0 (24 * k)
    let rBytes := remBuf.extract (24 * k) (24 * (k + 1))
    let r := decodeEF3_24 rBytes
    have hrC : r.canonical := by simpa [r, rBytes] using hcan k (by omega)
    have hrBytesSz : rBytes.size = 24 := by
      dsimp [rBytes]; rw [ba_size_extract remBuf (24 * k) (24 * (k + 1)) (by omega)]; omega
    have hrRemSz : rRem.size = 24 * k := by
      dsimp [rRem]; rw [ba_size_extract remBuf 0 (24 * k) (by omega)]; omega
    have hremSzD : remBuf.data.size = 24 * (k + 1) := hsz
    have hSub24 : Int.ofNat (24 * (k + 1)) - Int.ofNat 24 = Int.ofNat (24 * k) := by
      simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.natCast_add]; omega
    have hAddCnt : Int.ofNat cnt + Int.ofNat cnt = Int.ofNat (2 * cnt) := by
      simp only [Int.ofNat_eq_natCast, Int.natCast_mul]; omega
    have hM8 : M ≤ 8 * PNat := by
      have : 0 ≤ k * PNat := Nat.zero_le _
      omega
    have h8le : 8 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
    have h9lt : 9 * PNat < 256 ^ 17 := by unfold PNat; decide
    have hO1 : RunsTo 46
        { ops := m2v2FnOps_86, ip := 6, codeSep := cs,
          stack := ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
          altStack := remBuf :: encodeScriptNum (Int.ofNat cnt) :: alt,
          controlStack := .loop 5 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_86, ip := 22, codeSep := cs,
          stack := encodeScriptNum (pack17 r) :: (ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := ByteArray.mk #[0x81] :: rRem :: encodeScriptNum (Int.ofNat (2 * cnt)) :: alt,
          controlStack := .loop 21 false :: .loop 5 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      have hcntLt : 2 * cnt < 1000000 := by
        have h2p : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; have := Nat.one_le_pow k 2 (by decide); omega
        have : cnt * 2 ≤ cnt * 2 ^ (k + 1) := Nat.mul_le_mul_left cnt h2p
        omega
      apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+30+(1+(1+1)))))))))))))) = 46)
      apply rt_fromAlt hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_size hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      rw [hremSzD]
      apply rt_push (.direct 1) _ hcfg hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl) (by decide) (by decide)
      rw [ms_enc_24]
      apply rt_sub hcfg hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
        (ms_fit_small (24 * (k + 1)) (by omega)) (ms_fit_small 24 (by decide))
        (by rw [hSub24]; exact ms_fit_small (24 * k) (by omega))
      rw [hSub24]
      apply rt_split hcfg hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
        (ms_fit_small (24 * k) (by omega)) (by omega)
      rw [show remBuf.extract (24 * k) remBuf.size = rBytes by dsimp [rBytes]; rw [hsz]]
      apply rt_swap hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_fromAlt hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_dup hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_add hcfg hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
        (ms_fit_small cnt (by omega)) (ms_fit_small cnt (by omega))
        (by rw [hAddCnt]; exact ms_fit_small (2 * cnt) hcntLt)
      rw [hAddCnt]
      apply rt_toAlt hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_toAlt hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_smallInt 4 hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
        hlk4 decode_m2v2FnBody_50 ⟨hcfg, rfl, rfl, rfl, rBytes, _, hrBytesSz, hrC, rfl, rfl⟩
      apply rt_op1Negate hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_toAlt hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      exact runsTo_begin _ rfl hactL (by change 21 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 21) (by decide) rfl)
    have hO2 := fn86_drain_to_alt tx idx cfg hcfg fn cs (.loop 5 false :: ctrl) hactL
      (encodeScriptNum (pack17 r)) rest ws (ByteArray.mk #[0x81] :: rRem :: encodeScriptNum (Int.ofNat (2 * cnt)) :: alt)
      (fun v hv => ⟨packedBound_nonneg (hws v hv), packedBound_fitsNum h8le (packedBound_mono hM8 (hws v hv))⟩)
    have hBeg2 := runsTo_begin
      { ops := m2v2FnOps_86, ip := 33, codeSep := cs,
        stack := encodeScriptNum (pack17 r) :: ByteArray.mk #[0x81] :: rest,
        altStack := ws.reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rRem :: encodeScriptNum (Int.ofNat (2 * cnt)) :: alt,
        controlStack := .loop 5 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      rfl hactL (by change 33 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 33) (by decide) rfl)
    have hO3 := fn86_expand_from_alt tx idx cfg hcfg fn htbl cs (.loop 5 false :: ctrl) hactL r hrC
      (rRem :: encodeScriptNum (Int.ofNat (2 * cnt)) :: alt) M hM8 ws.reverse (ByteArray.mk #[0x81] :: rest)
      (fun v hv => hws v (List.mem_reverse.mp hv))
    rw [List.reverse_reverse, List.length_reverse] at hO3
    let ws' := m2v2ExpandEqStep r ws
    have hws'Len : ws'.length = 2 * ws.length := m2v2ExpandEqStep_length r ws
    have hws'B : ∀ v ∈ ws', PackedBound (M + PNat) v := by
      intro v hv
      simp only [ws', m2v2ExpandEqStep, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with ⟨u, hu, rfl | rfl⟩
      · exact packedBound_mono (by omega) (pack17_packedBound _ (sc_ef3_mul_canon _ _))
      · exact (ms_pack_add_P_sub (hws u hu) (sc_ef3_mul_canon _ _) (by omega)).1
    have hO4 : RunsTo 8
        { ops := m2v2FnOps_86, ip := 59, codeSep := cs,
          stack := encodeScriptNum (pack17 r) :: (ws'.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := rRem :: encodeScriptNum (Int.ofNat (2 * cnt)) :: alt,
          controlStack := .loop 5 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_86, ip := 67, codeSep := cs,
          stack := encodeBool (24 * k == 0) :: (ws'.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := rRem :: encodeScriptNum (Int.ofNat (2 * cnt)) :: alt,
          controlStack := .loop 5 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      have hrRemSzD : rRem.data.size = 24 * k := hrRemSz
      apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+0))))))) = 8)
      apply rt_drop hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_fromAlt hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_dup hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_size hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      rw [hrRemSzD]
      apply rt_nip hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_not hcfg hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl) (ms_fit_small (24 * k) (by omega))
      rw [ms_notBool (24 * k)]
      apply rt_swap hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      apply rt_toAlt hactL (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      exact runsTo_refl _
    have hListEq : (decodeEF3List remBuf (k + 1)).reverse = r :: (decodeEF3List rRem k).reverse := by
      simp only [decodeEF3List, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      have hrEq : decodeEF3_24 (remBuf.extract (24 * k) (24 * (k + 1))) = r := rfl
      rw [hrEq]
      apply congrArg (r :: ·)
      apply congrArg List.reverse
      dsimp [rRem]
      have hsub : ∀ n ≤ k, decodeEF3List (remBuf.extract 0 (24 * k)) n = decodeEF3List remBuf n := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ j ihj =>
          intro hj
          simp only [decodeEF3List, ihj (by omega)]
          have he := ba_extract_extract remBuf 0 (24 * k) (24 * j) 24 (by omega) (by omega)
          rw [show 0 + 24 * j = 24 * j by omega, show 24 * j + 24 = 24 * (j + 1) by omega] at he
          rw [he]
      exact (hsub k (Nat.le_refl k)).symm
    rw [hListEq]; simp only [m2v2ExpandEqRounds]
    have hBodyAll := runsTo_trans hO1 (runsTo_trans hO2 (runsTo_trans hBeg2 (runsTo_trans hO3 hO4)))
    cases k with
    | zero =>
      have hrEmpty : rRem = ByteArray.empty := ms_ba_empty_of_size_zero hrRemSz
      rw [hrEmpty] at hBodyAll
      have hExit := runsTo_until_exit
        { ops := m2v2FnOps_86, ip := 67, codeSep := cs,
          stack := encodeBool true :: (ws'.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := ByteArray.empty :: encodeScriptNum (Int.ofNat (2 * cnt)) :: alt,
          controlStack := .loop 5 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        5 ctrl (encodeBool true) _ rfl hact (by change 67 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 67) (by decide) rfl) rfl rfl (by decide)
      have hFin := runsTo_trans hBodyAll hExit
      rw [show 2 * cnt = cnt * 2 ^ 1 by omega] at hFin
      exact rt_cast_cost (by omega) hFin
    | succ k' =>
      have hNE : (24 * (k' + 1) == 0) = false := by rw [beq_eq_false_iff_ne]; omega
      rw [hNE] at hBodyAll
      have hCont := runsTo_until_continue
        { ops := m2v2FnOps_86, ip := 67, codeSep := cs,
          stack := encodeBool false :: (ws'.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := rRem :: encodeScriptNum (Int.ofNat (2 * cnt)) :: alt,
          controlStack := .loop 5 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        5 ctrl (encodeBool false) _ rfl hact (by change 67 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 67) (by decide) rfl) rfl rfl (by decide)
      have hrRemCan : ∀ i < k' + 1, (decodeEF3_24 (rRem.extract (24 * i) (24 * (i + 1)))).canonical := by
        intro i hi
        have he := ba_extract_extract remBuf 0 (24 * (k' + 1)) (24 * i) 24 (by omega) (by omega)
        rw [show 0 + 24 * i = 24 * i by omega, show 24 * i + 24 = 24 * (i + 1) by omega] at he
        dsimp [rRem]; rw [he]; exact hcan i (by omega)
      have hM' : M + PNat + (k' + 1 - 1) * PNat ≤ 8 * PNat := by
        have : (k' + 1 + 1 - 1) * PNat = PNat + (k' + 1 - 1) * PNat := by
          rw [show k' + 1 + 1 - 1 = 1 + (k' + 1 - 1) by omega, Nat.add_mul, Nat.one_mul]
        omega
      have hPow2 : 2 * cnt * 2 ^ (k' + 1) = cnt * 2 ^ (k' + 2) := by
        rw [Nat.pow_succ 2 (k' + 1),
            Nat.mul_comm 2 cnt, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ (k' + 1))]
      have hRec := ih rRem ws' (M + PNat) (2 * cnt) (by omega) (by omega) hrRemSz hrRemCan hM' hws'B
        (by omega) (by rw [hPow2]; exact hmaxCnt)
      rw [hPow2] at hRec
      have hAll := runsTo_trans hBodyAll (runsTo_trans hCont hRec)
      have hCost : 46 + (11 * ws.length + 11 + (1 + (60 * ws.length + 25 + 8))) + (1 + (92 * (k' + 1) + 71 * (ws'.length * (2 ^ (k' + 1) - 1)))) =
          92 * (k' + 2) + 71 * (ws.length * (2 ^ (k' + 2) - 1)) := by
        have hge : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_pow _ _ (by decide)
        have hwsPow : ws.length * (2 ^ (k' + 2) - 1) = ws.length + ws'.length * (2 ^ (k' + 1) - 1) := by
          rw [hws'Len, Nat.pow_succ]
          have h1 : 2 ^ (k' + 1) * 2 - 1 = 1 + 2 * (2 ^ (k' + 1) - 1) := by omega
          rw [h1, Nat.mul_add, Nat.mul_one, Nat.mul_comm 2 ws.length, Nat.mul_assoc]
        rw [hwsPow]; omega
      exact rt_cast_cost hCost hAll

/-- **Certified `m2v2FnOps_86` (`id = 0x2b`, `EXPAND_EQ`, 73 ops):**
    Expands `k` (`1 ≤ k ≤ 8`) canonical `EF3` challenges (`24 * k` bytes) into the `2^k`-element
    equality tensor `m2v2ExpandEqSpec (decodeEF3List rBuf k)` in 17B-slot Kronecker form
    (which unpacks via `m2v2ExpandEqSpec_unpack` to `m2v2ExpandEqEF3`). -/
theorem cert_m2v2_fn86_EXPAND_EQ :
    FnSpec m2v2FnOps_86 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (rBuf : ByteArray) (rest : List ByteArray),
        1 ≤ k ∧ k ≤ 8 ∧ rBuf.size = 24 * k ∧
        (∀ i < k, (decodeEF3_24 (rBuf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        cost = 11 + 92 * k + 71 * (2 ^ k - 1) ∧
        sin = rBuf :: rest ∧
        sout = (m2v2ExpandEqSpec (decodeEF3List rBuf k)).map encodeScriptNum ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, k, rBuf, rest, hk1, hk8, hrSz, hrCan, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hPre : RunsTo 6
      { ops := m2v2FnOps_86, ip := 0, codeSep := cs, stack := rBuf :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_86, ip := 6, codeSep := cs,
        stack := ([1] : List Int).map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
        altStack := rBuf :: encodeScriptNum (Int.ofNat 1) :: altOut,
        controlStack := .loop 5 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+1)))) = 6)
    apply rt_smallInt 1 hact (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
    apply rt_toAlt hact (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
    apply rt_toAlt hact (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
    apply rt_op1Negate hact (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
    apply rt_smallInt 1 hact (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
    exact runsTo_begin _ rfl hact (by change 5 < m2v2FnOps_86.size; rw [fn86_size]; decide) (fn86_op_of_get (i := 5) (by decide) rfl)
  have hOneB : ∀ v ∈ ([1] : List Int), PackedBound PNat v := by
    intro v hv; simp at hv; subst hv
    exact ⟨1, 0, 0, by unfold PNat; decide, by unfold PNat; decide, by unfold PNat; decide, rfl⟩
  have hPowBound : 1 * 2 ^ k ≤ 1024 := by
    have : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hk8
    omega
  have hM : PNat + (k - 1) * PNat ≤ 8 * PNat := by
    have h1 : PNat + (k - 1) * PNat = k * PNat := by
      conv => rhs; rw [show k = 1 + (k - 1) by omega]; rw [Nat.add_mul, Nat.one_mul]
    rw [h1]; exact Nat.mul_le_mul_right PNat hk8
  have hLoop := fn86_outer tx idx cfg hcfg fnOut htbl cs ctrl hact rest altOut k rBuf [1] PNat 1
    hk1 hk8 hrSz hrCan hM hOneB rfl hPowBound
  simp only [List.length_singleton, Nat.one_mul] at hLoop
  let outWs := m2v2ExpandEqSpec (decodeEF3List rBuf k)
  have houtLen : outWs.length = 2 ^ k := by
    have hLen : ∀ (ls : List EF3) (ws : List Int), (m2v2ExpandEqRounds ls ws).length = ws.length * 2 ^ ls.length := by
      intro ls; induction ls with
      | nil => intro ws; simp [m2v2ExpandEqRounds]
      | cons r tl ih =>
        intro ws; simp only [m2v2ExpandEqRounds, ih, List.length_cons, Nat.pow_succ]
        have hstep : (m2v2ExpandEqStep r ws).length = 2 * ws.length := by
          dsimp [m2v2ExpandEqStep]; induction ws with | nil => rfl | cons _ t iht => simp [iht]; omega
        rw [hstep, Nat.mul_comm 2 ws.length, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ tl.length)]
    have := hLen (decodeEF3List rBuf k).reverse [1]
    rw [List.length_reverse, ms_decodeEF3List_len] at this
    simpa [outWs, m2v2ExpandEqSpec] using this
  have hRoll : removeAt (2 ^ k) (outWs.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest) =
      some (ByteArray.mk #[0x81], outWs.map encodeScriptNum ++ rest) := by
    have hgen : ∀ (xs : List ByteArray) (y : ByteArray) (ys : List ByteArray),
        removeAt xs.length (xs ++ y :: ys) = some (y, xs ++ ys) := by
      intro xs; induction xs with
      | nil => intro y ys; rfl
      | cons hd tl ih => intro y ys; simp [removeAt, ih]
    simpa [houtLen] using hgen (outWs.map encodeScriptNum) (ByteArray.mk #[0x81]) rest
  have hPost : RunsTo 5
      { ops := m2v2FnOps_86, ip := 68, codeSep := cs,
        stack := outWs.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
        altStack := ByteArray.empty :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_86, ip := m2v2FnOps_86.size, codeSep := cs,
        stack := outWs.map encodeScriptNum ++ rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [fn86_size]
    apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+0)))) = 5)
    apply rt_fromAlt hact (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
    apply rt_drop hact (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
    apply rt_roll hcfg hact (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
      (ms_fit_small (2 ^ k) (by omega)) hRoll
    apply rt_drop hact (by rw [fn86_size]; decide) (fn86_op_of_get (by decide) rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans hPre (runsTo_trans hLoop hPost))

/-! ## Section 2: `fn87` (`EVAL_SHIFT`, `id = 0x33`, 66 ops) -/

/-- Pure 51-byte packed-chunk Horner step matching `EVAL_SHIFT` (`fn87`):
    processes `cs` right-to-left (`c_{k-1}, ..., c_0`), returning `(sumAcc + ∑ c_i, h_0)`
    where `h_{k-1} = c_{k-1}` and `h_i = mulCol17Pk (colsk gamma) (unpack17 h_{i+1}) + c_i`. -/
def m2v2ShiftHornerAcc (gamma : EF3) : List Int → Int → Int → Int × Int
  | [], h, s => (h, s)
  | c :: cs, h, s =>
    m2v2ShiftHornerAcc gamma cs (mulCol17Pk (colsk gamma) (unpack17 h) + c) (s + c)

/-- Decode `k` 51-byte `ByteArray` chunks from `buf` via `decodeScriptNum`. -/
def m2v2Decode51Slice (buf : ByteArray) (k : Nat) : List Int :=
  (List.range k).map (fun i => decodeScriptNum (buf.extract (51 * i) (51 * (i + 1))))

/-- Exact packed output `(valOut, sumOut)` of `EVAL_SHIFT` (`fn87`) on `k ≥ 1` 51B chunks. -/
def m2v2EvalShiftSpec (gamma : EF3) (cs : List Int) (valAcc sumAcc : Int) : Int × Int :=
  match cs.reverse with
  | [] => (valAcc, sumAcc)
  | cLast :: restRev =>
    let (h0, sumFinal) := m2v2ShiftHornerAcc gamma restRev cLast (sumAcc + cLast)
    (valAcc + mulCol17Pk (colsk gamma) (unpack17 h0), sumFinal)

/-- Pure `EF3` algebraic shift evaluation:
    `(valAcc + ∑_{i=0}^{k-1} c_i · γ^{i+1}, sumAcc + ∑_{i=0}^{k-1} c_i)`. -/
def m2v2EvalShiftEF3 (gamma : EF3) (cs : List EF3) (valAcc sumAcc : EF3) : EF3 × EF3 :=
  let h := cs.foldr (fun c acc => EF3.add c (EF3.mul gamma acc)) EF3.zero
  let s := cs.foldl EF3.add sumAcc
  (EF3.add valAcc (EF3.mul gamma h), s)

private theorem fn87_size : m2v2FnOps_87.size = 66 := by decide

private theorem fn87_op_of_get {i : Nat} (hi : i < 66) {op : Opcode}
    (h : m2v2FnOps_87[i]'(by rw [fn87_size]; exact hi) = op) :
    m2v2FnOps_87[i]'(by rw [fn87_size]; exact hi) = op := h

private theorem ms_mulCol17Pk_packedBound (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    PackedBound (3 * PNat ^ 2) (mulCol17Pk (colsk a) b) := by
  have hw1 : FpCanon ((7 * a.c1) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw2 : FpCanon ((7 * a.c2) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hml : ∀ u v : Nat, u < PNat → v < PNat → u * v < PNat ^ 2 := fun u v hu hv => by
    rw [Nat.pow_two]; exact Nat.mul_lt_mul_of_lt_of_lt hu hv
  let a0 := a.c0.toNat; let a1 := a.c1.toNat; let a2 := a.c2.toNat
  let u1 := ((7 * a.c1) % P).toNat; let u2 := ((7 * a.c2) % P).toNat
  let b0 := b.c0.toNat; let b1 := b.c1.toNat; let b2 := b.c2.toNat
  have ha0 := fpCanon_toNat_lt ha.1; have ha1 := fpCanon_toNat_lt ha.2.1; have ha2 := fpCanon_toNat_lt ha.2.2
  have hu1 := fpCanon_toNat_lt hw1; have hu2 := fpCanon_toNat_lt hw2
  have hb0 := fpCanon_toNat_lt hb.1; have hb1 := fpCanon_toNat_lt hb.2.1; have hb2 := fpCanon_toNat_lt hb.2.2
  refine ⟨b0 * a0 + b1 * u2 + b2 * u1, b0 * a1 + b1 * a0 + b2 * u2, b0 * a2 + b1 * a1 + b2 * a0, ?_, ?_, ?_, ?_⟩
  · have := hml b0 a0 hb0 ha0; have := hml b1 u2 hb1 hu2; have := hml b2 u1 hb2 hu1; omega
  · have := hml b0 a1 hb0 ha1; have := hml b1 a0 hb1 ha0; have := hml b2 u2 hb2 hu2; omega
  · have := hml b0 a2 hb0 ha2; have := hml b1 a1 hb1 ha1; have := hml b2 a0 hb2 ha0; omega
  · unfold mulCol17Pk colsk; dsimp only
    have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
    rw [hB1, hB2]
    have hnat : ∀ (B : Nat),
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

private theorem ms_unpack17_canon (v : Int) : (unpack17 v).canonical := by
  unfold unpack17 EF3.canonical FpCanon
  exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem fn87_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (gamma : EF3) (hgamma : gamma.canonical)
    (valAcc : Int) (rest altTail : List ByteArray) :
    ∀ (m : Nat) (rem : ByteArray) (h sumCur : Int) (Ms : Nat),
      1 ≤ m → rem.size = 51 * m → rem.size ≤ 10000 →
      PackedBound (4 * PNat ^ 2) h →
      PackedBound Ms sumCur → Ms + m * (8 * PNat) ≤ 128 * 256 ^ 16 →
      (∀ i < m, PackedBound (8 * PNat) (decodeScriptNum (rem.extract (51 * i) (51 * (i + 1))))) →
      RunsTo (55 * m)
        { ops := m2v2FnOps_87, ip := 27, codeSep := cs,
          stack := rem :: encodeScriptNum h :: encodeScriptNum sumCur ::
                   encodeScriptNum (colsk gamma).2.2 :: encodeScriptNum (colsk gamma).2.1 :: encodeScriptNum (colsk gamma).1 ::
                   encodeScriptNum valAcc :: rest,
          altStack := altTail, controlStack := .loop 26 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_87, ip := 55, codeSep := cs,
          stack := ByteArray.empty ::
                   encodeScriptNum (m2v2ShiftHornerAcc gamma (m2v2Decode51Slice rem m).reverse h sumCur).1 ::
                   encodeScriptNum (m2v2ShiftHornerAcc gamma (m2v2Decode51Slice rem m).reverse h sumCur).2 ::
                   encodeScriptNum (colsk gamma).2.2 :: encodeScriptNum (colsk gamma).2.1 :: encodeScriptNum (colsk gamma).1 ::
                   encodeScriptNum valAcc :: rest,
          altStack := altTail, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 26 false :: ctrl) = true := by simpa [executionIsActive] using hact
  have hlk69 : fnLookup fn (ByteArray.mk #[0x29]) = some m2v2FnBody_69 :=
    m2v2FnLookup_of_hasTable htbl m2v2FnLookup_69
  have h4le : 4 * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h8le : 8 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h3p8 : 3 * PNat ^ 2 + 8 * PNat ≤ 4 * PNat ^ 2 := by unfold PNat; decide
  intro m; induction m with
  | zero => intro _ _ _ _ h1; omega
  | succ k ih =>
    intro rem h sumCur Ms _ hsz hmax hh hsum hMs hchunks
    let remNext := rem.extract 0 (51 * k)
    let cBytes := rem.extract (51 * k) (51 * (k + 1))
    let c := decodeScriptNum cBytes
    have hcB : PackedBound (8 * PNat) c := hchunks k (by omega)
    have hfc : FitsNum c := packedBound_fitsNum h8le hcB
    have hremNextSz : remNext.size = 51 * k := by
      dsimp [remNext]; rw [ba_size_extract rem 0 (51 * k) (by omega)]; omega
    have hremSzD : rem.data.size = 51 * (k + 1) := hsz
    have hSub51 : Int.ofNat (51 * (k + 1)) - Int.ofNat 51 = Int.ofNat (51 * k) := by
      simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.natCast_add]; omega
    have hSumNextB : PackedBound (Ms + 8 * PNat) (sumCur + c) := sc_packedBound_add hsum hcB
    have hMs1 : Ms + 8 * PNat ≤ 128 * 256 ^ 16 := by
      have : 1 * (8 * PNat) ≤ (k + 1) * (8 * PNat) := Nat.mul_le_mul_right (8 * PNat) (by omega)
      omega
    have hfsum : FitsNum sumCur := packedBound_fitsNum (by omega) hsum
    have hfsum' : FitsNum (sumCur + c) := packedBound_fitsNum hMs1 hSumNextB
    rcases hh with ⟨h0, h1, h2, hh0, hh1, hh2, hhEq⟩
    have h4lt16 : 4 * PNat ^ 2 < 128 * 256 ^ 16 := by unfold PNat; decide
    have h4lt17 : 4 * PNat ^ 2 < 256 ^ 17 := by unfold PNat; decide
    have huH : unpack17 h = ⟨Int.ofNat h0 % P, Int.ofNat h1 % P, Int.ofNat h2 % P⟩ := by
      rw [hhEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
    let prod := mulCol17Pk (colsk gamma) (unpack17 h)
    have hprodB : PackedBound (3 * PNat ^ 2) prod := ms_mulCol17Pk_packedBound gamma (unpack17 h) hgamma (ms_unpack17_canon h)
    have hfprod : FitsNum prod := packedBound_fitsNum (by omega) hprodB
    have hhNextB : PackedBound (4 * PNat ^ 2) (prod + c) :=
      packedBound_mono h3p8 (sc_packedBound_add hprodB hcB)
    have hfhNext : FitsNum (prod + c) := packedBound_fitsNum h4le hhNextB
    have hStep : RunsTo 54
        { ops := m2v2FnOps_87, ip := 27, codeSep := cs,
          stack := rem :: encodeScriptNum h :: encodeScriptNum sumCur ::
                   encodeScriptNum (colsk gamma).2.2 :: encodeScriptNum (colsk gamma).2.1 :: encodeScriptNum (colsk gamma).1 ::
                   encodeScriptNum valAcc :: rest,
          altStack := altTail, controlStack := .loop 26 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_87, ip := 54, codeSep := cs,
          stack := encodeBool (51 * k == 0) :: remNext ::
                   encodeScriptNum (prod + c) :: encodeScriptNum (sumCur + c) ::
                   encodeScriptNum (colsk gamma).2.2 :: encodeScriptNum (colsk gamma).2.1 :: encodeScriptNum (colsk gamma).1 ::
                   encodeScriptNum valAcc :: rest,
          altStack := altTail, controlStack := .loop 26 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      have hremNextSzD : remNext.data.size = 51 * k := hremNextSz
      apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+27)+(1+(1+(1+(1+0)))))))))))))))))))))))))) = 54)
      apply rt_size hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      rw [hremSzD]
      apply rt_push (.direct 1) _ hcfg hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl) (by decide) (by decide)
      rw [ms_enc_51]
      apply rt_sub hcfg hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
        (ms_fit_small (51 * (k + 1)) (by omega)) (ms_fit_small 51 (by decide))
        (by rw [hSub51]; exact ms_fit_small (51 * k) (by omega))
      rw [hSub51]
      apply rt_split hcfg hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
        (ms_fit_small (51 * k) (by omega)) (by omega)
      rw [show rem.extract (51 * k) rem.size = cBytes by dsimp [cBytes]; rw [hsz]]
      apply rt_swap hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_toAlt hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_bin2num hcfg hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
        (by dsimp [cBytes]; change (rem.extract (51 * k) (51 * (k + 1))).size ≤ 10000; rw [ba_size_extract _ _ _ (by omega)]; omega) hfc
      apply rt_dup hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_smallInt 3 hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_roll hcfg hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl) (ms_fit_small 3 (by decide)) rfl
      apply rt_add hcfg hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl) hfc hfsum (by rw [Int.add_comm]; exact hfsum')
      rw [Int.add_comm c sumCur]
      apply rt_rot hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_rot hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_smallInt 5 hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_pick hcfg hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl) (ms_fit_small 5 (by decide)) rfl
      apply rt_smallInt 5 hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_pick hcfg hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl) (ms_fit_small 5 (by decide)) rfl
      apply rt_smallInt 5 hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_pick hcfg hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl) (ms_fit_small 5 (by decide)) rfl
      apply rt_smallInt 4 hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_roll hcfg hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl) (ms_fit_small 4 (by decide)) rfl
      apply rt_push (.direct 1) _ hcfg hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl) (by decide) (by decide)
      rw [hhEq]
      apply rt_invoke cert_m2v2_fn69_MUL_COL17_PK hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
        hlk69 decode_m2v2FnBody_69
        ⟨hcfg, rfl, rfl, rfl, gamma, h0, h1, h2, _, hgamma, by omega, by omega, by omega, rfl, rfl⟩
      rw [← huH]
      apply rt_add hcfg hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl) hfc hfprod (by rw [Int.add_comm]; exact hfhNext)
      rw [Int.add_comm c prod]
      apply rt_fromAlt hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_size hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      rw [hremNextSzD]
      apply rt_not hcfg hactL (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl) (ms_fit_small (51 * k) (by omega))
      rw [ms_notBool (51 * k)]
      exact runsTo_refl _
    have hListEq : (m2v2Decode51Slice rem (k + 1)).reverse = c :: (m2v2Decode51Slice remNext k).reverse := by
      unfold m2v2Decode51Slice
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      apply congrArg (c :: ·)
      apply congrArg List.reverse
      apply List.map_congr_left
      intro i hi; rw [List.mem_range] at hi
      have he := ba_extract_extract rem 0 (51 * k) (51 * i) 51 (by omega) (by omega)
      rw [show 0 + 51 * i = 51 * i by omega, show 51 * i + 51 = 51 * (i + 1) by omega] at he
      dsimp [remNext]; rw [he]
    rw [hListEq]; simp only [m2v2ShiftHornerAcc]
    cases k with
    | zero =>
      have hrEmpty : remNext = ByteArray.empty := ms_ba_empty_of_size_zero hremNextSz
      rw [hrEmpty] at hStep
      have hExit := runsTo_until_exit
        { ops := m2v2FnOps_87, ip := 54, codeSep := cs,
          stack := encodeBool true :: ByteArray.empty ::
                   encodeScriptNum (prod + c) :: encodeScriptNum (sumCur + c) ::
                   encodeScriptNum (colsk gamma).2.2 :: encodeScriptNum (colsk gamma).2.1 :: encodeScriptNum (colsk gamma).1 ::
                   encodeScriptNum valAcc :: rest,
          altStack := altTail, controlStack := .loop 26 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        26 ctrl (encodeBool true) _ rfl hact (by change 54 < m2v2FnOps_87.size; rw [fn87_size]; decide) (fn87_op_of_get (i := 54) (by decide) rfl) rfl rfl (by decide)
      exact rt_cast_cost (by omega) (runsTo_trans hStep hExit)
    | succ k' =>
      have hNE : (51 * (k' + 1) == 0) = false := by rw [beq_eq_false_iff_ne]; omega
      rw [hNE] at hStep
      have hCont := runsTo_until_continue
        { ops := m2v2FnOps_87, ip := 54, codeSep := cs,
          stack := encodeBool false :: remNext ::
                   encodeScriptNum (prod + c) :: encodeScriptNum (sumCur + c) ::
                   encodeScriptNum (colsk gamma).2.2 :: encodeScriptNum (colsk gamma).2.1 :: encodeScriptNum (colsk gamma).1 ::
                   encodeScriptNum valAcc :: rest,
          altStack := altTail, controlStack := .loop 26 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        26 ctrl (encodeBool false) _ rfl hact (by change 54 < m2v2FnOps_87.size; rw [fn87_size]; decide) (fn87_op_of_get (i := 54) (by decide) rfl) rfl rfl (by decide)
      have hSubChunks : ∀ i < k' + 1, PackedBound (8 * PNat) (decodeScriptNum (remNext.extract (51 * i) (51 * (i + 1)))) := by
        intro i hi
        have he := ba_extract_extract rem 0 (51 * (k' + 1)) (51 * i) 51 (by omega) (by omega)
        rw [show 0 + 51 * i = 51 * i by omega, show 51 * i + 51 = 51 * (i + 1) by omega] at he
        dsimp [remNext]; rw [he]; exact hchunks i (by omega)
      have hMs' : Ms + 8 * PNat + (k' + 1) * (8 * PNat) ≤ 128 * 256 ^ 16 := by
        have : (k' + 1 + 1) * (8 * PNat) = 8 * PNat + (k' + 1) * (8 * PNat) := by
          rw [show k' + 1 + 1 = 1 + (k' + 1) by omega, Nat.add_mul, Nat.one_mul]
        omega
      have hRec := ih remNext (prod + c) (sumCur + c) (Ms + 8 * PNat) (by omega) hremNextSz
        (by rw [hremNextSz]; omega) hhNextB hSumNextB hMs' hSubChunks
      exact rt_cast_cost (by omega) (runsTo_trans hStep (runsTo_trans hCont hRec))

/-- **Certified `m2v2FnOps_87` (`id = 0x33`, `EVAL_SHIFT`, 66 ops, cost `132 + 55 * (k - 1)`):**
    Splits `51 * k` (`k ≥ 2`) bytes of packed 17B-slot `EF3` coefficients from `packedVec`,
    updates `(valAcc, sumAcc)` via `m2v2EvalShiftSpec`, and leaves the unconsumed tail below. -/
theorem cert_m2v2_fn87_EVAL_SHIFT :
    FnSpec m2v2FnOps_87 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k Mv Ms : Nat) (gammaBytes packedVec : ByteArray) (valAcc sumAcc : Int) (rest : List ByteArray),
        2 ≤ k ∧ 51 * k ≤ packedVec.size ∧ packedVec.size ≤ 10000 ∧
        gammaBytes.size = 24 ∧ (decodeEF3_24 gammaBytes).canonical ∧
        PackedBound Mv valAcc ∧ Mv + 3 * PNat ^ 2 ≤ 128 * 256 ^ 16 ∧
        PackedBound Ms sumAcc ∧ Ms + k * (8 * PNat) ≤ 128 * 256 ^ 16 ∧
        (∀ i < k, PackedBound (8 * PNat) (decodeScriptNum (packedVec.extract (51 * i) (51 * (i + 1))))) ∧
        cost = 132 + 55 * (k - 1) ∧
        sin = encodeScriptNum (Int.ofNat (51 * k)) :: gammaBytes ::
              encodeScriptNum valAcc :: encodeScriptNum sumAcc :: packedVec :: rest ∧
        let res := m2v2EvalShiftSpec (decodeEF3_24 gammaBytes) (m2v2Decode51Slice (packedVec.extract 0 (51 * k)) k) valAcc sumAcc
        sout = encodeScriptNum res.1 :: encodeScriptNum res.2 :: packedVec.extract (51 * k) packedVec.size :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, k, Mv, Ms, gammaBytes, packedVec, valAcc, sumAcc, rest,
     hk2, hpkSz, hpkMax, hgsz, hgcan, hvalB, hMv, hsumB, hMs, hchunks, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hlk61 : fnLookup fnOut (ByteArray.mk #[0x16]) = some m2v2FnBody_61 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_61
  have hlk53 : fnLookup fnOut (encodeScriptNum 7) = some m2v2FnBody_53 :=
    m2v2_lk_small htbl 7 0x07 m2v2FnBody_53
      (encodeScriptNum_of_pos_bytes 7 [0x07] (ByteArray.mk #[0x07]) (by decide) (by decide) rfl (by omega) rfl)
      m2v2FnLookup_53
  have hlk69 : fnLookup fnOut (ByteArray.mk #[0x29]) = some m2v2FnBody_69 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_69
  cases k with
  | zero => omega
  | succ k' =>
    let gamma := decodeEF3_24 gammaBytes
    let head := packedVec.extract 0 (51 * (k' + 1))
    let tail := packedVec.extract (51 * (k' + 1)) packedVec.size
    let headRem := head.extract 0 (51 * k')
    let cLastBytes := head.extract (51 * k') (51 * (k' + 1))
    let cLast := decodeScriptNum cLastBytes
    have hheadSz : head.size = 51 * (k' + 1) := by dsimp [head]; rw [ba_size_extract _ 0 _ (by omega)]; omega
    have hheadSzD : head.data.size = 51 * (k' + 1) := hheadSz
    have hheadRemSz : headRem.size = 51 * k' := by dsimp [headRem]; rw [ba_size_extract _ 0 _ (by omega)]; omega
    have hcLastEq : cLastBytes = packedVec.extract (51 * k') (51 * (k' + 1)) := by
      dsimp [cLastBytes, head]
      have he := ba_extract_extract packedVec 0 (51 * (k' + 1)) (51 * k') 51 (by omega) (by omega)
      rw [show 0 + 51 * k' = 51 * k' by omega, show 51 * k' + 51 = 51 * (k' + 1) by omega] at he
      exact he
    have hcLastB : PackedBound (8 * PNat) cLast := by dsimp [cLast]; rw [hcLastEq]; exact hchunks k' (by omega)
    have h8le : 8 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
    have h4le : 4 * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
    have h8le4 : 8 * PNat ≤ 4 * PNat ^ 2 := by unfold PNat; decide
    have hfcLast : FitsNum cLast := packedBound_fitsNum h8le hcLastB
    have hMs1 : Ms + 8 * PNat ≤ 128 * 256 ^ 16 := by
      have : 1 * (8 * PNat) ≤ (k' + 1) * (8 * PNat) := Nat.mul_le_mul_right (8 * PNat) (by omega)
      omega
    have hfsum : FitsNum sumAcc := packedBound_fitsNum (by omega) hsumB
    have hSum1B : PackedBound (Ms + 8 * PNat) (sumAcc + cLast) := sc_packedBound_add hsumB hcLastB
    have hfsum1 : FitsNum (sumAcc + cLast) := packedBound_fitsNum hMs1 hSum1B
    have hSub51 : Int.ofNat (51 * (k' + 1)) - Int.ofNat 51 = Int.ofNat (51 * k') := by
      simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.natCast_add]; omega
    have hPre : RunsTo 94
        { ops := m2v2FnOps_87, ip := 0, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (51 * (k' + 1))) :: gammaBytes ::
                   encodeScriptNum valAcc :: encodeScriptNum sumAcc :: packedVec :: rest,
          altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_87, ip := 27, codeSep := cs,
          stack := headRem :: encodeScriptNum cLast :: encodeScriptNum (sumAcc + cLast) ::
                   encodeScriptNum (colsk gamma).2.2 :: encodeScriptNum (colsk gamma).2.1 :: encodeScriptNum (colsk gamma).1 ::
                   encodeScriptNum valAcc :: rest,
          altStack := tail :: altOut, controlStack := .loop 26 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+24+(1+(1+43+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+1))))))))))))))))))))))))) = 94)
      apply rt_smallInt 4 hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_roll hcfg hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl) (ms_fit_small 4 (by decide)) rfl
      apply rt_swap hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_split hcfg hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl) (ms_fit_small (51 * (k' + 1)) (by omega)) hpkSz
      apply rt_toAlt hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_swap hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_push (.direct 1) _ hcfg hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl) (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn61_UNP_EF hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
        hlk61 decode_m2v2FnBody_61 ⟨hcfg, rfl, rfl, rfl, gammaBytes, _, hgsz, hgcan, rfl, rfl⟩
      apply rt_smallInt 7 hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_invoke cert_m2v2_fn53_COLSK hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
        hlk53 decode_m2v2FnBody_53 ⟨hcfg, rfl, rfl, rfl, gamma, _, hgcan, rfl, rfl⟩
      apply rt_smallInt 5 hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_roll hcfg hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl) (ms_fit_small 5 (by decide)) rfl
      apply rt_smallInt 4 hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_roll hcfg hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl) (ms_fit_small 4 (by decide)) rfl
      apply rt_size hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      rw [hheadSzD]
      apply rt_push (.direct 1) _ hcfg hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl) (by decide) (by decide)
      rw [ms_enc_51]
      apply rt_sub hcfg hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
        (ms_fit_small (51 * (k' + 1)) (by omega)) (ms_fit_small 51 (by decide))
        (by rw [hSub51]; exact ms_fit_small (51 * k') (by omega))
      rw [hSub51]
      apply rt_split hcfg hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
        (ms_fit_small (51 * k') (by omega)) (by rw [hheadSz]; omega)
      rw [show head.extract (51 * k') head.size = cLastBytes by dsimp [cLastBytes]; rw [hheadSz]]
      apply rt_swap hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_toAlt hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_bin2num hcfg hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
        (by dsimp [cLastBytes]; change (head.extract (51 * k') (51 * (k' + 1))).size ≤ 10000; rw [ba_size_extract _ _ _ (by omega)]; omega) hfcLast
      apply rt_dup hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_rot hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_add hcfg hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl) hfcLast hfsum (by rw [Int.add_comm]; exact hfsum1)
      rw [Int.add_comm cLast sumAcc]
      apply rt_swap hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_fromAlt hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      exact runsTo_begin _ rfl hact (by change 26 < m2v2FnOps_87.size; rw [fn87_size]; decide) (fn87_op_of_get (i := 26) (by decide) rfl)
    have hSubChunks : ∀ i < k', PackedBound (8 * PNat) (decodeScriptNum (headRem.extract (51 * i) (51 * (i + 1)))) := by
      intro i hi
      have h1 := ba_extract_extract head 0 (51 * k') (51 * i) 51 (by omega) (by omega)
      rw [show 0 + 51 * i = 51 * i by omega, show 51 * i + 51 = 51 * (i + 1) by omega] at h1
      have h2 := ba_extract_extract packedVec 0 (51 * (k' + 1)) (51 * i) 51 (by omega) (by omega)
      rw [show 0 + 51 * i = 51 * i by omega, show 51 * i + 51 = 51 * (i + 1) by omega] at h2
      dsimp [headRem]; rw [h1]; dsimp [head]; rw [h2]; exact hchunks i (by omega)
    have hMsRem : Ms + 8 * PNat + k' * (8 * PNat) ≤ 128 * 256 ^ 16 := by
      have : (k' + 1) * (8 * PNat) = 8 * PNat + k' * (8 * PNat) := by
        rw [show k' + 1 = 1 + k' by omega, Nat.add_mul, Nat.one_mul]
      omega
    have hLoop := fn87_loop tx idx cfg hcfg fnOut htbl cs ctrl hact gamma hgcan valAcc rest (tail :: altOut)
      k' headRem cLast (sumAcc + cLast) (Ms + 8 * PNat) (by omega) hheadRemSz (by rw [hheadRemSz]; omega)
      (packedBound_mono h8le4 hcLastB) hSum1B hMsRem hSubChunks
    let loopRes := m2v2ShiftHornerAcc gamma (m2v2Decode51Slice headRem k').reverse cLast (sumAcc + cLast)
    have hHornerB : ∀ (ls : List Int) (h s : Int), PackedBound (4 * PNat ^ 2) h →
        (∀ x ∈ ls, PackedBound (8 * PNat) x) → PackedBound (4 * PNat ^ 2) (m2v2ShiftHornerAcc gamma ls h s).1 := by
      intro ls; induction ls with
      | nil => intro h _ hh _; exact hh
      | cons x tl iht =>
        intro h s _ hls
        have hx := hls x (by simp)
        have h3p8 : 3 * PNat ^ 2 + 8 * PNat ≤ 4 * PNat ^ 2 := by unfold PNat; decide
        exact iht _ _ (packedBound_mono h3p8 (sc_packedBound_add (ms_mulCol17Pk_packedBound gamma (unpack17 h) hgcan (ms_unpack17_canon h)) hx))
          (fun y hy => hls y (by simp [hy]))
    have hloopHB : PackedBound (4 * PNat ^ 2) loopRes.1 := by
      apply hHornerB _ _ _ (packedBound_mono h8le4 hcLastB)
      intro x hx
      simp only [m2v2Decode51Slice, List.mem_reverse, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨i, hi, rfl⟩; exact hSubChunks i hi
    rcases hloopHB with ⟨x0, x1, x2, hx0, hx1, hx2, hxEq⟩
    have h4lt16 : 4 * PNat ^ 2 < 128 * 256 ^ 16 := by unfold PNat; decide
    have h4lt17 : 4 * PNat ^ 2 < 256 ^ 17 := by unfold PNat; decide
    have huL : unpack17 loopRes.1 = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
      rw [hxEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
    let prodFin := mulCol17Pk (colsk gamma) (unpack17 loopRes.1)
    have hprodFinB : PackedBound (3 * PNat ^ 2) prodFin :=
      ms_mulCol17Pk_packedBound gamma (unpack17 loopRes.1) hgcan (ms_unpack17_canon _)
    have hfval : FitsNum valAcc := packedBound_fitsNum (by omega) hvalB
    have hfprodFin : FitsNum prodFin := packedBound_fitsNum (by omega) hprodFinB
    have hfvalFin : FitsNum (valAcc + prodFin) :=
      packedBound_fitsNum hMv (sc_packedBound_add hvalB hprodFinB)
    have hPost : RunsTo 38
        { ops := m2v2FnOps_87, ip := 55, codeSep := cs,
          stack := ByteArray.empty :: encodeScriptNum loopRes.1 :: encodeScriptNum loopRes.2 ::
                   encodeScriptNum (colsk gamma).2.2 :: encodeScriptNum (colsk gamma).2.1 :: encodeScriptNum (colsk gamma).1 ::
                   encodeScriptNum valAcc :: rest,
          altStack := tail :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_87, ip := m2v2FnOps_87.size, codeSep := cs,
          stack := encodeScriptNum (valAcc + prodFin) :: encodeScriptNum loopRes.2 :: tail :: rest,
          altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      rw [fn87_size]
      apply rt_cast_cost (rfl : 1+(1+(1+(1+((1+27)+(1+(1+(1+(1+(1+(1+0)))))))))) = 38)
      apply rt_drop hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_swap hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_toAlt hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_push (.direct 1) _ hcfg hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl) (by decide) (by decide)
      rw [hxEq]
      apply rt_invoke cert_m2v2_fn69_MUL_COL17_PK hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
        hlk69 decode_m2v2FnBody_69
        ⟨hcfg, rfl, rfl, rfl, gamma, x0, x1, x2, _, hgcan, by omega, by omega, by omega, rfl, rfl⟩
      rw [← huL]
      apply rt_add hcfg hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl) hfval hfprodFin hfvalFin
      apply rt_fromAlt hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_fromAlt hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_rot hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_rot hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      apply rt_swap hact (by rw [fn87_size]; decide) (fn87_op_of_get (by decide) rfl)
      exact runsTo_refl _
    have hSliceRev : (m2v2Decode51Slice head (k' + 1)).reverse = cLast :: (m2v2Decode51Slice headRem k').reverse := by
      unfold m2v2Decode51Slice
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      apply congrArg (cLast :: ·)
      apply congrArg List.reverse
      apply List.map_congr_left
      intro i hi; rw [List.mem_range] at hi
      have he := ba_extract_extract head 0 (51 * k') (51 * i) 51 (by omega) (by omega)
      rw [show 0 + 51 * i = 51 * i by omega, show 51 * i + 51 = 51 * (i + 1) by omega] at he
      exact congrArg decodeScriptNum he.symm
    have hSpecEq : m2v2EvalShiftSpec gamma (m2v2Decode51Slice head (k' + 1)) valAcc sumAcc = (valAcc + prodFin, loopRes.2) := by
      have hgen : ∀ (cs : List Int) (cL : Int) (rr : List Int), cs.reverse = cL :: rr →
          m2v2EvalShiftSpec gamma cs valAcc sumAcc =
            (valAcc + mulCol17Pk (colsk gamma) (unpack17 (m2v2ShiftHornerAcc gamma rr cL (sumAcc + cL)).1),
             (m2v2ShiftHornerAcc gamma rr cL (sumAcc + cL)).2) := by
        intro cs cL rr hr; unfold m2v2EvalShiftSpec; rw [hr]
      exact hgen _ _ _ hSliceRev
    have hCostEq : 94 + 55 * k' + 38 = 132 + 55 * (k' + 1 - 1) := by
      clear h8le h4le h8le4 h4lt16 h4lt17 hMv hMs hMs1 hMsRem hx0 hx1 hx2
      omega
    have hAll := rt_cast_cost hCostEq (runsTo_trans (runsTo_trans hPre hLoop) hPost)
    rw [hSpecEq]
    exact hAll

end CashVM.WhirM2Blake3V2Cert
