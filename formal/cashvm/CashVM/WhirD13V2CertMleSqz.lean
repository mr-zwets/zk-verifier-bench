import CashVM.HoareStep
import CashVM.WhirD13V2Spec
import CashVM.WhirD13V2CertEqMle

/-!
# CashVM.WhirD13V2CertMleSqz

Direct zero-`sorry` Lean 4 bytecode certification of:
1. `v2FnBody_115` (`EVAL_FINAL_MLE`, 119 B, 105 ops, 5 loops, 0 ifs) —
   multilinear polynomial evaluation over `F_{p³}` using 17B-slot Kronecker `COLSK` folding
   with canonical `< P` validation on all input coefficients (`UNP_EF`).
2. `v2FnBody_105` (`SQZ_Q_VERIFY`, 150 B, 141 ops, 3 loops, 1 if, 0 calls) —
   Fiat-Shamir query index strict-sorting, lookup, and exact coverage bitmask verification.

**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**.
-/

namespace CashVM.WhirD13V2Cert

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes
open CashVM.WhirD13V2Spec

/-! ## Section 0: Shared ByteArray, Encoding & Packed 17B-Slot Helpers -/

private theorem encodeScriptNum_neg1_ms : encodeScriptNum (-1) = ByteArray.mk #[0x81] := by
  have h1 : encodeNatLE 1 = [0x01] := by
    rw [encodeNatLE.eq_def]; simp; rw [encodeNatLE.eq_def]; simp
  change ByteArray.mk (attachSign true (encodeNatLE 1)).toArray = ByteArray.mk #[0x81]
  rw [h1]; rfl

private theorem encodeNotInt_nat_ms (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum 1 = ByteArray.mk #[1]
    exact encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by simp [BEq.beq]; omega
    have h2 : (m + 1 == 0) = false := by simp [BEq.beq]
    rw [h1, h2]; rfl

private theorem encodeScriptNum_48 : encodeScriptNum (Int.ofNat 48) = ByteArray.mk #[0x30] :=
  encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem encodeScriptNum_136 : encodeScriptNum (Int.ofNat 136) = ByteArray.mk #[0x88, 0x00] := by
  have h1 : encodeNatLE 136 = [0x88] := by
    rw [encodeNatLE.eq_def]; simp; rw [encodeNatLE.eq_def]; simp
  change ByteArray.mk (attachSign false (encodeNatLE 136)).toArray = ByteArray.mk #[0x88, 0x00]
  rw [h1]; rfl

private theorem ba_empty_of_size_zero {bs : ByteArray} (h : bs.size = 0) : bs = ByteArray.empty := by
  apply ba_ext; apply Array.ext
  · change bs.size = 0; exact h
  · intro i hi; change i < bs.size at hi; omega

private theorem ba_size_append_ms (a b : ByteArray) : (a ++ b).data.size = a.size + b.size := by
  rw [ba_data_append, Array.size_append]; rfl

private theorem hnat_colsk_ms (B a0 a1 a2 u1 u2 y0 y1 y2 : Nat) :
    y0 * (a0 + a1 * B + a2 * (B * B)) + y1 * (u2 + a0 * B + a1 * (B * B)) + y2 * (u1 + u2 * B + a0 * (B * B)) =
    (y0 * a0 + y1 * u2 + y2 * u1) + B * ((y0 * a1 + y1 * a0 + y2 * u2) + B * (y0 * a2 + y1 * a1 + y2 * a0)) := by
  have h1 : ∀ a b c : Nat, a * (b * c) = c * (a * b) := fun a b c => by rw [← Nat.mul_assoc, Nat.mul_comm]
  have h2 : ∀ a b c : Nat, a * (b * (c * c)) = c * (c * (a * b)) := fun a b c => by
    rw [← Nat.mul_assoc, Nat.mul_comm _ (c * c), Nat.mul_assoc]
  simp only [Nat.mul_add]
  rw [h1 y2 u2 B, h2 y2 a0 B, h1 y1 a0 B, h2 y1 a1 B, h1 y0 a1 B, h2 y0 a2 B]
  generalize y0 * a0 = A0; generalize y1 * u2 = A1; generalize y2 * u1 = A2
  generalize B * (y0 * a1) = B0; generalize B * (y1 * a0) = B1; generalize B * (y2 * u2) = B2
  generalize B * (B * (y0 * a2)) = C0; generalize B * (B * (y1 * a1)) = C1; generalize B * (B * (y2 * a0)) = C2
  omega

private theorem mulCol17Pk_packedBound (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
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
    have hcast := congrArg Int.ofNat (hnat_colsk_ms (256 ^ 17) a0 a1 a2 u1 u2 b0 b1 b2)
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hcast
    dsimp only [a0, a1, a2, u1, u2, b0, b1, b2] at hcast
    conv at hcast => lhs; rw [
      Int.toNat_of_nonneg hw1.1, Int.toNat_of_nonneg hw2.1,
      Int.toNat_of_nonneg ha.1.1, Int.toNat_of_nonneg ha.2.1.1, Int.toNat_of_nonneg ha.2.2.1,
      Int.toNat_of_nonneg hb.1.1, Int.toNat_of_nonneg hb.2.1.1, Int.toNat_of_nonneg hb.2.2.1]
    exact hcast

private theorem packedBound_add {M1 M2 : Nat} {u v : Int}
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) :
    PackedBound (M1 + M2) (u + v) := by
  rcases hu with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  rcases hv with ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩
  refine ⟨x0 + y0, x1 + y1, x2 + y2, by omega, by omega, by omega, ?_⟩
  have hnat : ∀ (B : Nat),
      (x0 + B * (x1 + B * x2)) + (y0 + B * (y1 + B * y2)) =
      (x0 + y0) + B * ((x1 + y1) + B * (x2 + y2)) := by
    intro B; simp only [Nat.mul_add, Nat.add_mul]; omega
  have hcast := congrArg Int.ofNat (hnat (256 ^ 17))
  simpa only [Int.ofNat_eq_natCast, Int.natCast_add] using hcast

private theorem unpack17_canonical (v : Int) : (unpack17 v).canonical := by
  unfold unpack17 EF3.canonical FpCanon
  exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem unpack17_pack17_canon (a : EF3) (ha : a.canonical) : unpack17 (pack17 a) = a := by
  have hpk := pack17_packedBound a ha
  rcases hpk with ⟨x0, x1, x2, hx0, hx1, hx2, heq⟩
  have hPlt : PNat < 256 ^ 17 := by decide
  rw [heq, unpack17_of_packed (by omega) (by omega) (by omega)]
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  have heq' : a.c0.toNat + 256 ^ 17 * (a.c1.toNat + 256 ^ 17 * a.c2.toNat) =
              x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2) := by
    apply Int.ofNat.inj
    rw [← heq]; unfold pack17
    have h0 := ofNat_toNat_eq ha.1.1; have h1 := ofNat_toNat_eq ha.2.1.1; have h2 := ofNat_toNat_eq ha.2.2.1
    rw [hB1, hB2]
    conv => rhs; rw [← h0, ← h1, ← h2]
    change Int.ofNat (a.c0.toNat + 256 ^ 17 * (a.c1.toNat + 256 ^ 17 * a.c2.toNat)) =
           Int.ofNat (a.c0.toNat + a.c1.toNat * 256 ^ 17 + a.c2.toNat * (256 ^ 17 * 256 ^ 17))
    congr 1; rw [Nat.mul_add, Nat.mul_comm (256 ^ 17) a.c1.toNat, ← Nat.mul_assoc, Nat.mul_comm (256 ^ 17 * 256 ^ 17)]
    omega
  have ha0 := fpCanon_toNat_lt ha.1; have ha1 := fpCanon_toNat_lt ha.2.1; have ha2 := fpCanon_toNat_lt ha.2.2
  have hmod0 : a.c0.toNat = x0 := by
    have h := congrArg (· % 256 ^ 17) heq'
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have hdiv1 : a.c1.toNat + 256 ^ 17 * a.c2.toNat = x1 + 256 ^ 17 * x2 := by
    have h := congrArg (· / 256 ^ 17) heq'
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.zero_add] at h
    exact h
  have hmod1 : a.c1.toNat = x1 := by
    have h := congrArg (· % 256 ^ 17) hdiv1
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have hmod2 : a.c2.toNat = x2 := by
    have h := congrArg (· / 256 ^ 17) hdiv1
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.zero_add] at h
    exact h
  rw [← hmod0, ← hmod1, ← hmod2, ofNat_toNat_eq ha.1.1, ofNat_toNat_eq ha.2.1.1, ofNat_toNat_eq ha.2.2.1]
  rw [Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2]

private theorem unpack17_add {M1 M2 : Nat} {u v : Int}
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) (hsum : M1 + M2 ≤ 256 ^ 17) :
    unpack17 (u + v) = EF3.add (unpack17 u) (unpack17 v) := by
  rcases hu with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  rcases hv with ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩
  have hadd : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) + Int.ofNat (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2)) =
      Int.ofNat ((x0 + y0) + 256 ^ 17 * ((x1 + y1) + 256 ^ 17 * (x2 + y2))) := by
    have hnat : ∀ (B : Nat),
        (x0 + B * (x1 + B * x2)) + (y0 + B * (y1 + B * y2)) =
        (x0 + y0) + B * ((x1 + y1) + B * (x2 + y2)) := fun B => by simp only [Nat.mul_add, Nat.add_mul]; omega
    have hcast := congrArg Int.ofNat (hnat (256 ^ 17))
    simpa only [Int.ofNat_eq_natCast, Int.natCast_add] using hcast
  rw [hadd,
      unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.add fAdd; dsimp only
  have hm : ∀ a b : Nat, Int.ofNat (a + b) % P = (Int.ofNat a % P + Int.ofNat b % P) % P := fun a b => by
    rw [show Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b by rfl, Int.add_emod]
  rw [hm x0 y0, hm x1 y1, hm x2 y2]

/-! ## Section 1: `v2FnBody_115` (`EVAL_FINAL_MLE`, 119 B, 105 ops) -/

def v2FnOps_115 : Array Opcode :=
  #[
    .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 12, .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opSmallInt 3, .opRoll, .op1Negate,
    .opToAltStack, .opBegin, .opSize, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSub,
    .opSplit, .opBegin, .opSize, .push (.direct 1) (ByteArray.mk #[0x30]), .opSub,
    .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSmallInt 5, .opInvoke,
    .opSmallInt 6, .opPick, .opMul, .opSwap, .opSmallInt 7,
    .opPick, .opMul, .opAdd, .opSwap, .opSmallInt 7,
    .opPick, .opMul, .opAdd, .opSwap, .opSmallInt 5,
    .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]),
    .opLShiftNum, .opAdd, .opAdd, .opToAltStack, .opSize,
    .opNot, .opUntil, .opDrop, .opSize, .opNot,
    .opUntil, .op2Drop, .op2Drop, .op1Negate, .opBegin,
    .opFromAltStack, .opDup, .push .op0 ByteArray.empty, .opLessThan, .opUntil,
    .opDrop, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit,
    .opToAltStack, .op1Negate, .opToAltStack, .opSmallInt 12, .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opBegin, .opSmallInt 2, .opPick,
    .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 6,
    .opRoll, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opSmallInt 4, .opRoll,
    .opAdd, .opToAltStack, .opSmallInt 3, .opPick, .push .op0 ByteArray.empty,
    .opLessThan, .opUntil, .push (.direct 1) (ByteArray.mk #[0x4a]), .opInvoke, .opUntil,
    .opFromAltStack, .opDrop, .opNip, .opSmallInt 4, .opInvoke
  ]

set_option maxRecDepth 4000 in
theorem decode_v2FnBody_115 : decodeBytecode v2FnBody_115 = some v2FnOps_115 :=
  decode_of_list_eq v2FnBody_115 v2FnOps_115 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem v2FnLookup_115 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x73]) = some v2FnBody_115 := rfl

/-! ### Algebraic Bridge: `evalMleRounds` ↔ `evalMleEF3` -/

private theorem decodeEF3List_len_ms (bs : ByteArray) (n : Nat) : (decodeEF3List bs n).length = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [decodeEF3List, ih]

private theorem decodeEF3List_add_ms (bs : ByteArray) (a b : Nat) (hsz : 24 * (a + b) ≤ bs.size) :
    decodeEF3List bs (a + b) =
      decodeEF3List (bs.extract 0 (24 * a)) a ++ decodeEF3List (bs.extract (24 * a) (24 * (a + b))) b := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, decodeEF3List, List.append_nil]
    clear hsz
    induction a with
    | zero => rfl
    | succ m ih =>
      simp only [decodeEF3List]
      have hsub : ∀ k ≤ m + 1, decodeEF3List (bs.extract 0 (24 * (m + 1))) k = decodeEF3List bs k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ j ihj =>
          simp only [decodeEF3List, ihj (by omega)]
          have h1 := ba_extract_extract bs 0 (24 * (m + 1)) (24 * j) 24 (by omega) (by omega)
          rw [show 0 + 24 * j = 24 * j by omega, show 24 * j + 24 = 24 * (j + 1) by omega] at h1
          rw [h1]
      exact (hsub (m + 1) (Nat.le_refl _)).symm
  | succ m ih =>
    have h1 : a + (m + 1) = (a + m) + 1 := by omega
    rw [h1]
    simp only [decodeEF3List]
    have hexLast : (bs.extract (24 * a) (24 * (a + m + 1))).extract (24 * m) (24 * (m + 1)) =
        bs.extract (24 * (a + m)) (24 * (a + m + 1)) := by
      have h := ba_extract_extract bs (24 * a) (24 * (a + m + 1)) (24 * m) 24 (by omega) (by omega)
      rw [show 24 * a + 24 * m = 24 * (a + m) by omega,
          show 24 * m + 24 = 24 * (m + 1) by omega,
          show 24 * (a + m) + 24 = 24 * (a + m + 1) by omega] at h
      exact h
    have hpreEq : decodeEF3List (bs.extract (24 * a) (24 * (a + m + 1))) m =
        decodeEF3List (bs.extract (24 * a) (24 * (a + m))) m := by
      have hgen : ∀ k ≤ m, decodeEF3List (bs.extract (24 * a) (24 * (a + m + 1))) k =
          decodeEF3List (bs.extract (24 * a) (24 * (a + m))) k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ j ihj =>
          simp only [decodeEF3List, ihj (by omega)]
          have he1 := ba_extract_extract bs (24 * a) (24 * (a + m + 1)) (24 * j) 24 (by omega) (by omega)
          have he2 := ba_extract_extract bs (24 * a) (24 * (a + m)) (24 * j) 24 (by omega) (by omega)
          rw [show 24 * j + 24 = 24 * (j + 1) by omega] at he1 he2
          rw [he1, he2]
      exact hgen m (Nat.le_refl _)
    rw [ih (by omega), ← hpreEq, hexLast, List.append_assoc]

private theorem decodeEF3List_cons_ms (bs : ByteArray) (n : Nat) (hsz : 24 * (n + 1) ≤ bs.size) :
    decodeEF3List bs (n + 1) =
      decodeEF3_24 (bs.extract 0 24) :: decodeEF3List (bs.extract 24 (24 * (n + 1))) n := by
  have h := decodeEF3List_add_ms bs 1 n (by omega)
  rw [show 1 + n = n + 1 by omega, show 24 * 1 = 24 by decide] at h
  rw [h]
  have h1 : decodeEF3List (bs.extract 0 24) 1 = [decodeEF3_24 (bs.extract 0 24)] := by
    simp only [decodeEF3List, List.nil_append]
    have hx := ba_extract_extract bs 0 24 0 24 (by decide) (by omega)
    simpa using congrArg (fun b => [decodeEF3_24 b]) hx
  rw [h1]; rfl

private theorem evalMleFromPairs0_append (r0 : EF3) (xs ys : List EF3) (heven : xs.length % 2 = 0) :
    evalMleFromPairs0 r0 (xs ++ ys) = evalMleFromPairs0 r0 xs ++ evalMleFromPairs0 r0 ys := by
  match xs with
  | [] => rfl
  | [_] => simp at heven
  | a :: b :: tl =>
    simp only [List.cons_append, evalMleFromPairs0]
    rw [evalMleFromPairs0_append r0 tl ys (by simp at heven; omega)]

private theorem evalMleFromPairs0_props (r0 : EF3) (fs : List EF3) (hr0 : r0.canonical)
    (heven : fs.length % 2 = 0) (hcan : ∀ f ∈ fs, f.canonical) :
    (evalMleFromPairs0 r0 fs).length = fs.length / 2 ∧
    (∀ v ∈ evalMleFromPairs0 r0 fs, PackedBound (PNat + 3 * PNat * PNat) v) ∧
    (evalMleFromPairs0 r0 fs).map unpack17 = evalMleEF3Step r0 fs := by
  match fs with
  | [] => simp [evalMleFromPairs0, evalMleEF3Step]
  | [_] => simp at heven
  | f0 :: f1 :: tl =>
    have hf0 : f0.canonical := hcan f0 (List.Mem.head _)
    have hf1 : f1.canonical := hcan f1 (List.Mem.tail _ (List.Mem.head _))
    have htl : ∀ f ∈ tl, f.canonical := fun f hf => hcan f (List.Mem.tail _ (List.Mem.tail _ hf))
    have ⟨hlen, hbd, hmap⟩ := evalMleFromPairs0_props r0 tl hr0 (by simp at heven; omega) htl
    have hpb0 : PackedBound PNat (pack17 f0) := pack17_packedBound f0 hf0
    have hpb1 : PackedBound (3 * PNat * PNat) (mulCol17Pk (colsk r0) f1) := mulCol17Pk_packedBound r0 f1 hr0 hf1
    have hpb : PackedBound (PNat + 3 * PNat * PNat) (mleFoldPair0 r0 f0 f1) := packedBound_add hpb0 hpb1
    have hunp : unpack17 (mleFoldPair0 r0 f0 f1) = EF3.add f0 (EF3.mul r0 f1) := by
      unfold mleFoldPair0
      rw [unpack17_add hpb0 hpb1 (by decide), unpack17_pack17_canon f0 hf0, unpack17_mulCol17Pk r0 f1 hr0 hf1]
    refine ⟨by simp [evalMleFromPairs0, hlen]; omega, ?_, by simp [evalMleFromPairs0, evalMleEF3Step, hunp, hmap]⟩
    intro v hv
    simp only [evalMleFromPairs0, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact hpb
    · exact hbd v hv'

private theorem mleFoldPairs_props (r : EF3) (M : Nat) (vs : List Int) (hr : r.canonical)
    (heven : vs.length % 2 = 0) (hbd : ∀ v ∈ vs, PackedBound M v) (hM : M + 3 * PNat * PNat ≤ 128 * 256 ^ 16) :
    (mleFoldPairs r vs).length = vs.length / 2 ∧
    (∀ v ∈ mleFoldPairs r vs, PackedBound (M + 3 * PNat * PNat) v) ∧
    (mleFoldPairs r vs).map unpack17 = evalMleEF3Step r (vs.map unpack17) := by
  match vs with
  | [] => simp [mleFoldPairs, evalMleEF3Step]
  | [_] => simp at heven
  | v0 :: v1 :: tl =>
    have hv0 : PackedBound M v0 := hbd v0 (List.Mem.head _)
    have htl : ∀ v ∈ tl, PackedBound M v := fun v hv => hbd v (List.Mem.tail _ (List.Mem.tail _ hv))
    have ⟨hlen, hbdTl, hmap⟩ := mleFoldPairs_props r M tl hr (by simp at heven; omega) htl hM
    have hu1C : (unpack17 v1).canonical := unpack17_canonical v1
    have hpm : PackedBound (3 * PNat * PNat) (mulCol17Pk (colsk r) (unpack17 v1)) :=
      mulCol17Pk_packedBound r (unpack17 v1) hr hu1C
    have hadd : PackedBound (M + 3 * PNat * PNat) (v0 + mulCol17Pk (colsk r) (unpack17 v1)) :=
      packedBound_add hv0 hpm
    have hlim : M + 3 * PNat * PNat ≤ 256 ^ 17 := by
      have : 128 * 256 ^ 16 < 256 ^ 17 := by decide
      omega
    have hunp : unpack17 (v0 + mulCol17Pk (colsk r) (unpack17 v1)) = EF3.add (unpack17 v0) (EF3.mul r (unpack17 v1)) := by
      rw [unpack17_add hv0 hpm hlim, unpack17_mulCol17Pk r (unpack17 v1) hr hu1C]
    refine ⟨by simp [mleFoldPairs, hlen]; omega, ?_, by simp [mleFoldPairs, evalMleEF3Step, hunp, hmap]⟩
    intro v hv
    simp only [mleFoldPairs, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact hadd
    · exact hbdTl v hv'

private theorem evalMleRounds_props (rs : List EF3) (M : Nat) (vs : List Int)
    (hr : ∀ r ∈ rs, r.canonical) (hlen : vs.length = 2 ^ rs.length)
    (hbd : ∀ v ∈ vs, PackedBound M v) (hM : M + 3 * rs.length * PNat * PNat ≤ 128 * 256 ^ 16) :
    (evalMleRounds rs vs).length = 1 ∧
    (∀ v ∈ evalMleRounds rs vs, PackedBound (M + 3 * rs.length * PNat * PNat) v) ∧
    (evalMleRounds rs vs).map unpack17 = evalMleEF3 rs (vs.map unpack17) := by
  induction rs generalizing M vs with
  | nil =>
    simp only [evalMleRounds, evalMleEF3, List.length_nil, Nat.pow_zero, Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hlen ⊢
    exact ⟨hlen, hbd, trivial⟩
  | cons r tail ih =>
    have hrC : r.canonical := hr r (List.Mem.head _)
    have htailC : ∀ u ∈ tail, u.canonical := fun u hu => hr u (List.Mem.tail _ hu)
    have hpow : 2 ^ (tail.length + 1) = 2 * 2 ^ tail.length := by rw [Nat.pow_succ, Nat.mul_comm]
    have heven : vs.length % 2 = 0 := by
      simp only [List.length_cons] at hlen; rw [hlen, hpow]; omega
    have hstepMul : 3 * (tail.length + 1) * PNat * PNat = 3 * PNat * PNat + 3 * tail.length * PNat * PNat := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.add_comm]
    have hM1 : M + 3 * PNat * PNat ≤ 128 * 256 ^ 16 := by
      simp only [List.length_cons] at hM; rw [hstepMul] at hM; omega
    have ⟨hl1, hb1, hm1⟩ := mleFoldPairs_props r M vs hrC heven hbd hM1
    have hl1' : (mleFoldPairs r vs).length = 2 ^ tail.length := by
      simp only [List.length_cons] at hlen; rw [hl1, hlen, hpow, Nat.mul_div_cancel_left _ (by decide)]
    have hM2 : (M + 3 * PNat * PNat) + 3 * tail.length * PNat * PNat ≤ 128 * 256 ^ 16 := by
      simp only [List.length_cons] at hM; rw [hstepMul] at hM; omega
    have ⟨hl2, hb2, hm2⟩ := ih (M + 3 * PNat * PNat) (mleFoldPairs r vs) htailC hl1' hb1 hM2
    simp only [evalMleRounds, evalMleEF3, List.length_cons]
    refine ⟨hl2, ?_, by rw [hm2, hm1]⟩
    rw [hstepMul, ← Nat.add_assoc]
    exact hb2

/-- Reverse-order pair folder matching inner loop 2 of `EVAL_FINAL_MLE`. -/
private def mleFoldPairsRev (r : EF3) : List Int → List Int → List Int
  | wOdd :: wEven :: tl, acc => mleFoldPairsRev r tl ((wEven + mulCol17Pk (colsk r) (unpack17 wOdd)) :: acc)
  | _, acc => acc

private theorem mleFoldPairsRev_append (r : EF3) (xs ys acc : List Int) (heven : xs.length % 2 = 0) :
    mleFoldPairsRev r (xs ++ ys) acc = mleFoldPairsRev r ys (mleFoldPairsRev r xs acc) := by
  match xs with
  | [] => rfl
  | [_] => simp at heven
  | a :: b :: tl =>
    simp only [List.cons_append, mleFoldPairsRev]
    exact mleFoldPairsRev_append r tl ys _ (by simp at heven; omega)

private theorem mleFoldPairsRev_reverse (r : EF3) (ws acc : List Int) (heven : ws.length % 2 = 0) :
    mleFoldPairsRev r ws.reverse acc = mleFoldPairs r ws ++ acc := by
  match ws with
  | [] => rfl
  | [_] => simp at heven
  | v0 :: v1 :: tl =>
    have hevTl : tl.length % 2 = 0 := by simp at heven; omega
    have hrev : (v0 :: v1 :: tl).reverse = tl.reverse ++ [v1, v0] := by simp [List.reverse_cons, List.append_assoc]
    rw [hrev, mleFoldPairsRev_append r tl.reverse [v1, v0] acc (by rw [List.length_reverse]; exact hevTl)]
    simp only [mleFoldPairsRev, mleFoldPairs, List.cons_append]
    rw [mleFoldPairsRev_reverse r tl acc hevTl]

/-! ### Phase Lemmas for `v2FnBody_115` (`EVAL_FINAL_MLE`) -/

private theorem fn115_prefix (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (alphaBuf aFinal : ByteArray) (rest altOut : List ByteArray)
    (halphaSz : 24 ≤ alphaBuf.size)
    (hr0C : (decodeEF3_24 (alphaBuf.extract 0 24)).canonical) :
    let r0 := decodeEF3_24 (alphaBuf.extract 0 24)
    let alphaRem := alphaBuf.extract 24 alphaBuf.size
    RunsTo 99
      { ops := v2FnOps_115, ip := 0, codeSep := cs, stack := alphaBuf :: aFinal :: rest, altStack := altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_115, ip := 12, codeSep := cs,
        stack := aFinal :: encodeScriptNum (colsk r0).2.2 :: encodeScriptNum (colsk r0).2.1 :: encodeScriptNum (colsk r0).1 :: rest,
        altStack := ByteArray.mk #[0x81] :: alphaRem :: altOut,
        controlStack := .loop 11 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk12 := v2FnLookup_of_hasTable htbl v2FnLookup_12
  have hlk23 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x17]) = some v2FnBody_23 from rfl)
  have hf24 := fitsNum_small 24 (by decide)
  have hf3 := fitsNum_small 3 (by decide)
  have ha0Sz : (alphaBuf.extract 0 24).size = 24 := by rw [ba_size_extract alphaBuf 0 24 (by decide)]; omega
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 65 + (1 + (1 + (1 + (1 + 1))))))))))) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_24]
  apply rt_split hcfg hact (by decide) rfl hf24 halphaSz
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 12 hact (by decide) rfl
  apply rt_invoke cert_v2_fn12_UNPF_FAST hact (by decide) rfl hlk12 decode_v2FnBody_12
    ⟨hcfg, htbl, rfl, rfl, rfl, alphaBuf.extract 0 24, aFinal :: rest, ha0Sz, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x17]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_v2_fn23_COLSK hact (by decide) rfl hlk23 decode_v2FnBody_23
    ⟨hcfg, htbl, rfl, rfl, rfl, decodeEF3_24 (alphaBuf.extract 0 24), aFinal :: rest, hr0C, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl hf3 rfl
  apply rt_op1Negate hact (by decide) rfl
  apply rt_toAlt hact (by decide) rfl
  exact runsTo_begin _ rfl hact (by dsimp; decide) rfl

private theorem fn115_r0_pair_step (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (r0 : EF3) (hr0C : r0.canonical)
    (chunk remBig : ByteArray) (rest altStk : List ByteArray)
    (hchSz : 48 ≤ chunk.size) (hchMax : chunk.size ≤ 10000)
    (hf0C : (decodeEF3_24 ((chunk.extract (chunk.size - 48) chunk.size).extract 0 24)).canonical)
    (hf1C : (decodeEF3_24 ((chunk.extract (chunk.size - 48) chunk.size).extract 24 48)).canonical) :
    let pair48 := chunk.extract (chunk.size - 48) chunk.size
    let chRem := chunk.extract 0 (chunk.size - 48)
    let f0 := decodeEF3_24 (pair48.extract 0 24)
    let f1 := decodeEF3_24 (pair48.extract 24 48)
    RunsTo 82
      { ops := v2FnOps_115, ip := 17, codeSep := cs,
        stack := chunk :: remBig :: encodeScriptNum (colsk r0).2.2 :: encodeScriptNum (colsk r0).2.1 :: encodeScriptNum (colsk r0).1 :: rest,
        altStack := altStk, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_115, ip := 51, codeSep := cs,
        stack := encodeBool (chRem.size == 0) :: chRem :: remBig ::
                 encodeScriptNum (colsk r0).2.2 :: encodeScriptNum (colsk r0).2.1 :: encodeScriptNum (colsk r0).1 :: rest,
        altStack := encodeScriptNum (mleFoldPair0 r0 f0 f1) :: altStk,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk5 := v2FnLookup_of_hasTable htbl v2FnLookup_5
  let pair48 := chunk.extract (chunk.size - 48) chunk.size
  let chRem := chunk.extract 0 (chunk.size - 48)
  let b0 := pair48.extract 0 24
  let b1 := pair48.extract 24 48
  let f0 := decodeEF3_24 b0
  let f1 := decodeEF3_24 b1
  change f0.canonical at hf0C
  change f1.canonical at hf1C
  let R0 := (colsk r0).1; let R1 := (colsk r0).2.1; let R2 := (colsk r0).2.2
  have hp48Sz : pair48.size = 48 := by rw [ba_size_extract chunk (chunk.size - 48) chunk.size (by omega)]; omega
  have hchRemSz : chRem.size = chunk.size - 48 := by rw [ba_size_extract chunk 0 (chunk.size - 48) (by omega)]; omega
  have hb0Sz : b0.size = 24 := by rw [ba_size_extract pair48 0 24 (by decide), hp48Sz]; decide
  have hb1Sz : b1.size = 24 := by rw [ba_size_extract pair48 24 48 (by decide), hp48Sz]; decide
  have hw1 : FpCanon ((7 * r0.c1) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw2 : FpCanon ((7 * r0.c2) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hRbd : ∀ u0 u1 u2 : Int, FpCanon u0 → FpCanon u1 → FpCanon u2 →
      0 ≤ pack17 ⟨u0, u1, u2⟩ ∧ pack17 ⟨u0, u1, u2⟩ < B136 * B272 := fun u0 u1 u2 hu0 hu1 hu2 => by
    unfold pack17; dsimp only
    have hb136 : (0 : Int) < B136 := by decide
    have hb272 : (0 : Int) < B272 := by decide
    have hp : P < B136 := by decide
    have m1 : u1 * B136 ≤ (B136 - 1) * B136 := Int.mul_le_mul_of_nonneg_right (by have := hu1.2; omega) (by omega)
    have m2 : u2 * B272 ≤ (B136 - 1) * B272 := Int.mul_le_mul_of_nonneg_right (by have := hu2.2; omega) (by omega)
    have heq : (B136 - 1) * B136 + (B136 - 1) * B272 + B136 = B136 * B272 := by
      have : B272 = B136 * B136 := by decide
      rw [this]; simp only [Int.sub_mul, Int.one_mul]; omega
    exact ⟨Int.add_nonneg (Int.add_nonneg hu0.1 (Int.mul_nonneg hu1.1 (by omega))) (Int.mul_nonneg hu2.1 (by omega)),
           by have := hu0.2; omega⟩
  have hR0b := hRbd r0.c0 r0.c1 r0.c2 hr0C.1 hr0C.2.1 hr0C.2.2
  have hR1b := hRbd _ r0.c0 r0.c1 hw2 hr0C.1 hr0C.2.1
  have hR2b := hRbd _ _ r0.c0 hw1 hw2 hr0C.1
  have hR0f : FitsNum R0 := fitsNum_of_nonneg_lt (bound := B136 * B272) hR0b.1 hR0b.2 (by decide)
  have hR1f : FitsNum R1 := fitsNum_of_nonneg_lt (bound := B136 * B272) hR1b.1 hR1b.2 (by decide)
  have hR2f : FitsNum R2 := fitsNum_of_nonneg_lt (bound := B136 * B272) hR2b.1 hR2b.2 (by decide)
  have hprodBd : ∀ (c r : Int), FpCanon c → (0 ≤ r ∧ r < B136 * B272) →
      0 ≤ c * r ∧ c * r < P * (B136 * B272) := fun c r hc hr =>
    ⟨Int.mul_nonneg hc.1 hr.1, by
      have h1 : c * r ≤ P * r := Int.mul_le_mul_of_nonneg_right (by have := hc.2; omega) hr.1
      have h2 : P * r < P * (B136 * B272) := Int.mul_lt_mul_of_pos_left hr.2 (by decide)
      omega⟩
  have hp2 := hprodBd f1.c2 R2 hf1C.2.2 hR2b
  have hp1 := hprodBd f1.c1 R1 hf1C.2.1 hR1b
  have hp0 := hprodBd f1.c0 R0 hf1C.1 hR0b
  have hf1_0 : FitsNum f1.c0 := fitsNum_of_nonneg_lt (bound := P) hf1C.1.1 hf1C.1.2 (by decide)
  have hf1_1 : FitsNum f1.c1 := fitsNum_of_nonneg_lt (bound := P) hf1C.2.1.1 hf1C.2.1.2 (by decide)
  have hf1_2 : FitsNum f1.c2 := fitsNum_of_nonneg_lt (bound := P) hf1C.2.2.1 hf1C.2.2.2 (by decide)
  have hfp2 : FitsNum (f1.c2 * R2) := fitsNum_of_nonneg_lt (bound := P * (B136 * B272)) hp2.1 hp2.2 (by decide)
  have hfp1 : FitsNum (f1.c1 * R1) := fitsNum_of_nonneg_lt (bound := P * (B136 * B272)) hp1.1 hp1.2 (by decide)
  have hfp0 : FitsNum (f1.c0 * R0) := fitsNum_of_nonneg_lt (bound := P * (B136 * B272)) hp0.1 hp0.2 (by decide)
  have hfs21 : FitsNum (f1.c2 * R2 + f1.c1 * R1) :=
    fitsNum_of_nonneg_lt (bound := 2 * (P * (B136 * B272))) (Int.add_nonneg hp2.1 hp1.1) (by omega) (by decide)
  have hmulEq : f1.c2 * R2 + f1.c1 * R1 + f1.c0 * R0 = mulCol17Pk (colsk r0) f1 := by
    unfold mulCol17Pk; dsimp only [R0, R1, R2]; omega
  have hfMul : FitsNum (mulCol17Pk (colsk r0) f1) :=
    packedBound_fitsNum (by decide) (mulCol17Pk_packedBound r0 f1 hr0C hf1C)
  have hf0_0 : FitsNum f0.c0 := fitsNum_of_nonneg_lt (bound := P) hf0C.1.1 hf0C.1.2 (by decide)
  have hf0_1 : FitsNum f0.c1 := fitsNum_of_nonneg_lt (bound := P) hf0C.2.1.1 hf0C.2.1.2 (by decide)
  have hf0_2 : FitsNum f0.c2 := fitsNum_of_nonneg_lt (bound := P) hf0C.2.2.1 hf0C.2.2.2 (by decide)
  have hB1 : Int.ofNat (2 ^ 136) = B136 := by decide
  have hf2b : FitsNum (f0.c2 * B136) :=
    fitsNum_of_nonneg_lt (bound := P * B136) (Int.mul_nonneg hf0C.2.2.1 (by decide)) (Int.mul_lt_mul_of_pos_right hf0C.2.2.2 (by decide)) (by decide)
  have hf12 : FitsNum (f0.c1 + f0.c2 * B136) :=
    fitsNum_of_nonneg_lt (bound := P + P * B136) (Int.add_nonneg hf0C.2.1.1 (Int.mul_nonneg hf0C.2.2.1 (by decide)))
      (by have := Int.mul_lt_mul_of_pos_right hf0C.2.2.2 (by decide : (0 : Int) < B136); have := hf0C.2.1.2; omega) (by decide)
  have hfhor : FitsNum ((f0.c1 + f0.c2 * B136) * B136) :=
    fitsNum_of_nonneg_lt (bound := (P + P * B136) * B136)
      (Int.mul_nonneg (Int.add_nonneg hf0C.2.1.1 (Int.mul_nonneg hf0C.2.2.1 (by decide))) (by decide))
      (Int.mul_lt_mul_of_pos_right (by have := Int.mul_lt_mul_of_pos_right hf0C.2.2.2 (by decide : (0 : Int) < B136); have := hf0C.2.1.2; omega) (by decide)) (by decide)
  have hpk0Eq : f0.c0 + (f0.c1 + f0.c2 * B136) * B136 = pack17 f0 := by
    unfold pack17; have hB2 : B136 * B136 = B272 := by decide
    rw [Int.add_mul, Int.mul_assoc, hB2]; omega
  have hfpk0 : FitsNum (pack17 f0) := packedBound_fitsNum (by decide) (pack17_packedBound f0 hf0C)
  have hfPair : FitsNum (mleFoldPair0 r0 f0 f1) :=
    packedBound_fitsNum (by decide) (packedBound_add (pack17_packedBound f0 hf0C) (mulCol17Pk_packedBound r0 f1 hr0C hf1C))
  -- Split into 2 chunks: A (ip 17..38, cost 45) and B (ip 38..51, cost 37)
  have hA : RunsTo 45
      { ops := v2FnOps_115, ip := 17, codeSep := cs,
        stack := chunk :: remBig :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
        altStack := altStk, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_115, ip := 38, codeSep := cs,
        stack := encodeScriptNum (mulCol17Pk (colsk r0) f1) :: b0 :: chRem :: remBig ::
                 encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
        altStack := altStk, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hA1 : RunsTo 32
        { ops := v2FnOps_115, ip := 17, codeSep := cs,
          stack := chunk :: remBig :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
          altStack := altStk, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_115, ip := 25, codeSep := cs,
          stack := encodeScriptNum f1.c2 :: encodeScriptNum f1.c1 :: encodeScriptNum f1.c0 :: b0 :: chRem :: remBig ::
                   encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
          altStack := altStk, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      have hsub : Int.ofNat chunk.size - Int.ofNat 48 = Int.ofNat (chunk.size - 48) := by
        simp only [Int.ofNat_eq_natCast]; omega
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + 0)))))))) (by decide)
      apply rt_size hact (by decide) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (by decide) rfl (by decide) (by decide)
      rw [← encodeScriptNum_48]
      apply rt_sub hcfg hact (by decide) rfl (fitsNum_small chunk.size (by omega)) (fitsNum_small 48 (by decide))
        (by rw [hsub]; exact fitsNum_small (chunk.size - 48) (by omega))
      rw [hsub]
      apply rt_split hcfg hact (by decide) rfl (fitsNum_small (chunk.size - 48) (by omega)) (by omega)
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by decide) rfl (by decide) (by decide)
      rw [← encodeScriptNum_24]
      apply rt_split hcfg hact (by decide) rfl (fitsNum_small 24 (by decide)) (by change 24 ≤ pair48.size; omega)
      rw [show pair48.size = 48 from hp48Sz]
      apply rt_smallInt 5 hact (by decide) rfl
      apply rt_invoke cert_v2_fn5_UNP_EF hact (by decide) rfl hlk5 decode_v2FnBody_5
        ⟨hcfg, rfl, rfl, rfl, b1, _, hb1Sz, hf1C, rfl, rfl⟩
      exact runsTo_refl _
    have hA2 : RunsTo 13
        { ops := v2FnOps_115, ip := 25, codeSep := cs,
          stack := encodeScriptNum f1.c2 :: encodeScriptNum f1.c1 :: encodeScriptNum f1.c0 :: b0 :: chRem :: remBig ::
                   encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
          altStack := altStk, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_115, ip := 38, codeSep := cs,
          stack := encodeScriptNum (mulCol17Pk (colsk r0) f1) :: b0 :: chRem :: remBig ::
                   encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
          altStack := altStk, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
      apply rt_smallInt 6 hact (by decide) rfl
      apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
      apply rt_mul hcfg hact (by decide) rfl hf1_2 hR2f hfp2
      apply rt_swap hact (by decide) rfl
      apply rt_smallInt 7 hact (by decide) rfl
      apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) rfl
      apply rt_mul hcfg hact (by decide) rfl hf1_1 hR1f hfp1
      apply rt_add hcfg hact (by decide) rfl hfp2 hfp1 hfs21
      apply rt_swap hact (by decide) rfl
      apply rt_smallInt 7 hact (by decide) rfl
      apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) rfl
      apply rt_mul hcfg hact (by decide) rfl hf1_0 hR0f hfp0
      apply rt_add hcfg hact (by decide) rfl hfs21 hfp0 (by rw [hmulEq]; exact hfMul)
      rw [hmulEq]
      exact runsTo_refl _
    exact rt_cast_cost (by decide) (runsTo_trans hA1 hA2)
  have hB : RunsTo 37
      { ops := v2FnOps_115, ip := 38, codeSep := cs,
        stack := encodeScriptNum (mulCol17Pk (colsk r0) f1) :: b0 :: chRem :: remBig ::
                 encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
        altStack := altStk, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_115, ip := 51, codeSep := cs,
        stack := encodeBool (chRem.size == 0) :: chRem :: remBig ::
                 encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
        altStack := encodeScriptNum (mleFoldPair0 r0 f0 f1) :: altStk,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 24 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
    apply rt_swap hact (by decide) rfl
    apply rt_smallInt 5 hact (by decide) rfl
    apply rt_invoke cert_v2_fn5_UNP_EF hact (by decide) rfl hlk5 decode_v2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, b0, _, hb0Sz, hf0C, rfl, rfl⟩
    apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [← encodeScriptNum_136]
    apply rt_lshift hcfg hact (by decide) rfl hf0_2 (fitsNum_small 136 (by decide)) (by decide) (by rw [hB1]; exact hf2b)
    rw [hB1]
    apply rt_add hcfg hact (by decide) rfl hf0_1 hf2b hf12
    apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [← encodeScriptNum_136]
    apply rt_lshift hcfg hact (by decide) rfl hf12 (fitsNum_small 136 (by decide)) (by decide) (by rw [hB1]; exact hfhor)
    rw [hB1]
    apply rt_add hcfg hact (by decide) rfl hf0_0 hfhor (by rw [hpk0Eq]; exact hfpk0)
    rw [hpk0Eq]
    have hcomm : mulCol17Pk (colsk r0) f1 + pack17 f0 = mleFoldPair0 r0 f0 f1 := by unfold mleFoldPair0; omega
    apply rt_add hcfg hact (by decide) rfl hfMul hfpk0 (by rw [hcomm]; exact hfPair)
    rw [hcomm]
    apply rt_toAlt hact (by decide) rfl
    apply rt_size hact (by decide) rfl
    apply rt_not hcfg hact (by decide) rfl (fitsNum_small chRem.size (by omega))
    rw [encodeNotInt_nat_ms]
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

private theorem fn115_r0_inner (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (r0 : EF3) (hr0C : r0.canonical)
    (n : Nat) (chunk remBig : ByteArray) (rest altStk : List ByteArray)
    (hn1 : 1 ≤ n) (hchSz : chunk.size = 48 * n) (hchMax : chunk.size ≤ 10000)
    (hcan : ∀ i < 2 * n, (decodeEF3_24 (chunk.extract (24 * i) (24 * (i + 1)))).canonical) :
    RunsTo (83 * n)
      { ops := v2FnOps_115, ip := 17, codeSep := cs,
        stack := chunk :: remBig :: encodeScriptNum (colsk r0).2.2 :: encodeScriptNum (colsk r0).2.1 :: encodeScriptNum (colsk r0).1 :: rest,
        altStack := altStk, controlStack := .loop 16 false :: .loop 11 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_115, ip := 52, codeSep := cs,
        stack := ByteArray.empty :: remBig :: encodeScriptNum (colsk r0).2.2 :: encodeScriptNum (colsk r0).2.1 :: encodeScriptNum (colsk r0).1 :: rest,
        altStack := (evalMleFromPairs0 r0 (decodeEF3List chunk (2 * n))).map encodeScriptNum ++ altStk,
        controlStack := .loop 11 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 11 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hact2 : executionIsActive (.loop 16 false :: .loop 11 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction n generalizing chunk altStk with
  | zero => omega
  | succ m ih =>
    let pair48 := chunk.extract (chunk.size - 48) chunk.size
    let chRem := chunk.extract 0 (chunk.size - 48)
    have hsubEq : chunk.size - 48 = 48 * m := by omega
    have hchRemSz : chRem.size = 48 * m := by rw [ba_size_extract chunk 0 (chunk.size - 48) (by omega)]; omega
    have hb0Eq : pair48.extract 0 24 = chunk.extract (24 * (2 * m)) (24 * (2 * m + 1)) := by
      have h := ba_extract_extract chunk (chunk.size - 48) chunk.size 0 24 (by omega) (by omega)
      rw [show chunk.size - 48 + 0 = 24 * (2 * m) by omega,
          show 24 * (2 * m) + 24 = 24 * (2 * m + 1) by omega] at h
      exact h
    have hb1Eq : pair48.extract 24 48 = chunk.extract (24 * (2 * m + 1)) (24 * (2 * m + 2)) := by
      have h := ba_extract_extract chunk (chunk.size - 48) chunk.size 24 24 (by omega) (by omega)
      rw [show chunk.size - 48 + 24 = 24 * (2 * m + 1) by omega,
          show 24 * (2 * m + 1) + 24 = 24 * (2 * m + 2) by omega] at h
      exact h
    have hf0C : (decodeEF3_24 (pair48.extract 0 24)).canonical := by rw [hb0Eq]; exact hcan (2 * m) (by omega)
    have hf1C : (decodeEF3_24 (pair48.extract 24 48)).canonical := by rw [hb1Eq]; exact hcan (2 * m + 1) (by omega)
    have hStep := fn115_r0_pair_step tx idx cfg fnOut hcfg htbl cs (.loop 16 false :: .loop 11 false :: ctrl)
      hact2 r0 hr0C chunk remBig rest altStk (by omega) hchMax hf0C hf1C
    let vLast := mleFoldPair0 r0 (decodeEF3_24 (pair48.extract 0 24)) (decodeEF3_24 (pair48.extract 24 48))
    have hlistSplit : evalMleFromPairs0 r0 (decodeEF3List chunk (2 * (m + 1))) =
        evalMleFromPairs0 r0 (decodeEF3List chRem (2 * m)) ++ [vLast] := by
      have hadd := decodeEF3List_add_ms chunk (2 * m) 2 (by omega)
      rw [show 2 * m + 2 = 2 * (m + 1) by omega,
          show 24 * (2 * m) = chunk.size - 48 by omega,
          show 24 * (2 * (m + 1)) = chunk.size by omega] at hadd
      rw [hadd, evalMleFromPairs0_append r0 _ _ (by rw [decodeEF3List_len_ms]; omega)]
      have h2 : decodeEF3List pair48 2 = [decodeEF3_24 (pair48.extract 0 24), decodeEF3_24 (pair48.extract 24 48)] := by
        simp [decodeEF3List]
      rw [show evalMleFromPairs0 r0 (decodeEF3List pair48 2) = [vLast] by rw [h2]; rfl]
    cases m with
    | zero =>
      have hchEmpty : chunk.extract 0 (chunk.size - 48) = ByteArray.empty := ba_empty_of_size_zero hchRemSz
      have hbeq : ((chunk.extract 0 (chunk.size - 48)).size == 0) = true := by rw [show (chunk.extract 0 (chunk.size - 48)).size = 0 from hchRemSz]; rfl
      dsimp only at hStep
      rw [hbeq, hchEmpty] at hStep
      have hresEq : evalMleFromPairs0 r0 (decodeEF3List chunk 2) = [vLast] := by
        simpa [decodeEF3List, evalMleFromPairs0] using hlistSplit
      rw [show 2 * (0 + 1) = 2 by decide, hresEq]
      refine rt_cast_cost (c1 := 82 + 1) (by decide) (runsTo_trans hStep ?_)
      exact runsTo_until_exit _ 16 (.loop 11 false :: ctrl) (encodeBool true) _ rfl hact1 (by dsimp; decide) rfl rfl rfl (by decide)
    | succ m' =>
      have hbeq : (chRem.size == 0) = false := by rw [hchRemSz]; simp [BEq.beq]
      dsimp only at hStep
      rw [hbeq] at hStep
      have hcanRem : ∀ i < 2 * (m' + 1), (decodeEF3_24 (chRem.extract (24 * i) (24 * (i + 1)))).canonical := by
        intro i hi
        have hx := ba_extract_extract chunk 0 (chunk.size - 48) (24 * i) 24 (by omega) (by omega)
        rw [show 0 + 24 * i = 24 * i by omega, show 24 * i + 24 = 24 * (i + 1) by omega] at hx
        dsimp [chRem]; rw [hx]; exact hcan i (by omega)
      have hrec := ih chRem (encodeScriptNum vLast :: altStk) (by omega) hchRemSz (by omega) hcanRem
      rw [hlistSplit, List.map_append, List.map_singleton, List.append_assoc]
      refine rt_cast_cost (c1 := 82 + 1 + 83 * (m' + 1)) (by omega) (runsTo_trans (runsTo_trans hStep ?_) hrec)
      exact runsTo_until_continue _ 16 (.loop 11 false :: ctrl) (encodeBool false) _ rfl hact1 (by dsimp; decide) rfl rfl rfl (by decide)

set_option maxRecDepth 2000 in
private theorem fn115_r0_outer (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (r0 : EF3) (hr0C : r0.canonical)
    (b : Nat) (buf : ByteArray) (rest altStk : List ByteArray)
    (hb1 : 1 ≤ b) (hbufSz : buf.size = 192 * b) (hbufMax : buf.size ≤ 10000)
    (hcan : ∀ i < 8 * b, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) :
    RunsTo (341 * b)
      { ops := v2FnOps_115, ip := 12, codeSep := cs,
        stack := buf :: encodeScriptNum (colsk r0).2.2 :: encodeScriptNum (colsk r0).2.1 :: encodeScriptNum (colsk r0).1 :: rest,
        altStack := altStk, controlStack := .loop 11 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_115, ip := 56, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum (colsk r0).2.2 :: encodeScriptNum (colsk r0).2.1 :: encodeScriptNum (colsk r0).1 :: rest,
        altStack := (evalMleFromPairs0 r0 (decodeEF3List buf (8 * b))).map encodeScriptNum ++ altStk,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 11 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction b generalizing buf altStk with
  | zero => omega
  | succ m ih =>
    let ch192 := buf.extract (buf.size - 192) buf.size
    let bRem := buf.extract 0 (buf.size - 192)
    have hchSz : ch192.size = 192 := by rw [ba_size_extract buf (buf.size - 192) buf.size (by omega)]; omega
    have hbRemSz : bRem.size = 192 * m := by rw [ba_size_extract buf 0 (buf.size - 192) (by omega)]; omega
    have hHead : RunsTo 5
        { ops := v2FnOps_115, ip := 12, codeSep := cs,
          stack := buf :: encodeScriptNum (colsk r0).2.2 :: encodeScriptNum (colsk r0).2.1 :: encodeScriptNum (colsk r0).1 :: rest,
          altStack := altStk, controlStack := .loop 11 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_115, ip := 17, codeSep := cs,
          stack := ch192 :: bRem :: encodeScriptNum (colsk r0).2.2 :: encodeScriptNum (colsk r0).2.1 :: encodeScriptNum (colsk r0).1 :: rest,
          altStack := altStk, controlStack := .loop 16 false :: .loop 11 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      have hsub : Int.ofNat buf.size - Int.ofNat 192 = Int.ofNat (buf.size - 192) := by
        simp only [Int.ofNat_eq_natCast]; omega
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 1)))) (by decide)
      apply rt_size hact1 (by decide) rfl
      apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      rw [← encodeScriptNum_192]
      apply rt_sub hcfg hact1 (by decide) rfl (fitsNum_small buf.size (by omega)) (fitsNum_small 192 (by decide))
        (by rw [hsub]; exact fitsNum_small (buf.size - 192) (by omega))
      rw [hsub]
      apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small (buf.size - 192) (by omega)) (by omega)
      exact runsTo_begin _ rfl hact1 (by dsimp; decide) rfl
    have hchCan : ∀ i < 8, (decodeEF3_24 (ch192.extract (24 * i) (24 * (i + 1)))).canonical := by
      intro i hi
      have hx := ba_extract_extract buf (buf.size - 192) buf.size (24 * i) 24 (by omega) (by omega)
      rw [show buf.size - 192 + 24 * i = 24 * (8 * m + i) by omega,
          show 24 * i + 24 = 24 * (i + 1) by omega,
          show 24 * (8 * m + i) + 24 = 24 * (8 * m + i + 1) by omega] at hx
      dsimp [ch192]; rw [hx]; exact hcan (8 * m + i) (by omega)
    have hIn := fn115_r0_inner tx idx cfg fnOut hcfg htbl cs ctrl hact r0 hr0C 4 ch192 bRem rest altStk
      (by decide) (by rw [hchSz]) (by omega) hchCan
    rw [show 2 * 4 = 8 by decide] at hIn
    let altNew := (evalMleFromPairs0 r0 (decodeEF3List ch192 8)).map encodeScriptNum ++ altStk
    have hTail : RunsTo 3
        { ops := v2FnOps_115, ip := 52, codeSep := cs,
          stack := ByteArray.empty :: bRem :: encodeScriptNum (colsk r0).2.2 :: encodeScriptNum (colsk r0).2.1 :: encodeScriptNum (colsk r0).1 :: rest,
          altStack := altNew, controlStack := .loop 11 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_115, ip := 55, codeSep := cs,
          stack := encodeBool (bRem.size == 0) :: bRem :: encodeScriptNum (colsk r0).2.2 :: encodeScriptNum (colsk r0).2.1 :: encodeScriptNum (colsk r0).1 :: rest,
          altStack := altNew, controlStack := .loop 11 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
      apply rt_drop hact1 (by decide) rfl
      apply rt_size hact1 (by decide) rfl
      apply rt_not hcfg hact1 (by decide) rfl (fitsNum_small bRem.size (by omega))
      rw [encodeNotInt_nat_ms]
      exact runsTo_refl _
    have hlistSplit : evalMleFromPairs0 r0 (decodeEF3List buf (8 * (m + 1))) =
        evalMleFromPairs0 r0 (decodeEF3List bRem (8 * m)) ++ evalMleFromPairs0 r0 (decodeEF3List ch192 8) := by
      have hadd := decodeEF3List_add_ms buf (8 * m) 8 (by omega)
      rw [show 8 * m + 8 = 8 * (m + 1) by omega,
          show 24 * (8 * m) = buf.size - 192 by omega,
          show 24 * (8 * (m + 1)) = buf.size by omega] at hadd
      rw [hadd, evalMleFromPairs0_append r0 _ _ (by rw [decodeEF3List_len_ms]; omega)]
    cases m with
    | zero =>
      have hbEmpty : bRem = ByteArray.empty := ba_empty_of_size_zero hbRemSz
      have hbeq : (bRem.size == 0) = true := by rw [hbRemSz]; rfl
      have hstep := runsTo_trans (runsTo_trans hHead hIn) hTail
      rw [hbeq, hbEmpty] at hstep
      have hresEq : evalMleFromPairs0 r0 (decodeEF3List buf 8) = evalMleFromPairs0 r0 (decodeEF3List ch192 8) := by
        simpa [decodeEF3List, evalMleFromPairs0] using hlistSplit
      rw [show 8 * (0 + 1) = 8 by decide, hresEq]
      refine rt_cast_cost (c1 := 5 + 83 * 4 + 3 + 1) (by decide) (runsTo_trans hstep ?_)
      exact runsTo_until_exit _ 11 ctrl (encodeBool true) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
    | succ m' =>
      have hbeq : (bRem.size == 0) = false := by rw [hbRemSz]; simp [BEq.beq]
      rw [hbeq] at hTail
      have hbRemCan : ∀ i < 8 * (m' + 1), (decodeEF3_24 (bRem.extract (24 * i) (24 * (i + 1)))).canonical := by
        intro i hi
        have hx := ba_extract_extract buf 0 (buf.size - 192) (24 * i) 24 (by omega) (by omega)
        rw [show 0 + 24 * i = 24 * i by omega, show 24 * i + 24 = 24 * (i + 1) by omega] at hx
        dsimp [bRem]; rw [hx]; exact hcan i (by omega)
      have hrec := ih bRem altNew (by omega) hbRemSz (by omega) hbRemCan
      rw [hlistSplit, List.map_append, List.append_assoc]
      refine rt_cast_cost (c1 := 5 + 83 * 4 + 3 + 1 + 341 * (m' + 1)) (by omega)
        (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hHead hIn) hTail) ?_) hrec)
      exact runsTo_until_continue _ 11 ctrl (encodeBool false) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)

private theorem fn115_mid_drain (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (d0 d1 d2 d3 : ByteArray) (vs : List Int) (rest altRest : List ByteArray)
    (hvs : ∀ v ∈ vs, 0 ≤ v ∧ FitsNum v) :
    RunsTo (6 + 5 * (vs.length + 1))
      { ops := v2FnOps_115, ip := 56, codeSep := cs,
        stack := d0 :: d1 :: d2 :: d3 :: rest,
        altStack := vs.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altRest,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_115, ip := 67, codeSep := cs,
        stack := vs.reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
        altStack := altRest, controlStack := .loop 66 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 59 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hf0 := fitsNum_small 0 (by decide)
  have hfneg1 : FitsNum (-1) := fitsNum_of_natAbs_lt _ 4 (by decide) (by decide)
  have hPre : RunsTo 4
      { ops := v2FnOps_115, ip := 56, codeSep := cs,
        stack := d0 :: d1 :: d2 :: d3 :: rest,
        altStack := vs.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altRest,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_115, ip := 60, codeSep := cs,
        stack := ByteArray.mk #[0x81] :: rest,
        altStack := vs.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altRest,
        controlStack := .loop 59 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 1))) (by decide)
    apply rt_2drop hact (by decide) rfl
    apply rt_2drop hact (by decide) rfl
    apply rt_op1Negate hact (by decide) rfl
    exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
  have hLoop : ∀ (xs : List Int) (acc : List ByteArray),
      (∀ v ∈ xs, 0 ≤ v ∧ FitsNum v) →
      RunsTo (5 * (xs.length + 1))
        { ops := v2FnOps_115, ip := 60, codeSep := cs,
          stack := acc,
          altStack := xs.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altRest,
          controlStack := .loop 59 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_115, ip := 65, codeSep := cs,
          stack := ByteArray.mk #[0x81] :: (xs.reverse.map encodeScriptNum ++ acc),
          altStack := altRest, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro xs
    induction xs with
    | nil =>
      intro acc _
      have h1 : RunsTo 4
          { ops := v2FnOps_115, ip := 60, codeSep := cs, stack := acc,
            altStack := ByteArray.mk #[0x81] :: altRest,
            controlStack := .loop 59 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_115, ip := 64, codeSep := cs,
            stack := encodeBool true :: ByteArray.mk #[0x81] :: acc,
            altStack := altRest,
            controlStack := .loop 59 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
        apply rt_fromAlt hactL (by decide) rfl
        apply rt_dup hactL (by decide) rfl
        apply rt_push .op0 ByteArray.empty hcfg hactL (by decide) rfl (by decide) (by decide)
        rw [← encodeScriptNum_neg1_ms, show ByteArray.empty = encodeScriptNum 0 from rfl]
        apply rt_lt hcfg hactL (by decide) rfl hfneg1 hf0
        exact runsTo_refl _
      refine rt_cast_cost (c1 := 4 + 1) (by decide) (runsTo_trans h1 ?_)
      exact runsTo_until_exit _ 59 ctrl (encodeBool true) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
    | cons x tl ih =>
      intro acc hxs
      have ⟨hxnn, hxf⟩ := hxs x (List.Mem.head _)
      have hlt : decide (x < Int.ofNat 0) = false := decide_eq_false (by change ¬ (x < 0); omega)
      have h1 : RunsTo 4
          { ops := v2FnOps_115, ip := 60, codeSep := cs, stack := acc,
            altStack := encodeScriptNum x :: (tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altRest),
            controlStack := .loop 59 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_115, ip := 64, codeSep := cs,
            stack := encodeBool false :: encodeScriptNum x :: acc,
            altStack := tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altRest,
            controlStack := .loop 59 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
        apply rt_fromAlt hactL (by decide) rfl
        apply rt_dup hactL (by decide) rfl
        apply rt_push .op0 ByteArray.empty hcfg hactL (by decide) rfl (by decide) (by decide)
        rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
        apply rt_lt hcfg hactL (by decide) rfl hxf hf0
        rw [hlt]
        exact runsTo_refl _
      have hrec := ih (encodeScriptNum x :: acc) (fun v hv => hxs v (List.Mem.tail _ hv))
      have hrev : (x :: tl).reverse.map encodeScriptNum ++ acc = tl.reverse.map encodeScriptNum ++ encodeScriptNum x :: acc := by
        simp [List.reverse_cons, List.map_append, List.append_assoc]
      rw [hrev]
      refine rt_cast_cost (c1 := 4 + 1 + 5 * (tl.length + 1)) (by simp; omega)
        (runsTo_trans (runsTo_trans h1 ?_) hrec)
      exact runsTo_until_continue _ 59 ctrl (encodeBool false) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
  have hPost : RunsTo 2
      { ops := v2FnOps_115, ip := 65, codeSep := cs,
        stack := ByteArray.mk #[0x81] :: (vs.reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
        altStack := altRest, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_115, ip := 67, codeSep := cs,
        stack := vs.reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
        altStack := altRest, controlStack := .loop 66 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 1) (by decide)
    apply rt_drop hact (by decide) rfl
    exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre (hLoop vs (ByteArray.mk #[0x81] :: rest) hvs)) hPost)

private theorem fn115_r2_inner (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (rest : List ByteArray)
    (r : EF3) (M : Nat) (revWs altAcc : List Int) (rAlt : List ByteArray)
    (hrC : r.canonical) (hM : M + 3 * PNat * PNat ≤ 128 * 256 ^ 16)
    (hEven : revWs.length % 2 = 0) (hNe : revWs ≠ [])
    (hbd : ∀ w ∈ revWs, PackedBound M w) :
    RunsTo (46 * (revWs.length / 2))
      { ops := v2FnOps_115, ip := 78, codeSep := cs,
        stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 (revWs.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
        altStack := altAcc.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
        controlStack := .loop 77 false :: .loop 66 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_115, ip := 97, codeSep := cs,
        stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 ByteArray.mk #[0x81] :: rest,
        altStack := (mleFoldPairsRev r revWs altAcc).map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
        controlStack := .loop 66 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk19 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x13]) = some v2FnBody_19 from rfl)
  have hact1 : executionIsActive (.loop 66 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hact2 : executionIsActive (.loop 77 false :: .loop 66 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hf2 := fitsNum_small 2 (by decide)
  have hf3 := fitsNum_small 3 (by decide)
  have hf4 := fitsNum_small 4 (by decide)
  have hf6 := fitsNum_small 6 (by decide)
  match revWs with
  | [] => exact absurd rfl hNe
  | [_] => simp at hEven
  | wOdd :: wEven :: tl =>
    have hwOddB : PackedBound M wOdd := hbd wOdd (List.Mem.head _)
    have hwEvenB : PackedBound M wEven := hbd wEven (List.Mem.tail _ (List.Mem.head _))
    rcases hwOddB with ⟨x0, x1, x2, hx0, hx1, hx2, hwOddEq⟩
    have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
    have hunpOdd : unpack17 wOdd = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
      rw [hwOddEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
    let prod := mulCol17Pk (colsk r) (unpack17 wOdd)
    let u := wEven + prod
    have hprodB : PackedBound (3 * PNat * PNat) prod := mulCol17Pk_packedBound r (unpack17 wOdd) hrC (unpack17_canonical wOdd)
    have huB : PackedBound (M + 3 * PNat * PNat) u := packedBound_add hwEvenB hprodB
    have hfwEven : FitsNum wEven := packedBound_fitsNum (by omega) hwEvenB
    have hfprod : FitsNum prod := packedBound_fitsNum (by decide) hprodB
    have hfu : FitsNum u := packedBound_fitsNum hM huB
    let nextTop : Int := match tl with | [] => -1 | w' :: _ => w'
    have htopEq : (tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest)[0]? = some (encodeScriptNum nextTop) := by
      cases tl with
      | nil => simp [nextTop, encodeScriptNum_neg1_ms]
      | cons w' _ => simp [nextTop]
    have hfNext : FitsNum nextTop := by
      cases tl with
      | nil => dsimp [nextTop]; exact fitsNum_of_natAbs_lt _ 4 (by decide) (by decide)
      | cons w' _ =>
        dsimp [nextTop]
        exact packedBound_fitsNum (by omega) (hbd w' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    have hStep : RunsTo 45
        { ops := v2FnOps_115, ip := 78, codeSep := cs,
          stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                   encodeScriptNum wOdd :: encodeScriptNum wEven :: (tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := altAcc.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
          controlStack := .loop 77 false :: .loop 66 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_115, ip := 96, codeSep := cs,
          stack := encodeBool (decide (nextTop < 0)) ::
                   encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                   (tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := (u :: altAcc).map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
          controlStack := .loop 77 false :: .loop 66 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 27 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))) (by decide)
      apply rt_smallInt 2 hact2 (by decide) rfl; apply rt_pick hcfg hact2 (by decide) rfl hf2 rfl
      apply rt_smallInt 2 hact2 (by decide) rfl; apply rt_pick hcfg hact2 (by decide) rfl hf2 rfl
      apply rt_smallInt 2 hact2 (by decide) rfl; apply rt_pick hcfg hact2 (by decide) rfl hf2 rfl
      apply rt_smallInt 6 hact2 (by decide) rfl; apply rt_roll hcfg hact2 (by decide) rfl hf6 rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact2 (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_v2_fn19_MUL_COL17_PK hact2 (by decide) rfl hlk19 decode_v2FnBody_19
        ⟨hcfg, rfl, rfl, rfl, r, x0, x1, x2, _, hrC, by omega, by omega, by omega, by rw [hwOddEq], rfl⟩
      rw [← hunpOdd]
      apply rt_smallInt 4 hact2 (by decide) rfl; apply rt_roll hcfg hact2 (by decide) rfl hf4 rfl
      have hcomm : prod + wEven = u := by dsimp [u]; omega
      apply rt_add hcfg hact2 (by decide) rfl hfprod hfwEven (by rw [hcomm]; exact hfu)
      rw [hcomm]
      apply rt_toAlt hact2 (by decide) rfl
      apply rt_smallInt 3 hact2 (by decide) rfl
      apply rt_pick hcfg hact2 (by decide) rfl hf3 (by simpa using htopEq)
      apply rt_push .op0 ByteArray.empty hcfg hact2 (by decide) rfl (by decide) (by decide)
      rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
      apply rt_lt hcfg hact2 (by decide) rfl hfNext (fitsNum_small 0 (by decide))
      exact runsTo_refl _
    cases tl with
    | nil =>
      have hlt : decide (nextTop < 0) = true := by simp [nextTop]
      rw [hlt] at hStep
      simp only [mleFoldPairsRev, List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hStep ⊢
      refine rt_cast_cost (c1 := 45 + 1) (by decide) (runsTo_trans hStep ?_)
      exact runsTo_until_exit _ 77 (.loop 66 false :: ctrl) (encodeBool true) _ rfl hact1 (by dsimp; decide) rfl rfl rfl (by decide)
    | cons w2 tl2 =>
      have hw2nn : 0 ≤ w2 := packedBound_nonneg (hbd w2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      have hlt : decide (nextTop < 0) = false := by dsimp [nextTop]; exact decide_eq_false (by omega)
      rw [hlt] at hStep
      have hrec := fn115_r2_inner tx idx cfg fnOut hcfg htbl cs ctrl hact rest r M (w2 :: tl2) (u :: altAcc) rAlt
        hrC hM (by change (tl2.length + 1 + 1 + 1) % 2 = 0 at hEven; change (tl2.length + 1) % 2 = 0; omega)
        (List.cons_ne_nil _ _) (fun w hw => hbd w (List.Mem.tail _ (List.Mem.tail _ hw)))
      simp only [mleFoldPairsRev]
      refine rt_cast_cost (c1 := 45 + 1 + 46 * ((w2 :: tl2).length / 2))
        (by change 45 + 1 + 46 * ((tl2.length + 1) / 2) = 46 * ((tl2.length + 1 + 2) / 2); omega)
        (runsTo_trans (runsTo_trans hStep ?_) hrec)
      exact runsTo_until_continue _ 77 (.loop 66 false :: ctrl) (encodeBool false) _ rfl hact1 (by dsimp; decide) rfl rfl rfl (by decide)

private theorem fn115_r2_outer (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (rest altOut : List ByteArray)
    (j : Nat) (remAlpha : ByteArray) (ws : List Int) (M : Nat)
    (hj1 : 1 ≤ j) (hremSz : remAlpha.size = 24 * j) (hremMax : remAlpha.size ≤ 10000)
    (hremC : ∀ i < j, (decodeEF3_24 (remAlpha.extract (24 * i) (24 * (i + 1)))).canonical)
    (hwsLen : ws.length = 2 ^ j)
    (hwsB : ∀ w ∈ ws, PackedBound M w) (hM : M + 3 * j * PNat * PNat ≤ 128 * 256 ^ 16) :
    RunsTo (115 * j + 51 * (2 ^ j - 1))
      { ops := v2FnOps_115, ip := 67, codeSep := cs,
        stack := ws.reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
        altStack := remAlpha :: altOut, controlStack := .loop 66 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_115, ip := 100, codeSep := cs,
        stack := (evalMleRounds (decodeEF3List remAlpha j) ws).reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
        altStack := ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk12 := v2FnLookup_of_hasTable htbl v2FnLookup_12
  have hlk23 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x17]) = some v2FnBody_23 from rfl)
  have hlk74 := v2FnLookup_of_hasTable htbl v2FnLookup_74
  have hact1 : executionIsActive (.loop 66 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction j generalizing remAlpha ws M with
  | zero => omega
  | succ m ih =>
    let rCur24 := remAlpha.extract 0 24
    let rRem := remAlpha.extract 24 remAlpha.size
    let rCur := decodeEF3_24 rCur24
    have hrCurSz : rCur24.size = 24 := by rw [ba_size_extract remAlpha 0 24 (by decide)]; omega
    have hrRemSz : rRem.size = 24 * m := by rw [ba_size_extract remAlpha 24 remAlpha.size (by omega)]; omega
    have hrCurC : rCur.canonical := hremC 0 (by omega)
    have hO1 : RunsTo 98
        { ops := v2FnOps_115, ip := 67, codeSep := cs,
          stack := ws.reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
          altStack := remAlpha :: altOut, controlStack := .loop 66 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_115, ip := 78, codeSep := cs,
          stack := encodeScriptNum (colsk rCur).2.2 :: encodeScriptNum (colsk rCur).2.1 :: encodeScriptNum (colsk rCur).1 ::
                   (ws.reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := ByteArray.mk #[0x81] :: rRem :: altOut,
          controlStack := .loop 77 false :: .loop 66 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 65 + 1)))))))))) (by decide)
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      rw [← encodeScriptNum_24]
      apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 24 (by decide)) (by omega)
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_op1Negate hact1 (by decide) rfl
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_smallInt 12 hact1 (by decide) rfl
      apply rt_invoke cert_v2_fn12_UNPF_FAST hact1 (by decide) rfl hlk12 decode_v2FnBody_12
        ⟨hcfg, htbl, rfl, rfl, rfl, rCur24, _, hrCurSz, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x17]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_v2_fn23_COLSK hact1 (by decide) rfl hlk23 decode_v2FnBody_23
        ⟨hcfg, htbl, rfl, rfl, rfl, rCur, _, hrCurC, rfl, rfl⟩
      exact runsTo_begin _ rfl hact1 (by dsimp; decide) rfl
    have hstepMul : 3 * (m + 1) * PNat * PNat = 3 * PNat * PNat + 3 * m * PNat * PNat := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.add_comm]
    have hM1 : M + 3 * PNat * PNat ≤ 128 * 256 ^ 16 := by rw [hstepMul] at hM; omega
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hwsEven : ws.length % 2 = 0 := by rw [hwsLen, hpow]; omega
    have hrevNe : ws.reverse ≠ [] := by
      intro h; have := congrArg List.length h; rw [List.length_reverse, hwsLen, hpow, List.length_nil] at this
      have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide); omega
    have hO2 := fn115_r2_inner tx idx cfg fnOut hcfg htbl cs ctrl hact rest rCur M ws.reverse [] (rRem :: altOut)
      hrCurC hM1 (by rw [List.length_reverse]; exact hwsEven) hrevNe (fun w hw => hwsB w (List.mem_reverse.mp hw))
    have hrevFold : mleFoldPairsRev rCur ws.reverse [] = mleFoldPairs rCur ws := by
      simpa using mleFoldPairsRev_reverse rCur ws [] hwsEven
    rw [hrevFold, List.length_reverse, hwsLen, hpow, Nat.mul_div_cancel_left _ (by decide)] at hO2
    let ws' := mleFoldPairs rCur ws
    have ⟨hws'Len, hws'B, _⟩ := mleFoldPairs_props rCur M ws hrCurC hwsEven hwsB hM1
    have hws'LenEq : ws'.length = 2 ^ m := by rw [hws'Len, hwsLen, hpow, Nat.mul_div_cancel_left _ (by decide)]
    have hO3 : RunsTo (11 + 5 * (2 ^ m + 1))
        { ops := v2FnOps_115, ip := 97, codeSep := cs,
          stack := encodeScriptNum (colsk rCur).2.2 :: encodeScriptNum (colsk rCur).2.1 :: encodeScriptNum (colsk rCur).1 ::
                   ByteArray.mk #[0x81] :: rest,
          altStack := ws'.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rRem :: altOut,
          controlStack := .loop 66 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_115, ip := 99, codeSep := cs,
          stack := encodeBool (rRem.size == 0) :: (ws'.reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := rRem :: altOut, controlStack := .loop 66 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (9 + 5 * (ws'.length + 1)) + 0)) (by change 1 + (1 + (9 + 5 * (ws'.length + 1)) + 0) = 11 + 5 * (2 ^ m + 1); rw [hws'LenEq]; omega)
      apply rt_push (.direct 1) (ByteArray.mk #[0x4a]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      apply rt_invoke (sout := encodeBool (rRem.size == 0) :: (ws'.reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest))
        (altOut := rRem :: altOut)
        cert_v2_fn74_ALT_DRAIN_SENTINEL hact1 (by decide) rfl hlk74 decode_v2FnBody_74
        ⟨hcfg, rfl, encodeScriptNum (colsk rCur).2.2, encodeScriptNum (colsk rCur).2.1, encodeScriptNum (colsk rCur).1,
         rRem, ws', -1, ByteArray.mk #[0x81] :: rest, altOut,
         fun u hu => ⟨packedBound_nonneg (hws'B u hu), packedBound_fitsNum hM1 (hws'B u hu)⟩,
         by decide, fitsNum_of_natAbs_lt _ 4 (by decide) (by decide), by omega, rfl, rfl,
         by rw [encodeScriptNum_neg1_ms], rfl, rfl⟩
      exact runsTo_refl _
    have hcons : decodeEF3List remAlpha (m + 1) = rCur :: decodeEF3List rRem m := by
      have h := decodeEF3List_cons_ms remAlpha m (by omega)
      rw [show 24 * (m + 1) = remAlpha.size by omega] at h
      exact h
    rw [hcons]; simp only [evalMleRounds]
    cases m with
    | zero =>
      have hrEmpty : rRem = ByteArray.empty := ba_empty_of_size_zero hrRemSz
      have hbeq : (rRem.size == 0) = true := by rw [hrRemSz]; rfl
      have htot := runsTo_trans (runsTo_trans hO1 hO2) hO3
      rw [hbeq, hrEmpty] at htot
      refine rt_cast_cost (c1 := 98 + 46 * 2 ^ 0 + (11 + 5 * (2 ^ 0 + 1)) + 1) (by decide) (runsTo_trans htot ?_)
      exact runsTo_until_exit _ 66 ctrl (encodeBool true) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
    | succ m' =>
      have hbeq : (rRem.size == 0) = false := by rw [hrRemSz]; simp [BEq.beq]
      rw [hbeq] at hO3
      have hrRemC : ∀ i < m' + 1, (decodeEF3_24 (rRem.extract (24 * i) (24 * (i + 1)))).canonical := by
        intro i hi
        have hx := ba_extract_extract remAlpha 24 remAlpha.size (24 * i) 24 (by omega) (by omega)
        rw [show 24 + 24 * i = 24 * (i + 1) by omega,
            show 24 * i + 24 = 24 * (i + 1) by omega,
            show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at hx
        dsimp [rRem]; rw [hx]; exact hremC (i + 1) (by omega)
      have hrec := ih rRem ws' (M + 3 * PNat * PNat) (by omega) hrRemSz (by omega) hrRemC hws'LenEq hws'B
        (by rw [hstepMul] at hM; omega)
      have htot := runsTo_trans (runsTo_trans hO1 hO2) hO3
      have hpow2 : 2 ^ (m' + 1 + 1) - 1 = 2 ^ (m' + 1) + (2 ^ (m' + 1) - 1) := by
        rw [Nat.pow_succ]; have : 1 ≤ 2 ^ (m' + 1) := Nat.one_le_pow _ _ (by decide); omega
      refine rt_cast_cost (c1 := 98 + 46 * 2 ^ (m' + 1) + (11 + 5 * (2 ^ (m' + 1) + 1)) + 1 +
            (115 * (m' + 1) + 51 * (2 ^ (m' + 1) - 1)))
        (by rw [hpow2]; omega)
        (runsTo_trans (runsTo_trans htot ?_) hrec)
      exact runsTo_until_continue _ 66 ctrl (encodeBool false) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)

private theorem fn115_epilogue (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (finalVal : Int) (rest altOut : List ByteArray)
    (hbd : PackedBound (128 * 256 ^ 16) finalVal) :
    let res := unpack17 finalVal
    RunsTo 24
      { ops := v2FnOps_115, ip := 100, codeSep := cs,
        stack := encodeScriptNum finalVal :: ByteArray.mk #[0x81] :: rest,
        altStack := ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_115, ip := 105, codeSep := cs,
        stack := encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk4 := v2FnLookup_of_hasTable htbl v2FnLookup_4
  rcases hbd with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hunp := unpack17_of_packed (by omega : x0 < 256 ^ 17) (by omega : x1 < 256 ^ 17) (by omega : x2 < 256 ^ 17)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 19 + 0))))) (by decide)
  apply rt_fromAlt hact (by decide) rfl
  apply rt_drop hact (by decide) rfl
  apply rt_nip hact (by decide) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_invoke cert_v2_fn4_UNPK_SK hact (by decide) rfl hlk4 decode_v2FnBody_4
    ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, rest, hx0, hx1, hx2, rfl, rfl⟩
  rw [hunp]
  exact runsTo_refl _

/-- **Certified `v2FnBody_115` (`EVAL_FINAL_MLE`, 119 B, 105 ops):**
    evaluates a `2^k`-coefficient (`3 ≤ k ≤ 8`, including `k = 7` / `128` coefficients = `3,072 B`)
    multilinear polynomial `aFinal` at `k` canonical `EF3` challenges `alphaBuf` (`24*k B`),
    checking canonical `< P` bounds on all `3 * 2^k` input coordinates via `UNP_EF` (`fn 5`)
    and matching the pure algebraic `evalMleEF3` specification! -/
theorem cert_v2_fn115_EVAL_FINAL_MLE :
    FnSpec v2FnOps_115 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (aFinal alphaBuf : ByteArray) (res : EF3) (rest : List ByteArray),
        3 ≤ k ∧ k ≤ 8 ∧
        aFinal.size = 24 * 2 ^ k ∧ alphaBuf.size = 24 * k ∧
        (∀ i < 2 ^ k, (decodeEF3_24 (aFinal.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < k, (decodeEF3_24 (alphaBuf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        evalMleEF3 (decodeEF3List alphaBuf k) (decodeEF3List aFinal (2 ^ k)) = [res] ∧
        cost = 83 + 115 * (k - 1) + 565 * 2 ^ (k - 3) ∧
        sin = alphaBuf :: aFinal :: rest ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, k, aFinal, alphaBuf, res, rest, hk3, hk8, haSz, halSz, haCan, halCan, hresEq, hcost, hsin, hsout⟩
    cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  let r0 := decodeEF3_24 (alphaBuf.extract 0 24)
  let alphaRem := alphaBuf.extract 24 alphaBuf.size
  have hr0C : r0.canonical := halCan 0 (by omega)
  have halRemSz : alphaRem.size = 24 * (k - 1) := by rw [ba_size_extract alphaBuf 24 alphaBuf.size (by omega)]; omega
  have h2pow3 : 2 ^ k = 8 * 2 ^ (k - 3) := by
    have : k = 3 + (k - 3) := by omega
    conv => lhs; rw [this, Nat.pow_add]
  have h2pow1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have : k = 1 + (k - 1) := by omega
    conv => lhs; rw [this, Nat.pow_add]
  have h2pow13 : 2 ^ (k - 1) = 4 * 2 ^ (k - 3) := by
    have : k - 1 = 2 + (k - 3) := by omega
    conv => lhs; rw [this, Nat.pow_add]
  have haMax : aFinal.size ≤ 10000 := by
    have : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hk8
    omega
  have hPre := fn115_prefix tx idx cfg fnOut hcfg htbl cs ctrl hact alphaBuf aFinal rest altOut (by omega) hr0C
  have hR0 := fn115_r0_outer tx idx cfg fnOut hcfg htbl cs ctrl hact r0 hr0C (2 ^ (k - 3)) aFinal rest
    (ByteArray.mk #[0x81] :: alphaRem :: altOut) (Nat.one_le_pow _ _ (by decide))
    (by rw [haSz, h2pow3]; omega) haMax (by rw [← h2pow3]; exact haCan)
  let vs0 := evalMleFromPairs0 r0 (decodeEF3List aFinal (2 ^ k))
  have hvs0Eq : evalMleFromPairs0 r0 (decodeEF3List aFinal (8 * 2 ^ (k - 3))) = vs0 := by
    dsimp [vs0]; rw [h2pow3]
  rw [hvs0Eq] at hR0
  have haListCan : ∀ f ∈ decodeEF3List aFinal (2 ^ k), f.canonical := by
    have hgen : ∀ n ≤ 2 ^ k, ∀ f ∈ decodeEF3List aFinal n, f.canonical := by
      intro n hn
      induction n with
      | zero => intro f hf; cases hf
      | succ m ih =>
        intro f hf
        simp only [decodeEF3List, List.mem_append, List.mem_singleton] at hf
        rcases hf with hf' | rfl
        · exact ih (by omega) f hf'
        · exact haCan m (by omega)
    exact hgen (2 ^ k) (Nat.le_refl _)
  have ⟨hvs0Len, hvs0B, hvs0Map⟩ := evalMleFromPairs0_props r0 (decodeEF3List aFinal (2 ^ k)) hr0C
    (by rw [decodeEF3List_len_ms, h2pow1]; omega) haListCan
  have hvs0LenEq : vs0.length = 2 ^ (k - 1) := by
    rw [hvs0Len, decodeEF3List_len_ms, h2pow1, Nat.mul_div_cancel_left _ (by decide)]
  have hM0Fits : PNat + 3 * PNat * PNat ≤ 128 * 256 ^ 16 := by decide
  have hMid := fn115_mid_drain tx idx cfg fnOut hcfg cs ctrl hact
    ByteArray.empty (encodeScriptNum (colsk r0).2.2) (encodeScriptNum (colsk r0).2.1) (encodeScriptNum (colsk r0).1)
    vs0 rest (alphaRem :: altOut)
    (fun v hv => ⟨packedBound_nonneg (hvs0B v hv), packedBound_fitsNum hM0Fits (hvs0B v hv)⟩)
  have halRemC : ∀ i < k - 1, (decodeEF3_24 (alphaRem.extract (24 * i) (24 * (i + 1)))).canonical := by
    intro i hi
    have hx := ba_extract_extract alphaBuf 24 alphaBuf.size (24 * i) 24 (by omega) (by omega)
    rw [show 24 + 24 * i = 24 * (i + 1) by omega,
        show 24 * i + 24 = 24 * (i + 1) by omega,
        show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at hx
    dsimp [alphaRem]; rw [hx]; exact halCan (i + 1) (by omega)
  have hMkBound : (PNat + 3 * PNat * PNat) + 3 * (k - 1) * PNat * PNat ≤ 128 * 256 ^ 16 := by
    have h1 : 3 * (k - 1) * PNat * PNat ≤ 3 * 7 * PNat * PNat := by
      have : k - 1 ≤ 7 := by omega
      exact Nat.mul_le_mul_right PNat (Nat.mul_le_mul_right PNat (Nat.mul_le_mul_left 3 this))
    have h2 : PNat + 3 * PNat * PNat + 3 * 7 * PNat * PNat ≤ 128 * 256 ^ 16 := by decide
    omega
  have hR2 := fn115_r2_outer tx idx cfg fnOut hcfg htbl cs ctrl hact rest altOut
    (k - 1) alphaRem vs0 (PNat + 3 * PNat * PNat) (by omega) halRemSz (by omega) halRemC hvs0LenEq hvs0B hMkBound
  have halListCan : ∀ r ∈ decodeEF3List alphaRem (k - 1), r.canonical := by
    have hgen : ∀ n ≤ k - 1, ∀ r ∈ decodeEF3List alphaRem n, r.canonical := by
      intro n hn
      induction n with
      | zero => intro r hr; cases hr
      | succ m ih =>
        intro r hr
        simp only [decodeEF3List, List.mem_append, List.mem_singleton] at hr
        rcases hr with hr' | rfl
        · exact ih (by omega) r hr'
        · exact halRemC m (by omega)
    exact hgen (k - 1) (Nat.le_refl _)
  have ⟨hfinLen, hfinB, hfinMap⟩ := evalMleRounds_props (decodeEF3List alphaRem (k - 1)) (PNat + 3 * PNat * PNat) vs0
    halListCan (by rw [decodeEF3List_len_ms]; exact hvs0LenEq) hvs0B
    (by rw [decodeEF3List_len_ms]; exact hMkBound)
  rcases List.length_eq_one_iff.mp hfinLen with ⟨finalVal, hfinEq⟩
  have hfinalBd : PackedBound (128 * 256 ^ 16) finalVal := by
    have h := hfinB finalVal (by rw [hfinEq]; exact List.Mem.head _)
    rw [decodeEF3List_len_ms] at h
    exact packedBound_mono hMkBound h
  have hresVal : unpack17 finalVal = res := by
    have halCons : decodeEF3List alphaBuf k = r0 :: decodeEF3List alphaRem (k - 1) := by
      have hkEq : k = (k - 1) + 1 := by omega
      have h := decodeEF3List_cons_ms alphaBuf (k - 1) (by omega)
      rw [show (k - 1) + 1 = k by omega, show 24 * k = alphaBuf.size by omega] at h
      exact h
    rw [hfinEq, hvs0Map] at hfinMap
    rw [halCons] at hresEq
    simp only [evalMleEF3] at hresEq
    rw [hresEq] at hfinMap
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hfinMap
    exact hfinMap
  rw [hfinEq] at hR2
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hR2
  have hEpi := fn115_epilogue tx idx cfg fnOut hcfg htbl cs ctrl hact finalVal rest altOut hfinalBd
  dsimp only at hEpi; rw [hresVal] at hEpi
  have hAll := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPre hR0) hMid) hR2) hEpi
  have hcostEq : 99 + 341 * 2 ^ (k - 3) + (6 + 5 * (vs0.length + 1)) + (115 * (k - 1) + 51 * (2 ^ (k - 1) - 1)) + 24 =
      83 + 115 * (k - 1) + 565 * 2 ^ (k - 3) := by
    rw [hvs0LenEq, h2pow13]
    have hge : 1 ≤ 2 ^ (k - 3) := Nat.one_le_pow _ _ (by decide)
    omega
  exact rt_cast_cost hcostEq hAll

/-! ## Section 2: `v2FnBody_105` (`SQZ_Q_VERIFY`, 150 B, 141 ops) -/

def v2FnOps_105 : Array Opcode :=
  #[
    .opSize, .opSmallInt 4, .opPick, .opNumEqualVerify, .opToAltStack,
    .opSize, .opDup, .opSmallInt 4, .opMod, .opNot,
    .opVerify, .opSmallInt 2, .opRShiftNum, .opDup, .push .op0 ByteArray.empty,
    .opGreaterThan, .opVerify, .opDup, .opSmallInt 4, .opPick,
    .opLessThanOrEqual, .opVerify, .op1Negate, .opSmallInt 2, .opPick,
    .opBegin, .opSmallInt 4, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]),
    .opCat, .opBin2Num, .opDup, .opSmallInt 3, .opRoll,
    .opGreaterThan, .opVerify, .opSwap, .opSize, .opNot,
    .opUntil, .opDrop, .opSmallInt 3, .opPick, .opLessThan,
    .opVerify, .opSmallInt 3, .opRoll, .opDrop, .push (.direct 4) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00]),
    .push .op0 ByteArray.empty, .opBegin, .opSmallInt 5, .opPick, .opSmallInt 2,
    .opCat, .opOver, .opSmallInt 1, .opNum2Bin, .opCat,
    .opSha256, .opBegin, .opFromAltStack, .opSize, .opIf,
    .opSmallInt 1, .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat,
    .opBin2Num, .opDup, .opSmallInt 5, .opPick, .opLessThan,
    .opVerify, .opSwap, .opSmallInt 4, .opSplit, .opSwap,
    .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSmallInt 7, .opPick,
    .opMod, .opSmallInt 6, .opPick, .opSmallInt 3, .opPick,
    .opSmallInt 2, .opLShiftNum, .opSplit, .opNip, .opSmallInt 4,
    .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num,
    .opNumEqualVerify, .opSwap, .opSmallInt 1, .opSwap, .opLShiftNum,
    .opSmallInt 4, .opNum2Bin, .opSmallInt 3, .opRoll, .opOr,
    .opRot, .opRot, .opElse, .opToAltStack, .opDrop,
    .push .op0 ByteArray.empty, .opEndIf, .opSize, .opNot, .opUntil,
    .opDrop, .op1Add, .opFromAltStack, .opSize, .opNot,
    .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop,
    .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSmallInt 1,
    .opRot, .opLShiftNum, .op1Sub, .opNumEqualVerify, .op2Drop, .opDrop
  ]

set_option maxRecDepth 4000 in
theorem decode_v2FnBody_105 : decodeBytecode v2FnBody_105 = some v2FnOps_105 :=
  decode_of_list_eq v2FnBody_105 v2FnOps_105 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem v2FnLookup_105 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x69]) = some v2FnBody_105 := rfl

/-! ### Bitmask, 4-Byte Little-Endian & Byte-Slice Helpers for `SQZ_Q_VERIFY` -/

private def encodeNat4 (n : Nat) : ByteArray :=
  ByteArray.mk (encodeNatFixed 4 n).toArray

private theorem encodeNat4_zero : encodeNat4 0 = ByteArray.mk #[0x00, 0x00, 0x00, 0x00] := rfl

private theorem encodeNat4_size (n : Nat) : (encodeNat4 n).size = 4 := rfl

private theorem encodeScriptNum_2_ms : encodeScriptNum (Int.ofNat 2) = ByteArray.mk #[0x02] :=
  encodeScriptNum_of_pos_bytes 2 [0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem nat_lor_mod_256 (a b : Nat) : (a ||| b) % 256 = (a % 256) ||| (b % 256) := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 : ∀ x : Nat, (x % 256).testBit i = (decide (i < 8) && x.testBit i) := fun x => by
    simpa only [show (256 : Nat) = 2 ^ 8 by decide] using Nat.testBit_mod_two_pow x 8 i
  rw [h1, Nat.testBit_or, Nat.testBit_or, h1, h1]
  cases decide (i < 8) <;> simp

private theorem nat_lor_div_256 (a b : Nat) : (a ||| b) / 256 = (a / 256) ||| (b / 256) := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 : ∀ x : Nat, (x / 256).testBit i = x.testBit (8 + i) := fun x => by
    have hs : x / 256 = x >>> 8 := by rw [Nat.shiftRight_eq_div_pow]
    rw [hs, Nat.testBit_shiftRight]
  rw [h1, Nat.testBit_or, Nat.testBit_or, h1, h1]

private theorem uint8_ofNat_lor (a b : Nat) :
    UInt8.ofNat (a % 256) ||| UInt8.ofNat (b % 256) = UInt8.ofNat ((a ||| b) % 256) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (a % 256 % 256) ||| (b % 256 % 256) = (a ||| b) % 256 % 256
  rw [Nat.mod_mod, Nat.mod_mod, Nat.mod_mod, nat_lor_mod_256]

private theorem zipBytes_4 (f : UInt8 → UInt8 → UInt8) (a0 a1 a2 a3 b0 b1 b2 b3 : UInt8) :
    zipBytes f (ByteArray.mk #[a0, a1, a2, a3]) (ByteArray.mk #[b0, b1, b2, b3]) =
      some (ByteArray.mk #[f a0 b0, f a1 b1, f a2 b2, f a3 b3]) := by
  unfold zipBytes
  simp only [ByteArray.size, Array.size, List.length_cons, List.length_nil, bne_self_eq_false,
             Bool.false_eq_true, ↓reduceIte, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
             Nat.add_zero, Nat.sub_zero, Nat.div_one, List.range', List.forIn_cons, List.forIn_nil,
             ByteArray.emptyWithCapacity, ByteArray.push, ByteArray.get!, Array.getD, Array.push,
             bind, pure]
  rfl

private theorem zipBytes_or_encodeNat4 (a b : Nat) :
    zipBytes (· ||| ·) (encodeNat4 a) (encodeNat4 b) = some (encodeNat4 (a ||| b)) := by
  unfold encodeNat4 encodeNatFixed
  change zipBytes (· ||| ·)
    (ByteArray.mk #[UInt8.ofNat (a % 256), UInt8.ofNat (a / 256 % 256), UInt8.ofNat (a / 256 / 256 % 256), UInt8.ofNat (a / 256 / 256 / 256 % 256)])
    (ByteArray.mk #[UInt8.ofNat (b % 256), UInt8.ofNat (b / 256 % 256), UInt8.ofNat (b / 256 / 256 % 256), UInt8.ofNat (b / 256 / 256 / 256 % 256)]) =
    some (ByteArray.mk #[UInt8.ofNat ((a ||| b) % 256), UInt8.ofNat ((a ||| b) / 256 % 256), UInt8.ofNat ((a ||| b) / 256 / 256 % 256), UInt8.ofNat ((a ||| b) / 256 / 256 / 256 % 256)])
  rw [zipBytes_4]
  congr 1; apply ba_ext; apply Array.ext_iff.mpr
  refine ⟨rfl, fun i h1 h2 => ?_⟩
  have h1' : i < 4 := h1
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact uint8_ofNat_lor a b
  · change UInt8.ofNat (a / 256 % 256) ||| UInt8.ofNat (b / 256 % 256) = UInt8.ofNat ((a ||| b) / 256 % 256)
    rw [uint8_ofNat_lor, nat_lor_div_256]
  · change UInt8.ofNat (a / 256 / 256 % 256) ||| UInt8.ofNat (b / 256 / 256 % 256) = UInt8.ofNat ((a ||| b) / 256 / 256 % 256)
    rw [uint8_ofNat_lor, nat_lor_div_256, nat_lor_div_256]
  · change UInt8.ofNat (a / 256 / 256 / 256 % 256) ||| UInt8.ofNat (b / 256 / 256 / 256 % 256) = UInt8.ofNat ((a ||| b) / 256 / 256 / 256 % 256)
    rw [uint8_ofNat_lor, nat_lor_div_256, nat_lor_div_256, nat_lor_div_256]

private theorem decodeScriptNum_encodeNat4_zero (n : Nat) (hn : n < 2 ^ 32) :
    decodeScriptNum (encodeNat4 n ++ ByteArray.mk #[0x00]) = Int.ofNat n := by
  have hz : ByteArray.mk #[0x00] = zeroByte := rfl
  rw [hz, decodeScriptNum_append_zero]
  change Int.ofNat (decodeNatLE (encodeNatFixed 4 n)) = Int.ofNat n
  congr 1
  have hu : ∀ x : Nat, (UInt8.ofNat x).toNat = x % 256 := fun x => by
    change (BitVec.ofNat 8 x).toNat = x % 256; simp [BitVec.toNat_ofNat]
  simp only [encodeNatFixed, decodeNatLE, hu, Nat.mod_mod]
  omega

private theorem decodeNatLE_lt_pow (bs : List UInt8) : decodeNatLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b tl ih =>
    simp only [decodeNatLE, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    omega

private theorem readU32LE_lt (bs : ByteArray) (off : Nat) : readU32LE bs off < 2 ^ 32 := by
  unfold readU32LE
  have hlen : (bs.extract off (off + 4)).data.toList.length ≤ 4 := by
    change (bs.extract off (off + 4)).data.size ≤ 4
    rw [ba_data_extract bs off (off + 4) (by omega), Array.size_extract]
    omega
  have hlt := decodeNatLE_lt_pow (bs.extract off (off + 4)).data.toList
  have hpow : 256 ^ (bs.extract off (off + 4)).data.toList.length ≤ 256 ^ 4 :=
    Nat.pow_le_pow_right (by decide) hlen
  have h256 : 256 ^ 4 = 2 ^ 32 := by decide
  omega

private theorem readU32LE_fitsNum (bs : ByteArray) (off : Nat) :
    FitsNum (Int.ofNat (readU32LE bs off)) := by
  have hlt := readU32LE_lt bs off
  exact fitsNum_of_natAbs_lt _ 5 (by decide) (by change readU32LE bs off < 256 ^ 5; omega)

private theorem sqzQBitmask_append (xs ys : List UInt8) :
    sqzQBitmask (xs ++ ys) = sqzQBitmask xs ||| sqzQBitmask ys := by
  induction xs with
  | nil => simp [sqzQBitmask]
  | cons p ps ih =>
    simp only [List.cons_append, sqzQBitmask, ih, Nat.or_assoc]

private theorem ba_extract_toList_cons (bs : ByteArray) (j n : Nat) (hjn : j < n) (hn : n ≤ bs.size) :
    (bs.extract j n).data.toList = bs.data.getD j 0 :: (bs.extract (j + 1) n).data.toList := by
  have hj : j < bs.data.size := by change j < bs.size; omega
  have hget : bs.data.getD j 0 = bs.data[j]'hj := by simp [Array.getD, show j < bs.size by omega]
  rw [hget, ba_data_extract bs j n (by omega), ba_data_extract bs (j + 1) n (by omega)]
  simp only [Array.toList_extract, List.extract_eq_take_drop]
  have hlen : bs.data.toList.length = bs.data.size := rfl
  have h1 : j < bs.data.toList.length := by omega
  have hdrop : List.drop j bs.data.toList = bs.data.toList[j]'h1 :: List.drop (j + 1) bs.data.toList :=
    List.drop_eq_getElem_cons h1
  rw [hdrop, show n - j = (n - (j + 1)) + 1 by omega, List.take_succ_cons]
  rfl

private theorem ba_extract1_decode (bs : ByteArray) (j : Nat) (hj : j < bs.size) :
    decodeScriptNum (bs.extract j (j + 1) ++ ByteArray.mk #[0x00]) = Int.ofNat (bs.data.getD j 0).toNat := by
  have hz : ByteArray.mk #[0x00] = zeroByte := rfl
  rw [hz, decodeScriptNum_append_zero]
  have hlist : (bs.extract j (j + 1)).data.toList = [bs.data.getD j 0] := by
    rw [ba_extract_toList_cons bs j (j + 1) (by omega) (by omega)]
    have hemp : (bs.extract (j + 1) (j + 1)).data.toList = [] := by
      have hsz : (bs.extract (j + 1) (j + 1)).size = 0 := by rw [ba_size_extract bs (j + 1) (j + 1) (by omega)]; omega
      exact List.eq_nil_of_length_eq_zero hsz
    rw [hemp]
  rw [hlist]; simp [decodeNatLE]

private theorem ba_extract_toList_append (bs : ByteArray) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) (_hc : c ≤ bs.size) :
    (bs.extract a c).data.toList = (bs.extract a b).data.toList ++ (bs.extract b c).data.toList := by
  rw [ba_data_extract bs a c (by omega), ba_data_extract bs a b (by omega), ba_data_extract bs b c (by omega)]
  simp only [Array.toList_extract, List.extract_eq_take_drop]
  have h1 : c - a = (b - a) + (c - b) := by omega
  rw [h1, List.take_add, List.drop_drop, show a + (b - a) = b by omega]

private theorem fn105_then_nonctrl :
    ∀ k (hk : k < 47), isNonControlOp (v2FnOps_105[65 + k]'(by simp [v2FnOps_105]; omega)) = true := by
  have hall : ∀ k : Fin 47, isNonControlOp (v2FnOps_105[65 + k.val]'(by have := k.isLt; simp [v2FnOps_105]; omega)) = true := by
    decide
  intro k hk
  exact hall ⟨k, hk⟩

private theorem fn105_else_nonctrl :
    ∀ k (hk : k < 3), isNonControlOp (v2FnOps_105[113 + k]'(by simp [v2FnOps_105]; omega)) = true := by
  have hall : ∀ k : Fin 3, isNonControlOp (v2FnOps_105[113 + k.val]'(by have := k.isLt; simp [v2FnOps_105]; omega)) = true := by
    decide
  intro k hk
  exact hall ⟨k, hk⟩

/-! ### Phase Lemmas for `v2FnBody_105` (`SQZ_Q_VERIFY`) -/

set_option maxRecDepth 2000 in
private theorem fn105_phase1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (st qBlob posBlob : ByteArray) (count domSize m : Nat) (rest altOut : List ByteArray)
    (hposSz : posBlob.size = count) (hcountLe : count ≤ 256)
    (hqSz : qBlob.size = 4 * m) (hmPos : 0 < m) (hmLe : m ≤ count) :
    RunsTo 26
      { ops := v2FnOps_105, ip := 0, codeSep := cs,
        stack := posBlob :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: encodeScriptNum (Int.ofNat count) :: st :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_105, ip := 26, codeSep := cs,
        stack := qBlob :: ByteArray.mk #[0x81] :: encodeScriptNum (Int.ofNat m) :: qBlob ::
                 encodeScriptNum (Int.ofNat domSize) :: encodeScriptNum (Int.ofNat count) :: st :: rest,
        altStack := posBlob :: altOut, controlStack := .loop 25 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hfc := fitsNum_small count (by omega)
  have hfm := fitsNum_small m (by omega)
  have hfq := fitsNum_small qBlob.size (by omega)
  have hmod : Int.tmod (Int.ofNat qBlob.size) (Int.ofNat 4) = Int.ofNat 0 := by
    rw [hqSz]; change Int.ofNat (4 * m % 4) = Int.ofNat 0; congr 1; omega
  have hrsh : Int.fdiv (Int.ofNat qBlob.size) (Int.ofNat (2 ^ 2)) = Int.ofNat m := by
    rw [hqSz]
    have h4m : 4 * m = (4 * m - 1) + 1 := by omega
    rw [h4m]; change Int.ofNat ((4 * m - 1 + 1) / 4) = Int.ofNat m; congr 1; omega
  have hA : RunsTo 13
      { ops := v2FnOps_105, ip := 0, codeSep := cs,
        stack := posBlob :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: encodeScriptNum (Int.ofNat count) :: st :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_105, ip := 13, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: encodeScriptNum (Int.ofNat count) :: st :: rest,
        altStack := posBlob :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
    apply rt_size hact (by decide) rfl
    apply rt_smallInt 4 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) rfl
    apply rt_numEqVerify hcfg hact (by decide) rfl (fitsNum_small posBlob.size (by omega)) hfc (by rw [hposSz])
    apply rt_toAlt hact (by decide) rfl
    apply rt_size hact (by decide) rfl
    apply rt_dup hact (by decide) rfl
    apply rt_smallInt 4 hact (by decide) rfl
    apply rt_mod hcfg hact (by decide) rfl hfq (fitsNum_small 4 (by decide)) (by decide) (by rw [hmod]; exact fitsNum_small 0 (by decide))
    rw [hmod]
    apply rt_not hcfg hact (by decide) rfl (fitsNum_small 0 (by decide))
    rw [encodeNotInt_nat_ms 0]
    apply rt_verify hact (by decide) rfl (by decide)
    apply rt_smallInt 2 hact (by decide) rfl
    apply rt_rshift hcfg hact (by decide) rfl hfq (fitsNum_small 2 (by decide)) (Int.natCast_nonneg _) (by rw [hrsh]; exact hfm)
    rw [hrsh]
    exact runsTo_refl _
  have hB : RunsTo 13
      { ops := v2FnOps_105, ip := 13, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: encodeScriptNum (Int.ofNat count) :: st :: rest,
        altStack := posBlob :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_105, ip := 26, codeSep := cs,
        stack := qBlob :: ByteArray.mk #[0x81] :: encodeScriptNum (Int.ofNat m) :: qBlob ::
                 encodeScriptNum (Int.ofNat domSize) :: encodeScriptNum (Int.ofNat count) :: st :: rest,
        altStack := posBlob :: altOut, controlStack := .loop 25 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hgt : decide (Int.ofNat m > Int.ofNat 0) = true := decide_eq_true (by change (m : Int) > 0; omega)
    have hle : decide (Int.ofNat m ≤ Int.ofNat count) = true := decide_eq_true (by change (m : Int) ≤ (count : Int); omega)
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))))) (by decide)
    apply rt_dup hact (by decide) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_gt hcfg hact (by decide) rfl hfm (fitsNum_small 0 (by decide))
    rw [hgt]
    apply rt_verify hact (by decide) rfl (by decide)
    apply rt_dup hact (by decide) rfl
    apply rt_smallInt 4 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) rfl
    apply rt_le hcfg hact (by decide) rfl hfm hfc
    rw [hle]
    apply rt_verify hact (by decide) rfl (by decide)
    apply rt_op1Negate hact (by decide) rfl
    apply rt_smallInt 2 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
    exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

set_option maxRecDepth 2000 in
private theorem fn105_sort_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (qBlob : ByteArray) (m : Nat) (rStk rAlt : List ByteArray)
    (hqSz : qBlob.size = 4 * m) (hmLe : m ≤ 256)
    (hsort : ∀ i, i + 1 < m → readU32LE qBlob (4 * i) < readU32LE qBlob (4 * (i + 1)))
    (rem : Nat) (hrem1 : 1 ≤ rem) (hremLe : rem ≤ m) (prev : Int) (hfprev : FitsNum prev)
    (hprevLt : prev < Int.ofNat (readU32LE qBlob (4 * (m - rem)))) :
    RunsTo (15 * rem)
      { ops := v2FnOps_105, ip := 26, codeSep := cs,
        stack := qBlob.extract (4 * (m - rem)) (4 * m) :: encodeScriptNum prev :: rStk,
        altStack := rAlt, controlStack := .loop 25 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_105, ip := 41, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum (Int.ofNat (readU32LE qBlob (4 * (m - 1)))) :: rStk,
        altStack := rAlt, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 25 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction rem generalizing prev with
  | zero => omega
  | succ k ih =>
    let off := 4 * (m - (k + 1))
    let qRem := qBlob.extract off (4 * m)
    let q4 := qRem.extract 0 4
    let qTail := qRem.extract 4 qRem.size
    let val := readU32LE qBlob off
    have hqRemSz : qRem.size = 4 * (k + 1) := by rw [ba_size_extract qBlob off (4 * m) (by omega)]; omega
    have hq4Eq : q4 = qBlob.extract off (off + 4) := by
      have h := ba_extract_extract qBlob off (4 * m) 0 4 (by omega) (by omega)
      rw [show off + 0 = off by omega] at h; exact h
    have hqTailEq : qTail = qBlob.extract (4 * (m - k)) (4 * m) := by
      have h := ba_extract_extract qBlob off (4 * m) 4 (4 * k) (by omega) (by omega)
      rw [show off + 4 = 4 * (m - k) by omega, show 4 * (m - k) + 4 * k = 4 * m by omega] at h
      dsimp [qTail]; rw [hqRemSz, show 4 * (k + 1) = 4 + 4 * k by omega]; exact h
    have hqTailSz : qTail.size = 4 * k := by rw [hqTailEq, ba_size_extract qBlob _ (4 * m) (by omega)]; omega
    have hq4Sz : q4.size = 4 := by rw [hq4Eq, ba_size_extract qBlob off (off + 4) (by omega)]; omega
    have hdecVal : decodeScriptNum (q4 ++ ByteArray.mk #[0x00]) = Int.ofNat val := by
      have hz : ByteArray.mk #[0x00] = zeroByte := rfl
      rw [hz, decodeScriptNum_append_zero, hq4Eq]; rfl
    have hfVal : FitsNum (Int.ofNat val) := readU32LE_fitsNum qBlob off
    have hgt : decide (Int.ofNat val > prev) = true := decide_eq_true (by omega)
    have hStep : RunsTo 14
        { ops := v2FnOps_105, ip := 26, codeSep := cs,
          stack := qRem :: encodeScriptNum prev :: rStk,
          altStack := rAlt, controlStack := .loop 25 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_105, ip := 40, codeSep := cs,
          stack := encodeBool (qTail.size == 0) :: qTail :: encodeScriptNum (Int.ofNat val) :: rStk,
          altStack := rAlt, controlStack := .loop 25 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))) (by decide)
      apply rt_smallInt 4 hactL (by decide) rfl
      apply rt_split hcfg hactL (by decide) rfl (fitsNum_small 4 (by decide)) (by omega)
      apply rt_swap hactL (by decide) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hactL (by decide) rfl (by decide) (by decide)
      apply rt_cat hcfg hactL (by decide) rfl (by rw [ba_size_append_ms, hq4Sz]; decide)
      apply rt_bin2num hcfg hactL (by decide) rfl (by rw [ba_size_append_ms, hq4Sz]; decide) (by rw [hdecVal]; exact hfVal)
      rw [hdecVal]
      apply rt_dup hactL (by decide) rfl
      apply rt_smallInt 3 hactL (by decide) rfl
      apply rt_roll hcfg hactL (by decide) rfl (fitsNum_small 3 (by decide)) rfl
      apply rt_gt hcfg hactL (by decide) rfl hfVal hfprev
      rw [hgt]
      apply rt_verify hactL (by decide) rfl (by decide)
      apply rt_swap hactL (by decide) rfl
      apply rt_size hactL (by decide) rfl
      apply rt_not hcfg hactL (by decide) rfl (fitsNum_small qTail.size (by omega))
      rw [encodeNotInt_nat_ms]
      exact runsTo_refl _
    cases k with
    | zero =>
      have htEmpty : qTail = ByteArray.empty := ba_empty_of_size_zero hqTailSz
      have hbeq : (qTail.size == 0) = true := by rw [hqTailSz]; rfl
      rw [hbeq, htEmpty] at hStep
      refine rt_cast_cost (c1 := 14 + 1) (by decide) (runsTo_trans hStep ?_)
      exact runsTo_until_exit _ 25 ctrl (encodeBool true) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
    | succ k' =>
      have hbeq : (qTail.size == 0) = false := by rw [hqTailSz]; simp [BEq.beq]
      rw [hbeq, hqTailEq] at hStep
      have hltNext : Int.ofNat val < Int.ofNat (readU32LE qBlob (4 * (m - (k' + 1)))) := by
        apply Int.ofNat_lt.mpr
        have h := hsort (m - (k' + 1 + 1)) (by omega)
        rw [show m - (k' + 1 + 1) + 1 = m - (k' + 1) by omega] at h
        exact h
      have hrec := ih (by omega) (by omega) (Int.ofNat val) hfVal hltNext
      refine rt_cast_cost (c1 := 14 + 1 + 15 * (k' + 1)) (by omega) (runsTo_trans (runsTo_trans hStep ?_) hrec)
      exact runsTo_until_continue _ 25 ctrl (encodeBool false) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)

set_option maxRecDepth 2000 in
private theorem fn105_between (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (st qBlob posBlob : ByteArray) (count domSize m lastVal : Nat) (rest altOut : List ByteArray)
    (hdomLt : domSize < 2 ^ 31) (hlastLt : lastVal < domSize) :
    RunsTo 11
      { ops := v2FnOps_105, ip := 41, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum (Int.ofNat lastVal) :: encodeScriptNum (Int.ofNat m) :: qBlob ::
                 encodeScriptNum (Int.ofNat domSize) :: encodeScriptNum (Int.ofNat count) :: st :: rest,
        altStack := posBlob :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_105, ip := 52, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 0) :: encodeNat4 0 :: encodeScriptNum (Int.ofNat m) :: qBlob ::
                 encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := posBlob :: altOut, controlStack := .loop 51 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hfdom : FitsNum (Int.ofNat domSize) := fitsNum_of_natAbs_lt _ 5 (by decide) (by change domSize < 256 ^ 5; omega)
  have hflast : FitsNum (Int.ofNat lastVal) := fitsNum_of_natAbs_lt _ 5 (by decide) (by change lastVal < 256 ^ 5; omega)
  have hlt : decide (Int.ofNat lastVal < Int.ofNat domSize) = true := decide_eq_true (by change (lastVal : Int) < (domSize : Int); omega)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))) (by decide)
  apply rt_drop hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_lt hcfg hact (by decide) rfl hflast hfdom
  rw [hlt]
  apply rt_verify hact (by decide) rfl (by decide)
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_drop hact (by decide) rfl
  apply rt_push (.direct 4) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [← encodeNat4_zero]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  exact runsTo_begin _ rfl hact (by dsimp; decide) rfl

set_option maxRecDepth 2000 in
private theorem fn105_inner_if_true (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (st qBlob posBlob h32 : ByteArray) (count domSize m blk slot j mask : Nat) (rest altOut : List ByteArray)
    (hdomPos : 0 < domSize) (hdomLt : domSize < 2 ^ 31)
    (hqSz : qBlob.size = 4 * m) (hmLe : m ≤ 30) (hposSz : posBlob.size = count) (_hcountLe : count ≤ 256)
    (hh32Sz : h32.size = 32) (hslot : slot < 8) (hj : j < count)
    (hpLt : (posBlob.data.getD j 0).toNat < m)
    (hqEq : readU32LE qBlob (4 * (posBlob.data.getD j 0).toNat) = readU32LE h32 (4 * slot) % domSize) :
    let p := (posBlob.data.getD j 0).toNat
    let hRem := h32.extract (4 * slot) 32
    let hRem' := h32.extract (4 * (slot + 1)) 32
    let posRem := posBlob.extract j count
    let posRem' := posBlob.extract (j + 1) count
    RunsTo 57
      { ops := v2FnOps_105, ip := 62, codeSep := cs,
        stack := hRem :: encodeScriptNum (Int.ofNat blk) :: encodeNat4 mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := posRem :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_105, ip := 119, codeSep := cs,
        stack := encodeBool (hRem'.size == 0) :: hRem' :: encodeScriptNum (Int.ofNat blk) ::
                 encodeNat4 ((1 <<< p) ||| mask) ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := posRem' :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let p := (posBlob.data.getD j 0).toNat
  let hRem := h32.extract (4 * slot) 32
  let hRem' := h32.extract (4 * (slot + 1)) 32
  let posRem := posBlob.extract j count
  let posRem' := posBlob.extract (j + 1) count
  let p1 := posRem.extract 0 1
  let w4 := hRem.extract 0 4
  let u := readU32LE h32 (4 * slot)
  have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
  have hposRemSz : posRem.size = count - j := by rw [ba_size_extract posBlob j count (by omega)]; omega
  have hposRem'Eq : posRem.extract 1 posRem.size = posRem' := by
    have h := ba_extract_extract posBlob j count 1 (count - (j + 1)) (by omega) (by omega)
    rw [show j + 1 + (count - (j + 1)) = count by omega] at h
    dsimp [posRem']; rw [hposRemSz, show count - j = 1 + (count - (j + 1)) by omega]; exact h
  have hp1Eq : p1 = posBlob.extract j (j + 1) := by
    have h := ba_extract_extract posBlob j count 0 1 (by omega) (by omega)
    rw [show j + 0 = j by omega] at h; exact h
  have hp1Sz : p1.size = 1 := by rw [hp1Eq, ba_size_extract posBlob j (j + 1) (by omega)]; omega
  have hdecP : decodeScriptNum (p1 ++ ByteArray.mk #[0x00]) = Int.ofNat p := by
    rw [hp1Eq]; exact ba_extract1_decode posBlob j (by omega)
  have hfp : FitsNum (Int.ofNat p) := fitsNum_small p (by omega)
  have hfm : FitsNum (Int.ofNat m) := fitsNum_small m (by omega)
  have hfdom : FitsNum (Int.ofNat domSize) := fitsNum_of_natAbs_lt _ 5 (by decide) (by change domSize < 256 ^ 5; omega)
  have hhRemSz : hRem.size = 32 - 4 * slot := by rw [ba_size_extract h32 (4 * slot) 32 (by omega)]; omega
  have hhRem'Eq : hRem.extract 4 hRem.size = hRem' := by
    have h := ba_extract_extract h32 (4 * slot) 32 4 (32 - 4 * (slot + 1)) (by omega) (by omega)
    rw [show 4 * slot + 4 = 4 * (slot + 1) by omega, show 4 * (slot + 1) + (32 - 4 * (slot + 1)) = 32 by omega] at h
    dsimp [hRem']; rw [hhRemSz, show 32 - 4 * slot = 4 + (32 - 4 * (slot + 1)) by omega]; exact h
  have hhRem'Sz : hRem'.size = 32 - 4 * (slot + 1) := by rw [ba_size_extract h32 (4 * (slot + 1)) 32 (by omega)]; omega
  have hw4Eq : w4 = h32.extract (4 * slot) (4 * slot + 4) := by
    have h := ba_extract_extract h32 (4 * slot) 32 0 4 (by omega) (by omega)
    rw [show 4 * slot + 0 = 4 * slot by omega] at h; exact h
  have hw4Sz : w4.size = 4 := by rw [hw4Eq, ba_size_extract h32 (4 * slot) (4 * slot + 4) (by omega)]; omega
  have hdecU : decodeScriptNum (w4 ++ ByteArray.mk #[0x00]) = Int.ofNat u := by
    have hz : ByteArray.mk #[0x00] = zeroByte := rfl
    rw [hz, decodeScriptNum_append_zero, hw4Eq]; rfl
  have hfu : FitsNum (Int.ofNat u) := readU32LE_fitsNum h32 (4 * slot)
  have htbPos : toBool (encodeScriptNum (Int.ofNat posRem.size)) = true := by
    have hne : Int.ofNat posRem.size ≠ 0 := by change (posRem.size : Int) ≠ 0; omega
    exact (toBool_encode_iff (Int.ofNat posRem.size)).mpr hne
  -- Chunk A (ip 62..65, cost 3): FROMALTSTACK, SIZE, IF (enter true)
  have hA : RunsTo 3
      { ops := v2FnOps_105, ip := 62, codeSep := cs,
        stack := hRem :: encodeScriptNum (Int.ofNat blk) :: encodeNat4 mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := posRem :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_105, ip := 65, codeSep := cs,
        stack := posRem :: hRem :: encodeScriptNum (Int.ofNat blk) :: encodeNat4 mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 1)) (by decide)
    apply rt_fromAlt hact (by decide) rfl
    apply rt_size hact (by decide) rfl
    have hif := runsTo_if_enter
      { ops := v2FnOps_105, ip := 64, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat posRem.size) :: posRem :: hRem :: encodeScriptNum (Int.ofNat blk) ::
                 encodeNat4 mask :: encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (encodeScriptNum (Int.ofNat posRem.size)) _ rfl hact (by dsimp; decide) rfl rfl
    rw [htbPos] at hif; exact hif
  -- Chunk B (ip 65..76, cost 11): pop p, verify p < m
  have hB : RunsTo 11
      { ops := v2FnOps_105, ip := 65, codeSep := cs,
        stack := posRem :: hRem :: encodeScriptNum (Int.ofNat blk) :: encodeNat4 mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_105, ip := 76, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat p) :: hRem :: encodeScriptNum (Int.ofNat blk) :: encodeNat4 mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := posRem' :: altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hlt : decide (Int.ofNat p < Int.ofNat m) = true := decide_eq_true (by change (p : Int) < (m : Int); omega)
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))) (by decide)
    apply rt_smallInt 1 hactT (by decide) rfl
    apply rt_split hcfg hactT (by decide) rfl (fitsNum_small 1 (by decide)) (by omega)
    rw [hposRem'Eq]
    apply rt_toAlt hactT (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hactT (by decide) rfl (by decide) (by decide)
    apply rt_cat hcfg hactT (by decide) rfl (by rw [ba_size_append_ms, hp1Sz]; decide)
    apply rt_bin2num hcfg hactT (by decide) rfl (by rw [ba_size_append_ms, hp1Sz]; decide) (by rw [hdecP]; exact hfp)
    rw [hdecP]
    apply rt_dup hactT (by decide) rfl
    apply rt_smallInt 5 hactT (by decide) rfl
    apply rt_pick hcfg hactT (by decide) rfl (fitsNum_small 5 (by decide)) rfl
    apply rt_lt hcfg hactT (by decide) rfl hfp hfm
    rw [hlt]
    apply rt_verify hactT (by decide) rfl (by decide)
    exact runsTo_refl _
  -- Chunk C (ip 76..86, cost 10): pop w4 from hRem, compute u % domSize
  have hC : RunsTo 10
      { ops := v2FnOps_105, ip := 76, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat p) :: hRem :: encodeScriptNum (Int.ofNat blk) :: encodeNat4 mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := posRem' :: altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_105, ip := 86, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (u % domSize)) :: hRem' :: encodeScriptNum (Int.ofNat p) ::
                 encodeScriptNum (Int.ofNat blk) :: encodeNat4 mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := posRem' :: altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hmod : Int.tmod (Int.ofNat u) (Int.ofNat domSize) = Int.ofNat (u % domSize) := rfl
    have hfumod : FitsNum (Int.ofNat (u % domSize)) :=
      fitsNum_of_natAbs_lt _ 5 (by decide) (by have : u % domSize < domSize := Nat.mod_lt _ hdomPos; change u % domSize < 256 ^ 5; omega)
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))) (by decide)
    apply rt_swap hactT (by decide) rfl
    apply rt_smallInt 4 hactT (by decide) rfl
    apply rt_split hcfg hactT (by decide) rfl (fitsNum_small 4 (by decide)) (by omega)
    rw [hhRem'Eq]
    apply rt_swap hactT (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hactT (by decide) rfl (by decide) (by decide)
    apply rt_cat hcfg hactT (by decide) rfl (by rw [ba_size_append_ms, hw4Sz]; decide)
    apply rt_bin2num hcfg hactT (by decide) rfl (by rw [ba_size_append_ms, hw4Sz]; decide) (by rw [hdecU]; exact hfu)
    rw [hdecU]
    apply rt_smallInt 7 hactT (by decide) rfl
    apply rt_pick hcfg hactT (by decide) rfl (fitsNum_small 7 (by decide)) rfl
    apply rt_mod hcfg hactT (by decide) rfl hfu hfdom (by change (domSize : Int) ≠ 0; omega) (by rw [hmod]; exact hfumod)
    rw [hmod]
    exact runsTo_refl _
  -- Chunk D (ip 86..101, cost 15): lookup qBlob[4*p..4*p+4] and verify equal to u % domSize
  have hD : RunsTo 15
      { ops := v2FnOps_105, ip := 86, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (u % domSize)) :: hRem' :: encodeScriptNum (Int.ofNat p) ::
                 encodeScriptNum (Int.ofNat blk) :: encodeNat4 mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := posRem' :: altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_105, ip := 101, codeSep := cs,
        stack := hRem' :: encodeScriptNum (Int.ofNat p) ::
                 encodeScriptNum (Int.ofNat blk) :: encodeNat4 mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := posRem' :: altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have h4p : Int.ofNat p * Int.ofNat (2 ^ 2) = Int.ofNat (4 * p) := by
      change Int.ofNat (p * 4) = Int.ofNat (4 * p); rw [Nat.mul_comm]
    let qSlice := qBlob.extract (4 * p) qBlob.size
    let qEntry := qSlice.extract 0 4
    have hqSliceSz : qSlice.size = qBlob.size - 4 * p := by rw [ba_size_extract qBlob (4 * p) qBlob.size (by omega)]; omega
    have hqEntryEq : qEntry = qBlob.extract (4 * p) (4 * p + 4) := by
      have h := ba_extract_extract qBlob (4 * p) qBlob.size 0 4 (by omega) (by omega)
      rw [show 4 * p + 0 = 4 * p by omega] at h; exact h
    have hqEntrySz : qEntry.size = 4 := by rw [hqEntryEq, ba_size_extract qBlob (4 * p) (4 * p + 4) (by omega)]; omega
    have hdecQ : decodeScriptNum (qEntry ++ ByteArray.mk #[0x00]) = Int.ofNat (readU32LE qBlob (4 * p)) := by
      have hz : ByteArray.mk #[0x00] = zeroByte := rfl
      rw [hz, decodeScriptNum_append_zero, hqEntryEq]; rfl
    have hfQ := readU32LE_fitsNum qBlob (4 * p)
    have hfumod : FitsNum (Int.ofNat (u % domSize)) :=
      fitsNum_of_natAbs_lt _ 5 (by decide) (by have : u % domSize < domSize := Nat.mod_lt _ hdomPos; change u % domSize < 256 ^ 5; omega)
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))) (by decide)
    apply rt_smallInt 6 hactT (by decide) rfl
    apply rt_pick hcfg hactT (by decide) rfl (fitsNum_small 6 (by decide)) rfl
    apply rt_smallInt 3 hactT (by decide) rfl
    apply rt_pick hcfg hactT (by decide) rfl (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 2 hactT (by decide) rfl
    apply rt_lshift hcfg hactT (by decide) rfl hfp (fitsNum_small 2 (by decide)) (by decide) (by rw [h4p]; exact fitsNum_small (4 * p) (by omega))
    rw [h4p]
    apply rt_split hcfg hactT (by decide) rfl (fitsNum_small (4 * p) (by omega)) (by omega)
    apply rt_nip hactT (by decide) rfl
    apply rt_smallInt 4 hactT (by decide) rfl
    apply rt_split hcfg hactT (by decide) rfl (fitsNum_small 4 (by decide)) (by change 4 ≤ qSlice.size; omega)
    apply rt_drop hactT (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hactT (by decide) rfl (by decide) (by decide)
    apply rt_cat hcfg hactT (by decide) rfl (by rw [ba_size_append_ms, hqEntrySz]; decide)
    apply rt_bin2num hcfg hactT (by decide) rfl (by rw [ba_size_append_ms, hqEntrySz]; decide) (by rw [hdecQ]; exact hfQ)
    rw [hdecQ]
    apply rt_numEqVerify hcfg hactT (by decide) rfl hfumod hfQ (by exact congrArg Int.ofNat hqEq.symm)
    exact runsTo_refl _
  -- Chunk E (ip 101..119, cost 18): OR bit (1 <<< p) into mask, ELSE + skip 3 + ENDIF + SIZE NOT
  have hE : RunsTo 18
      { ops := v2FnOps_105, ip := 101, codeSep := cs,
        stack := hRem' :: encodeScriptNum (Int.ofNat p) ::
                 encodeScriptNum (Int.ofNat blk) :: encodeNat4 mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := posRem' :: altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_105, ip := 119, codeSep := cs,
        stack := encodeBool (hRem'.size == 0) :: hRem' :: encodeScriptNum (Int.ofNat blk) ::
                 encodeNat4 ((1 <<< p) ||| mask) ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := posRem' :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hpowEq : Int.ofNat 1 * Int.ofNat (2 ^ p) = Int.ofNat (1 <<< p) := by
      rw [Nat.shiftLeft_eq]; change Int.ofNat (1 * 2 ^ p) = Int.ofNat (1 * 2 ^ p); rfl
    have hbitLt : 1 <<< p < 128 * 256 ^ 3 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      have h1 : 2 ^ p ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ 29 < 128 * 256 ^ 3 := by decide
      omega
    have hlim5 : 128 * 256 ^ 3 < 256 ^ 5 := by decide
    have hfbit : FitsNum (Int.ofNat (1 <<< p)) :=
      fitsNum_of_natAbs_lt _ 5 (by decide) (by change 1 <<< p < 256 ^ 5; omega)
    have hpad := padScriptNum_ofNat_lt_fixed 3 (1 <<< p) hbitLt
    have hE1 : RunsTo 11
        { ops := v2FnOps_105, ip := 101, codeSep := cs,
          stack := hRem' :: encodeScriptNum (Int.ofNat p) ::
                   encodeScriptNum (Int.ofNat blk) :: encodeNat4 mask ::
                   encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
          altStack := posRem' :: altOut, controlStack := .cond true :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_105, ip := 112, codeSep := cs,
          stack := hRem' :: encodeScriptNum (Int.ofNat blk) :: encodeNat4 ((1 <<< p) ||| mask) ::
                   encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
          altStack := posRem' :: altOut, controlStack := .cond true :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))) (by decide)
      apply rt_swap hactT (by decide) rfl
      apply rt_smallInt 1 hactT (by decide) rfl
      apply rt_swap hactT (by decide) rfl
      apply rt_lshift hcfg hactT (by decide) rfl (fitsNum_small 1 (by decide)) hfp (by omega) (by rw [hpowEq]; exact hfbit)
      rw [hpowEq]
      apply rt_smallInt 4 hactT (by decide) rfl
      apply rt_num2bin hcfg hactT (by decide) rfl (fitsNum_small 4 (by decide)) (by decide) hfbit hpad
      apply rt_smallInt 3 hactT (by decide) rfl
      apply rt_roll hcfg hactT (by decide) rfl (fitsNum_small 3 (by decide)) rfl
      apply rt_or hactT (by decide) rfl (zipBytes_or_encodeNat4 (1 <<< p) mask)
      apply rt_rot hactT (by decide) rfl
      apply rt_rot hactT (by decide) rfl
      exact runsTo_refl _
    have hElse := runsTo_else
      { ops := v2FnOps_105, ip := 112, codeSep := cs,
        stack := hRem' :: encodeScriptNum (Int.ofNat blk) :: encodeNat4 ((1 <<< p) ||| mask) ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := posRem' :: altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true ctrl rfl (by dsimp; decide) rfl rfl
    have hSkip := runsTo_skip_inactive
      { ops := v2FnOps_105, ip := 113, codeSep := cs,
        stack := hRem' :: encodeScriptNum (Int.ofNat blk) :: encodeNat4 ((1 <<< p) ||| mask) ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := posRem' :: altOut, controlStack := .cond false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      3 rfl rfl (by dsimp; decide) (fun k hk => fn105_else_nonctrl k hk)
    have hEnd := runsTo_endif
      { ops := v2FnOps_105, ip := 116, codeSep := cs,
        stack := hRem' :: encodeScriptNum (Int.ofNat blk) :: encodeNat4 ((1 <<< p) ||| mask) ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := posRem' :: altOut, controlStack := .cond false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false ctrl rfl (by dsimp; decide) rfl rfl
    have hPost : RunsTo 2
        { ops := v2FnOps_105, ip := 117, codeSep := cs,
          stack := hRem' :: encodeScriptNum (Int.ofNat blk) :: encodeNat4 ((1 <<< p) ||| mask) ::
                   encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
          altStack := posRem' :: altOut, controlStack := ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_105, ip := 119, codeSep := cs,
          stack := encodeBool (hRem'.size == 0) :: hRem' :: encodeScriptNum (Int.ofNat blk) ::
                   encodeNat4 ((1 <<< p) ||| mask) ::
                   encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
          altStack := posRem' :: altOut, controlStack := ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
      apply rt_size hact (by decide) rfl
      apply rt_not hcfg hact (by decide) rfl (fitsNum_small hRem'.size (by omega))
      rw [encodeNotInt_nat_ms]
      exact runsTo_refl _
    exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hE1 hElse) hSkip) hEnd) hPost)
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hA hB) hC) hD) hE)

set_option maxRecDepth 2000 in
private theorem fn105_inner_if_false (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (hRem : ByteArray) (rStk altOut : List ByteArray) :
    RunsTo 57
      { ops := v2FnOps_105, ip := 62, codeSep := cs, stack := hRem :: rStk,
        altStack := ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_105, ip := 119, codeSep := cs, stack := encodeBool true :: ByteArray.empty :: rStk,
        altStack := ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
  have hA : RunsTo 3
      { ops := v2FnOps_105, ip := 62, codeSep := cs, stack := hRem :: rStk,
        altStack := ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_105, ip := 65, codeSep := cs, stack := ByteArray.empty :: hRem :: rStk,
        altStack := altOut, controlStack := .cond false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 1)) (by decide)
    apply rt_fromAlt hact (by decide) rfl
    apply rt_size hact (by decide) rfl
    have hif := runsTo_if_enter
      { ops := v2FnOps_105, ip := 64, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat ByteArray.empty.size) :: ByteArray.empty :: hRem :: rStk,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (encodeScriptNum (Int.ofNat ByteArray.empty.size)) _ rfl hact (by dsimp; decide) rfl rfl
    have htb : toBool (encodeScriptNum (Int.ofNat ByteArray.empty.size)) = false := by decide
    rw [htb] at hif; exact hif
  have hSkip := runsTo_skip_inactive
    { ops := v2FnOps_105, ip := 65, codeSep := cs, stack := ByteArray.empty :: hRem :: rStk,
      altStack := altOut, controlStack := .cond false :: ctrl,
      fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    47 rfl rfl (by dsimp; decide) (fun k hk => fn105_then_nonctrl k hk)
  have hElse := runsTo_else
    { ops := v2FnOps_105, ip := 112, codeSep := cs, stack := ByteArray.empty :: hRem :: rStk,
      altStack := altOut, controlStack := .cond false :: ctrl,
      fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    false ctrl rfl (by dsimp; decide) rfl rfl
  have hBody : RunsTo 3
      { ops := v2FnOps_105, ip := 113, codeSep := cs, stack := ByteArray.empty :: hRem :: rStk,
        altStack := altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_105, ip := 116, codeSep := cs, stack := ByteArray.empty :: rStk,
        altStack := ByteArray.empty :: altOut, controlStack := .cond true :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_toAlt hactT (by decide) rfl
    apply rt_drop hactT (by decide) rfl
    apply rt_push .op0 ByteArray.empty hcfg hactT (by decide) rfl (by decide) (by decide)
    exact runsTo_refl _
  have hEnd := runsTo_endif
    { ops := v2FnOps_105, ip := 116, codeSep := cs, stack := ByteArray.empty :: rStk,
      altStack := ByteArray.empty :: altOut, controlStack := .cond true :: ctrl,
      fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    true ctrl rfl (by dsimp; decide) rfl rfl
  have hPost : RunsTo 2
      { ops := v2FnOps_105, ip := 117, codeSep := cs, stack := ByteArray.empty :: rStk,
        altStack := ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_105, ip := 119, codeSep := cs, stack := encodeBool true :: ByteArray.empty :: rStk,
        altStack := ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_size hact (by decide) rfl
    apply rt_not hcfg hact (by decide) rfl (fitsNum_small ByteArray.empty.size (by decide))
    rw [encodeNotInt_nat_ms]
    exact runsTo_refl _
  exact rt_cast_cost (by decide)
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hA hSkip) hElse) hBody) hEnd) hPost)

set_option maxRecDepth 2000 in
private theorem fn105_inner_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (st qBlob posBlob : ByteArray) (count domSize m blk : Nat) (rest altOut : List ByteArray)
    (hdomPos : 0 < domSize) (hdomLt : domSize < 2 ^ 31)
    (hqSz : qBlob.size = 4 * m) (hmLe : m ≤ 30) (hposSz : posBlob.size = count) (_hcountLe : count ≤ 256)
    (hmatch : ∀ j < count,
      let p := (posBlob.data.getD j 0).toNat
      p < m ∧ readU32LE qBlob (4 * p) = readU32LE (sqzQBlockHash st (j / 8)) (4 * (j % 8)) % domSize)
    (remSlots : Nat) (hrem1 : 1 ≤ remSlots) (hrem8 : remSlots ≤ 8)
    (j mask : Nat) (hjLe : j ≤ count) (hjBlk : j = 8 * blk + (8 - remSlots)) :
    let h32 := sqzQBlockHash st blk
    let consumed := min (count - j) remSlots
    let iters := if count - j ≥ remSlots then remSlots else (count - j) + 1
    RunsTo (58 * iters)
      { ops := v2FnOps_105, ip := 62, codeSep := cs,
        stack := h32.extract (4 * (8 - remSlots)) 32 :: encodeScriptNum (Int.ofNat blk) :: encodeNat4 mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := posBlob.extract j count :: altOut,
        controlStack := .loop 61 false :: .loop 51 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_105, ip := 120, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum (Int.ofNat blk) ::
                 encodeNat4 (mask ||| sqzQBitmask (posBlob.extract j (j + consumed)).data.toList) ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := posBlob.extract (j + consumed) count :: altOut,
        controlStack := .loop 51 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 51 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hact2 : executionIsActive (.loop 61 false :: .loop 51 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hh32Sz : (sqzQBlockHash st blk).size = 32 := sha256_size _
  induction remSlots generalizing j mask with
  | zero => omega
  | succ s ih =>
    by_cases hlt : j < count
    · have hdiv : j / 8 = blk := by omega
      have hmod : j % 8 = 8 - (s + 1) := by omega
      have ⟨hpLt, hqEq0⟩ := hmatch j hlt
      rw [hdiv, hmod] at hqEq0
      let p := (posBlob.data.getD j 0).toNat
      have hStep := fn105_inner_if_true tx idx cfg fnOut hcfg cs (.loop 61 false :: .loop 51 false :: ctrl)
        hact2 st qBlob posBlob (sqzQBlockHash st blk) count domSize m blk (8 - (s + 1)) j mask rest altOut
        hdomPos hdomLt hqSz hmLe hposSz _hcountLe hh32Sz (by omega) hlt hpLt hqEq0
      cases s with
      | zero =>
        have hhEmpty : (sqzQBlockHash st blk).extract (4 * (8 - 1 + 1)) 32 = ByteArray.empty :=
          ba_empty_of_size_zero (by rw [ba_size_extract _ _ 32 (by omega)]; omega)
        have hbeq : (((sqzQBlockHash st blk).extract (4 * (8 - 1 + 1)) 32).size == 0) = true := by
          rw [hhEmpty]; rfl
        dsimp only at hStep
        rw [show 8 - (0 + 1) = 7 by decide] at hStep ⊢
        rw [show 4 * (7 + 1) = 32 by decide] at hStep
        have hh32E : (sqzQBlockHash st blk).extract 32 32 = ByteArray.empty :=
          ba_empty_of_size_zero (by rw [ba_size_extract _ 32 32 (by decide)]; omega)
        rw [hh32E] at hStep
        have hconsEq : min (count - j) 1 = 1 := by omega
        have hitEq : (if count - j ≥ 1 then 1 else count - j + 1) = 1 := by split <;> omega
        have hmaskEq : mask ||| sqzQBitmask (posBlob.extract j (j + 1)).data.toList = (1 <<< p) ||| mask := by
          rw [ba_extract_toList_cons posBlob j (j + 1) (by omega) (by omega)]
          have hemp : (posBlob.extract (j + 1) (j + 1)).data.toList = [] :=
            List.eq_nil_of_length_eq_zero (by change (posBlob.extract (j + 1) (j + 1)).size = 0; rw [ba_size_extract _ _ _ (by omega)]; omega)
          rw [hemp]; simp only [sqzQBitmask, Nat.or_zero]; exact Nat.or_comm mask (1 <<< p)
        dsimp only
        rw [hconsEq, hitEq, hmaskEq]
        refine rt_cast_cost (c1 := 57 + 1) (by decide) (runsTo_trans hStep ?_)
        exact runsTo_until_exit _ 61 (.loop 51 false :: ctrl) (encodeBool true) _ rfl hact1 (by dsimp; decide) rfl rfl rfl (by decide)
      | succ s' =>
        have hnextOff : 8 - (s' + 1 + 1) + 1 = 8 - (s' + 1) := by omega
        have hhRem'Sz : ((sqzQBlockHash st blk).extract (4 * (8 - (s' + 1))) 32).size = 4 * (s' + 1) := by
          rw [ba_size_extract _ _ 32 (by omega), hh32Sz]; omega
        have hbeq : (((sqzQBlockHash st blk).extract (4 * (8 - (s' + 1))) 32).size == 0) = false := by
          rw [hhRem'Sz]; simp [BEq.beq]
        dsimp only at hStep
        rw [hnextOff, hbeq] at hStep
        have hrec := ih (by omega) (by omega) (j + 1) ((1 <<< p) ||| mask) (by omega) (by omega)
        have hconsEq : min (count - j) (s' + 1 + 1) = 1 + min (count - (j + 1)) (s' + 1) := by omega
        have hitEq : (if count - j ≥ s' + 1 + 1 then s' + 1 + 1 else count - j + 1) =
                     1 + (if count - (j + 1) ≥ s' + 1 then s' + 1 else count - (j + 1) + 1) := by
          split <;> split <;> omega
        have hmaskEq : mask ||| sqzQBitmask (posBlob.extract j (j + min (count - j) (s' + 1 + 1))).data.toList =
            ((1 <<< p) ||| mask) ||| sqzQBitmask (posBlob.extract (j + 1) (j + 1 + min (count - (j + 1)) (s' + 1))).data.toList := by
          rw [hconsEq, ← Nat.add_assoc]
          rw [ba_extract_toList_cons posBlob j (j + 1 + min (count - (j + 1)) (s' + 1)) (by omega) (by omega)]
          simp only [sqzQBitmask]
          rw [Nat.or_comm (1 <<< p) mask, Nat.or_assoc]
        dsimp only at hrec ⊢
        rw [hmaskEq, hconsEq, ← Nat.add_assoc, hitEq]
        refine rt_cast_cost (c1 := 57 + 1 + 58 * (if count - (j + 1) ≥ s' + 1 then s' + 1 else count - (j + 1) + 1))
          (by omega) (runsTo_trans (runsTo_trans hStep ?_) hrec)
        exact runsTo_until_continue _ 61 (.loop 51 false :: ctrl) (encodeBool false) _ rfl hact1 (by dsimp; decide) rfl rfl rfl (by decide)
    · have hjEq : j = count := by omega
      have hposEmpty : posBlob.extract count count = ByteArray.empty :=
        ba_empty_of_size_zero (by rw [ba_size_extract posBlob count count (by omega)]; omega)
      have hconsEq : min (count - count) (s + 1) = 0 := by omega
      have hitEq : (if count - count ≥ s + 1 then s + 1 else count - count + 1) = 1 := by split <;> omega
      have hmaskEq : mask ||| sqzQBitmask (posBlob.extract count (count + 0)).data.toList = mask := by
        rw [Nat.add_zero, hposEmpty]; simp [sqzQBitmask, show ByteArray.empty.data.toList = [] from rfl]
      dsimp only
      rw [hjEq, hconsEq, hitEq, hmaskEq]
      simp only [Nat.add_zero, hposEmpty]
      have hStep := fn105_inner_if_false tx idx cfg fnOut hcfg cs (.loop 61 false :: .loop 51 false :: ctrl)
        hact2 ((sqzQBlockHash st blk).extract (4 * (8 - (s + 1))) 32)
        (encodeScriptNum (Int.ofNat blk) :: encodeNat4 mask :: encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest)
        altOut
      refine rt_cast_cost (c1 := 57 + 1) (by decide) (runsTo_trans hStep ?_)
      exact runsTo_until_exit
        { ops := v2FnOps_105, ip := 119, codeSep := cs,
          stack := encodeBool true :: ByteArray.empty :: encodeScriptNum (Int.ofNat blk) :: encodeNat4 mask ::
                   encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
          altStack := ByteArray.empty :: altOut,
          controlStack := .loop 61 false :: .loop 51 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        61 (.loop 51 false :: ctrl) (encodeBool true) _ rfl hact1 (by dsimp; decide) rfl rfl rfl (by decide)

set_option maxRecDepth 2000 in
private theorem fn105_outer_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (st qBlob posBlob : ByteArray) (count domSize m : Nat) (rest altOut : List ByteArray)
    (hstSz : st.size ≤ 64) (hdomPos : 0 < domSize) (hdomLt : domSize < 2 ^ 31)
    (hqSz : qBlob.size = 4 * m) (hmLe : m ≤ 30) (hposSz : posBlob.size = count) (_hcountLe : count ≤ 256)
    (hmatch : ∀ j < count,
      let p := (posBlob.data.getD j 0).toNat
      p < m ∧ readU32LE qBlob (4 * p) = readU32LE (sqzQBlockHash st (j / 8)) (4 * (j % 8)) % domSize)
    (nBlks blk mask : Nat) (hn1 : 1 ≤ nBlks) (hblkPos : 8 * blk < count)
    (hnEq : nBlks = (count - 8 * blk + 7) / 8) :
    let remPos := count - 8 * blk
    RunsTo (18 * nBlks + 58 * (remPos + if remPos % 8 = 0 then 0 else 1))
      { ops := v2FnOps_105, ip := 52, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat blk) :: encodeNat4 mask ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := posBlob.extract (8 * blk) count :: altOut,
        controlStack := .loop 51 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_105, ip := 128, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (blk + nBlks)) ::
                 encodeNat4 (mask ||| sqzQBitmask (posBlob.extract (8 * blk) count).data.toList) ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 51 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction nBlks generalizing blk mask with
  | zero => omega
  | succ k ih =>
    have hblkLt : blk < 128 := by omega
    have hfblk := fitsNum_small blk (by omega)
    have hpad1 : padScriptNum (encodeScriptNum (Int.ofNat blk)) 1 = some (ByteArray.mk #[UInt8.ofNat blk]) := by
      have h := padScriptNum_ofNat_lt_fixed 0 blk (by omega)
      simpa [encodeNatFixed, Nat.mod_eq_of_lt (by omega : blk < 256)] using h
    have hHead : RunsTo 10
        { ops := v2FnOps_105, ip := 52, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat blk) :: encodeNat4 mask ::
                   encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
          altStack := posBlob.extract (8 * blk) count :: altOut,
          controlStack := .loop 51 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_105, ip := 62, codeSep := cs,
          stack := sqzQBlockHash st blk :: encodeScriptNum (Int.ofNat blk) :: encodeNat4 mask ::
                   encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
          altStack := posBlob.extract (8 * blk) count :: altOut,
          controlStack := .loop 61 false :: .loop 51 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))) (by decide)
      apply rt_smallInt 5 hact1 (by decide) rfl
      apply rt_pick hcfg hact1 (by decide) rfl (fitsNum_small 5 (by decide)) rfl
      apply rt_smallInt 2 hact1 (by decide) rfl
      rw [encodeScriptNum_2_ms]
      apply rt_cat hcfg hact1 (by decide) rfl (by rw [ba_size_append_ms]; change st.size + 1 ≤ 10000; omega)
      apply rt_over hact1 (by decide) rfl
      apply rt_smallInt 1 hact1 (by decide) rfl
      apply rt_num2bin hcfg hact1 (by decide) rfl (fitsNum_small 1 (by decide)) (by decide) hfblk hpad1
      apply rt_cat hcfg hact1 (by decide) rfl (by rw [ba_size_append_ms]; change (st ++ ByteArray.mk #[0x02]).data.size + 1 ≤ 10000; rw [ba_size_append_ms]; change st.size + 1 + 1 ≤ 10000; omega)
      apply rt_sha256 hact1 (by decide) rfl
      exact runsTo_begin _ rfl hact1 (by dsimp; decide) rfl
    have hIn := fn105_inner_loop tx idx cfg fnOut hcfg cs ctrl hact st qBlob posBlob count domSize m blk rest altOut
      hdomPos hdomLt hqSz hmLe hposSz _hcountLe hmatch 8 (by decide) (by decide) (8 * blk) mask (by omega) (by omega)
    have hh32Eq : (sqzQBlockHash st blk).extract (4 * (8 - 8)) 32 = sqzQBlockHash st blk := by
      have hsz : (sqzQBlockHash st blk).size = 32 := sha256_size _
      apply ba_ext; rw [ba_data_extract _ 0 32 (by decide)]
      apply Array.toList_inj.mp
      simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
      exact List.take_of_length_le (by change (sqzQBlockHash st blk).size ≤ 32; omega)
    dsimp only at hIn
    rw [hh32Eq] at hIn
    let consumed := min (count - 8 * blk) 8
    let mask' := mask ||| sqzQBitmask (posBlob.extract (8 * blk) (8 * blk + consumed)).data.toList
    let posNext := posBlob.extract (8 * blk + consumed) count
    have hposNextSz : posNext.size = count - (8 * blk + consumed) := by
      rw [ba_size_extract posBlob (8 * blk + consumed) count (by omega)]; omega
    have hTrail : RunsTo 7
        { ops := v2FnOps_105, ip := 120, codeSep := cs,
          stack := ByteArray.empty :: encodeScriptNum (Int.ofNat blk) :: encodeNat4 mask' ::
                   encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
          altStack := posNext :: altOut, controlStack := .loop 51 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_105, ip := 127, codeSep := cs,
          stack := encodeBool (posNext.size == 0) :: encodeScriptNum (Int.ofNat (blk + 1)) :: encodeNat4 mask' ::
                   encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
          altStack := posNext :: altOut, controlStack := .loop 51 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      have h1add : Int.ofNat blk + 1 = Int.ofNat (blk + 1) := rfl
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) (by decide)
      apply rt_drop hact1 (by decide) rfl
      apply rt_1add hcfg hact1 (by decide) rfl hfblk (by rw [h1add]; exact fitsNum_small (blk + 1) (by omega))
      rw [h1add]
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_size hact1 (by decide) rfl
      apply rt_not hcfg hact1 (by decide) rfl (fitsNum_small posNext.size (by omega))
      rw [encodeNotInt_nat_ms]
      apply rt_swap hact1 (by decide) rfl
      apply rt_toAlt hact1 (by decide) rfl
      exact runsTo_refl _
    cases k with
    | zero =>
      have hremLe8 : count - 8 * blk ≤ 8 := by omega
      have hconsEq : 8 * blk + consumed = count := by dsimp [consumed]; omega
      have hposEmpty : posNext = ByteArray.empty := ba_empty_of_size_zero (by rw [hposNextSz]; omega)
      have hbeq : (posNext.size == 0) = true := by rw [hposNextSz, hconsEq, Nat.sub_self]; rfl
      have hstep := runsTo_trans (runsTo_trans hHead hIn) hTrail
      rw [hbeq] at hstep
      have hmaskFin : mask' = mask ||| sqzQBitmask (posBlob.extract (8 * blk) count).data.toList := by
        dsimp [mask']; rw [hconsEq]
      have hitEq : (if count - 8 * blk ≥ 8 then 8 else count - 8 * blk + 1) =
                   (count - 8 * blk) + (if (count - 8 * blk) % 8 = 0 then 0 else 1) := by
        split <;> split <;> omega
      rw [hmaskFin, hposEmpty] at hstep
      refine rt_cast_cost (c1 := 10 + 58 * (if count - 8 * blk ≥ 8 then 8 else count - 8 * blk + 1) + 7 + 1)
        (by rw [hitEq]; omega) (runsTo_trans hstep ?_)
      exact runsTo_until_exit _ 51 ctrl (encodeBool true) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
    | succ k' =>
      have hremGt8 : 8 < count - 8 * blk := by omega
      have hconsEq : consumed = 8 := by dsimp [consumed]; omega
      have hnextIdx : 8 * blk + consumed = 8 * (blk + 1) := by omega
      have hbeq : (posNext.size == 0) = false := by rw [hposNextSz]; simp [BEq.beq]; omega
      have hstep := runsTo_trans (runsTo_trans hHead hIn) hTrail
      rw [hbeq] at hstep
      have hposNextEq : posNext = posBlob.extract (8 * (blk + 1)) count := by dsimp [posNext]; rw [hnextIdx]
      rw [hposNextEq] at hstep
      have hrec := ih (blk + 1) mask' (by omega) (by omega) (by omega)
      have hmaskTot : mask' ||| sqzQBitmask (posBlob.extract (8 * (blk + 1)) count).data.toList =
          mask ||| sqzQBitmask (posBlob.extract (8 * blk) count).data.toList := by
        dsimp [mask']; rw [hnextIdx, Nat.or_assoc, ← sqzQBitmask_append,
          ← ba_extract_toList_append posBlob (8 * blk) (8 * (blk + 1)) count (by omega) (by omega) (by omega)]
      have hblkTot : blk + 1 + (k' + 1) = blk + (k' + 1 + 1) := by omega
      dsimp only at hrec ⊢
      rw [hmaskTot, hblkTot] at hrec
      have hitEq : (if count - 8 * blk ≥ 8 then 8 else count - 8 * blk + 1) = 8 := by split <;> omega
      have hmodEq : (count - 8 * (blk + 1)) % 8 = (count - 8 * blk) % 8 := by
        rw [show count - 8 * blk = (count - 8 * (blk + 1)) + 8 by omega, Nat.add_mod_right]
      refine rt_cast_cost (c1 := 10 + 58 * (if count - 8 * blk ≥ 8 then 8 else count - 8 * blk + 1) + 7 + 1 +
            (18 * (k' + 1) + 58 * (count - 8 * (blk + 1) + if (count - 8 * (blk + 1)) % 8 = 0 then 0 else 1)))
        (by rw [hitEq, hmodEq]; split <;> omega)
        (runsTo_trans (runsTo_trans hstep ?_) hrec)
      exact runsTo_until_continue _ 51 ctrl (encodeBool false) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)

set_option maxRecDepth 2000 in
private theorem fn105_epilogue (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (st qBlob : ByteArray) (domSize m blkFinal maskVal : Nat) (rest altOut : List ByteArray)
    (hmPos : 0 < m) (hmLe : m ≤ 30) (hmaskEq : maskVal = 2 ^ m - 1) :
    RunsTo 13
      { ops := v2FnOps_105, ip := 128, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat blkFinal) :: encodeNat4 maskVal ::
                 encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) :: st :: rest,
        altStack := ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_105, ip := 141, codeSep := cs,
        stack := rest, altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have h2mLt : 2 ^ m ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hmLe
  have h2mPos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
  have hmaskLt : maskVal < 2 ^ 32 := by omega
  have hdecM := decodeScriptNum_encodeNat4_zero maskVal hmaskLt
  have hfMask : FitsNum (Int.ofNat maskVal) :=
    fitsNum_of_natAbs_lt _ 5 (by decide) (by change maskVal < 256 ^ 5; omega)
  have hf2m : FitsNum (Int.ofNat (2 ^ m)) :=
    fitsNum_of_natAbs_lt _ 5 (by decide) (by change 2 ^ m < 256 ^ 5; omega)
  have h1mul : Int.ofNat 1 * Int.ofNat (2 ^ m) = Int.ofNat (2 ^ m) := Int.one_mul _
  have h1sub : Int.ofNat (2 ^ m) - 1 = Int.ofNat (2 ^ m - 1) := by simp only [Int.ofNat_eq_natCast]; omega
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
  apply rt_fromAlt hact (by decide) rfl
  apply rt_drop hact (by decide) rfl
  apply rt_drop hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_cat hcfg hact (by decide) rfl (by rw [ba_size_append_ms, encodeNat4_size]; decide)
  apply rt_bin2num hcfg hact (by decide) rfl (by rw [ba_size_append_ms, encodeNat4_size]; decide) (by rw [hdecM]; exact hfMask)
  rw [hdecM]
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_lshift hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) (fitsNum_small m (by omega)) (by omega) (by rw [h1mul]; exact hf2m)
  rw [h1mul]
  apply rt_1sub hcfg hact (by decide) rfl hf2m (by rw [h1sub, ← hmaskEq]; exact hfMask)
  rw [h1sub]
  apply rt_numEqVerify hcfg hact (by decide) rfl hfMask (by rw [← hmaskEq]; exact hfMask) (congrArg Int.ofNat hmaskEq)
  apply rt_2drop hact (by decide) rfl
  apply rt_drop hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `v2FnBody_105` (`SQZ_Q_VERIFY`, 150 B, 141 ops):**
    verifies `sqzQVerifySpec st count domSize qBlob posBlob` — strict ascending order of `qBlob`
    (`0 < m ≤ min count 30`), `< domSize` upper bound, O(1) per-query Fiat-Shamir SHA-256 block match
    for all `j < count`, and exact bitmask coverage `sqzQBitmask posBlob = 2^m - 1`! -/
theorem cert_v2_fn105_SQZ_Q_VERIFY :
    FnSpec v2FnOps_105 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (st qBlob posBlob : ByteArray) (count domSize : Nat) (rest : List ByteArray),
        sqzQVerifySpec st count domSize qBlob posBlob ∧
        cost = 50 + 15 * (qBlob.size / 4) + 18 * ((count + 7) / 8) +
               58 * (count + if count % 8 = 0 then 0 else 1) ∧
        sin = posBlob :: qBlob :: encodeScriptNum (Int.ofNat domSize) ::
              encodeScriptNum (Int.ofNat count) :: st :: rest ∧
        sout = rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, halt, hfn, st, qBlob, posBlob, count, domSize, rest, hspec, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  rcases hspec with ⟨hstSz, hcountPos, hcountLe, hdomPos, hdomLt, hposSz,
                     m, hmLeCount, hmLe30, ⟨hqSz, hmPos, hsort, hlastLt⟩, hmatch, hbitmask⟩
  have hmDiv : qBlob.size / 4 = m := by rw [hqSz]; omega
  have hP1 := fn105_phase1 tx idx cfg fnOut hcfg cs ctrl hact st qBlob posBlob count domSize m sout altOut
    hposSz hcountLe hqSz hmPos hmLeCount
  have hqFull : qBlob.extract (4 * (m - m)) (4 * m) = qBlob := by
    rw [Nat.sub_self, Nat.mul_zero, ← hqSz]
    apply ba_ext; rw [ba_data_extract qBlob 0 qBlob.size (Nat.zero_le _)]
    apply Array.toList_inj.mp
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
    exact List.take_of_length_le (Nat.le_refl _)
  have hP2 := fn105_sort_loop tx idx cfg fnOut hcfg cs ctrl hact qBlob m
    (encodeScriptNum (Int.ofNat m) :: qBlob :: encodeScriptNum (Int.ofNat domSize) ::
     encodeScriptNum (Int.ofNat count) :: st :: sout)
    (posBlob :: altOut) hqSz (by omega) hsort m hmPos (Nat.le_refl m) (-1)
    (fitsNum_of_natAbs_lt _ 4 (by decide) (by decide)) (by change (-1 : Int) < (readU32LE qBlob (4 * (m - m)) : Int); omega)
  rw [hqFull, encodeScriptNum_neg1_ms] at hP2
  have hP3 := fn105_between tx idx cfg fnOut hcfg cs ctrl hact st qBlob posBlob count domSize m
    (readU32LE qBlob (4 * (m - 1))) sout altOut hdomLt hlastLt
  have hposFull : posBlob.extract (8 * 0) count = posBlob := by
    rw [Nat.mul_zero, ← hposSz]
    apply ba_ext; rw [ba_data_extract posBlob 0 posBlob.size (Nat.zero_le _)]
    apply Array.toList_inj.mp
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
    exact List.take_of_length_le (Nat.le_refl _)
  have hP4 := fn105_outer_loop tx idx cfg fnOut hcfg cs ctrl hact st qBlob posBlob count domSize m sout altOut
    hstSz hdomPos hdomLt hqSz hmLe30 hposSz hcountLe hmatch ((count + 7) / 8) 0 0
    (by omega) (by omega) (by omega)
  dsimp only at hP4
  rw [hposFull, Nat.zero_or, Nat.zero_add, Nat.mul_zero, Nat.sub_zero] at hP4
  have hP5 := fn105_epilogue tx idx cfg fnOut hcfg cs ctrl hact st qBlob domSize m ((count + 7) / 8)
    (sqzQBitmask posBlob.data.toList) sout altOut hmPos hmLe30 hbitmask
  have hAll := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hP1 hP2) hP3) hP4) hP5
  exact rt_cast_cost (by rw [hmDiv]; omega) hAll

end CashVM.WhirD13V2Cert
