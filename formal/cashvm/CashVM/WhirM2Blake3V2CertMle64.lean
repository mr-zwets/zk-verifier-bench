import CashVM.HoareStep
import CashVM.WhirM2Blake3V2CertMleShift

/-!
# CashVM.WhirM2Blake3V2CertMle64

100% separate-specification Lean 4 CashVM bytecode certification of
`m2v2FnOps_75` (`id = 0x22`, `EVAL_MLE_64`, 121 B, 111 ops, 5 loops, 0 ifs):
evaluates a `2^k`-coefficient (`3 ≤ k ≤ 8`, including `k = 6` / `64` coefficients = `1,536 B`)
multilinear polynomial `aFinal` at `k` canonical `EF3` challenges `alphaBuf` (`24*k B`),
enforcing canonical `< P` bounds on all input coordinates via `UNP_EF` (`fn61`) and
`UNP_EF_PK17` (`fn50`) and matching the pure algebraic `evalMleEF3` specification.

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

/-! ## Section 0: Shared ByteArray, Encoding & Packed 17B-Slot Helpers -/

private theorem m64_enc_neg1 : encodeScriptNum (-1) = ByteArray.mk #[0x81] := by
  have h1 : encodeNatLE 1 = [0x01] := by
    rw [encodeNatLE.eq_def]; simp; rw [encodeNatLE.eq_def]; simp
  change ByteArray.mk (attachSign true (encodeNatLE 1)).toArray = ByteArray.mk #[0x81]
  rw [h1]; rfl

private theorem m64_notBool (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum 1 = ByteArray.mk #[1]
    exact encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by simp [BEq.beq]; omega
    have h2 : (m + 1 == 0) = false := by simp [BEq.beq]
    rw [h1, h2]; rfl

private theorem m64_enc_24 : encodeScriptNum (Int.ofNat 24) = ByteArray.mk #[0x18] :=
  encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem m64_enc_48 : encodeScriptNum (Int.ofNat 48) = ByteArray.mk #[0x30] :=
  encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem m64_enc_192 : encodeScriptNum (Int.ofNat 192) = ByteArray.mk #[0xc0, 0x00] := by
  have h1 : encodeNatLE 192 = [0xc0] := by
    rw [encodeNatLE.eq_def]; simp; rw [encodeNatLE.eq_def]; simp
  change ByteArray.mk (attachSign false (encodeNatLE 192)).toArray = ByteArray.mk #[0xc0, 0x00]
  rw [h1]; rfl

private theorem m64_ba_empty {bs : ByteArray} (h : bs.size = 0) : bs = ByteArray.empty := by
  apply ba_ext; apply Array.ext
  · change bs.size = 0; exact h
  · intro i hi; change i < bs.size at hi; omega

private theorem m64_hnat_colsk (B a0 a1 a2 u1 u2 y0 y1 y2 : Nat) :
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

private theorem m64_mulCol17Pk_packedBound (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    PackedBound (3 * PNat * PNat) (mulCol17Pk (colsk a) b) := by
  have hw1 : FpCanon ((7 * a.c1) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw2 : FpCanon ((7 * a.c2) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hml : ∀ u v : Nat, u < PNat → v < PNat → u * v < PNat * PNat := fun u v hu hv =>
    Nat.mul_lt_mul_of_lt_of_lt hu hv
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
    have hcast := congrArg Int.ofNat (m64_hnat_colsk (256 ^ 17) a0 a1 a2 u1 u2 b0 b1 b2)
    simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul] at hcast
    dsimp only [a0, a1, a2, u1, u2, b0, b1, b2] at hcast
    conv at hcast => lhs; rw [
      Int.toNat_of_nonneg hw1.1, Int.toNat_of_nonneg hw2.1,
      Int.toNat_of_nonneg ha.1.1, Int.toNat_of_nonneg ha.2.1.1, Int.toNat_of_nonneg ha.2.2.1,
      Int.toNat_of_nonneg hb.1.1, Int.toNat_of_nonneg hb.2.1.1, Int.toNat_of_nonneg hb.2.2.1]
    exact hcast

private theorem m64_unpack17_canon (v : Int) : (unpack17 v).canonical := by
  unfold unpack17 EF3.canonical FpCanon
  exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem m64_unpack17_add {M1 M2 : Nat} {u v : Int}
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
    simpa only [Int.ofNat_eq_coe, Int.natCast_add] using hcast
  rw [hadd,
      unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.add fAdd; dsimp only
  have hm : ∀ a b : Nat, Int.ofNat (a + b) % P = (Int.ofNat a % P + Int.ofNat b % P) % P := fun a b => by
    rw [show Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b by rfl, Int.add_emod]
  rw [hm x0 y0, hm x1 y1, hm x2 y2]

private theorem fn75_size : m2v2FnOps_75.size = 111 := by decide

private theorem fn75_op_of_get {i : Nat} (hi : i < 111) {op : Opcode}
    (h : m2v2FnOps_75[i]'(by rw [fn75_size]; exact hi) = op) :
    m2v2FnOps_75[i]'(by rw [fn75_size]; exact hi) = op := h

/-! ## Section 1: Algebraic Bridge (`evalMleRounds` ↔ `evalMleEF3`) -/

private theorem m64_decodeEF3List_len (bs : ByteArray) : ∀ n, (decodeEF3List bs n).length = n
  | 0 => rfl
  | m + 1 => by simp [decodeEF3List, m64_decodeEF3List_len bs m]

private theorem m64_decodeEF3List_add (bs : ByteArray) (a b : Nat) (hsz : 24 * (a + b) ≤ bs.size) :
    decodeEF3List bs (a + b) =
      decodeEF3List (bs.extract 0 (24 * a)) a ++ decodeEF3List (bs.extract (24 * a) (24 * (a + b))) b := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, decodeEF3List, List.append_nil]
    clear hsz
    induction a with
    | zero => rfl
    | succ m _ =>
      have hsub : ∀ k ≤ m + 1, decodeEF3List (bs.extract 0 (24 * (m + 1))) k = decodeEF3List bs k := by
        intro k hk; induction k with
        | zero => rfl
        | succ j ihj =>
          simp only [decodeEF3List, ihj (by omega)]
          have h1 := ba_extract_extract bs 0 (24 * (m + 1)) (24 * j) 24 (by omega) (by omega)
          rw [show 0 + 24 * j = 24 * j by omega, show 24 * j + 24 = 24 * (j + 1) by omega] at h1
          rw [h1]
      exact (hsub (m + 1) (Nat.le_refl _)).symm
  | succ m ih =>
    have h1 : a + (m + 1) = (a + m) + 1 := by omega
    rw [h1]; simp only [decodeEF3List]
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
        intro k hk; induction k with
        | zero => rfl
        | succ j ihj =>
          simp only [decodeEF3List, ihj (by omega)]
          have he1 := ba_extract_extract bs (24 * a) (24 * (a + m + 1)) (24 * j) 24 (by omega) (by omega)
          have he2 := ba_extract_extract bs (24 * a) (24 * (a + m)) (24 * j) 24 (by omega) (by omega)
          rw [show 24 * j + 24 = 24 * (j + 1) by omega] at he1 he2
          rw [he1, he2]
      exact hgen m (Nat.le_refl _)
    rw [ih (by omega), ← hpreEq, hexLast, List.append_assoc]

private theorem m64_decodeEF3List_cons (bs : ByteArray) (n : Nat) (hsz : 24 * (n + 1) ≤ bs.size) :
    decodeEF3List bs (n + 1) =
      decodeEF3_24 (bs.extract 0 24) :: decodeEF3List (bs.extract 24 (24 * (n + 1))) n := by
  have h := m64_decodeEF3List_add bs 1 n (by omega)
  rw [show 1 + n = n + 1 by omega, show 24 * 1 = 24 by decide] at h
  rw [h]
  have h1 : decodeEF3List (bs.extract 0 24) 1 = [decodeEF3_24 (bs.extract 0 24)] := by
    simp only [decodeEF3List, List.nil_append]
    have hx := ba_extract_extract bs 0 24 0 24 (by decide) (by omega)
    simpa using congrArg (fun b => [decodeEF3_24 b]) hx
  rw [h1]; rfl

private theorem m64_evalMleFromPairs0_append (r0 : EF3) (xs ys : List EF3) (heven : xs.length % 2 = 0) :
    evalMleFromPairs0 r0 (xs ++ ys) = evalMleFromPairs0 r0 xs ++ evalMleFromPairs0 r0 ys := by
  match xs with
  | [] => rfl
  | [_] => simp at heven
  | a :: b :: tl =>
    simp only [List.cons_append, evalMleFromPairs0]
    rw [m64_evalMleFromPairs0_append r0 tl ys (by simp at heven; omega)]

private theorem m64_evalMleFromPairs0_props (r0 : EF3) (fs : List EF3) (hr0 : r0.canonical)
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
    have ⟨hlen, hbd, hmap⟩ := m64_evalMleFromPairs0_props r0 tl hr0 (by simp at heven; omega) htl
    have hpb0 : PackedBound PNat (pack17 f0) := pack17_packedBound f0 hf0
    have hpb1 : PackedBound (3 * PNat * PNat) (mulCol17Pk (colsk r0) f1) := m64_mulCol17Pk_packedBound r0 f1 hr0 hf1
    have hpb : PackedBound (PNat + 3 * PNat * PNat) (mleFoldPair0 r0 f0 f1) := sc_packedBound_add hpb0 hpb1
    have hunp : unpack17 (mleFoldPair0 r0 f0 f1) = EF3.add f0 (EF3.mul r0 f1) := by
      unfold mleFoldPair0
      rw [m64_unpack17_add hpb0 hpb1 (by decide), sc_unpack17_pack17 hf0, unpack17_mulCol17Pk r0 f1 hr0 hf1]
    refine ⟨by simp [evalMleFromPairs0, hlen]; omega, ?_, by simp [evalMleFromPairs0, evalMleEF3Step, hunp, hmap]⟩
    intro v hv
    simp only [evalMleFromPairs0, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact hpb
    · exact hbd v hv'

private theorem m64_mleFoldPairs_props (r : EF3) (M : Nat) (vs : List Int) (hr : r.canonical)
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
    have ⟨hlen, hbdTl, hmap⟩ := m64_mleFoldPairs_props r M tl hr (by simp at heven; omega) htl hM
    have hu1C : (unpack17 v1).canonical := m64_unpack17_canon v1
    have hpm : PackedBound (3 * PNat * PNat) (mulCol17Pk (colsk r) (unpack17 v1)) :=
      m64_mulCol17Pk_packedBound r (unpack17 v1) hr hu1C
    have hadd : PackedBound (M + 3 * PNat * PNat) (v0 + mulCol17Pk (colsk r) (unpack17 v1)) :=
      sc_packedBound_add hv0 hpm
    have hlim : M + 3 * PNat * PNat ≤ 256 ^ 17 := by
      have : 128 * 256 ^ 16 < 256 ^ 17 := by decide
      omega
    have hunp : unpack17 (v0 + mulCol17Pk (colsk r) (unpack17 v1)) = EF3.add (unpack17 v0) (EF3.mul r (unpack17 v1)) := by
      rw [m64_unpack17_add hv0 hpm hlim, unpack17_mulCol17Pk r (unpack17 v1) hr hu1C]
    refine ⟨by simp [mleFoldPairs, hlen]; omega, ?_, by simp [mleFoldPairs, evalMleEF3Step, hunp, hmap]⟩
    intro v hv
    simp only [mleFoldPairs, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact hadd
    · exact hbdTl v hv'

private theorem m64_evalMleRounds_props (rs : List EF3) (M : Nat) (vs : List Int)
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
    have ⟨hl1, hb1, hm1⟩ := m64_mleFoldPairs_props r M vs hrC heven hbd hM1
    have hl1' : (mleFoldPairs r vs).length = 2 ^ tail.length := by
      simp only [List.length_cons] at hlen; rw [hl1, hlen, hpow, Nat.mul_div_cancel_left _ (by decide)]
    have hM2 : (M + 3 * PNat * PNat) + 3 * tail.length * PNat * PNat ≤ 128 * 256 ^ 16 := by
      simp only [List.length_cons] at hM; rw [hstepMul] at hM; omega
    have ⟨hl2, hb2, hm2⟩ := ih (M + 3 * PNat * PNat) (mleFoldPairs r vs) htailC hl1' hb1 hM2
    simp only [evalMleRounds, evalMleEF3, List.length_cons]
    refine ⟨hl2, ?_, by rw [hm2, hm1]⟩
    rw [hstepMul, ← Nat.add_assoc]
    exact hb2

private def m64FoldPairsRev (r : EF3) : List Int → List Int → List Int
  | wOdd :: wEven :: tl, acc => m64FoldPairsRev r tl ((wEven + mulCol17Pk (colsk r) (unpack17 wOdd)) :: acc)
  | _, acc => acc

private theorem m64FoldPairsRev_append (r : EF3) (xs ys acc : List Int) (heven : xs.length % 2 = 0) :
    m64FoldPairsRev r (xs ++ ys) acc = m64FoldPairsRev r ys (m64FoldPairsRev r xs acc) := by
  match xs with
  | [] => rfl
  | [_] => simp at heven
  | a :: b :: tl =>
    simp only [List.cons_append, m64FoldPairsRev]
    exact m64FoldPairsRev_append r tl ys _ (by simp at heven; omega)

private theorem m64FoldPairsRev_reverse (r : EF3) (ws acc : List Int) (heven : ws.length % 2 = 0) :
    m64FoldPairsRev r ws.reverse acc = mleFoldPairs r ws ++ acc := by
  match ws with
  | [] => rfl
  | [_] => simp at heven
  | v0 :: v1 :: tl =>
    have hevTl : tl.length % 2 = 0 := by simp at heven; omega
    have hrev : (v0 :: v1 :: tl).reverse = tl.reverse ++ [v1, v0] := by simp [List.reverse_cons, List.append_assoc]
    rw [hrev, m64FoldPairsRev_append r tl.reverse [v1, v0] acc (by rw [List.length_reverse]; exact hevTl)]
    simp only [m64FoldPairsRev, mleFoldPairs, List.cons_append]
    rw [m64FoldPairsRev_reverse r tl acc hevTl]

/-! ## Section 2: Phase Lemmas for `m2v2FnOps_75` (`EVAL_MLE_64`) -/

private theorem fn75_prefix (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (alphaBuf aFinal : ByteArray) (rest altOut : List ByteArray)
    (halphaSz : 24 ≤ alphaBuf.size)
    (hr0C : (decodeEF3_24 (alphaBuf.extract 0 24)).canonical) :
    let r0 := decodeEF3_24 (alphaBuf.extract 0 24)
    let alphaRem := alphaBuf.extract 24 alphaBuf.size
    RunsTo 79
      { ops := m2v2FnOps_75, ip := 0, codeSep := cs, stack := alphaBuf :: aFinal :: rest, altStack := altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_75, ip := 12, codeSep := cs,
        stack := aFinal :: encodeScriptNum (colsk r0).2.2 :: encodeScriptNum (colsk r0).2.1 :: encodeScriptNum (colsk r0).1 :: rest,
        altStack := ByteArray.mk #[0x81] :: alphaRem :: altOut,
        controlStack := .loop 11 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk61 : fnLookup fnOut (ByteArray.mk #[0x16]) = some m2v2FnBody_61 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_61
  have hlk53 : fnLookup fnOut (encodeScriptNum 7) = some m2v2FnBody_53 :=
    m2v2_lk_small htbl 7 0x07 m2v2FnBody_53
      (encodeScriptNum_of_pos_bytes 7 [0x07] (ByteArray.mk #[0x07]) (by decide) (by decide) rfl (by omega) rfl)
      m2v2FnLookup_53
  have ha0Sz : (alphaBuf.extract 0 24).size = 24 := by rw [ba_size_extract alphaBuf 0 24 (by decide)]; omega
  apply rt_cast_cost (rfl : 1+(1+(1+(1+((1+24)+(1+((1+43)+(1+(1+(1+(1+1)))))))))) = 79)
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (by decide) (by decide)
  rw [← m64_enc_24]
  apply rt_split hcfg hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (fitsNum_small 24 (by decide)) halphaSz
  apply rt_toAlt hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn61_UNP_EF hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hlk61 decode_m2v2FnBody_61
    ⟨hcfg, rfl, rfl, rfl, alphaBuf.extract 0 24, aFinal :: rest, ha0Sz, hr0C, rfl, rfl⟩
  apply rt_smallInt 7 hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
  apply rt_invoke cert_m2v2_fn53_COLSK hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hlk53 decode_m2v2FnBody_53
    ⟨hcfg, rfl, rfl, rfl, decodeEF3_24 (alphaBuf.extract 0 24), aFinal :: rest, hr0C, rfl, rfl⟩
  apply rt_smallInt 3 hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
  apply rt_roll hcfg hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (fitsNum_small 3 (by decide)) rfl
  apply rt_op1Negate hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
  apply rt_toAlt hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
  exact runsTo_begin _ rfl hact (by change 11 < m2v2FnOps_75.size; rw [fn75_size]; decide) (fn75_op_of_get (i := 11) (by decide) rfl)

private theorem fn75_r0_pair_step (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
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
      { ops := m2v2FnOps_75, ip := 17, codeSep := cs,
        stack := chunk :: remBig :: encodeScriptNum (colsk r0).2.2 :: encodeScriptNum (colsk r0).2.1 :: encodeScriptNum (colsk r0).1 :: rest,
        altStack := altStk, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_75, ip := 45, codeSep := cs,
        stack := encodeBool (chRem.size == 0) :: chRem :: remBig ::
                 encodeScriptNum (colsk r0).2.2 :: encodeScriptNum (colsk r0).2.1 :: encodeScriptNum (colsk r0).1 :: rest,
        altStack := encodeScriptNum (mleFoldPair0 r0 f0 f1) :: altStk,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk61 : fnLookup fnOut (ByteArray.mk #[0x16]) = some m2v2FnBody_61 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_61
  have hlk50 : fnLookup fnOut (encodeScriptNum 4) = some m2v2FnBody_50 :=
    m2v2_lk_small htbl 4 0x04 m2v2FnBody_50
      (encodeScriptNum_of_pos_bytes 4 [0x04] (ByteArray.mk #[0x04]) (by decide) (by decide) rfl (by omega) rfl)
      m2v2FnLookup_50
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
    packedBound_fitsNum (by decide) (m64_mulCol17Pk_packedBound r0 f1 hr0C hf1C)
  have hfpk0 : FitsNum (pack17 f0) := packedBound_fitsNum (by decide) (pack17_packedBound f0 hf0C)
  have hfPair : FitsNum (mleFoldPair0 r0 f0 f1) :=
    packedBound_fitsNum (by decide) (sc_packedBound_add (pack17_packedBound f0 hf0C) (m64_mulCol17Pk_packedBound r0 f1 hr0C hf1C))
  have hA : RunsTo 45
      { ops := m2v2FnOps_75, ip := 17, codeSep := cs,
        stack := chunk :: remBig :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
        altStack := altStk, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_75, ip := 38, codeSep := cs,
        stack := encodeScriptNum (mulCol17Pk (colsk r0) f1) :: b0 :: chRem :: remBig ::
                 encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
        altStack := altStk, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hA1 : RunsTo 32
        { ops := m2v2FnOps_75, ip := 17, codeSep := cs,
          stack := chunk :: remBig :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
          altStack := altStk, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_75, ip := 25, codeSep := cs,
          stack := encodeScriptNum f1.c2 :: encodeScriptNum f1.c1 :: encodeScriptNum f1.c0 :: b0 :: chRem :: remBig ::
                   encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
          altStack := altStk, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      have hsub : Int.ofNat chunk.size - Int.ofNat 48 = Int.ofNat (chunk.size - 48) := by
        simp only [Int.ofNat_eq_coe]; omega
      apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+((1+24)+0))))))) = 32)
      apply rt_size hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (by decide) (by decide)
      rw [← m64_enc_48]
      apply rt_sub hcfg hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (fitsNum_small chunk.size (by omega)) (fitsNum_small 48 (by decide))
        (by rw [hsub]; exact fitsNum_small (chunk.size - 48) (by omega))
      rw [hsub]
      apply rt_split hcfg hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (fitsNum_small (chunk.size - 48) (by omega)) (by omega)
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (by decide) (by decide)
      rw [← m64_enc_24]
      apply rt_split hcfg hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (fitsNum_small 24 (by decide)) (by change 24 ≤ pair48.size; omega)
      rw [show pair48.size = 48 from hp48Sz]
      apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn61_UNP_EF hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hlk61 decode_m2v2FnBody_61
        ⟨hcfg, rfl, rfl, rfl, b1, _, hb1Sz, hf1C, rfl, rfl⟩
      exact runsTo_refl _
    have hA2 : RunsTo 13
        { ops := m2v2FnOps_75, ip := 25, codeSep := cs,
          stack := encodeScriptNum f1.c2 :: encodeScriptNum f1.c1 :: encodeScriptNum f1.c0 :: b0 :: chRem :: remBig ::
                   encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
          altStack := altStk, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_75, ip := 38, codeSep := cs,
          stack := encodeScriptNum (mulCol17Pk (colsk r0) f1) :: b0 :: chRem :: remBig ::
                   encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
          altStack := altStk, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))))) = 13)
      apply rt_smallInt 6 hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_pick hcfg hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (fitsNum_small 6 (by decide)) rfl
      apply rt_mul hcfg hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hf1_2 hR2f hfp2
      apply rt_swap hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_smallInt 7 hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_pick hcfg hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (fitsNum_small 7 (by decide)) rfl
      apply rt_mul hcfg hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hf1_1 hR1f hfp1
      apply rt_add hcfg hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hfp2 hfp1 hfs21
      apply rt_swap hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_smallInt 7 hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_pick hcfg hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (fitsNum_small 7 (by decide)) rfl
      apply rt_mul hcfg hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hf1_0 hR0f hfp0
      apply rt_add hcfg hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hfs21 hfp0 (by rw [hmulEq]; exact hfMul)
      rw [hmulEq]
      exact runsTo_refl _
    exact rt_cast_cost (rfl : 32 + 13 = 45) (runsTo_trans hA1 hA2)
  have hB : RunsTo 37
      { ops := m2v2FnOps_75, ip := 38, codeSep := cs,
        stack := encodeScriptNum (mulCol17Pk (colsk r0) f1) :: b0 :: chRem :: remBig ::
                 encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
        altStack := altStk, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_75, ip := 45, codeSep := cs,
        stack := encodeBool (chRem.size == 0) :: chRem :: remBig ::
                 encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
        altStack := encodeScriptNum (mleFoldPair0 r0 f0 f1) :: altStk,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+(1+((1+30)+(1+(1+(1+(1+0)))))) = 37)
    apply rt_swap hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
    apply rt_smallInt 4 hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
    apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hlk50 decode_m2v2FnBody_50
      ⟨hcfg, rfl, rfl, rfl, b0, _, hb0Sz, hf0C, rfl, rfl⟩
    have hcomm : mulCol17Pk (colsk r0) f1 + pack17 f0 = mleFoldPair0 r0 f0 f1 := by unfold mleFoldPair0; omega
    apply rt_add hcfg hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hfMul hfpk0 (by rw [hcomm]; exact hfPair)
    rw [hcomm]
    apply rt_toAlt hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
    apply rt_size hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
    apply rt_not hcfg hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (fitsNum_small chRem.size (by omega))
    rw [m64_notBool]
    exact runsTo_refl _
  exact rt_cast_cost (rfl : 45 + 37 = 82) (runsTo_trans hA hB)

private theorem fn75_r0_inner (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (r0 : EF3) (hr0C : r0.canonical)
    (n : Nat) (chunk remBig : ByteArray) (rest altStk : List ByteArray)
    (hn1 : 1 ≤ n) (hchSz : chunk.size = 48 * n) (hchMax : chunk.size ≤ 10000)
    (hcan : ∀ i < 2 * n, (decodeEF3_24 (chunk.extract (24 * i) (24 * (i + 1)))).canonical) :
    RunsTo (83 * n)
      { ops := m2v2FnOps_75, ip := 17, codeSep := cs,
        stack := chunk :: remBig :: encodeScriptNum (colsk r0).2.2 :: encodeScriptNum (colsk r0).2.1 :: encodeScriptNum (colsk r0).1 :: rest,
        altStack := altStk, controlStack := .loop 16 false :: .loop 11 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_75, ip := 46, codeSep := cs,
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
    have hStep := fn75_r0_pair_step tx idx cfg fnOut hcfg htbl cs (.loop 16 false :: .loop 11 false :: ctrl)
      hact2 r0 hr0C chunk remBig rest altStk (by omega) hchMax hf0C hf1C
    let vLast := mleFoldPair0 r0 (decodeEF3_24 (pair48.extract 0 24)) (decodeEF3_24 (pair48.extract 24 48))
    have hlistSplit : evalMleFromPairs0 r0 (decodeEF3List chunk (2 * (m + 1))) =
        evalMleFromPairs0 r0 (decodeEF3List chRem (2 * m)) ++ [vLast] := by
      have hadd := m64_decodeEF3List_add chunk (2 * m) 2 (by omega)
      rw [show 2 * m + 2 = 2 * (m + 1) by omega,
          show 24 * (2 * m) = chunk.size - 48 by omega,
          show 24 * (2 * (m + 1)) = chunk.size by omega] at hadd
      rw [hadd, m64_evalMleFromPairs0_append r0 _ _ (by rw [m64_decodeEF3List_len]; omega)]
      have h2 : decodeEF3List pair48 2 = [decodeEF3_24 (pair48.extract 0 24), decodeEF3_24 (pair48.extract 24 48)] := by
        simp [decodeEF3List]
      rw [show evalMleFromPairs0 r0 (decodeEF3List pair48 2) = [vLast] by rw [h2]; rfl]
    cases m with
    | zero =>
      have hchEmpty : chunk.extract 0 (chunk.size - 48) = ByteArray.empty := m64_ba_empty hchRemSz
      have hbeq : ((chunk.extract 0 (chunk.size - 48)).size == 0) = true := by rw [show (chunk.extract 0 (chunk.size - 48)).size = 0 from hchRemSz]; rfl
      dsimp only at hStep
      rw [hbeq, hchEmpty] at hStep
      have hresEq : evalMleFromPairs0 r0 (decodeEF3List chunk 2) = [vLast] := by
        simpa [decodeEF3List, evalMleFromPairs0] using hlistSplit
      rw [show 2 * (0 + 1) = 2 by decide, hresEq]
      refine rt_cast_cost (rfl : 82 + 1 = 83 * 1) (runsTo_trans hStep ?_)
      exact runsTo_until_exit _ 16 (.loop 11 false :: ctrl) (encodeBool true) _ rfl hact1
        (by change 45 < m2v2FnOps_75.size; rw [fn75_size]; decide) (fn75_op_of_get (i := 45) (by decide) rfl) rfl rfl (by decide)
    | succ m' =>
      have hbeq : (chRem.size == 0) = false := by rw [hchRemSz]; simp [BEq.beq]; omega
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
      exact runsTo_until_continue _ 16 (.loop 11 false :: ctrl) (encodeBool false) _ rfl hact1
        (by change 45 < m2v2FnOps_75.size; rw [fn75_size]; decide) (fn75_op_of_get (i := 45) (by decide) rfl) rfl rfl (by decide)

private theorem fn75_r0_outer (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (r0 : EF3) (hr0C : r0.canonical)
    (b : Nat) (buf : ByteArray) (rest altStk : List ByteArray)
    (hb1 : 1 ≤ b) (hbufSz : buf.size = 192 * b) (hbufMax : buf.size ≤ 10000)
    (hcan : ∀ i < 8 * b, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) :
    RunsTo (341 * b)
      { ops := m2v2FnOps_75, ip := 12, codeSep := cs,
        stack := buf :: encodeScriptNum (colsk r0).2.2 :: encodeScriptNum (colsk r0).2.1 :: encodeScriptNum (colsk r0).1 :: rest,
        altStack := altStk, controlStack := .loop 11 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_75, ip := 50, codeSep := cs,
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
        { ops := m2v2FnOps_75, ip := 12, codeSep := cs,
          stack := buf :: encodeScriptNum (colsk r0).2.2 :: encodeScriptNum (colsk r0).2.1 :: encodeScriptNum (colsk r0).1 :: rest,
          altStack := altStk, controlStack := .loop 11 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_75, ip := 17, codeSep := cs,
          stack := ch192 :: bRem :: encodeScriptNum (colsk r0).2.2 :: encodeScriptNum (colsk r0).2.1 :: encodeScriptNum (colsk r0).1 :: rest,
          altStack := altStk, controlStack := .loop 16 false :: .loop 11 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      have hsub : Int.ofNat buf.size - Int.ofNat 192 = Int.ofNat (buf.size - 192) := by
        simp only [Int.ofNat_eq_coe]; omega
      apply rt_cast_cost (rfl : 1+(1+(1+(1+1))) = 5)
      apply rt_size hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (by decide) (by decide)
      rw [← m64_enc_192]
      apply rt_sub hcfg hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (fitsNum_small buf.size (by omega)) (fitsNum_small 192 (by decide))
        (by rw [hsub]; exact fitsNum_small (buf.size - 192) (by omega))
      rw [hsub]
      apply rt_split hcfg hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (fitsNum_small (buf.size - 192) (by omega)) (by omega)
      exact runsTo_begin _ rfl hact1 (by change 16 < m2v2FnOps_75.size; rw [fn75_size]; decide) (fn75_op_of_get (i := 16) (by decide) rfl)
    have hchCan : ∀ i < 8, (decodeEF3_24 (ch192.extract (24 * i) (24 * (i + 1)))).canonical := by
      intro i hi
      have hx := ba_extract_extract buf (buf.size - 192) buf.size (24 * i) 24 (by omega) (by omega)
      rw [show buf.size - 192 + 24 * i = 24 * (8 * m + i) by omega,
          show 24 * i + 24 = 24 * (i + 1) by omega,
          show 24 * (8 * m + i) + 24 = 24 * (8 * m + i + 1) by omega] at hx
      dsimp [ch192]; rw [hx]; exact hcan (8 * m + i) (by omega)
    have hIn := fn75_r0_inner tx idx cfg fnOut hcfg htbl cs ctrl hact r0 hr0C 4 ch192 bRem rest altStk
      (by decide) (by rw [hchSz]) (by omega) hchCan
    rw [show 2 * 4 = 8 by decide] at hIn
    let altNew := (evalMleFromPairs0 r0 (decodeEF3List ch192 8)).map encodeScriptNum ++ altStk
    have hTail : RunsTo 3
        { ops := m2v2FnOps_75, ip := 46, codeSep := cs,
          stack := ByteArray.empty :: bRem :: encodeScriptNum (colsk r0).2.2 :: encodeScriptNum (colsk r0).2.1 :: encodeScriptNum (colsk r0).1 :: rest,
          altStack := altNew, controlStack := .loop 11 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_75, ip := 49, codeSep := cs,
          stack := encodeBool (bRem.size == 0) :: bRem :: encodeScriptNum (colsk r0).2.2 :: encodeScriptNum (colsk r0).2.1 :: encodeScriptNum (colsk r0).1 :: rest,
          altStack := altNew, controlStack := .loop 11 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (rfl : 1+(1+(1+0)) = 3)
      apply rt_drop hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_size hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_not hcfg hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (fitsNum_small bRem.size (by omega))
      rw [m64_notBool]
      exact runsTo_refl _
    have hlistSplit : evalMleFromPairs0 r0 (decodeEF3List buf (8 * (m + 1))) =
        evalMleFromPairs0 r0 (decodeEF3List bRem (8 * m)) ++ evalMleFromPairs0 r0 (decodeEF3List ch192 8) := by
      have hadd := m64_decodeEF3List_add buf (8 * m) 8 (by omega)
      rw [show 8 * m + 8 = 8 * (m + 1) by omega,
          show 24 * (8 * m) = buf.size - 192 by omega,
          show 24 * (8 * (m + 1)) = buf.size by omega] at hadd
      rw [hadd, m64_evalMleFromPairs0_append r0 _ _ (by rw [m64_decodeEF3List_len]; omega)]
    cases m with
    | zero =>
      have hbEmpty : bRem = ByteArray.empty := m64_ba_empty hbRemSz
      have hbeq : (bRem.size == 0) = true := by rw [hbRemSz]; rfl
      have hstep := runsTo_trans (runsTo_trans hHead hIn) hTail
      rw [hbeq, hbEmpty] at hstep
      have hresEq : evalMleFromPairs0 r0 (decodeEF3List buf 8) = evalMleFromPairs0 r0 (decodeEF3List ch192 8) := by
        simpa [decodeEF3List, evalMleFromPairs0] using hlistSplit
      rw [show 8 * (0 + 1) = 8 by decide, hresEq]
      refine rt_cast_cost (rfl : 5 + 83 * 4 + 3 + 1 = 341 * 1) (runsTo_trans hstep ?_)
      exact runsTo_until_exit _ 11 ctrl (encodeBool true) _ rfl hact
        (by change 49 < m2v2FnOps_75.size; rw [fn75_size]; decide) (fn75_op_of_get (i := 49) (by decide) rfl) rfl rfl (by decide)
    | succ m' =>
      have hbeq : (bRem.size == 0) = false := by rw [hbRemSz]; simp [BEq.beq]; omega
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
      exact runsTo_until_continue _ 11 ctrl (encodeBool false) _ rfl hact
        (by change 49 < m2v2FnOps_75.size; rw [fn75_size]; decide) (fn75_op_of_get (i := 49) (by decide) rfl) rfl rfl (by decide)

private theorem fn75_drain_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (base : Nat) (hbase : base = 53 ∨ base = 93)
    (altRest : List ByteArray) :
    ∀ (xs : List Int) (acc : List ByteArray),
      (∀ v ∈ xs, 0 ≤ v ∧ FitsNum v) →
      RunsTo (5 * (xs.length + 1))
        { ops := m2v2FnOps_75, ip := base + 1, codeSep := cs, stack := acc,
          altStack := xs.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altRest,
          controlStack := .loop base false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_75, ip := base + 6, codeSep := cs,
          stack := ByteArray.mk #[0x81] :: (xs.reverse.map encodeScriptNum ++ acc),
          altStack := altRest, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop base false :: ctrl) = true := by simp [executionIsActive, hact]
  have hf0 := fitsNum_small 0 (by decide)
  have hfneg1 : FitsNum (-1) := fitsNum_of_natAbs_lt _ 4 (by decide) (by decide)
  have hsz1 : base + 1 < m2v2FnOps_75.size := by rw [fn75_size]; rcases hbase with rfl | rfl <;> decide
  have hsz2 : base + 2 < m2v2FnOps_75.size := by rw [fn75_size]; rcases hbase with rfl | rfl <;> decide
  have hsz3 : base + 3 < m2v2FnOps_75.size := by rw [fn75_size]; rcases hbase with rfl | rfl <;> decide
  have hsz4 : base + 4 < m2v2FnOps_75.size := by rw [fn75_size]; rcases hbase with rfl | rfl <;> decide
  have hsz5 : base + 5 < m2v2FnOps_75.size := by rw [fn75_size]; rcases hbase with rfl | rfl <;> decide
  have hop1 : m2v2FnOps_75[base + 1]'hsz1 = .opFromAltStack := by rcases hbase with rfl | rfl <;> exact fn75_op_of_get (by decide) rfl
  have hop2 : m2v2FnOps_75[base + 2]'hsz2 = .opDup := by rcases hbase with rfl | rfl <;> exact fn75_op_of_get (by decide) rfl
  have hop3 : m2v2FnOps_75[base + 3]'hsz3 = .push .op0 ByteArray.empty := by rcases hbase with rfl | rfl <;> exact fn75_op_of_get (by decide) rfl
  have hop4 : m2v2FnOps_75[base + 4]'hsz4 = .opLessThan := by rcases hbase with rfl | rfl <;> exact fn75_op_of_get (by decide) rfl
  have hop5 : m2v2FnOps_75[base + 5]'hsz5 = .opUntil := by rcases hbase with rfl | rfl <;> exact fn75_op_of_get (by decide) rfl
  intro xs; induction xs with
  | nil =>
    intro acc _
    have h1 : RunsTo 4
        { ops := m2v2FnOps_75, ip := base + 1, codeSep := cs, stack := acc,
          altStack := ByteArray.mk #[0x81] :: altRest,
          controlStack := .loop base false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_75, ip := base + 5, codeSep := cs,
          stack := encodeBool true :: ByteArray.mk #[0x81] :: acc,
          altStack := altRest, controlStack := .loop base false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (rfl : 1+(1+(1+(1+0))) = 4)
      apply rt_fromAlt hactL hsz1 hop1
      apply rt_dup hactL hsz2 hop2
      apply rt_push .op0 ByteArray.empty hcfg hactL hsz3 hop3 (by decide) (by decide)
      rw [← m64_enc_neg1, show ByteArray.empty = encodeScriptNum 0 from rfl]
      apply rt_lt hcfg hactL hsz4 hop4 hfneg1 hf0
      exact runsTo_refl _
    refine rt_cast_cost (rfl : 4 + 1 = 5 * (0 + 1)) (runsTo_trans h1 ?_)
    exact runsTo_until_exit _ base ctrl (encodeBool true) _ rfl hact hsz5 hop5 rfl rfl (by decide)
  | cons x tl ih =>
    intro acc hxs
    have ⟨hxnn, hxf⟩ := hxs x (List.Mem.head _)
    have hlt : decide (x < Int.ofNat 0) = false := decide_eq_false (by change ¬ (x < 0); omega)
    have h1 : RunsTo 4
        { ops := m2v2FnOps_75, ip := base + 1, codeSep := cs, stack := acc,
          altStack := encodeScriptNum x :: (tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altRest),
          controlStack := .loop base false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_75, ip := base + 5, codeSep := cs,
          stack := encodeBool false :: encodeScriptNum x :: acc,
          altStack := tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altRest,
          controlStack := .loop base false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (rfl : 1+(1+(1+(1+0))) = 4)
      apply rt_fromAlt hactL hsz1 hop1
      apply rt_dup hactL hsz2 hop2
      apply rt_push .op0 ByteArray.empty hcfg hactL hsz3 hop3 (by decide) (by decide)
      rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
      apply rt_lt hcfg hactL hsz4 hop4 hxf hf0
      rw [hlt]; exact runsTo_refl _
    have hrec := ih (encodeScriptNum x :: acc) (fun v hv => hxs v (List.Mem.tail _ hv))
    have hrev : (x :: tl).reverse.map encodeScriptNum ++ acc = tl.reverse.map encodeScriptNum ++ encodeScriptNum x :: acc := by
      simp [List.reverse_cons, List.map_append, List.append_assoc]
    rw [hrev]
    refine rt_cast_cost (c1 := 4 + 1 + 5 * (tl.length + 1)) (by simp; omega)
      (runsTo_trans (runsTo_trans h1 ?_) hrec)
    exact runsTo_until_continue _ base ctrl (encodeBool false) _ rfl hact hsz5 hop5 rfl rfl (by decide)

private theorem fn75_mid_drain (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (d0 d1 d2 d3 : ByteArray) (vs : List Int) (rest altRest : List ByteArray)
    (hvs : ∀ v ∈ vs, 0 ≤ v ∧ FitsNum v) :
    RunsTo (6 + 5 * (vs.length + 1))
      { ops := m2v2FnOps_75, ip := 50, codeSep := cs,
        stack := d0 :: d1 :: d2 :: d3 :: rest,
        altStack := vs.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altRest,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_75, ip := 61, codeSep := cs,
        stack := vs.reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
        altStack := altRest, controlStack := .loop 60 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hPre : RunsTo 4
      { ops := m2v2FnOps_75, ip := 50, codeSep := cs,
        stack := d0 :: d1 :: d2 :: d3 :: rest,
        altStack := vs.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altRest,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_75, ip := 54, codeSep := cs,
        stack := ByteArray.mk #[0x81] :: rest,
        altStack := vs.map encodeScriptNum ++ ByteArray.mk #[0x81] :: altRest,
        controlStack := .loop 53 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+(1+(1+1)) = 4)
    apply rt_2drop hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
    apply rt_2drop hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
    apply rt_op1Negate hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
    exact runsTo_begin _ rfl hact (by change 53 < m2v2FnOps_75.size; rw [fn75_size]; decide) (fn75_op_of_get (i := 53) (by decide) rfl)
  have hLoop := fn75_drain_loop tx idx cfg fnOut hcfg cs ctrl hact 53 (Or.inl rfl) altRest vs (ByteArray.mk #[0x81] :: rest) hvs
  have hPost : RunsTo 2
      { ops := m2v2FnOps_75, ip := 59, codeSep := cs,
        stack := ByteArray.mk #[0x81] :: (vs.reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
        altStack := altRest, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_75, ip := 61, codeSep := cs,
        stack := vs.reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
        altStack := altRest, controlStack := .loop 60 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+1 = 2)
    apply rt_drop hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
    exact runsTo_begin _ rfl hact (by change 60 < m2v2FnOps_75.size; rw [fn75_size]; decide) (fn75_op_of_get (i := 60) (by decide) rfl)
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

private theorem fn75_r2_inner (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (rest : List ByteArray)
    (r : EF3) (M : Nat) (revWs altAcc : List Int) (rAlt : List ByteArray)
    (hrC : r.canonical) (hM : M + 3 * PNat * PNat ≤ 128 * 256 ^ 16)
    (hEven : revWs.length % 2 = 0) (hNe : revWs ≠ [])
    (hbd : ∀ w ∈ revWs, PackedBound M w) :
    RunsTo (46 * (revWs.length / 2))
      { ops := m2v2FnOps_75, ip := 72, codeSep := cs,
        stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 (revWs.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
        altStack := altAcc.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
        controlStack := .loop 71 false :: .loop 60 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_75, ip := 91, codeSep := cs,
        stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 ByteArray.mk #[0x81] :: rest,
        altStack := (m64FoldPairsRev r revWs altAcc).map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
        controlStack := .loop 60 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk69 : fnLookup fnOut (ByteArray.mk #[0x29]) = some m2v2FnBody_69 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_69
  have hact1 : executionIsActive (.loop 60 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hact2 : executionIsActive (.loop 71 false :: .loop 60 false :: ctrl) = true := by simp [executionIsActive, hact]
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
    have hprodB : PackedBound (3 * PNat * PNat) prod := m64_mulCol17Pk_packedBound r (unpack17 wOdd) hrC (m64_unpack17_canon wOdd)
    have huB : PackedBound (M + 3 * PNat * PNat) u := sc_packedBound_add hwEvenB hprodB
    have hfwEven : FitsNum wEven := packedBound_fitsNum (by omega) hwEvenB
    have hfprod : FitsNum prod := packedBound_fitsNum (by decide) hprodB
    have hfu : FitsNum u := packedBound_fitsNum hM huB
    let nextTop : Int := match tl with | [] => -1 | w' :: _ => w'
    have htopEq : (tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest)[0]? = some (encodeScriptNum nextTop) := by
      cases tl with
      | nil => simp [nextTop, m64_enc_neg1]
      | cons w' _ => simp [nextTop]
    have hfNext : FitsNum nextTop := by
      cases tl with
      | nil => dsimp [nextTop]; exact fitsNum_of_natAbs_lt _ 4 (by decide) (by decide)
      | cons w' _ =>
        dsimp [nextTop]
        exact packedBound_fitsNum (by omega) (hbd w' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    have hStep : RunsTo 45
        { ops := m2v2FnOps_75, ip := 72, codeSep := cs,
          stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                   encodeScriptNum wOdd :: encodeScriptNum wEven :: (tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := altAcc.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
          controlStack := .loop 71 false :: .loop 60 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_75, ip := 90, codeSep := cs,
          stack := encodeBool (decide (nextTop < 0)) ::
                   encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                   (tl.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := (u :: altAcc).map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
          controlStack := .loop 71 false :: .loop 60 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+(1+((1+27)+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))))) = 45)
      apply rt_smallInt 2 hact2 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_pick hcfg hact2 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hf2 rfl
      apply rt_smallInt 2 hact2 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_pick hcfg hact2 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hf2 rfl
      apply rt_smallInt 2 hact2 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_pick hcfg hact2 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hf2 rfl
      apply rt_smallInt 6 hact2 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_roll hcfg hact2 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hf6 rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x29]) hcfg hact2 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (by decide) (by decide)
      rw [hwOddEq]
      apply rt_invoke cert_m2v2_fn69_MUL_COL17_PK hact2 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hlk69 decode_m2v2FnBody_69
        ⟨hcfg, rfl, rfl, rfl, r, x0, x1, x2, _, hrC, by omega, by omega, by omega, rfl, rfl⟩
      rw [← hunpOdd]
      apply rt_smallInt 4 hact2 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_roll hcfg hact2 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hf4 rfl
      apply rt_add hcfg hact2 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hfprod hfwEven (by rw [Int.add_comm]; exact hfu)
      rw [Int.add_comm prod wEven]
      apply rt_toAlt hact2 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_smallInt 3 hact2 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_pick hcfg hact2 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hf3 (by simpa [List.getElem?_cons_succ] using htopEq)
      apply rt_push .op0 ByteArray.empty hcfg hact2 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (by decide) (by decide)
      rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
      apply rt_lt hcfg hact2 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hfNext (fitsNum_small 0 (by decide))
      exact runsTo_refl _
    cases tl with
    | nil =>
      have htrue : decide (nextTop < 0) = true := by dsimp [nextTop]; decide
      rw [htrue] at hStep
      simp only [m64FoldPairsRev, List.map_nil, List.nil_append, List.length_cons, List.length_nil]
      refine rt_cast_cost (rfl : 45 + 1 = 46 * (2 / 2)) (runsTo_trans hStep ?_)
      exact runsTo_until_exit _ 71 (.loop 60 false :: ctrl) (encodeBool true) _ rfl hact1
        (by change 90 < m2v2FnOps_75.size; rw [fn75_size]; decide) (fn75_op_of_get (i := 90) (by decide) rfl) rfl rfl (by decide)
    | cons w' tl' =>
      have hw'nn : 0 ≤ w' := packedBound_nonneg (hbd w' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      have hfalse : decide (nextTop < 0) = false := decide_eq_false (by dsimp [nextTop]; omega)
      rw [hfalse] at hStep
      have hrec := fn75_r2_inner tx idx cfg fnOut hcfg htbl cs ctrl hact rest r M (w' :: tl') (u :: altAcc) rAlt
        hrC hM (by simp only [List.length_cons] at hEven ⊢; omega) (by simp) (fun w hw => hbd w (List.Mem.tail _ (List.Mem.tail _ hw)))
      simp only [m64FoldPairsRev, List.length_cons] at hrec ⊢
      have hcost : 45 + 1 + 46 * ((tl'.length + 1) / 2) = 46 * ((tl'.length + 1 + 1 + 1) / 2) := by
        have : (tl'.length + 1 + 1 + 1) / 2 = (tl'.length + 1) / 2 + 1 := by omega
        rw [this]; omega
      exact rt_cast_cost hcost (runsTo_trans (runsTo_trans hStep
        (runsTo_until_continue _ 71 (.loop 60 false :: ctrl) (encodeBool false) _ rfl hact1
          (by change 90 < m2v2FnOps_75.size; rw [fn75_size]; decide) (fn75_op_of_get (i := 90) (by decide) rfl) rfl rfl (by decide))) hrec)
termination_by revWs.length

private theorem fn75_r2_outer (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (rest altOut : List ByteArray)
    (k : Nat) (remAlpha : ByteArray) (ws : List Int) (M : Nat)
    (hk1 : 1 ≤ k) (hremSz : remAlpha.size = 24 * k) (hremMax : remAlpha.size ≤ 10000)
    (hremC : ∀ i < k, (decodeEF3_24 (remAlpha.extract (24 * i) (24 * (i + 1)))).canonical)
    (hwsLen : ws.length = 2 ^ k) (hwsB : ∀ w ∈ ws, PackedBound M w)
    (hM : M + 3 * k * PNat * PNat ≤ 128 * 256 ^ 16) :
    RunsTo (93 * k + 51 * (2 ^ k - 1))
      { ops := m2v2FnOps_75, ip := 61, codeSep := cs,
        stack := ws.reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
        altStack := remAlpha :: altOut, controlStack := .loop 60 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_75, ip := 106, codeSep := cs,
        stack := (evalMleRounds (decodeEF3List remAlpha k) ws).reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
        altStack := ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk61 : fnLookup fnOut (ByteArray.mk #[0x16]) = some m2v2FnBody_61 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_61
  have hlk53 : fnLookup fnOut (encodeScriptNum 7) = some m2v2FnBody_53 :=
    m2v2_lk_small htbl 7 0x07 m2v2FnBody_53
      (encodeScriptNum_of_pos_bytes 7 [0x07] (ByteArray.mk #[0x07]) (by decide) (by decide) rfl (by omega) rfl)
      m2v2FnLookup_53
  have hact1 : executionIsActive (.loop 60 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction k generalizing remAlpha ws M with
  | zero => omega
  | succ m ih =>
    let rCur24 := remAlpha.extract 0 24
    let rRem := remAlpha.extract 24 remAlpha.size
    let rCur := decodeEF3_24 rCur24
    have hrCurSz : rCur24.size = 24 := by rw [ba_size_extract remAlpha 0 24 (by decide)]; omega
    have hrRemSz : rRem.size = 24 * m := by rw [ba_size_extract remAlpha 24 remAlpha.size (by omega)]; omega
    have hrCurC : rCur.canonical := hremC 0 (by omega)
    have hO1 : RunsTo 78
        { ops := m2v2FnOps_75, ip := 61, codeSep := cs,
          stack := ws.reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
          altStack := remAlpha :: altOut, controlStack := .loop 60 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_75, ip := 72, codeSep := cs,
          stack := encodeScriptNum (colsk rCur).2.2 :: encodeScriptNum (colsk rCur).2.1 :: encodeScriptNum (colsk rCur).1 ::
                   (ws.reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := ByteArray.mk #[0x81] :: rRem :: altOut,
          controlStack := .loop 71 false :: .loop 60 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+((1+24)+(1+((1+43)+1))))))))) = 78)
      apply rt_fromAlt hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (by decide) (by decide)
      rw [← m64_enc_24]
      apply rt_split hcfg hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (fitsNum_small 24 (by decide)) (by omega)
      apply rt_toAlt hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_op1Negate hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_toAlt hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn61_UNP_EF hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hlk61 decode_m2v2FnBody_61
        ⟨hcfg, rfl, rfl, rfl, rCur24, _, hrCurSz, hrCurC, rfl, rfl⟩
      apply rt_smallInt 7 hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_invoke cert_m2v2_fn53_COLSK hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hlk53 decode_m2v2FnBody_53
        ⟨hcfg, rfl, rfl, rfl, rCur, _, hrCurC, rfl, rfl⟩
      exact runsTo_begin _ rfl hact1 (by change 71 < m2v2FnOps_75.size; rw [fn75_size]; decide) (fn75_op_of_get (i := 71) (by decide) rfl)
    have hstepMul : 3 * (m + 1) * PNat * PNat = 3 * PNat * PNat + 3 * m * PNat * PNat := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.add_comm]
    have hM1 : M + 3 * PNat * PNat ≤ 128 * 256 ^ 16 := by rw [hstepMul] at hM; omega
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hwsEven : ws.length % 2 = 0 := by rw [hwsLen, hpow]; omega
    have hrevNe : ws.reverse ≠ [] := by
      intro h; have := congrArg List.length h; rw [List.length_reverse, hwsLen, hpow, List.length_nil] at this
      have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide); omega
    have hO2 := fn75_r2_inner tx idx cfg fnOut hcfg htbl cs ctrl hact rest rCur M ws.reverse [] (rRem :: altOut)
      hrCurC hM1 (by rw [List.length_reverse]; exact hwsEven) hrevNe (fun w hw => hwsB w (List.mem_reverse.mp hw))
    have hrevFold : m64FoldPairsRev rCur ws.reverse [] = mleFoldPairs rCur ws := by
      simpa using m64FoldPairsRev_reverse rCur ws [] hwsEven
    rw [hrevFold, List.length_reverse, hwsLen, hpow, Nat.mul_div_cancel_left _ (by decide)] at hO2
    let ws' := mleFoldPairs rCur ws
    have ⟨hws'Len, hws'B, _⟩ := m64_mleFoldPairs_props rCur M ws hrCurC hwsEven hwsB hM1
    have hws'LenEq : ws'.length = 2 ^ m := by rw [hws'Len, hwsLen, hpow, Nat.mul_div_cancel_left _ (by decide)]
    have hO3a : RunsTo 3
        { ops := m2v2FnOps_75, ip := 91, codeSep := cs,
          stack := encodeScriptNum (colsk rCur).2.2 :: encodeScriptNum (colsk rCur).2.1 :: encodeScriptNum (colsk rCur).1 ::
                   ByteArray.mk #[0x81] :: rest,
          altStack := ws'.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rRem :: altOut,
          controlStack := .loop 60 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_75, ip := 94, codeSep := cs,
          stack := ByteArray.mk #[0x81] :: rest,
          altStack := ws'.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rRem :: altOut,
          controlStack := .loop 93 false :: .loop 60 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (rfl : 1+(1+1) = 3)
      apply rt_2drop hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_drop hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      exact runsTo_begin _ rfl hact1 (by change 93 < m2v2FnOps_75.size; rw [fn75_size]; decide) (fn75_op_of_get (i := 93) (by decide) rfl)
    have hO3b := fn75_drain_loop tx idx cfg fnOut hcfg cs (.loop 60 false :: ctrl) hact1 93 (Or.inr rfl)
      (rRem :: altOut) ws' (ByteArray.mk #[0x81] :: rest)
      (fun u hu => ⟨packedBound_nonneg (hws'B u hu), packedBound_fitsNum hM1 (hws'B u hu)⟩)
    rw [hws'LenEq] at hO3b
    have hO3c : RunsTo 6
        { ops := m2v2FnOps_75, ip := 99, codeSep := cs,
          stack := ByteArray.mk #[0x81] :: (ws'.reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := rRem :: altOut, controlStack := .loop 60 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_75, ip := 105, codeSep := cs,
          stack := encodeBool (rRem.size == 0) :: (ws'.reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := rRem :: altOut, controlStack := .loop 60 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+0))))) = 6)
      apply rt_drop hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_fromAlt hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_size hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_not hcfg hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) (fitsNum_small rRem.size (by omega))
      rw [m64_notBool]
      apply rt_swap hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      apply rt_toAlt hact1 (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
      exact runsTo_refl _
    have hO3 := runsTo_trans (runsTo_trans hO3a hO3b) hO3c
    have hcons : decodeEF3List remAlpha (m + 1) = rCur :: decodeEF3List rRem m := by
      have h := m64_decodeEF3List_cons remAlpha m (by omega)
      rw [show 24 * (m + 1) = remAlpha.size by omega] at h
      exact h
    rw [hcons]; simp only [evalMleRounds]
    cases m with
    | zero =>
      have hrEmpty : rRem = ByteArray.empty := m64_ba_empty hrRemSz
      have hbeq : (rRem.size == 0) = true := by rw [hrRemSz]; rfl
      have htot := runsTo_trans (runsTo_trans hO1 hO2) hO3
      rw [hbeq, hrEmpty] at htot
      refine rt_cast_cost (rfl : 78 + 46 * 2 ^ 0 + (3 + 5 * (2 ^ 0 + 1) + 6) + 1 = 93 * 1 + 51 * (2 ^ 1 - 1)) (runsTo_trans htot ?_)
      exact runsTo_until_exit _ 60 ctrl (encodeBool true) _ rfl hact
        (by change 105 < m2v2FnOps_75.size; rw [fn75_size]; decide) (fn75_op_of_get (i := 105) (by decide) rfl) rfl rfl (by decide)
    | succ m' =>
      have hbeq : (rRem.size == 0) = false := by rw [hrRemSz]; simp [BEq.beq]; omega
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
      refine rt_cast_cost (c1 := 78 + 46 * 2 ^ (m' + 1) + (3 + 5 * (2 ^ (m' + 1) + 1) + 6) + 1 +
            (93 * (m' + 1) + 51 * (2 ^ (m' + 1) - 1)))
        (by rw [hpow2]; omega)
        (runsTo_trans (runsTo_trans htot ?_) hrec)
      exact runsTo_until_continue _ 60 ctrl (encodeBool false) _ rfl hact
        (by change 105 < m2v2FnOps_75.size; rw [fn75_size]; decide) (fn75_op_of_get (i := 105) (by decide) rfl) rfl rfl (by decide)

private theorem fn75_epilogue (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (finalVal : Int) (rest altOut : List ByteArray)
    (hbd : PackedBound (128 * 256 ^ 16) finalVal) :
    let res := unpack17 finalVal
    RunsTo 24
      { ops := m2v2FnOps_75, ip := 106, codeSep := cs,
        stack := encodeScriptNum finalVal :: ByteArray.mk #[0x81] :: rest,
        altStack := ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_75, ip := m2v2FnOps_75.size, codeSep := cs,
        stack := encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk52 : fnLookup fnOut (encodeScriptNum 6) = some m2v2FnBody_52 :=
    m2v2_lk_small htbl 6 0x06 m2v2FnBody_52
      (encodeScriptNum_of_pos_bytes 6 [0x06] (ByteArray.mk #[0x06]) (by decide) (by decide) rfl (by omega) rfl)
      m2v2FnLookup_52
  rcases hbd with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hunp := unpack17_of_packed (by omega : x0 < 256 ^ 17) (by omega : x1 < 256 ^ 17) (by omega : x2 < 256 ^ 17)
  rw [fn75_size]
  apply rt_cast_cost (rfl : 1+(1+(1+(1+((1+19)+0)))) = 24)
  apply rt_fromAlt hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
  apply rt_drop hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
  apply rt_nip hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
  apply rt_smallInt 6 hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl)
  apply rt_invoke cert_m2v2_fn52_UNPK_SK hact (by rw [fn75_size]; decide) (fn75_op_of_get (by decide) rfl) hlk52 decode_m2v2FnBody_52
    ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, rest, hx0, hx1, hx2, rfl, rfl⟩
  rw [hunp]
  exact runsTo_refl _

/-! ## Section 3: Certified `m2v2FnOps_75` (`EVAL_MLE_64`) -/

/-- **Certified `m2v2FnOps_75` (`id = 0x22`, `EVAL_MLE_64`, 121 B, 111 ops):**
    evaluates a `2^k`-coefficient (`3 ≤ k ≤ 8`, including `k = 6` / `64` coefficients = `1,536 B`)
    multilinear polynomial `aFinal` at `k` canonical `EF3` challenges `alphaBuf` (`24*k B`),
    checking canonical `< P` bounds on all `3 * 2^k` input coordinates via `UNP_EF` (`fn61`) and
    `UNP_EF_PK17` (`fn50`) and matching the pure algebraic `evalMleEF3` specification! -/
theorem cert_m2v2_fn75_EVAL_MLE_64 :
    FnSpec m2v2FnOps_75 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (aFinal alphaBuf : ByteArray) (res : EF3) (rest : List ByteArray),
        3 ≤ k ∧ k ≤ 8 ∧
        aFinal.size = 24 * 2 ^ k ∧ alphaBuf.size = 24 * k ∧
        (∀ i < 2 ^ k, (decodeEF3_24 (aFinal.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < k, (decodeEF3_24 (alphaBuf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        evalMleEF3 (decodeEF3List alphaBuf k) (decodeEF3List aFinal (2 ^ k)) = [res] ∧
        cost = 63 + 93 * (k - 1) + 565 * 2 ^ (k - 3) ∧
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
  have hPre := fn75_prefix tx idx cfg fnOut hcfg htbl cs ctrl hact alphaBuf aFinal rest altOut (by omega) hr0C
  have hR0 := fn75_r0_outer tx idx cfg fnOut hcfg htbl cs ctrl hact r0 hr0C (2 ^ (k - 3)) aFinal rest
    (ByteArray.mk #[0x81] :: alphaRem :: altOut) (Nat.one_le_pow _ _ (by decide))
    (by rw [haSz, h2pow3]; omega) haMax (by rw [← h2pow3]; exact haCan)
  let vs0 := evalMleFromPairs0 r0 (decodeEF3List aFinal (2 ^ k))
  have hvs0Eq : evalMleFromPairs0 r0 (decodeEF3List aFinal (8 * 2 ^ (k - 3))) = vs0 := by
    dsimp [vs0]; rw [h2pow3]
  rw [hvs0Eq] at hR0
  have haListCan : ∀ f ∈ decodeEF3List aFinal (2 ^ k), f.canonical := by
    have hgen : ∀ n ≤ 2 ^ k, ∀ f ∈ decodeEF3List aFinal n, f.canonical := by
      intro n hn; induction n with
      | zero => intro f hf; cases hf
      | succ m ih =>
        intro f hf; simp only [decodeEF3List, List.mem_append, List.mem_singleton] at hf
        rcases hf with hf' | rfl
        · exact ih (by omega) f hf'
        · exact haCan m (by omega)
    exact hgen (2 ^ k) (Nat.le_refl _)
  have ⟨hvs0Len, hvs0B, hvs0Map⟩ := m64_evalMleFromPairs0_props r0 (decodeEF3List aFinal (2 ^ k)) hr0C
    (by rw [m64_decodeEF3List_len, h2pow1]; omega) haListCan
  have hvs0LenEq : vs0.length = 2 ^ (k - 1) := by
    rw [hvs0Len, m64_decodeEF3List_len, h2pow1, Nat.mul_div_cancel_left _ (by decide)]
  have hM0Fits : PNat + 3 * PNat * PNat ≤ 128 * 256 ^ 16 := by decide
  have hMid := fn75_mid_drain tx idx cfg fnOut hcfg cs ctrl hact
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
  have hR2 := fn75_r2_outer tx idx cfg fnOut hcfg htbl cs ctrl hact rest altOut
    (k - 1) alphaRem vs0 (PNat + 3 * PNat * PNat) (by omega) halRemSz (by omega) halRemC hvs0LenEq hvs0B hMkBound
  have halListCan : ∀ r ∈ decodeEF3List alphaRem (k - 1), r.canonical := by
    have hgen : ∀ n ≤ k - 1, ∀ r ∈ decodeEF3List alphaRem n, r.canonical := by
      intro n hn; induction n with
      | zero => intro r hr; cases hr
      | succ m ih =>
        intro r hr; simp only [decodeEF3List, List.mem_append, List.mem_singleton] at hr
        rcases hr with hr' | rfl
        · exact ih (by omega) r hr'
        · exact halRemC m (by omega)
    exact hgen (k - 1) (Nat.le_refl _)
  have ⟨hfinLen, hfinB, hfinMap⟩ := m64_evalMleRounds_props (decodeEF3List alphaRem (k - 1)) (PNat + 3 * PNat * PNat) vs0
    halListCan (by rw [m64_decodeEF3List_len]; exact hvs0LenEq) hvs0B
    (by rw [m64_decodeEF3List_len]; exact hMkBound)
  rcases List.length_eq_one_iff.mp hfinLen with ⟨finalVal, hfinEq⟩
  have hfinalBd : PackedBound (128 * 256 ^ 16) finalVal := by
    have h := hfinB finalVal (by rw [hfinEq]; exact List.Mem.head _)
    rw [m64_decodeEF3List_len] at h
    exact packedBound_mono hMkBound h
  have hresVal : unpack17 finalVal = res := by
    have halCons : decodeEF3List alphaBuf k = r0 :: decodeEF3List alphaRem (k - 1) := by
      have h := m64_decodeEF3List_cons alphaBuf (k - 1) (by omega)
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
  have hEpi := fn75_epilogue tx idx cfg fnOut hcfg htbl cs ctrl hact finalVal rest altOut hfinalBd
  dsimp only at hEpi; rw [hresVal] at hEpi
  have hAll := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPre hR0) hMid) hR2) hEpi
  have hcostEq : 79 + 341 * 2 ^ (k - 3) + (6 + 5 * (vs0.length + 1)) + (93 * (k - 1) + 51 * (2 ^ (k - 1) - 1)) + 24 =
      63 + 93 * (k - 1) + 565 * 2 ^ (k - 3) := by
    rw [hvs0LenEq, h2pow13]
    have hge : 1 ≤ 2 ^ (k - 3) := Nat.one_le_pow _ _ (by decide)
    omega
  exact rt_cast_cost hcostEq hAll

end CashVM.WhirM2Blake3V2Cert
