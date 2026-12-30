import CashVM.WhirM2Blake3V2CertW0

/-!
# CashVM.WhirM2Blake3V2CertBlob3Part1

100% separate-specification CashVM certification of the **10 foundational functions**
(all 5 algebraic primitives + all 5 loops) of **`blob3.hex`** (`1,096 B`, Libra §4.3 ZK-GKR4):

1. `cert_m2v2_b3Fn0_FMA_PICK` (`id = 0x0b`, 6 ops, cost `40`): fused multiply-add with `OP_PICK`
2. `cert_m2v2_b3Fn10_COMBINE_2FRAC` (`id = 0x0e`, 18 ops, cost `96`): 2-way rational fraction combine
3. `cert_m2v2_b3Fn11_COMBINE_4FRAC` (`id = 0x3b`, 26 ops, cost `314`): 4-way fraction combine (`m2v2Combine4Frac`, preserving inputs)
4. `cert_m2v2_b3Fn12_LERP` (`id = 0x0a`, 15 ops, cost `50`): linear interpolation `(1-t)*a + t*b`
5. `cert_m2v2_b3Fn14_DOT4_PQ` (`id = 0x0f`, 48 ops, cost `348`): bilinear 2×2 evaluation on 4 `(p, q)` pairs (`m2v2Dot4`)
6. `cert_m2v2_b3Fn13_UNPACK_24_LIST` (`id = 0x3c`, 11 ops, 1 loop): unpacks `24*n B` into `n` `pack17` `EF3` elements
7. `cert_m2v2_b3Fn15_EQ_51_PROD` (`id = 0x42`, 37 ops, 1 loop): evaluates `m2v2EvalEqList` over two `51*n B` packed buffers
8. `cert_m2v2_b3Fn16_PACK51_TO_PACK24` (`id = 0x0c`, 15 ops, 1 loop): converts `51*n B` `pack17` buffer to `24*n B` canonical EF3 bytes
9. `cert_m2v2_b3Fn17_SC_DEG9_ROUND` (`id = 0x3d`, 96 ops, 1 loop): degree-9 GKR4 sumcheck round 0
10. `cert_m2v2_b3Fn18_SC_DEG5_ROUNDS` (`id = 0x41`, 133 ops, 1 loop): `m`-round degree-5 GKR4 sumcheck loop

**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO `SlExec`**, **ZERO oracle placeholders**.
-/

namespace CashVM.WhirM2Blake3V2Cert

set_option maxRecDepth 4000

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

/-! ## Section 1: Blob3 Table Lookup Helpers & Pure Spec Definitions -/

private theorem m2v2_fnLookup_append_none {l1 l2 : List (ByteArray × ByteArray)} {k : ByteArray}
    (h1 : fnLookup l1 k = none) : fnLookup (l1 ++ l2) k = fnLookup l2 k := by
  induction l1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k1, v1⟩
    simp only [fnLookup] at h1
    cases hk : (k1 == k)
    · rw [hk] at h1; simp only [List.cons_append, fnLookup, hk]; exact ih h1
    · rw [hk] at h1; simp at h1

private theorem m2v2_fnLookup_none_of_keys {tbl : List (ByteArray × ByteArray)} {k : ByteArray}
    (h : (tbl.map Prod.fst).all (fun x => !(x == k)) = true) : fnLookup tbl k = none := by
  induction tbl with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k1, v1⟩
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [fnLookup, h.1]; exact ih h.2

theorem m2v2B3FnLookup_of_hasBlob3Table {tbl : List (ByteArray × ByteArray)}
    (htbl : HasWhirM2V2Blob3Table tbl) {k v : ByteArray}
    (h : fnLookup whirM2V2_blob3_fnTable k = some v) :
    fnLookup tbl k = some v := by
  obtain ⟨tail, rfl⟩ := htbl
  rw [List.append_assoc]
  exact fnLookup_append_some h

theorem m2v2FnLookup_of_hasBlob3Table {tbl : List (ByteArray × ByteArray)}
    (htbl : HasWhirM2V2Blob3Table tbl) {k v : ByteArray}
    (hnotB3 : (whirM2V2_blob3_fnTable.map Prod.fst).all (fun x => !(x == k)) = true)
    (hne63 : (ByteArray.mk #[0x63] == k) = false)
    (h : fnLookup whirM2V2_fnTable k = some v) :
    fnLookup tbl k = some v := by
  obtain ⟨tail, rfl⟩ := htbl
  rw [List.append_assoc, m2v2_fnLookup_append_none (m2v2_fnLookup_none_of_keys hnotB3)]
  show (if (ByteArray.mk #[0x63] == k) then some whirM2V2_blob3 else fnLookup (whirM2V2_fnTable ++ tail) k) = some v
  rw [hne63]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact fnLookup_append_some h

/-- Pure 51-byte little-endian `pack17` serialization of an `EF3` list (matching `OP_NUM2BIN 51`). -/
def m2v2Pack51EF3 (e : EF3) : ByteArray :=
  (padScriptNum (encodeScriptNum (pack17 e)) 51).getD ByteArray.empty

def m2v2Pack51EF3List : List EF3 → ByteArray
  | [] => ByteArray.empty
  | e :: es => m2v2Pack51EF3 e ++ m2v2Pack51EF3List es

/-- Pure `24*n`-byte serialization of an `EF3` list (`encodeEF3_24` concatenated in order). -/
def m2v2Encode24List : List EF3 → ByteArray
  | [] => ByteArray.empty
  | e :: es => encodeEF3_24 e ++ m2v2Encode24List es

/-- Pure 2-way rational fraction combine: `(p0/q0) + (p1/q1) = (p0*q1 + p1*q0) / (q0*q1)`. -/
def m2v2Combine2Frac (p0 q0 p1 q1 : EF3) : EF3 × EF3 :=
  (EF3.add (EF3.mul p0 q1) (EF3.mul p1 q0), EF3.mul q0 q1)

/-- Pure linear interpolation `(1 - t) * a + t * b = a + t * (b - a)`. -/
def m2v2LerpEF3 (a b t : EF3) : EF3 :=
  EF3.add a (EF3.mul t (EF3.sub b a))

/-- Pure degree-9 GKR4 sumcheck round 0 evaluation (exact polynomial evaluation at `r`). -/
def m2v2Gkr4Deg9Eval (claim : EF3) (cs : List EF3) (r : EF3) : EF3 :=
  let c0 := cs.getD 0 EF3.zero
  let restC := cs.drop 1
  let sOther := restC.foldr EF3.add EF3.zero
  let c1 := EF3.sub claim (EF3.add sOther (EF3.add c0 c0))
  let tailH := restC.foldr (fun c acc => EF3.add c (EF3.mul r acc)) EF3.zero
  EF3.add c0 (EF3.mul r (EF3.add c1 (EF3.mul r tailH)))

/-- Pure degree-5 GKR4 sumcheck round evaluation (5 coefficients `c0, c2, c3, c4, c5`). -/
def m2v2Gkr4Deg5Eval (claim c0 c2 c3 c4 c5 r : EF3) : EF3 :=
  let sumAll := EF3.add (EF3.add (EF3.add (EF3.add c4 c5) c3) c2) (EF3.add c0 c0)
  let c1 := EF3.sub claim sumAll
  EF3.add c0 (EF3.mul r (EF3.add c1 (EF3.mul r (EF3.add c2 (EF3.mul r (EF3.add c3 (EF3.mul r (EF3.add c4 (EF3.mul r c5)))))))))

/-- Pure `m`-round degree-5 GKR4 sumcheck specification (stream of `(poly120, sqzK)`). -/
def m2v2Gkr4Deg5RoundsSpec (st : ByteArray) (claim : EF3) :
    List (ByteArray × Nat) → ByteArray × EF3 × List EF3 × Nat
  | [] => (st, claim, [], 0)
  | (poly, k) :: rest =>
    let stObs := Sha256.sha256 (st ++ ByteArray.mk #[0x00] ++ poly)
    let (st1, r) := sqzEfIter k stObs
    let c0 := decodeEF3_24 (poly.extract 0 24)
    let c2 := decodeEF3_24 (poly.extract 24 48)
    let c3 := decodeEF3_24 (poly.extract 48 72)
    let c4 := decodeEF3_24 (poly.extract 72 96)
    let c5 := decodeEF3_24 (poly.extract 96 120)
    let claim1 := m2v2Gkr4Deg5Eval claim c0 c2 c3 c4 c5 r
    let (stF, clF, rs, cRest) := m2v2Gkr4Deg5RoundsSpec st1 claim1 rest
    (stF, clF, r :: rs, (499 + 47 * (k + 1)) + cRest)

def m2v2Gkr4Deg5Polys : List (ByteArray × Nat) → ByteArray
  | [] => ByteArray.empty
  | (p, _) :: rest => p ++ m2v2Gkr4Deg5Polys rest

def m2v2Gkr4Deg5Valid (st : ByteArray) : List (ByteArray × Nat) → Prop
  | [] => True
  | (poly, k) :: rest =>
    poly.size = 120 ∧
    (∀ j < 5, (decodeEF3_24 (poly.extract (24 * j) (24 * (j + 1)))).canonical) ∧
    let stObs := Sha256.sha256 (st ++ ByteArray.mk #[0x00] ++ poly)
    SqzAcceptsAt k stObs ∧
    m2v2Gkr4Deg5Valid (sqzEfIter k stObs).1 rest

/-! ## Section 2: Algebraic & Packing Lemmas for Blob3 -/

theorem b3_ba_empty_append (a : ByteArray) : ByteArray.empty ++ a = a := by
  apply ba_ext; rw [ba_data_append]; change #[] ++ a.data = a.data; simp

theorem b3_ba_append_empty (a : ByteArray) : a ++ ByteArray.empty = a := by
  apply ba_ext; rw [ba_data_append]; change a.data ++ #[] = a.data; simp

theorem b3_ba_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ba_ext; simp [ba_data_append, Array.append_assoc]

private theorem b3_ef3_mul_scale_right (a b : EF3) (k : Int) :
    EF3.mul a (EF3.scale b k) = EF3.scale (EF3.mul a b) k := by
  unfold EF3.mul EF3.scale fMul; simp only [EF3.mk.injEq]
  have h1 : ∀ u v : Int, (u * (v % P)) % P = (u * v) % P := fun u v => by rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have h7 : ∀ u v : Int, (7 * (u * (v % P))) % P = (7 * (u * v)) % P := fun u v => by
    rw [Int.mul_emod 7 (u * (v % P)), h1 u v, ← Int.mul_emod 7 (u * v)]
  have hL : ∀ u v : Int, ((u % P) * v) % P = (u * v) % P := fun u v => by rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have hS2 : ∀ x y x' y' : Int, x % P = x' % P → y % P = y' % P → (x + y) % P = (x' + y') % P := fun x y x' y' hx hy => by
    rw [Int.add_emod x, hx, hy, ← Int.add_emod]
  have hS3 : ∀ x y z x' y' z' : Int, x % P = x' % P → y % P = y' % P → z % P = z' % P →
      (x + y + z) % P = (x' + y' + z') % P := fun x y z x' y' z' hx hy hz =>
    hS2 (x + y) z (x' + y') z' (hS2 x y x' y' hx hy) hz
  have h7S2 : ∀ x y x' y' : Int, x % P = x' % P → y % P = y' % P → (7 * (x + y)) % P = (7 * (x' + y')) % P :=
    fun x y x' y' hx hy => by rw [Int.mul_emod 7 (x + y), hS2 x y x' y' hx hy, ← Int.mul_emod]
  refine ⟨?_, ?_, ?_⟩
  · rw [hL]
    refine Eq.trans (hS2 _ _ _ _ (h1 _ _) (h7S2 _ _ _ _ (h1 _ _) (h1 _ _))) ?_
    apply congrArg (· % P); simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  · rw [hL]
    refine Eq.trans (hS3 _ _ _ _ _ _ (h1 _ _) (h1 _ _) (h7 _ _)) ?_
    apply congrArg (· % P); simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  · rw [hL]
    refine Eq.trans (hS3 _ _ _ _ _ _ (h1 _ _) (h1 _ _) (h1 _ _)) ?_
    apply congrArg (· % P); simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]

theorem b3_sqzEfIter_size (k : Nat) (st : ByteArray) : (sqzEfIter k st).1.size = 32 := by
  induction k generalizing st with
  | zero => exact sha256_size _
  | succ m ih => exact ih _

theorem b3_ef3_one_mul {x : EF3} (hx : x.canonical) : EF3.mul EF3.one x = x := by
  unfold EF3.mul EF3.one; simp only [Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_zero]
  cases x with | mk c0 c1 c2 =>
  simp only [EF3.mk.injEq]
  exact ⟨Int.emod_eq_of_lt hx.1.1 hx.1.2, Int.emod_eq_of_lt hx.2.1.1 hx.2.1.2, Int.emod_eq_of_lt hx.2.2.1 hx.2.2.2⟩

private theorem b3_pack17_eq_nat (e : EF3) (he : e.canonical) :
    pack17 e = Int.ofNat (e.c0.toNat + 256 ^ 17 * (e.c1.toNat + 256 ^ 17 * e.c2.toNat)) := by
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  unfold pack17; rw [hB1, hB2]
  have c0 := Int.toNat_of_nonneg he.1.1
  have c1 := Int.toNat_of_nonneg he.2.1.1
  have c2 := Int.toNat_of_nonneg he.2.2.1
  conv => lhs; rw [← c0, ← c1, ← c2]
  simpa only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] using
    congrArg Int.ofNat (show e.c0.toNat + e.c1.toNat * 256 ^ 17 + e.c2.toNat * (256 ^ 17 * 256 ^ 17) =
      e.c0.toNat + 256 ^ 17 * (e.c1.toNat + 256 ^ 17 * e.c2.toNat) by
      simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc])

private theorem b3_packedBound_natAbs_lt {M : Nat} {v : Int} (hM : M ≤ 128 * 256 ^ 16) (hv : PackedBound M v) :
    v.natAbs < 128 * 256 ^ 50 := by
  rcases hv with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  dsimp only [Int.natAbs]
  have h1 : 128 * 256 ^ 16 ≤ 256 ^ 17 := by decide
  have h2 : a1 + 256 ^ 17 * a2 + 1 ≤ 256 ^ 17 * (128 * 256 ^ 16) := by
    have hm := Nat.mul_le_mul_left (256 ^ 17) (show a2 + 1 ≤ 128 * 256 ^ 16 by omega)
    rw [Nat.mul_add, Nat.mul_one] at hm; omega
  have h3 : a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2) < 256 ^ 17 * (256 ^ 17 * (128 * 256 ^ 16)) := by
    have hm := Nat.mul_le_mul_left (256 ^ 17) h2
    rw [Nat.mul_add, Nat.mul_one] at hm; omega
  have h4 : 256 ^ 17 * (256 ^ 17 * (128 * 256 ^ 16)) = 128 * 256 ^ 50 := by decide
  omega

theorem b3_mulUnredPk_props (wa wb : Int) (ma mb : Nat)
    (hmab : ma * mb ≤ 8) (hma : ma ≤ 8) (hmb : mb ≤ 8)
    (hwa : PackedBound (ma * PNat) wa) (hwb : PackedBound (mb * PNat) wb) :
    PackedBound (15 * (ma * mb) * PNat ^ 2) (m2v2MulUnredPk wa wb) ∧
    unpack17 (m2v2MulUnredPk wa wb) = EF3.mul (unpack17 wa) (unpack17 wb) := by
  rcases hwa with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  rcases hwb with ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  have h8P : 8 * PNat < 256 ^ 17 := by unfold PNat; decide
  have hmaP : ma * PNat ≤ 8 * PNat := Nat.mul_le_mul_right PNat hma
  have hmbP : mb * PNat ≤ 8 * PNat := Nat.mul_le_mul_right PNat hmb
  have ⟨la0, la1, la2⟩ := m2v2_extract_limbs (x0 := a0) (x1 := a1) (x2 := a2) (by omega) (by omega)
  have ⟨lb0, lb1, lb2⟩ := m2v2_extract_limbs (x0 := b0) (x1 := b1) (x2 := b2) (by omega) (by omega)
  have hmulEq : m2v2MulUnredPk (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)))
      (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) = Int.ofNat (m2v2MuleUnredNat a0 a1 a2 b0 b1 b2) := by
    unfold m2v2MulUnredPk; dsimp only; rw [la0, la1, la2, lb0, lb1, lb2]
  have ⟨_, _, hr0, hr1, hr2, _, _, hc0, hc1, hc2⟩ :=
    m2v2_mule_gen_alg ma mb a0 a1 a2 b0 b1 b2 hmab ha0 ha1 ha2 hb0 hb1 hb2
  have h120lt : 120 * PNat ^ 2 < 256 ^ 17 := by unfold PNat; decide
  have h15le : 15 * (ma * mb) * PNat ^ 2 ≤ 120 * PNat ^ 2 := Nat.mul_le_mul_right (PNat ^ 2) (by omega)
  rw [hmulEq]; unfold m2v2MuleUnredNat
  refine ⟨⟨_, _, _, hr0, hr1, hr2, rfl⟩, ?_⟩
  rw [unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  cases h : EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
                     ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩ with
  | mk u0 u1 u2 =>
    rw [h] at hc0 hc1 hc2; simp only [EF3.mk.injEq]; exact ⟨hc0, hc1, hc2⟩

theorem b3_pack17_fits51 (e : EF3) (he : e.canonical) :
    (encodeScriptNum (pack17 e)).size ≤ 51 ∧
    padScriptNum (encodeScriptNum (pack17 e)) 51 = some (m2v2Pack51EF3 e) ∧
    (m2v2Pack51EF3 e).size = 51 ∧
    decodeScriptNum (m2v2Pack51EF3 e) = pack17 e := by
  have hpb : PackedBound (8 * PNat) (pack17 e) :=
    sc_packedBound_mono (by unfold PNat; omega) (pack17_packedBound e he)
  have hpad : padScriptNum (encodeScriptNum (pack17 e)) 51 = some (m2v2Pack51 (pack17 e)) :=
    m2v2Pack51_padScriptNum hpb
  have hEq : m2v2Pack51EF3 e = m2v2Pack51 (pack17 e) := by
    unfold m2v2Pack51EF3; rw [hpad]; rfl
  have hsz51 : (m2v2Pack51 (pack17 e)).size = 51 := by
    unfold m2v2Pack51; change (encodeNatFixed 51 _).toArray.size = 51; simp [encodeNatFixed_length]
  have hdec := m2v2Pack51_decode hpb
  have hle : (encodeScriptNum (pack17 e)).size ≤ 51 := by
    unfold padScriptNum padScriptNumBytes at hpad
    by_cases hgt : (encodeScriptNum (pack17 e)).data.toList.length > 51
    · simp only [hgt, ↓reduceIte, Option.map_none] at hpad; cases hpad
    · change (encodeScriptNum (pack17 e)).data.toList.length ≤ 51; omega
  rw [hEq]; exact ⟨hle, hpad, hsz51, hdec⟩

theorem m2v2Pack51EF3List_size (es : List EF3) (hC : ∀ e ∈ es, e.canonical) :
    (m2v2Pack51EF3List es).size = 51 * es.length := by
  induction es with
  | nil => rfl
  | cons e tl ih =>
    simp only [m2v2Pack51EF3List, List.length_cons, m2v2_ba_size_append]
    have h1 := (b3_pack17_fits51 e (hC e (by simp))).2.2.1
    have h2 := ih (fun x hx => hC x (by simp [hx]))
    omega

theorem m2v2Pack51EF3List_append (a b : List EF3) :
    m2v2Pack51EF3List (a ++ b) = m2v2Pack51EF3List a ++ m2v2Pack51EF3List b := by
  induction a with
  | nil => simp [m2v2Pack51EF3List, b3_ba_empty_append]
  | cons x xs ih => simp [m2v2Pack51EF3List, ih, b3_ba_append_assoc]

theorem b3_pack17_fits (e : EF3) (he : e.canonical) : FitsNum (pack17 e) :=
  packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound e he)

theorem b3_enc_51 : ByteArray.mk #[0x33] = encodeScriptNum (Int.ofNat 51) :=
  (encodeScriptNum_of_pos_bytes 51 [0x33] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem b3_enc_120 : ByteArray.mk #[0x78] = encodeScriptNum (Int.ofNat 120) :=
  (encodeScriptNum_of_pos_bytes 120 [0x78] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem b3_p6Bytes_eq :
    ByteArray.mk #[0x06, 0x00, 0x00, 0x00, 0xfa, 0xff, 0xff, 0xff, 0x05,
                   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                   0x06, 0x00, 0x00, 0x00, 0xfa, 0xff, 0xff, 0xff, 0x05,
                   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                   0x06, 0x00, 0x00, 0x00, 0xfa, 0xff, 0xff, 0xff, 0x05] =
    encodeScriptNum (6 * P_PACKED) := by
  have hval : (6 * P_PACKED : Int) = Int.ofNat (6 * P_PACKED.toNat) := by unfold P_PACKED B136 B272 P pGoldilocks; decide
  rw [hval]
  exact (encodeScriptNum_of_pos_bytes (6 * P_PACKED.toNat)
    [0x06, 0x00, 0x00, 0x00, 0xfa, 0xff, 0xff, 0xff, 0x05,
     0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x06, 0x00, 0x00, 0x00, 0xfa, 0xff, 0xff, 0xff, 0x05,
     0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x06, 0x00, 0x00, 0x00, 0xfa, 0xff, 0xff, 0xff, 0x05]
    _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem b3_p10Bytes_eq :
    ByteArray.mk #[0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09,
                   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                   0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09,
                   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                   0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09] =
    encodeScriptNum (10 * P_PACKED) := by
  have hval : (10 * P_PACKED : Int) = Int.ofNat (10 * P_PACKED.toNat) := by unfold P_PACKED B136 B272 P pGoldilocks; decide
  rw [hval]
  exact (encodeScriptNum_of_pos_bytes (10 * P_PACKED.toNat)
    [0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09,
     0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09,
     0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09]
    _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem b3_pack_sub_add_P (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    let d := pack17 b - pack17 a + P_PACKED
    FitsNum (pack17 b - pack17 a) ∧ FitsNum d ∧
    PackedBound (2 * PNat) d ∧ unpack17 d = EF3.sub b a := by
  have hPdef : P = Int.ofNat PNat := by unfold P PNat pGoldilocks; decide
  have hPpk : P_PACKED = Int.ofNat (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) := by
    unfold P_PACKED PNat P pGoldilocks B136 B272; decide
  have ha0 := fpCanon_toNat_lt ha.1; have ha1 := fpCanon_toNat_lt ha.2.1; have ha2 := fpCanon_toNat_lt ha.2.2
  have hb0 := fpCanon_toNat_lt hb.1; have hb1 := fpCanon_toNat_lt hb.2.1; have hb2 := fpCanon_toNat_lt hb.2.2
  let d0 := b.c0.toNat + PNat - a.c0.toNat
  let d1 := b.c1.toNat + PNat - a.c1.toNat
  let d2 := b.c2.toNat + PNat - a.c2.toNat
  have hdEq : pack17 b - pack17 a + P_PACKED = Int.ofNat (d0 + 256 ^ 17 * (d1 + 256 ^ 17 * d2)) := by
    rw [b3_pack17_eq_nat a ha, b3_pack17_eq_nat b hb, hPpk]
    have hnat : ∀ B : Nat,
        (d0 + B * (d1 + B * d2)) + (a.c0.toNat + B * (a.c1.toNat + B * a.c2.toNat)) =
        (b.c0.toNat + B * (b.c1.toNat + B * b.c2.toNat)) + (PNat + B * (PNat + B * PNat)) := fun B => by
      have s0 : d0 + a.c0.toNat = b.c0.toNat + PNat := by dsimp [d0]; omega
      have s1 : d1 + a.c1.toNat = b.c1.toNat + PNat := by dsimp [d1]; omega
      have s2 : d2 + a.c2.toNat = b.c2.toNat + PNat := by dsimp [d2]; omega
      simp only [Nat.mul_add]
      have h1 := congrArg (B * ·) s1; simp only [Nat.mul_add] at h1
      have h2 := congrArg (B * B * ·) s2; simp only [Nat.mul_add, Nat.mul_assoc] at h2
      omega
    have hI := congrArg Int.ofNat (hnat (256 ^ 17))
    simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hI ⊢; omega
  have hPB : PackedBound (2 * PNat) (pack17 b - pack17 a + P_PACKED) :=
    ⟨d0, d1, d2, by dsimp [d0]; omega, by dsimp [d1]; omega, by dsimp [d2]; omega, hdEq⟩
  have hfD : FitsNum (pack17 b - pack17 a + P_PACKED) :=
    packedBound_fitsNum (by unfold PNat; decide) hPB
  have hfSub : FitsNum (pack17 b - pack17 a) := by
    have h1 := b3_packedBound_natAbs_lt (by unfold PNat; decide) (pack17_packedBound b hb)
    have h2 := b3_packedBound_natAbs_lt (by unfold PNat; decide) (pack17_packedBound a ha)
    apply fitsNum_of_natAbs_lt _ 52 (by decide)
    have hlt : 2 * (128 * 256 ^ 50) < 256 ^ 52 := by decide
    have h3 : (pack17 b - pack17 a).natAbs ≤ (pack17 b).natAbs + (pack17 a).natAbs := by
      have := Int.natAbs_add_le (pack17 b) (-(pack17 a)); simpa [Int.sub_eq_add_neg] using this
    omega
  have hUnp : unpack17 (pack17 b - pack17 a + P_PACKED) = EF3.sub b a := by
    have h2P : 2 * PNat < 256 ^ 17 := by unfold PNat; decide
    rw [hdEq, unpack17_of_packed (by dsimp [d0]; omega) (by dsimp [d1]; omega) (by dsimp [d2]; omega)]
    unfold EF3.sub fSub; simp only [EF3.mk.injEq]
    have h0 : Int.ofNat d0 = b.c0 - a.c0 + P := by
      dsimp [d0]; rw [Int.ofNat_sub (by omega), hPdef]
      have ca := Int.toNat_of_nonneg ha.1.1; have cb := Int.toNat_of_nonneg hb.1.1
      simp only [Int.ofNat_eq_natCast, Int.natCast_add] at *; omega
    have h1 : Int.ofNat d1 = b.c1 - a.c1 + P := by
      dsimp [d1]; rw [Int.ofNat_sub (by omega), hPdef]
      have ca := Int.toNat_of_nonneg ha.2.1.1; have cb := Int.toNat_of_nonneg hb.2.1.1
      simp only [Int.ofNat_eq_natCast, Int.natCast_add] at *; omega
    have h2 : Int.ofNat d2 = b.c2 - a.c2 + P := by
      dsimp [d2]; rw [Int.ofNat_sub (by omega), hPdef]
      have ca := Int.toNat_of_nonneg ha.2.2.1; have cb := Int.toNat_of_nonneg hb.2.2.1
      simp only [Int.ofNat_eq_natCast, Int.natCast_add] at *; omega
    rw [h0, h1, h2]; exact ⟨rfl, rfl, rfl⟩
  exact ⟨hfSub, hfD, hPB, hUnp⟩

/-- Algebraic equivalence between bilinear LERP (`b3Fn14`) and `m2v2Dot4 (m2v2EvalEq2 s0 s1)`. -/
theorem m2v2LerpEF3_bilinear_eq_dot4 (x0 x1 x2 x3 s0 s1 : EF3)
    (h0 : x0.canonical) (h1 : x1.canonical) (h2 : x2.canonical) (h3 : x3.canonical) :
    m2v2LerpEF3 (m2v2LerpEF3 x0 x1 s0) (m2v2LerpEF3 x2 x3 s0) s1 =
      m2v2Dot4 (m2v2EvalEq2 s0 s1) [x0, x1, x2, x3] := by
  have hSubScale : ∀ x y : EF3, EF3.sub x y = EF3.add x (EF3.scale y (-1)) := fun x y => by
    unfold EF3.sub EF3.add EF3.scale fSub fAdd fMul; simp only [EF3.mk.injEq]
    have hf : ∀ u v : Int, (u - v + P) % P = (u + v * -1 % P) % P := fun u v => by
      rw [Int.add_emod u (v * -1 % P), Int.emod_emod, ← Int.add_emod]
      have : (u - v + P) % P = (u + v * -1 + 1 * P) % P := by apply congrArg (· % P); omega
      rw [this, Int.add_mul_emod_self_right]
    exact ⟨hf _ _, hf _ _, hf _ _⟩
  have hLerp : ∀ (a b t : EF3), a.canonical → b.canonical →
      m2v2LerpEF3 a b t = EF3.add (EF3.mul (ef3OneMinus t) a) (EF3.mul t b) := by
    intro a b t ha hb
    unfold m2v2LerpEF3 ef3OneMinus
    have hsub : EF3.mul t (EF3.sub b a) = EF3.sub (EF3.mul t b) (EF3.mul t a) := by
      rw [hSubScale b a, m2v2_ef3_mul_add, b3_ef3_mul_scale_right, ← hSubScale]
    have hom : EF3.mul (EF3.sub EF3.one t) a = EF3.sub a (EF3.mul t a) := by
      rw [m2v2_ef3_mul_comm, hSubScale EF3.one t, m2v2_ef3_mul_add, m2v2_ef3_mul_comm a EF3.one,
          b3_ef3_one_mul ha, b3_ef3_mul_scale_right, m2v2_ef3_mul_comm a t, ← hSubScale]
    rw [hsub, hom]
    unfold EF3.add EF3.sub fAdd fSub; simp only [EF3.mk.injEq]
    have h : ∀ u v w : Int, (u + (v - w + P) % P) % P = ((u - w + P) % P + v) % P := fun u v w => by
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, Int.add_emod ((u - w + P) % P), Int.emod_emod, ← Int.add_emod]
      apply congrArg (· % P); omega
    exact ⟨h _ _ _, h _ _ _, h _ _ _⟩
  rw [hLerp _ _ s1 (by unfold m2v2LerpEF3; exact sc_ef3_add_canon _ _) (by unfold m2v2LerpEF3; exact sc_ef3_add_canon _ _),
      hLerp x0 x1 s0 h0 h1, hLerp x2 x3 s0 h2 h3]
  unfold m2v2Dot4 m2v2EvalEq2
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [m2v2_ef3_mul_add, m2v2_ef3_mul_add]
  have h1c : EF3.mul (ef3OneMinus s1) (EF3.mul (ef3OneMinus s0) x0) = EF3.mul (EF3.mul (ef3OneMinus s0) (ef3OneMinus s1)) x0 := by
    rw [← m2v2_ef3_mul_assoc, m2v2_ef3_mul_comm (ef3OneMinus s1) (ef3OneMinus s0)]
  have h2c : EF3.mul (ef3OneMinus s1) (EF3.mul s0 x1) = EF3.mul (EF3.mul s0 (ef3OneMinus s1)) x1 := by
    rw [← m2v2_ef3_mul_assoc, m2v2_ef3_mul_comm (ef3OneMinus s1) s0]
  have h3c : EF3.mul s1 (EF3.mul (ef3OneMinus s0) x2) = EF3.mul (EF3.mul (ef3OneMinus s0) s1) x2 := by
    rw [← m2v2_ef3_mul_assoc, m2v2_ef3_mul_comm s1 (ef3OneMinus s0)]
  have h4c : EF3.mul s1 (EF3.mul s0 x3) = EF3.mul (EF3.mul s0 s1) x3 := by
    rw [← m2v2_ef3_mul_assoc, m2v2_ef3_mul_comm s1 s0]
  rw [h1c, h2c, h3c, h4c, ← m2v2_ef3_add_assoc]

/-- Algebraic equivalence for `m2v2Combine4Frac` via 3 binary combines (`b3Fn11`). -/
theorem m2v2Combine2Frac_tree_eq_combine4 (p0 q0 p1 q1 p2 q2 p3 q3 : EF3) :
    let (p01, q01) := m2v2Combine2Frac p0 q0 p1 q1
    let (p23, q23) := m2v2Combine2Frac p2 q2 p3 q3
    m2v2Combine2Frac p01 q01 p23 q23 = m2v2Combine4Frac [p0, p1, p2, p3] [q0, q1, q2, q3] := by
  unfold m2v2Combine2Frac m2v2Combine4Frac m2v2AddFrac
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]

/-! ## Section 3: 5 Core Algebraic Primitives of `blob3` (`b3Fn0, b3Fn10, b3Fn11, b3Fn12, b3Fn14`) -/

/-- **Certified `m2v2B3FnOps_0` (`id = 0x0b`, `FMA_PICK`, 6 ops, exact cost `40`):**
    Picks element `z = stack[n]` (after popping `n`), computes `pack17 (EF3.add acc (EF3.mul a z))`. -/
theorem cert_m2v2_b3Fn0_FMA_PICK :
    FnSpec m2v2B3FnOps_0 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob3Table fn ∧ cost = 40 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (a acc z : EF3) (rest : List ByteArray),
        FitsNum (Int.ofNat n) ∧ a.canonical ∧ acc.canonical ∧ z.canonical ∧
        (encodeScriptNum (pack17 a) :: encodeScriptNum (pack17 acc) :: rest)[n]? = some (encodeScriptNum (pack17 z)) ∧
        sin = encodeScriptNum (Int.ofNat n) :: encodeScriptNum (pack17 a) :: encodeScriptNum (pack17 acc) :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.add acc (EF3.mul a z))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, hAlt, hFn, n, a, acc, z, rest, hnFit, haC, haccC, hzC, hpick, rfl, rfl⟩
  subst altOut; subst fnOut
  have hlk3 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_49
  have hlk1 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_47
  have ⟨hUnredB, hUnredU'⟩ := b3_mulUnredPk_props (pack17 a) (pack17 z) 1 1 (by decide) (by decide) (by decide)
    (by simpa using pack17_packedBound a haC) (by simpa using pack17_packedBound z hzC)
  have hUnredU : unpack17 (m2v2MulUnredPk (pack17 a) (pack17 z)) = EF3.mul a z := by
    rw [hUnredU', sc_unpack17_pack17 haC, sc_unpack17_pack17 hzC]
  have hSumB : PackedBound (PNat + 15 * (1 * 1) * PNat ^ 2) (pack17 acc + m2v2MulUnredPk (pack17 a) (pack17 z)) :=
    sc_packedBound_add (pack17_packedBound acc haccC) hUnredB
  have hSumLim : PNat + 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have hfAcc := b3_pack17_fits acc haccC
  have hfUnred : FitsNum (m2v2MulUnredPk (pack17 a) (pack17 z)) :=
    packedBound_fitsNum (by unfold PNat; decide) hUnredB
  have hfSum : FitsNum (pack17 acc + m2v2MulUnredPk (pack17 a) (pack17 z)) :=
    packedBound_fitsNum hSumLim hSumB
  have hSumU : unpack17 (pack17 acc + m2v2MulUnredPk (pack17 a) (pack17 z)) = EF3.add acc (EF3.mul a z) := by
    rw [m2v2_unpack17_add (pack17_packedBound acc haccC) hUnredB (by unfold PNat; decide),
        sc_unpack17_pack17 haccC, hUnredU]
  apply rt_cast_cost (by decide : 1+(1+((1+11)+(1+(1+((1+23)+0))))) = 40)
  apply rt_pick hcfg hact (by decide) rfl hnFit hpick
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 a, pack17 z, _, by decide, by decide, by decide,
     by simpa using pack17_packedBound a haC, by simpa using pack17_packedBound z hzC, rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl hfAcc hfUnred hfSum
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, pack17 acc + m2v2MulUnredPk (pack17 a) (pack17 z), rest,
     sc_packedBound_mono hSumLim hSumB, rfl, by rw [hSumU]⟩
  exact runsTo_refl _

/-- **Certified `m2v2B3FnOps_10` (`id = 0x0e`, `COMBINE_2FRAC`, 18 ops, exact cost `97`):**
    Computes `(p0/q0) + (p1/q1) = (p0*q1 + p1*q0, q0*q1)`. -/
theorem cert_m2v2_b3Fn10_COMBINE_2FRAC :
    FnSpec m2v2B3FnOps_10 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob3Table fn ∧ cost = 97 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (p0 q0 p1 q1 : EF3) (rest : List ByteArray),
        p0.canonical ∧ q0.canonical ∧ p1.canonical ∧ q1.canonical ∧
        let (pOut, qOut) := m2v2Combine2Frac p0 q0 p1 q1
        sin = encodeScriptNum (pack17 q1) :: encodeScriptNum (pack17 p1) ::
              encodeScriptNum (pack17 q0) :: encodeScriptNum (pack17 p0) :: rest ∧
        sout = encodeScriptNum (pack17 qOut) :: encodeScriptNum (pack17 pOut) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, hAlt, hFn, p0, q0, p1, q1, rest, hp0, hq0, hp1, hq1, rfl, rfl⟩
  subst altOut; subst fnOut
  have hlk0 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_46
  have hlk3 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_49
  have hlk1 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_47
  have ⟨hB1, hU1'⟩ := b3_mulUnredPk_props (pack17 q1) (pack17 p0) 1 1 (by decide) (by decide) (by decide)
    (by simpa using pack17_packedBound q1 hq1) (by simpa using pack17_packedBound p0 hp0)
  have ⟨hB2, hU2'⟩ := b3_mulUnredPk_props (pack17 q0) (pack17 p1) 1 1 (by decide) (by decide) (by decide)
    (by simpa using pack17_packedBound q0 hq0) (by simpa using pack17_packedBound p1 hp1)
  have hU1 : unpack17 (m2v2MulUnredPk (pack17 q1) (pack17 p0)) = EF3.mul q1 p0 := by
    rw [hU1', sc_unpack17_pack17 hq1, sc_unpack17_pack17 hp0]
  have hU2 : unpack17 (m2v2MulUnredPk (pack17 q0) (pack17 p1)) = EF3.mul q0 p1 := by
    rw [hU2', sc_unpack17_pack17 hq0, sc_unpack17_pack17 hp1]
  have hLim : 15 * (1 * 1) * PNat ^ 2 + 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have hSB := sc_packedBound_add hB1 hB2
  have hf1 : FitsNum (m2v2MulUnredPk (pack17 q1) (pack17 p0)) := packedBound_fitsNum (by unfold PNat; decide) hB1
  have hf2 : FitsNum (m2v2MulUnredPk (pack17 q0) (pack17 p1)) := packedBound_fitsNum (by unfold PNat; decide) hB2
  have hfS : FitsNum (m2v2MulUnredPk (pack17 q1) (pack17 p0) + m2v2MulUnredPk (pack17 q0) (pack17 p1)) :=
    packedBound_fitsNum hLim hSB
  have hSU : unpack17 (m2v2MulUnredPk (pack17 q1) (pack17 p0) + m2v2MulUnredPk (pack17 q0) (pack17 p1)) =
      EF3.add (EF3.mul p0 q1) (EF3.mul p1 q0) := by
    rw [m2v2_unpack17_add hB1 hB2 (by unfold PNat; decide), hU1, hU2, m2v2_ef3_mul_comm q1 p0, m2v2_ef3_mul_comm q0 p1]
  apply rt_cast_cost (by decide : 1+(1+(1+(1+((1+34)+(1+(1+(1+(1+((1+11)+(1+(1+(1+((1+11)+(1+(1+((1+23)+(1+0))))))))))))))))) = 97)
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  apply rt_over hact (by decide) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 q0, pack17 q1, _, by decide, by decide, by decide,
     by simpa using pack17_packedBound q0 hq0, by simpa using pack17_packedBound q1 hq1, rfl,
     by rw [sc_unpack17_pack17 hq0, sc_unpack17_pack17 hq1]⟩
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 q1, pack17 p0, _, by decide, by decide, by decide,
     by simpa using pack17_packedBound q1 hq1, by simpa using pack17_packedBound p0 hp0, rfl, rfl⟩
  apply rt_rot hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 q0, pack17 p1, _, by decide, by decide, by decide,
     by simpa using pack17_packedBound q0 hq0, by simpa using pack17_packedBound p1 hp1, rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl hf1 hf2 hfS
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, _, rest, sc_packedBound_mono hLim hSB, rfl, by rw [hSU]⟩
  apply rt_fromAlt hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `m2v2B3FnOps_11` (`id = 0x3b`, `COMBINE_4FRAC`, 26 ops, exact cost `317`):**
    Computes `(pComb, qComb) = m2v2Combine4Frac [p0,p1,p2,p3] [q0,q1,q2,q3]`, preserving the 8 inputs. -/
theorem cert_m2v2_b3Fn11_COMBINE_4FRAC :
    FnSpec m2v2B3FnOps_11 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob3Table fn ∧ cost = 317 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (p0 q0 p1 q1 p2 q2 p3 q3 : EF3) (rest : List ByteArray),
        p0.canonical ∧ q0.canonical ∧ p1.canonical ∧ q1.canonical ∧
        p2.canonical ∧ q2.canonical ∧ p3.canonical ∧ q3.canonical ∧
        let (pOut, qOut) := m2v2Combine4Frac [p0, p1, p2, p3] [q0, q1, q2, q3]
        let base := encodeScriptNum (pack17 q3) :: encodeScriptNum (pack17 p3) ::
                    encodeScriptNum (pack17 q2) :: encodeScriptNum (pack17 p2) ::
                    encodeScriptNum (pack17 q1) :: encodeScriptNum (pack17 p1) ::
                    encodeScriptNum (pack17 q0) :: encodeScriptNum (pack17 p0) :: rest
        sin = base ∧
        sout = encodeScriptNum (pack17 qOut) :: encodeScriptNum (pack17 pOut) :: base) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, hAlt, hFn, p0, q0, p1, q1, p2, q2, p3, q3, rest,
    hp0, hq0, hp1, hq1, hp2, hq2, hp3, hq3, rfl, rfl⟩
  subst altOut; subst fnOut
  have hlk14 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_10
  have hTree := m2v2Combine2Frac_tree_eq_combine4 p0 q0 p1 q1 p2 q2 p3 q3
  apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+97)+(1+(1+(1+((1+97)+(1+(1+(1+((1+97)+0))))))))))))))))))))))))) = 317)
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) rfl
  apply rt_smallInt 14 hact (by decide) rfl
  rw [m2v2_enc_small 14 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn10_COMBINE_2FRAC hact (by decide) rfl hlk14 decode_m2v2B3FnBody_10
    ⟨hcfg, htbl, rfl, rfl, rfl, p2, q2, p3, q3, _, hp2, hq2, hp3, hq3, rfl, rfl⟩
  apply rt_toAlt hact (by decide) rfl
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 14 hact (by decide) rfl
  rw [m2v2_enc_small 14 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn10_COMBINE_2FRAC hact (by decide) rfl hlk14 decode_m2v2B3FnBody_10
    ⟨hcfg, htbl, rfl, rfl, rfl, p0, q0, p1, q1, _, hp0, hq0, hp1, hq1, rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_smallInt 14 hact (by decide) rfl
  rw [m2v2_enc_small 14 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn10_COMBINE_2FRAC hact (by decide) rfl hlk14 decode_m2v2B3FnBody_10
    ⟨hcfg, htbl, rfl, rfl, rfl, (m2v2Combine2Frac p0 q0 p1 q1).1, (m2v2Combine2Frac p0 q0 p1 q1).2,
     (m2v2Combine2Frac p2 q2 p3 q3).1, (m2v2Combine2Frac p2 q2 p3 q3).2, _,
     sc_ef3_add_canon _ _, sc_ef3_mul_canon _ _, sc_ef3_add_canon _ _, sc_ef3_mul_canon _ _, rfl, rfl⟩
  dsimp only [m2v2Combine2Frac, m2v2Combine4Frac] at hTree ⊢
  have hT1 := congrArg Prod.fst hTree
  have hT2 := congrArg Prod.snd hTree
  dsimp only at hT1 hT2
  rw [hT1, hT2]
  exact runsTo_refl _

/-- **Certified `m2v2B3FnOps_12` (`id = 0x0a`, `LERP`, 15 ops, exact cost `50`):**
    Computes `m2v2LerpEF3 a b t = a + t * (b - a)`. -/
theorem cert_m2v2_b3Fn12_LERP :
    FnSpec m2v2B3FnOps_12 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob3Table fn ∧ cost = 50 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b t : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧ t.canonical ∧
        sin = encodeScriptNum (pack17 t) :: encodeScriptNum (pack17 b) :: encodeScriptNum (pack17 a) :: rest ∧
        sout = encodeScriptNum (pack17 (m2v2LerpEF3 a b t)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, hAlt, hFn, a, b, t, rest, haC, hbC, htC, rfl, rfl⟩
  subst altOut; subst fnOut
  have hlk2 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_48
  have hlk3 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_49
  have hlk1 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_47
  have ⟨hfSub, hfD, hDB, hDU⟩ := b3_pack_sub_add_P a b haC hbC
  have hfP : FitsNum P_PACKED := packedBound_fitsNum (M := 2 * PNat) (by unfold PNat; decide) (by
    refine ⟨PNat, PNat, PNat, by unfold PNat; decide, by unfold PNat; decide, by unfold PNat; decide, ?_⟩
    unfold P_PACKED P PNat pGoldilocks B136 B272; decide)
  have ⟨hUB, hUU'⟩ := b3_mulUnredPk_props (pack17 t) (pack17 b - pack17 a + P_PACKED) 1 2 (by decide) (by decide) (by decide)
    (by simpa using pack17_packedBound t htC) hDB
  have hUU : unpack17 (m2v2MulUnredPk (pack17 t) (pack17 b - pack17 a + P_PACKED)) = EF3.mul t (EF3.sub b a) := by
    rw [hUU', sc_unpack17_pack17 htC, hDU]
  have hSB := sc_packedBound_add hUB (pack17_packedBound a haC)
  have hLim : 15 * (1 * 2) * PNat ^ 2 + PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have hfU : FitsNum (m2v2MulUnredPk (pack17 t) (pack17 b - pack17 a + P_PACKED)) :=
    packedBound_fitsNum (by unfold PNat; decide) hUB
  have hfS : FitsNum (m2v2MulUnredPk (pack17 t) (pack17 b - pack17 a + P_PACKED) + pack17 a) :=
    packedBound_fitsNum hLim hSB
  have hSU : unpack17 (m2v2MulUnredPk (pack17 t) (pack17 b - pack17 a + P_PACKED) + pack17 a) = m2v2LerpEF3 a b t := by
    rw [m2v2_unpack17_add hUB (pack17_packedBound a haC) (by unfold PNat; decide), hUU, sc_unpack17_pack17 haC,
        m2v2_ef3_add_comm]; rfl
  apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+((1+1)+(1+(1+((1+11)+(1+(1+(1+((1+23)+0)))))))))))))) = 50)
  apply rt_rot hact (by decide) rfl
  apply rt_dup hact (by decide) rfl
  apply rt_toAlt hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl (b3_pack17_fits b hbC) (b3_pack17_fits a haC) hfSub
  apply rt_smallInt 2 hact (by decide) rfl
  rw [m2v2_enc_small 2 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn48_P_PK hact (by decide) rfl hlk2 decode_m2v2FnBody_48 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl hfSub hfP hfD
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 2, pack17 t, pack17 b - pack17 a + P_PACKED, _, by decide, by decide, by decide,
     by simpa using pack17_packedBound t htC, hDB, rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  apply rt_add hcfg hact (by decide) rfl hfU (b3_pack17_fits a haC) hfS
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, _, rest, sc_packedBound_mono hLim hSB, rfl, by rw [hSU]⟩
  exact runsTo_refl _

private theorem b3Fn14_op_c0 (i : Nat) (hi : i < 40) :
    m2v2B3FnOps_14[i]'(by rw [m2v2B3FnOps_14_size]; omega) =
    m2v2B3Fn_14__c0[i]'(by rw [m2v2B3Fn_14__sz_c0]; omega) := by
  simp only [m2v2B3FnOps_14]; rw [Array.getElem_append_left (by rw [m2v2B3Fn_14__sz_c0]; omega)]

private theorem b3Fn14_op_c1 (i : Nat) (hi : i < 8) :
    m2v2B3FnOps_14[40 + i]'(by rw [m2v2B3FnOps_14_size]; omega) =
    m2v2B3Fn_14__c1[i]'(by rw [m2v2B3Fn_14__sz_c1]; omega) := by
  simp only [m2v2B3FnOps_14]; rw [Array.getElem_append_right (by rw [m2v2B3Fn_14__sz_c0]; omega)]
  simp only [m2v2B3Fn_14__sz_c0, Nat.add_sub_cancel_left]

/-- **Certified `m2v2B3FnOps_14` (`id = 0x0f`, `DOT4_PQ`, 48 ops, exact cost `348`):**
    Evaluates `(pHat, qHat) = (m2v2Dot4 (m2v2EvalEq2 s0 s1) [p0,p1,p2,p3], m2v2Dot4 (m2v2EvalEq2 s0 s1) [q0,q1,q2,q3])`
    using 6 bilinear LERPs (`b3Fn12`), proving algebraic equality with `m2v2Dot4`. -/
theorem cert_m2v2_b3Fn14_DOT4_PQ :
    FnSpec m2v2B3FnOps_14 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob3Table fn ∧ cost = 348 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (p0 q0 p1 q1 p2 q2 p3 q3 s0 s1 : EF3) (rest : List ByteArray),
        p0.canonical ∧ q0.canonical ∧ p1.canonical ∧ q1.canonical ∧
        p2.canonical ∧ q2.canonical ∧ p3.canonical ∧ q3.canonical ∧
        s0.canonical ∧ s1.canonical ∧
        let w := m2v2EvalEq2 s0 s1
        let pHat := m2v2Dot4 w [p0, p1, p2, p3]
        let qHat := m2v2Dot4 w [q0, q1, q2, q3]
        sin = encodeScriptNum (pack17 s1) :: encodeScriptNum (pack17 s0) ::
              encodeScriptNum (pack17 q3) :: encodeScriptNum (pack17 p3) ::
              encodeScriptNum (pack17 q2) :: encodeScriptNum (pack17 p2) ::
              encodeScriptNum (pack17 q1) :: encodeScriptNum (pack17 p1) ::
              encodeScriptNum (pack17 q0) :: encodeScriptNum (pack17 p0) :: rest ∧
        sout = encodeScriptNum (pack17 qHat) :: encodeScriptNum (pack17 pHat) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, hAlt, hFn, p0, q0, p1, q1, p2, q2, p3, q3, s0, s1, rest,
    hp0, hq0, hp1, hq1, hp2, hq2, hp3, hq3, hs0, hs1, rfl, rfl⟩
  subst altOut; subst fnOut
  have hlk10 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_12
  have hpEq := m2v2LerpEF3_bilinear_eq_dot4 p0 p1 p2 p3 s0 s1 hp0 hp1 hp2 hp3
  have hqEq := m2v2LerpEF3_bilinear_eq_dot4 q0 q1 q2 q3 s0 s1 hq0 hq1 hq2 hq3
  apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+((1+50)+(1+(1+(1+(1+(1+(1+(1+(1+((1+50)+(1+(1+(1+(1+(1+((1+50)+(1+(1+(1+(1+(1+(1+(1+(1+((1+50)+(1+(1+(1+(1+(1+(1+(1+(1+((1+50)+(1+(1+(1+(1+((1+50)+(1+(1+0))))))))))))))))))))))))))))))))))))))))))))))) = 348)
  apply rt_smallInt 9 hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 0 (by decide))
  apply rt_roll hcfg hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 1 (by decide)) (fitsNum_small 9 (by decide)) rfl
  apply rt_smallInt 8 hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 2 (by decide))
  apply rt_roll hcfg hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 3 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_smallInt 3 hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 4 (by decide))
  apply rt_pick hcfg hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 5 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 10 hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 6 (by decide))
  rw [m2v2_enc_small 10 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn12_LERP hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 7 (by decide)) hlk10 decode_m2v2B3FnBody_12
    ⟨hcfg, htbl, rfl, rfl, rfl, p0, p1, s0, _, hp0, hp1, hs0, rfl, rfl⟩
  apply rt_toAlt hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 8 (by decide))
  apply rt_smallInt 5 hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 9 (by decide))
  apply rt_roll hcfg hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 10 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 4 hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 11 (by decide))
  apply rt_roll hcfg hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 12 (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_smallInt 3 hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 13 (by decide))
  apply rt_pick hcfg hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 14 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 10 hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 15 (by decide))
  rw [m2v2_enc_small 10 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn12_LERP hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 16 (by decide)) hlk10 decode_m2v2B3FnBody_12
    ⟨hcfg, htbl, rfl, rfl, rfl, p2, p3, s0, _, hp2, hp3, hs0, rfl, rfl⟩
  apply rt_fromAlt hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 17 (by decide))
  apply rt_swap hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 18 (by decide))
  apply rt_smallInt 2 hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 19 (by decide))
  apply rt_pick hcfg hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 20 (by decide)) (fitsNum_small 2 (by decide)) rfl
  apply rt_smallInt 10 hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 21 (by decide))
  rw [m2v2_enc_small 10 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn12_LERP hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 22 (by decide)) hlk10 decode_m2v2B3FnBody_12
    ⟨hcfg, htbl, rfl, rfl, rfl, m2v2LerpEF3 p0 p1 s0, m2v2LerpEF3 p2 p3 s0, s1, _,
     sc_ef3_add_canon _ _, sc_ef3_add_canon _ _, hs1, rfl, by rw [hpEq]⟩
  apply rt_toAlt hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 23 (by decide))
  apply rt_smallInt 5 hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 24 (by decide))
  apply rt_roll hcfg hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 25 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 5 hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 26 (by decide))
  apply rt_roll hcfg hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 27 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 3 hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 28 (by decide))
  apply rt_pick hcfg hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 29 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 10 hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 30 (by decide))
  rw [m2v2_enc_small 10 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn12_LERP hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 31 (by decide)) hlk10 decode_m2v2B3FnBody_12
    ⟨hcfg, htbl, rfl, rfl, rfl, q0, q1, s0, _, hq0, hq1, hs0, rfl, rfl⟩
  apply rt_toAlt hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 32 (by decide))
  apply rt_smallInt 3 hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 33 (by decide))
  apply rt_roll hcfg hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 34 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 3 hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 35 (by decide))
  apply rt_roll hcfg hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 36 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 3 hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 37 (by decide))
  apply rt_roll hcfg hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 38 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 10 hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c0 39 (by decide))
  rw [m2v2_enc_small 10 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn12_LERP hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c1 0 (by decide)) hlk10 decode_m2v2B3FnBody_12
    ⟨hcfg, htbl, rfl, rfl, rfl, q2, q3, s0, _, hq2, hq3, hs0, rfl, rfl⟩
  apply rt_fromAlt hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c1 1 (by decide))
  apply rt_swap hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c1 2 (by decide))
  apply rt_rot hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c1 3 (by decide))
  apply rt_smallInt 10 hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c1 4 (by decide))
  rw [m2v2_enc_small 10 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn12_LERP hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c1 5 (by decide)) hlk10 decode_m2v2B3FnBody_12
    ⟨hcfg, htbl, rfl, rfl, rfl, m2v2LerpEF3 q0 q1 s0, m2v2LerpEF3 q2 q3 s0, s1, _,
     sc_ef3_add_canon _ _, sc_ef3_add_canon _ _, hs1, rfl, by rw [hqEq]⟩
  apply rt_fromAlt hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c1 6 (by decide))
  apply rt_swap hact (by rw [m2v2B3FnOps_14_size]; decide) (b3Fn14_op_c1 7 (by decide))
  exact runsTo_refl _

/-! ## Section 4: 3 Utility Loop Functions of `blob3` (`b3Fn13`, `b3Fn15`, `b3Fn16`) -/

private theorem b3_encodeNotInt_nat (n : Nat) :
    (if (Int.ofNat n == 0) = true then (1 : Int) else 0) = if n = 0 then 1 else 0 := by
  cases n <;> rfl

private theorem b3Fn13_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Blob3Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt : List ByteArray) :
    ∀ (n : Nat) (bs : ByteArray) (acc : List ByteArray),
      n ≥ 1 → bs.size = 24 * n → bs.size ≤ 10000 →
      (∀ i < n, (decodeEF3_24 (bs.extract (24 * i) (24 * (i + 1)))).canonical) →
      RunsTo (39 * n)
        { ops := m2v2B3FnOps_13, ip := 1, codeSep := cs, stack := bs :: acc, altStack := alt,
          controlStack := (.loop 0 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
        { ops := m2v2B3FnOps_13, ip := 10, codeSep := cs,
          stack := ByteArray.empty :: ((m2v2DecodeEF3Slice bs 0 n).reverse.map (fun e => encodeScriptNum (pack17 e)) ++ acc),
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
  have hlk4 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_50
  have hactL : executionIsActive ((.loop 0 false) :: ctrl) = true := by simp [executionIsActive, hact]
  intro n; induction n with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro bs acc _ hbsSz hbsMax hCan
    have hHeadSz : (bs.extract 0 24).size = 24 := by rw [ba_size_extract _ 0 24 (by omega)]; omega
    have hHeadCan : (decodeEF3_24 (bs.extract 0 24)).canonical := hCan 0 (by omega)
    have hTailSz : (bs.extract 24 bs.size).size = 24 * m := by rw [ba_size_extract _ 24 bs.size (by omega)]; omega
    have hSliceCons : m2v2DecodeEF3Slice bs 0 (m + 1) =
        decodeEF3_24 (bs.extract 0 24) :: m2v2DecodeEF3Slice (bs.extract 24 bs.size) 0 m := by
      unfold m2v2DecodeEF3Slice
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      apply congrArg (List.cons _)
      apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj; dsimp only [Function.comp]
      have he := m2v2_ba_extract_shift bs 24 (24 * m) (24 * j) (24 * (j + 1)) (by omega) (by omega) (by omega)
      rw [show 24 + 24 * m = bs.size by omega] at he
      simp only [Nat.zero_add]
      rw [he, show 24 + 24 * j = 24 * (j + 1) by omega, show 24 + 24 * (j + 1) = 24 * (j + 1 + 1) by omega]
    have hStep : RunsTo 38
        { ops := m2v2B3FnOps_13, ip := 1, codeSep := cs, stack := bs :: acc, altStack := alt,
          controlStack := (.loop 0 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
        { ops := m2v2B3FnOps_13, ip := 9, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (bs.extract 24 bs.size).size == 0) = true then 1 else 0) ::
                   bs.extract 24 bs.size :: encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 0 24))) :: acc,
          altStack := alt, controlStack := (.loop 0 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
      apply rt_cast_cost (by decide : 1+(1+(1+(1+((1+30)+(1+(1+(1+0))))))) = 38)
      apply rt_push (.direct 1) _ hcfg hactL (by decide) rfl (by decide) (by decide); rw [m2v2_enc_24]
      apply rt_split hcfg hactL (by decide) rfl (fitsNum_small 24 (by decide)) (by omega)
      apply rt_swap hactL (by decide) rfl
      apply rt_smallInt 4 hactL (by decide) rfl
      rw [m2v2_enc_small 4 (by decide) (by decide)]
      apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hactL (by decide) rfl hlk4 decode_m2v2FnBody_50
        ⟨hcfg, rfl, rfl, rfl, bs.extract 0 24, _, hHeadSz, hHeadCan, rfl, rfl⟩
      apply rt_swap hactL (by decide) rfl
      apply rt_size hactL (by decide) rfl
      apply rt_not hcfg hactL (by decide) rfl (fitsNum_small (bs.extract 24 bs.size).size (by omega))
      exact runsTo_refl _
    cases m with
    | zero =>
      have hEmp : bs.extract 24 bs.size = ByteArray.empty := by
        apply ba_ext; have : (bs.extract 24 bs.size).data.size = 0 := hTailSz
        exact Array.eq_empty_of_size_eq_zero this
      have hExit : RunsTo 1
          { ops := m2v2B3FnOps_13, ip := 9, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (bs.extract 24 bs.size).size == 0) = true then 1 else 0) ::
                     bs.extract 24 bs.size :: encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 0 24))) :: acc,
            altStack := alt, controlStack := (.loop 0 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
          { ops := m2v2B3FnOps_13, ip := 10, codeSep := cs,
            stack := ByteArray.empty :: ((m2v2DecodeEF3Slice bs 0 1).reverse.map (fun e => encodeScriptNum (pack17 e)) ++ acc),
            altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
        rw [hTailSz, b3_encodeNotInt_nat]; simp only [↓reduceIte, hEmp]
        rw [hSliceCons]; simp only [m2v2DecodeEF3Slice, List.range_zero, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_singleton, List.singleton_append]
        exact runsTo_until_exit _ 0 ctrl _ _ rfl hact (by dsimp only; decide) rfl rfl rfl toBool_one_true
      exact rt_cast_cost (by omega) (runsTo_trans hStep hExit)
    | succ m' =>
      have hTailCan : ∀ i < m' + 1, (decodeEF3_24 ((bs.extract 24 bs.size).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
        have he := m2v2_ba_extract_shift bs 24 (24 * (m' + 1)) (24 * i) (24 * (i + 1)) (by omega) (by omega) (by omega)
        rw [show 24 + 24 * (m' + 1) = bs.size by omega] at he
        rw [he, show 24 + 24 * i = 24 * (i + 1) by omega, show 24 + 24 * (i + 1) = 24 * (i + 1 + 1) by omega]
        exact hCan (i + 1) (by omega)
      have hBack : RunsTo 1
          { ops := m2v2B3FnOps_13, ip := 9, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (bs.extract 24 bs.size).size == 0) = true then 1 else 0) ::
                     bs.extract 24 bs.size :: encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 0 24))) :: acc,
            altStack := alt, controlStack := (.loop 0 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
          { ops := m2v2B3FnOps_13, ip := 1, codeSep := cs,
            stack := bs.extract 24 bs.size :: encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 0 24))) :: acc,
            altStack := alt, controlStack := (.loop 0 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
        rw [hTailSz, b3_encodeNotInt_nat]; simp only [show ¬(24 * (m' + 1) = 0) by omega, ↓reduceIte]
        exact runsTo_until_continue _ 0 ctrl _ _ rfl hact (by dsimp only; decide) rfl rfl rfl toBool_zero_false
      have hRec := ih (bs.extract 24 bs.size) (encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 0 24))) :: acc)
        (by omega) hTailSz (by omega) hTailCan
      have hAll := runsTo_trans (runsTo_trans hStep hBack) hRec
      rw [hSliceCons, List.reverse_cons, List.map_append, List.append_assoc]
      exact rt_cast_cost (by omega) hAll

/-- **Certified `m2v2B3FnOps_13` (`id = 0x3c`, `UNPACK_24_LIST`, 11 ops, exact cost `2 + 39*n`):**
    Unpacks `bs` (`24*n B`, `n ≥ 1`, `bs.size ≤ 10000`) into `n` `pack17` `EF3` elements on the stack (last element on top). -/
theorem cert_m2v2_b3Fn13_UNPACK_24_LIST :
    FnSpec m2v2B3FnOps_13 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (bs : ByteArray) (rest : List ByteArray),
        n ≥ 1 ∧ bs.size = 24 * n ∧ bs.size ≤ 10000 ∧ cost = 2 + 39 * n ∧
        (∀ i < n, (decodeEF3_24 (bs.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        sin = bs :: rest ∧
        sout = (m2v2DecodeEF3Slice bs 0 n).reverse.map (fun e => encodeScriptNum (pack17 e)) ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, hAlt, hFn, n, bs, rest, hn, hbsSz, hbsMax, rfl, hCan, rfl, rfl⟩
  subst altOut; subst fnOut
  have h1 : RunsTo 1
      { ops := m2v2B3FnOps_13, ip := 0, codeSep := cs, stack := bs :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
      { ops := m2v2B3FnOps_13, ip := 1, codeSep := cs, stack := bs :: rest, altStack := alt,
        controlStack := (.loop 0 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } :=
    runsTo_begin _ rfl hact (by dsimp only; decide) rfl
  have h2 := b3Fn13_loop tx idx cfg hcfg fn htbl cs ctrl hact alt n bs rest hn hbsSz hbsMax hCan
  have h3 : RunsTo 1
      { ops := m2v2B3FnOps_13, ip := 10, codeSep := cs,
        stack := ByteArray.empty :: ((m2v2DecodeEF3Slice bs 0 n).reverse.map (fun e => encodeScriptNum (pack17 e)) ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
      { ops := m2v2B3FnOps_13, ip := m2v2B3FnOps_13.size, codeSep := cs,
        stack := (m2v2DecodeEF3Slice bs 0 n).reverse.map (fun e => encodeScriptNum (pack17 e)) ++ rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
    apply rt_cast_cost (by decide : 1 + 0 = 1)
    apply rt_drop hact (by decide) rfl; exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans h1 h2) h3)

/-- Pure `EF3` algebraic identity: `ef3EqBit a b = (2*a*b - a - b + 1) mod P` (limb-by-limb). -/
private theorem b3_ef3EqBit_limbs (a b : EF3) :
    let m := EF3.mul a b
    ef3EqBit a b = ⟨(2 * m.c0 - b.c0 - a.c0 + 2 * P + 1) % P,
                    (2 * m.c1 - b.c1 - a.c1 + 2 * P) % P,
                    (2 * m.c2 - b.c2 - a.c2 + 2 * P) % P⟩ := by
  have hSubScale : ∀ x y : EF3, EF3.sub x y = EF3.add x (EF3.scale y (-1)) := fun x y => by
    unfold EF3.sub EF3.add EF3.scale fSub fAdd fMul; simp only [EF3.mk.injEq]
    have hf : ∀ u v : Int, (u - v + P) % P = (u + v * -1 % P) % P := fun u v => by
      rw [Int.add_emod u (v * -1 % P), Int.emod_emod, ← Int.add_emod]
      have : (u - v + P) % P = (u + v * -1 + 1 * P) % P := by apply congrArg (· % P); omega
      rw [this, Int.add_mul_emod_self_right]
    exact ⟨hf _ _, hf _ _, hf _ _⟩
  have hEq : ef3EqBit a b = EF3.add (EF3.add (EF3.mul a b) (EF3.mul a b))
      (EF3.sub (EF3.sub EF3.one a) b) := by
    unfold ef3EqBit ef3OneMinus
    have h1 : EF3.mul (EF3.sub EF3.one a) (EF3.sub EF3.one b) =
        EF3.add (EF3.sub (EF3.sub EF3.one a) b) (EF3.mul a b) := by
      rw [hSubScale EF3.one a, hSubScale EF3.one b, m2v2_ef3_add_mul, m2v2_ef3_mul_add, m2v2_ef3_mul_add]
      rw [b3_ef3_one_mul sc_ef3_one_canon, b3_ef3_one_mul (m2v2_ef3_scale_canon _ _)]
      rw [m2v2_ef3_mul_comm (EF3.scale a (-1)) EF3.one, b3_ef3_one_mul (m2v2_ef3_scale_canon _ _)]
      rw [b3_ef3_mul_scale_right, m2v2_ef3_mul_comm (EF3.scale a (-1)) b, b3_ef3_mul_scale_right,
          m2v2_ef3_mul_comm b a]
      have hss : EF3.scale (EF3.scale (EF3.mul a b) (-1)) (-1) = EF3.mul a b := by
        have hcan := sc_ef3_mul_canon a b
        rcases hm : EF3.mul a b with ⟨u0, u1, u2⟩
        rw [hm] at hcan
        unfold EF3.scale fMul; simp only [EF3.mk.injEq]
        have hf : ∀ z : Int, (z % P) * -1 % P * -1 % P = z % P := fun z => by
          rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.mul_assoc]; simp
        have h0 : u0 = u0 % P := (Int.emod_eq_of_lt hcan.1.1 hcan.1.2).symm
        have h1 : u1 = u1 % P := (Int.emod_eq_of_lt hcan.2.1.1 hcan.2.1.2).symm
        have h2 : u2 = u2 % P := (Int.emod_eq_of_lt hcan.2.2.1 hcan.2.2.2).symm
        exact ⟨by rw [h0]; exact hf _, by rw [h1]; exact hf _, by rw [h2]; exact hf _⟩
      rw [hss, hSubScale (EF3.one.add (EF3.scale a (-1))) b]
      rw [m2v2_ef3_add_assoc, ← m2v2_ef3_add_assoc (EF3.scale b (-1)) (EF3.scale a (-1)),
          m2v2_ef3_add_comm (EF3.scale b (-1)) (EF3.scale a (-1)), ← m2v2_ef3_add_assoc, ← m2v2_ef3_add_assoc]
    rw [h1, m2v2_ef3_add_comm (EF3.sub (EF3.sub EF3.one a) b) (EF3.mul a b),
        m2v2_ef3_add_comm (EF3.mul a b) (EF3.add _ _), m2v2_ef3_add_assoc,
        m2v2_ef3_add_comm (EF3.sub _ _), ← m2v2_ef3_add_assoc]
  rw [hEq]
  unfold EF3.add EF3.sub EF3.one fAdd fSub; simp only [EF3.mk.injEq]
  have hf0 : ∀ u v w : Int, ((u + u) % P + ((1 - v + P) % P - w + P) % P) % P = (2 * u - w - v + 2 * P + 1) % P := fun u v w => by
    have h1 : ((1 - v + P) % P - w + P) % P = (1 - v + P - w + P) % P := by
      rw [show (1 - v + P) % P - w + P = (1 - v + P) % P + (P - w) by omega, Int.add_emod, Int.emod_emod, ← Int.add_emod]
      apply congrArg (· % P); omega
    rw [h1, Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    apply congrArg (· % P); omega
  have hf1 : ∀ u v w : Int, ((u + u) % P + ((0 - v + P) % P - w + P) % P) % P = (2 * u - w - v + 2 * P) % P := fun u v w => by
    have h1 : ((0 - v + P) % P - w + P) % P = (0 - v + P - w + P) % P := by
      rw [show (0 - v + P) % P - w + P = (0 - v + P) % P + (P - w) by omega, Int.add_emod, Int.emod_emod, ← Int.add_emod]
      apply congrArg (· % P); omega
    rw [h1, Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    apply congrArg (· % P); omega
  exact ⟨hf0 _ _ _, hf1 _ _ _, hf1 _ _ _⟩

private theorem b3_4p_bound1 (xm xb xa p : Nat) (h1 : xm < p) : 2 * xm + 2 * p + 1 - xb - xa < 4 * p := by omega
private theorem b3_4p_bound0 (xm xb xa p : Nat) (h1 : xm < p) : 2 * xm + 2 * p - xb - xa < 4 * p := by omega

private theorem b3_eqFactor_packed_alg (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    let m := pack17 (EF3.mul a b)
    let x := m + m - pack17 b - pack17 a + (P_PACKED + P_PACKED) + 1
    FitsNum (m + m) ∧ FitsNum (m + m - pack17 b) ∧ FitsNum (m + m - pack17 b - pack17 a) ∧
    FitsNum P_PACKED ∧ FitsNum (P_PACKED + P_PACKED) ∧
    FitsNum (m + m - pack17 b - pack17 a + (P_PACKED + P_PACKED)) ∧ FitsNum x ∧
    PackedBound (4 * PNat) x ∧ unpack17 x = ef3EqBit a b := by
  have hm := sc_ef3_mul_canon a b
  have hPdef : P = Int.ofNat PNat := by unfold P PNat pGoldilocks; decide
  have hPpos : 0 < PNat := by unfold PNat; decide
  have hP_lt_2P : PNat < 2 * PNat := by omega
  have ha0 := fpCanon_toNat_lt ha.1; have ha1 := fpCanon_toNat_lt ha.2.1; have ha2 := fpCanon_toNat_lt ha.2.2
  have hb0 := fpCanon_toNat_lt hb.1; have hb1 := fpCanon_toNat_lt hb.2.1; have hb2 := fpCanon_toNat_lt hb.2.2
  have hm0 := fpCanon_toNat_lt hm.1; have hm1 := fpCanon_toNat_lt hm.2.1; have hm2 := fpCanon_toNat_lt hm.2.2
  let m := EF3.mul a b
  let c0 := 2 * m.c0.toNat + 2 * PNat + 1 - b.c0.toNat - a.c0.toNat
  let c1 := 2 * m.c1.toNat + 2 * PNat - b.c1.toNat - a.c1.toNat
  let c2 := 2 * m.c2.toNat + 2 * PNat - b.c2.toNat - a.c2.toNat
  have hc0_4P : c0 < 4 * PNat := b3_4p_bound1 m.c0.toNat b.c0.toNat a.c0.toNat PNat hm0
  have hc1_4P : c1 < 4 * PNat := b3_4p_bound0 m.c1.toNat b.c1.toNat a.c1.toNat PNat hm1
  have hc2_4P : c2 < 4 * PNat := b3_4p_bound0 m.c2.toNat b.c2.toNat a.c2.toNat PNat hm2
  have hPpk : P_PACKED = Int.ofNat (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) := by
    unfold P_PACKED PNat P pGoldilocks B136 B272; decide
  have hxEq : pack17 m + pack17 m - pack17 b - pack17 a + (P_PACKED + P_PACKED) + 1 =
      Int.ofNat (c0 + 256 ^ 17 * (c1 + 256 ^ 17 * c2)) := by
    rw [b3_pack17_eq_nat m hm, b3_pack17_eq_nat a ha, b3_pack17_eq_nat b hb, hPpk]
    have hnat : ∀ B : Nat,
        (c0 + B * (c1 + B * c2)) +
          ((b.c0.toNat + B * (b.c1.toNat + B * b.c2.toNat)) +
           (a.c0.toNat + B * (a.c1.toNat + B * a.c2.toNat))) =
        (m.c0.toNat + B * (m.c1.toNat + B * m.c2.toNat)) +
        (m.c0.toNat + B * (m.c1.toNat + B * m.c2.toNat)) +
        ((PNat + B * (PNat + B * PNat)) + (PNat + B * (PNat + B * PNat))) + 1 := fun B => by
      have s0 : c0 + b.c0.toNat + a.c0.toNat = m.c0.toNat + m.c0.toNat + (PNat + PNat) + 1 := by dsimp [c0]; omega
      have s1 : c1 + b.c1.toNat + a.c1.toNat = m.c1.toNat + m.c1.toNat + (PNat + PNat) := by dsimp [c1]; omega
      have s2 : c2 + b.c2.toNat + a.c2.toNat = m.c2.toNat + m.c2.toNat + (PNat + PNat) := by dsimp [c2]; omega
      simp only [Nat.mul_add]
      have h1 := congrArg (B * ·) s1; simp only [Nat.mul_add] at h1
      have h2 := congrArg (B * B * ·) s2; simp only [Nat.mul_add, Nat.mul_assoc] at h2
      omega
    have hI := congrArg Int.ofNat (hnat (256 ^ 17))
    simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hI ⊢; omega
  have hPB : PackedBound (4 * PNat) (pack17 m + pack17 m - pack17 b - pack17 a + (P_PACKED + P_PACKED) + 1) :=
    ⟨c0, c1, c2, hc0_4P, hc1_4P, hc2_4P, hxEq⟩
  have hPpb : PackedBound (2 * PNat) P_PACKED :=
    ⟨PNat, PNat, PNat, hP_lt_2P, hP_lt_2P, hP_lt_2P, hPpk⟩
  have hfP : FitsNum P_PACKED := packedBound_fitsNum (by unfold PNat; decide) hPpb
  have hf2P : FitsNum (P_PACKED + P_PACKED) := packedBound_fitsNum (by unfold PNat; decide) (sc_packedBound_add hPpb hPpb)
  have hf2m : FitsNum (pack17 m + pack17 m) := packedBound_fitsNum (by unfold PNat; decide)
    (sc_packedBound_add (pack17_packedBound m hm) (pack17_packedBound m hm))
  have h2mna := b3_packedBound_natAbs_lt (by unfold PNat; decide)
    (sc_packedBound_add (pack17_packedBound m hm) (pack17_packedBound m hm))
  have hbna := b3_packedBound_natAbs_lt (by unfold PNat; decide) (pack17_packedBound b hb)
  have hana := b3_packedBound_natAbs_lt (by unfold PNat; decide) (pack17_packedBound a ha)
  have hfSub1 : FitsNum (pack17 m + pack17 m - pack17 b) := by
    apply fitsNum_of_natAbs_lt _ 53 (by decide)
    have h1 := Int.natAbs_add_le (pack17 m + pack17 m) (-(pack17 b)); simp only [Int.natAbs_neg, ← Int.sub_eq_add_neg] at h1
    have hlim : 2 * (128 * 256 ^ 50) < 256 ^ 53 := by decide
    omega
  have hfSub2 : FitsNum (pack17 m + pack17 m - pack17 b - pack17 a) := by
    apply fitsNum_of_natAbs_lt _ 53 (by decide)
    have h1 := Int.natAbs_add_le (pack17 m + pack17 m - pack17 b) (-(pack17 a)); simp only [Int.natAbs_neg, ← Int.sub_eq_add_neg] at h1
    have h2 := Int.natAbs_add_le (pack17 m + pack17 m) (-(pack17 b)); simp only [Int.natAbs_neg, ← Int.sub_eq_add_neg] at h2
    have hlim : 3 * (128 * 256 ^ 50) < 256 ^ 53 := by decide
    omega
  have hfX : FitsNum (pack17 m + pack17 m - pack17 b - pack17 a + (P_PACKED + P_PACKED) + 1) :=
    packedBound_fitsNum (by unfold PNat; decide) hPB
  have hfPre : FitsNum (pack17 m + pack17 m - pack17 b - pack17 a + (P_PACKED + P_PACKED)) := by
    apply fitsNum_of_natAbs_lt _ 53 (by decide)
    have h1 := b3_packedBound_natAbs_lt (by unfold PNat; decide) hPB
    have hlim : 128 * 256 ^ 50 + 1 < 256 ^ 53 := by decide
    omega
  have hUnp : unpack17 (pack17 m + pack17 m - pack17 b - pack17 a + (P_PACKED + P_PACKED) + 1) = ef3EqBit a b := by
    have h4P : 4 * PNat < 256 ^ 17 := by unfold PNat; decide
    have hc0lt : c0 < 256 ^ 17 := Nat.lt_trans hc0_4P h4P
    have hc1lt : c1 < 256 ^ 17 := Nat.lt_trans hc1_4P h4P
    have hc2lt : c2 < 256 ^ 17 := Nat.lt_trans hc2_4P h4P
    rw [hxEq, unpack17_of_packed hc0lt hc1lt hc2lt, b3_ef3EqBit_limbs a b]
    have hSub2 : ∀ (xm xb xa : Int) (k : Nat), 0 ≤ xm → 0 ≤ xb → 0 ≤ xa →
        xb.toNat < PNat → xa.toNat < PNat →
        Int.ofNat (2 * xm.toNat + 2 * PNat + k - xb.toNat - xa.toNat) = 2 * xm - xb - xa + 2 * P + Int.ofNat k :=
      fun xm xb xa k hxm hxb hxa hb' ha' => by
        clear hxEq hPB hPpb hfP hf2P hf2m h2mna hbna hana hfSub1 hfSub2 hfX hfPre h4P hc0lt hc1lt hc2lt hc0_4P hc1_4P hc2_4P
        simp only [Int.ofNat_eq_natCast]
        rw [Int.ofNat_sub (by omega), Int.ofNat_sub (by omega), hPdef]
        have ca := Int.toNat_of_nonneg hxa; have cb := Int.toNat_of_nonneg hxb; have cm := Int.toNat_of_nonneg hxm
        simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at *; omega
    have hSub20 : ∀ (xm xb xa : Int), 0 ≤ xm → 0 ≤ xb → 0 ≤ xa →
        xb.toNat < PNat → xa.toNat < PNat →
        Int.ofNat (2 * xm.toNat + 2 * PNat - xb.toNat - xa.toNat) = 2 * xm - xb - xa + 2 * P :=
      fun xm xb xa hxm hxb hxa hb' ha' => by
        clear hxEq hPB hPpb hfP hf2P hf2m h2mna hbna hana hfSub1 hfSub2 hfX hfPre h4P hc0lt hc1lt hc2lt hc0_4P hc1_4P hc2_4P
        simp only [Int.ofNat_eq_natCast]
        rw [Int.ofNat_sub (by omega), Int.ofNat_sub (by omega), hPdef]
        have ca := Int.toNat_of_nonneg hxa; have cb := Int.toNat_of_nonneg hxb; have cm := Int.toNat_of_nonneg hxm
        simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at *; omega
    have h0 : Int.ofNat c0 = 2 * m.c0 - b.c0 - a.c0 + 2 * P + 1 := hSub2 m.c0 b.c0 a.c0 1 hm.1.1 hb.1.1 ha.1.1 hb0 ha0
    have h1 : Int.ofNat c1 = 2 * m.c1 - b.c1 - a.c1 + 2 * P := hSub20 m.c1 b.c1 a.c1 hm.2.1.1 hb.2.1.1 ha.2.1.1 hb1 ha1
    have h2 : Int.ofNat c2 = 2 * m.c2 - b.c2 - a.c2 + 2 * P := hSub20 m.c2 b.c2 a.c2 hm.2.2.1 hb.2.2.1 ha.2.2.1 hb2 ha2
    rw [h0, h1, h2]
  exact ⟨hf2m, hfSub1, hfSub2, hfP, hf2P, hfPre, hfX, hPB, hUnp⟩

private theorem b3Fn15_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Blob3Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt : List ByteArray) (rest : List ByteArray) :
    ∀ (as bs : List EF3) (acc : EF3),
      as.length ≥ 1 → as.length = bs.length → 51 * as.length ≤ 10000 →
      (∀ e ∈ as, e.canonical) → (∀ e ∈ bs, e.canonical) → acc.canonical →
      RunsTo (101 * as.length)
        { ops := m2v2B3FnOps_15, ip := 4, codeSep := cs,
          stack := m2v2Pack51EF3List bs :: m2v2Pack51EF3List as :: encodeScriptNum (pack17 acc) :: rest,
          altStack := alt, controlStack := (.loop 3 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
        { ops := m2v2B3FnOps_15, ip := 36, codeSep := cs,
          stack := ByteArray.empty :: ByteArray.empty :: encodeScriptNum (pack17 (EF3.mul acc (m2v2EvalEqList as bs))) :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
  have hlk0 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_46
  have hlk2 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_48
  have hactL : executionIsActive ((.loop 3 false) :: ctrl) = true := by simp [executionIsActive, hact]
  intro as; induction as with
  | nil => intro _ _ h; simp at h
  | cons a atl ih =>
    intro bs acc _ hlen hMax haC hbC haccC
    cases bs with
    | nil => simp at hlen
    | cons b btl =>
      have htlLen : atl.length = btl.length := by simpa using hlen
      have ha1 := haC a (by simp); have hb1 := hbC b (by simp)
      have haP := b3_pack17_fits51 a ha1; have hbP := b3_pack17_fits51 b hb1
      have hATLsz := m2v2Pack51EF3List_size atl (fun e he => haC e (by simp [he]))
      have hBTLsz := m2v2Pack51EF3List_size btl (fun e he => hbC e (by simp [he]))
      have hASz : (m2v2Pack51EF3List (a :: atl)).size = 51 + 51 * atl.length := by
        have := m2v2Pack51EF3List_size (a :: atl) haC; simp [List.length_cons] at this; omega
      have hBSz : (m2v2Pack51EF3List (b :: btl)).size = 51 + 51 * btl.length := by
        have := m2v2Pack51EF3List_size (b :: btl) hbC; simp [List.length_cons] at this; omega
      have hAExL : (m2v2Pack51EF3List (a :: atl)).extract 0 51 = m2v2Pack51EF3 a := by
        dsimp only [m2v2Pack51EF3List]; rw [← haP.2.2.1]; exact m2v2_ba_extract_append_left _ _
      have hAExR : (m2v2Pack51EF3List (a :: atl)).extract 51 (m2v2Pack51EF3List (a :: atl)).size = m2v2Pack51EF3List atl := by
        dsimp only [m2v2Pack51EF3List]; rw [← haP.2.2.1]; exact m2v2_ba_extract_append_right _ _
      have hBExL : (m2v2Pack51EF3List (b :: btl)).extract 0 51 = m2v2Pack51EF3 b := by
        dsimp only [m2v2Pack51EF3List]; rw [← hbP.2.2.1]; exact m2v2_ba_extract_append_left _ _
      have hBExR : (m2v2Pack51EF3List (b :: btl)).extract 51 (m2v2Pack51EF3List (b :: btl)).size = m2v2Pack51EF3List btl := by
        dsimp only [m2v2Pack51EF3List]; rw [← hbP.2.2.1]; exact m2v2_ba_extract_append_right _ _
      have hAlg := b3_eqFactor_packed_alg a b ha1 hb1
      have hStep : RunsTo 100
          { ops := m2v2B3FnOps_15, ip := 4, codeSep := cs,
            stack := m2v2Pack51EF3List (b :: btl) :: m2v2Pack51EF3List (a :: atl) :: encodeScriptNum (pack17 acc) :: rest,
            altStack := alt, controlStack := (.loop 3 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
          { ops := m2v2B3FnOps_15, ip := 35, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (m2v2Pack51EF3List btl).size == 0) = true then 1 else 0) ::
                     m2v2Pack51EF3List btl :: m2v2Pack51EF3List atl ::
                     encodeScriptNum (pack17 (EF3.mul acc (ef3EqBit a b))) :: rest,
            altStack := alt, controlStack := (.loop 3 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
        apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+34)+(1+(1+(1+(1+(1+(1+(1+((1+1)+(1+(1+(1+(1+(1+((1+34)+(1+(1+(1+(1+0)))))))))))))))))))))))))))))) = 100)
        apply rt_push (.direct 1) _ hcfg hactL (by decide) rfl (by decide) (by decide); rw [b3_enc_51]
        apply rt_split hcfg hactL (by decide) rfl (fitsNum_small 51 (by decide)) (by omega)
        rw [hBExL, hBExR]
        apply rt_toAlt hactL (by decide) rfl
        apply rt_swap hactL (by decide) rfl
        apply rt_push (.direct 1) _ hcfg hactL (by decide) rfl (by decide) (by decide); rw [b3_enc_51]
        apply rt_split hcfg hactL (by decide) rfl (fitsNum_small 51 (by decide)) (by omega)
        rw [hAExL, hAExR]
        apply rt_toAlt hactL (by decide) rfl
        apply rt_bin2num hcfg hactL (by decide) rfl (by change (m2v2Pack51EF3 a).size ≤ 10000; omega)
          (by rw [haP.2.2.2]; exact b3_pack17_fits a ha1)
        rw [haP.2.2.2]
        apply rt_swap hactL (by decide) rfl
        apply rt_bin2num hcfg hactL (by decide) rfl (by change (m2v2Pack51EF3 b).size ≤ 10000; omega)
          (by rw [hbP.2.2.2]; exact b3_pack17_fits b hb1)
        rw [hbP.2.2.2]
        apply rt_2dup hactL (by decide) rfl
        apply rt_push .op0 ByteArray.empty hcfg hactL (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hactL (by decide) rfl hlk0 decode_m2v2FnBody_46
          ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 a, pack17 b, _, by decide, by decide, by decide,
           by simpa using pack17_packedBound a ha1, by simpa using pack17_packedBound b hb1, rfl,
           by rw [sc_unpack17_pack17 ha1, sc_unpack17_pack17 hb1]⟩
        apply rt_dup hactL (by decide) rfl
        apply rt_add hcfg hactL (by decide) rfl (b3_pack17_fits _ (sc_ef3_mul_canon _ _)) (b3_pack17_fits _ (sc_ef3_mul_canon _ _)) hAlg.1
        apply rt_swap hactL (by decide) rfl
        apply rt_sub hcfg hactL (by decide) rfl hAlg.1 (b3_pack17_fits b hb1) hAlg.2.1
        apply rt_swap hactL (by decide) rfl
        apply rt_sub hcfg hactL (by decide) rfl hAlg.2.1 (b3_pack17_fits a ha1) hAlg.2.2.1
        apply rt_smallInt 2 hactL (by decide) rfl
        rw [m2v2_enc_small 2 (by decide) (by decide)]
        apply rt_invoke cert_m2v2_fn48_P_PK hactL (by decide) rfl hlk2 decode_m2v2FnBody_48 ⟨hcfg, rfl, rfl, rfl, rfl⟩
        apply rt_dup hactL (by decide) rfl
        apply rt_add hcfg hactL (by decide) rfl hAlg.2.2.2.1 hAlg.2.2.2.1 hAlg.2.2.2.2.1
        apply rt_add hcfg hactL (by decide) rfl hAlg.2.2.1 hAlg.2.2.2.2.1 hAlg.2.2.2.2.2.1
        apply rt_1add hcfg hactL (by decide) rfl hAlg.2.2.2.2.2.1 hAlg.2.2.2.2.2.2.1
        apply rt_push .op0 ByteArray.empty hcfg hactL (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hactL (by decide) rfl hlk0 decode_m2v2FnBody_46
          ⟨hcfg, rfl, rfl, rfl, 1, 4, pack17 acc, _, _, by decide, by decide, by decide,
           by simpa using pack17_packedBound acc haccC, hAlg.2.2.2.2.2.2.2.1, rfl,
           by rw [sc_unpack17_pack17 haccC, hAlg.2.2.2.2.2.2.2.2]⟩
        apply rt_fromAlt hactL (by decide) rfl
        apply rt_fromAlt hactL (by decide) rfl
        apply rt_size hactL (by decide) rfl
        apply rt_not hcfg hactL (by decide) rfl (fitsNum_small (m2v2Pack51EF3List btl).size (by rw [hBTLsz]; simp [List.length_cons] at hMax; omega))
        exact runsTo_refl _
      cases atl with
      | nil =>
        cases btl with
        | nil =>
          have hExit : RunsTo 1
              { ops := m2v2B3FnOps_15, ip := 35, codeSep := cs,
                stack := encodeScriptNum (if (Int.ofNat (m2v2Pack51EF3List []).size == 0) = true then 1 else 0) ::
                         m2v2Pack51EF3List [] :: m2v2Pack51EF3List [] ::
                         encodeScriptNum (pack17 (EF3.mul acc (ef3EqBit a b))) :: rest,
                altStack := alt, controlStack := (.loop 3 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
              { ops := m2v2B3FnOps_15, ip := 36, codeSep := cs,
                stack := ByteArray.empty :: ByteArray.empty :: encodeScriptNum (pack17 (EF3.mul acc (m2v2EvalEqList [a] [b]))) :: rest,
                altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
            have hEq1 : m2v2EvalEqList [a] [b] = ef3EqBit a b := by
              unfold m2v2EvalEqList; simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]
              exact b3_ef3_one_mul (sc_ef3_add_canon _ _)
            rw [hEq1]
            exact runsTo_until_exit _ 3 ctrl _ _ rfl hact (by dsimp only; decide) rfl rfl rfl toBool_one_true
          exact rt_cast_cost (by simp only [List.length_cons, List.length_nil]) (runsTo_trans hStep hExit)
        | cons _ _ => simp at htlLen
      | cons a2 atl' =>
        cases btl with
        | nil => simp at htlLen
        | cons b2 btl' =>
          have hBack : RunsTo 1
              { ops := m2v2B3FnOps_15, ip := 35, codeSep := cs,
                stack := encodeScriptNum (if (Int.ofNat (m2v2Pack51EF3List (b2 :: btl')).size == 0) = true then 1 else 0) ::
                         m2v2Pack51EF3List (b2 :: btl') :: m2v2Pack51EF3List (a2 :: atl') ::
                         encodeScriptNum (pack17 (EF3.mul acc (ef3EqBit a b))) :: rest,
                altStack := alt, controlStack := (.loop 3 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
              { ops := m2v2B3FnOps_15, ip := 4, codeSep := cs,
                stack := m2v2Pack51EF3List (b2 :: btl') :: m2v2Pack51EF3List (a2 :: atl') ::
                         encodeScriptNum (pack17 (EF3.mul acc (ef3EqBit a b))) :: rest,
                altStack := alt, controlStack := (.loop 3 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
            rw [hBTLsz, b3_encodeNotInt_nat]; simp only [List.length_cons, show ¬(51 * (btl'.length + 1) = 0) by omega, ↓reduceIte]
            exact runsTo_until_continue _ 3 ctrl _ _ rfl hact (by dsimp only; decide) rfl rfl rfl toBool_zero_false
          have hRec := ih (b2 :: btl') (EF3.mul acc (ef3EqBit a b)) (by simp) htlLen
            (by simp [List.length_cons] at hMax ⊢; omega)
            (fun e he => haC e (by simp [he])) (fun e he => hbC e (by simp [he])) (sc_ef3_mul_canon _ _)
          have hCons : m2v2EvalEqList (a :: a2 :: atl') (b :: b2 :: btl') =
              EF3.mul (ef3EqBit a b) (m2v2EvalEqList (a2 :: atl') (b2 :: btl')) := by
            have hEqCan : ∀ u v : EF3, (ef3EqBit u v).canonical := fun _ _ => sc_ef3_add_canon _ _
            unfold m2v2EvalEqList; simp only [List.zip_cons_cons, List.foldl_cons, b3_ef3_one_mul (hEqCan _ _)]
            have hShift : ∀ (ps : List (EF3 × EF3)) (z : EF3), z.canonical →
                ps.foldl (fun a p => EF3.mul a (ef3EqBit p.1 p.2)) z =
                EF3.mul z (ps.foldl (fun a p => EF3.mul a (ef3EqBit p.1 p.2)) EF3.one) := by
              intro ps; induction ps with
              | nil => intro z hz; simp [m2v2_ef3_mul_comm z EF3.one, b3_ef3_one_mul hz]
              | cons p pt ihp =>
                intro z hz; simp only [List.foldl_cons, b3_ef3_one_mul (hEqCan _ _)]
                rw [ihp (EF3.mul z (ef3EqBit p.1 p.2)) (sc_ef3_mul_canon _ _),
                    ihp (ef3EqBit p.1 p.2) (hEqCan _ _), m2v2_ef3_mul_assoc]
            rw [hShift (atl'.zip btl') (EF3.mul (ef3EqBit a b) (ef3EqBit a2 b2)) (sc_ef3_mul_canon _ _),
                hShift (atl'.zip btl') (ef3EqBit a2 b2) (hEqCan _ _), m2v2_ef3_mul_assoc]
          rw [hCons, ← m2v2_ef3_mul_assoc]
          exact rt_cast_cost (by simp [List.length_cons]; omega) (runsTo_trans (runsTo_trans hStep hBack) hRec)

/-- **Certified `m2v2B3FnOps_15` (`id = 0x42`, `EQ_51_PROD`, 37 ops, exact cost `5 + 101*n`):**
    Computes `pack17 (m2v2EvalEqList as bs)` over two `51*n`-byte packed `EF3` buffers (`n ≥ 1`, `51*n ≤ 10000`). -/
theorem cert_m2v2_b3Fn15_EQ_51_PROD :
    FnSpec m2v2B3FnOps_15 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (as bs : List EF3) (rest : List ByteArray),
        as.length ≥ 1 ∧ as.length = bs.length ∧ 51 * as.length ≤ 10000 ∧ cost = 5 + 101 * as.length ∧
        (∀ e ∈ as, e.canonical) ∧ (∀ e ∈ bs, e.canonical) ∧
        sin = m2v2Pack51EF3List bs :: m2v2Pack51EF3List as :: rest ∧
        sout = encodeScriptNum (pack17 (m2v2EvalEqList as bs)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, hAlt, hFn, as, bs, rest, hlen1, hlenEq, hMax, rfl, haC, hbC, rfl, rfl⟩
  subst altOut; subst fnOut
  have hPre : RunsTo 4
      { ops := m2v2B3FnOps_15, ip := 0, codeSep := cs,
        stack := m2v2Pack51EF3List bs :: m2v2Pack51EF3List as :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
      { ops := m2v2B3FnOps_15, ip := 4, codeSep := cs,
        stack := m2v2Pack51EF3List bs :: m2v2Pack51EF3List as :: encodeScriptNum (pack17 EF3.one) :: rest,
        altStack := alt, controlStack := (.loop 3 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
    apply rt_cast_cost (by decide : 1+(1+(1+(1+0))) = 4)
    apply rt_smallInt 1 hact (by decide) rfl
    rw [show (Int.ofNat 1 : Int) = pack17 EF3.one from sc_pack17_one.symm]
    apply rt_rot hact (by decide) rfl
    apply rt_rot hact (by decide) rfl
    exact runsTo_begin _ rfl hact (by dsimp only; decide) rfl
  have hLoop := b3Fn15_loop tx idx cfg hcfg fn htbl cs ctrl hact alt rest as bs EF3.one hlen1 hlenEq hMax haC hbC sc_ef3_one_canon
  have hEqCan : (m2v2EvalEqList as bs).canonical := by
    unfold m2v2EvalEqList
    have hGen : ∀ (ps : List (EF3 × EF3)) (z : EF3), z.canonical → (ps.foldl (fun a p => EF3.mul a (ef3EqBit p.1 p.2)) z).canonical := by
      intro ps; induction ps with
      | nil => intro z hz; exact hz
      | cons p pt ihp => intro z _; exact ihp _ (sc_ef3_mul_canon _ _)
    exact hGen _ _ sc_ef3_one_canon
  have hPost : RunsTo 1
      { ops := m2v2B3FnOps_15, ip := 36, codeSep := cs,
        stack := ByteArray.empty :: ByteArray.empty :: encodeScriptNum (pack17 (EF3.mul EF3.one (m2v2EvalEqList as bs))) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
      { ops := m2v2B3FnOps_15, ip := m2v2B3FnOps_15.size, codeSep := cs,
        stack := encodeScriptNum (pack17 (m2v2EvalEqList as bs)) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
    apply rt_cast_cost (by decide : 1 + 0 = 1)
    apply rt_2drop hact (by decide) rfl
    rw [b3_ef3_one_mul hEqCan]
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

private theorem b3Fn16_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Blob3Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt : List ByteArray) (rest : List ByteArray) :
    ∀ (es : List EF3) (acc : ByteArray),
      es.length ≥ 1 → acc.size + 24 * es.length ≤ 10000 → 51 * es.length ≤ 10000 →
      (∀ e ∈ es, e.canonical) →
      RunsTo (32 * es.length)
        { ops := m2v2B3FnOps_16, ip := 3, codeSep := cs,
          stack := m2v2Pack51EF3List es :: acc :: rest, altStack := alt,
          controlStack := (.loop 2 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
        { ops := m2v2B3FnOps_16, ip := 14, codeSep := cs,
          stack := ByteArray.empty :: (acc ++ m2v2Encode24List es) :: rest, altStack := alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
  have hlk5 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_51
  have hactL : executionIsActive ((.loop 2 false) :: ctrl) = true := by simp [executionIsActive, hact]
  intro es; induction es with
  | nil => intro _ h; simp at h
  | cons e tl ih =>
    intro acc _ hMax hMax51 hC
    have heC := hC e (by simp)
    have heP := b3_pack17_fits51 e heC
    have hTLsz := m2v2Pack51EF3List_size tl (fun x hx => hC x (by simp [hx]))
    have hESz : (m2v2Pack51EF3List (e :: tl)).size = 51 + 51 * tl.length := by
      have := m2v2Pack51EF3List_size (e :: tl) hC; simp [List.length_cons] at this; omega
    have hExL : (m2v2Pack51EF3List (e :: tl)).extract 0 51 = m2v2Pack51EF3 e := by
      dsimp only [m2v2Pack51EF3List]; rw [← heP.2.2.1]; exact m2v2_ba_extract_append_left _ _
    have hExR : (m2v2Pack51EF3List (e :: tl)).extract 51 (m2v2Pack51EF3List (e :: tl)).size = m2v2Pack51EF3List tl := by
      dsimp only [m2v2Pack51EF3List]; rw [← heP.2.2.1]; exact m2v2_ba_extract_append_right _ _
    have hEncSz : (encodeEF3_24 e).size = 24 := encodeEF3_24_size e
    have hStep : RunsTo 31
        { ops := m2v2B3FnOps_16, ip := 3, codeSep := cs,
          stack := m2v2Pack51EF3List (e :: tl) :: acc :: rest, altStack := alt,
          controlStack := (.loop 2 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
        { ops := m2v2B3FnOps_16, ip := 13, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (m2v2Pack51EF3List tl).size == 0) = true then 1 else 0) ::
                   m2v2Pack51EF3List tl :: (acc ++ encodeEF3_24 e) :: rest, altStack := alt,
          controlStack := (.loop 2 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
      apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+((1+21)+(1+(1+(1+(1+0))))))))) = 31)
      apply rt_push (.direct 1) _ hcfg hactL (by decide) rfl (by decide) (by decide); rw [b3_enc_51]
      apply rt_split hcfg hactL (by decide) rfl (fitsNum_small 51 (by decide)) (by omega)
      rw [hExL, hExR]
      apply rt_toAlt hactL (by decide) rfl
      apply rt_bin2num hcfg hactL (by decide) rfl (by change (m2v2Pack51EF3 e).size ≤ 10000; omega)
        (by rw [heP.2.2.2]; exact b3_pack17_fits e heC)
      rw [heP.2.2.2]
      apply rt_smallInt 5 hactL (by decide) rfl
      rw [m2v2_enc_small 5 (by decide) (by decide)]
      apply rt_invoke cert_m2v2_fn51_PK_EF17 hactL (by decide) rfl hlk5 decode_m2v2FnBody_51
        ⟨hcfg, rfl, rfl, rfl, e, _, heC, rfl, rfl⟩
      apply rt_cat hcfg hactL (by decide) rfl (by change (acc ++ encodeEF3_24 e).size ≤ 10000; rw [m2v2_ba_size_append, hEncSz]; simp [List.length_cons] at hMax; omega)
      apply rt_fromAlt hactL (by decide) rfl
      apply rt_size hactL (by decide) rfl
      apply rt_not hcfg hactL (by decide) rfl (fitsNum_small (m2v2Pack51EF3List tl).size (by rw [hTLsz]; simp [List.length_cons] at hMax51; omega))
      exact runsTo_refl _
    cases tl with
    | nil =>
      have hExit : RunsTo 1
          { ops := m2v2B3FnOps_16, ip := 13, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (m2v2Pack51EF3List []).size == 0) = true then 1 else 0) ::
                     m2v2Pack51EF3List [] :: (acc ++ encodeEF3_24 e) :: rest, altStack := alt,
            controlStack := (.loop 2 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
          { ops := m2v2B3FnOps_16, ip := 14, codeSep := cs,
            stack := ByteArray.empty :: (acc ++ m2v2Encode24List [e]) :: rest, altStack := alt,
            controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
        simp only [m2v2Encode24List, b3_ba_append_empty]
        exact runsTo_until_exit _ 2 ctrl _ _ rfl hact (by dsimp only; decide) rfl rfl rfl toBool_one_true
      exact rt_cast_cost (by simp only [List.length_cons, List.length_nil]) (runsTo_trans hStep hExit)
    | cons e2 tl' =>
      have hBack : RunsTo 1
          { ops := m2v2B3FnOps_16, ip := 13, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (m2v2Pack51EF3List (e2 :: tl')).size == 0) = true then 1 else 0) ::
                     m2v2Pack51EF3List (e2 :: tl') :: (acc ++ encodeEF3_24 e) :: rest, altStack := alt,
            controlStack := (.loop 2 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
          { ops := m2v2B3FnOps_16, ip := 3, codeSep := cs,
            stack := m2v2Pack51EF3List (e2 :: tl') :: (acc ++ encodeEF3_24 e) :: rest, altStack := alt,
            controlStack := (.loop 2 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
        rw [hTLsz, b3_encodeNotInt_nat]; simp only [List.length_cons, show ¬(51 * (tl'.length + 1) = 0) by omega, ↓reduceIte]
        exact runsTo_until_continue _ 2 ctrl _ _ rfl hact (by dsimp only; decide) rfl rfl rfl toBool_zero_false
      have hRec := ih (acc ++ encodeEF3_24 e) (by simp)
        (by rw [m2v2_ba_size_append, hEncSz]; simp [List.length_cons] at hMax ⊢; omega)
        (by simp [List.length_cons] at hMax51 ⊢; omega)
        (fun x hx => hC x (by simp [hx]))
      rw [m2v2Encode24List, ← b3_ba_append_assoc]
      exact rt_cast_cost (by simp [List.length_cons]; omega) (runsTo_trans (runsTo_trans hStep hBack) hRec)

/-- **Certified `m2v2B3FnOps_16` (`id = 0x0c`, `PACK51_TO_PACK24`, 15 ops, exact cost `4 + 32*n`):**
    Converts a `51*n`-byte packed `EF3` buffer (`n ≥ 1`, `51*n ≤ 10000`) to `m2v2Encode24List es`. -/
theorem cert_m2v2_b3Fn16_PACK51_TO_PACK24 :
    FnSpec m2v2B3FnOps_16 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (es : List EF3) (rest : List ByteArray),
        es.length ≥ 1 ∧ 51 * es.length ≤ 10000 ∧ cost = 4 + 32 * es.length ∧
        (∀ e ∈ es, e.canonical) ∧
        sin = m2v2Pack51EF3List es :: rest ∧
        sout = m2v2Encode24List es :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, hAlt, hFn, es, rest, hlen1, hMax, rfl, hC, rfl, rfl⟩
  subst altOut; subst fnOut
  have hPre : RunsTo 3
      { ops := m2v2B3FnOps_16, ip := 0, codeSep := cs, stack := m2v2Pack51EF3List es :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
      { ops := m2v2B3FnOps_16, ip := 3, codeSep := cs,
        stack := m2v2Pack51EF3List es :: ByteArray.empty :: rest, altStack := alt,
        controlStack := (.loop 2 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
    apply rt_cast_cost (by decide : 1+(1+(1+0)) = 3)
    apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_swap hact (by decide) rfl
    exact runsTo_begin _ rfl hact (by dsimp only; decide) rfl
  have hLoop := b3Fn16_loop tx idx cfg hcfg fn htbl cs ctrl hact alt rest es ByteArray.empty hlen1
    (by change 0 + 24 * es.length ≤ 10000; omega) hMax hC
  have hPost : RunsTo 1
      { ops := m2v2B3FnOps_16, ip := 14, codeSep := cs,
        stack := ByteArray.empty :: (ByteArray.empty ++ m2v2Encode24List es) :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
      { ops := m2v2B3FnOps_16, ip := m2v2B3FnOps_16.size, codeSep := cs,
        stack := m2v2Encode24List es :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
    apply rt_cast_cost (by decide : 1 + 0 = 1)
    apply rt_drop hact (by decide) rfl
    rw [b3_ba_empty_append]; exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

/-! ## Section 5: GKR4 Sumcheck Loops (`b3Fn17` Deg-9 Round & `b3Fn18` Deg-5 Rounds) -/

private theorem b3Fn17_c0 (i : Nat) (hi : i < 40) :
    m2v2B3FnOps_17[i]'(by rw [m2v2B3FnOps_17_size]; omega) = m2v2B3Fn_17__c0[i]'(by rw [m2v2B3Fn_17__sz_c0]; omega) := by
  simp only [m2v2B3FnOps_17, m2v2B3Fn_17__t0_0]
  rw [Array.getElem_append_left (by rw [Array.size_append, m2v2B3Fn_17__sz_c0, m2v2B3Fn_17__sz_c1]; omega)]
  rw [Array.getElem_append_left (by rw [m2v2B3Fn_17__sz_c0]; omega)]

private theorem b3Fn17_c1 (i : Nat) (hi : i < 40) :
    m2v2B3FnOps_17[40 + i]'(by rw [m2v2B3FnOps_17_size]; omega) = m2v2B3Fn_17__c1[i]'(by rw [m2v2B3Fn_17__sz_c1]; omega) := by
  simp only [m2v2B3FnOps_17, m2v2B3Fn_17__t0_0]
  rw [Array.getElem_append_left (by rw [Array.size_append, m2v2B3Fn_17__sz_c0, m2v2B3Fn_17__sz_c1]; omega)]
  rw [Array.getElem_append_right (by rw [m2v2B3Fn_17__sz_c0]; omega)]
  simp only [m2v2B3Fn_17__sz_c0, Nat.add_sub_cancel_left]

private theorem b3Fn17_c2 (i : Nat) (hi : i < 16) :
    m2v2B3FnOps_17[80 + i]'(by rw [m2v2B3FnOps_17_size]; omega) = m2v2B3Fn_17__c2[i]'(by rw [m2v2B3Fn_17__sz_c2]; omega) := by
  simp only [m2v2B3FnOps_17]
  rw [Array.getElem_append_right (by rw [m2v2B3Fn_17__sz_t0_0]; omega)]
  simp only [m2v2B3Fn_17__sz_t0_0, Nat.add_sub_cancel_left]

def b3ScDeg9InnerAcc (r : EF3) (buf : ByteArray) : Nat → Int × Int → Int × Int
  | 0, acc => acc
  | k + 1, (s, h) =>
    let e := decodeEF3_24 (buf.extract (24 * k) (24 * (k + 1)))
    b3ScDeg9InnerAcc r buf k (s + pack17 e, mulCol17Pk (colsk r) (unpack17 h) + pack17 e)

private theorem b3_b3ScDeg9InnerAcc_props (r : EF3) (hr : r.canonical) (buf : ByteArray) :
    ∀ (k : Nat) (s h : Int) (Ms : Nat),
      24 * k ≤ buf.size →
      (∀ i < k, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) →
      PackedBound Ms s → PackedBound (PNat + 3 * PNat * PNat) h →
      Ms + k * PNat ≤ 256 ^ 17 →
      PackedBound (Ms + k * PNat) (b3ScDeg9InnerAcc r buf k (s, h)).1 ∧
      PackedBound (PNat + 3 * PNat * PNat) (b3ScDeg9InnerAcc r buf k (s, h)).2 ∧
      unpack17 (b3ScDeg9InnerAcc r buf k (s, h)).1 = EF3.add (sumEF3 (decodeEF3List buf k)) (unpack17 s) ∧
      unpack17 (b3ScDeg9InnerAcc r buf k (s, h)).2 = (decodeEF3List buf k).foldr (fun c a => EF3.add c (EF3.mul r a)) (unpack17 h) := by
  intro k; induction k with
  | zero =>
    intro s h Ms _ _ hs hh _
    simp only [b3ScDeg9InnerAcc, Nat.zero_mul, Nat.add_zero, decodeEF3List, sumEF3, List.foldr_nil]
    exact ⟨hs, hh, (m2v2_ef3_zero_add (m2v2_unpack17_canon s)).symm, trivial⟩
  | succ m ih =>
    intro s h Ms hsz hcan hs hh hle
    let e := decodeEF3_24 (buf.extract (24 * m) (24 * (m + 1)))
    have heC : e.canonical := hcan m (by omega)
    have hs'B : PackedBound (Ms + PNat) (s + pack17 e) := sc_packedBound_add hs (pack17_packedBound e heC)
    have hmulB : PackedBound (3 * PNat * PNat) (mulCol17Pk (colsk r) (unpack17 h)) :=
      sc_mulCol17Pk_packedBound r (unpack17 h) hr (m2v2_unpack17_canon h)
    have hh'B : PackedBound (PNat + 3 * PNat * PNat) (mulCol17Pk (colsk r) (unpack17 h) + pack17 e) :=
      sc_packedBound_mono (by omega) (sc_packedBound_add hmulB (pack17_packedBound e heC))
    have hsm : (m + 1) * PNat = m * PNat + PNat := Nat.succ_mul m PNat
    have hrec := ih (s + pack17 e) (mulCol17Pk (colsk r) (unpack17 h) + pack17 e) (Ms + PNat)
      (by omega) (fun i hi => hcan i (by omega)) hs'B hh'B (by omega)
    have hDecSnoc : decodeEF3List buf (m + 1) = decodeEF3List buf m ++ [e] := rfl
    have hSumSnoc : ∀ (xs : List EF3) (x : EF3), x.canonical → sumEF3 (xs ++ [x]) = EF3.add (sumEF3 xs) x := by
      intro xs; induction xs with
      | nil => intro x _; simp only [List.nil_append, sumEF3]; exact m2v2_ef3_add_comm x EF3.zero
      | cons a tl iha => intro x hx; simp only [List.cons_append, sumEF3, iha x hx, m2v2_ef3_add_assoc]
    have hFoldSnoc : ∀ (xs : List EF3) (x z : EF3),
        (xs ++ [x]).foldr (fun c a => EF3.add c (EF3.mul r a)) z =
        xs.foldr (fun c a => EF3.add c (EF3.mul r a)) (EF3.add x (EF3.mul r z)) := by
      intro xs x z; simp [List.foldr_append]
    have hUs' : unpack17 (s + pack17 e) = EF3.add (unpack17 s) e := by
      rw [m2v2_unpack17_add hs (pack17_packedBound e heC) (by omega), sc_unpack17_pack17 heC]
    have hUh' : unpack17 (mulCol17Pk (colsk r) (unpack17 h) + pack17 e) = EF3.add e (EF3.mul r (unpack17 h)) := by
      rw [m2v2_unpack17_add hmulB (pack17_packedBound e heC) (by unfold PNat; decide),
          m2v2_unpack17_mulCol17Pk r _ hr (m2v2_unpack17_canon h), sc_unpack17_pack17 heC,
          m2v2_ef3_add_comm, m2v2_ef3_mul_comm]
    refine ⟨sc_packedBound_mono (by omega) hrec.1, hrec.2.1, ?_, ?_⟩
    · dsimp only [b3ScDeg9InnerAcc]; rw [hrec.2.2.1, hUs', hDecSnoc, hSumSnoc _ _ heC]
      rw [m2v2_ef3_add_comm (unpack17 s) e, ← m2v2_ef3_add_assoc]
    · dsimp only [b3ScDeg9InnerAcc]; rw [hrec.2.2.2, hUh', hDecSnoc, hFoldSnoc]

private theorem b3_scDeg9_p1_algebra (claim p0 : EF3) (sOther : Int)
    (hc : claim.canonical) (h0 : p0.canonical) (hs : PackedBound (1 + 8 * PNat) sOther) :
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
  have hPdef : P = Int.ofNat PNat := by unfold P PNat pGoldilocks; decide
  have hc0 := fpCanon_toNat_lt hc.1; have hc1 := fpCanon_toNat_lt hc.2.1; have hc2 := fpCanon_toNat_lt hc.2.2
  have h00 := fpCanon_toNat_lt h0.1; have h01 := fpCanon_toNat_lt h0.2.1; have h02 := fpCanon_toNat_lt h0.2.2
  let u0 := claim.c0.toNat + 10 * PNat - (s0 + 2 * p0.c0.toNat)
  let u1 := claim.c1.toNat + 10 * PNat - (s1 + 2 * p0.c1.toNat)
  let u2 := claim.c2.toNat + 10 * PNat - (s2 + 2 * p0.c2.toNat)
  have h10P : 10 * P_PACKED = Int.ofNat (10 * PNat + 256 ^ 17 * (10 * PNat + 256 ^ 17 * (10 * PNat))) := by
    unfold P_PACKED PNat P pGoldilocks B136 B272; decide
  have htEq : pack17 claim - (sOther + (pack17 p0 + pack17 p0)) + 10 * P_PACKED =
      Int.ofNat (u0 + 256 ^ 17 * (u1 + 256 ^ 17 * u2)) := by
    rw [b3_pack17_eq_nat claim hc, b3_pack17_eq_nat p0 h0, hsEq, h10P]
    have hnat : ∀ B : Nat,
        (u0 + B * (u1 + B * u2)) + ((s0 + B * (s1 + B * s2)) +
          ((p0.c0.toNat + B * (p0.c1.toNat + B * p0.c2.toNat)) +
           (p0.c0.toNat + B * (p0.c1.toNat + B * p0.c2.toNat)))) =
        (claim.c0.toNat + B * (claim.c1.toNat + B * claim.c2.toNat)) +
        (10 * PNat + B * (10 * PNat + B * (10 * PNat))) := fun B => by
      have ha : u0 + (s0 + (p0.c0.toNat + p0.c0.toNat)) = claim.c0.toNat + 10 * PNat := by dsimp [u0]; omega
      have hb : u1 + (s1 + (p0.c1.toNat + p0.c1.toNat)) = claim.c1.toNat + 10 * PNat := by dsimp [u1]; omega
      have hc' : u2 + (s2 + (p0.c2.toNat + p0.c2.toNat)) = claim.c2.toNat + 10 * PNat := by dsimp [u2]; omega
      simp only [Nat.mul_add]
      have h1 := congrArg (B * ·) hb; simp only [Nat.mul_add] at h1
      have h2 := congrArg (B * B * ·) hc'; simp only [Nat.mul_add, Nat.mul_assoc] at h2
      omega
    have hI := congrArg Int.ofNat (hnat (256 ^ 17))
    simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hI ⊢; omega
  have h2p0B := sc_packedBound_add (pack17_packedBound p0 h0) (pack17_packedBound p0 h0)
  have hsumB := sc_packedBound_add ⟨s0, s1, s2, hs0, hs1, hs2, hsEq⟩ h2p0B
  have htB : PackedBound (11 * PNat) (pack17 claim - (sOther + (pack17 p0 + pack17 p0)) + 10 * P_PACKED) :=
    ⟨u0, u1, u2, by dsimp [u0]; omega, by dsimp [u1]; omega, by dsimp [u2]; omega, htEq⟩
  have hf10P : FitsNum (10 * P_PACKED) := packedBound_fitsNum (M := 11 * PNat) (by unfold PNat; decide)
    ⟨10 * PNat, 10 * PNat, 10 * PNat, by unfold PNat; decide, by unfold PNat; decide, by unfold PNat; decide, h10P⟩
  have hfSub : FitsNum (pack17 claim - (sOther + (pack17 p0 + pack17 p0))) := by
    apply fitsNum_of_natAbs_lt _ 52 (by decide)
    have h1 := b3_packedBound_natAbs_lt (by unfold PNat; decide) (pack17_packedBound claim hc)
    have h2 := b3_packedBound_natAbs_lt (by unfold PNat; decide) hsumB
    have h3 := Int.natAbs_add_le (pack17 claim) (-(sOther + (pack17 p0 + pack17 p0)))
    simp only [Int.natAbs_neg, ← Int.sub_eq_add_neg] at h3
    have hlim : 2 * (128 * 256 ^ 50) < 256 ^ 52 := by decide
    omega
  have htU : unpack17 (pack17 claim - (sOther + (pack17 p0 + pack17 p0)) + 10 * P_PACKED) =
      EF3.sub claim (EF3.add (unpack17 sOther) (EF3.add p0 p0)) := by
    have h11P : 11 * PNat < 256 ^ 17 := by unfold PNat; decide
    have h8P : 1 + 8 * PNat < 256 ^ 17 := by unfold PNat; decide
    rw [htEq, unpack17_of_packed (by dsimp [u0]; omega) (by dsimp [u1]; omega) (by dsimp [u2]; omega),
        hsEq, unpack17_of_packed (by omega) (by omega) (by omega)]
    unfold EF3.sub EF3.add fSub fAdd; simp only [EF3.mk.injEq]
    have hf : ∀ (a b : Int) (s : Nat), 0 ≤ a → 0 ≤ b → s < 1 + 8 * PNat → b.toNat < PNat →
        Int.ofNat (a.toNat + 10 * PNat - (s + 2 * b.toNat)) % P =
        (a - (Int.ofNat s % P + (b + b) % P) % P + P) % P := fun a b s ha hb hs' hb' => by
      have heq : Int.ofNat (a.toNat + 10 * PNat - (s + 2 * b.toNat)) = a - (Int.ofNat s + (b + b)) + 10 * P := by
        simp only [Int.ofNat_eq_natCast]; rw [Int.ofNat_sub (by omega), hPdef]
        have ca := Int.toNat_of_nonneg ha; have cb := Int.toNat_of_nonneg hb
        simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at *; omega
      rw [heq, Int.add_mul_emod_self_right]
      have h1 : (a - (Int.ofNat s % P + (b + b) % P) % P + P) % P =
                (a - (Int.ofNat s % P + (b + b) % P) % P + 1 * P) % P := by apply congrArg (· % P); omega
      rw [h1, Int.add_mul_emod_self_right, Int.sub_emod a ((Int.ofNat s % P + (b + b) % P) % P),
          Int.emod_emod, ← Int.add_emod, ← Int.sub_emod]
    exact ⟨hf _ _ s0 hc.1.1 h0.1.1 hs0 h00, hf _ _ s1 hc.2.1.1 h0.2.1.1 hs1 h01, hf _ _ s2 hc.2.2.1 h0.2.2.1 hs2 h02⟩
  exact ⟨packedBound_fitsNum (by unfold PNat; decide) h2p0B,
         packedBound_fitsNum (by unfold PNat; decide) hsumB,
         hfSub, hf10P, packedBound_fitsNum (by unfold PNat; decide) htB, htB, htU⟩

/-- Inner loop of `b3Fn17` (`ip 30 -> 59`): pops `k` 24-byte chunks from the right, accumulating
    `(sOther, tailH)` via `b3ScDeg9InnerAcc`. -/
private theorem b3Fn17_inner_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Blob3Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (r : EF3) (hrC : r.canonical) (alt : List ByteArray) (rest : List ByteArray) :
    ∀ (k : Nat) (buf : ByteArray) (s h : Int) (Ms : Nat),
      k ≥ 1 → buf.size = 24 * k → buf.size ≤ 10000 →
      (∀ i < k, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) →
      PackedBound Ms s → PackedBound (PNat + 3 * PNat * PNat) h →
      Ms + k * PNat ≤ 128 * 256 ^ 16 →
      RunsTo (86 * k)
        { ops := m2v2B3FnOps_17, ip := 30, codeSep := cs,
          stack := buf :: encodeScriptNum h :: encodeScriptNum s ::
                   encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: rest,
          altStack := alt, controlStack := (.loop 29 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
        { ops := m2v2B3FnOps_17, ip := 59, codeSep := cs,
          stack := ByteArray.empty ::
                   encodeScriptNum (b3ScDeg9InnerAcc r buf k (s, h)).2 ::
                   encodeScriptNum (b3ScDeg9InnerAcc r buf k (s, h)).1 ::
                   encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
  have hlk4 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_50
  have hlk29 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_69
  have hactL : executionIsActive ((.loop 29 false) :: ctrl) = true := by simp [executionIsActive, hact]
  intro k; induction k with
  | zero => intro _ _ _ _ h; omega
  | succ m ih =>
    intro buf s h Ms _ hbufSz hbufMax hCan hsB hhB hMsLim
    let e := decodeEF3_24 (buf.extract (24 * m) (24 * (m + 1)))
    have heC : e.canonical := hCan m (by omega)
    have hPreSz : (buf.extract 0 (24 * m)).size = 24 * m := by rw [ba_size_extract _ 0 (24 * m) (by omega)]; omega
    have hLastSz : (buf.extract (24 * m) (24 * (m + 1))).size = 24 := by
      rw [ba_size_extract _ (24 * m) (24 * (m + 1)) (by omega)]; omega
    have hSub24 : (Int.ofNat buf.size) - Int.ofNat 24 = Int.ofNat (24 * m) := by
      rw [hbufSz]; simp only [Int.ofNat_eq_natCast]; omega
    have hfBufSz : FitsNum (Int.ofNat buf.size) := fitsNum_small buf.size (by omega)
    have hfPreSz : FitsNum (Int.ofNat (24 * m)) := fitsNum_small (24 * m) (by omega)
    have hfS : FitsNum s := packedBound_fitsNum (Nat.le_trans (Nat.le_add_right Ms ((m + 1) * PNat)) hMsLim) hsB
    have hS'B : PackedBound (Ms + PNat) (s + pack17 e) := sc_packedBound_add hsB (pack17_packedBound e heC)
    have hfS' : FitsNum (s + pack17 e) := packedBound_fitsNum (by rw [Nat.add_mul, Nat.one_mul] at hMsLim; omega) hS'B
    rcases hhB with ⟨h0, h1, h2, hh0, hh1, hh2, hhEq⟩
    have hMlim : PNat + 3 * PNat * PNat < 128 * 256 ^ 16 := by unfold PNat; decide
    have hMlim17 : PNat + 3 * PNat * PNat < 256 ^ 17 := by unfold PNat; decide
    have hMulB : PackedBound (3 * PNat * PNat) (mulCol17Pk (colsk r) (unpack17 h)) :=
      sc_mulCol17Pk_packedBound r (unpack17 h) hrC (m2v2_unpack17_canon h)
    have hH'B : PackedBound (PNat + 3 * PNat * PNat) (mulCol17Pk (colsk r) (unpack17 h) + pack17 e) :=
      sc_packedBound_mono (by omega) (sc_packedBound_add hMulB (pack17_packedBound e heC))
    have hfMul : FitsNum (mulCol17Pk (colsk r) (unpack17 h)) := packedBound_fitsNum (by unfold PNat; decide) hMulB
    have hfH' : FitsNum (mulCol17Pk (colsk r) (unpack17 h) + pack17 e) := packedBound_fitsNum (by unfold PNat; decide) hH'B
    have huH : unpack17 h = ⟨Int.ofNat h0 % P, Int.ofNat h1 % P, Int.ofNat h2 % P⟩ := by
      rw [hhEq]; exact unpack17_of_packed (Nat.lt_trans hh0 hMlim17) (Nat.lt_trans hh1 hMlim17) (Nat.lt_trans hh2 hMlim17)
    have hStep : RunsTo 85
        { ops := m2v2B3FnOps_17, ip := 30, codeSep := cs,
          stack := buf :: encodeScriptNum h :: encodeScriptNum s ::
                   encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: rest,
          altStack := alt, controlStack := (.loop 29 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
        { ops := m2v2B3FnOps_17, ip := 58, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (buf.extract 0 (24 * m)).size == 0) = true then 1 else 0) ::
                   buf.extract 0 (24 * m) ::
                   encodeScriptNum (mulCol17Pk (colsk r) (unpack17 h) + pack17 e) ::
                   encodeScriptNum (s + pack17 e) ::
                   encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: rest,
          altStack := alt, controlStack := (.loop 29 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
      apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+((1+30)+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+27)+(1+(1+(1+(1+0))))))))))))))))))))))))))) = 85)
      apply rt_size hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 30 (by decide))
      apply rt_push (.direct 1) _ hcfg hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 31 (by decide)) (by decide) (by decide); rw [m2v2_enc_24]
      apply rt_sub hcfg hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 32 (by decide)) hfBufSz (fitsNum_small 24 (by decide)) (by rw [hSub24]; exact hfPreSz)
      rw [hSub24]
      apply rt_split hcfg hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 33 (by decide)) hfPreSz (by omega)
      rw [hbufSz]
      apply rt_swap hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 34 (by decide))
      apply rt_toAlt hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 35 (by decide))
      apply rt_smallInt 4 hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 36 (by decide))
      rw [m2v2_enc_small 4 (by decide) (by decide)]
      apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 37 (by decide)) hlk4 decode_m2v2FnBody_50
        ⟨hcfg, rfl, rfl, rfl, buf.extract (24 * m) (24 * (m + 1)), _, hLastSz, heC, rfl, rfl⟩
      apply rt_dup hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 38 (by decide))
      apply rt_smallInt 3 hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 39 (by decide))
      apply rt_roll hcfg hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 0 (by decide)) (fitsNum_small 3 (by decide)) rfl
      apply rt_add hcfg hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 1 (by decide)) (b3_pack17_fits e heC) hfS (by rw [Int.add_comm]; exact hfS')
      rw [Int.add_comm (pack17 e) s]
      apply rt_rot hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 2 (by decide))
      apply rt_rot hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 3 (by decide))
      apply rt_smallInt 5 hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 4 (by decide))
      apply rt_pick hcfg hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 5 (by decide)) (fitsNum_small 5 (by decide)) rfl
      apply rt_smallInt 5 hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 6 (by decide))
      apply rt_pick hcfg hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 7 (by decide)) (fitsNum_small 5 (by decide)) rfl
      apply rt_smallInt 5 hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 8 (by decide))
      apply rt_pick hcfg hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 9 (by decide)) (fitsNum_small 5 (by decide)) rfl
      apply rt_smallInt 4 hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 10 (by decide))
      apply rt_roll hcfg hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 11 (by decide)) (fitsNum_small 4 (by decide)) rfl
      apply rt_push (.direct 1) _ hcfg hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 12 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn69_MUL_COL17_PK hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 13 (by decide)) hlk29 decode_m2v2FnBody_69
        ⟨hcfg, rfl, rfl, rfl, r, h0, h1, h2, _, hrC, Nat.lt_trans hh0 hMlim, Nat.lt_trans hh1 hMlim, Nat.lt_trans hh2 hMlim,
         by rw [hhEq], by rw [← huH]⟩
      apply rt_add hcfg hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 14 (by decide)) (b3_pack17_fits e heC) hfMul (by rw [Int.add_comm]; exact hfH')
      rw [Int.add_comm (pack17 e) _]
      apply rt_fromAlt hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 15 (by decide))
      apply rt_size hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 16 (by decide))
      apply rt_not hcfg hactL (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 17 (by decide))
        (by change FitsNum (Int.ofNat (buf.extract 0 (24 * m)).size); rw [hPreSz]; exact hfPreSz)
      exact runsTo_refl _
    have hAccStep : b3ScDeg9InnerAcc r buf (m + 1) (s, h) =
        b3ScDeg9InnerAcc r (buf.extract 0 (24 * m)) m (s + pack17 e, mulCol17Pk (colsk r) (unpack17 h) + pack17 e) := by
      have hGen : ∀ (n : Nat) (b1 b2 : ByteArray) (p : Int × Int),
          (∀ j < n, b1.extract (24 * j) (24 * (j + 1)) = b2.extract (24 * j) (24 * (j + 1))) →
          b3ScDeg9InnerAcc r b1 n p = b3ScDeg9InnerAcc r b2 n p := by
        intro n; induction n with
        | zero => intros; rfl
        | succ n' ihn =>
          intro b1 b2 p hEq; unfold b3ScDeg9InnerAcc
          rw [hEq n' (by omega)]
          exact ihn b1 b2 _ (fun j hj => hEq j (by omega))
      conv => lhs; unfold b3ScDeg9InnerAcc
      exact hGen m buf (buf.extract 0 (24 * m)) _ (fun j hj => by
        have h := m2v2_ba_extract_shift buf 0 (24 * m) (24 * j) (24 * (j + 1)) (by omega) (by omega) (by omega)
        simp only [Nat.zero_add] at h; exact h.symm)
    cases m with
    | zero =>
      have hEmp : buf.extract 0 0 = ByteArray.empty := by
        apply ba_ext; have : (buf.extract 0 0).data.size = 0 := hPreSz
        exact Array.eq_empty_of_size_eq_zero this
      have hExit : RunsTo 1
          { ops := m2v2B3FnOps_17, ip := 58, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (buf.extract 0 0).size == 0) = true then 1 else 0) ::
                     buf.extract 0 0 ::
                     encodeScriptNum (mulCol17Pk (colsk r) (unpack17 h) + pack17 e) ::
                     encodeScriptNum (s + pack17 e) ::
                     encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: rest,
            altStack := alt, controlStack := (.loop 29 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
          { ops := m2v2B3FnOps_17, ip := 59, codeSep := cs,
            stack := ByteArray.empty ::
                     encodeScriptNum (b3ScDeg9InnerAcc r buf 1 (s, h)).2 ::
                     encodeScriptNum (b3ScDeg9InnerAcc r buf 1 (s, h)).1 ::
                     encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: rest,
            altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
        rw [hPreSz, b3_encodeNotInt_nat]; simp only [↓reduceIte, hEmp, hAccStep, b3ScDeg9InnerAcc]
        exact runsTo_until_exit _ 29 ctrl _ _ rfl hact (by dsimp only; rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 18 (by decide)) rfl rfl toBool_one_true
      exact rt_cast_cost (by omega) (runsTo_trans hStep hExit)
    | succ m' =>
      have hPreCan : ∀ i < m' + 1, (decodeEF3_24 ((buf.extract 0 (24 * (m' + 1))).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
        have h := m2v2_ba_extract_shift buf 0 (24 * (m' + 1)) (24 * i) (24 * (i + 1)) (by omega) (by omega) (by omega)
        simp only [Nat.zero_add] at h; rw [h]; exact hCan i (by omega)
      have hBack : RunsTo 1
          { ops := m2v2B3FnOps_17, ip := 58, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (buf.extract 0 (24 * (m' + 1))).size == 0) = true then 1 else 0) ::
                     buf.extract 0 (24 * (m' + 1)) ::
                     encodeScriptNum (mulCol17Pk (colsk r) (unpack17 h) + pack17 e) ::
                     encodeScriptNum (s + pack17 e) ::
                     encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: rest,
            altStack := alt, controlStack := (.loop 29 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
          { ops := m2v2B3FnOps_17, ip := 30, codeSep := cs,
            stack := buf.extract 0 (24 * (m' + 1)) ::
                     encodeScriptNum (mulCol17Pk (colsk r) (unpack17 h) + pack17 e) ::
                     encodeScriptNum (s + pack17 e) ::
                     encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: rest,
            altStack := alt, controlStack := (.loop 29 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
        rw [hPreSz, b3_encodeNotInt_nat]; simp only [show ¬(24 * (m' + 1) = 0) by omega, ↓reduceIte]
        exact runsTo_until_continue _ 29 ctrl _ _ rfl hact (by dsimp only; rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 18 (by decide)) rfl rfl toBool_zero_false
      have hRec := ih (buf.extract 0 (24 * (m' + 1))) (s + pack17 e) (mulCol17Pk (colsk r) (unpack17 h) + pack17 e)
        (Ms + PNat) (by omega) hPreSz (by omega) hPreCan hS'B hH'B
        (by rw [Nat.add_mul, Nat.one_mul] at hMsLim; omega)
      rw [hAccStep]
      exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hStep hBack) hRec)

/-- **Certified `m2v2B3FnOps_17` (`id = 0x3d`, `SC_DEG9_ROUND`, 96 ops, exact cost `948 + 47*(k+1)`):**
    Executes one degree-9 GKR4 sumcheck round on `poly` (`216 B = 9 × 24 B`), observing `poly`,
    squeezing `r`, checking `g(0) + g(1) = claim` implicitly via `c1`, and returning `r :: nextClaim :: st1`. -/
theorem cert_m2v2_b3Fn17_SC_DEG9_ROUND :
    FnSpec m2v2B3FnOps_17 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (poly st : ByteArray) (claim : EF3) (rest : List ByteArray),
        st.size = 32 ∧ poly.size = 216 ∧ claim.canonical ∧
        (∀ i < 9, (decodeEF3_24 (poly.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        let stObs := Sha256.sha256 (st ++ ByteArray.mk #[0x00] ++ poly)
        SqzAcceptsAt k stObs ∧
        cost = 948 + 47 * (k + 1) ∧
        let (st1, r) := sqzEfIter k stObs
        let nextClaim := m2v2Gkr4Deg9Eval claim (m2v2DecodeEF3Slice poly 0 9) r
        sin = poly :: encodeScriptNum (pack17 claim) :: st :: rest ∧
        sout = encodeScriptNum (pack17 r) :: encodeScriptNum (pack17 nextClaim) :: st1 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, hAlt, hFn, k, poly, st, claim, rest, hstSz, hpolySz, hclC, hCan, hSqz, rfl, rfl, rfl⟩
  subst altOut; subst fnOut
  have hlk32 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_64
  have hlk6 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_52
  have hlk7 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_53
  have hlk4 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_50
  have hlk29 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_69
  have hlk1 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_47
  let stObs := Sha256.sha256 (st ++ ByteArray.mk #[0x00] ++ poly)
  have hObsSz : stObs.size = 32 := sha256_size _
  let st1 := (sqzEfIter k stObs).1
  let r := (sqzEfIter k stObs).2
  have hrC : r.canonical := sqzEfIter_canonical k stObs hSqz
  let c0 := decodeEF3_24 (poly.extract 0 24)
  have hc0C : c0.canonical := hCan 0 (by decide)
  have hc0Sz : (poly.extract 0 24).size = 24 := by rw [ba_size_extract _ 0 24 (by omega)]; omega
  let buf8 := poly.extract 24 216
  have hbuf8Sz : buf8.size = 192 := by dsimp [buf8]; rw [ba_size_extract _ 24 216 (by omega)]; omega
  have hbuf8Can : ∀ i < 8, (decodeEF3_24 (buf8.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    dsimp [buf8]; rw [m2v2_ba_extract_shift poly 24 192 (24 * i) (24 * (i + 1)) (by omega) (by omega) (by omega)]
    rw [show 24 + 24 * i = 24 * (i + 1) by omega, show 24 + 24 * (i + 1) = 24 * (i + 1 + 1) by omega]
    exact hCan (i + 1) (by omega)
  -- Phase 1: ops 0..30 (observe, squeeze r, UNPK_SK, COLSK, unpack c0, begin loop)
  have hP1 : RunsTo (123 + 47 * (k + 1))
      { ops := m2v2B3FnOps_17, ip := 0, codeSep := cs,
        stack := poly :: encodeScriptNum (pack17 claim) :: st :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
      { ops := m2v2B3FnOps_17, ip := 30, codeSep := cs,
        stack := buf8 :: encodeScriptNum 0 :: encodeScriptNum 0 ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 encodeScriptNum (pack17 claim) :: rest,
        altStack := encodeScriptNum (pack17 c0) :: encodeScriptNum (pack17 r) :: st1 :: alt,
        controlStack := (.loop 29 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
    apply rt_cast_cost (by omega : 1+(1+(1+(1+(1+(1+(1+(1+(1+((1+(1+47*(k+1)))+(1+(1+(1+(1+(1+((1+19)+(1+((1+43)+(1+(1+(1+(1+(1+(1+((1+30)+(1+(1+(1+(1+1)))))))))))))))))))))))))))) = 123 + 47 * (k + 1))
    apply rt_smallInt 2 hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 0 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 1 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 2 (by decide)) (by decide) (by decide)
    apply rt_cat hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 3 (by decide))
      (by change (st ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [m2v2_ba_size_append, hstSz]; decide)
    apply rt_smallInt 1 hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 4 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 5 (by decide)) (fitsNum_small 1 (by decide)) rfl
    apply rt_cat hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 6 (by decide))
      (by change (st ++ ByteArray.mk #[0x00] ++ poly).size ≤ 10000; rw [m2v2_ba_size_append, m2v2_ba_size_append, hstSz, hpolySz]; decide)
    apply rt_sha256 hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 7 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 8 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn64_SQZ_EF_PK17 hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 9 (by decide)) hlk32 decode_m2v2FnBody_64
      ⟨hcfg, rfl, rfl, k, stObs, _, hObsSz, hSqz, rfl, rfl, rfl⟩
    apply rt_swap hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 10 (by decide))
    apply rt_toAlt hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 11 (by decide))
    apply rt_dup hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 12 (by decide))
    apply rt_toAlt hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 13 (by decide))
    apply rt_smallInt 6 hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 14 (by decide))
    rw [m2v2_enc_small 6 (by decide) (by decide)]
    rcases pack17_packedBound r hrC with ⟨r0, r1, r2, hr0, hr1, hr2, hrEq⟩
    have hPlim : PNat < 128 * 256 ^ 16 := by unfold PNat; decide
    have hPlim17 : PNat < 256 ^ 17 := by unfold PNat; decide
    have hr0Eq : Int.ofNat r0 % P = r.c0 := by
      have hu := unpack17_of_packed (Nat.lt_trans hr0 hPlim17) (Nat.lt_trans hr1 hPlim17) (Nat.lt_trans hr2 hPlim17)
      rw [← hrEq, sc_unpack17_pack17 hrC] at hu; exact (congrArg EF3.c0 hu).symm
    have hr1Eq : Int.ofNat r1 % P = r.c1 := by
      have hu := unpack17_of_packed (Nat.lt_trans hr0 hPlim17) (Nat.lt_trans hr1 hPlim17) (Nat.lt_trans hr2 hPlim17)
      rw [← hrEq, sc_unpack17_pack17 hrC] at hu; exact (congrArg EF3.c1 hu).symm
    have hr2Eq : Int.ofNat r2 % P = r.c2 := by
      have hu := unpack17_of_packed (Nat.lt_trans hr0 hPlim17) (Nat.lt_trans hr1 hPlim17) (Nat.lt_trans hr2 hPlim17)
      rw [← hrEq, sc_unpack17_pack17 hrC] at hu; exact (congrArg EF3.c2 hu).symm
    apply rt_invoke cert_m2v2_fn52_UNPK_SK hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 15 (by decide)) hlk6 decode_m2v2FnBody_52
      ⟨hcfg, rfl, rfl, rfl, r0, r1, r2, _, Nat.lt_trans hr0 hPlim, Nat.lt_trans hr1 hPlim, Nat.lt_trans hr2 hPlim,
       by rw [hrEq], by rw [hr0Eq, hr1Eq, hr2Eq]⟩
    apply rt_smallInt 7 hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 16 (by decide))
    rw [m2v2_enc_small 7 (by decide) (by decide)]
    apply rt_invoke cert_m2v2_fn53_COLSK hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 17 (by decide)) hlk7 decode_m2v2FnBody_53
      ⟨hcfg, rfl, rfl, rfl, r, _, hrC, rfl, rfl⟩
    apply rt_smallInt 3 hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 18 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 19 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 20 (by decide)) (by decide) (by decide); rw [m2v2_enc_24]
    apply rt_split hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 21 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
    rw [hpolySz]
    apply rt_swap hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 22 (by decide))
    apply rt_smallInt 4 hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 23 (by decide))
    rw [m2v2_enc_small 4 (by decide) (by decide)]
    apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 24 (by decide)) hlk4 decode_m2v2FnBody_50
      ⟨hcfg, rfl, rfl, rfl, poly.extract 0 24, _, hc0Sz, hc0C, rfl, rfl⟩
    apply rt_toAlt hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 25 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 26 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 27 (by decide)) (by decide) (by decide)
    apply rt_rot hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 28 (by decide))
    exact runsTo_begin _ rfl hact (by dsimp only; rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c0 29 (by decide))
  -- Phase 2: inner loop (8 iterations, cost 86*8 = 688)
  have hP2 := b3Fn17_inner_loop tx idx cfg hcfg fn htbl cs ctrl hact r hrC
    (encodeScriptNum (pack17 c0) :: encodeScriptNum (pack17 r) :: st1 :: alt)
    (encodeScriptNum (pack17 claim) :: rest) 8 buf8 0 0 1 (by decide) hbuf8Sz (by omega) hbuf8Can
    (sc_packedBound_zero 1 (by decide))
    (sc_packedBound_zero _ (by unfold PNat; decide))
    (by unfold PNat; decide)
  -- Phase 3: ops 59..96 (compute c1, final two Horner steps, return r :: nextClaim :: st1)
  have hProps := b3_b3ScDeg9InnerAcc_props r hrC buf8 8 0 0 1 (by omega) hbuf8Can
    (sc_packedBound_zero 1 (by decide))
    (sc_packedBound_zero _ (by unfold PNat; decide))
    (by unfold PNat; decide)
  let sOther := (b3ScDeg9InnerAcc r buf8 8 (0, 0)).1
  let hTail := (b3ScDeg9InnerAcc r buf8 8 (0, 0)).2
  have hsOtherB : PackedBound (1 + 8 * PNat) sOther := hProps.1
  have hhTailB : PackedBound (PNat + 3 * PNat * PNat) hTail := hProps.2.1
  have hP1Alg := b3_scDeg9_p1_algebra claim c0 sOther hclC hc0C hsOtherB
  let p1 := EF3.sub claim (EF3.add (unpack17 sOther) (EF3.add c0 c0))
  have hp1C : p1.canonical := sc_ef3_sub_canon _ _
  rcases hhTailB with ⟨h0, h1, h2, hh0, hh1, hh2, hhEq⟩
  have hMlim : PNat + 3 * PNat * PNat < 128 * 256 ^ 16 := by unfold PNat; decide
  have hMlim17 : PNat + 3 * PNat * PNat < 256 ^ 17 := by unfold PNat; decide
  have huH : unpack17 hTail = ⟨Int.ofNat h0 % P, Int.ofNat h1 % P, Int.ofNat h2 % P⟩ := by
    rw [hhEq]; exact unpack17_of_packed (Nat.lt_trans hh0 hMlim17) (Nat.lt_trans hh1 hMlim17) (Nat.lt_trans hh2 hMlim17)
  have hMul1B := sc_mulCol17Pk_packedBound r (unpack17 hTail) hrC (m2v2_unpack17_canon hTail)
  have hM1B := sc_packedBound_add (pack17_packedBound p1 hp1C) hMul1B
  rcases hM1B with ⟨m0, m1, m2, hm0, hm1, hm2, hmEq⟩
  have huM1 : unpack17 (pack17 p1 + mulCol17Pk (colsk r) (unpack17 hTail)) =
      ⟨Int.ofNat m0 % P, Int.ofNat m1 % P, Int.ofNat m2 % P⟩ := by
    rw [hmEq]; exact unpack17_of_packed (Nat.lt_trans hm0 hMlim17) (Nat.lt_trans hm1 hMlim17) (Nat.lt_trans hm2 hMlim17)
  have hMul2B := sc_mulCol17Pk_packedBound r (unpack17 (pack17 p1 + mulCol17Pk (colsk r) (unpack17 hTail))) hrC (m2v2_unpack17_canon _)
  have hFinB := sc_packedBound_add hMul2B (pack17_packedBound c0 hc0C)
  have hFinLim : 3 * PNat * PNat + PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have hFinU : unpack17 (mulCol17Pk (colsk r) (unpack17 (pack17 p1 + mulCol17Pk (colsk r) (unpack17 hTail))) + pack17 c0) =
      m2v2Gkr4Deg9Eval claim (m2v2DecodeEF3Slice poly 0 9) r := by
    have hSlice9 : m2v2DecodeEF3Slice poly 0 9 = c0 :: decodeEF3List buf8 8 := by
      have hGen : ∀ (b : ByteArray) (n : Nat), decodeEF3List b n = m2v2DecodeEF3Slice b 0 n := by
        intro b n; induction n with
        | zero => rfl
        | succ n' ih =>
          change decodeEF3List b n' ++ [decodeEF3_24 (b.extract (24 * n') (24 * (n' + 1)))] = m2v2DecodeEF3Slice b 0 (n' + 1)
          rw [ih]; unfold m2v2DecodeEF3Slice; rw [List.range_succ, List.map_append]; simp
      rw [hGen]
      unfold m2v2DecodeEF3Slice
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      apply congrArg (List.cons _)
      apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj; dsimp only [Function.comp, buf8]
      have hsh := m2v2_ba_extract_shift poly 24 192 (24 * j) (24 * (j + 1)) (by omega) (by omega) (by omega)
      simp only [Nat.zero_add] at hsh ⊢
      rw [hsh, show 24 + 24 * j = 24 * (j + 1) by omega, show 24 + 24 * (j + 1) = 24 * (j + 1 + 1) by omega]
    have hSumEq : sumEF3 (decodeEF3List buf8 8) = (decodeEF3List buf8 8).foldr EF3.add EF3.zero := by
      have hG : ∀ (xs : List EF3), sumEF3 xs = xs.foldr EF3.add EF3.zero := by
        intro xs; induction xs with | nil => rfl | cons a tl ih => simp [sumEF3, ih]
      exact hG _
    have hU1 : unpack17 sOther = (decodeEF3List buf8 8).foldr EF3.add EF3.zero := by
      have h := hProps.2.2.1; rw [sc_unpack17_zero, m2v2_ef3_add_comm, m2v2_ef3_zero_add] at h
      · rw [← hSumEq]; exact h
      · have hSC : ∀ xs : List EF3, (sumEF3 xs).canonical := by
          intro xs; induction xs with | nil => exact sc_ef3_zero_canon | cons _ _ _ => exact sc_ef3_add_canon _ _
        exact hSC _
    have hU2 : unpack17 hTail = (decodeEF3List buf8 8).foldr (fun c a => EF3.add c (EF3.mul r a)) EF3.zero := by
      have h := hProps.2.2.2; rw [sc_unpack17_zero] at h; exact h
    rw [m2v2_unpack17_add hMul2B (pack17_packedBound c0 hc0C) (by unfold PNat; decide),
        m2v2_unpack17_mulCol17Pk r _ hrC (m2v2_unpack17_canon _), sc_unpack17_pack17 hc0C,
        m2v2_unpack17_add (pack17_packedBound p1 hp1C) hMul1B (by unfold PNat; decide),
        sc_unpack17_pack17 hp1C, m2v2_unpack17_mulCol17Pk r _ hrC (m2v2_unpack17_canon _),
        m2v2_ef3_add_comm]
    unfold m2v2Gkr4Deg9Eval; rw [hSlice9]; simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, List.drop_succ_cons, List.drop_zero]
    rw [← hU1, ← hU2, m2v2_ef3_mul_comm _ r, m2v2_ef3_mul_comm _ r]
  have hP3 : RunsTo 137
      { ops := m2v2B3FnOps_17, ip := 59, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum hTail :: encodeScriptNum sOther ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 encodeScriptNum (pack17 claim) :: rest,
        altStack := encodeScriptNum (pack17 c0) :: encodeScriptNum (pack17 r) :: st1 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
      { ops := m2v2B3FnOps_17, ip := m2v2B3FnOps_17.size, codeSep := cs,
        stack := encodeScriptNum (pack17 r) ::
                 encodeScriptNum (pack17 (m2v2Gkr4Deg9Eval claim (m2v2DecodeEF3Slice poly 0 9) r)) :: st1 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
    apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+23)+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+27)+(1+(1+((1+27)+(1+(1+(1+((1+23)+(1+(1+(1+(1+0)))))))))))))))))))))))))))))))))))) = 137)
    apply rt_drop hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 19 (by decide))
    apply rt_swap hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 20 (by decide))
    apply rt_fromAlt hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 21 (by decide))
    apply rt_dup hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 22 (by decide))
    apply rt_toAlt hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 23 (by decide))
    apply rt_dup hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 24 (by decide))
    apply rt_add hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 25 (by decide)) (b3_pack17_fits c0 hc0C) (b3_pack17_fits c0 hc0C) hP1Alg.1
    apply rt_add hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 26 (by decide)) (packedBound_fitsNum (by unfold PNat; decide) hsOtherB) hP1Alg.1 hP1Alg.2.1
    apply rt_smallInt 5 hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 27 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 28 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_swap hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 29 (by decide))
    apply rt_sub hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 30 (by decide)) (b3_pack17_fits claim hclC) hP1Alg.2.1 hP1Alg.2.2.1
    apply rt_push (.direct 43) _ hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 31 (by decide)) (by decide) (by decide)
    rw [b3_p10Bytes_eq]
    apply rt_add hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 32 (by decide)) hP1Alg.2.2.1 hP1Alg.2.2.2.1 hP1Alg.2.2.2.2.1
    apply rt_smallInt 1 hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 33 (by decide))
    rw [m2v2_enc_small 1 (by decide) (by decide)]
    apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 34 (by decide)) hlk1 decode_m2v2FnBody_47
      ⟨hcfg, rfl, rfl, rfl, _, _, sc_packedBound_mono (by unfold PNat; decide) hP1Alg.2.2.2.2.2.1, rfl,
       by rw [hP1Alg.2.2.2.2.2.2]⟩
    apply rt_smallInt 4 hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 35 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 36 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_smallInt 4 hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 37 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 38 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_smallInt 4 hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c1 39 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c2 0 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_smallInt 4 hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c2 1 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c2 2 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c2 3 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn69_MUL_COL17_PK hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c2 4 (by decide)) hlk29 decode_m2v2FnBody_69
      ⟨hcfg, rfl, rfl, rfl, r, h0, h1, h2, _, hrC, Nat.lt_trans hh0 hMlim, Nat.lt_trans hh1 hMlim, Nat.lt_trans hh2 hMlim,
       by rw [hhEq], by rw [← huH]⟩
    apply rt_add hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c2 5 (by decide)) (b3_pack17_fits p1 hp1C)
      (packedBound_fitsNum (by unfold PNat; decide) hMul1B)
      (packedBound_fitsNum (by unfold PNat; decide) ⟨m0, m1, m2, hm0, hm1, hm2, hmEq⟩)
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c2 6 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn69_MUL_COL17_PK hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c2 7 (by decide)) hlk29 decode_m2v2FnBody_69
      ⟨hcfg, rfl, rfl, rfl, r, m0, m1, m2, _, hrC, Nat.lt_trans hm0 hMlim, Nat.lt_trans hm1 hMlim, Nat.lt_trans hm2 hMlim,
       by rw [hmEq], by rw [← huM1]⟩
    apply rt_fromAlt hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c2 8 (by decide))
    apply rt_add hcfg hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c2 9 (by decide))
      (packedBound_fitsNum (by unfold PNat; decide) hMul2B) (b3_pack17_fits c0 hc0C)
      (packedBound_fitsNum hFinLim hFinB)
    apply rt_smallInt 1 hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c2 10 (by decide))
    rw [m2v2_enc_small 1 (by decide) (by decide)]
    apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c2 11 (by decide)) hlk1 decode_m2v2FnBody_47
      ⟨hcfg, rfl, rfl, rfl, _, rest, sc_packedBound_mono hFinLim hFinB, rfl, by rw [hFinU]⟩
    apply rt_fromAlt hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c2 12 (by decide))
    apply rt_fromAlt hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c2 13 (by decide))
    apply rt_rot hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c2 14 (by decide))
    apply rt_rot hact (by rw [m2v2B3FnOps_17_size]; omega) (b3Fn17_c2 15 (by decide))
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hP1 hP2) hP3)

/-! ### `b3Fn18` (`id = 0x41`, `SC_DEG5_ROUNDS`, 133 ops, 1 loop) -/

private theorem b3Fn18_c0 (i : Nat) (hi : i < 40) :
    m2v2B3FnOps_18[i]'(by rw [m2v2B3FnOps_18_size]; omega) = m2v2B3Fn_18__c0[i]'(by rw [m2v2B3Fn_18__sz_c0]; omega) := by
  simp only [m2v2B3FnOps_18, m2v2B3Fn_18__t0_0]
  rw [Array.getElem_append_left (by rw [Array.size_append, m2v2B3Fn_18__sz_c0, m2v2B3Fn_18__sz_c1]; omega)]
  rw [Array.getElem_append_left (by rw [m2v2B3Fn_18__sz_c0]; omega)]

private theorem b3Fn18_c1 (i : Nat) (hi : i < 40) :
    m2v2B3FnOps_18[40 + i]'(by rw [m2v2B3FnOps_18_size]; omega) = m2v2B3Fn_18__c1[i]'(by rw [m2v2B3Fn_18__sz_c1]; omega) := by
  simp only [m2v2B3FnOps_18, m2v2B3Fn_18__t0_0]
  rw [Array.getElem_append_left (by rw [Array.size_append, m2v2B3Fn_18__sz_c0, m2v2B3Fn_18__sz_c1]; omega)]
  rw [Array.getElem_append_right (by rw [m2v2B3Fn_18__sz_c0]; omega)]
  simp only [m2v2B3Fn_18__sz_c0, Nat.add_sub_cancel_left]

private theorem b3Fn18_c2 (i : Nat) (hi : i < 40) :
    m2v2B3FnOps_18[80 + i]'(by rw [m2v2B3FnOps_18_size]; omega) = m2v2B3Fn_18__c2[i]'(by rw [m2v2B3Fn_18__sz_c2]; omega) := by
  simp only [m2v2B3FnOps_18, m2v2B3Fn_18__t0_1]
  rw [Array.getElem_append_right (by rw [m2v2B3Fn_18__sz_t0_0]; omega)]
  simp only [m2v2B3Fn_18__sz_t0_0, Nat.add_sub_cancel_left]
  rw [Array.getElem_append_left (by rw [m2v2B3Fn_18__sz_c2]; omega)]

private theorem b3Fn18_c3 (i : Nat) (hi : i < 13) :
    m2v2B3FnOps_18[120 + i]'(by rw [m2v2B3FnOps_18_size]; omega) = m2v2B3Fn_18__c3[i]'(by rw [m2v2B3Fn_18__sz_c3]; omega) := by
  simp only [m2v2B3FnOps_18, m2v2B3Fn_18__t0_1]
  rw [Array.getElem_append_right (by rw [m2v2B3Fn_18__sz_t0_0]; omega)]
  simp only [m2v2B3Fn_18__sz_t0_0, Nat.add_sub_cancel_left]
  rw [Array.getElem_append_right (by rw [m2v2B3Fn_18__sz_c2]; omega)]
  simp only [m2v2B3Fn_18__sz_c2]; congr 1; omega

private theorem b3_deg5_c1_alg (claim c0 c2 c3 c4 c5 : EF3)
    (hcl : claim.canonical) (h0 : c0.canonical) (h2 : c2.canonical) (h3 : c3.canonical) (h4 : c4.canonical) (h5 : c5.canonical) :
    let s1 := pack17 c4 + pack17 c5
    let s2 := s1 + pack17 c3
    let s3 := s2 + pack17 c2
    let s4 := s3 + (pack17 c0 + pack17 c0)
    let t := pack17 claim - s4 + 6 * P_PACKED
    FitsNum s1 ∧ FitsNum s2 ∧ FitsNum s3 ∧ FitsNum (pack17 c0 + pack17 c0) ∧ FitsNum s4 ∧
    FitsNum (pack17 claim - s4) ∧ FitsNum (6 * P_PACKED) ∧ FitsNum t ∧
    PackedBound (7 * PNat) t ∧
    unpack17 t = EF3.sub claim (EF3.add (EF3.add (EF3.add (EF3.add c4 c5) c3) c2) (EF3.add c0 c0)) := by
  have hb0 := pack17_packedBound c0 h0
  have hb2 := pack17_packedBound c2 h2
  have hb3 := pack17_packedBound c3 h3
  have hb4 := pack17_packedBound c4 h4
  have hb5 := pack17_packedBound c5 h5
  have hs1B := sc_packedBound_add hb4 hb5
  have hs2B := sc_packedBound_add hs1B hb3
  have hs3B := sc_packedBound_add hs2B hb2
  have h2c0B := sc_packedBound_add hb0 hb0
  have hs4B := sc_packedBound_add hs3B h2c0B
  have hPdef : P = Int.ofNat PNat := by unfold P PNat pGoldilocks; decide
  have h6P : 6 * P_PACKED = Int.ofNat (6 * PNat + 256 ^ 17 * (6 * PNat + 256 ^ 17 * (6 * PNat))) := by
    unfold P_PACKED PNat P pGoldilocks B136 B272; decide
  have hs4B6 : PackedBound (6 * PNat) (pack17 c4 + pack17 c5 + pack17 c3 + pack17 c2 + (pack17 c0 + pack17 c0)) :=
    sc_packedBound_mono (by omega) hs4B
  rcases hs4B6 with ⟨u0, u1, u2, hu0, hu1, hu2, huEq⟩
  have hcl0 := fpCanon_toNat_lt hcl.1; have hcl1 := fpCanon_toNat_lt hcl.2.1; have hcl2 := fpCanon_toNat_lt hcl.2.2
  let t0 := claim.c0.toNat + 6 * PNat - u0
  let t1 := claim.c1.toNat + 6 * PNat - u1
  let t2 := claim.c2.toNat + 6 * PNat - u2
  have htEq : pack17 claim - (pack17 c4 + pack17 c5 + pack17 c3 + pack17 c2 + (pack17 c0 + pack17 c0)) + 6 * P_PACKED =
      Int.ofNat (t0 + 256 ^ 17 * (t1 + 256 ^ 17 * t2)) := by
    rw [b3_pack17_eq_nat claim hcl, huEq, h6P]
    have hnat : ∀ B : Nat,
        (t0 + B * (t1 + B * t2)) + (u0 + B * (u1 + B * u2)) =
        (claim.c0.toNat + B * (claim.c1.toNat + B * claim.c2.toNat)) +
        (6 * PNat + B * (6 * PNat + B * (6 * PNat))) := fun B => by
      have s0 : t0 + u0 = claim.c0.toNat + 6 * PNat := by dsimp [t0]; omega
      have s1 : t1 + u1 = claim.c1.toNat + 6 * PNat := by dsimp [t1]; omega
      have s2 : t2 + u2 = claim.c2.toNat + 6 * PNat := by dsimp [t2]; omega
      simp only [Nat.mul_add]
      have h1 := congrArg (B * ·) s1; simp only [Nat.mul_add] at h1
      have h2 := congrArg (B * B * ·) s2; simp only [Nat.mul_add, Nat.mul_assoc] at h2
      omega
    have hI := congrArg Int.ofNat (hnat (256 ^ 17))
    simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hI ⊢; omega
  have htB : PackedBound (7 * PNat) (pack17 claim - (pack17 c4 + pack17 c5 + pack17 c3 + pack17 c2 + (pack17 c0 + pack17 c0)) + 6 * P_PACKED) :=
    ⟨t0, t1, t2, by dsimp [t0]; omega, by dsimp [t1]; omega, by dsimp [t2]; omega, htEq⟩
  have hf6P : FitsNum (6 * P_PACKED) := packedBound_fitsNum (M := 7 * PNat) (by unfold PNat; decide)
    ⟨6 * PNat, 6 * PNat, 6 * PNat, by unfold PNat; decide, by unfold PNat; decide, by unfold PNat; decide, h6P⟩
  have hfSub : FitsNum (pack17 claim - (pack17 c4 + pack17 c5 + pack17 c3 + pack17 c2 + (pack17 c0 + pack17 c0))) := by
    apply fitsNum_of_natAbs_lt _ 52 (by decide)
    have h1 := b3_packedBound_natAbs_lt (by unfold PNat; decide) (pack17_packedBound claim hcl)
    have h2 := b3_packedBound_natAbs_lt (by unfold PNat; decide) hs4B
    have h3 := Int.natAbs_add_le (pack17 claim) (-(pack17 c4 + pack17 c5 + pack17 c3 + pack17 c2 + (pack17 c0 + pack17 c0)))
    simp only [Int.natAbs_neg, ← Int.sub_eq_add_neg] at h3
    have hlim : 2 * (128 * 256 ^ 50) < 256 ^ 52 := by decide
    omega
  have htU : unpack17 (pack17 claim - (pack17 c4 + pack17 c5 + pack17 c3 + pack17 c2 + (pack17 c0 + pack17 c0)) + 6 * P_PACKED) =
      EF3.sub claim (EF3.add (EF3.add (EF3.add (EF3.add c4 c5) c3) c2) (EF3.add c0 c0)) := by
    have h7P : 7 * PNat < 256 ^ 17 := by unfold PNat; decide
    have huT := unpack17_of_packed (x0 := t0) (x1 := t1) (x2 := t2) (by dsimp [t0]; omega) (by dsimp [t1]; omega) (by dsimp [t2]; omega)
    have huS4 : unpack17 (pack17 c4 + pack17 c5 + pack17 c3 + pack17 c2 + (pack17 c0 + pack17 c0)) =
        EF3.add (EF3.add (EF3.add (EF3.add c4 c5) c3) c2) (EF3.add c0 c0) := by
      rw [m2v2_unpack17_add hs3B h2c0B (by unfold PNat; decide),
          m2v2_unpack17_add hs2B hb2 (by unfold PNat; decide),
          m2v2_unpack17_add hs1B hb3 (by unfold PNat; decide),
          m2v2_unpack17_add hb4 hb5 (by unfold PNat; decide),
          m2v2_unpack17_add hb0 hb0 (by unfold PNat; decide),
          sc_unpack17_pack17 h0, sc_unpack17_pack17 h2, sc_unpack17_pack17 h3, sc_unpack17_pack17 h4, sc_unpack17_pack17 h5]
    have huU := unpack17_of_packed (x0 := u0) (x1 := u1) (x2 := u2) (by omega) (by omega) (by omega)
    rw [← huEq] at huU
    rw [htEq, huT, ← huS4, huU]
    unfold EF3.sub fSub; simp only [EF3.mk.injEq]
    have h0' : Int.ofNat t0 = claim.c0 - Int.ofNat u0 + 6 * P := by
      dsimp [t0]; rw [Int.ofNat_sub (by omega), hPdef]; have c := Int.toNat_of_nonneg hcl.1.1
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at *; omega
    have h1' : Int.ofNat t1 = claim.c1 - Int.ofNat u1 + 6 * P := by
      dsimp [t1]; rw [Int.ofNat_sub (by omega), hPdef]; have c := Int.toNat_of_nonneg hcl.2.1.1
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at *; omega
    have h2' : Int.ofNat t2 = claim.c2 - Int.ofNat u2 + 6 * P := by
      dsimp [t2]; rw [Int.ofNat_sub (by omega), hPdef]; have c := Int.toNat_of_nonneg hcl.2.2.1
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at *; omega
    rw [h0', h1', h2']
    have hf : ∀ a u : Int, (a - u + 6 * P) % P = (a - u % P + P) % P := fun a u => by
      have h1 : (a - u % P + P) % P = (a - u % P + 1 * P) % P := by apply congrArg (· % P); omega
      rw [h1, Int.add_mul_emod_self_right, Int.add_mul_emod_self_right, Int.sub_emod a (u % P), Int.emod_emod, ← Int.sub_emod]
    exact ⟨hf _ _, hf _ _, hf _ _⟩
  exact ⟨packedBound_fitsNum (by unfold PNat; decide) hs1B,
         packedBound_fitsNum (by unfold PNat; decide) hs2B,
         packedBound_fitsNum (by unfold PNat; decide) hs3B,
         packedBound_fitsNum (by unfold PNat; decide) h2c0B,
         packedBound_fitsNum (by unfold PNat; decide) hs4B,
         hfSub, hf6P, packedBound_fitsNum (by unfold PNat; decide) htB, htB, htU⟩

private theorem b3Fn18_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Blob3Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt : List ByteArray) (rest : List ByteArray) :
    ∀ (rounds : List (ByteArray × Nat)) (st : ByteArray) (claim : EF3) (rsAcc : ByteArray),
      rounds.length ≥ 1 → st.size = 32 → claim.canonical →
      rsAcc.size + 51 * rounds.length ≤ 10000 → 120 * rounds.length ≤ 10000 →
      m2v2Gkr4Deg5Valid st rounds →
      let (stF, clF, rs, cTot) := m2v2Gkr4Deg5RoundsSpec st claim rounds
      RunsTo cTot
        { ops := m2v2B3FnOps_18, ip := 3, codeSep := cs,
          stack := m2v2Gkr4Deg5Polys rounds :: encodeScriptNum (pack17 claim) :: st :: rest,
          altStack := rsAcc :: alt, controlStack := (.loop 2 false) :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
        { ops := m2v2B3FnOps_18, ip := 131, codeSep := cs,
          stack := ByteArray.empty :: encodeScriptNum (pack17 clF) :: stF :: rest,
          altStack := (rsAcc ++ m2v2Pack51EF3List rs) :: alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
  have hlk32 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_64
  have hlk6 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_52
  have hlk7 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_53
  have hlk4 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_50
  have hlk29 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_69
  have hlk1 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_47
  have hactL : executionIsActive ((.loop 2 false) :: ctrl) = true := by simp [executionIsActive, hact]
  intro rounds; induction rounds with
  | nil => intro _ _ _ h; simp at h
  | cons hd tl ih =>
    rcases hd with ⟨poly, k⟩
    intro st claim rsAcc _ hstSz hclC hMax hMaxP hVal
    rcases hVal with ⟨hpolySz, hCan, hSqz, hValTl⟩
    have hTlSz : ∀ rs : List (ByteArray × Nat), (∀ p ∈ rs, p.1.size = 120) → (m2v2Gkr4Deg5Polys rs).size = 120 * rs.length := by
      intro rs; induction rs with
      | nil => intro _; rfl
      | cons x xs ihx =>
        intro hx; simp only [m2v2Gkr4Deg5Polys, m2v2_ba_size_append, List.length_cons]
        rw [hx x (by simp), ihx (fun y hy => hx y (by simp [hy]))]; omega
    have hValSz : ∀ (s : ByteArray) (rs : List (ByteArray × Nat)), m2v2Gkr4Deg5Valid s rs → ∀ p ∈ rs, p.1.size = 120 := by
      intro s rs; induction rs generalizing s with
      | nil => intro _ _ hp; simp at hp
      | cons x xs ihx =>
        rcases x with ⟨px, kx⟩
        intro hv p hp; rcases hv with ⟨hpx, _, _, hvt⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hpx
        · exact ihx _ hvt p hp'
    have hTailSz : (m2v2Gkr4Deg5Polys tl).size = 120 * tl.length := hTlSz tl (hValSz _ tl hValTl)
    have hExL : (m2v2Gkr4Deg5Polys ((poly, k) :: tl)).extract 0 120 = poly := by
      dsimp only [m2v2Gkr4Deg5Polys]; rw [← hpolySz]; exact m2v2_ba_extract_append_left _ _
    have hExR : (m2v2Gkr4Deg5Polys ((poly, k) :: tl)).extract 120 (m2v2Gkr4Deg5Polys ((poly, k) :: tl)).size = m2v2Gkr4Deg5Polys tl := by
      dsimp only [m2v2Gkr4Deg5Polys]; rw [← hpolySz]; exact m2v2_ba_extract_append_right _ _
    let stObs := Sha256.sha256 (st ++ ByteArray.mk #[0x00] ++ poly)
    have hObsSz : stObs.size = 32 := sha256_size _
    let st1 := (sqzEfIter k stObs).1
    let r := (sqzEfIter k stObs).2
    have hst1Sz : st1.size = 32 := b3_sqzEfIter_size k stObs
    have hrC : r.canonical := sqzEfIter_canonical k stObs hSqz
    have hr51 := b3_pack17_fits51 r hrC
    let c0 := decodeEF3_24 (poly.extract 0 24)
    let c2 := decodeEF3_24 (poly.extract 24 48)
    let c3 := decodeEF3_24 (poly.extract 48 72)
    let c4 := decodeEF3_24 (poly.extract 72 96)
    let c5 := decodeEF3_24 (poly.extract 96 120)
    have hc0C : c0.canonical := hCan 0 (by decide)
    have hc2C : c2.canonical := hCan 1 (by decide)
    have hc3C : c3.canonical := hCan 2 (by decide)
    have hc4C : c4.canonical := hCan 3 (by decide)
    have hc5C : c5.canonical := hCan 4 (by decide)
    have hC1Alg := b3_deg5_c1_alg claim c0 c2 c3 c4 c5 hclC hc0C hc2C hc3C hc4C hc5C
    let c1U := pack17 claim - (pack17 c4 + pack17 c5 + pack17 c3 + pack17 c2 + (pack17 c0 + pack17 c0)) + 6 * P_PACKED
    have hMlim : 7 * PNat + 3 * PNat * PNat < 128 * 256 ^ 16 := by unfold PNat; decide
    have hMlim1 : PNat + 3 * PNat * PNat < 128 * 256 ^ 16 := by unfold PNat; decide
    have hStepBody : RunsTo (498 + 47 * (k + 1))
        { ops := m2v2B3FnOps_18, ip := 3, codeSep := cs,
          stack := m2v2Gkr4Deg5Polys ((poly, k) :: tl) :: encodeScriptNum (pack17 claim) :: st :: rest,
          altStack := rsAcc :: alt, controlStack := (.loop 2 false) :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
        { ops := m2v2B3FnOps_18, ip := 130, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (m2v2Gkr4Deg5Polys tl).size == 0) = true then 1 else 0) ::
                   m2v2Gkr4Deg5Polys tl ::
                   encodeScriptNum (pack17 (m2v2Gkr4Deg5Eval claim c0 c2 c3 c4 c5 r)) :: st1 :: rest,
          altStack := (rsAcc ++ m2v2Pack51EF3 r) :: alt, controlStack := (.loop 2 false) :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
      -- Part A: ops 3..74 (split poly, observe, squeeze r, append r51 to alt, UNPK_SK, COLSK, unpack c0..c5, compute c1U -> alt)
      have hA : RunsTo (284 + 47 * (k + 1))
          { ops := m2v2B3FnOps_18, ip := 3, codeSep := cs,
            stack := m2v2Gkr4Deg5Polys ((poly, k) :: tl) :: encodeScriptNum (pack17 claim) :: st :: rest,
            altStack := rsAcc :: alt, controlStack := (.loop 2 false) :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
          { ops := m2v2B3FnOps_18, ip := 74, codeSep := cs,
            stack := encodeScriptNum (pack17 c5) :: encodeScriptNum (pack17 c4) :: encodeScriptNum (pack17 c3) ::
                     encodeScriptNum (pack17 c2) :: encodeScriptNum (pack17 c0) ::
                     encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                     st1 :: m2v2Gkr4Deg5Polys tl :: rest,
            altStack := encodeScriptNum c1U :: (rsAcc ++ m2v2Pack51EF3 r) :: alt,
            controlStack := (.loop 2 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
        apply rt_cast_cost (by omega : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+(1+47*(k+1)))+(1+(1+(1+(1+(1+(1+(1+(1+((1+19)+(1+((1+43)+(1+(1+(1+(1+(1+(1+((1+30)+(1+(1+(1+(1+(1+((1+30)+(1+(1+(1+(1+(1+((1+30)+(1+(1+(1+(1+(1+((1+30)+(1+(1+((1+30)+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 284 + 47 * (k + 1))
        apply rt_push (.direct 1) _ hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 3 (by decide)) (by decide) (by decide); rw [b3_enc_120]
        apply rt_split hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 4 (by decide)) (fitsNum_small 120 (by decide))
          (by dsimp only [m2v2Gkr4Deg5Polys]; rw [m2v2_ba_size_append, hpolySz]; omega)
        rw [hExL, hExR]
        apply rt_smallInt 3 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 5 (by decide))
        apply rt_roll hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 6 (by decide)) (fitsNum_small 3 (by decide)) rfl
        apply rt_push (.direct 1) _ hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 7 (by decide)) (by decide) (by decide)
        apply rt_cat hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 8 (by decide))
          (by change (st ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [m2v2_ba_size_append, hstSz]; decide)
        apply rt_smallInt 2 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 9 (by decide))
        apply rt_pick hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 10 (by decide)) (fitsNum_small 2 (by decide)) rfl
        apply rt_cat hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 11 (by decide))
          (by change (st ++ ByteArray.mk #[0x00] ++ poly).size ≤ 10000; rw [m2v2_ba_size_append, m2v2_ba_size_append, hstSz, hpolySz]; decide)
        apply rt_sha256 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 12 (by decide))
        apply rt_push (.direct 1) _ hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 13 (by decide)) (by decide) (by decide)
        apply rt_invoke cert_m2v2_fn64_SQZ_EF_PK17 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 14 (by decide)) hlk32 decode_m2v2FnBody_64
          ⟨hcfg, rfl, rfl, k, stObs, _, hObsSz, hSqz, rfl, rfl, rfl⟩
        apply rt_dup hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 15 (by decide))
        apply rt_push (.direct 1) _ hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 16 (by decide)) (by decide) (by decide); rw [b3_enc_51]
        apply rt_num2bin hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 17 (by decide)) (fitsNum_small 51 (by decide))
          (by decide) (b3_pack17_fits r hrC) hr51.2.1
        apply rt_fromAlt hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 18 (by decide))
        apply rt_swap hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 19 (by decide))
        apply rt_cat hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 20 (by decide))
          (by change (rsAcc ++ m2v2Pack51EF3 r).size ≤ 10000; rw [m2v2_ba_size_append, hr51.2.2.1]; simp [List.length_cons] at hMax; omega)
        apply rt_toAlt hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 21 (by decide))
        apply rt_smallInt 6 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 22 (by decide))
        rw [m2v2_enc_small 6 (by decide) (by decide)]
        rcases pack17_packedBound r hrC with ⟨r0, r1, r2, hr0, hr1, hr2, hrEq⟩
        have hPlim : PNat < 128 * 256 ^ 16 := by unfold PNat; decide
        have hPlim17 : PNat < 256 ^ 17 := by unfold PNat; decide
        have hrL : Int.ofNat r0 % P = r.c0 ∧ Int.ofNat r1 % P = r.c1 ∧ Int.ofNat r2 % P = r.c2 := by
          have hu := unpack17_of_packed (Nat.lt_trans hr0 hPlim17) (Nat.lt_trans hr1 hPlim17) (Nat.lt_trans hr2 hPlim17)
          rw [← hrEq, sc_unpack17_pack17 hrC] at hu
          exact ⟨(congrArg EF3.c0 hu).symm, (congrArg EF3.c1 hu).symm, (congrArg EF3.c2 hu).symm⟩
        apply rt_invoke cert_m2v2_fn52_UNPK_SK hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 23 (by decide)) hlk6 decode_m2v2FnBody_52
          ⟨hcfg, rfl, rfl, rfl, r0, r1, r2, _, Nat.lt_trans hr0 hPlim, Nat.lt_trans hr1 hPlim, Nat.lt_trans hr2 hPlim,
           by rw [hrEq], by rw [hrL.1, hrL.2.1, hrL.2.2]⟩
        apply rt_smallInt 7 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 24 (by decide))
        rw [m2v2_enc_small 7 (by decide) (by decide)]
        apply rt_invoke cert_m2v2_fn53_COLSK hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 25 (by decide)) hlk7 decode_m2v2FnBody_53
          ⟨hcfg, rfl, rfl, rfl, r, _, hrC, rfl, rfl⟩
        apply rt_smallInt 5 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 26 (by decide))
        apply rt_roll hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 27 (by decide)) (fitsNum_small 5 (by decide)) rfl
        -- Split 5 × 24B chunks of poly (120B)
        have hS1 : (poly.extract 24 120).size = 96 := by rw [ba_size_extract _ 24 120 (by omega)]; omega
        have hS2 : (poly.extract 48 120).size = 72 := by rw [ba_size_extract _ 48 120 (by omega)]; omega
        have hS3 : (poly.extract 72 120).size = 48 := by rw [ba_size_extract _ 72 120 (by omega)]; omega
        have hS4 : (poly.extract 96 120).size = 24 := by rw [ba_size_extract _ 96 120 (by omega)]; omega
        have hEx24 : (poly.extract 24 120).extract 0 24 = poly.extract 24 48 := by
          simpa using m2v2_ba_extract_shift poly 24 96 0 24 (by omega) (by omega) (by omega)
        have hEx24R : (poly.extract 24 120).extract 24 96 = poly.extract 48 120 := by
          simpa using m2v2_ba_extract_shift poly 24 96 24 96 (by omega) (by omega) (by omega)
        have hEx48 : (poly.extract 48 120).extract 0 24 = poly.extract 48 72 := by
          simpa using m2v2_ba_extract_shift poly 48 72 0 24 (by omega) (by omega) (by omega)
        have hEx48R : (poly.extract 48 120).extract 24 72 = poly.extract 72 120 := by
          simpa using m2v2_ba_extract_shift poly 48 72 24 72 (by omega) (by omega) (by omega)
        have hEx72 : (poly.extract 72 120).extract 0 24 = poly.extract 72 96 := by
          simpa using m2v2_ba_extract_shift poly 72 48 0 24 (by omega) (by omega) (by omega)
        have hEx72R : (poly.extract 72 120).extract 24 48 = poly.extract 96 120 := by
          simpa using m2v2_ba_extract_shift poly 72 48 24 48 (by omega) (by omega) (by omega)
        apply rt_push (.direct 1) _ hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 28 (by decide)) (by decide) (by decide); rw [m2v2_enc_24]
        apply rt_split hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 29 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
        rw [hpolySz]
        apply rt_swap hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 30 (by decide))
        apply rt_smallInt 4 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 31 (by decide))
        rw [m2v2_enc_small 4 (by decide) (by decide)]
        apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 32 (by decide)) hlk4 decode_m2v2FnBody_50
          ⟨hcfg, rfl, rfl, rfl, poly.extract 0 24, _, by rw [ba_size_extract _ 0 24 (by omega)]; omega, hc0C, rfl, rfl⟩
        apply rt_swap hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 33 (by decide))
        apply rt_push (.direct 1) _ hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 34 (by decide)) (by decide) (by decide); rw [m2v2_enc_24]
        apply rt_split hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 35 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
        rw [hS1, hEx24, hEx24R]
        apply rt_swap hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 36 (by decide))
        apply rt_smallInt 4 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 37 (by decide))
        rw [m2v2_enc_small 4 (by decide) (by decide)]
        apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 38 (by decide)) hlk4 decode_m2v2FnBody_50
          ⟨hcfg, rfl, rfl, rfl, poly.extract 24 48, _, by rw [ba_size_extract _ 24 48 (by omega)]; omega, hc2C, rfl, rfl⟩
        apply rt_swap hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 39 (by decide))
        apply rt_push (.direct 1) _ hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 0 (by decide)) (by decide) (by decide); rw [m2v2_enc_24]
        apply rt_split hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 1 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
        rw [hS2, hEx48, hEx48R]
        apply rt_swap hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 2 (by decide))
        apply rt_smallInt 4 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 3 (by decide))
        rw [m2v2_enc_small 4 (by decide) (by decide)]
        apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 4 (by decide)) hlk4 decode_m2v2FnBody_50
          ⟨hcfg, rfl, rfl, rfl, poly.extract 48 72, _, by rw [ba_size_extract _ 48 72 (by omega)]; omega, hc3C, rfl, rfl⟩
        apply rt_swap hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 5 (by decide))
        apply rt_push (.direct 1) _ hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 6 (by decide)) (by decide) (by decide); rw [m2v2_enc_24]
        apply rt_split hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 7 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
        rw [hS3, hEx72, hEx72R]
        apply rt_swap hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 8 (by decide))
        apply rt_smallInt 4 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 9 (by decide))
        rw [m2v2_enc_small 4 (by decide) (by decide)]
        apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 10 (by decide)) hlk4 decode_m2v2FnBody_50
          ⟨hcfg, rfl, rfl, rfl, poly.extract 72 96, _, by rw [ba_size_extract _ 72 96 (by omega)]; omega, hc4C, rfl, rfl⟩
        apply rt_swap hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 11 (by decide))
        apply rt_smallInt 4 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 12 (by decide))
        rw [m2v2_enc_small 4 (by decide) (by decide)]
        apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 13 (by decide)) hlk4 decode_m2v2FnBody_50
          ⟨hcfg, rfl, rfl, rfl, poly.extract 96 120, _, hS4, hc5C, rfl, rfl⟩
        apply rt_2dup hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 14 (by decide))
        apply rt_add hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 15 (by decide)) (b3_pack17_fits c4 hc4C) (b3_pack17_fits c5 hc5C) hC1Alg.1
        apply rt_smallInt 3 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 16 (by decide))
        apply rt_pick hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 17 (by decide)) (fitsNum_small 3 (by decide)) rfl
        apply rt_add hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 18 (by decide)) hC1Alg.1 (b3_pack17_fits c3 hc3C) hC1Alg.2.1
        apply rt_smallInt 4 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 19 (by decide))
        apply rt_pick hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 20 (by decide)) (fitsNum_small 4 (by decide)) rfl
        apply rt_add hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 21 (by decide)) hC1Alg.2.1 (b3_pack17_fits c2 hc2C) hC1Alg.2.2.1
        apply rt_smallInt 5 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 22 (by decide))
        apply rt_pick hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 23 (by decide)) (fitsNum_small 5 (by decide)) rfl
        apply rt_dup hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 24 (by decide))
        apply rt_add hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 25 (by decide)) (b3_pack17_fits c0 hc0C) (b3_pack17_fits c0 hc0C) hC1Alg.2.2.2.1
        apply rt_add hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 26 (by decide)) hC1Alg.2.2.1 hC1Alg.2.2.2.1 hC1Alg.2.2.2.2.1
        apply rt_smallInt 11 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 27 (by decide))
        apply rt_roll hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 28 (by decide)) (fitsNum_small 11 (by decide)) rfl
        apply rt_swap hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 29 (by decide))
        apply rt_sub hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 30 (by decide)) (b3_pack17_fits claim hclC) hC1Alg.2.2.2.2.1 hC1Alg.2.2.2.2.2.1
        apply rt_push (.direct 43) _ hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 31 (by decide)) (by decide) (by decide); rw [b3_p6Bytes_eq]
        apply rt_add hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 32 (by decide)) hC1Alg.2.2.2.2.2.1 hC1Alg.2.2.2.2.2.2.1 hC1Alg.2.2.2.2.2.2.2.1
        apply rt_toAlt hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 33 (by decide))
        exact runsTo_refl _
      -- Part B: ops 74..130 (5-step Horner evaluation using MUL_COL17_PK + CANON17)
      have hMulStep : ∀ (a : Int) (Ma : Nat), Ma < 128 * 256 ^ 16 → PackedBound Ma a →
          ∀ (b : Int) (Mb : Nat), Mb + 3 * PNat * PNat ≤ 128 * 256 ^ 16 → PackedBound Mb b →
          ∃ (x0 x1 x2 : Nat), x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
            a = Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) ∧
            unpack17 a = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ ∧
            FitsNum (mulCol17Pk (colsk r) (unpack17 a)) ∧
            FitsNum (b + mulCol17Pk (colsk r) (unpack17 a)) ∧
            PackedBound (Mb + 3 * PNat * PNat) (b + mulCol17Pk (colsk r) (unpack17 a)) ∧
            unpack17 (b + mulCol17Pk (colsk r) (unpack17 a)) = EF3.add (unpack17 b) (EF3.mul r (unpack17 a)) := by
        intro a Ma hMa haB b Mb hMb hbB
        rcases haB with ⟨x0, x1, x2, hx0, hx1, hx2, haEq⟩
        have hlt17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
        have hmb := sc_mulCol17Pk_packedBound r (unpack17 a) hrC (m2v2_unpack17_canon a)
        have hsb := sc_packedBound_add hbB hmb
        refine ⟨x0, x1, x2, Nat.lt_trans hx0 hMa, Nat.lt_trans hx1 hMa, Nat.lt_trans hx2 hMa, haEq,
          by rw [haEq]; exact unpack17_of_packed (by omega) (by omega) (by omega),
          packedBound_fitsNum (by unfold PNat; decide) hmb,
          packedBound_fitsNum hMb hsb, hsb,
          by rw [m2v2_unpack17_add hbB hmb (Nat.le_trans hMb (by decide)), m2v2_unpack17_mulCol17Pk r _ hrC (m2v2_unpack17_canon a), m2v2_ef3_mul_comm]⟩
      have hs5 := hMulStep (pack17 c5) PNat (by unfold PNat; decide) (pack17_packedBound c5 hc5C)
        (pack17 c4) PNat (by unfold PNat; decide) (pack17_packedBound c4 hc4C)
      rcases hs5 with ⟨x50, x51, x52, hx50, hx51, hx52, h5Eq, h5U, hfM5, hfS4, hS4B, hS4U⟩
      let v4 := pack17 c4 + mulCol17Pk (colsk r) (unpack17 (pack17 c5))
      have hs4 := hMulStep v4 (PNat + 3 * PNat * PNat) hMlim1 hS4B
        (pack17 c3) PNat (by unfold PNat; decide) (pack17_packedBound c3 hc3C)
      rcases hs4 with ⟨x40, x41, x42, hx40, hx41, hx42, h4Eq, h4U, hfM4, hfS3, hS3B, hS3U⟩
      let v3 := pack17 c3 + mulCol17Pk (colsk r) (unpack17 v4)
      have hs3 := hMulStep v3 (PNat + 3 * PNat * PNat) hMlim1 hS3B
        (pack17 c2) PNat (by unfold PNat; decide) (pack17_packedBound c2 hc2C)
      rcases hs3 with ⟨x30, x31, x32, hx30, hx31, hx32, h3Eq, h3U, hfM3, hfS2, hS2B, hS2U⟩
      let v2 := pack17 c2 + mulCol17Pk (colsk r) (unpack17 v3)
      have hs2 := hMulStep v2 (PNat + 3 * PNat * PNat) hMlim1 hS2B
        c1U (7 * PNat) (by unfold PNat; decide) hC1Alg.2.2.2.2.2.2.2.2.1
      rcases hs2 with ⟨x20, x21, x22, hx20, hx21, hx22, h2Eq, h2U, hfM2, hfS1, hS1B, hS1U⟩
      let v1 := c1U + mulCol17Pk (colsk r) (unpack17 v2)
      have hs1 := hMulStep v1 (7 * PNat + 3 * PNat * PNat) hMlim hS1B
        (pack17 c0) PNat (by unfold PNat; decide) (pack17_packedBound c0 hc0C)
      rcases hs1 with ⟨x10, x11, x12, hx10, hx11, hx12, h1Eq, h1U, hfM1, hfS0, hS0B, hS0U⟩
      have hEvalEq : unpack17 (pack17 c0 + mulCol17Pk (colsk r) (unpack17 v1)) =
          m2v2Gkr4Deg5Eval claim c0 c2 c3 c4 c5 r := by
        rw [hS0U, hS1U, hS2U, hS3U, hS4U, hC1Alg.2.2.2.2.2.2.2.2.2,
            sc_unpack17_pack17 hc0C, sc_unpack17_pack17 hc2C, sc_unpack17_pack17 hc3C,
            sc_unpack17_pack17 hc4C, sc_unpack17_pack17 hc5C]; rfl
      have hB : RunsTo 214
          { ops := m2v2B3FnOps_18, ip := 74, codeSep := cs,
            stack := encodeScriptNum (pack17 c5) :: encodeScriptNum (pack17 c4) :: encodeScriptNum (pack17 c3) ::
                     encodeScriptNum (pack17 c2) :: encodeScriptNum (pack17 c0) ::
                     encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                     st1 :: m2v2Gkr4Deg5Polys tl :: rest,
            altStack := encodeScriptNum c1U :: (rsAcc ++ m2v2Pack51EF3 r) :: alt,
            controlStack := (.loop 2 false) :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
          { ops := m2v2B3FnOps_18, ip := 130, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (m2v2Gkr4Deg5Polys tl).size == 0) = true then 1 else 0) ::
                     m2v2Gkr4Deg5Polys tl ::
                     encodeScriptNum (pack17 (m2v2Gkr4Deg5Eval claim c0 c2 c3 c4 c5 r)) :: st1 :: rest,
            altStack := (rsAcc ++ m2v2Pack51EF3 r) :: alt, controlStack := (.loop 2 false) :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
        apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+(1+((1+27)+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+27)+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+27)+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+27)+(1+(1+(1+(1+(1+((1+27)+(1+(1+(1+((1+23)+(1+(1+(1+0))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 214)
        -- Step 1: v4 = c4 + r*c5 (ops 74..84)
        apply rt_smallInt 7 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 34 (by decide))
        apply rt_pick hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 35 (by decide)) (fitsNum_small 7 (by decide)) rfl
        apply rt_smallInt 7 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 36 (by decide))
        apply rt_pick hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 37 (by decide)) (fitsNum_small 7 (by decide)) rfl
        apply rt_smallInt 7 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 38 (by decide))
        apply rt_pick hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c1 39 (by decide)) (fitsNum_small 7 (by decide)) rfl
        apply rt_smallInt 3 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 0 (by decide))
        apply rt_roll hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 1 (by decide)) (fitsNum_small 3 (by decide)) rfl
        apply rt_push (.direct 1) _ hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 2 (by decide)) (by decide) (by decide)
        apply rt_invoke cert_m2v2_fn69_MUL_COL17_PK hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 3 (by decide)) hlk29 decode_m2v2FnBody_69
          ⟨hcfg, rfl, rfl, rfl, r, x50, x51, x52, _, hrC, hx50, hx51, hx52, by rw [h5Eq], by rw [← h5U]⟩
        apply rt_add hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 4 (by decide)) (b3_pack17_fits c4 hc4C) hfM5 hfS4
        -- Step 2: v3 = c3 + r*v4 (ops 85..95)
        apply rt_smallInt 6 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 5 (by decide))
        apply rt_pick hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 6 (by decide)) (fitsNum_small 6 (by decide)) rfl
        apply rt_smallInt 6 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 7 (by decide))
        apply rt_pick hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 8 (by decide)) (fitsNum_small 6 (by decide)) rfl
        apply rt_smallInt 6 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 9 (by decide))
        apply rt_pick hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 10 (by decide)) (fitsNum_small 6 (by decide)) rfl
        apply rt_smallInt 3 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 11 (by decide))
        apply rt_roll hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 12 (by decide)) (fitsNum_small 3 (by decide)) rfl
        apply rt_push (.direct 1) _ hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 13 (by decide)) (by decide) (by decide)
        apply rt_invoke cert_m2v2_fn69_MUL_COL17_PK hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 14 (by decide)) hlk29 decode_m2v2FnBody_69
          ⟨hcfg, rfl, rfl, rfl, r, x40, x41, x42, _, hrC, hx40, hx41, hx42, by change encodeScriptNum v4 :: _ = _; rw [h4Eq], by rw [← h4U]⟩
        apply rt_add hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 15 (by decide)) (b3_pack17_fits c3 hc3C) hfM4 hfS3
        -- Step 3: v2 = c2 + r*v3 (ops 96..106)
        apply rt_smallInt 5 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 16 (by decide))
        apply rt_pick hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 17 (by decide)) (fitsNum_small 5 (by decide)) rfl
        apply rt_smallInt 5 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 18 (by decide))
        apply rt_pick hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 19 (by decide)) (fitsNum_small 5 (by decide)) rfl
        apply rt_smallInt 5 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 20 (by decide))
        apply rt_pick hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 21 (by decide)) (fitsNum_small 5 (by decide)) rfl
        apply rt_smallInt 3 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 22 (by decide))
        apply rt_roll hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 23 (by decide)) (fitsNum_small 3 (by decide)) rfl
        apply rt_push (.direct 1) _ hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 24 (by decide)) (by decide) (by decide)
        apply rt_invoke cert_m2v2_fn69_MUL_COL17_PK hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 25 (by decide)) hlk29 decode_m2v2FnBody_69
          ⟨hcfg, rfl, rfl, rfl, r, x30, x31, x32, _, hrC, hx30, hx31, hx32, by change encodeScriptNum v3 :: _ = _; rw [h3Eq], by rw [← h3U]⟩
        apply rt_add hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 26 (by decide)) (b3_pack17_fits c2 hc2C) hfM3 hfS2
        -- Step 4: v1 = c1U + r*v2 (ops 107..118)
        apply rt_smallInt 4 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 27 (by decide))
        apply rt_pick hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 28 (by decide)) (fitsNum_small 4 (by decide)) rfl
        apply rt_smallInt 4 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 29 (by decide))
        apply rt_pick hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 30 (by decide)) (fitsNum_small 4 (by decide)) rfl
        apply rt_smallInt 4 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 31 (by decide))
        apply rt_pick hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 32 (by decide)) (fitsNum_small 4 (by decide)) rfl
        apply rt_smallInt 3 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 33 (by decide))
        apply rt_roll hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 34 (by decide)) (fitsNum_small 3 (by decide)) rfl
        apply rt_push (.direct 1) _ hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 35 (by decide)) (by decide) (by decide)
        apply rt_invoke cert_m2v2_fn69_MUL_COL17_PK hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 36 (by decide)) hlk29 decode_m2v2FnBody_69
          ⟨hcfg, rfl, rfl, rfl, r, x20, x21, x22, _, hrC, hx20, hx21, hx22, by change encodeScriptNum v2 :: _ = _; rw [h2Eq], by rw [← h2U]⟩
        apply rt_fromAlt hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 37 (by decide))
        apply rt_add hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 38 (by decide)) hfM2 hC1Alg.2.2.2.2.2.2.2.1 (by rw [Int.add_comm]; exact hfS1)
        rw [Int.add_comm (mulCol17Pk (colsk r) (unpack17 v2)) c1U]
        -- Step 5: v0 = c0 + r*v1 -> CANON17 -> check tail size (ops 119..129)
        apply rt_swap hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c2 39 (by decide))
        apply rt_toAlt hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c3 0 (by decide))
        apply rt_push (.direct 1) _ hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c3 1 (by decide)) (by decide) (by decide)
        apply rt_invoke cert_m2v2_fn69_MUL_COL17_PK hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c3 2 (by decide)) hlk29 decode_m2v2FnBody_69
          ⟨hcfg, rfl, rfl, rfl, r, x10, x11, x12, _, hrC, hx10, hx11, hx12, by change encodeScriptNum v1 :: _ = _; rw [h1Eq], by rw [← h1U]⟩
        apply rt_fromAlt hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c3 3 (by decide))
        apply rt_add hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c3 4 (by decide)) hfM1 (b3_pack17_fits c0 hc0C) (by rw [Int.add_comm]; exact hfS0)
        rw [Int.add_comm (mulCol17Pk (colsk r) (unpack17 v1)) (pack17 c0)]
        apply rt_smallInt 1 hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c3 5 (by decide))
        rw [m2v2_enc_small 1 (by decide) (by decide)]
        apply rt_invoke cert_m2v2_fn47_CANON17_pb hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c3 6 (by decide)) hlk1 decode_m2v2FnBody_47
          ⟨hcfg, rfl, rfl, rfl, _, _, sc_packedBound_mono (by unfold PNat; decide) hS0B, rfl, by rw [hEvalEq]⟩
        apply rt_rot hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c3 7 (by decide))
        apply rt_size hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c3 8 (by decide))
        apply rt_not hcfg hactL (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c3 9 (by decide))
          (fitsNum_small (m2v2Gkr4Deg5Polys tl).size (by rw [hTailSz]; simp [List.length_cons] at hMaxP; omega))
        exact runsTo_refl _
      exact rt_cast_cost (by omega) (runsTo_trans hA hB)
    cases tl with
    | nil =>
      have hExit : RunsTo 1
          { ops := m2v2B3FnOps_18, ip := 130, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (m2v2Gkr4Deg5Polys []).size == 0) = true then 1 else 0) ::
                     m2v2Gkr4Deg5Polys [] ::
                     encodeScriptNum (pack17 (m2v2Gkr4Deg5Eval claim c0 c2 c3 c4 c5 r)) :: st1 :: rest,
            altStack := (rsAcc ++ m2v2Pack51EF3 r) :: alt, controlStack := (.loop 2 false) :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
          { ops := m2v2B3FnOps_18, ip := 131, codeSep := cs,
            stack := ByteArray.empty :: encodeScriptNum (pack17 (m2v2Gkr4Deg5Eval claim c0 c2 c3 c4 c5 r)) :: st1 :: rest,
            altStack := (rsAcc ++ m2v2Pack51EF3List [r]) :: alt, controlStack := ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
        simp only [m2v2Pack51EF3List, b3_ba_append_empty]
        exact runsTo_until_exit _ 2 ctrl _ _ rfl hact (by dsimp only; rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c3 10 (by decide)) rfl rfl toBool_one_true
      dsimp only [m2v2Gkr4Deg5RoundsSpec]
      exact rt_cast_cost (by omega) (runsTo_trans hStepBody hExit)
    | cons hd2 tl' =>
      have hBack : RunsTo 1
          { ops := m2v2B3FnOps_18, ip := 130, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (m2v2Gkr4Deg5Polys (hd2 :: tl')).size == 0) = true then 1 else 0) ::
                     m2v2Gkr4Deg5Polys (hd2 :: tl') ::
                     encodeScriptNum (pack17 (m2v2Gkr4Deg5Eval claim c0 c2 c3 c4 c5 r)) :: st1 :: rest,
            altStack := (rsAcc ++ m2v2Pack51EF3 r) :: alt, controlStack := (.loop 2 false) :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
          { ops := m2v2B3FnOps_18, ip := 3, codeSep := cs,
            stack := m2v2Gkr4Deg5Polys (hd2 :: tl') ::
                     encodeScriptNum (pack17 (m2v2Gkr4Deg5Eval claim c0 c2 c3 c4 c5 r)) :: st1 :: rest,
            altStack := (rsAcc ++ m2v2Pack51EF3 r) :: alt, controlStack := (.loop 2 false) :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
        rw [hTailSz, b3_encodeNotInt_nat]; simp only [List.length_cons, show ¬(120 * (tl'.length + 1) = 0) by omega, ↓reduceIte]
        exact runsTo_until_continue _ 2 ctrl _ _ rfl hact (by dsimp only; rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c3 10 (by decide)) rfl rfl toBool_zero_false
      have hRec := ih st1 (m2v2Gkr4Deg5Eval claim c0 c2 c3 c4 c5 r) (rsAcc ++ m2v2Pack51EF3 r) (by simp)
        hst1Sz (sc_ef3_add_canon _ _)
        (by rw [m2v2_ba_size_append, hr51.2.2.1]; simp [List.length_cons] at hMax ⊢; omega)
        (by simp [List.length_cons] at hMaxP ⊢; omega) hValTl
      dsimp only [m2v2Gkr4Deg5RoundsSpec]
      rw [m2v2Pack51EF3List, ← b3_ba_append_assoc]
      exact rt_cast_cost (by dsimp only [st1, stObs, r, c0, c2, c3, c4, c5] at *; omega) (runsTo_trans (runsTo_trans hStepBody hBack) hRec)

/-- **Certified `m2v2B3FnOps_18` (`id = 0x41`, `SC_DEG5_ROUNDS`, 133 ops, exact cost `5 + cTot`):**
    Runs `m ≥ 1` degree-5 GKR4 sumcheck rounds, returning `m2v2Pack51EF3List rs :: clF :: stF`. -/
theorem cert_m2v2_b3Fn18_SC_DEG5_ROUNDS :
    FnSpec m2v2B3FnOps_18 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (rounds : List (ByteArray × Nat)) (st : ByteArray) (claim : EF3) (rest : List ByteArray),
        rounds.length ≥ 1 ∧ st.size = 32 ∧ claim.canonical ∧
        120 * rounds.length ≤ 10000 ∧
        m2v2Gkr4Deg5Valid st rounds ∧
        let (stF, clF, rs, cTot) := m2v2Gkr4Deg5RoundsSpec st claim rounds
        cost = 5 + cTot ∧
        sin = m2v2Gkr4Deg5Polys rounds :: encodeScriptNum (pack17 claim) :: st :: rest ∧
        sout = m2v2Pack51EF3List rs :: encodeScriptNum (pack17 clF) :: stF :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, hAlt, hFn, rounds, st, claim, rest, hlen1, hstSz, hclC, hMax, hVal, rfl, rfl, rfl⟩
  subst altOut; subst fnOut
  have hPre : RunsTo 3
      { ops := m2v2B3FnOps_18, ip := 0, codeSep := cs,
        stack := m2v2Gkr4Deg5Polys rounds :: encodeScriptNum (pack17 claim) :: st :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
      { ops := m2v2B3FnOps_18, ip := 3, codeSep := cs,
        stack := m2v2Gkr4Deg5Polys rounds :: encodeScriptNum (pack17 claim) :: st :: rest,
        altStack := ByteArray.empty :: alt, controlStack := (.loop 2 false) :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
    apply rt_cast_cost (by decide : 1+(1+(1+0)) = 3)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 0 (by decide)) (by decide) (by decide)
    apply rt_toAlt hact (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 1 (by decide))
    exact runsTo_begin _ rfl hact (by dsimp only; rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c0 2 (by decide))
  have hLoop := b3Fn18_loop tx idx cfg hcfg fn htbl cs ctrl hact alt rest rounds st claim ByteArray.empty
    hlen1 hstSz hclC (by change 0 + 51 * rounds.length ≤ 10000; omega) hMax hVal
  have hPost : RunsTo 2
      { ops := m2v2B3FnOps_18, ip := 131, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum (pack17 (m2v2Gkr4Deg5RoundsSpec st claim rounds).2.1) ::
                 (m2v2Gkr4Deg5RoundsSpec st claim rounds).1 :: rest,
        altStack := (ByteArray.empty ++ m2v2Pack51EF3List (m2v2Gkr4Deg5RoundsSpec st claim rounds).2.2.1) :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg }
      { ops := m2v2B3FnOps_18, ip := m2v2B3FnOps_18.size, codeSep := cs,
        stack := m2v2Pack51EF3List (m2v2Gkr4Deg5RoundsSpec st claim rounds).2.2.1 ::
                 encodeScriptNum (pack17 (m2v2Gkr4Deg5RoundsSpec st claim rounds).2.1) ::
                 (m2v2Gkr4Deg5RoundsSpec st claim rounds).1 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg } := by
    apply rt_cast_cost (by decide : 1+(1+0) = 2)
    apply rt_drop hact (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c3 11 (by decide))
    apply rt_fromAlt hact (by rw [m2v2B3FnOps_18_size]; omega) (b3Fn18_c3 12 (by decide))
    rw [b3_ba_empty_append]; exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

end CashVM.WhirM2Blake3V2Cert
