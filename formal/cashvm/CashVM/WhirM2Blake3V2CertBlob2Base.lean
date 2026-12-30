import CashVM.WhirM2Blake3V2CertBlob3
import CashVM.WhirM2Blake3V2DecodeBlob2

/-!
# CashVM.WhirM2Blake3V2CertBlob2Base

100% separate-specification CashVM certification of the **19 foundational functions**
of **`blob2.hex`** (`5,428 B`, 72 `OP_DEFINE`s, BLAKE3-v2 AIR + 32-entry LogUp evaluator):

1. `cert_m2v2_b2Fn0_OVER_MUL_TOALT` (`id = 0x48`, 4 ops, cost `38`): `OVER, MULE_PK, TOALT`
2. `cert_m2v2_b2Fn2_PAD9_SWAP` (`id = 0x79`, 5 ops, cost `5`): 24B→51B lane-padding step
3. `cert_m2v2_b2Fn47_READ_U32_MUL` (`id = 0x4b`, 9 ops, cost `9`): LE u32 slice + scalar multiply
4. `cert_m2v2_b2Fn48_DROP26` (`id = 0x57`, 13 ops, cost `13`): drops 26 stack items (`13 × OP_2DROP`)
5. `cert_m2v2_b2Fn54_PICK_UNPACK24` (`id = 0x67`, 12 ops, cost `22`): `OP_PICK` + unpack 24B EF3 to `pack17`
6. `cert_m2v2_b2Fn58_FMA_PK` (`id = 0x10`, 5 ops, cost `39`): fused `acc + a*b (mod P)`
7. `cert_m2v2_b2Fn55_FMA_MUL_UNRED` (`id = 0x47`, 6 ops, cost `56`): Horner FMA + unreduced multiply by `1 PICK`
8. `cert_m2v2_b2Fn59_SUB_PK` (`id = 0x51`, 8 ops, cost `32`): `EF3.sub a b`
9. `cert_m2v2_b2Fn60_SUB_UNRED_PK` (`id = 0x46`, 6 ops, cost `7`): unreduced `a + P_PACKED - b`
10. `cert_m2v2_b2Fn61_ADD_PK` (`id = 0x52`, 3 ops, cost `26`): `EF3.add a b`
11. `cert_m2v2_b2Fn62_ONE_MINUS_PK` (`id = 0x3c`, 7 ops, cost `31`): `ef3OneMinus a = 1 - a`
12. `cert_m2v2_b2Fn63_SUB_MUL_PK` (`id = 0x7b`, 8 ops, cost `42`): `EF3.sub acc (EF3.mul a b)` via `16*P^2` shift
13. `cert_m2v2_b2Fn64_FMA_POP_ALT51` (`id = 0x64`, 10 ops, cost `44`): pops 51B `t0` from altStack + `t0 + a*b`
14. `cert_m2v2_b2Fn65_RECON_A` (`id = 0x55`, 121 ops, cost `144`): `m2v2ReconA` (shifts 7,7,6,6)
15. `cert_m2v2_b2Fn66_RECON_B` (`id = 0x6f`, 121 ops, cost `144`): `m2v2ReconB` (shifts 6,6,7,7)
16. `cert_m2v2_b2Fn67_EQ3_TAB` (`id = 0x70`, 65 ops, cost `598`): full 8-entry `m2v2Eq3Tab`
17. `cert_m2v2_b2Fn68_COMBINE_4FRAC` (`id = 0x7c`, 58 ops, cost `295`): consuming 4-way `m2v2Combine4Frac`
18. `cert_m2v2_b2Fn69_ENC4_PK` (`id = 0x41`, 22 ops, cost `78`): 4-tuple LogUp linear encoding
19. `cert_m2v2_b2Fn70_ENC5_PK` (`id = 0x53`, 29 ops, cost `96`): 5-tuple LogUp linear encoding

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

/-! ## Section 1: Blob2 Table Lookup Helpers -/

private theorem b2_fnLookup_append_none {l1 l2 : List (ByteArray × ByteArray)} {k : ByteArray}
    (h1 : fnLookup l1 k = none) : fnLookup (l1 ++ l2) k = fnLookup l2 k := by
  induction l1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k1, v1⟩
    simp only [fnLookup] at h1
    cases hk : (k1 == k)
    · rw [hk] at h1; simp only [List.cons_append, fnLookup, hk]; exact ih h1
    · rw [hk] at h1; simp at h1

private theorem b2_fnLookup_none_of_keys {tbl : List (ByteArray × ByteArray)} {k : ByteArray}
    (h : (tbl.map Prod.fst).all (fun x => !(x == k)) = true) : fnLookup tbl k = none := by
  induction tbl with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k1, v1⟩
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [fnLookup, h.1]; exact ih h.2

theorem m2v2B2FnLookup_of_hasBlob2Table {tbl : List (ByteArray × ByteArray)}
    (htbl : HasWhirM2V2Blob2Table tbl) {k v : ByteArray}
    (h : fnLookup whirM2V2_blob2_fnTable k = some v) :
    fnLookup tbl k = some v := by
  obtain ⟨tail, rfl⟩ := htbl
  rw [List.append_assoc]
  exact fnLookup_append_some h

theorem m2v2FnLookup_of_hasBlob2Table {tbl : List (ByteArray × ByteArray)}
    (htbl : HasWhirM2V2Blob2Table tbl) {k v : ByteArray}
    (hnotB2 : (whirM2V2_blob2_fnTable.map Prod.fst).all (fun x => !(x == k)) = true)
    (hne62 : (ByteArray.mk #[0x62] == k) = false)
    (h : fnLookup whirM2V2_fnTable k = some v) :
    fnLookup tbl k = some v := by
  obtain ⟨tail, rfl⟩ := htbl
  rw [List.append_assoc, b2_fnLookup_append_none (b2_fnLookup_none_of_keys hnotB2)]
  show (if (ByteArray.mk #[0x62] == k) then some whirM2V2_blob2 else fnLookup (whirM2V2_fnTable ++ tail) k) = some v
  rw [hne62]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact fnLookup_append_some h

theorem m2v2B2_lk_fn46 {fn : List (ByteArray × ByteArray)} (htbl : HasWhirM2V2Blob2Table fn) :
    fnLookup fn ByteArray.empty = some m2v2FnBody_46 :=
  m2v2FnLookup_of_hasBlob2Table htbl (by decide) (by decide) m2v2FnLookup_46

theorem m2v2B2_lk_fn47 {fn : List (ByteArray × ByteArray)} (htbl : HasWhirM2V2Blob2Table fn) :
    fnLookup fn (ByteArray.mk #[0x01]) = some m2v2FnBody_47 :=
  m2v2FnLookup_of_hasBlob2Table htbl (by decide) (by decide) m2v2FnLookup_47

theorem m2v2B2_lk_fn48 {fn : List (ByteArray × ByteArray)} (htbl : HasWhirM2V2Blob2Table fn) :
    fnLookup fn (ByteArray.mk #[0x02]) = some m2v2FnBody_48 :=
  m2v2FnLookup_of_hasBlob2Table htbl (by decide) (by decide) m2v2FnLookup_48

theorem m2v2B2_lk_fn49 {fn : List (ByteArray × ByteArray)} (htbl : HasWhirM2V2Blob2Table fn) :
    fnLookup fn (ByteArray.mk #[0x03]) = some m2v2FnBody_49 :=
  m2v2FnLookup_of_hasBlob2Table htbl (by decide) (by decide) m2v2FnLookup_49

theorem m2v2B2_lk_fn51 {fn : List (ByteArray × ByteArray)} (htbl : HasWhirM2V2Blob2Table fn) :
    fnLookup fn (ByteArray.mk #[0x05]) = some m2v2FnBody_51 :=
  m2v2FnLookup_of_hasBlob2Table htbl (by decide) (by decide) m2v2FnLookup_51

theorem m2v2B2_lk_fn54 {fn : List (ByteArray × ByteArray)} (htbl : HasWhirM2V2Blob2Table fn) :
    fnLookup fn (ByteArray.mk #[0x08]) = some m2v2FnBody_54 :=
  m2v2FnLookup_of_hasBlob2Table htbl (by decide) (by decide) m2v2FnLookup_54

/-! ## Section 2: Packed-17B Arithmetic & Field Algebra Helpers -/

theorem b2_ef3_add_comm (a b : EF3) : EF3.add a b = EF3.add b a := by
  unfold EF3.add fAdd; simp only [EF3.mk.injEq, Int.add_comm, and_self]

theorem b2_ef3_mul_comm (a b : EF3) : EF3.mul a b = EF3.mul b a := by
  unfold EF3.mul; simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> apply congrArg (· % P)
  · simp only [Int.mul_comm, Int.add_comm]
  · simp only [Int.mul_comm, Int.add_comm, Int.add_left_comm]
  · simp only [Int.mul_comm, Int.add_comm, Int.add_left_comm]

private theorem b2_fadd_assoc (x y z : Int) : ((x + y) % P + z) % P = (x + (y + z) % P) % P := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, Int.add_assoc]
  symm; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

theorem b2_ef3_add_assoc (a b c : EF3) : EF3.add (EF3.add a b) c = EF3.add a (EF3.add b c) := by
  unfold EF3.add fAdd; simp only [EF3.mk.injEq]
  exact ⟨b2_fadd_assoc _ _ _, b2_fadd_assoc _ _ _, b2_fadd_assoc _ _ _⟩

theorem b2_ef3_scale_scale (e : EF3) (k1 k2 : Int) :
    EF3.scale (EF3.scale e k1) k2 = EF3.scale e (k1 * k2) := by
  unfold EF3.scale fMul; simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> (rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.mul_assoc])

theorem b2_ef3_scale_add (a b : EF3) (k : Int) :
    EF3.scale (EF3.add a b) k = EF3.add (EF3.scale a k) (EF3.scale b k) := by
  unfold EF3.scale EF3.add fAdd fMul; simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> (
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.add_mul, Int.add_emod])

theorem b2_ef3_scale_one (e : EF3) (he : e.canonical) : EF3.scale e 1 = e := by
  cases e with | mk c0 c1 c2 =>
  unfold EF3.scale fMul; simp only [Int.mul_one, EF3.mk.injEq]
  exact ⟨Int.emod_eq_of_lt he.1.1 he.1.2, Int.emod_eq_of_lt he.2.1.1 he.2.1.2,
         Int.emod_eq_of_lt he.2.2.1 he.2.2.2⟩

theorem b2_ef3_add_zero (e : EF3) (he : e.canonical) : EF3.add e EF3.zero = e := by
  cases e with | mk c0 c1 c2 =>
  unfold EF3.add EF3.zero fAdd; simp only [Int.add_zero, EF3.mk.injEq]
  exact ⟨Int.emod_eq_of_lt he.1.1 he.1.2, Int.emod_eq_of_lt he.2.1.1 he.2.1.2,
         Int.emod_eq_of_lt he.2.2.1 he.2.2.2⟩

theorem b2_ef3_zero_add (e : EF3) (he : e.canonical) : EF3.add EF3.zero e = e := by
  rw [b2_ef3_add_comm]; exact b2_ef3_add_zero e he

theorem b2_ef3_one_canon : EF3.one.canonical := by
  unfold EF3.canonical EF3.one FpCanon P; decide

theorem b2_packedBound_mul_nat_pos {M k : Nat} {w : Int} (hk : 0 < k) (hMk : M * k ≤ 256 ^ 17)
    (hw : PackedBound M w) :
    PackedBound (M * k) (w * Int.ofNat k) ∧
    unpack17 (w * Int.ofNat k) = EF3.scale (unpack17 w) (Int.ofNat k) := by
  rcases hw with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  have hMle : M ≤ 256 ^ 17 := Nat.le_trans (Nat.le_mul_of_pos_right M hk) hMk
  have hEq : Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) * Int.ofNat k =
      Int.ofNat (a0 * k + 256 ^ 17 * (a1 * k + 256 ^ 17 * (a2 * k))) :=
    congrArg Int.ofNat (by simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm])
  have hk0 : a0 * k < M * k := Nat.mul_lt_mul_of_pos_right ha0 hk
  have hk1 : a1 * k < M * k := Nat.mul_lt_mul_of_pos_right ha1 hk
  have hk2 : a2 * k < M * k := Nat.mul_lt_mul_of_pos_right ha2 hk
  rw [hEq]
  refine ⟨⟨a0 * k, a1 * k, a2 * k, hk0, hk1, hk2, rfl⟩, ?_⟩
  rw [unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.scale fMul; simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> (rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; rfl)

theorem b2_packedBound_mul_nat_ge1 {M k : Nat} {w : Int} (hMk : M * max k 1 ≤ 256 ^ 17)
    (hw : PackedBound M w) :
    PackedBound (M * max k 1) (w * Int.ofNat k) ∧
    unpack17 (w * Int.ofNat k) = EF3.scale (unpack17 w) (Int.ofNat k) := by
  by_cases hk : k = 0
  · subst hk
    have hMpos : 0 < M := by rcases hw with ⟨a0, _, _, ha0, _, _, _⟩; omega
    have hZ : w * Int.ofNat 0 = 0 := Int.mul_zero w
    rw [hZ]
    refine ⟨sc_packedBound_zero (M * max 0 1) (Nat.mul_pos hMpos (by decide)), ?_⟩
    unfold unpack17 EF3.scale fMul; simp [EF3.mk.injEq]
  · have hpos : 0 < k := Nat.pos_of_ne_zero hk
    have hmax : max k 1 = k := Nat.max_eq_left hpos
    rw [hmax] at hMk ⊢
    exact b2_packedBound_mul_nat_pos hpos hMk hw

private theorem b2_ofNat_pack3_sub (a0 a1 a2 b0 b1 b2 : Nat) (h0 : b0 ≤ a0) (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) :
    Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) -
    Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) =
    Int.ofNat ((a0 - b0) + 256 ^ 17 * ((a1 - b1) + 256 ^ 17 * (a2 - b2))) := by
  have hEq : (a0 - b0) + 256 ^ 17 * ((a1 - b1) + 256 ^ 17 * (a2 - b2)) +
      (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) = a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2) := by
    have e0 : (a0 - b0) + b0 = a0 := Nat.sub_add_cancel h0
    have e1 : (a1 - b1) + b1 = a1 := Nat.sub_add_cancel h1
    have e2 : (a2 - b2) + b2 = a2 := Nat.sub_add_cancel h2
    simp only [Nat.mul_add]
    omega
  have hI : Int.ofNat ((a0 - b0) + 256 ^ 17 * ((a1 - b1) + 256 ^ 17 * (a2 - b2))) +
      Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) =
      Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) := congrArg Int.ofNat hEq
  omega

theorem b2_packedBound_sub_p {M : Nat} {wa wb : Int} (hM : M + PNat ≤ 256 ^ 17)
    (hwa : PackedBound M wa) (hwb : PackedBound PNat wb) :
    PackedBound (M + PNat) (wa + P_PACKED - wb) ∧
    unpack17 (wa + P_PACKED - wb) = EF3.sub (unpack17 wa) (unpack17 wb) := by
  rcases hwa with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  rcases hwb with ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  have hPpack : P_PACKED = Int.ofNat (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) := by
    unfold P_PACKED PNat B136 B272 P; decide
  have hAdd : Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) + P_PACKED =
      Int.ofNat ((a0 + PNat) + 256 ^ 17 * ((a1 + PNat) + 256 ^ 17 * (a2 + PNat))) := by
    rw [hPpack]
    exact congrArg Int.ofNat (by simp only [Nat.mul_add]; omega)
  rw [hAdd, b2_ofNat_pack3_sub _ _ _ _ _ _ (by omega) (by omega) (by omega)]
  refine ⟨⟨a0 + PNat - b0, a1 + PNat - b1, a2 + PNat - b2, by omega, by omega, by omega, rfl⟩, ?_⟩
  rw [unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.sub fSub; simp only [EF3.mk.injEq]
  have hPN : Int.ofNat PNat = P := by unfold PNat P; decide
  have hSub : ∀ a b : Nat, b < PNat →
      (Int.ofNat (a + PNat - b)) % P = ((Int.ofNat a % P) - (Int.ofNat b % P) + P) % P := fun a b hb => by
    have hcast : Int.ofNat (a + PNat - b) = Int.ofNat a - Int.ofNat b + P := by
      have : (a + PNat - b) + b = a + PNat := Nat.sub_add_cancel (by omega)
      have hi : Int.ofNat (a + PNat - b) + Int.ofNat b = Int.ofNat a + Int.ofNat PNat :=
        congrArg Int.ofNat this
      rw [hPN] at hi; omega
    rw [hcast, Int.add_emod_right, Int.add_emod_right, Int.sub_emod]
  exact ⟨hSub a0 b0 hb0, hSub a1 b1 hb1, hSub a2 b2 hb2⟩

/-- The 51-byte constant in `b2Fn63` (`0x7b`): `16 * P^2` in every 136-bit lane. -/
def m2v2B2_16P2_BYTES : ByteArray :=
  ByteArray.mk #[0x10, 0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x2f, 0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x0f,
                 0x10, 0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x2f, 0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x0f,
                 0x10, 0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x2f, 0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x0f]

def m2v2B2_16P2_NAT : Nat :=
  16 * PNat ^ 2 + 256 ^ 17 * (16 * PNat ^ 2 + 256 ^ 17 * (16 * PNat ^ 2))

def m2v2B2_16P2_PK : Int := Int.ofNat m2v2B2_16P2_NAT

theorem b2_16p2_enc : m2v2B2_16P2_BYTES = encodeScriptNum m2v2B2_16P2_PK :=
  (encodeScriptNum_of_pos_bytes m2v2B2_16P2_NAT m2v2B2_16P2_BYTES.data.toList m2v2B2_16P2_BYTES
    (by unfold m2v2B2_16P2_BYTES; decide)
    (by unfold m2v2B2_16P2_BYTES; decide)
    (by unfold m2v2B2_16P2_BYTES m2v2B2_16P2_NAT PNat; decide)
    (by unfold m2v2B2_16P2_NAT PNat; decide)
    (by unfold m2v2B2_16P2_BYTES; decide)).symm

theorem b2_16p2_fits : FitsNum m2v2B2_16P2_PK := by
  have hB : PackedBound (16 * PNat ^ 2 + 1) m2v2B2_16P2_PK :=
    ⟨16 * PNat ^ 2, 16 * PNat ^ 2, 16 * PNat ^ 2, by omega, by omega, by omega, rfl⟩
  exact packedBound_fitsNum (by unfold PNat; decide) hB

theorem b2_packedBound_16p2_sub {w : Int} (hw : PackedBound (15 * (1 * 1) * PNat ^ 2) w) :
    PackedBound (16 * PNat ^ 2 + 1) (m2v2B2_16P2_PK - w) ∧
    unpack17 (m2v2B2_16P2_PK - w) = ef3Neg (unpack17 w) := by
  rcases hw with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  have h16lt : 16 * PNat ^ 2 + 1 < 256 ^ 17 := by unfold PNat; decide
  have h15le : 15 * (1 * 1) * PNat ^ 2 < 16 * PNat ^ 2 := by unfold PNat; decide
  have hEq : m2v2B2_16P2_PK - Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) =
      Int.ofNat ((16 * PNat ^ 2 - a0) + 256 ^ 17 * ((16 * PNat ^ 2 - a1) + 256 ^ 17 * (16 * PNat ^ 2 - a2))) :=
    b2_ofNat_pack3_sub _ _ _ _ _ _ (by omega) (by omega) (by omega)
  rw [hEq]
  refine ⟨⟨16 * PNat ^ 2 - a0, 16 * PNat ^ 2 - a1, 16 * PNat ^ 2 - a2,
           by omega, by omega, by omega, rfl⟩, ?_⟩
  rw [unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold ef3Neg; simp only [EF3.mk.injEq]
  have h16P : Int.ofNat (16 * PNat ^ 2) = (16 * P) * P := by unfold PNat P; decide
  have hNeg : ∀ a : Nat, a < 16 * PNat ^ 2 →
      (Int.ofNat (16 * PNat ^ 2 - a)) % P = (P - (Int.ofNat a % P) % P) % P := fun a ha => by
    have h1 : Int.ofNat (16 * PNat ^ 2 - a) = (P - Int.ofNat a % P) + (16 * P - 1 - Int.ofNat a / P) * P := by
      have : (16 * PNat ^ 2 - a) + a = 16 * PNat ^ 2 := Nat.sub_add_cancel (by omega)
      have hi : Int.ofNat (16 * PNat ^ 2 - a) + Int.ofNat a = Int.ofNat (16 * PNat ^ 2) := congrArg Int.ofNat this
      have hdm := Int.mul_ediv_add_emod (Int.ofNat a) P
      rw [h16P] at hi
      have hmul : (16 * P - 1 - Int.ofNat a / P) * P = 16 * P * P - P - P * (Int.ofNat a / P) := by
        simp only [Int.sub_mul, Int.one_mul, Int.mul_comm (Int.ofNat a / P) P]
      omega
    rw [h1, Int.add_mul_emod_self_right, Int.emod_emod]
  exact ⟨hNeg a0 (by omega), hNeg a1 (by omega), hNeg a2 (by omega)⟩

theorem b2_ef3_add_neg (a b : EF3) : EF3.add a (ef3Neg b) = EF3.sub a b := by
  unfold EF3.add ef3Neg EF3.sub fAdd fSub; simp only [EF3.mk.injEq]
  have h : ∀ x y : Int, (x + (P - y % P) % P) % P = (x - y + P) % P := fun x y => by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have h1 : x + (P - y % P) = (x - y + P) + (y / P) * P := by
      have hdm := Int.mul_ediv_add_emod y P
      rw [Int.mul_comm] at hdm; omega
    rw [h1, Int.add_mul_emod_self_right]
  exact ⟨h _ _, h _ _, h _ _⟩

theorem b2_one_minus_pack (a : EF3) (ha : a.canonical) :
    PackedBound (PNat + 2) (P_PACKED + 1 - pack17 a) ∧
    unpack17 (P_PACKED + 1 - pack17 a) = ef3OneMinus a := by
  have h1 : PackedBound 2 (pack17 EF3.one) := by
    refine ⟨1, 0, 0, by decide, by decide, by decide, ?_⟩
    unfold pack17 EF3.one B136 B272; decide
  have hOne : pack17 EF3.one = 1 := by unfold pack17 EF3.one B136 B272; decide
  have ⟨hB, hU⟩ := b2_packedBound_sub_p (M := 2) (by unfold PNat; decide) h1 (pack17_packedBound a ha)
  rw [hOne] at hB hU
  have hComm : (1 : Int) + P_PACKED - pack17 a = P_PACKED + 1 - pack17 a := by omega
  rw [hComm] at hB hU
  have hU1 : unpack17 1 = EF3.one := by rw [← hOne]; exact unpack17_pack17 EF3.one b2_ef3_one_canon
  rw [hU1, unpack17_pack17 a ha] at hU
  exact ⟨sc_packedBound_mono (by omega) hB, hU⟩

private theorem b2_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) rfl).symm
private theorem b2_enc_48 : ByteArray.mk #[0x30] = encodeScriptNum (Int.ofNat 48) :=
  (encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) rfl).symm
private theorem b2_enc_51 : ByteArray.mk #[0x33] = encodeScriptNum (Int.ofNat 51) :=
  (encodeScriptNum_of_pos_bytes 51 [0x33] _ (by decide) (by decide) (by decide) (by decide) rfl).symm
private theorem b2_enc_72 : ByteArray.mk #[0x48] = encodeScriptNum (Int.ofNat 72) :=
  (encodeScriptNum_of_pos_bytes 72 [0x48] _ (by decide) (by decide) (by decide) (by decide) rfl).symm
private theorem b2_enc_96 : ByteArray.mk #[0x60] = encodeScriptNum (Int.ofNat 96) :=
  (encodeScriptNum_of_pos_bytes 96 [0x60] _ (by decide) (by decide) (by decide) (by decide) rfl).symm
private theorem b2_enc_120 : ByteArray.mk #[0x78] = encodeScriptNum (Int.ofNat 120) :=
  (encodeScriptNum_of_pos_bytes 120 [0x78] _ (by decide) (by decide) (by decide) (by decide) rfl).symm

private theorem b2_decodeNatLE_lt (l : List UInt8) : decodeNatLE l < 256 ^ l.length := by
  induction l with
  | nil => decide
  | cons b tl ih =>
    simp only [decodeNatLE, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toFin.isLt
    omega

private theorem b2_decodeNatLE_append (xs ys : List UInt8) :
    decodeNatLE (xs ++ ys) = decodeNatLE xs + 256 ^ xs.length * decodeNatLE ys := by
  induction xs with
  | nil => simp [decodeNatLE]
  | cons x tl ih =>
    simp only [List.cons_append, decodeNatLE, List.length_cons, Nat.pow_succ, ih, Nat.mul_add]
    rw [Nat.mul_comm (256 ^ tl.length) 256, Nat.mul_assoc 256]; omega

private theorem b2_ba_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ba_ext; simp only [ba_data_append, Array.append_assoc]

theorem b2_decodeEF3_24_bin2num (b24 : ByteArray) (hb24 : b24.size = 24) :
    let full := (b24.extract 0 8 ++ ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]) ++
      ((b24.extract 8 16 ++ ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]) ++
       (b24.extract 16 24 ++ ByteArray.mk #[0x00]))
    decodeScriptNum full = pack17 (decodeEF3_24 b24) ∧
    FitsNum (decodeScriptNum full) := by
  intro full
  let s0 := b24.extract 0 8; let s1 := b24.extract 8 16; let s2 := b24.extract 16 24
  let z9 := ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h0 : s0.size = 8 := by rw [ba_size_extract b24 0 8 (by decide)]; omega
  have h1 : s1.size = 8 := by rw [ba_size_extract b24 8 16 (by decide)]; omega
  have h2 : s2.size = 8 := by rw [ba_size_extract b24 16 24 (by decide)]; omega
  have hfullEq : full = (s0 ++ z9 ++ s1 ++ z9 ++ s2) ++ ByteArray.mk #[0x00] := by
    dsimp only [full, s0, s1, s2, z9]; simp only [b2_ba_append_assoc]
  have hdecFull : decodeScriptNum full = Int.ofNat (decodeNatLE (s0 ++ z9 ++ s1 ++ z9 ++ s2).data.toList) := by
    rw [hfullEq]; exact decodeScriptNum_append_zeroByte _
  have htoList : (s0 ++ z9 ++ s1 ++ z9 ++ s2).data.toList =
      s0.data.toList ++ z9.data.toList ++ s1.data.toList ++ z9.data.toList ++ s2.data.toList := by
    simp only [ba_data_append, Array.toList_append]
  have hl0 : s0.data.toList.length = 8 := h0
  have hl1 : s1.data.toList.length = 8 := h1
  have hl2 : s2.data.toList.length = 8 := h2
  have hlz : z9.data.toList.length = 9 := rfl
  have hdz : decodeNatLE z9.data.toList = 0 := rfl
  have hnat : decodeNatLE (s0 ++ z9 ++ s1 ++ z9 ++ s2).data.toList =
      decodeNatLE s0.data.toList +
      256 ^ 17 * decodeNatLE s1.data.toList +
      256 ^ 34 * decodeNatLE s2.data.toList := by
    rw [htoList]
    simp only [b2_decodeNatLE_append, List.length_append, hl0, hl1, hlz, hdz, Nat.mul_zero, Nat.add_zero]
  have h34 : 256 ^ 34 = 256 ^ 17 * 256 ^ 17 := (Nat.pow_add 256 17 17).symm
  have hEq : decodeScriptNum full = pack17 (decodeEF3_24 b24) := by
    rw [hdecFull, hnat]
    unfold pack17 decodeEF3_24 B272
    rw [decodeScriptNum_append_zeroByte s0, decodeScriptNum_append_zeroByte s1, decodeScriptNum_append_zeroByte s2]
    have hB136 : Int.ofNat (256 ^ 17) = B136 := by unfold B136; decide
    have hMul : ∀ a b : Nat, Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := fun _ _ => rfl
    have hAdd : ∀ a b : Nat, Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := fun _ _ => rfl
    have hB272 : Int.ofNat (256 ^ 34) = B136 * B136 := by rw [h34, hMul, hB136]
    rw [hAdd, hAdd, hMul, hMul, hB136, hB272, Int.mul_comm B136, Int.mul_comm (B136 * B136)]
  refine ⟨hEq, ?_⟩
  rw [hdecFull, hnat]
  have hn0 : decodeNatLE s0.data.toList < 256 ^ 8 := by rw [← hl0]; exact b2_decodeNatLE_lt _
  have hn1 : decodeNatLE s1.data.toList < 256 ^ 8 := by rw [← hl1]; exact b2_decodeNatLE_lt _
  have hn2 : decodeNatLE s2.data.toList < 256 ^ 8 := by rw [← hl2]; exact b2_decodeNatLE_lt _
  have hPB : PackedBound (256 ^ 8) (Int.ofNat (decodeNatLE s0.data.toList + 256 ^ 17 * decodeNatLE s1.data.toList + 256 ^ 34 * decodeNatLE s2.data.toList)) :=
    ⟨decodeNatLE s0.data.toList, decodeNatLE s1.data.toList, decodeNatLE s2.data.toList, hn0, hn1, hn2,
      congrArg Int.ofNat (by rw [h34, Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc])⟩
  have hle8 : 256 ^ 8 ≤ 128 * 256 ^ 16 := by
    have h1 : 256 ^ 8 ≤ 256 ^ 16 := Nat.pow_le_pow_right (by decide) (by decide)
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_left _ (by decide))
  exact packedBound_fitsNum hle8 hPB

private theorem b2_decode_ef3_slice_getD (bs : ByteArray) (n i : Nat) (hi : i < n) :
    (m2v2DecodeEF3Slice bs 0 n).getD i EF3.zero = decodeEF3_24 (bs.extract (24 * i) (24 * (i + 1))) := by
  unfold m2v2DecodeEF3Slice
  simp only [List.getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some, Nat.zero_add]

/-- Direct 17-op `RunsTo` lemma for the inline 24-byte EF3 → `pack17` unpacker:
    `8 SPLIT, 8 SPLIT, PUSH 00, CAT, SWAP, PUSH 9z, CAT, SWAP, CAT, SWAP, PUSH 9z, CAT, SWAP, CAT, BIN2NUM`. -/
theorem b2_unpack24_runs {ops : Array Opcode} {ip0 cs : Nat} {cfg : VmConfig} (hcfg : OkCfg cfg)
    {fn : List (ByteArray × ByteArray)} {ctrl : List ControlEntry} (hact : executionIsActive ctrl = true)
    {alt rest : List ByteArray} {tx : Tx} {idx : Nat} {b24 : ByteArray} (hb24 : b24.size = 24)
    (h0 : ∃ h, ops[ip0 + 0]'h = .opSmallInt 8)
    (h1 : ∃ h, ops[ip0 + 1]'h = .opSplit)
    (h2 : ∃ h, ops[ip0 + 2]'h = .opSmallInt 8)
    (h3 : ∃ h, ops[ip0 + 3]'h = .opSplit)
    (h4 : ∃ h, ops[ip0 + 4]'h = .push (.direct 1) (ByteArray.mk #[0x00]))
    (h5 : ∃ h, ops[ip0 + 5]'h = .opCat)
    (h6 : ∃ h, ops[ip0 + 6]'h = .opSwap)
    (h7 : ∃ h, ops[ip0 + 7]'h = .push (.direct 9) (ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]))
    (h8 : ∃ h, ops[ip0 + 8]'h = .opCat)
    (h9 : ∃ h, ops[ip0 + 9]'h = .opSwap)
    (h10 : ∃ h, ops[ip0 + 10]'h = .opCat)
    (h11 : ∃ h, ops[ip0 + 11]'h = .opSwap)
    (h12 : ∃ h, ops[ip0 + 12]'h = .push (.direct 9) (ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]))
    (h13 : ∃ h, ops[ip0 + 13]'h = .opCat)
    (h14 : ∃ h, ops[ip0 + 14]'h = .opSwap)
    (h15 : ∃ h, ops[ip0 + 15]'h = .opCat)
    (h16 : ∃ h, ops[ip0 + 16]'h = .opBin2Num) :
    RunsTo 17
      { ops, ip := ip0, codeSep := cs, stack := b24 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := ip0 + 17, codeSep := cs,
        stack := encodeScriptNum (pack17 (decodeEF3_24 b24)) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  rcases h0 with ⟨hi0, ho0⟩; rcases h1 with ⟨hi1, ho1⟩; rcases h2 with ⟨hi2, ho2⟩
  rcases h3 with ⟨hi3, ho3⟩; rcases h4 with ⟨hi4, ho4⟩; rcases h5 with ⟨hi5, ho5⟩
  rcases h6 with ⟨hi6, ho6⟩; rcases h7 with ⟨hi7, ho7⟩; rcases h8 with ⟨hi8, ho8⟩
  rcases h9 with ⟨hi9, ho9⟩; rcases h10 with ⟨hi10, ho10⟩; rcases h11 with ⟨hi11, ho11⟩
  rcases h12 with ⟨hi12, ho12⟩; rcases h13 with ⟨hi13, ho13⟩; rcases h14 with ⟨hi14, ho14⟩
  rcases h15 with ⟨hi15, ho15⟩; rcases h16 with ⟨hi16, ho16⟩
  have h16sz : (b24.extract 8 b24.size).size = 16 := by rw [ba_size_extract b24 8 b24.size (by omega)]; omega
  have h0sz : (b24.extract 0 8).size = 8 := by rw [ba_size_extract b24 0 8 (by decide)]; omega
  have h1sz : (b24.extract 8 16).size = 8 := by rw [ba_size_extract b24 8 16 (by decide)]; omega
  have h2sz : (b24.extract 16 24).size = 8 := by rw [ba_size_extract b24 16 24 (by decide)]; omega
  have he1 : (b24.extract 8 b24.size).extract 0 8 = b24.extract 8 16 := by
    have h := m2v2_ba_extract_shift b24 8 16 0 8 (by omega) (by decide) (by decide)
    rw [show 8 + 16 = b24.size by omega] at h; exact h
  have he2 : (b24.extract 8 b24.size).extract 8 (b24.extract 8 b24.size).size = b24.extract 16 24 := by
    rw [h16sz]
    have h := m2v2_ba_extract_shift b24 8 16 8 16 (by omega) (by decide) (by decide)
    rw [show 8 + 16 = b24.size by omega] at h
    exact h.trans (by rw [hb24])
  have ⟨hcat, hfitCat⟩ := b2_decodeEF3_24_bin2num b24 hb24
  have h1z : (ByteArray.mk #[0x00]).size = 1 := rfl
  have h9z : (ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]).size = 9 := rfl
  have hc1 : (b24.extract 16 24 ++ ByteArray.mk #[0x00]).data.size ≤ 10000 := by
    show (b24.extract 16 24 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [m2v2_ba_size_append, h2sz, h1z]; omega
  have hc2 : (b24.extract 8 16 ++ ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]).data.size ≤ 10000 := by
    show (b24.extract 8 16 ++ ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]).size ≤ 10000; rw [m2v2_ba_size_append, h1sz, h9z]; omega
  have hc3 : ((b24.extract 8 16 ++ ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]) ++ (b24.extract 16 24 ++ ByteArray.mk #[0x00])).data.size ≤ 10000 := by
    show ((b24.extract 8 16 ++ ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]) ++ (b24.extract 16 24 ++ ByteArray.mk #[0x00])).size ≤ 10000
    repeat rw [m2v2_ba_size_append]
    rw [h1sz, h2sz, h1z, h9z]; omega
  have hc4 : (b24.extract 0 8 ++ ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]).data.size ≤ 10000 := by
    show (b24.extract 0 8 ++ ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]).size ≤ 10000; rw [m2v2_ba_size_append, h0sz, h9z]; omega
  have hc5 : ((b24.extract 0 8 ++ ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]) ++ ((b24.extract 8 16 ++ ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]) ++ (b24.extract 16 24 ++ ByteArray.mk #[0x00]))).data.size ≤ 10000 := by
    show ((b24.extract 0 8 ++ ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]) ++ ((b24.extract 8 16 ++ ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]) ++ (b24.extract 16 24 ++ ByteArray.mk #[0x00]))).size ≤ 10000
    repeat rw [m2v2_ba_size_append]
    rw [h0sz, h1sz, h2sz, h1z, h9z]; omega
  apply rt_cast_cost (show 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))))))))) = 17 by decide)
  apply rt_smallInt 8 hact hi0 ho0
  apply rt_split hcfg hact hi1 ho1 (fitsNum_small 8 (by decide)) (by omega)
  apply rt_smallInt 8 hact hi2 ho2
  apply rt_split hcfg hact hi3 ho3 (fitsNum_small 8 (by decide)) (by omega)
  rw [he1, he2]
  apply rt_push (.direct 1) _ hcfg hact hi4 ho4 (by decide) (by decide)
  apply rt_cat hcfg hact hi5 ho5 hc1
  apply rt_swap hact hi6 ho6
  apply rt_push (.direct 9) _ hcfg hact hi7 ho7 (by decide) (by decide)
  apply rt_cat hcfg hact hi8 ho8 hc2
  apply rt_swap hact hi9 ho9
  apply rt_cat hcfg hact hi10 ho10 hc3
  apply rt_swap hact hi11 ho11
  apply rt_push (.direct 9) _ hcfg hact hi12 ho12 (by decide) (by decide)
  apply rt_cat hcfg hact hi13 ho13 hc4
  apply rt_swap hact hi14 ho14
  apply rt_cat hcfg hact hi15 ho15 hc5
  apply rt_bin2num hcfg hact hi16 ho16 hc5 hfitCat
  rw [hcat]
  exact runsTo_refl _

/-! ## Section 3: Certification of All 19 Foundational `blob2` Functions -/

/-- `blob2 fn0` (`id = 0x48`, 4 ops, cost `38`): `OVER, MULE_PK, TOALT`. -/
theorem cert_m2v2_b2Fn0_OVER_MUL_TOALT :
    FnSpec m2v2B2FnOps_0 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 38 ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum (pack17 b) :: encodeScriptNum (pack17 a) :: rest ∧
        sout = encodeScriptNum (pack17 a) :: rest ∧
        altOut = encodeScriptNum (pack17 (EF3.mul b a)) :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, a, b, rest, ha, hb, rfl, rfl, rfl⟩
  have hlk0 := m2v2B2_lk_fn46 htbl
  apply rt_cast_cost (show 1+(1+((1+34)+(1+0))) = 38 by decide)
  apply rt_over hact (by decide) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 b, pack17 a, encodeScriptNum (pack17 a) :: rest,
     by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound b hb),
     sc_packedBound_mono (by omega) (pack17_packedBound a ha),
     rfl, by rw [unpack17_pack17 b hb, unpack17_pack17 a ha]⟩
  apply rt_toAlt hact (by decide) rfl
  exact runsTo_refl _

/-- `blob2 fn2` (`id = 0x79`, 5 ops, cost `5`): 24B→51B lane-padding step. -/
theorem cert_m2v2_b2Fn2_PAD9_SWAP :
    FnSpec m2v2B2FnOps_2 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 5 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b c : ByteArray) (rest : List ByteArray),
        b.size + a.size ≤ 10000 ∧ c.size + 9 ≤ 10000 ∧
        sin = a :: b :: c :: rest ∧
        sout = (b ++ a) :: (c ++ ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, a, b, c, rest, hba, hc9, rfl, rfl⟩
  apply rt_cast_cost (show 1+(1+(1+(1+(1+0)))) = 5 by decide)
  apply rt_cat hcfg hact (by decide) rfl (by change (b ++ a).size ≤ 10000; rw [m2v2_ba_size_append]; exact hba)
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_cat hcfg hact (by decide) rfl (by change (c ++ _).size ≤ 10000; rw [m2v2_ba_size_append]; exact hc9)
  apply rt_swap hact (by decide) rfl
  exact runsTo_refl _

/-- `blob2 fn47` (`id = 0x4b`, 9 ops, cost `9`): slices a 4-byte LE u32 at `off` from `blob`
    and multiplies it into packed `w` (`w * u32`). -/
theorem cert_m2v2_b2Fn47_READ_U32_MUL :
    FnSpec m2v2B2FnOps_47 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 9 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob : ByteArray) (off : Nat) (w : Int) (rest : List ByteArray),
        off + 4 ≤ blob.size ∧ FitsNum (Int.ofNat off) ∧ FitsNum w ∧
        FitsNum (w * Int.ofNat (m2v2ReadU32LE blob off)) ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: encodeScriptNum w :: rest ∧
        sout = encodeScriptNum (w * Int.ofNat (m2v2ReadU32LE blob off)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, blob, off, w, rest, hle, hoff, hw, hmul, rfl, rfl⟩
  have h1 : off ≤ blob.size := by omega
  have hsz : (blob.extract off blob.size).size = blob.size - off := by
    rw [ba_size_extract blob off blob.size h1]; omega
  have he4 : (blob.extract off blob.size).extract 0 4 = blob.extract off (off + 4) := by
    have h := m2v2_ba_extract_shift blob off (blob.size - off) 0 4 (by omega) (by omega) (by omega)
    rw [show off + (blob.size - off) = blob.size by omega] at h
    exact h
  have h4sz : (blob.extract off (off + 4)).size = 4 := by
    rw [ba_size_extract blob off (off + 4) (by omega)]; omega
  have hdec : decodeScriptNum (blob.extract off (off + 4) ++ ByteArray.mk #[0x00]) =
      Int.ofNat (m2v2ReadU32LE blob off) := by
    unfold m2v2ReadU32LE
    exact decodeScriptNum_append_zeroByte (blob.extract off (off + 4))
  have hfitU : FitsNum (Int.ofNat (m2v2ReadU32LE blob off)) := by
    have hlt := b2_decodeNatLE_lt (blob.extract off (off + 4)).data.toList
    have hlen : (blob.extract off (off + 4)).data.toList.length = 4 := by
      rw [Array.length_toList]; exact h4sz
    rw [hlen] at hlt
    exact fitsNum_small (m2v2ReadU32LE blob off) (Nat.lt_trans hlt (by decide))
  have h1z : (ByteArray.mk #[0x00]).size = 1 := rfl
  apply rt_cast_cost (show 1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))) = 9 by decide)
  apply rt_split hcfg hact (by decide) rfl hoff h1
  apply rt_nip hact (by decide) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) (by omega)
  apply rt_drop hact (by decide) rfl
  rw [he4]
  have hc41 : (blob.extract off (off + 4) ++ ByteArray.mk #[0x00]).data.size ≤ 10000 := by
    show (blob.extract off (off + 4) ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [m2v2_ba_size_append, h4sz, h1z]; omega
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_cat hcfg hact (by decide) rfl hc41
  apply rt_bin2num hcfg hact (by decide) rfl hc41 (by rw [hdec]; exact hfitU)
  rw [hdec]
  apply rt_mul hcfg hact (by decide) rfl hw hfitU hmul
  exact runsTo_refl _

/-- `blob2 fn48` (`id = 0x57`, 13 ops, cost `13`): drops exactly 26 items from the stack. -/
theorem cert_m2v2_b2Fn48_DROP26 :
    FnSpec m2v2B2FnOps_48 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 13 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (pre rest : List ByteArray),
        pre.length = 26 ∧ sin = pre ++ rest ∧ sout = rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, pre, rest, hlen, rfl, rfl⟩
  have hstep : ∀ (k ip : Nat) (p : List ByteArray),
      ip + k = 13 → p.length = 2 * k →
      RunsTo k { ops := m2v2B2FnOps_48, ip := ip, codeSep := cs, stack := p ++ sout,
                 altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
               { ops := m2v2B2FnOps_48, ip := 13, codeSep := cs, stack := sout,
                 altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero =>
      intro ip p hip hp
      cases p with
      | nil => rw [show ip = 13 by omega]; exact runsTo_refl _
      | cons _ _ => simp at hp
    | succ m ih =>
      intro ip p hip hp
      cases p with
      | nil => simp at hp
      | cons a p1 =>
        cases p1 with
        | nil => simp at hp; omega
        | cons b tl =>
          simp only [List.length_cons] at hp
          have hop : m2v2B2FnOps_48[ip]'(by rw [m2v2B2FnOps_48_size]; omega) = .op2Drop := by
            have hlt : ip < 13 := by omega
            match ip, hlt with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ => rfl
          rw [Nat.add_comm m 1]
          exact rt_2drop hact (by rw [m2v2B2FnOps_48_size]; omega) hop (ih (ip + 1) tl (by omega) (by omega))
  exact hstep 13 0 pre rfl hlen

/-- `blob2 fn54` (`id = 0x67`, 12 ops, cost `22`): picks a 24-byte EF3 at depth `k` and unpacks
    it to `pack17 (decodeEF3_24 b24)` using `b2Fn2` (`0x79`) twice. -/
theorem cert_m2v2_b2Fn54_PICK_UNPACK24 :
    FnSpec m2v2B2FnOps_54 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 22 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (b24 : ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ rest[k]? = some b24 ∧ b24.size = 24 ∧
        sin = encodeScriptNum (Int.ofNat k) :: rest ∧
        sout = encodeScriptNum (pack17 (decodeEF3_24 b24)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, k, b24, rest, hfitk, hget, hb24, rfl, rfl⟩
  have hlk79 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_2
  have h16sz : (b24.extract 8 b24.size).size = 16 := by rw [ba_size_extract b24 8 b24.size (by omega)]; omega
  have h0sz : (b24.extract 0 8).size = 8 := by rw [ba_size_extract b24 0 8 (by decide)]; omega
  have h1sz : (b24.extract 8 16).size = 8 := by rw [ba_size_extract b24 8 16 (by decide)]; omega
  have h2sz : (b24.extract 16 24).size = 8 := by rw [ba_size_extract b24 16 24 (by decide)]; omega
  have he1 : (b24.extract 8 b24.size).extract 0 8 = b24.extract 8 16 := by
    have h := m2v2_ba_extract_shift b24 8 16 0 8 (by omega) (by decide) (by decide)
    rw [show 8 + 16 = b24.size by omega] at h; exact h
  have he2 : (b24.extract 8 b24.size).extract 8 (b24.extract 8 b24.size).size = b24.extract 16 24 := by
    rw [h16sz]
    have h := m2v2_ba_extract_shift b24 8 16 8 16 (by omega) (by decide) (by decide)
    rw [show 8 + 16 = b24.size by omega] at h
    exact h.trans (by rw [hb24])
  have ⟨hcat, hfitCat⟩ := b2_decodeEF3_24_bin2num b24 hb24
  have h1z : (ByteArray.mk #[0x00]).size = 1 := rfl
  have h9z : (ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]).size = 9 := rfl
  apply rt_cast_cost (show 1+(1+(1+(1+(1+(1+(1+((1+5)+(1+((1+5)+(1+(1+0))))))))))) = 22 by decide)
  apply rt_pick hcfg hact (by decide) rfl hfitk hget
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) (by omega)
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) (by omega)
  rw [he1, he2]
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn2_PAD9_SWAP hact (by decide) rfl hlk79 decode_m2v2B2FnBody_2
    ⟨hcfg, rfl, rfl, rfl, ByteArray.mk #[0x00], b24.extract 16 24, b24.extract 8 16, b24.extract 0 8 :: rest,
     by rw [h2sz, h1z]; omega, by rw [h1sz]; omega, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn2_PAD9_SWAP hact (by decide) rfl hlk79 decode_m2v2B2FnBody_2
    ⟨hcfg, rfl, rfl, rfl, b24.extract 16 24 ++ ByteArray.mk #[0x00],
     b24.extract 8 16 ++ ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0], b24.extract 0 8, rest,
     by rw [m2v2_ba_size_append, m2v2_ba_size_append, h1sz, h2sz, h1z, h9z]; omega,
     by rw [h0sz]; omega, rfl, rfl⟩
  have hc5 : ((b24.extract 0 8 ++ ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]) ++ ((b24.extract 8 16 ++ ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]) ++ (b24.extract 16 24 ++ ByteArray.mk #[0x00]))).data.size ≤ 10000 := by
    show ((b24.extract 0 8 ++ ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]) ++ ((b24.extract 8 16 ++ ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]) ++ (b24.extract 16 24 ++ ByteArray.mk #[0x00]))).size ≤ 10000
    repeat rw [m2v2_ba_size_append]
    rw [h0sz, h1sz, h2sz, h1z, h9z]; omega
  apply rt_cat hcfg hact (by decide) rfl hc5
  apply rt_bin2num hcfg hact (by decide) rfl hc5 hfitCat
  rw [hcat]
  exact runsTo_refl _

/-- `blob2 fn58` (`id = 0x10`, 5 ops, cost `39`): fused multiply-add `EF3.add acc (EF3.mul a b)`
    for arbitrary bounded packed inputs (`ma*mb ≤ 8`). -/
theorem cert_m2v2_b2Fn58_FMA_PK :
    FnSpec m2v2B2FnOps_58 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 39 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (ma mb Mc : Nat) (wa wb wc : Int) (rest : List ByteArray),
        ma * mb ≤ 8 ∧ ma ≤ 8 ∧ mb ≤ 8 ∧
        Mc + 15 * (ma * mb) * PNat ^ 2 ≤ 128 * 256 ^ 16 ∧
        PackedBound (ma * PNat) wa ∧ PackedBound (mb * PNat) wb ∧ PackedBound Mc wc ∧
        sin = encodeScriptNum wb :: encodeScriptNum wa :: encodeScriptNum wc :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.add (unpack17 wc) (EF3.mul (unpack17 wa) (unpack17 wb)))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, ma, mb, Mc, wa, wb, wc, rest, hmab, hma, hmb, hMc, hwa, hwb, hwc, rfl, rfl⟩
  have hlk3 := m2v2B2_lk_fn49 htbl
  have hlk1 := m2v2B2_lk_fn47 htbl
  have ⟨hMulB, hMulU⟩ := b3_mulUnredPk_props wa wb ma mb hmab hma hmb hwa hwb
  have hSumB : PackedBound (Mc + 15 * (ma * mb) * PNat ^ 2) (wc + m2v2MulUnredPk wa wb) :=
    sc_packedBound_add hwc hMulB
  have hSumU : unpack17 (wc + m2v2MulUnredPk wa wb) = EF3.add (unpack17 wc) (EF3.mul (unpack17 wa) (unpack17 wb)) := by
    rw [sc_unpack17_add hwc hMulB (by have h128 : 128 * 256 ^ 16 < 256 ^ 17 := (by decide); omega), hMulU]
  have hfC : FitsNum wc := packedBound_fitsNum (by omega) hwc
  have hfM : FitsNum (m2v2MulUnredPk wa wb) := packedBound_fitsNum (by omega) hMulB
  have hfS : FitsNum (wc + m2v2MulUnredPk wa wb) := packedBound_fitsNum hMc hSumB
  apply rt_cast_cost (show 1+((1+11)+(1+(1+((1+23)+0)))) = 39 by decide)
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, ma, mb, wa, wb, encodeScriptNum wc :: rest, hmab, hma, hmb, hwa, hwb, rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl hfC hfM hfS
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, wc + m2v2MulUnredPk wa wb, rest, sc_packedBound_mono hMc hSumB, rfl, by rw [hSumU]⟩
  exact runsTo_refl _

/-- `blob2 fn55` (`id = 0x47`, 6 ops, cost `56`): Horner step — computes `s = EF3.add acc (EF3.mul a b)`
    via `b2Fn58` (`0x10`), picks `x` at depth 1 (underneath `s`), and returns `m2v2MulUnredPk s x`. -/
theorem cert_m2v2_b2Fn55_FMA_MUL_UNRED :
    FnSpec m2v2B2FnOps_55 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 56 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (ma mb Mc : Nat) (wa wb wc : Int) (x : EF3) (rest : List ByteArray),
        ma * mb ≤ 8 ∧ ma ≤ 8 ∧ mb ≤ 8 ∧
        Mc + 15 * (ma * mb) * PNat ^ 2 ≤ 128 * 256 ^ 16 ∧
        PackedBound (ma * PNat) wa ∧ PackedBound (mb * PNat) wb ∧ PackedBound Mc wc ∧ x.canonical ∧
        sin = encodeScriptNum wb :: encodeScriptNum wa :: encodeScriptNum wc ::
              encodeScriptNum (pack17 x) :: rest ∧
        sout = encodeScriptNum (m2v2MulUnredPk (pack17 (EF3.add (unpack17 wc) (EF3.mul (unpack17 wa) (unpack17 wb)))) (pack17 x)) ::
               encodeScriptNum (pack17 x) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, ma, mb, Mc, wa, wb, wc, x, rest, hmab, hma, hmb, hMc, hwa, hwb, hwc, hx, rfl, rfl⟩
  have hlk10 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_58
  have hlk3 := m2v2B2_lk_fn49 htbl
  let s := EF3.add (unpack17 wc) (EF3.mul (unpack17 wa) (unpack17 wb))
  have hsC : s.canonical := sc_ef3_add_canon _ _
  apply rt_cast_cost (show 1+((1+39)+(1+(1+(1+((1+11)+0))))) = 56 by decide)
  apply rt_smallInt 16 hact (by decide) rfl
  rw [m2v2_enc_small 16 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b2Fn58_FMA_PK hact (by decide) rfl hlk10 decode_m2v2B2FnBody_58
    ⟨hcfg, htbl, rfl, rfl, rfl, ma, mb, Mc, wa, wb, wc, encodeScriptNum (pack17 x) :: rest,
     hmab, hma, hmb, hMc, hwa, hwb, hwc, rfl, rfl⟩
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 s, pack17 x, encodeScriptNum (pack17 x) :: rest,
     by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound s hsC),
     sc_packedBound_mono (by omega) (pack17_packedBound x hx), rfl, rfl⟩
  exact runsTo_refl _

/-- `blob2 fn60` (`id = 0x46`, 6 ops, cost `7`): unreduced subtraction `wa + P_PACKED - wb`. -/
theorem cert_m2v2_b2Fn60_SUB_UNRED_PK :
    FnSpec m2v2B2FnOps_60 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 7 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (M : Nat) (wa wb : Int) (rest : List ByteArray),
        M + (PNat + 1) ≤ 128 * 256 ^ 16 ∧
        PackedBound M wa ∧ PackedBound PNat wb ∧
        sin = encodeScriptNum wb :: encodeScriptNum wa :: rest ∧
        sout = encodeScriptNum (wa + P_PACKED - wb) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, M, wa, wb, rest, hM, hwa, hwb, rfl, rfl⟩
  have hlk2 := m2v2B2_lk_fn48 htbl
  have hPB1 : PackedBound (PNat + 1) P_PACKED := by
    refine ⟨PNat, PNat, PNat, by omega, by omega, by omega, ?_⟩
    unfold P_PACKED PNat B136 B272 P; decide
  have hAddB : PackedBound (M + (PNat + 1)) (wa + P_PACKED) := sc_packedBound_add hwa hPB1
  have ⟨hSubB, _⟩ := b2_packedBound_sub_p (by have h128 : 128 * 256 ^ 16 < 256 ^ 17 := (by decide); omega) hwa hwb
  have hfA : FitsNum wa := packedBound_fitsNum (by omega) hwa
  have hfB : FitsNum wb := packedBound_fitsNum (by unfold PNat; decide) hwb
  have hfP : FitsNum P_PACKED := packedBound_fitsNum (by unfold PNat; decide) hPB1
  have hfAP : FitsNum (wa + P_PACKED) := packedBound_fitsNum hM hAddB
  have hfS : FitsNum (wa + P_PACKED - wb) := packedBound_fitsNum (by omega) hSubB
  apply rt_cast_cost (show 1+(1+((1+1)+(1+(1+(1+0))))) = 7 by decide)
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  rw [m2v2_enc_small 2 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn48_P_PK hact (by decide) rfl hlk2 decode_m2v2FnBody_48 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl hfA hfP hfAP
  apply rt_swap hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl hfAP hfB hfS
  exact runsTo_refl _

/-- `blob2 fn59` (`id = 0x51`, 8 ops, cost `32`): canonical subtraction `EF3.sub (unpack17 wa) (unpack17 wb)`. -/
theorem cert_m2v2_b2Fn59_SUB_PK :
    FnSpec m2v2B2FnOps_59 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 32 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (M : Nat) (wa wb : Int) (rest : List ByteArray),
        M + (PNat + 1) ≤ 128 * 256 ^ 16 ∧
        PackedBound M wa ∧ PackedBound PNat wb ∧
        sin = encodeScriptNum wb :: encodeScriptNum wa :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.sub (unpack17 wa) (unpack17 wb))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, M, wa, wb, rest, hM, hwa, hwb, rfl, rfl⟩
  have hlk2 := m2v2B2_lk_fn48 htbl
  have hlk1 := m2v2B2_lk_fn47 htbl
  have hPB1 : PackedBound (PNat + 1) P_PACKED := by
    refine ⟨PNat, PNat, PNat, by omega, by omega, by omega, ?_⟩
    unfold P_PACKED PNat B136 B272 P; decide
  have hAddB : PackedBound (M + (PNat + 1)) (wa + P_PACKED) := sc_packedBound_add hwa hPB1
  have ⟨hSubB, hSubU⟩ := b2_packedBound_sub_p (by have h128 : 128 * 256 ^ 16 < 256 ^ 17 := (by decide); omega) hwa hwb
  have hfA : FitsNum wa := packedBound_fitsNum (by omega) hwa
  have hfB : FitsNum wb := packedBound_fitsNum (by unfold PNat; decide) hwb
  have hfP : FitsNum P_PACKED := packedBound_fitsNum (by unfold PNat; decide) hPB1
  have hfAP : FitsNum (wa + P_PACKED) := packedBound_fitsNum hM hAddB
  have hfS : FitsNum (wa + P_PACKED - wb) := packedBound_fitsNum (by omega) hSubB
  apply rt_cast_cost (show 1+(1+((1+1)+(1+(1+(1+(1+((1+23)+0))))))) = 32 by decide)
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  rw [m2v2_enc_small 2 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn48_P_PK hact (by decide) rfl hlk2 decode_m2v2FnBody_48 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl hfA hfP hfAP
  apply rt_swap hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl hfAP hfB hfS
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, wa + P_PACKED - wb, rest, sc_packedBound_mono (by omega) hSubB, rfl, by rw [hSubU]⟩
  exact runsTo_refl _

/-- `blob2 fn61` (`id = 0x52`, 3 ops, cost `26`): canonical addition `EF3.add (unpack17 wa) (unpack17 wb)`. -/
theorem cert_m2v2_b2Fn61_ADD_PK :
    FnSpec m2v2B2FnOps_61 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 26 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (Ma Mb : Nat) (wa wb : Int) (rest : List ByteArray),
        Ma + Mb ≤ 128 * 256 ^ 16 ∧
        PackedBound Ma wa ∧ PackedBound Mb wb ∧
        sin = encodeScriptNum wb :: encodeScriptNum wa :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.add (unpack17 wa) (unpack17 wb))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, Ma, Mb, wa, wb, rest, hM, hwa, hwb, rfl, rfl⟩
  have hlk1 := m2v2B2_lk_fn47 htbl
  have hSumB : PackedBound (Ma + Mb) (wa + wb) := sc_packedBound_add hwa hwb
  have hSumU : unpack17 (wa + wb) = EF3.add (unpack17 wa) (unpack17 wb) :=
    sc_unpack17_add hwa hwb (by have h128 : 128 * 256 ^ 16 < 256 ^ 17 := (by decide); omega)
  apply rt_cast_cost (show 1+(1+((1+23)+0)) = 26 by decide)
  apply rt_add hcfg hact (by decide) rfl (packedBound_fitsNum (by omega) hwa)
    (packedBound_fitsNum (by omega) hwb) (packedBound_fitsNum hM hSumB)
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, wa + wb, rest, sc_packedBound_mono hM hSumB, rfl, by rw [hSumU]⟩
  exact runsTo_refl _

/-- `blob2 fn62` (`id = 0x3c`, 7 ops, cost `31`): `ef3OneMinus a = 1 - a`. -/
theorem cert_m2v2_b2Fn62_ONE_MINUS_PK :
    FnSpec m2v2B2FnOps_62 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 31 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (rest : List ByteArray),
        a.canonical ∧
        sin = encodeScriptNum (pack17 a) :: rest ∧
        sout = encodeScriptNum (pack17 (ef3OneMinus a)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, a, rest, ha, rfl, rfl⟩
  have hlk2 := m2v2B2_lk_fn48 htbl
  have hlk1 := m2v2B2_lk_fn47 htbl
  have hPB1 : PackedBound (PNat + 1) P_PACKED := by
    refine ⟨PNat, PNat, PNat, by omega, by omega, by omega, ?_⟩
    unfold P_PACKED PNat B136 B272 P; decide
  have hPB2 : PackedBound (PNat + 3) (P_PACKED + 1) := by
    have h1 : PackedBound 2 (1 : Int) := ⟨1, 0, 0, by decide, by decide, by decide, by decide⟩
    exact sc_packedBound_mono (by omega) (sc_packedBound_add hPB1 h1)
  have ⟨hOM, hOMU⟩ := b2_one_minus_pack a ha
  have hfP : FitsNum P_PACKED := packedBound_fitsNum (by unfold PNat; decide) hPB1
  have hfP1 : FitsNum (P_PACKED + 1) := packedBound_fitsNum (by unfold PNat; decide) hPB2
  have hfA : FitsNum (pack17 a) := packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound a ha)
  have hfR : FitsNum (P_PACKED + 1 - pack17 a) := packedBound_fitsNum (by unfold PNat; decide) hOM
  apply rt_cast_cost (show 1+((1+1)+(1+(1+(1+(1+((1+23)+0)))))) = 31 by decide)
  apply rt_smallInt 2 hact (by decide) rfl
  rw [m2v2_enc_small 2 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn48_P_PK hact (by decide) rfl hlk2 decode_m2v2FnBody_48 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  apply rt_1add hcfg hact (by decide) rfl hfP hfP1
  apply rt_swap hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl hfP1 hfA hfR
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, P_PACKED + 1 - pack17 a, rest,
     sc_packedBound_mono (by unfold PNat; decide) hOM, rfl, by rw [hOMU]⟩
  exact runsTo_refl _

/-- `blob2 fn63` (`id = 0x7b`, 8 ops, cost `42`): fused multiply-subtract `EF3.sub (unpack17 wc) (EF3.mul a b)`
    using the 51-byte `16*P^2` lane constant so subtraction stays non-negative in every lane. -/
theorem cert_m2v2_b2Fn63_SUB_MUL_PK :
    FnSpec m2v2B2FnOps_63 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 42 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (Mc : Nat) (a b : EF3) (wc : Int) (rest : List ByteArray),
        Mc + (16 * PNat ^ 2 + 1) ≤ 128 * 256 ^ 16 ∧
        a.canonical ∧ b.canonical ∧ PackedBound Mc wc ∧
        sin = encodeScriptNum (pack17 b) :: encodeScriptNum (pack17 a) :: encodeScriptNum wc :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.sub (unpack17 wc) (EF3.mul a b))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, Mc, a, b, wc, rest, hMc, ha, hb, hwc, rfl, rfl⟩
  have hlk3 := m2v2B2_lk_fn49 htbl
  have hlk1 := m2v2B2_lk_fn47 htbl
  have ⟨hMulB, hMulU⟩ := b3_mulUnredPk_props (pack17 a) (pack17 b) 1 1 (by decide) (by decide) (by decide)
    (sc_packedBound_mono (by omega) (pack17_packedBound a ha))
    (sc_packedBound_mono (by omega) (pack17_packedBound b hb))
  rw [unpack17_pack17 a ha, unpack17_pack17 b hb] at hMulU
  have ⟨hNegB, hNegU⟩ := b2_packedBound_16p2_sub hMulB
  rw [hMulU] at hNegU
  have hSumB : PackedBound (Mc + (16 * PNat ^ 2 + 1)) (wc + (m2v2B2_16P2_PK - m2v2MulUnredPk (pack17 a) (pack17 b))) :=
    sc_packedBound_add hwc hNegB
  have hSumU : unpack17 (wc + (m2v2B2_16P2_PK - m2v2MulUnredPk (pack17 a) (pack17 b))) =
      EF3.sub (unpack17 wc) (EF3.mul a b) := by
    rw [sc_unpack17_add hwc hNegB (by have h128 : 128 * 256 ^ 16 < 256 ^ 17 := (by decide); omega), hNegU]
    exact b2_ef3_add_neg _ _
  have hfM : FitsNum (m2v2MulUnredPk (pack17 a) (pack17 b)) :=
    packedBound_fitsNum (by unfold PNat; decide) hMulB
  have hfN : FitsNum (m2v2B2_16P2_PK - m2v2MulUnredPk (pack17 a) (pack17 b)) :=
    packedBound_fitsNum (by unfold PNat; decide) hNegB
  have hfC : FitsNum wc := packedBound_fitsNum (by omega) hwc
  have hfS : FitsNum (wc + (m2v2B2_16P2_PK - m2v2MulUnredPk (pack17 a) (pack17 b))) :=
    packedBound_fitsNum hMc hSumB
  apply rt_cast_cost (show 1+((1+11)+(1+(1+(1+(1+(1+((1+23)+0))))))) = 42 by decide)
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 a, pack17 b, encodeScriptNum wc :: rest,
     by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound a ha),
     sc_packedBound_mono (by omega) (pack17_packedBound b hb), rfl, rfl⟩
  apply rt_push (.direct 51) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [show ByteArray.mk #[0x10, 0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x2f, 0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x0f,
                          0x10, 0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x2f, 0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x0f,
                          0x10, 0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x2f, 0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x0f]
           = m2v2B2_16P2_BYTES from rfl, b2_16p2_enc]
  apply rt_swap hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl b2_16p2_fits hfM hfN
  apply rt_add hcfg hact (by decide) rfl hfC hfN hfS
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, wc + (m2v2B2_16P2_PK - m2v2MulUnredPk (pack17 a) (pack17 b)), rest,
     sc_packedBound_mono hMc hSumB, rfl, by rw [hSumU]⟩
  exact runsTo_refl _

/-- A 51-byte `tTbl` entry encoding an unreduced packed `w` (`PackedBound (6 * PNat) w`)
    representing `e = unpack17 w`. -/
def M2V2TTblEntry (b51 : ByteArray) (e : EF3) : Prop :=
  ∃ w : Int, PackedBound (6 * PNat) w ∧ unpack17 w = e ∧ b51.size = 51 ∧ decodeScriptNum b51 = w

/-- `blob2 fn64` (`id = 0x64`, 10 ops, cost `44`): pops one 51-byte `tTbl` entry `b51` (encoding `t0`)
    from `altStack`, and computes `EF3.add t0 (EF3.mul a b)`. -/
theorem cert_m2v2_b2Fn64_FMA_POP_ALT51 :
    FnSpec m2v2B2FnOps_64 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 44 ∧ fnOut = fn ∧
      ∃ (a b t0 : EF3) (b51 tTail : ByteArray) (rest altRest : List ByteArray),
        a.canonical ∧ b.canonical ∧ M2V2TTblEntry b51 t0 ∧
        sin = encodeScriptNum (pack17 b) :: encodeScriptNum (pack17 a) :: rest ∧
        alt = (b51 ++ tTail) :: altRest ∧
        sout = encodeScriptNum (pack17 (EF3.add t0 (EF3.mul a b))) :: rest ∧
        altOut = tTail :: altRest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, a, b, t0, b51, tTail, rest, altRest, ha, hb, ht0, rfl, rfl, rfl, rfl⟩
  rcases ht0 with ⟨w0, hw0B, hw0U, hsz51, hdec51⟩
  have hlk3 := m2v2B2_lk_fn49 htbl
  have hlk1 := m2v2B2_lk_fn47 htbl
  have hSpL : (b51 ++ tTail).extract 0 51 = b51 := by
    rw [← hsz51]; exact m2v2_ba_extract_append_left _ _
  have hSpR : (b51 ++ tTail).extract 51 (b51 ++ tTail).size = tTail := by
    rw [← hsz51]; exact m2v2_ba_extract_append_right _ _
  have ⟨hMulB, hMulU⟩ := b3_mulUnredPk_props (pack17 a) (pack17 b) 1 1 (by decide) (by decide) (by decide)
    (sc_packedBound_mono (by omega) (pack17_packedBound a ha))
    (sc_packedBound_mono (by omega) (pack17_packedBound b hb))
  rw [unpack17_pack17 a ha, unpack17_pack17 b hb] at hMulU
  have hSumB : PackedBound (15 * (1 * 1) * PNat ^ 2 + 6 * PNat) (m2v2MulUnredPk (pack17 a) (pack17 b) + w0) :=
    sc_packedBound_add hMulB hw0B
  have hSumU : unpack17 (m2v2MulUnredPk (pack17 a) (pack17 b) + w0) = EF3.add t0 (EF3.mul a b) := by
    rw [sc_unpack17_add hMulB hw0B (by unfold PNat; decide), hMulU, hw0U]
    exact b2_ef3_add_comm _ _
  apply rt_cast_cost (show 1+((1+11)+(1+(1+(1+(1+(1+(1+(1+((1+23)+0))))))))) = 44 by decide)
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 a, pack17 b, rest,
     by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound a ha),
     sc_packedBound_mono (by omega) (pack17_packedBound b hb), rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_51]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 51 (by decide))
    (by rw [m2v2_ba_size_append, hsz51]; omega)
  rw [hSpL, hSpR]
  apply rt_toAlt hact (by decide) rfl
  apply rt_bin2num hcfg hact (by decide) rfl (by change b51.size ≤ 10000; rw [hsz51]; decide)
    (by rw [hdec51]; exact packedBound_fitsNum (by unfold PNat; decide) hw0B)
  rw [hdec51]
  apply rt_add hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) hMulB)
    (packedBound_fitsNum (by unfold PNat; decide) hw0B)
    (packedBound_fitsNum (by unfold PNat; decide) hSumB)
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, m2v2MulUnredPk (pack17 a) (pack17 b) + w0, rest,
     sc_packedBound_mono (by unfold PNat; decide) hSumB, rfl, by rw [hSumU]⟩
  exact runsTo_refl _

/-- Shared 5-limb Horner reconstruction proof for `b2Fn65` (`s4=7, s3=7, s2=6, s1=6` → `m2v2ReconA`)
    and `b2Fn66` (`s4=6, s3=6, s2=7, s1=7` → `m2v2ReconB`). -/
private theorem b2_recon5_alg (e0 e1 e2 e3 e4 : EF3) (he0 : e0.canonical) (he1 : e1.canonical)
    (he2 : e2.canonical) (he3 : e3.canonical) (he4 : e4.canonical)
    (s4 s3 s2 s1 : Nat) (hs4 : s4 ≤ 7) (hs3 : s3 ≤ 7) (hs2 : s2 ≤ 7) (hs1 : s1 ≤ 7) :
    let w4 := pack17 e4 * Int.ofNat (2 ^ s4)
    let w3 := (pack17 e3 + w4) * Int.ofNat (2 ^ s3)
    let w2 := (pack17 e2 + w3) * Int.ofNat (2 ^ s2)
    let w1 := (pack17 e1 + w2) * Int.ofNat (2 ^ s1)
    let w0 := pack17 e0 + w1
    PackedBound (128 * 256 ^ 16) w0 ∧
    FitsNum w4 ∧ FitsNum (pack17 e3 + w4) ∧ FitsNum w3 ∧ FitsNum (pack17 e2 + w3) ∧
    FitsNum w2 ∧ FitsNum (pack17 e1 + w2) ∧ FitsNum w1 ∧ FitsNum w0 ∧
    unpack17 w0 =
      EF3.add (EF3.add (EF3.add (EF3.add e0 (EF3.scale e1 (Int.ofNat (2 ^ s1))))
        (EF3.scale e2 (Int.ofNat (2 ^ (s1 + s2)))))
        (EF3.scale e3 (Int.ofNat (2 ^ (s1 + s2 + s3)))))
        (EF3.scale e4 (Int.ofNat (2 ^ (s1 + s2 + s3 + s4)))) := by
  have hP0 := pack17_packedBound e0 he0
  have hP1 := pack17_packedBound e1 he1
  have hP2 := pack17_packedBound e2 he2
  have hP3 := pack17_packedBound e3 he3
  have hP4 := pack17_packedBound e4 he4
  have hpow : ∀ s ≤ 7, 0 < 2 ^ s ∧ 2 ^ s ≤ 128 := fun s hs =>
    ⟨Nat.pow_pos (by decide), Nat.le_trans (Nat.pow_le_pow_right (by decide) hs) (by decide)⟩
  have ⟨h4p, h4le⟩ := hpow s4 hs4
  have ⟨h3p, h3le⟩ := hpow s3 hs3
  have ⟨h2p, h2le⟩ := hpow s2 hs2
  have ⟨h1p, h1le⟩ := hpow s1 hs1
  have ⟨hB4, hU4⟩ := b2_packedBound_mul_nat_pos h4p (by
    have : PNat * 2 ^ s4 ≤ PNat * 128 := Nat.mul_le_mul_left PNat h4le
    have : PNat * 128 ≤ 256 ^ 17 := by unfold PNat; decide
    omega) hP4
  rw [unpack17_pack17 e4 he4] at hU4
  have hB3a := sc_packedBound_add hP3 hB4
  have hU3a : unpack17 (pack17 e3 + pack17 e4 * Int.ofNat (2 ^ s4)) =
      EF3.add e3 (EF3.scale e4 (Int.ofNat (2 ^ s4))) := by
    rw [sc_unpack17_add hP3 hB4 (by
      have : PNat * 2 ^ s4 ≤ PNat * 128 := Nat.mul_le_mul_left PNat h4le
      have : PNat + PNat * 128 < 256 ^ 17 := by unfold PNat; decide
      omega), unpack17_pack17 e3 he3, hU4]
  have ⟨hB3, hU3⟩ := b2_packedBound_mul_nat_pos h3p (by
    have : (PNat + PNat * 2 ^ s4) * 2 ^ s3 ≤ (PNat + PNat * 128) * 128 :=
      Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left PNat h4le) PNat) h3le
    have : (PNat + PNat * 128) * 128 ≤ 256 ^ 17 := by unfold PNat; decide
    omega) hB3a
  rw [hU3a] at hU3
  have hB2a := sc_packedBound_add hP2 hB3
  have hU2a : unpack17 (pack17 e2 + (pack17 e3 + pack17 e4 * Int.ofNat (2 ^ s4)) * Int.ofNat (2 ^ s3)) =
      EF3.add e2 (EF3.scale (EF3.add e3 (EF3.scale e4 (Int.ofNat (2 ^ s4)))) (Int.ofNat (2 ^ s3))) := by
    rw [sc_unpack17_add hP2 hB3 (by
      have : (PNat + PNat * 2 ^ s4) * 2 ^ s3 ≤ (PNat + PNat * 128) * 128 :=
        Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left PNat h4le) PNat) h3le
      have : PNat + (PNat + PNat * 128) * 128 < 256 ^ 17 := by unfold PNat; decide
      omega), unpack17_pack17 e2 he2, hU3]
  have ⟨hB2, hU2⟩ := b2_packedBound_mul_nat_pos h2p (by
    have : (PNat + (PNat + PNat * 2 ^ s4) * 2 ^ s3) * 2 ^ s2 ≤ (PNat + (PNat + PNat * 128) * 128) * 128 :=
      Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left PNat h4le) PNat) h3le) PNat) h2le
    have : (PNat + (PNat + PNat * 128) * 128) * 128 ≤ 256 ^ 17 := by unfold PNat; decide
    omega) hB2a
  rw [hU2a] at hU2
  have hB1a := sc_packedBound_add hP1 hB2
  have hU1a : unpack17 (pack17 e1 + (pack17 e2 + (pack17 e3 + pack17 e4 * Int.ofNat (2 ^ s4)) * Int.ofNat (2 ^ s3)) * Int.ofNat (2 ^ s2)) =
      EF3.add e1 (EF3.scale (EF3.add e2 (EF3.scale (EF3.add e3 (EF3.scale e4 (Int.ofNat (2 ^ s4)))) (Int.ofNat (2 ^ s3)))) (Int.ofNat (2 ^ s2))) := by
    rw [sc_unpack17_add hP1 hB2 (by
      have : (PNat + (PNat + PNat * 2 ^ s4) * 2 ^ s3) * 2 ^ s2 ≤ (PNat + (PNat + PNat * 128) * 128) * 128 :=
        Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left PNat h4le) PNat) h3le) PNat) h2le
      have : PNat + (PNat + (PNat + PNat * 128) * 128) * 128 < 256 ^ 17 := by unfold PNat; decide
      omega), unpack17_pack17 e1 he1, hU2]
  have ⟨hB1, hU1⟩ := b2_packedBound_mul_nat_pos h1p (by
    have hle1 : (PNat + (PNat + (PNat + PNat * 2 ^ s4) * 2 ^ s3) * 2 ^ s2) * 2 ^ s1 ≤
        (PNat + (PNat + (PNat + PNat * 128) * 128) * 128) * 128 :=
      Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left PNat h4le) PNat) h3le) PNat) h2le) PNat) h1le
    have hle2 : (PNat + (PNat + (PNat + PNat * 128) * 128) * 128) * 128 ≤ 256 ^ 17 := by unfold PNat; decide
    omega) hB1a
  rw [hU1a] at hU1
  have hB0 := sc_packedBound_add hP0 hB1
  have hM0le : PNat + (PNat + (PNat + (PNat + PNat * 2 ^ s4) * 2 ^ s3) * 2 ^ s2) * 2 ^ s1 ≤ 128 * 256 ^ 16 := by
    have hle1 : PNat + (PNat + (PNat + (PNat + PNat * 2 ^ s4) * 2 ^ s3) * 2 ^ s2) * 2 ^ s1 ≤
        PNat + (PNat + (PNat + (PNat + PNat * 128) * 128) * 128) * 128 :=
      Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left PNat h4le) PNat) h3le) PNat) h2le) PNat) h1le) PNat
    have hle2 : PNat + (PNat + (PNat + (PNat + PNat * 128) * 128) * 128) * 128 ≤ 128 * 256 ^ 16 := by
      unfold PNat; decide
    omega
  have hU0 : unpack17 (pack17 e0 + (pack17 e1 + (pack17 e2 + (pack17 e3 + pack17 e4 * Int.ofNat (2 ^ s4)) * Int.ofNat (2 ^ s3)) * Int.ofNat (2 ^ s2)) * Int.ofNat (2 ^ s1)) =
      EF3.add e0 (EF3.scale (EF3.add e1 (EF3.scale (EF3.add e2 (EF3.scale (EF3.add e3 (EF3.scale e4 (Int.ofNat (2 ^ s4)))) (Int.ofNat (2 ^ s3)))) (Int.ofNat (2 ^ s2)))) (Int.ofNat (2 ^ s1))) := by
    rw [sc_unpack17_add hP0 hB1 (by have h128 : 128 * 256 ^ 16 < 256 ^ 17 := (by decide); omega), unpack17_pack17 e0 he0, hU1]
  have hFit : ∀ {M : Nat} {w : Int}, M ≤ 128 * 256 ^ 16 → PackedBound M w → FitsNum w :=
    fun hM hw => packedBound_fitsNum hM hw
  have hM4le : PNat * 2 ^ s4 ≤ 128 * 256 ^ 16 := by
    have := Nat.mul_le_mul_left PNat h4le; have : PNat * 128 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
    omega
  have hM3ale : PNat + PNat * 2 ^ s4 ≤ 128 * 256 ^ 16 := by
    have := Nat.mul_le_mul_left PNat h4le; have : PNat + PNat * 128 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
    omega
  have hM3le : (PNat + PNat * 2 ^ s4) * 2 ^ s3 ≤ 128 * 256 ^ 16 := by
    have := Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left PNat h4le) PNat) h3le
    have : (PNat + PNat * 128) * 128 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
    omega
  have hM2ale : PNat + (PNat + PNat * 2 ^ s4) * 2 ^ s3 ≤ 128 * 256 ^ 16 := by
    have := Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left PNat h4le) PNat) h3le
    have : PNat + (PNat + PNat * 128) * 128 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
    omega
  have hM2le : (PNat + (PNat + PNat * 2 ^ s4) * 2 ^ s3) * 2 ^ s2 ≤ 128 * 256 ^ 16 := by
    have := Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left PNat h4le) PNat) h3le) PNat) h2le
    have : (PNat + (PNat + PNat * 128) * 128) * 128 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
    omega
  have hM1ale : PNat + (PNat + (PNat + PNat * 2 ^ s4) * 2 ^ s3) * 2 ^ s2 ≤ 128 * 256 ^ 16 := by
    have := Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left PNat h4le) PNat) h3le) PNat) h2le
    have : PNat + (PNat + (PNat + PNat * 128) * 128) * 128 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
    omega
  have hM1le : (PNat + (PNat + (PNat + PNat * 2 ^ s4) * 2 ^ s3) * 2 ^ s2) * 2 ^ s1 ≤ 128 * 256 ^ 16 := by omega
  refine ⟨sc_packedBound_mono hM0le hB0,
          hFit hM4le hB4, hFit hM3ale hB3a, hFit hM3le hB3, hFit hM2ale hB2a,
          hFit hM2le hB2, hFit hM1ale hB1a, hFit hM1le hB1, hFit hM0le hB0, ?_⟩
  rw [hU0]
  have hMulP : ∀ a b : Nat, Int.ofNat (2 ^ a) * Int.ofNat (2 ^ b) = Int.ofNat (2 ^ (a + b)) := fun a b =>
    congrArg Int.ofNat (Nat.pow_add 2 a b).symm
  simp only [b2_ef3_scale_add, b2_ef3_scale_scale, hMulP, b2_ef3_add_assoc]
  have hp2 : s2 + s1 = s1 + s2 := by omega
  have hp3 : s3 + s2 + s1 = s1 + s2 + s3 := by omega
  have hp4 : s4 + s3 + s2 + s1 = s1 + s2 + s3 + s4 := by omega
  simp only [hp2, hp3, hp4]

private theorem b2_recon5_exec {ops : Array Opcode} {fn : List (ByteArray × ByteArray)}
    {cfg : VmConfig} (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn)
    {tx : Tx} {idx cs : Nat} {ctrl : List ControlEntry} (hact : executionIsActive ctrl = true)
    {alt rest : List ByteArray} {colBytes : ByteArray} {nCols off s4 s3 s2 s1 : Nat}
    (hnc : nCols ≤ 64) (hoff : off + 5 ≤ nCols) (hcolSz : colBytes.size = 24 * nCols)
    (hCan : ∀ j < 5, (decodeEF3_24 (colBytes.extract (24 * (off + j)) (24 * (off + j + 1)))).canonical)
    (hs4 : s4 ≤ 7) (hs3 : s3 ≤ 7) (hs2 : s2 ≤ 7) (hs1 : s1 ≤ 7)
    (hsz : ops.size = 121)
    (hpre : ops[0]'(by omega) = .push (.direct 1) (ByteArray.mk #[0x18]) ∧
            ops[1]'(by omega) = .opMul ∧ ops[2]'(by omega) = .opSplit ∧ ops[3]'(by omega) = .opNip ∧
            ops[4]'(by omega) = .push (.direct 1) (ByteArray.mk #[0x78]) ∧
            ops[5]'(by omega) = .opSplit ∧ ops[6]'(by omega) = .opDrop)
    (hspl : ops[7]'(by omega) = .push (.direct 1) (ByteArray.mk #[0x60]) ∧ ops[8]'(by omega) = .opSplit ∧
            ops[29]'(by omega) = .push (.direct 1) (ByteArray.mk #[0x48]) ∧ ops[30]'(by omega) = .opSplit ∧
            ops[53]'(by omega) = .push (.direct 1) (ByteArray.mk #[0x30]) ∧ ops[54]'(by omega) = .opSplit ∧
            ops[77]'(by omega) = .push (.direct 1) (ByteArray.mk #[0x18]) ∧ ops[78]'(by omega) = .opSplit)
    (hsh : ops[26]'(by omega) = .opSmallInt s4 ∧ ops[27]'(by omega) = .opLShiftNum ∧ ops[28]'(by omega) = .opSwap ∧
           ops[48]'(by omega) = .opRot ∧ ops[49]'(by omega) = .opAdd ∧ ops[50]'(by omega) = .opSmallInt s3 ∧
           ops[51]'(by omega) = .opLShiftNum ∧ ops[52]'(by omega) = .opSwap ∧
           ops[72]'(by omega) = .opRot ∧ ops[73]'(by omega) = .opAdd ∧ ops[74]'(by omega) = .opSmallInt s2 ∧
           ops[75]'(by omega) = .opLShiftNum ∧ ops[76]'(by omega) = .opSwap ∧
           ops[96]'(by omega) = .opRot ∧ ops[97]'(by omega) = .opAdd ∧ ops[98]'(by omega) = .opSmallInt s1 ∧
           ops[99]'(by omega) = .opLShiftNum ∧ ops[100]'(by omega) = .opSwap ∧
           ops[118]'(by omega) = .opAdd ∧ ops[119]'(by omega) = .opSmallInt 1 ∧ ops[120]'(by omega) = .opInvoke)
    (hu : ∀ base ∈ ([9, 31, 55, 79, 101] : List Nat),
      (∃ h, ops[base + 0]'h = .opSmallInt 8) ∧ (∃ h, ops[base + 1]'h = .opSplit) ∧
      (∃ h, ops[base + 2]'h = .opSmallInt 8) ∧ (∃ h, ops[base + 3]'h = .opSplit) ∧
      (∃ h, ops[base + 4]'h = .push (.direct 1) (ByteArray.mk #[0x00])) ∧ (∃ h, ops[base + 5]'h = .opCat) ∧
      (∃ h, ops[base + 6]'h = .opSwap) ∧
      (∃ h, ops[base + 7]'h = .push (.direct 9) (ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
      (∃ h, ops[base + 8]'h = .opCat) ∧ (∃ h, ops[base + 9]'h = .opSwap) ∧
      (∃ h, ops[base + 10]'h = .opCat) ∧ (∃ h, ops[base + 11]'h = .opSwap) ∧
      (∃ h, ops[base + 12]'h = .push (.direct 9) (ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
      (∃ h, ops[base + 13]'h = .opCat) ∧ (∃ h, ops[base + 14]'h = .opSwap) ∧
      (∃ h, ops[base + 15]'h = .opCat) ∧ (∃ h, ops[base + 16]'h = .opBin2Num)) :
    let e j := decodeEF3_24 (colBytes.extract (24 * (off + j)) (24 * (off + j + 1)))
    let res := EF3.add (EF3.add (EF3.add (EF3.add (e 0) (EF3.scale (e 1) (Int.ofNat (2 ^ s1))))
      (EF3.scale (e 2) (Int.ofNat (2 ^ (s1 + s2)))))
      (EF3.scale (e 3) (Int.ofNat (2 ^ (s1 + s2 + s3)))))
      (EF3.scale (e 4) (Int.ofNat (2 ^ (s1 + s2 + s3 + s4))))
    RunsTo 144
      { ops, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat off) :: colBytes :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := 121, codeSep := cs,
        stack := encodeScriptNum (pack17 res) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hlk1 := m2v2B2_lk_fn47 htbl
  let e j := decodeEF3_24 (colBytes.extract (24 * (off + j)) (24 * (off + j + 1)))
  have he0 := hCan 0 (by decide); have he1 := hCan 1 (by decide); have he2 := hCan 2 (by decide)
  have he3 := hCan 3 (by decide); have he4 := hCan 4 (by decide)
  have ⟨hB0, hfw4, hfa3, hfw3, hfa2, hfw2, hfa1, hfw1, hfw0, hU0⟩ :=
    b2_recon5_alg (e 0) (e 1) (e 2) (e 3) (e 4) he0 he1 he2 he3 he4 s4 s3 s2 s1 hs4 hs3 hs2 hs1
  have hfe0 := packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (e 0) he0)
  have hfe1 := packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (e 1) he1)
  have hfe2 := packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (e 2) he2)
  have hfe3 := packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (e 3) he3)
  have hfe4 := packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (e 4) he4)
  let sl5 := colBytes.extract (24 * off) (24 * off + 120)
  have hsl5Sz : sl5.size = 120 := by rw [ba_size_extract colBytes (24 * off) (24 * off + 120) (by omega)]; omega
  have hEx : ∀ a b : Nat, a + b ≤ 120 → sl5.extract a (a + b) = colBytes.extract (24 * off + a) (24 * off + a + b) := by
    intro a b hab
    exact (m2v2_ba_extract_shift colBytes (24 * off) 120 a (a + b) (by omega) (by omega) (by omega)).trans (by congr 1; omega)
  have hExR : (colBytes.extract (off * 24) colBytes.size).extract 0 120 = sl5 := by
    have h1 := m2v2_ba_extract_shift colBytes (off * 24) (colBytes.size - off * 24) 0 120 (by omega) (by omega) (by omega)
    rw [show off * 24 + (colBytes.size - off * 24) = colBytes.size by omega] at h1
    rw [h1]; unfold sl5; congr 1 <;> omega
  have hSp96L : sl5.extract 0 96 = colBytes.extract (24 * off) (24 * off + 96) := hEx 0 96 (by decide)
  have hSp96R : sl5.extract 96 sl5.size = colBytes.extract (24 * (off + 4)) (24 * (off + 4 + 1)) := by
    rw [hsl5Sz]; exact (hEx 96 24 (by decide)).trans (by congr 1 <;> omega)
  have hSp72L : (colBytes.extract (24 * off) (24 * off + 96)).extract 0 72 = colBytes.extract (24 * off) (24 * off + 72) :=
    (m2v2_ba_extract_shift colBytes (24 * off) 96 0 72 (by omega) (by decide) (by decide))
  have hSp72R : (colBytes.extract (24 * off) (24 * off + 96)).extract 72 (colBytes.extract (24 * off) (24 * off + 96)).size =
      colBytes.extract (24 * (off + 3)) (24 * (off + 3 + 1)) := by
    rw [show (colBytes.extract (24 * off) (24 * off + 96)).size = 96 by rw [ba_size_extract colBytes (24 * off) (24 * off + 96) (by omega)]; omega]
    exact (m2v2_ba_extract_shift colBytes (24 * off) 96 72 96 (by omega) (by decide) (by decide)).trans (by congr 1 <;> omega)
  have hSp48L : (colBytes.extract (24 * off) (24 * off + 72)).extract 0 48 = colBytes.extract (24 * off) (24 * off + 48) :=
    (m2v2_ba_extract_shift colBytes (24 * off) 72 0 48 (by omega) (by decide) (by decide))
  have hSp48R : (colBytes.extract (24 * off) (24 * off + 72)).extract 48 (colBytes.extract (24 * off) (24 * off + 72)).size =
      colBytes.extract (24 * (off + 2)) (24 * (off + 2 + 1)) := by
    rw [show (colBytes.extract (24 * off) (24 * off + 72)).size = 72 by rw [ba_size_extract colBytes (24 * off) (24 * off + 72) (by omega)]; omega]
    exact (m2v2_ba_extract_shift colBytes (24 * off) 72 48 72 (by omega) (by decide) (by decide)).trans (by congr 1 <;> omega)
  have hSp24L : (colBytes.extract (24 * off) (24 * off + 48)).extract 0 24 = colBytes.extract (24 * (off + 0)) (24 * (off + 0 + 1)) :=
    (m2v2_ba_extract_shift colBytes (24 * off) 48 0 24 (by omega) (by decide) (by decide)).trans (by congr 1 <;> omega)
  have hSp24R : (colBytes.extract (24 * off) (24 * off + 48)).extract 24 (colBytes.extract (24 * off) (24 * off + 48)).size =
      colBytes.extract (24 * (off + 1)) (24 * (off + 1 + 1)) := by
    rw [show (colBytes.extract (24 * off) (24 * off + 48)).size = 48 by rw [ba_size_extract colBytes (24 * off) (24 * off + 48) (by omega)]; omega]
    exact (m2v2_ba_extract_shift colBytes (24 * off) 48 24 48 (by omega) (by decide) (by decide)).trans (by congr 1 <;> omega)
  have hu0 := hu 9 (by decide); have hu1 := hu 31 (by decide); have hu2 := hu 55 (by decide)
  have hu3 := hu 79 (by decide); have hu4 := hu 101 (by decide)
  apply rt_cast_cost (show 1+(1+(1+(1+(1+(1+(1+(1+(1+(17+(1+(1+(1+(1+(1+(17+(1+(1+(1+(1+(1+(1+(1+(17+(1+(1+(1+(1+(1+(1+(1+(17+(1+(1+(1+(1+(1+(17+(1+(1+((1+23)+0)))))))))))))))))))))))))))))))))))))))) = 144 by decide)
  apply rt_push (.direct 1) _ hcfg hact (by omega) hpre.1 (by decide) (by decide)
  rw [b2_enc_24]
  apply rt_mul hcfg hact (by omega) hpre.2.1 (fitsNum_small off (by omega)) (fitsNum_small 24 (by decide))
    (fitsNum_small (off * 24) (by omega))
  rw [show Int.ofNat off * Int.ofNat 24 = Int.ofNat (off * 24) from rfl]
  apply rt_split hcfg hact (by omega) hpre.2.2.1 (fitsNum_small (off * 24) (by omega)) (by omega)
  apply rt_nip hact (by omega) hpre.2.2.2.1
  apply rt_push (.direct 1) _ hcfg hact (by omega) hpre.2.2.2.2.1 (by decide) (by decide)
  rw [b2_enc_120]
  apply rt_split hcfg hact (by omega) hpre.2.2.2.2.2.1 (fitsNum_small 120 (by decide))
    (by rw [ba_size_extract colBytes (off * 24) colBytes.size (by omega)]; omega)
  apply rt_drop hact (by omega) hpre.2.2.2.2.2.2
  rw [hExR]
  -- Split 96 | e4 (ops 7..28)
  apply rt_push (.direct 1) _ hcfg hact (by omega) hspl.1 (by decide) (by decide)
  rw [b2_enc_96]
  apply rt_split hcfg hact (by omega) hspl.2.1 (fitsNum_small 96 (by decide)) (by omega)
  rw [hSp96L, hSp96R]
  apply runsTo_trans (b2_unpack24_runs hcfg hact (by rw [ba_size_extract colBytes _ _ (by omega)]; omega)
    hu0.1 hu0.2.1 hu0.2.2.1 hu0.2.2.2.1 hu0.2.2.2.2.1 hu0.2.2.2.2.2.1 hu0.2.2.2.2.2.2.1 hu0.2.2.2.2.2.2.2.1
    hu0.2.2.2.2.2.2.2.2.1 hu0.2.2.2.2.2.2.2.2.2.1 hu0.2.2.2.2.2.2.2.2.2.2.1 hu0.2.2.2.2.2.2.2.2.2.2.2.1
    hu0.2.2.2.2.2.2.2.2.2.2.2.2.1 hu0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hu0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hu0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hu0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  apply rt_smallInt s4 hact (by omega) hsh.1
  apply rt_lshift hcfg hact (by omega) hsh.2.1 hfe4 (fitsNum_small s4 (by omega)) (by omega) hfw4
  apply rt_swap hact (by omega) hsh.2.2.1
  -- Split 72 | e3 (ops 29..52)
  apply rt_push (.direct 1) _ hcfg hact (by omega) hspl.2.2.1 (by decide) (by decide)
  rw [b2_enc_72]
  apply rt_split hcfg hact (by omega) hspl.2.2.2.1 (fitsNum_small 72 (by decide))
    (by rw [ba_size_extract colBytes _ _ (by omega)]; omega)
  rw [hSp72L, hSp72R]
  apply runsTo_trans (b2_unpack24_runs hcfg hact (by rw [ba_size_extract colBytes _ _ (by omega)]; omega)
    hu1.1 hu1.2.1 hu1.2.2.1 hu1.2.2.2.1 hu1.2.2.2.2.1 hu1.2.2.2.2.2.1 hu1.2.2.2.2.2.2.1 hu1.2.2.2.2.2.2.2.1
    hu1.2.2.2.2.2.2.2.2.1 hu1.2.2.2.2.2.2.2.2.2.1 hu1.2.2.2.2.2.2.2.2.2.2.1 hu1.2.2.2.2.2.2.2.2.2.2.2.1
    hu1.2.2.2.2.2.2.2.2.2.2.2.2.1 hu1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hu1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hu1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hu1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  apply rt_rot hact (by omega) hsh.2.2.2.1
  apply rt_add hcfg hact (by omega) hsh.2.2.2.2.1 hfe3 hfw4 hfa3
  apply rt_smallInt s3 hact (by omega) hsh.2.2.2.2.2.1
  apply rt_lshift hcfg hact (by omega) hsh.2.2.2.2.2.2.1 hfa3 (fitsNum_small s3 (by omega)) (by omega) hfw3
  apply rt_swap hact (by omega) hsh.2.2.2.2.2.2.2.1
  -- Split 48 | e2 (ops 53..76)
  apply rt_push (.direct 1) _ hcfg hact (by omega) hspl.2.2.2.2.1 (by decide) (by decide)
  rw [b2_enc_48]
  apply rt_split hcfg hact (by omega) hspl.2.2.2.2.2.1 (fitsNum_small 48 (by decide))
    (by rw [ba_size_extract colBytes _ _ (by omega)]; omega)
  rw [hSp48L, hSp48R]
  apply runsTo_trans (b2_unpack24_runs hcfg hact (by rw [ba_size_extract colBytes _ _ (by omega)]; omega)
    hu2.1 hu2.2.1 hu2.2.2.1 hu2.2.2.2.1 hu2.2.2.2.2.1 hu2.2.2.2.2.2.1 hu2.2.2.2.2.2.2.1 hu2.2.2.2.2.2.2.2.1
    hu2.2.2.2.2.2.2.2.2.1 hu2.2.2.2.2.2.2.2.2.2.1 hu2.2.2.2.2.2.2.2.2.2.2.1 hu2.2.2.2.2.2.2.2.2.2.2.2.1
    hu2.2.2.2.2.2.2.2.2.2.2.2.2.1 hu2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hu2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hu2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hu2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  apply rt_rot hact (by omega) hsh.2.2.2.2.2.2.2.2.1
  apply rt_add hcfg hact (by omega) hsh.2.2.2.2.2.2.2.2.2.1 hfe2 hfw3 hfa2
  apply rt_smallInt s2 hact (by omega) hsh.2.2.2.2.2.2.2.2.2.2.1
  apply rt_lshift hcfg hact (by omega) hsh.2.2.2.2.2.2.2.2.2.2.2.1 hfa2 (fitsNum_small s2 (by omega)) (by omega) hfw2
  apply rt_swap hact (by omega) hsh.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Split 24 | e1 (ops 77..100)
  apply rt_push (.direct 1) _ hcfg hact (by omega) hspl.2.2.2.2.2.2.1 (by decide) (by decide)
  rw [b2_enc_24]
  apply rt_split hcfg hact (by omega) hspl.2.2.2.2.2.2.2 (fitsNum_small 24 (by decide))
    (by rw [ba_size_extract colBytes _ _ (by omega)]; omega)
  rw [hSp24L, hSp24R]
  apply runsTo_trans (b2_unpack24_runs hcfg hact (by rw [ba_size_extract colBytes _ _ (by omega)]; omega)
    hu3.1 hu3.2.1 hu3.2.2.1 hu3.2.2.2.1 hu3.2.2.2.2.1 hu3.2.2.2.2.2.1 hu3.2.2.2.2.2.2.1 hu3.2.2.2.2.2.2.2.1
    hu3.2.2.2.2.2.2.2.2.1 hu3.2.2.2.2.2.2.2.2.2.1 hu3.2.2.2.2.2.2.2.2.2.2.1 hu3.2.2.2.2.2.2.2.2.2.2.2.1
    hu3.2.2.2.2.2.2.2.2.2.2.2.2.1 hu3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hu3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hu3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hu3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  apply rt_rot hact (by omega) hsh.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply rt_add hcfg hact (by omega) hsh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hfe1 hfw2 hfa1
  apply rt_smallInt s1 hact (by omega) hsh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply rt_lshift hcfg hact (by omega) hsh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hfa1 (fitsNum_small s1 (by omega)) (by omega) hfw1
  apply rt_swap hact (by omega) hsh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Unpack e0, add, CANON17 (ops 101..120)
  apply runsTo_trans (b2_unpack24_runs hcfg hact (by rw [ba_size_extract colBytes _ _ (by omega)]; omega)
    hu4.1 hu4.2.1 hu4.2.2.1 hu4.2.2.2.1 hu4.2.2.2.2.1 hu4.2.2.2.2.2.1 hu4.2.2.2.2.2.2.1 hu4.2.2.2.2.2.2.2.1
    hu4.2.2.2.2.2.2.2.2.1 hu4.2.2.2.2.2.2.2.2.2.1 hu4.2.2.2.2.2.2.2.2.2.2.1 hu4.2.2.2.2.2.2.2.2.2.2.2.1
    hu4.2.2.2.2.2.2.2.2.2.2.2.2.1 hu4.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hu4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hu4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hu4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  apply rt_add hcfg hact (by omega) hsh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hfw1 hfe0 (by rw [Int.add_comm]; exact hfw0)
  apply rt_smallInt 1 hact (by omega) hsh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by omega) hsh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, _ + pack17 (e 0), rest,
     by rw [Int.add_comm]; exact hB0, rfl, by rw [Int.add_comm, hU0]⟩
  exact runsTo_refl _

/-- `blob2 fn65` (`id = 0x55`, 121 ops, cost `144`): 5-limb BLAKE3 word reconstruction `m2v2ReconA`
    (`c[off] + 64*c[off+1] + 4096*c[off+2] + 524288*c[off+3] + 67108864*c[off+4]`). -/
theorem cert_m2v2_b2Fn65_RECON_A :
    FnSpec m2v2B2FnOps_65 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 144 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (colBytes : ByteArray) (nCols off : Nat) (rest : List ByteArray),
        nCols ≤ 64 ∧ off + 5 ≤ nCols ∧ colBytes.size = 24 * nCols ∧
        (∀ j < 5, (decodeEF3_24 (colBytes.extract (24 * (off + j)) (24 * (off + j + 1)))).canonical) ∧
        sin = encodeScriptNum (Int.ofNat off) :: colBytes :: rest ∧
        sout = encodeScriptNum (pack17 (m2v2ReconA (m2v2DecodeEF3Slice colBytes 0 nCols) off)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, colBytes, nCols, off, rest, hnc, hoff, hcolSz, hCan, rfl, rfl⟩
  have hRun := b2_recon5_exec (ops := m2v2B2FnOps_65) (tx := tx) (idx := idx) (cs := cs) (alt := altOut) (rest := rest)
    (s4 := 7) (s3 := 7) (s2 := 6) (s1 := 6)
    hcfg htbl hact hnc hoff hcolSz hCan (by decide) (by decide) (by decide) (by decide) m2v2B2FnOps_65_size
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
                 ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
                 ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
                 ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩)
  have hEq : m2v2ReconA (m2v2DecodeEF3Slice colBytes 0 nCols) off =
      EF3.add (EF3.add (EF3.add (EF3.add
        (decodeEF3_24 (colBytes.extract (24 * (off + 0)) (24 * (off + 0 + 1))))
        (EF3.scale (decodeEF3_24 (colBytes.extract (24 * (off + 1)) (24 * (off + 1 + 1)))) (Int.ofNat (2 ^ 6))))
        (EF3.scale (decodeEF3_24 (colBytes.extract (24 * (off + 2)) (24 * (off + 2 + 1)))) (Int.ofNat (2 ^ (6 + 6)))))
        (EF3.scale (decodeEF3_24 (colBytes.extract (24 * (off + 3)) (24 * (off + 3 + 1)))) (Int.ofNat (2 ^ (6 + 6 + 7)))))
        (EF3.scale (decodeEF3_24 (colBytes.extract (24 * (off + 4)) (24 * (off + 4 + 1)))) (Int.ofNat (2 ^ (6 + 6 + 7 + 7)))) := by
    unfold m2v2ReconA; dsimp only
    have hg : ∀ j < 5, (m2v2DecodeEF3Slice colBytes 0 nCols).getD (off + j) EF3.zero =
        decodeEF3_24 (colBytes.extract (24 * (off + j)) (24 * (off + j + 1))) := fun j hj =>
      b2_decode_ef3_slice_getD colBytes nCols (off + j) (by omega)
    rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide)]
    rfl
  rw [hEq]; exact hRun

/-- `blob2 fn66` (`id = 0x6f`, 121 ops, cost `144`): 5-limb BLAKE3 word reconstruction `m2v2ReconB`
    (`c[off] + 128*c[off+1] + 16384*c[off+2] + 1048576*c[off+3] + 67108864*c[off+4]`). -/
theorem cert_m2v2_b2Fn66_RECON_B :
    FnSpec m2v2B2FnOps_66 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 144 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (colBytes : ByteArray) (nCols off : Nat) (rest : List ByteArray),
        nCols ≤ 64 ∧ off + 5 ≤ nCols ∧ colBytes.size = 24 * nCols ∧
        (∀ j < 5, (decodeEF3_24 (colBytes.extract (24 * (off + j)) (24 * (off + j + 1)))).canonical) ∧
        sin = encodeScriptNum (Int.ofNat off) :: colBytes :: rest ∧
        sout = encodeScriptNum (pack17 (m2v2ReconB (m2v2DecodeEF3Slice colBytes 0 nCols) off)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, colBytes, nCols, off, rest, hnc, hoff, hcolSz, hCan, rfl, rfl⟩
  have hRun := b2_recon5_exec (ops := m2v2B2FnOps_66) (tx := tx) (idx := idx) (cs := cs) (alt := altOut) (rest := rest)
    (s4 := 6) (s3 := 6) (s2 := 7) (s1 := 7)
    hcfg htbl hact hnc hoff hcolSz hCan (by decide) (by decide) (by decide) (by decide) m2v2B2FnOps_66_size
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
                 ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
                 ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
                 ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩)
  have hEq : m2v2ReconB (m2v2DecodeEF3Slice colBytes 0 nCols) off =
      EF3.add (EF3.add (EF3.add (EF3.add
        (decodeEF3_24 (colBytes.extract (24 * (off + 0)) (24 * (off + 0 + 1))))
        (EF3.scale (decodeEF3_24 (colBytes.extract (24 * (off + 1)) (24 * (off + 1 + 1)))) (Int.ofNat (2 ^ 7))))
        (EF3.scale (decodeEF3_24 (colBytes.extract (24 * (off + 2)) (24 * (off + 2 + 1)))) (Int.ofNat (2 ^ (7 + 7)))))
        (EF3.scale (decodeEF3_24 (colBytes.extract (24 * (off + 3)) (24 * (off + 3 + 1)))) (Int.ofNat (2 ^ (7 + 7 + 6)))))
        (EF3.scale (decodeEF3_24 (colBytes.extract (24 * (off + 4)) (24 * (off + 4 + 1)))) (Int.ofNat (2 ^ (7 + 7 + 6 + 6)))) := by
    unfold m2v2ReconB; dsimp only
    have hg : ∀ j < 5, (m2v2DecodeEF3Slice colBytes 0 nCols).getD (off + j) EF3.zero =
        decodeEF3_24 (colBytes.extract (24 * (off + j)) (24 * (off + j + 1))) := fun j hj =>
      b2_decode_ef3_slice_getD colBytes nCols (off + j) (by omega)
    rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide)]
    rfl
  rw [hEq]; exact hRun

/-- `blob2 fn67` (`id = 0x70`, 65 ops, cost `598`): full 8-entry equality table `m2v2Eq3Tab x0 x1 x2`. -/
theorem cert_m2v2_b2Fn67_EQ3_TAB :
    FnSpec m2v2B2FnOps_67 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 598 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x0 x1 x2 : EF3) (rest : List ByteArray),
        x0.canonical ∧ x1.canonical ∧ x2.canonical ∧
        sin = encodeScriptNum (pack17 x2) :: encodeScriptNum (pack17 x1) :: encodeScriptNum (pack17 x0) :: rest ∧
        sout = encodeScriptNum (pack17 ((m2v2Eq3Tab x0 x1 x2).getD 0 EF3.zero)) ::
               encodeScriptNum (pack17 ((m2v2Eq3Tab x0 x1 x2).getD 1 EF3.zero)) ::
               encodeScriptNum (pack17 ((m2v2Eq3Tab x0 x1 x2).getD 2 EF3.zero)) ::
               encodeScriptNum (pack17 ((m2v2Eq3Tab x0 x1 x2).getD 3 EF3.zero)) ::
               encodeScriptNum (pack17 ((m2v2Eq3Tab x0 x1 x2).getD 4 EF3.zero)) ::
               encodeScriptNum (pack17 ((m2v2Eq3Tab x0 x1 x2).getD 5 EF3.zero)) ::
               encodeScriptNum (pack17 ((m2v2Eq3Tab x0 x1 x2).getD 6 EF3.zero)) ::
               encodeScriptNum (pack17 ((m2v2Eq3Tab x0 x1 x2).getD 7 EF3.zero)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, x0, x1, x2, rest, hx0, hx1, hx2, rfl, rfl⟩
  have hlk3c := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_62
  have hlk48 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_0
  have hlk0 := m2v2B2_lk_fn46 htbl
  let o0 := ef3OneMinus x0; let o1 := ef3OneMinus x1; let o2 := ef3OneMinus x2
  have ho0 : o0.canonical := sc_ef3_sub_canon _ _
  have ho1 : o1.canonical := sc_ef3_sub_canon _ _
  have ho2 : o2.canonical := sc_ef3_sub_canon _ _
  let q0 := EF3.mul o0 o1; let q1 := EF3.mul x0 o1; let q2 := EF3.mul o0 x1; let q3 := EF3.mul x0 x1
  have hq0 : q0.canonical := sc_ef3_mul_canon _ _
  have hq1 : q1.canonical := sc_ef3_mul_canon _ _
  have hq2 : q2.canonical := sc_ef3_mul_canon _ _
  have hq3 : q3.canonical := sc_ef3_mul_canon _ _
  apply rt_cast_cost (show
    1+(1+(1+((1+31)+(1+(1+((1+31)+(1+(1+((1+34)+(1+(1+(1+(1+((1+38)+(1+(1+((1+38)+(1+((1+34)+(1+(1+(1+(1+(
    1+(1+((1+31)+(1+(1+(1+((1+38)+(1+(1+(1+((1+38)+(1+(1+(1+((1+38)+(1+(1+(1+(1+((1+34)+(1+(
    1+(1+((1+38)+(1+(1+((1+38)+(1+(1+((1+38)+(1+((1+34)+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 598 by decide)
  apply rt_toAlt hact (by decide) rfl
  apply rt_over hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn62_ONE_MINUS_PK hact (by decide) rfl hlk3c decode_m2v2B2FnBody_62
    ⟨hcfg, htbl, rfl, rfl, rfl, x0, _, hx0, rfl, rfl⟩
  apply rt_over hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn62_ONE_MINUS_PK hact (by decide) rfl hlk3c decode_m2v2B2FnBody_62
    ⟨hcfg, htbl, rfl, rfl, rfl, x1, _, hx1, rfl, rfl⟩
  apply rt_2dup hact (by decide) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 o0, pack17 o1, _, by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound o0 ho0),
     sc_packedBound_mono (by omega) (pack17_packedBound o1 ho1), rfl,
     by rw [unpack17_pack17 o0 ho0, unpack17_pack17 o1 ho1]⟩
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn0_OVER_MUL_TOALT hact (by decide) rfl hlk48 decode_m2v2B2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, o1, x0, _, ho1, hx0, rfl, rfl, rfl⟩
  apply rt_drop hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn0_OVER_MUL_TOALT hact (by decide) rfl hlk48 decode_m2v2B2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, x1, o0, _, hx1, ho0, rfl, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 x0, pack17 x1, _, by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound x0 hx0),
     sc_packedBound_mono (by omega) (pack17_packedBound x1 hx1), rfl,
     by rw [unpack17_pack17 x0 hx0, unpack17_pack17 x1 hx1]⟩
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_dup hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn62_ONE_MINUS_PK hact (by decide) rfl hlk3c decode_m2v2B2FnBody_62
    ⟨hcfg, htbl, rfl, rfl, rfl, x2, _, hx2, rfl, rfl⟩
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn0_OVER_MUL_TOALT hact (by decide) rfl hlk48 decode_m2v2B2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, o2, q0, _, ho2, hq0, rfl, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn0_OVER_MUL_TOALT hact (by decide) rfl hlk48 decode_m2v2B2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, o2, q1, _, ho2, hq1, rfl, rfl, rfl⟩
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn0_OVER_MUL_TOALT hact (by decide) rfl hlk48 decode_m2v2B2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, o2, q2, _, ho2, hq2, rfl, rfl, rfl⟩
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 q3, pack17 o2, _, by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound q3 hq3),
     sc_packedBound_mono (by omega) (pack17_packedBound o2 ho2), rfl,
     by rw [unpack17_pack17 q3 hq3, unpack17_pack17 o2 ho2]⟩
  apply rt_toAlt hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn0_OVER_MUL_TOALT hact (by decide) rfl hlk48 decode_m2v2B2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, x2, q0, _, hx2, hq0, rfl, rfl, rfl⟩
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn0_OVER_MUL_TOALT hact (by decide) rfl hlk48 decode_m2v2B2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, x2, q1, _, hx2, hq1, rfl, rfl, rfl⟩
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn0_OVER_MUL_TOALT hact (by decide) rfl hlk48 decode_m2v2B2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, x2, q2, _, hx2, hq2, rfl, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 q3, pack17 x2, _, by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound q3 hq3),
     sc_packedBound_mono (by omega) (pack17_packedBound x2 hx2), rfl,
     by rw [unpack17_pack17 q3 hq3, unpack17_pack17 x2 hx2]⟩
  apply rt_toAlt hact (by decide) rfl
  repeat (apply rt_fromAlt hact (by decide) rfl)
  exact runsTo_refl _

/-- `blob2 fn68` (`id = 0x7c`, 58 ops, cost `295`): consuming 4-way rational fraction combine
    `m2v2Combine4Frac [n0, n1, n2, n3] [d0, d1, d2, d3]`. -/
theorem cert_m2v2_b2Fn68_COMBINE_4FRAC :
    FnSpec m2v2B2FnOps_68 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 295 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n0 n1 n2 n3 d0 d1 d2 d3 : EF3) (rest : List ByteArray),
        n0.canonical ∧ n1.canonical ∧ n2.canonical ∧ n3.canonical ∧
        d0.canonical ∧ d1.canonical ∧ d2.canonical ∧ d3.canonical ∧
        sin = encodeScriptNum (pack17 d3) :: encodeScriptNum (pack17 d2) ::
              encodeScriptNum (pack17 d1) :: encodeScriptNum (pack17 d0) ::
              encodeScriptNum (pack17 n3) :: encodeScriptNum (pack17 n2) ::
              encodeScriptNum (pack17 n1) :: encodeScriptNum (pack17 n0) :: rest ∧
        sout = encodeScriptNum (pack17 (m2v2Combine4Frac [n0, n1, n2, n3] [d0, d1, d2, d3]).2) ::
               encodeScriptNum (pack17 (m2v2Combine4Frac [n0, n1, n2, n3] [d0, d1, d2, d3]).1) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, n0, n1, n2, n3, d0, d1, d2, d3, rest,
    hn0, hn1, hn2, hn3, hd0, hd1, hd2, hd3, rfl, rfl⟩
  have hlk0 := m2v2B2_lk_fn46 htbl
  have hlk3 := m2v2B2_lk_fn49 htbl
  have hlk1 := m2v2B2_lk_fn47 htbl
  let q01 := EF3.mul d0 d1
  let q23 := EF3.mul d2 d3
  let p01 := EF3.add (EF3.mul n0 d1) (EF3.mul n1 d0)
  let p23 := EF3.add (EF3.mul n2 d3) (EF3.mul n3 d2)
  have hq01 : q01.canonical := sc_ef3_mul_canon _ _
  have hq23 : q23.canonical := sc_ef3_mul_canon _ _
  have hp01 : p01.canonical := sc_ef3_add_canon _ _
  have hp23 : p23.canonical := sc_ef3_add_canon _ _
  have hmul : ∀ (a b : EF3), a.canonical → b.canonical →
      PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 a) (pack17 b)) ∧
      unpack17 (m2v2MulUnredPk (pack17 a) (pack17 b)) = EF3.mul a b := fun a b ha hb => by
    have ⟨hB, hU⟩ := b3_mulUnredPk_props (pack17 a) (pack17 b) 1 1 (by decide) (by decide) (by decide)
      (sc_packedBound_mono (by omega) (pack17_packedBound a ha))
      (sc_packedBound_mono (by omega) (pack17_packedBound b hb))
    rw [unpack17_pack17 a ha, unpack17_pack17 b hb] at hU
    exact ⟨hB, hU⟩
  have ⟨hM23aB, hM23aU⟩ := hmul n2 d3 hn2 hd3
  have ⟨hM23bB, hM23bU⟩ := hmul d2 n3 hd2 hn3
  have hS23B := sc_packedBound_add hM23aB hM23bB
  have hS23U : unpack17 (m2v2MulUnredPk (pack17 n2) (pack17 d3) + m2v2MulUnredPk (pack17 d2) (pack17 n3)) = p23 := by
    rw [sc_unpack17_add hM23aB hM23bB (by unfold PNat; decide), hM23aU, hM23bU, b2_ef3_mul_comm d2 n3]
  have ⟨hM01aB, hM01aU⟩ := hmul n0 d1 hn0 hd1
  have ⟨hM01bB, hM01bU⟩ := hmul n1 d0 hn1 hd0
  have hS01B := sc_packedBound_add hM01aB hM01bB
  have hS01U : unpack17 (m2v2MulUnredPk (pack17 n0) (pack17 d1) + m2v2MulUnredPk (pack17 n1) (pack17 d0)) = p01 := by
    rw [sc_unpack17_add hM01aB hM01bB (by unfold PNat; decide), hM01aU, hM01bU]
  have ⟨hMFaB, hMFaU⟩ := hmul q01 p23 hq01 hp23
  have ⟨hMFbB, hMFbU⟩ := hmul p01 q23 hp01 hq23
  have hSFB := sc_packedBound_add hMFaB hMFbB
  have hSFU : unpack17 (m2v2MulUnredPk (pack17 q01) (pack17 p23) + m2v2MulUnredPk (pack17 p01) (pack17 q23)) =
      EF3.add (EF3.mul p01 q23) (EF3.mul p23 q01) := by
    rw [sc_unpack17_add hMFaB hMFbB (by unfold PNat; decide), hMFaU, hMFbU, b2_ef3_mul_comm q01 p23, b2_ef3_add_comm]
  apply rt_cast_cost (show
    1+(1+(1+(1+(1+((1+34)+(1+(1+(1+(1+(1+(1+((1+34)+(1+(1+(1+(1+(1+((1+11)+(1+(1+(1+(1+((1+11)+(1+(1+((1+23)+(1+(
    1+(1+(1+(1+((1+11)+(1+(1+(1+((1+11)+(1+(1+((1+23)+(1+(1+(1+(1+(1+((1+34)+(1+(1+(1+((1+11)+(1+(1+(1+((1+11)+(1+(1+((1+23)+(1+0))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 295 by decide)
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 d0, pack17 d1, _, by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound d0 hd0),
     sc_packedBound_mono (by omega) (pack17_packedBound d1 hd1), rfl,
     by rw [unpack17_pack17 d0 hd0, unpack17_pack17 d1 hd1]⟩
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 d2, pack17 d3, _, by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound d2 hd2),
     sc_packedBound_mono (by omega) (pack17_packedBound d3 hd3), rfl,
     by rw [unpack17_pack17 d2 hd2, unpack17_pack17 d3 hd3]⟩
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 n2, pack17 d3, _, by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound n2 hn2),
     sc_packedBound_mono (by omega) (pack17_packedBound d3 hd3), rfl, rfl⟩
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 d2, pack17 n3, _, by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound d2 hd2),
     sc_packedBound_mono (by omega) (pack17_packedBound n3 hn3), rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) hM23aB)
    (packedBound_fitsNum (by unfold PNat; decide) hM23bB)
    (packedBound_fitsNum (by unfold PNat; decide) hS23B)
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, _, _, sc_packedBound_mono (by unfold PNat; decide) hS23B, rfl, by rw [hS23U]⟩
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 n0, pack17 d1, _, by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound n0 hn0),
     sc_packedBound_mono (by omega) (pack17_packedBound d1 hd1), rfl, rfl⟩
  apply rt_rot hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 n1, pack17 d0, _, by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound n1 hn1),
     sc_packedBound_mono (by omega) (pack17_packedBound d0 hd0), rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) hM01aB)
    (packedBound_fitsNum (by unfold PNat; decide) hM01bB)
    (packedBound_fitsNum (by unfold PNat; decide) hS01B)
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, _, _, sc_packedBound_mono (by unfold PNat; decide) hS01B, rfl, by rw [hS01U]⟩
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_2dup hact (by decide) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 q23, pack17 q01, _, by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound q23 hq23),
     sc_packedBound_mono (by omega) (pack17_packedBound q01 hq01), rfl,
     by rw [unpack17_pack17 q23 hq23, unpack17_pack17 q01 hq01, b2_ef3_mul_comm]⟩
  apply rt_toAlt hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 q01, pack17 p23, _, by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound q01 hq01),
     sc_packedBound_mono (by omega) (pack17_packedBound p23 hp23), rfl, rfl⟩
  apply rt_rot hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 p01, pack17 q23, _, by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound p01 hp01),
     sc_packedBound_mono (by omega) (pack17_packedBound q23 hq23), rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) hMFaB)
    (packedBound_fitsNum (by unfold PNat; decide) hMFbB)
    (packedBound_fitsNum (by unfold PNat; decide) hSFB)
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, _, _, sc_packedBound_mono (by unfold PNat; decide) hSFB, rfl, by rw [hSFU]⟩
  apply rt_fromAlt hact (by decide) rfl
  exact runsTo_refl _

/-- `blob2 fn69` (`id = 0x41`, 22 ops, cost `78`): 4-tuple LogUp linear encoding
    `((((gamma + t0) + b1*t1) + b2*t2) + b3*t3)`. -/
theorem cert_m2v2_b2Fn69_ENC4_PK :
    FnSpec m2v2B2FnOps_69 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 78 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (gamma b1 b2 b3 t0 t1 t2 t3 : EF3) (rest : List ByteArray),
        gamma.canonical ∧ b1.canonical ∧ b2.canonical ∧ b3.canonical ∧
        t0.canonical ∧ t1.canonical ∧ t2.canonical ∧ t3.canonical ∧
        sin = encodeScriptNum (pack17 t3) :: encodeScriptNum (pack17 t2) ::
              encodeScriptNum (pack17 t1) :: encodeScriptNum (pack17 t0) ::
              encodeScriptNum (pack17 b3) :: encodeScriptNum (pack17 b2) ::
              encodeScriptNum (pack17 b1) :: encodeScriptNum (pack17 gamma) :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.add (EF3.add (EF3.add (EF3.add gamma t0) (EF3.mul b1 t1))
          (EF3.mul b2 t2)) (EF3.mul b3 t3))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, gamma, b1, b2, b3, t0, t1, t2, t3, rest,
    hg, hb1, hb2, hb3, ht0, ht1, ht2, ht3, rfl, rfl⟩
  have hlk3 := m2v2B2_lk_fn49 htbl
  have hlk1 := m2v2B2_lk_fn47 htbl
  have hmul : ∀ (a b : EF3), a.canonical → b.canonical →
      PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 a) (pack17 b)) ∧
      unpack17 (m2v2MulUnredPk (pack17 a) (pack17 b)) = EF3.mul a b := fun a b ha hb => by
    have ⟨hB, hU⟩ := b3_mulUnredPk_props (pack17 a) (pack17 b) 1 1 (by decide) (by decide) (by decide)
      (sc_packedBound_mono (by omega) (pack17_packedBound a ha))
      (sc_packedBound_mono (by omega) (pack17_packedBound b hb))
    rw [unpack17_pack17 a ha, unpack17_pack17 b hb] at hU
    exact ⟨hB, hU⟩
  have ⟨hM3B, hM3U⟩ := hmul t3 b3 ht3 hb3
  have ⟨hM2B, hM2U⟩ := hmul t2 b2 ht2 hb2
  have ⟨hM1B, hM1U⟩ := hmul t1 b1 ht1 hb1
  have hS23B := sc_packedBound_add hM2B hM3B
  have hS123B := sc_packedBound_add hM1B hS23B
  have hS0B := sc_packedBound_add (pack17_packedBound t0 ht0) hS123B
  have hAllB := sc_packedBound_add (pack17_packedBound gamma hg) hS0B
  have hAllU : unpack17 (pack17 gamma + (pack17 t0 + (m2v2MulUnredPk (pack17 t1) (pack17 b1) +
      (m2v2MulUnredPk (pack17 t2) (pack17 b2) + m2v2MulUnredPk (pack17 t3) (pack17 b3))))) =
      EF3.add (EF3.add (EF3.add (EF3.add gamma t0) (EF3.mul b1 t1)) (EF3.mul b2 t2)) (EF3.mul b3 t3) := by
    rw [sc_unpack17_add (pack17_packedBound gamma hg) hS0B (by unfold PNat; decide),
        sc_unpack17_add (pack17_packedBound t0 ht0) hS123B (by unfold PNat; decide),
        sc_unpack17_add hM1B hS23B (by unfold PNat; decide),
        sc_unpack17_add hM2B hM3B (by unfold PNat; decide),
        unpack17_pack17 gamma hg, unpack17_pack17 t0 ht0, hM1U, hM2U, hM3U,
        b2_ef3_mul_comm t1 b1, b2_ef3_mul_comm t2 b2, b2_ef3_mul_comm t3 b3]
    simp only [b2_ef3_add_assoc]
  apply rt_cast_cost (show
    1+(1+(1+((1+11)+(1+(1+(1+(1+((1+11)+(1+(1+(1+(1+(1+(1+((1+11)+(1+(1+(1+(1+(1+((1+23)+0))))))))))))))))))))) = 78 by decide)
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 t3, pack17 b3, _, by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound t3 ht3),
     sc_packedBound_mono (by omega) (pack17_packedBound b3 hb3), rfl, rfl⟩
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 t2, pack17 b2, _, by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound t2 ht2),
     sc_packedBound_mono (by omega) (pack17_packedBound b2 hb2), rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  apply rt_add hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) hM2B)
    (packedBound_fitsNum (by unfold PNat; decide) hM3B)
    (packedBound_fitsNum (by unfold PNat; decide) hS23B)
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 t1, pack17 b1, _, by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound t1 ht1),
     sc_packedBound_mono (by omega) (pack17_packedBound b1 hb1), rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  apply rt_add hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) hM1B)
    (packedBound_fitsNum (by unfold PNat; decide) hS23B)
    (packedBound_fitsNum (by unfold PNat; decide) hS123B)
  apply rt_add hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound t0 ht0))
    (packedBound_fitsNum (by unfold PNat; decide) hS123B)
    (packedBound_fitsNum (by unfold PNat; decide) hS0B)
  apply rt_add hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound gamma hg))
    (packedBound_fitsNum (by unfold PNat; decide) hS0B)
    (packedBound_fitsNum (by unfold PNat; decide) hAllB)
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, _, rest, sc_packedBound_mono (by unfold PNat; decide) hAllB, rfl, by rw [hAllU]⟩
  exact runsTo_refl _

/-- `blob2 fn70` (`id = 0x53`, 29 ops, cost `96`): 5-tuple LogUp linear encoding
    `(((((gamma + t0) + b1*t1) + b2*t2) + b3*t3) + b4*t4)`. -/
theorem cert_m2v2_b2Fn70_ENC5_PK :
    FnSpec m2v2B2FnOps_70 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 96 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (gamma b1 b2 b3 b4 t0 t1 t2 t3 t4 : EF3) (rest : List ByteArray),
        gamma.canonical ∧ b1.canonical ∧ b2.canonical ∧ b3.canonical ∧ b4.canonical ∧
        t0.canonical ∧ t1.canonical ∧ t2.canonical ∧ t3.canonical ∧ t4.canonical ∧
        sin = encodeScriptNum (pack17 t4) :: encodeScriptNum (pack17 t3) ::
              encodeScriptNum (pack17 t2) :: encodeScriptNum (pack17 t1) ::
              encodeScriptNum (pack17 t0) :: encodeScriptNum (pack17 b4) ::
              encodeScriptNum (pack17 b3) :: encodeScriptNum (pack17 b2) ::
              encodeScriptNum (pack17 b1) :: encodeScriptNum (pack17 gamma) :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add gamma t0) (EF3.mul b1 t1))
          (EF3.mul b2 t2)) (EF3.mul b3 t3)) (EF3.mul b4 t4))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, gamma, b1, b2, b3, b4, t0, t1, t2, t3, t4, rest,
    hg, hb1, hb2, hb3, hb4, ht0, ht1, ht2, ht3, ht4, rfl, rfl⟩
  have hlk3 := m2v2B2_lk_fn49 htbl
  have hlk1 := m2v2B2_lk_fn47 htbl
  have hmul : ∀ (a b : EF3), a.canonical → b.canonical →
      PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 a) (pack17 b)) ∧
      unpack17 (m2v2MulUnredPk (pack17 a) (pack17 b)) = EF3.mul a b := fun a b ha hb => by
    have ⟨hB, hU⟩ := b3_mulUnredPk_props (pack17 a) (pack17 b) 1 1 (by decide) (by decide) (by decide)
      (sc_packedBound_mono (by omega) (pack17_packedBound a ha))
      (sc_packedBound_mono (by omega) (pack17_packedBound b hb))
    rw [unpack17_pack17 a ha, unpack17_pack17 b hb] at hU
    exact ⟨hB, hU⟩
  have ⟨hM4B, hM4U⟩ := hmul t4 b4 ht4 hb4
  have ⟨hM3B, hM3U⟩ := hmul t3 b3 ht3 hb3
  have ⟨hM2B, hM2U⟩ := hmul t2 b2 ht2 hb2
  have ⟨hM1B, hM1U⟩ := hmul t1 b1 ht1 hb1
  have hS34B := sc_packedBound_add hM3B hM4B
  have hS234B := sc_packedBound_add hM2B hS34B
  have hS1234B := sc_packedBound_add hM1B hS234B
  have hS0B := sc_packedBound_add (pack17_packedBound t0 ht0) hS1234B
  have hAllB := sc_packedBound_add (pack17_packedBound gamma hg) hS0B
  have hAllU : unpack17 (pack17 gamma + (pack17 t0 + (m2v2MulUnredPk (pack17 t1) (pack17 b1) +
      (m2v2MulUnredPk (pack17 t2) (pack17 b2) +
      (m2v2MulUnredPk (pack17 t3) (pack17 b3) + m2v2MulUnredPk (pack17 t4) (pack17 b4)))))) =
      EF3.add (EF3.add (EF3.add (EF3.add (EF3.add gamma t0) (EF3.mul b1 t1))
        (EF3.mul b2 t2)) (EF3.mul b3 t3)) (EF3.mul b4 t4) := by
    rw [sc_unpack17_add (pack17_packedBound gamma hg) hS0B (by unfold PNat; decide),
        sc_unpack17_add (pack17_packedBound t0 ht0) hS1234B (by unfold PNat; decide),
        sc_unpack17_add hM1B hS234B (by unfold PNat; decide),
        sc_unpack17_add hM2B hS34B (by unfold PNat; decide),
        sc_unpack17_add hM3B hM4B (by unfold PNat; decide),
        unpack17_pack17 gamma hg, unpack17_pack17 t0 ht0, hM1U, hM2U, hM3U, hM4U,
        b2_ef3_mul_comm t1 b1, b2_ef3_mul_comm t2 b2, b2_ef3_mul_comm t3 b3, b2_ef3_mul_comm t4 b4]
    simp only [b2_ef3_add_assoc]
  apply rt_cast_cost (show
    1+(1+(1+((1+11)+(1+(1+(1+(1+((1+11)+(1+(1+(1+(1+(1+(1+((1+11)+(1+(1+(1+(1+(1+(1+((1+11)+(1+(1+(1+(1+(1+((1+23)+0)))))))))))))))))))))))))))) = 96 by decide)
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 t4, pack17 b4, _, by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound t4 ht4),
     sc_packedBound_mono (by omega) (pack17_packedBound b4 hb4), rfl, rfl⟩
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 t3, pack17 b3, _, by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound t3 ht3),
     sc_packedBound_mono (by omega) (pack17_packedBound b3 hb3), rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  apply rt_add hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) hM3B)
    (packedBound_fitsNum (by unfold PNat; decide) hM4B)
    (packedBound_fitsNum (by unfold PNat; decide) hS34B)
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 t2, pack17 b2, _, by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound t2 ht2),
     sc_packedBound_mono (by omega) (pack17_packedBound b2 hb2), rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  apply rt_add hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) hM2B)
    (packedBound_fitsNum (by unfold PNat; decide) hS34B)
    (packedBound_fitsNum (by unfold PNat; decide) hS234B)
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 t1, pack17 b1, _, by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound t1 ht1),
     sc_packedBound_mono (by omega) (pack17_packedBound b1 hb1), rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  apply rt_add hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) hM1B)
    (packedBound_fitsNum (by unfold PNat; decide) hS234B)
    (packedBound_fitsNum (by unfold PNat; decide) hS1234B)
  apply rt_add hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound t0 ht0))
    (packedBound_fitsNum (by unfold PNat; decide) hS1234B)
    (packedBound_fitsNum (by unfold PNat; decide) hS0B)
  apply rt_add hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound gamma hg))
    (packedBound_fitsNum (by unfold PNat; decide) hS0B)
    (packedBound_fitsNum (by unfold PNat; decide) hAllB)
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, _, rest, sc_packedBound_mono (by unfold PNat; decide) hAllB, rfl, by rw [hAllU]⟩
  exact runsTo_refl _

end CashVM.WhirM2Blake3V2Cert
