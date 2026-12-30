import CashVM.Hoare
import CashVM.WhirLayer2
import CashVM.WhirD13Bytes
import CashVM.WhirD13Spec

/-!
# CashVM.WhirD13CertBase

End-to-end shipped bytecode certification (Part 1) directly on the **EXACT shipped bytes**
of `whir-m1-d13/code/R.hex` (70 B) and `whir-m1-d13/code/blob1.hex` (9,877 B) —
**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**.

## Certified Theorems in This Module
1. **Exact Shipped `R.hex` Pinning & `blob1.hex` 90-Function Installation + Role Dispatch:**
   - `whirD13_R_e2e_pinning`: On exact `whirD13_R`, ANY `tx` accepted by `AcceptsTx` satisfies
     `WhirD13CrossInputBinding tx whirD13_R whirD13_codeHash` (`tx.inputs.size = 5`, all 5 inputs
     locked by `whirD13_R`, Input 1 carries `0x4d9526 || codeBlob` with `SHA256 = whirD13_codeHash`).
   - `whirD13_blob1_install_table`: Executing the 270-opcode `OP_DEFINE` prefix of exact
     `whirD13_blob1_ops` installs the exact 90-entry `whirD13_fnTable` onto any disjoint table.
   - `whirD13_blob1_dispatch`: Executing the 6-opcode dispatch tail of `whirD13_blob1_ops` routes
     `inputIndex = 0 ↦ fnBody_60 (ROLE_HEAD)`, `1 ↦ fnBody_61 (ROLE_CODE)`,
     `2, 3, 4 ↦ fnBody_62 (ROLE_T0)`.
   - `whirD13_R_e2e_dispatch`: Full composition from `whirD13_R` through `whirD13_sha256_blob1`,
     `OP_1NEGATE OP_DEFINE`, `OP_1NEGATE OP_INVOKE`, `whirD13_decode_blob1`, 90 `OP_DEFINE`s,
     and role dispatch into `ROLE_HEAD` / `ROLE_CODE` / `ROLE_T0`!
2. **Tier 1 & Tier 2 Certified `OP_DEFINE` Functions Extracted Directly from `whirD13_blob1`:**
   - `fnBody_17` (`P_CONST`), `fnBody_15` (`P_PK`), `fnBody_32` (`DUP3_TOP`),
     `fnBody_23` (`SLICE_24`), `fnBody_25` (`SLICE_168`), `fnBody_44` (`OBS`),
     `fnBody_68` (`CHK_POW`, `iff`), `fnBody_63` (`READ_IN1_AUX48`),
     `fnBody_66` (`READ_HEAD_SHARED`), `fnBody_24` (`MUL7_MOD_P`),
     `fnBody_71` (`UNP_F`, `iff`), `fnBody_6` (`UNP_EF`, `iff`),
     `fnBody_11` (`UNPF_FAST`), `fnBody_1` (`GET_EF`), `fnBody_7` (`PICK_GET_EF0`),
     `fnBody_3` (`PK_EF`), `fnBody_4` (`UNPK_SK`), `fnBody_8` (`CANON17`),
     `fnBody_35` (`PK24_TO_17_ALT`), `fnBody_40` (`SWAP_UNP_EF_PACK17`).
-/

namespace CashVM.WhirD13Cert

open CashVM
open CashVM.Hoare
open CashVM.Groth16Calibration
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec

/-! ## Section 0: Table-Lookup & Fast Arithmetic/Encoding Helpers -/

/-- A function table `tbl` contains the complete 90-function `whirD13_blob1` dictionary. -/
def HasWhirD13Table (tbl : List (ByteArray × ByteArray)) : Prop :=
  ∃ tail, tbl = whirD13_fnTable ++ tail

theorem hasWhirD13Table_self : HasWhirD13Table whirD13_fnTable :=
  ⟨[], (List.append_nil _).symm⟩

theorem hasWhirD13Table_after_R :
    HasWhirD13Table (whirD13_fnTable ++ [(ByteArray.mk #[0x81], whirD13_blob1)]) :=
  ⟨[(ByteArray.mk #[0x81], whirD13_blob1)], rfl⟩

theorem fnLookup_append_some {l1 l2 : List (ByteArray × ByteArray)} {k v : ByteArray}
    (h : fnLookup l1 k = some v) : fnLookup (l1 ++ l2) k = some v := by
  induction l1 with
  | nil => simp [fnLookup] at h
  | cons hd tl ih =>
    simp only [List.cons_append, fnLookup] at h ⊢
    cases hk : (hd.1 == k)
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ih h
    · simp only [hk, ↓reduceIte] at h ⊢
      exact h

/-- Lookup of any key present in `whirD13_fnTable` succeeds identically in any `HasWhirD13Table`. -/
theorem fnLookup_of_hasTable {tbl : List (ByteArray × ByteArray)} (htbl : HasWhirD13Table tbl)
    {k v : ByteArray} (h : fnLookup whirD13_fnTable k = some v) :
    fnLookup tbl k = some v := by
  obtain ⟨tail, rfl⟩ := htbl
  exact fnLookup_append_some h

/-- Helper: `fnLookup` over a list of `(key, body)` pairs only compares keys, never inspecting bodies.
    Proving `fnLookup whirD13_fnTable k = some body` reduces in O(90) tiny key comparisons! -/
theorem fnLookup_cons_ne {k1 k2 : ByteArray} {v1 : ByteArray} {tl : List (ByteArray × ByteArray)}
    (hne : (k1 == k2) = false) :
    fnLookup ((k1, v1) :: tl) k2 = fnLookup tl k2 := by
  simp [fnLookup, hne]

/-- Helper: `encodeNatLE` inverts `decodeNatLE` on any non-empty byte list whose last byte is nonzero. -/
theorem encodeNatLE_decodeNatLE : ∀ (bs : List UInt8), bs ≠ [] → bs.getLast? ≠ some 0x00 →
    encodeNatLE (decodeNatLE bs) = bs
  | [], h, _ => absurd rfl h
  | [b], _, hlast => by
    have hbne : b.toNat ≠ 0 := by
      intro h0
      have hb0 : b = 0x00 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h0))
      exact hlast (by simp [hb0])
    have hlt : b.toNat < 256 := b.toBitVec.isLt
    change encodeNatLE (b.toNat + 256 * 0) = [b]
    simp only [Nat.mul_zero, Nat.add_zero]
    rw [encodeNatLE]
    simp only [hbne, ↓reduceDIte]
    have hdiv : b.toNat / 256 = 0 := Nat.div_eq_of_lt hlt
    have hmod : UInt8.ofNat (b.toNat % 256) = b :=
      UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change b.toNat % 256 % 256 = b.toNat; omega))
    rw [hdiv, hmod, encodeNatLE]; rfl
  | b :: c :: rest, _, hlast => by
    have hne : c :: rest ≠ [] := List.cons_ne_nil c rest
    have hlast' : (c :: rest).getLast? ≠ some 0x00 := by simpa using hlast
    have ih := encodeNatLE_decodeNatLE (c :: rest) hne hlast'
    have hpos : decodeNatLE (c :: rest) ≠ 0 := by
      intro h0; rw [h0] at ih; simp [encodeNatLE] at ih
    have hlt : b.toNat < 256 := b.toBitVec.isLt
    have hnz : b.toNat + 256 * decodeNatLE (c :: rest) ≠ 0 := by omega
    unfold decodeNatLE
    rw [encodeNatLE]
    simp only [hnz, ↓reduceDIte]
    have hmod : UInt8.ofNat ((b.toNat + 256 * decodeNatLE (c :: rest)) % 256) = b :=
      UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
        change (b.toNat + 256 * decodeNatLE (c :: rest)) % 256 % 256 = b.toNat; omega))
    have hdiv : (b.toNat + 256 * decodeNatLE (c :: rest)) / 256 = decodeNatLE (c :: rest) := by omega
    rw [hmod, hdiv, ih]

/-- One-line positive constant ScriptNum encoding theorem (pure kernel `decide`, zero well-founded reduction!). -/
theorem encodeScriptNum_of_pos_bytes (n : Nat) (mag : List UInt8) (out : ByteArray)
    (hne : mag ≠ []) (hlast : mag.getLast? ≠ some 0x00)
    (hval : decodeNatLE mag = n) (hpos : 0 < n)
    (hout : ByteArray.mk (attachSign false mag).toArray = out) :
    encodeScriptNum (Int.ofNat n) = out := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold encodeScriptNum encodeScriptNumBytes
  dsimp only
  have hk : decodeNatLE mag = k + 1 := hval
  rw [← hk, encodeNatLE_decodeNatLE mag hne hlast, hout]

/-- Exact 9-byte little-endian ScriptNum encoding of `P = 2^64 - 2^32 + 1`. -/
def pGoldilocksBytes : ByteArray :=
  ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]

theorem encodeScriptNum_pGoldilocks : encodeScriptNum P = pGoldilocksBytes :=
  encodeScriptNum_of_pos_bytes 18446744069414584321 [0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff] pGoldilocksBytes
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact 9-byte little-endian ScriptNum encoding of `P + 1`. -/
def pPlus1Bytes : ByteArray :=
  ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]

theorem encodeScriptNum_pPlus1 : encodeScriptNum (P + 1) = pPlus1Bytes :=
  encodeScriptNum_of_pos_bytes 18446744069414584322 [0x02, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff] pPlus1Bytes
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact 9-byte little-endian ScriptNum encoding of `2 * P`. -/
def p2GoldilocksBytes : ByteArray :=
  ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01]

theorem encodeScriptNum_2P : encodeScriptNum (2 * P) = p2GoldilocksBytes :=
  encodeScriptNum_of_pos_bytes 36893488138829168642 [0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01] p2GoldilocksBytes
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact 43-byte little-endian ScriptNum encoding of `P_PACKED = P + P·B136 + P·B272`. -/
def pPackedBytes : ByteArray :=
  ByteArray.mk #[
    0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00
  ]

theorem encodeScriptNum_pPacked : encodeScriptNum P_PACKED = pPackedBytes := by
  have hP : P_PACKED = Int.ofNat 139984046353520187546076915515489390551333548011915357207522712878337377543511843992521048370804948993 := by decide
  rw [hP]
  exact encodeScriptNum_of_pos_bytes 139984046353520187546076915515489390551333548011915357207522712878337377543511843992521048370804948993
    [0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff]
    pPackedBytes (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Reusable `FitsNum` facts for all numbers appearing in WHIR-D13 field/Kronecker arithmetic. -/
theorem fitsNum_P : FitsNum P := fitsNum_of_natAbs_lt P 10 (by omega) (by decide)
theorem fitsNum_2P : FitsNum (2 * P) := fitsNum_of_natAbs_lt (2 * P) 10 (by omega) (by decide)
theorem fitsNum_P1 : FitsNum (P + 1) := fitsNum_of_natAbs_lt (P + 1) 10 (by omega) (by decide)
theorem fitsNum_P_PACKED : FitsNum P_PACKED := fitsNum_of_natAbs_lt P_PACKED 44 (by omega) (by decide)

theorem fitsNum_of_nonneg_lt {z bound : Int} (h0 : 0 ≤ z) (hlt : z < bound)
    (hb : bound.natAbs ≤ 256 ^ 90) : FitsNum z :=
  fitsNum_of_natAbs_lt z 90 (by omega) (by omega)

theorem fitsNum_canon {x : Int} (hx : FpCanon x) : FitsNum x := by
  have h1 : P.natAbs < 256 ^ 10 := by decide
  have hx0 : 0 ≤ x := hx.1
  have hxP : x < P := hx.2
  have h2 : x.natAbs < P.natAbs := by omega
  exact fitsNum_of_natAbs_lt x 10 (by omega) (by omega)

theorem fitsNum_pack17 {a : EF3} (ha : a.canonical) : FitsNum (pack17 a) := by
  have ha0 : 0 ≤ a.c0 ∧ a.c0 < P := ha.1
  have ha1 : 0 ≤ a.c1 ∧ a.c1 < P := ha.2.1
  have ha2 : 0 ≤ a.c2 ∧ a.c2 < P := ha.2.2
  have hlt : pack17 a < B136 * B272 := by
    unfold pack17
    have hb : (0 : Int) < B136 := by decide
    have hb2 : (0 : Int) < B272 := by decide
    have hp : P < B136 := by decide
    have h0 : a.c0 < B136 := by omega
    have h1 : a.c1 ≤ B136 - 1 := by omega
    have h2 : a.c2 ≤ B136 - 1 := by omega
    have m1 : a.c1 * B136 ≤ (B136 - 1) * B136 := Int.mul_le_mul_of_nonneg_right h1 (by omega)
    have m2 : a.c2 * B272 ≤ (B136 - 1) * B272 := Int.mul_le_mul_of_nonneg_right h2 (by omega)
    have heq : B272 = B136 * B136 := rfl
    have heq2 : (B136 - 1) * B136 + (B136 - 1) * B272 + B136 = B136 * B272 := by
      rw [heq]; simp only [Int.sub_mul, Int.one_mul]; omega
    omega
  have hnn : 0 ≤ pack17 a := by
    unfold pack17
    have h1 : 0 ≤ a.c1 * B136 := Int.mul_nonneg ha1.1 (by decide)
    have h2 : 0 ≤ a.c2 * B272 := Int.mul_nonneg ha2.1 (by decide)
    omega
  have hbd : (B136 * B272).natAbs ≤ 256 ^ 60 := by decide
  exact fitsNum_of_natAbs_lt (pack17 a) 60 (by omega) (by omega)

theorem fitsNum_small (n : Nat) (hn : n < 256 ^ 10) : FitsNum (Int.ofNat n) :=
  fitsNum_of_natAbs_lt (Int.ofNat n) 10 (by omega) (by simpa using hn)

theorem encodeScriptNum_size_of_fits {z : Int} (hz : FitsNum z) :
    (encodeScriptNum z).size ≤ 10000 :=
  Nat.le_trans hz (by decide)

theorem fitsNum_int_small (z : Int) (hlo : -1000000 < z) (hhi : z < 1000000) : FitsNum z :=
  fitsNum_of_natAbs_lt z 10 (by omega) (by omega)

/-- Exact unsigned LE decode of `bs ++ #[0x00]`. -/
theorem decodeScriptNum_append_zeroByte (bs : ByteArray) :
    decodeScriptNum (bs ++ ByteArray.mk #[0x00]) = Int.ofNat (decodeNatLE bs.data.toList) :=
  decodeScriptNum_append_zero bs

theorem decodeNatLE_lt_256_pow : ∀ (bs : List UInt8), decodeNatLE bs < 256 ^ bs.length
  | [] => by simp [decodeNatLE]
  | b :: rest => by
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have ih := decodeNatLE_lt_256_pow rest
    simp only [decodeNatLE, List.length_cons, Nat.pow_succ]
    have h1 : decodeNatLE rest + 1 ≤ 256 ^ rest.length := by omega
    have h2 := Nat.mul_le_mul_left 256 h1
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm 256 (256 ^ rest.length)] at h2
    omega

/-- `padScriptNum (encodeScriptNum (Int.ofNat n)) (k + 1) = some (ByteArray.mk (encodeNatFixed (k + 1) n).toArray)`
    for any `n < 128 * 256 ^ k`. -/
theorem padScriptNum_ofNat_lt_fixed (k n : Nat) (h : n < 128 * 256 ^ k) :
    padScriptNum (encodeScriptNum (Int.ofNat n)) (k + 1) =
      some (ByteArray.mk (encodeNatFixed (k + 1) n).toArray) := by
  have hp := padScriptNumBytes_ofNat_lt k n h
  unfold padScriptNum
  rw [show (encodeScriptNum (Int.ofNat n)).data.toList = encodeScriptNumBytes (Int.ofNat n) from rfl]
  rw [hp]
  rfl

/-- Unpacking a 3-slot 51-byte little-endian integer `x0 + x1·2^136 + x2·2^272`
    when `0 ≤ x0 < 128·256^16`, `0 ≤ x1 < 128·256^16`, `0 ≤ x2 < 128·256^16`. -/
theorem split51_three_slots (x0 x1 x2 : Nat)
    (hx0 : x0 < 128 * 256 ^ 16) (hx1 : x1 < 128 * 256 ^ 16) (hx2 : x2 < 128 * 256 ^ 16) :
    let v : Nat := x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)
    let bs := ByteArray.mk (encodeNatFixed 51 v).toArray
    padScriptNum (encodeScriptNum (Int.ofNat v)) 51 = some bs ∧
    bs.size = 51 ∧
    bs.extract 0 17 = ByteArray.mk (encodeNatFixed 17 x0).toArray ∧
    (bs.extract 17 51).extract 0 17 = ByteArray.mk (encodeNatFixed 17 x1).toArray ∧
    (bs.extract 17 51).extract 17 34 = ByteArray.mk (encodeNatFixed 17 x2).toArray ∧
    decodeScriptNum (ByteArray.mk (encodeNatFixed 17 x0).toArray) = Int.ofNat x0 ∧
    decodeScriptNum (ByteArray.mk (encodeNatFixed 17 x1).toArray) = Int.ofNat x1 ∧
    decodeScriptNum (ByteArray.mk (encodeNatFixed 17 x2).toArray) = Int.ofNat x2 := by
  intro v bs
  have hlt0 : x0 < 256 ^ 17 := by
    have : 128 * 256 ^ 16 < 256 ^ 17 := by decide
    omega
  have hlt1 : x1 < 256 ^ 17 := by
    have : 128 * 256 ^ 16 < 256 ^ 17 := by decide
    omega
  have hv_lt : v < 128 * 256 ^ 50 := by
    have h1 : x1 + 256 ^ 17 * x2 + 1 ≤ 256 ^ 17 * (128 * 256 ^ 16) := by
      have : x2 + 1 ≤ 128 * 256 ^ 16 := by omega
      have hm := Nat.mul_le_mul_left (256 ^ 17) this
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
    have hm2 := Nat.mul_le_mul_left (256 ^ 17) h1
    rw [Nat.mul_add, Nat.mul_one] at hm2
    have h50 : 256 ^ 17 * (256 ^ 17 * (128 * 256 ^ 16)) = 128 * 256 ^ 50 := by decide
    omega
  have hpad : padScriptNum (encodeScriptNum (Int.ofNat v)) 51 = some bs :=
    padScriptNum_ofNat_lt_fixed 50 v hv_lt
  have hsplit1 : encodeNatFixed 51 v = encodeNatFixed 17 x0 ++ encodeNatFixed 34 (x1 + 256 ^ 17 * x2) := by
    have h := encodeNatFixed_add 17 34 x0 (x1 + 256 ^ 17 * x2) hlt0
    simpa [v] using h
  have hsplit2 : encodeNatFixed 34 (x1 + 256 ^ 17 * x2) = encodeNatFixed 17 x1 ++ encodeNatFixed 17 x2 := by
    have h := encodeNatFixed_add 17 17 x1 x2 hlt1
    simpa using h
  have hsz : bs.size = 51 := by
    change (encodeNatFixed 51 v).toArray.size = 51
    rw [List.size_toArray, encodeNatFixed_length]
  have hlen17_0 : (encodeNatFixed 17 x0).length = 17 := encodeNatFixed_length 17 x0
  have hlen17_1 : (encodeNatFixed 17 x1).length = 17 := encodeNatFixed_length 17 x1
  have hlen17_2 : (encodeNatFixed 17 x2).length = 17 := encodeNatFixed_length 17 x2
  have hlen34 : (encodeNatFixed 34 (x1 + 256 ^ 17 * x2)).length = 34 := encodeNatFixed_length 34 _
  have hex0 : bs.extract 0 17 = ByteArray.mk (encodeNatFixed 17 x0).toArray := by
    apply ba_ext
    rw [ba_data_extract _ 0 17 (by decide)]
    apply Array.toList_inj.mp
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.toList_toArray, bs, hsplit1, List.drop_zero, Nat.sub_zero]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hexRem : bs.extract 17 51 = ByteArray.mk (encodeNatFixed 34 (x1 + 256 ^ 17 * x2)).toArray := by
    apply ba_ext
    rw [ba_data_extract _ 17 51 (by decide)]
    apply Array.toList_inj.mp
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.toList_toArray, bs, hsplit1]
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_of_length_le (by omega)]
  have hex1 : (bs.extract 17 51).extract 0 17 = ByteArray.mk (encodeNatFixed 17 x1).toArray := by
    rw [hexRem]; apply ba_ext
    rw [ba_data_extract _ 0 17 (by decide)]
    apply Array.toList_inj.mp
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.toList_toArray, hsplit2, List.drop_zero, Nat.sub_zero]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hex2 : (bs.extract 17 51).extract 17 34 = ByteArray.mk (encodeNatFixed 17 x2).toArray := by
    rw [hexRem]; apply ba_ext
    rw [ba_data_extract _ 17 34 (by decide)]
    apply Array.toList_inj.mp
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.toList_toArray, hsplit2]
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_of_length_le (by omega)]
  have hdec0 : decodeScriptNum (ByteArray.mk (encodeNatFixed 17 x0).toArray) = Int.ofNat x0 := by
    simpa [decodeScriptNum] using decodeScriptNumBytes_encodeNatFixed 16 x0 hx0
  have hdec1 : decodeScriptNum (ByteArray.mk (encodeNatFixed 17 x1).toArray) = Int.ofNat x1 := by
    simpa [decodeScriptNum] using decodeScriptNumBytes_encodeNatFixed 16 x1 hx1
  have hdec2 : decodeScriptNum (ByteArray.mk (encodeNatFixed 17 x2).toArray) = Int.ofNat x2 := by
    simpa [decodeScriptNum] using decodeScriptNumBytes_encodeNatFixed 16 x2 hx2
  exact ⟨hpad, hsz, hex0, hex1, hex2, hdec0, hdec1, hdec2⟩

/-- Splitting an 85-byte non-negative integer `lo + 256^51 * hi` at byte 51
    (exact core identity of `MULE_PK`, `MULE`, `SQE` in `whirD13_blob1`!). -/
theorem split85_at_51 (lo hi : Nat) (hlo : lo < 128 * 256 ^ 50) (hhi : hi < 128 * 256 ^ 33) :
    let v : Nat := lo + 256 ^ 51 * hi
    let bs := ByteArray.mk (encodeNatFixed 85 v).toArray
    padScriptNum (encodeScriptNum (Int.ofNat v)) 85 = some bs ∧
    bs.size = 85 ∧
    bs.extract 0 51 = ByteArray.mk (encodeNatFixed 51 lo).toArray ∧
    bs.extract 51 85 = ByteArray.mk (encodeNatFixed 34 hi).toArray ∧
    decodeScriptNum (ByteArray.mk (encodeNatFixed 51 lo).toArray) = Int.ofNat lo ∧
    decodeScriptNum (ByteArray.mk (encodeNatFixed 34 hi).toArray) = Int.ofNat hi := by
  intro v bs
  have hlo' : lo < 256 ^ 51 := by
    have : 128 * 256 ^ 50 < 256 ^ 51 := by decide
    omega
  have hv_lt : v < 128 * 256 ^ 84 := by
    have h1 : hi + 1 ≤ 128 * 256 ^ 33 := by omega
    have hmul := Nat.mul_le_mul_left (256 ^ 51) h1
    rw [Nat.mul_add, Nat.mul_one] at hmul
    have h84 : 256 ^ 51 * (128 * 256 ^ 33) = 128 * 256 ^ 84 := by decide
    omega
  have hpad : padScriptNum (encodeScriptNum (Int.ofNat v)) 85 = some bs :=
    padScriptNum_ofNat_lt_fixed 84 v hv_lt
  have hsplit : encodeNatFixed 85 v = encodeNatFixed 51 lo ++ encodeNatFixed 34 hi := by
    have h := encodeNatFixed_add 51 34 lo hi hlo'
    simpa [v] using h
  have hsz : bs.size = 85 := by
    change (encodeNatFixed 85 v).toArray.size = 85
    rw [List.size_toArray, encodeNatFixed_length]
  have hlen51 : (encodeNatFixed 51 lo).length = 51 := encodeNatFixed_length 51 lo
  have hlen34 : (encodeNatFixed 34 hi).length = 34 := encodeNatFixed_length 34 hi
  have hexLo : bs.extract 0 51 = ByteArray.mk (encodeNatFixed 51 lo).toArray := by
    apply ba_ext
    rw [ba_data_extract _ 0 51 (by decide)]
    apply Array.toList_inj.mp
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.toList_toArray, bs, hsplit, List.drop_zero, Nat.sub_zero]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hexHi : bs.extract 51 85 = ByteArray.mk (encodeNatFixed 34 hi).toArray := by
    apply ba_ext
    rw [ba_data_extract _ 51 85 (by decide)]
    apply Array.toList_inj.mp
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.toList_toArray, bs, hsplit]
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_of_length_le (by omega)]
  have hdecLo : decodeScriptNum (ByteArray.mk (encodeNatFixed 51 lo).toArray) = Int.ofNat lo := by
    simpa [decodeScriptNum] using decodeScriptNumBytes_encodeNatFixed 50 lo hlo
  have hdecHi : decodeScriptNum (ByteArray.mk (encodeNatFixed 34 hi).toArray) = Int.ofNat hi := by
    simpa [decodeScriptNum] using decodeScriptNumBytes_encodeNatFixed 33 hi hhi
  exact ⟨hpad, hsz, hexLo, hexHi, hdecLo, hdecHi⟩

/-! ## Section 1: Exact Shipped `R.hex` End-to-End Pinning & `blob1.hex` 90-Function Dispatch -/

private theorem decodeNum_of_encodeNumChecked (cfg : VmConfig) (z : Int) (bs : ByteArray)
    (h : encodeNumChecked cfg z = .ok bs) :
    bs = encodeScriptNum z ∧ decodeNum cfg bs = .ok z := by
  unfold encodeNumChecked at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · injection h with hbs; subst hbs
      refine ⟨rfl, ?_⟩
      unfold decodeNum
      simp_all [encode_isMinimal, decode_encode_id]

/-- Exact 70-byte `whirD13_R` is NOT a 35-byte P2SH32 script (`size = 70 ≠ 35`). -/
theorem whirD13_R_not_p2sh32 : isP2SH32 whirD13_R = none := by decide

/-- Helper: backward step extraction through the exact `OP_BEGIN .. OP_UNTIL` loop in `whirD13_R_ops`
    (opcodes `4..13`), extracting `tx.sourceOutputs[k].lockingBytecode = whirD13_R` for all `i ≤ k < 5`. -/
private theorem whirD13_R_loop_extract (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (initStack : List ByteArray) (i : Nat) (hi : i < 5) (_h5 : tx.inputs.size = 5)
    (hsrc : tx.sourceOutputs.size = 5)
    (fuel : Nat)
    (hok : (runLoop fuel
      {
        ops := whirD13_R_ops, ip := 5, codeSep := 0,
        stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none }).error = none) :
    (∀ k : Nat, i ≤ k → (hk : k < 5) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirD13_R) ∧
    ∃ fuel',
      (runLoop fuel'
        {
          ops := whirD13_R_ops, ip := 14, codeSep := 0,
          stack := encodeScriptNum 5 :: initStack, altStack := [],
          controlStack := [], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none }).error = none := by
  have hcnt : ∀ n : Nat, i = 5 - n → n ≤ 5 → 1 ≤ n →
      (∀ k : Nat, i ≤ k → (hk : k < 5) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirD13_R) ∧
      ∃ fuel',
        (runLoop fuel'
          {
            ops := whirD13_R_ops, ip := 14, codeSep := 0,
            stack := encodeScriptNum 5 :: initStack, altStack := [],
            controlStack := [], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none }).error = none := by
    intro n
    induction n generalizing i fuel with
    | zero => intro _ _ h1; omega
    | succ m ih =>
      intro hiEq hle _
      have hiLt : i < 5 := by omega
      have hfitI : FitsNum (Int.ofNat i) := fitsNum_small i (by omega)
      have hfitI1 : FitsNum (Int.ofNat (i + 1)) := fitsNum_small (i + 1) (by omega)
      have hfit5 : FitsNum 5 := fitsNum_small 5 (by decide)
      -- Step 5: OP_DUP
      obtain ⟨f1, _, h1⟩ := runLoop_step_of_ok hok rfl (by decide : 5 < whirD13_R_ops.size)
      rw [h1] at hok; clear h1
      have hs5 : stepOne 
        {
          ops := whirD13_R_ops, ip := 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } .opDup =
          {
            ops := whirD13_R_ops, ip := 6, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive; simp [executionIsActive]
      change (runLoop f1 (stepOne _ .opDup)).error = none at hok
      rw [hs5] at hok
      -- Step 6: OP_UTXOBYTECODE
      obtain ⟨f2, _, h2⟩ := runLoop_step_of_ok hok rfl (by decide : 6 < whirD13_R_ops.size)
      rw [h2] at hok; clear h2
      have hUtxo : tx.sourceOutputs[i]? = some (tx.sourceOutputs[i]'(by omega)) :=
        Array.getElem?_eq_getElem (by omega)
      change (runLoop f2 (stepOne _ .opUtxoBytecode)).error = none at hok
      have htoNatI : (Int.ofNat i).toNat = i := rfl
      have hnotNegI : ¬ (Int.ofNat i < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
      cases hchkU : checkItemLen cfg (tx.sourceOutputs[i]'(by omega)).lockingBytecode with
      | none =>
        have hs6 : stepOne
            {
              ops := whirD13_R_ops, ip := 6, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } .opUtxoBytecode =
            {
              ops := whirD13_R_ops, ip := 7, codeSep := 0,
              stack := (tx.sourceOutputs[i]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat i) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } := by
          unfold stepOne stepActive
          simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                     decodeNum_okCfg_encode hcfg hfitI, hnotNegI, htoNatI, hUtxo, pushChecked, hchkU]
        rw [hs6] at hok
        -- Step 7: OP_ACTIVEBYTECODE -> pushes encodeBytecode whirD13_R_ops = whirD13_R!
        obtain ⟨f3, _, h3⟩ := runLoop_step_of_ok hok rfl (by decide : 7 < whirD13_R_ops.size)
        rw [h3] at hok; clear h3

        have hs7 : stepOne 
          {
            ops := whirD13_R_ops, ip := 7, codeSep := 0,
            stack := (tx.sourceOutputs[i]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opActiveBytecode =
            {
              ops := whirD13_R_ops, ip := 8, codeSep := 0,
              stack := whirD13_R :: (tx.sourceOutputs[i]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat i) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } := by
          unfold stepOne stepActive
          have hsub : whirD13_R_ops.extract 0 whirD13_R_ops.size = whirD13_R_ops :=
            Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
          simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsub, whirD13_encode_R]
          exact pushChecked_okCfg hcfg (by change whirD13_R.size ≤ 10000; rw [whirD13_R_size]; decide) _
        change (runLoop f3 (stepOne _ .opActiveBytecode)).error = none at hok
        rw [hs7] at hok
        -- Step 8: OP_EQUALVERIFY -> forces tx.sourceOutputs[i].lockingBytecode = whirD13_R!
        obtain ⟨hEqI, f4, _, h4⟩ := equalVerify_extract hok rfl rfl (by decide : 8 < whirD13_R_ops.size) rfl rfl
        rw [h4] at hok; clear h4
        -- Step 9: OP_1ADD
        obtain ⟨f5, _, h5s⟩ := runLoop_step_of_ok hok rfl (by decide : 9 < whirD13_R_ops.size)
        rw [h5s] at hok; clear h5s
        have hs9 : stepOne
            {
              ops := whirD13_R_ops, ip := 9, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
              controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } .op1Add =
            {
              ops := whirD13_R_ops, ip := 10, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat (i + 1)) :: initStack, altStack := [],
              controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } := by
          unfold stepOne stepActive unaryNumOp
          have hadd : Int.ofNat i + 1 = Int.ofNat (i + 1) := by change (i : Int) + 1 = ((i + 1 : Nat) : Int); omega
          simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                     decodeNum_okCfg_encode hcfg hfitI, hadd, encodeNumChecked_okCfg hcfg hfitI1]
        change (runLoop f5 (stepOne _ .op1Add)).error = none at hok
        rw [hs9] at hok
        -- Step 10: OP_DUP
        obtain ⟨f6, _, h6⟩ := runLoop_step_of_ok hok rfl (by decide : 10 < whirD13_R_ops.size)
        rw [h6] at hok; clear h6
        have hs10 : stepOne 
          {
            ops := whirD13_R_ops, ip := 10, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: initStack, altStack := [],
            controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opDup =
            {
              ops := whirD13_R_ops, ip := 11, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } := by
          unfold stepOne stepActive; simp [executionIsActive]
        change (runLoop f6 (stepOne _ .opDup)).error = none at hok
        rw [hs10] at hok
        -- Step 11: OP_5
        obtain ⟨f7, _, h7⟩ := runLoop_step_of_ok hok rfl (by decide : 11 < whirD13_R_ops.size)
        rw [h7] at hok; clear h7
        have hs11 : stepOne 
          {
            ops := whirD13_R_ops, ip := 11, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } (.opSmallInt 5) =
            {
              ops := whirD13_R_ops, ip := 12, codeSep := 0,
              stack := encodeScriptNum 5 :: encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } := by
          unfold stepOne stepActive; simp [executionIsActive]
        change (runLoop f7 (stepOne _ (.opSmallInt 5))).error = none at hok
        rw [hs11] at hok
        -- Step 12: OP_NUMEQUAL
        obtain ⟨f8, _, h8⟩ := runLoop_step_of_ok hok rfl (by decide : 12 < whirD13_R_ops.size)
        rw [h8] at hok; clear h8
        have hs12 : stepOne
            {
              ops := whirD13_R_ops, ip := 12, codeSep := 0,
              stack := encodeScriptNum 5 :: encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } .opNumEqual =
            {
              ops := whirD13_R_ops, ip := 13, codeSep := 0,
              stack := encodeBool (Int.ofNat (i + 1) == 5) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } := by
          unfold stepOne stepActive binaryCmpOp
          simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [decodeNum_okCfg_encode hcfg hfit5, decodeNum_okCfg_encode hcfg hfitI1]
        change (runLoop f8 (stepOne _ .opNumEqual)).error = none at hok
        rw [hs12] at hok
        -- Step 13: OP_UNTIL
        obtain ⟨f9, _, h9⟩ := runLoop_step_of_ok hok rfl (by decide : 13 < whirD13_R_ops.size)
        rw [h9] at hok; clear h9
        cases m with
        | zero =>
          have hi4 : i = 4 := by omega
          subst hi4
          have hs13 : stepOne
            {
              ops := whirD13_R_ops, ip := 13, codeSep := 0,
              stack := encodeBool ((5 : Int) == 5) :: encodeScriptNum 5 :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } .opUntil =
              {
                ops := whirD13_R_ops, ip := 14, codeSep := 0,
                stack := encodeScriptNum 5 :: initStack, altStack := [],
                controlStack := [], fnTable := [], tx := tx,
                inputIndex := inputIdx, cfg := cfg, error := none } := by
            unfold stepOne; simp [executionIsActive, encodeBool, toBool, toBoolBytes]
          have h41 : Int.ofNat (4 + 1) = 5 := rfl
          change (runLoop f9 (stepOne _ .opUntil)).error = none at hok
          rw [show (Int.ofNat (4 + 1) == 5) = ((5 : Int) == 5) from rfl, h41] at hok
          rw [hs13] at hok
          refine ⟨fun k hk1 hk2 => ?_, f9, hok⟩
          have hk4 : k = 4 := by omega
          subst hk4; exact hEqI
        | succ m' =>
          have hne5 : (Int.ofNat (i + 1) == 5) = false := by simp; omega
          have hs13 : stepOne
            {
              ops := whirD13_R_ops, ip := 13, codeSep := 0,
              stack := encodeBool (Int.ofNat (i + 1) == 5) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } .opUntil =
              {
                ops := whirD13_R_ops, ip := 5, codeSep := 0,
                stack := encodeScriptNum (Int.ofNat (i + 1)) :: initStack, altStack := [],
                controlStack := [.loop 4 false], fnTable := [], tx := tx,
                inputIndex := inputIdx, cfg := cfg, error := none } := by
            unfold stepOne; rw [hne5]; simp [executionIsActive, encodeBool, toBool, toBoolBytes]
          change (runLoop f9 (stepOne _ .opUntil)).error = none at hok
          rw [hs13] at hok
          obtain ⟨hTail, fEnd, hEnd⟩ := ih (i + 1) (by omega) f9 hok (by omega) (by omega) (by omega)
          refine ⟨fun k hk1 hk2 => ?_, fEnd, hEnd⟩
          by_cases hki : k = i
          · subst hki; exact hEqI
          · exact hTail k (by omega) hk2
      | some errU =>
        have hs6 : stepOne
            {
              ops := whirD13_R_ops, ip := 6, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } .opUtxoBytecode =
            fail
              {
                ops := whirD13_R_ops, ip := 6, codeSep := 0,
                stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
                altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
                inputIndex := inputIdx, cfg := cfg, error := none } errU := by
          unfold stepOne stepActive
          simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                     decodeNum_okCfg_encode hcfg hfitI, hnotNegI, htoNatI, hUtxo, pushChecked, hchkU]
        rw [hs6, runLoop_error f2 _ errU rfl] at hok
        simp [fail] at hok
  exact hcnt (5 - i) (by omega) (by omega) (by omega)

/-- **Shipped `R.hex` End-to-End Pinning & Code-Hash Authentication Theorem (`whirD13_R_e2e_pinning`):**
    Directly on the **exact 70-byte shipped `whirD13_R`** (and for ANY `cfg` satisfying `OkCfg cfg`,
    i.e., both **`VmConfig.bch2026`** and **`VmConfig.unbounded`**!):
    if `AcceptsTx tx cfg fuel` and Input 0's source output has `lockingBytecode = whirD13_R`, then:
    1. `tx.inputs.size = 5` and `tx.sourceOutputs.size = 5`;
    2. EVERY input `k ∈ {0, 1, 2, 3, 4}` is locked by the exact 70-byte `whirD13_R`;
    3. Input 1's unlocking bytecode starts with exact 3-byte `OP_PUSHDATA2` header `0x4d 0x95 0x26`
       followed by a 9,877-byte `codeBlob` whose SHA-256 equals `whirD13_codeHash`! -/
theorem whirD13_R_e2e_pinning (tx : Tx) (cfg : VmConfig) (hcfg : OkCfg cfg) (fuel : Nat)
    (h0pos : 0 < tx.inputs.size)
    (hLock0 : ∀ u, tx.sourceOutputs[0]? = some u → u.lockingBytecode = whirD13_R)
    (hAcc : AcceptsTx tx cfg fuel) :
    WhirD13CrossInputBinding tx whirD13_R whirD13_codeHash := by
  obtain ⟨hSameLen, hAllAcc⟩ := hAcc
  have hAcc0 := hAllAcc 0 h0pos
  unfold InputAccepts at hAcc0
  have h0in : 0 < tx.inputs.size := h0pos
  have h0src : 0 < tx.sourceOutputs.size := by omega
  have hgetIn0 : tx.inputs[0]? = some (tx.inputs[0]'h0in) := Array.getElem?_eq_getElem h0in
  have hgetSrc0 : tx.sourceOutputs[0]? = some (tx.sourceOutputs[0]'h0src) := Array.getElem?_eq_getElem h0src
  have hR0 : (tx.sourceOutputs[0]'h0src).lockingBytecode = whirD13_R := hLock0 _ hgetSrc0
  unfold evalInput at hAcc0
  simp only [hgetIn0, hgetSrc0, hR0] at hAcc0
  cases hdecU : decodeBytecode (tx.inputs[0]'h0in).unlockingBytecode with
  | none => simp [hdecU] at hAcc0
  | some unlockOps =>
    simp only [hdecU] at hAcc0
    by_cases hpush : cfg.requirePushOnlyUnlocking && !allPushOnly unlockOps
    · simp [hpush] at hAcc0
    · simp only [hpush, Bool.false_eq_true, ↓reduceIte] at hAcc0
      cases hu : evalOps unlockOps [] tx 0 cfg fuel with | mk _ _ _ sk _ _ _ _ _ _ err =>
      simp only [hu] at hAcc0
      cases err with
      | some e => simp at hAcc0
      | none =>
        simp only [whirD13_R_not_p2sh32, evalScript, whirD13_decode_R] at hAcc0
        cases hfin : evalOps whirD13_R_ops sk tx 0 cfg fuel with | mk _ _ _ fsk _ fctrl _ _ _ _ ferr =>
        simp only [hfin] at hAcc0
        have hok : (evalOps whirD13_R_ops sk tx 0 cfg fuel).error = none := by
          rw [hfin]
          cases ferr with
          | none => rfl
          | some _ => simp at hAcc0
        unfold evalOps at hok
        -- Step 0: OP_TXINPUTCOUNT
        obtain ⟨f1, _, h1⟩ := runLoop_step_of_ok hok rfl (by decide : 0 < whirD13_R_ops.size)
        rw [h1] at hok; clear h1
        have hfitIn : FitsNum (Int.ofNat tx.inputs.size) ∨ ¬ FitsNum (Int.ofNat tx.inputs.size) :=
          Classical.em _
        rcases hfitIn with hfitN | hnofitN
        · have hs0 : stepOne 
            {
              ops := whirD13_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
              controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              .opTxInputCount =
              {
                ops := whirD13_R_ops, ip := 1, codeSep := 0,
                stack := encodeScriptNum (Int.ofNat tx.inputs.size) :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive
            simp [executionIsActive, encodeNumChecked_okCfg hcfg hfitN]
          change (runLoop f1 (stepOne _ .opTxInputCount)).error = none at hok
          rw [hs0] at hok
          -- Step 1: OP_5
          obtain ⟨f2, _, h2⟩ := runLoop_step_of_ok hok rfl (by decide : 1 < whirD13_R_ops.size)
          rw [h2] at hok; clear h2
          have hs1 : stepOne 
            {
              ops := whirD13_R_ops, ip := 1, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat tx.inputs.size) :: sk, altStack := [],
              controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              (.opSmallInt 5) =
              {
                ops := whirD13_R_ops, ip := 2, codeSep := 0,
                stack := encodeScriptNum 5 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp [executionIsActive]
          change (runLoop f2 (stepOne _ (.opSmallInt 5))).error = none at hok
          rw [hs1] at hok
          -- Step 2: OP_NUMEQUALVERIFY -> forces tx.inputs.size = 5!
          obtain ⟨hEq5, f3, _, h3⟩ := numEqualVerify_extract hok rfl hcfg hfitN (fitsNum_small 5 (by decide))
            rfl (by decide : 2 < whirD13_R_ops.size) rfl rfl
          have hN5 : tx.inputs.size = 5 := by injection hEq5
          have hSrc5 : tx.sourceOutputs.size = 5 := by omega
          rw [h3] at hok; clear h3
          -- Step 3: OP_0
          obtain ⟨f4, _, h4⟩ := runLoop_step_of_ok hok rfl (by decide : 3 < whirD13_R_ops.size)
          rw [h4] at hok; clear h4
          have hs3 : stepOne 
            {
              ops := whirD13_R_ops, ip := 3, codeSep := 0, stack := sk, altStack := [],
              controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              (.push .op0 ByteArray.empty) =
              {
                ops := whirD13_R_ops, ip := 4, codeSep := 0, stack := encodeScriptNum 0 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive
            simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                       show cfg.requireMinimalEncoding = true from hcfg.1, encodeScriptNum, encodeScriptNumBytes]
            exact pushChecked_okCfg hcfg (by decide) sk
          change (runLoop f4 (stepOne _ (.push .op0 ByteArray.empty))).error = none at hok
          rw [hs3] at hok
          -- Step 4: OP_BEGIN
          obtain ⟨f5, _, h5s⟩ := runLoop_step_of_ok hok rfl (by decide : 4 < whirD13_R_ops.size)
          rw [h5s] at hok; clear h5s
          have hs4 : stepOne 
            {
              ops := whirD13_R_ops, ip := 4, codeSep := 0,
              stack := encodeScriptNum 0 :: sk, altStack := [],
              controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              .opBegin =
              {
                ops := whirD13_R_ops, ip := 5, codeSep := 0,
                stack := encodeScriptNum 0 :: sk, altStack := [],
                controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne; simp [executionIsActive]
          change (runLoop f5 (stepOne _ .opBegin)).error = none at hok
          rw [hs4] at hok
          -- Steps 5..13 (5 iterations): all 5 sourceOutputs have lockingBytecode = whirD13_R!
          obtain ⟨hAllPin, f14, hok14⟩ := whirD13_R_loop_extract tx 0 cfg hcfg sk 0 (by decide) hN5 hSrc5 f5 hok
          -- Step 14: OP_DROP
          obtain ⟨f15, _, h15⟩ := runLoop_step_of_ok hok14 rfl (by decide : 14 < whirD13_R_ops.size)
          rw [h15] at hok14; clear h15
          have hs14 : stepOne 
            {
              ops := whirD13_R_ops, ip := 14, codeSep := 0,
              stack := encodeScriptNum 5 :: sk, altStack := [], controlStack := [], fnTable := [],
              tx := tx, inputIndex := 0, cfg := cfg, error := none } .opDrop =
              {
                ops := whirD13_R_ops, ip := 15, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp [executionIsActive]
          change (runLoop f15 (stepOne _ .opDrop)).error = none at hok14
          rw [hs14] at hok14
          -- Step 15: OP_1
          obtain ⟨f16, _, h16⟩ := runLoop_step_of_ok hok14 rfl (by decide : 15 < whirD13_R_ops.size)
          rw [h16] at hok14; clear h16
          have hs15 : stepOne 
            {
              ops := whirD13_R_ops, ip := 15, codeSep := 0, stack := sk, altStack := [],
              controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              (.opSmallInt 1) =
              {
                ops := whirD13_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp [executionIsActive]
          change (runLoop f16 (stepOne _ (.opSmallInt 1))).error = none at hok14
          rw [hs15] at hok14
          -- Step 16: OP_INPUTBYTECODE (input 1)
          obtain ⟨f17, _, h17⟩ := runLoop_step_of_ok hok14 rfl (by decide : 16 < whirD13_R_ops.size)
          rw [h17] at hok14; clear h17
          let u1 := (tx.inputs[1]'(by omega)).unlockingBytecode
          have hIn1 : tx.inputs[1]? = some (tx.inputs[1]'(by omega)) := Array.getElem?_eq_getElem (by omega)
          change (runLoop f17 (stepOne _ .opInputBytecode)).error = none at hok14
          cases hchkU1 : checkItemLen cfg u1 with
          | some errU1 =>
            have hs16 : stepOne
                {
                  ops := whirD13_R_ops, ip := 16, codeSep := 0,
                  stack := encodeScriptNum 1 :: sk, altStack := [], controlStack := [], fnTable := [],
                  tx := tx, inputIndex := 0, cfg := cfg, error := none } .opInputBytecode =
                fail
                  {
                    ops := whirD13_R_ops, ip := 16, codeSep := 0,
                    stack := encodeScriptNum 1 :: sk, altStack := [], controlStack := [], fnTable := [],
                    tx := tx, inputIndex := 0, cfg := cfg, error := none } errU1 := by
              unfold stepOne stepActive
              simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hd1 : decodeNum cfg (encodeScriptNum 1) = .ok 1 := decodeNum_okCfg_encode hcfg (fitsNum_small 1 (by decide))
              rw [hd1]; simp [hIn1, pushChecked, u1, hchkU1]
            rw [hs16, runLoop_error f17 _ errU1 rfl] at hok14; simp [fail] at hok14
          | none =>
            have hs16 : stepOne
                {
                  ops := whirD13_R_ops, ip := 16, codeSep := 0,
                  stack := encodeScriptNum 1 :: sk, altStack := [], controlStack := [], fnTable := [],
                  tx := tx, inputIndex := 0, cfg := cfg, error := none } .opInputBytecode =
                {
                  ops := whirD13_R_ops, ip := 17, codeSep := 0, stack := u1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
              unfold stepOne stepActive
              simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hd1 : decodeNum cfg (encodeScriptNum 1) = .ok 1 := decodeNum_okCfg_encode hcfg (fitsNum_small 1 (by decide))
              rw [hd1]; simp [hIn1, pushChecked, u1, hchkU1]
            rw [hs16] at hok14
            -- Step 17: OP_3
            obtain ⟨f18, _, h18⟩ := runLoop_step_of_ok hok14 rfl (by decide : 17 < whirD13_R_ops.size)
            rw [h18] at hok14; clear h18
            have hs17 : stepOne 
              {
                ops := whirD13_R_ops, ip := 17, codeSep := 0, stack := u1 :: sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                (.opSmallInt 3) =
                {
                  ops := whirD13_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk,
                  altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
              unfold stepOne stepActive; simp [executionIsActive]
            change (runLoop f18 (stepOne _ (.opSmallInt 3))).error = none at hok14
            rw [hs17] at hok14
            -- Step 18: OP_SPLIT at 3
            obtain ⟨f19, _, h19⟩ := runLoop_step_of_ok hok14 rfl (by decide : 18 < whirD13_R_ops.size)
            rw [h19] at hok14; clear h19
            change (runLoop f19 (stepOne _ .opSplit)).error = none at hok14
            by_cases h3gt : 3 > u1.size
            · have hs18 : stepOne 
                {
                  ops := whirD13_R_ops, ip := 18, codeSep := 0,
                  stack := encodeScriptNum 3 :: u1 :: sk, altStack := [], controlStack := [], fnTable := [],
                  tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSplit =
                  fail 
                    {
                      ops := whirD13_R_ops, ip := 18, codeSep := 0,
                      stack := encodeScriptNum 3 :: u1 :: sk, altStack := [], controlStack := [], fnTable := [],
                      tx := tx, inputIndex := 0, cfg := cfg, error := none } .invalidSplitIndex := by
                unfold stepOne stepActive
                simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; have hd3 : decodeNum cfg (encodeScriptNum 3) = .ok 3 := decodeNum_okCfg_encode hcfg (fitsNum_small 3 (by decide)); rw [hd3]; simp [h3gt]
              rw [hs18, runLoop_error f19 _ .invalidSplitIndex rfl] at hok14; simp [fail] at hok14
            · have h3le : 3 ≤ u1.size := Nat.le_of_not_lt h3gt
              have hs18 : stepOne 
                {
                  ops := whirD13_R_ops, ip := 18, codeSep := 0,
                  stack := encodeScriptNum 3 :: u1 :: sk, altStack := [], controlStack := [], fnTable := [],
                  tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSplit =
                  {
                    ops := whirD13_R_ops, ip := 19, codeSep := 0,
                    stack := u1.extract 3 u1.size :: u1.extract 0 3 :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive
                simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; have hd3 : decodeNum cfg (encodeScriptNum 3) = .ok 3 := decodeNum_okCfg_encode hcfg (fitsNum_small 3 (by decide)); rw [hd3]; simp [h3gt]
              rw [hs18] at hok14
              -- Step 19: OP_SWAP
              obtain ⟨f20, _, h20⟩ := runLoop_step_of_ok hok14 rfl (by decide : 19 < whirD13_R_ops.size)
              rw [h20] at hok14; clear h20
              have hs19 : stepOne 
                {
                  ops := whirD13_R_ops, ip := 19, codeSep := 0,
                  stack := u1.extract 3 u1.size :: u1.extract 0 3 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSwap =
                  {
                    ops := whirD13_R_ops, ip := 20, codeSep := 0,
                    stack := u1.extract 0 3 :: u1.extract 3 u1.size :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive; simp [executionIsActive]
              change (runLoop f20 (stepOne _ .opSwap)).error = none at hok14
              rw [hs19] at hok14
              -- Step 20: PUSH #[0x4d, 0x95, 0x26]
              obtain ⟨f21, _, h21⟩ := runLoop_step_of_ok hok14 rfl (by decide : 20 < whirD13_R_ops.size)
              rw [h21] at hok14; clear h21
              have hs20 : stepOne 
                {
                  ops := whirD13_R_ops, ip := 20, codeSep := 0,
                  stack := u1.extract 0 3 :: u1.extract 3 u1.size :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                  (.push (.direct 3) (ByteArray.mk #[0x4d, 0x95, 0x26])) =
                  {
                    ops := whirD13_R_ops, ip := 21, codeSep := 0,
                    stack := ByteArray.mk #[0x4d, 0x95, 0x26] :: u1.extract 0 3 :: u1.extract 3 u1.size :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive
                simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                           show cfg.requireMinimalEncoding = true from hcfg.1]
                exact pushChecked_okCfg hcfg (by decide) _
              change (runLoop f21 (stepOne _ (.push (.direct 3) (ByteArray.mk #[0x4d, 0x95, 0x26])))).error = none at hok14
              rw [hs20] at hok14
              -- Step 21: OP_EQUALVERIFY -> forces u1.extract 0 3 = #[0x4d, 0x95, 0x26]!
              obtain ⟨hHdrEq, f22, _, h22⟩ := equalVerify_extract hok14 rfl rfl (by decide : 21 < whirD13_R_ops.size) rfl rfl
              rw [h22] at hok14; clear h22
              -- Step 22: PUSH #[0x95, 0x26] (= encodeScriptNum 9877)
              obtain ⟨f23, _, h23⟩ := runLoop_step_of_ok hok14 rfl (by decide : 22 < whirD13_R_ops.size)
              rw [h23] at hok14; clear h23
              have h9877 : ByteArray.mk #[0x95, 0x26] = encodeScriptNum 9877 := (encodeScriptNum_of_pos_bytes 9877 [0x95, 0x26] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
              have hs22 : stepOne 
                {
                  ops := whirD13_R_ops, ip := 22, codeSep := 0,
                  stack := u1.extract 3 u1.size :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                  (.push (.direct 2) (ByteArray.mk #[0x95, 0x26])) =
                  {
                    ops := whirD13_R_ops, ip := 23, codeSep := 0,
                    stack := encodeScriptNum 9877 :: u1.extract 3 u1.size :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive
                simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                           show cfg.requireMinimalEncoding = true from hcfg.1, h9877]
                exact pushChecked_okCfg hcfg (encodeScriptNum_size_of_fits (fitsNum_small 9877 (by decide))) _
              change (runLoop f23 (stepOne _ (.push (.direct 2) (ByteArray.mk #[0x95, 0x26])))).error = none at hok14
              rw [hs22] at hok14
              -- Step 23: OP_SPLIT at 9877
              obtain ⟨f24, _, h24⟩ := runLoop_step_of_ok hok14 rfl (by decide : 23 < whirD13_R_ops.size)
              rw [h24] at hok14; clear h24
              change (runLoop f24 (stepOne _ .opSplit)).error = none at hok14
              let rem := u1.extract 3 u1.size
              have hremSz : rem.size = u1.size - 3 := by
                rw [ba_size_extract u1 3 u1.size h3le]; omega
              by_cases h9gt : 9877 > rem.size
              · have hs23 : stepOne 
                  {
                    ops := whirD13_R_ops, ip := 23, codeSep := 0,
                    stack := encodeScriptNum 9877 :: rem :: sk, altStack := [], controlStack := [], fnTable := [],
                    tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSplit =
                    fail 
                      {
                        ops := whirD13_R_ops, ip := 23, codeSep := 0,
                        stack := encodeScriptNum 9877 :: rem :: sk, altStack := [], controlStack := [], fnTable := [],
                        tx := tx, inputIndex := 0, cfg := cfg, error := none } .invalidSplitIndex := by
                  unfold stepOne stepActive
                  simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; have hd9 : decodeNum cfg (encodeScriptNum 9877) = .ok 9877 := decodeNum_okCfg_encode hcfg (fitsNum_small 9877 (by decide)); rw [hd9]; simp [h9gt]
                rw [hs23, runLoop_error f24 _ .invalidSplitIndex rfl] at hok14; simp [fail] at hok14
              · have h9le : 9877 ≤ rem.size := Nat.le_of_not_lt h9gt
                have hs23 : stepOne 
                  {
                    ops := whirD13_R_ops, ip := 23, codeSep := 0,
                    stack := encodeScriptNum 9877 :: rem :: sk, altStack := [], controlStack := [], fnTable := [],
                    tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSplit =
                    {
                      ops := whirD13_R_ops, ip := 24, codeSep := 0,
                      stack := rem.extract 9877 rem.size :: rem.extract 0 9877 :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive
                  simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; have hd9 : decodeNum cfg (encodeScriptNum 9877) = .ok 9877 := decodeNum_okCfg_encode hcfg (fitsNum_small 9877 (by decide)); rw [hd9]; simp [h9gt]
                rw [hs23] at hok14
                -- Step 24: OP_DROP
                obtain ⟨f25, _, h25⟩ := runLoop_step_of_ok hok14 rfl (by decide : 24 < whirD13_R_ops.size)
                rw [h25] at hok14; clear h25
                have hs24 : stepOne 
                  {
                    ops := whirD13_R_ops, ip := 24, codeSep := 0,
                    stack := rem.extract 9877 rem.size :: rem.extract 0 9877 :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opDrop =
                    {
                      ops := whirD13_R_ops, ip := 25, codeSep := 0,
                      stack := rem.extract 0 9877 :: sk, altStack := [], controlStack := [], fnTable := [],
                      tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive; simp [executionIsActive]
                change (runLoop f25 (stepOne _ .opDrop)).error = none at hok14
                rw [hs24] at hok14
                -- Step 25: OP_DUP
                obtain ⟨f26, _, h26⟩ := runLoop_step_of_ok hok14 rfl (by decide : 25 < whirD13_R_ops.size)
                rw [h26] at hok14; clear h26
                have hs25 : stepOne 
                  {
                    ops := whirD13_R_ops, ip := 25, codeSep := 0,
                    stack := rem.extract 0 9877 :: sk, altStack := [], controlStack := [], fnTable := [],
                    tx := tx, inputIndex := 0, cfg := cfg, error := none } .opDup =
                    {
                      ops := whirD13_R_ops, ip := 26, codeSep := 0,
                      stack := rem.extract 0 9877 :: rem.extract 0 9877 :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive; simp [executionIsActive]
                change (runLoop f26 (stepOne _ .opDup)).error = none at hok14
                rw [hs25] at hok14
                -- Step 26: OP_SHA256
                obtain ⟨f27, _, h27⟩ := runLoop_step_of_ok hok14 rfl (by decide : 26 < whirD13_R_ops.size)
                rw [h27] at hok14; clear h27
                have hs26 : stepOne 
                  {
                    ops := whirD13_R_ops, ip := 26, codeSep := 0,
                    stack := rem.extract 0 9877 :: rem.extract 0 9877 :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSha256 =
                    {
                      ops := whirD13_R_ops, ip := 27, codeSep := 0,
                      stack := Sha256.sha256 (rem.extract 0 9877) :: rem.extract 0 9877 :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive; simp [executionIsActive]
                change (runLoop f27 (stepOne _ .opSha256)).error = none at hok14
                rw [hs26] at hok14
                -- Step 27: PUSH whirD13_codeHash
                obtain ⟨f28, _, h28⟩ := runLoop_step_of_ok hok14 rfl (by decide : 27 < whirD13_R_ops.size)
                rw [h28] at hok14; clear h28
                have hs27 : stepOne 
                  {
                    ops := whirD13_R_ops, ip := 27, codeSep := 0,
                    stack := Sha256.sha256 (rem.extract 0 9877) :: rem.extract 0 9877 :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                    (.push (.direct 32) whirD13_codeHash) =
                    {
                      ops := whirD13_R_ops, ip := 28, codeSep := 0,
                      stack := whirD13_codeHash :: Sha256.sha256 (rem.extract 0 9877) :: rem.extract 0 9877 :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive
                  simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                             show cfg.requireMinimalEncoding = true from hcfg.1]
                  exact pushChecked_okCfg hcfg (by decide) _
                change (runLoop f28 (stepOne _ (.push (.direct 32) whirD13_codeHash))).error = none at hok14
                rw [hs27] at hok14
                -- Step 28: OP_EQUALVERIFY -> forces Sha256.sha256 codeBlob = whirD13_codeHash!
                obtain ⟨hHashEq, _, _, _⟩ := equalVerify_extract hok14 rfl rfl (by decide : 28 < whirD13_R_ops.size) rfl rfl
                have hBlobEq : rem.extract 0 9877 = u1.extract 3 (3 + 9877) := by
                  simpa [rem] using ba_extract_extract u1 3 u1.size 0 9877 h3le (by omega)
                rw [hBlobEq] at hHashEq
                exact ⟨hN5, hSrc5, fun k hk => hAllPin k (Nat.zero_le k) hk,
                  u1, u1.extract (3 + 9877) u1.size, u1.extract 3 (3 + 9877),
                  rfl, by omega, hHdrEq, rfl, rfl, hHashEq⟩
        · -- `¬ FitsNum tx.inputs.size`: cannot pass `encodeNumChecked` because `tx.inputs.size` ≥ 256^9999 > maxVmNumberLength
          exfalso

          -- Even if cfg.maxVmNumberLength > 9999 (unbounded), OP_NUMEQUALVERIFY still fails because tx.inputs.size ≠ 5!
          have hbig : tx.inputs.size ≥ 256 ^ 10 := by
            apply Classical.byContradiction; intro hlt; apply hnofitN
            exact fitsNum_small tx.inputs.size (by omega)
          have hStep0 : stepOne 
            {
              ops := whirD13_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
              controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opTxInputCount =
              {
                ops := whirD13_R_ops, ip := 1, codeSep := 0,
                stack := encodeScriptNum (Int.ofNat tx.inputs.size) :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          change (runLoop f1 (stepOne _ .opTxInputCount)).error = none at hok
          rw [hStep0] at hok
          obtain ⟨f2, _, h2⟩ := runLoop_step_of_ok hok rfl (by decide : 1 < whirD13_R_ops.size)
          rw [h2] at hok; clear h2
          have hs1 : stepOne 
            {
              ops := whirD13_R_ops, ip := 1, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat tx.inputs.size) :: sk, altStack := [],
              controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              (.opSmallInt 5) =
              {
                ops := whirD13_R_ops, ip := 2, codeSep := 0,
                stack := encodeScriptNum 5 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp [executionIsActive]
          change (runLoop f2 (stepOne _ (.opSmallInt 5))).error = none at hok
          rw [hs1] at hok
          obtain ⟨f3, _, h3⟩ := runLoop_step_of_ok hok rfl (by decide : 2 < whirD13_R_ops.size)
          rw [h3] at hok; clear h3
          have hne5 : (Int.ofNat tx.inputs.size == 5) = false := by simp; omega
          have hd5 : decodeNum cfg (encodeScriptNum 5) = .ok 5 := decodeNum_okCfg_encode hcfg (fitsNum_small 5 (by decide))
          cases hdec : decodeNum cfg (encodeScriptNum (Int.ofNat tx.inputs.size)) with
          | error e =>
            have hs2 : stepOne 
              {
                ops := whirD13_R_ops, ip := 2, codeSep := 0,
                stack := encodeScriptNum 5 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                .opNumEqualVerify =
                fail 
                  {
                    ops := whirD13_R_ops, ip := 2, codeSep := 0,
                    stack := encodeScriptNum 5 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } e := by
              unfold stepOne stepActive
              simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdec]
            change (runLoop f3 (stepOne _ .opNumEqualVerify)).error = none at hok
            rw [hs2, runLoop_error f3 _ e rfl] at hok
            simp [fail] at hok
          | ok av =>
            have hav : av = Int.ofNat tx.inputs.size := by
              unfold decodeNum at hdec
              split at hdec
              · cases hdec
              · split at hdec
                · cases hdec
                · rw [decode_encode_id] at hdec
                  exact (Except.ok.inj hdec).symm
            subst hav
            have hs2 : stepOne 
              {
                ops := whirD13_R_ops, ip := 2, codeSep := 0,
                stack := encodeScriptNum 5 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                .opNumEqualVerify =
                fail 
                  {
                    ops := whirD13_R_ops, ip := 2, codeSep := 0,
                    stack := encodeScriptNum 5 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .failedVerify := by
              unfold stepOne stepActive
              simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdec, hd5, hne5]
            change (runLoop f3 (stepOne _ .opNumEqualVerify)).error = none at hok
            rw [hs2, runLoop_error f3 _ .failedVerify rfl] at hok
            simp [fail] at hok

/-- Helper: executing a single `(pushBody, pushId, .opDefine)` triple at offset `ip` in `ops`. -/
private theorem define_triple_spec (st : VmState) (pk1 pk2 : PushKind) (bodyBytes idBytes : ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip + 2 < st.ops.size)
    (hop0 : st.ops[st.ip]'(by omega) = .push pk1 bodyBytes)
    (hop1 : st.ops[st.ip + 1]'(by omega) = .push pk2 idBytes)
    (hop2 : st.ops[st.ip + 2]'hip = .opDefine)
    (hmin1 : isMinimalPush pk1 bodyBytes = true) (hmin2 : isMinimalPush pk2 idBytes = true)
    (hszB : bodyBytes.size ≤ 10000) (hszI : idBytes.size ≤ 7)
    (hfresh : fnLookup st.fnTable idBytes = none) :
    RunsTo 3 st { st with fnTable := (idBytes, bodyBytes) :: st.fnTable, ip := st.ip + 3 } := by
  have h1 := step1_push st pk1 bodyBytes he hcfg hact (by omega) hop0 hmin1 hszB
  have h2 := step1_push { st with stack := bodyBytes :: st.stack, ip := st.ip + 1 }
    pk2 idBytes he hcfg hact (by dsimp; omega) (by simpa using hop1) hmin2 (by change idBytes.size ≤ 10000; omega)
  have h3 := define_spec { st with stack := idBytes :: bodyBytes :: st.stack, ip := st.ip + 2 }
    idBytes bodyBytes st.stack he hact (by dsimp; omega) (by simpa using hop2) rfl
    (Nat.le_trans hszI hcfg.2.2.2) hfresh
  have h123 := runsTo_trans (runsTo_trans h1 h2) h3
  simpa [Nat.add_assoc] using h123

/-- Predicate checking that `ops[ip .. ip + 3*len)` matches a sequence of `OP_DEFINE` triples
    for `pairs` with each body `≤ 10000` B and each id `≤ 7` B. -/
private def checkDefTripleOps (o0 o1 o2 : Opcode) (idBytes bodyBytes : ByteArray) : Bool :=
  match o0, o1, o2 with
  | .push pk1 b, .push pk2 id, .opDefine =>
    (b == bodyBytes) && (id == idBytes) && isMinimalPush pk1 b && isMinimalPush pk2 id && decide (b.size ≤ 10000) && decide (id.size ≤ 7)
  | .push pk1 b, .opSmallInt n, .opDefine =>
    (b == bodyBytes) && decide (1 ≤ n ∧ n ≤ 16) && (ByteArray.mk #[UInt8.ofNat n] == idBytes) && isMinimalPush pk1 b && decide (b.size ≤ 10000) && decide (idBytes.size ≤ 7)
  | _, _, _ => false

private def checkDefTriple (ops : Array Opcode) (ip : Nat) (idBytes bodyBytes : ByteArray) : Bool :=
  match ops[ip]?, ops[ip + 1]?, ops[ip + 2]? with
  | some o0, some o1, some o2 => checkDefTripleOps o0 o1 o2 idBytes bodyBytes
  | _, _, _ => false

private def checkDefPairs (ops : Array Opcode) (ip : Nat) : List (ByteArray × ByteArray) → Bool
  | [] => true
  | (idB, bodyB) :: rest => checkDefTriple ops ip idB bodyB && checkDefPairs ops (ip + 3) rest

private def idsDistinct : List ByteArray → Bool
  | [] => true
  | k :: ks => !(ks.any (fun x => x == k)) && idsDistinct ks

private theorem fnLookup_none_of_not_mem {tbl : List (ByteArray × ByteArray)} {k : ByteArray}
    (h : ∀ p ∈ tbl, p.1 ≠ k) : fnLookup tbl k = none := by
  induction tbl with
  | nil => rfl
  | cons hd tl ih =>
    simp only [fnLookup]
    have hne : (hd.1 == k) = false := beq_false_of_ne (h hd (List.mem_cons_self ..))
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

private theorem runsTo_installDefPairs (ops : Array Opcode) (pairs : List (ByteArray × ByteArray))
    (ip : Nat) (st : VmState)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = ops) (hipEq : st.ip = ip)
    (hchk : checkDefPairs ops ip pairs = true)
    (hdist : idsDistinct (pairs.map Prod.fst) = true)
    (hdisj : ∀ id ∈ pairs.map Prod.fst, fnLookup st.fnTable id = none) :
    RunsTo (3 * pairs.length) st
      { st with fnTable := pairs.reverse ++ st.fnTable, ip := ip + 3 * pairs.length } := by
  induction pairs generalizing ip st with
  | nil =>
    subst hipEq; simpa using runsTo_refl st
  | cons hd tl ih =>
    rcases hd with ⟨idB, bodyB⟩
    simp only [checkDefPairs, Bool.and_eq_true] at hchk
    obtain ⟨htriple, hrestChk⟩ := hchk
    simp only [List.map_cons, idsDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    obtain ⟨hnotInTl, htlDist⟩ := hdist
    have hfreshId : fnLookup st.fnTable idB = none := hdisj idB (List.mem_cons_self ..)
    -- Extract the 3 opcodes from htriple
    have hstep3 : RunsTo 3 st { st with fnTable := (idB, bodyB) :: st.fnTable, ip := ip + 3 } := by
      unfold checkDefTriple checkDefTripleOps at htriple
      cases h0 : ops[ip]? with
      | none => simp [h0] at htriple
      | some o0 =>
        cases h1 : ops[ip + 1]? with
        | none => simp [h0, h1] at htriple
        | some o1 =>
          cases h2 : ops[ip + 2]? with
          | none => simp [h0, h1, h2] at htriple
          | some o2 =>
            simp only [h0, h1, h2] at htriple
            have hlt2 : ip + 2 < ops.size := by
              apply Classical.byContradiction; intro hge
              have : ops[ip + 2]? = none := Array.getElem?_eq_none (by omega)
              rw [this] at h2; cases h2
            have hop0 : st.ops[st.ip]'(by rw [hops, hipEq]; omega) = o0 := by
              subst hops; subst hipEq; exact (Option.some.inj (by rw [← h0]; exact Array.getElem?_eq_getElem (by omega))).symm
            have hop1 : st.ops[st.ip + 1]'(by rw [hops, hipEq]; omega) = o1 := by
              subst hops; subst hipEq; exact (Option.some.inj (by rw [← h1]; exact Array.getElem?_eq_getElem (by omega))).symm
            have hop2 : st.ops[st.ip + 2]'(by rw [hops, hipEq]; omega) = o2 := by
              subst hops; subst hipEq; exact (Option.some.inj (by rw [← h2]; exact Array.getElem?_eq_getElem hlt2)).symm
            cases o0 with
            | push pk1 b =>
              cases o1 with
              | push pk2 id =>
                cases o2 with
                | opDefine =>
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htriple
                  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hmin1⟩, hmin2⟩, hbSz⟩, hiSz⟩ := htriple
                  have hr := define_triple_spec st pk1 pk2 b id he hcfg hact (by rw [hops, hipEq]; omega) hop0 hop1 hop2 hmin1 hmin2 hbSz hiSz hfreshId
                  simpa [hipEq] using hr
                | _ => simp at htriple
              | opSmallInt n =>
                cases o2 with
                | opDefine =>
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htriple
                  obtain ⟨⟨⟨⟨⟨rfl, hn1, hn16⟩, hidEq⟩, hmin1⟩, hbSz⟩, hiSz⟩ := htriple
                  have h1s := step1_push st pk1 b he hcfg hact (by rw [hops, hipEq]; omega) hop0 hmin1 hbSz
                  have h2s := step1_smallInt { st with stack := b :: st.stack, ip := st.ip + 1 } n
                    he hact (by dsimp; rw [hops, hipEq]; omega) (by simpa using hop1)
                  have hencN : encodeScriptNum (Int.ofNat n) = ByteArray.mk #[UInt8.ofNat n] := by
                    have h16 : ∀ k : Nat, 1 ≤ k → k ≤ 16 → encodeScriptNum (Int.ofNat k) = ByteArray.mk #[UInt8.ofNat k] := by
                      intro k hk1 hk2
                      have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
                                    k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 := by omega
                      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact encodeScriptNum_of_pos_bytes 1 [1] _ (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact encodeScriptNum_of_pos_bytes 2 [2] _ (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact encodeScriptNum_of_pos_bytes 3 [3] _ (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact encodeScriptNum_of_pos_bytes 4 [4] _ (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact encodeScriptNum_of_pos_bytes 5 [5] _ (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact encodeScriptNum_of_pos_bytes 6 [6] _ (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact encodeScriptNum_of_pos_bytes 7 [7] _ (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact encodeScriptNum_of_pos_bytes 8 [8] _ (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact encodeScriptNum_of_pos_bytes 9 [9] _ (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact encodeScriptNum_of_pos_bytes 10 [10] _ (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact encodeScriptNum_of_pos_bytes 11 [11] _ (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact encodeScriptNum_of_pos_bytes 12 [12] _ (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact encodeScriptNum_of_pos_bytes 13 [13] _ (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact encodeScriptNum_of_pos_bytes 14 [14] _ (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact encodeScriptNum_of_pos_bytes 15 [15] _ (by decide) (by decide) (by decide) (by decide) (by decide)
                      · exact encodeScriptNum_of_pos_bytes 16 [16] _ (by decide) (by decide) (by decide) (by decide) (by decide)
                    exact h16 n hn1 hn16
                  rw [hencN, hidEq] at h2s
                  have h3s := define_spec { st with stack := idB :: b :: st.stack, ip := st.ip + 2 }
                    idB b st.stack he hact (by dsimp; rw [hops, hipEq]; omega) (by simpa using hop2) rfl
                    (Nat.le_trans hiSz hcfg.2.2.2) hfreshId
                  have h123 := runsTo_trans (runsTo_trans h1s h2s) h3s
                  simpa [hipEq, Nat.add_assoc] using h123
                | _ => simp at htriple
              | _ => simp at htriple
            | _ => simp at htriple
    have hdisjTl : ∀ id ∈ tl.map Prod.fst, fnLookup ((idB, bodyB) :: st.fnTable) id = none := by
      intro id hid
      have hne : idB ≠ id := by
        intro heq; subst heq
        have hany : (tl.map Prod.fst).any (fun x => x == idB) = true :=
          List.any_eq_true.mpr ⟨idB, hid, beq_self_eq_true _⟩
        rw [hany] at hnotInTl; cases hnotInTl
      rw [fnLookup_cons_ne (beq_false_of_ne hne)]
      exact hdisj id (List.mem_cons_of_mem _ hid)
    have hrec := ih (ip + 3) { st with fnTable := (idB, bodyB) :: st.fnTable, ip := ip + 3 }
      he hcfg hact hops rfl hrestChk htlDist hdisjTl
    have hcomb := runsTo_trans hstep3 hrec
    have hrev : tl.reverse ++ (idB, bodyB) :: st.fnTable = ((idB, bodyB) :: tl).reverse ++ st.fnTable := by
      simp [List.reverse_cons, List.append_assoc]
    have hlen : 3 + 3 * tl.length = 3 * (tl.length + 1) := by omega
    have hip' : ip + 3 + 3 * tl.length = ip + 3 * (tl.length + 1) := by omega
    rw [List.length_cons, ← hlen, ← Nat.add_assoc, ← hrev]; exact hcomb

/-- Pure kernel verification that all 90 `OP_DEFINE` triples in `whirD13_blob1_ops[0..270)` match
    `whirD13_defPairs` (every body `≤ 10,000` B, every id `≤ 7` B, all 90 IDs distinct and ≠ `-1`)! -/
private def blob1Keys : List ByteArray := whirD13_defPairs.map Prod.fst

set_option maxRecDepth 20000 in
private theorem blob1_ids_distinct : idsDistinct blob1Keys = true := by decide
private theorem blob1_no_neg1 : blob1Keys.any (fun k => k == ByteArray.mk #[0x81]) = false := by decide

/-- Helper: check `checkDefTriple` on `whirD13_blob1_ops` for each of the 90 triples via `decide` on
    a pure key/opcode-tag check (`whirD13_blob1_ops` is built directly from `fnBody_<i>` terms!). -/
private def checkDefPairsList : List Opcode → List (ByteArray × ByteArray) → Bool
  | _, [] => true
  | o0 :: o1 :: o2 :: rest, (idB, bodyB) :: ps =>
    checkDefTripleOps o0 o1 o2 idB bodyB && checkDefPairsList rest ps
  | _, _ :: _ => false

private theorem checkDefPairs_of_list (ops : Array Opcode) :
    ∀ (ip : Nat) (ps : List (ByteArray × ByteArray)),
      checkDefPairsList (ops.toList.drop ip) ps = true →
      checkDefPairs ops ip ps = true
  | _, [], _ => rfl
  | ip, (idB, bodyB) :: ps, h => by
    cases hd : ops.toList.drop ip with
    | nil => rw [hd] at h; cases h
    | cons o0 r0 =>
      cases r0 with
      | nil => rw [hd] at h; cases h
      | cons o1 r1 =>
        cases r1 with
        | nil => rw [hd] at h; cases h
        | cons o2 r2 =>
          rw [hd] at h
          simp only [checkDefPairsList, Bool.and_eq_true] at h
          have hlen : ip + 2 < ops.size := by
            have hdl := congrArg List.length hd
            simp [List.length_drop] at hdl; omega
          have hget : ∀ k, (hk : ip + k < ops.size) →
              (ops.toList.drop ip)[k]'(by simp [List.length_drop]; omega) = ops[ip + k]'hk := by
            intro k hk; simp [List.getElem_drop]
          have ho0 : ops[ip]? = some o0 := by
            rw [Array.getElem?_eq_getElem (by omega)]; congr 1
            have := hget 0 (by omega); simp only [Nat.add_zero] at this; rw [← this]; simp [hd]
          have ho1 : ops[ip + 1]? = some o1 := by
            rw [Array.getElem?_eq_getElem (by omega)]; congr 1
            have := hget 1 (by omega); rw [← this]; simp [hd]
          have ho2 : ops[ip + 2]? = some o2 := by
            rw [Array.getElem?_eq_getElem hlen]; congr 1
            have := hget 2 hlen; rw [← this]; simp [hd]
          have hdrop3 : ops.toList.drop (ip + 3) = r2 := by
            rw [← List.drop_drop, hd]; rfl
          unfold checkDefPairs
          rw [Bool.and_eq_true]
          refine ⟨?_, checkDefPairs_of_list ops (ip + 3) ps (by rw [hdrop3]; exact h.2)⟩
          unfold checkDefTriple
          rw [ho0, ho1, ho2]
          exact h.1

set_option maxRecDepth 40000 in
private theorem blob1_checkDefPairs : checkDefPairs whirD13_blob1_ops 0 whirD13_defPairs = true := by
  apply checkDefPairs_of_list
  unfold whirD13_blob1_ops whirD13_defPairs
  simp only [List.toList_toArray, List.drop_zero, checkDefPairsList, checkDefTripleOps,
             beq_self_eq_true, Bool.true_and, Bool.and_true]
  decide

/-- **Shipped `blob1.hex` 90-Function Table Installation Theorem (`whirD13_blob1_install_table`):**
    Executing the first 270 opcodes of exact shipped `whirD13_blob1_ops` installs the exact
    90-function table `whirD13_fnTable` onto ANY disjoint initial function table `initTbl`
    (in particular `[]` OR `[(#[0x81], whirD13_blob1)]` after `R.hex`), in 270 steps,
    leaving `stack` and `altStack` completely untouched! -/
theorem whirD13_blob1_install_table (st : VmState)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = whirD13_blob1_ops) (hip : st.ip = 0)
    (hdisj : ∀ id ∈ whirD13_defPairs.map Prod.fst, fnLookup st.fnTable id = none) :
    RunsTo 270 st { st with fnTable := whirD13_fnTable ++ st.fnTable, ip := 270 } := by
  have hlen : whirD13_defPairs.length = 90 := rfl
  have h := runsTo_installDefPairs whirD13_blob1_ops whirD13_defPairs 0 st he hcfg hact hops hip
    blob1_checkDefPairs blob1_ids_distinct hdisj
  simpa [hlen, whirD13_fnTable] using h

/-- Exact role body lookup in `whirD13_fnTable` for the 3 dispatched entrypoints (`60, 61, 62`). -/
theorem fnLookup_role_head : fnLookup whirD13_fnTable (encodeScriptNum 60) = some fnBody_60 := by
  rw [show encodeScriptNum 60 = ByteArray.mk #[0x3c] from encodeScriptNum_of_pos_bytes 60 [0x3c] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

theorem fnLookup_role_code : fnLookup whirD13_fnTable (encodeScriptNum 61) = some fnBody_61 := by
  rw [show encodeScriptNum 61 = ByteArray.mk #[0x3d] from encodeScriptNum_of_pos_bytes 61 [0x3d] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

theorem fnLookup_role_t0 : fnLookup whirD13_fnTable (encodeScriptNum 62) = some fnBody_62 := by
  rw [show encodeScriptNum 62 = ByteArray.mk #[0x3e] from encodeScriptNum_of_pos_bytes 62 [0x3e] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

/-- Expected role body for `inputIndex` (`0 ↦ ROLE_HEAD`, `1 ↦ ROLE_CODE`, `2..4 ↦ ROLE_T0`). -/
def expectedRoleBody (inputIdx : Nat) : ByteArray :=
  match inputIdx with
  | 0 => fnBody_60
  | 1 => fnBody_61
  | _ => fnBody_62

set_option maxRecDepth 20000 in
private theorem whirD13_blob1_ops_size : whirD13_blob1_ops.size = 276 := rfl
set_option maxRecDepth 20000 in
private theorem blob1_op_270 : whirD13_blob1_ops[270]'(by rw [whirD13_blob1_ops_size]; decide) = .opInputIndex := rfl
set_option maxRecDepth 20000 in
private theorem blob1_op_271 : whirD13_blob1_ops[271]'(by rw [whirD13_blob1_ops_size]; decide) = .opSmallInt 2 := rfl
set_option maxRecDepth 20000 in
private theorem blob1_op_272 : whirD13_blob1_ops[272]'(by rw [whirD13_blob1_ops_size]; decide) = .opMin := rfl
set_option maxRecDepth 20000 in
private theorem blob1_op_273 : whirD13_blob1_ops[273]'(by rw [whirD13_blob1_ops_size]; decide) = .push (.direct 1) (ByteArray.mk #[0x3c]) := rfl
set_option maxRecDepth 20000 in
private theorem blob1_op_274 : whirD13_blob1_ops[274]'(by rw [whirD13_blob1_ops_size]; decide) = .opAdd := rfl
set_option maxRecDepth 20000 in
private theorem blob1_op_275 : whirD13_blob1_ops[275]'(by rw [whirD13_blob1_ops_size]; decide) = .opInvoke := rfl

/-- **Shipped `blob1.hex` Role Dispatch Theorem (`whirD13_blob1_dispatch`):**
    At `ip = 270` of exact `whirD13_blob1_ops` with `HasWhirD13Table st.fnTable` and any
    `inputIndex < 5`, the 6-opcode dispatch tail (`OP_INPUTINDEX OP_2 OP_MIN 60 OP_ADD OP_INVOKE`)
    evaluates `min(inputIndex, 2) + 60` and enters `expectedRoleBody st.inputIndex`
    (`0 ↦ fnBody_60`, `1 ↦ fnBody_61`, `2, 3, 4 ↦ fnBody_62`)! -/
theorem whirD13_blob1_dispatch (st : VmState) (roleOps : Array Opcode)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = whirD13_blob1_ops) (hip : st.ip = 270)
    (htbl : HasWhirD13Table st.fnTable) (hidx : st.inputIndex < 5)
    (hdec : decodeBytecode (expectedRoleBody st.inputIndex) = some roleOps) :
    RunsTo 6 st
      { st with
        ops := roleOps, ip := 0,
        controlStack := .callFrame whirD13_blob1_ops 276 st.codeSep :: st.controlStack } := by
  cases st with | mk ops ip cs stk alt ctrl fn tx idx cfg err =>
  dsimp only at he hcfg hact hops hip htbl hidx hdec ⊢
  subst hops; subst hip; subst he
  have hfitIdx : FitsNum (Int.ofNat idx) := fitsNum_small idx (by omega)
  have hfit2 : FitsNum 2 := fitsNum_small 2 (by decide)
  have hminEq : min (Int.ofNat idx) 2 = Int.ofNat (min idx 2) := by
    have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 := by omega
    rcases hc with h | h | h | h | h <;> rw [h] <;> decide
  have hminLe2 : min idx 2 ≤ 2 := Nat.min_le_right _ _
  have hfitM : FitsNum (min (Int.ofNat idx) 2) := by
    rw [hminEq]; exact fitsNum_small _ (by omega)
  have hfit60 : FitsNum 60 := fitsNum_small 60 (by decide)
  have hfitId : FitsNum (min (Int.ofNat idx) 2 + 60) := by
    have hadd60 : Int.ofNat (min idx 2) + 60 = Int.ofNat (min idx 2 + 60) := rfl
    rw [hminEq, hadd60]
    exact fitsNum_small _ (by omega)
  let s0 : VmState := {
    ops := whirD13_blob1_ops, ip := 270, codeSep := cs, stack := stk,
    altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_inputIndex s0 rfl hact (by dsimp [s0]; rw [whirD13_blob1_ops_size]; decide) blob1_op_270
  have h1 := step1_smallInt { s0 with stack := encodeScriptNum (Int.ofNat idx) :: stk, ip := 271 } 2
    rfl hact (by dsimp [s0]; rw [whirD13_blob1_ops_size]; decide) blob1_op_271
  have h2 := step1_min { s0 with stack := encodeScriptNum 2 :: encodeScriptNum (Int.ofNat idx) :: stk, ip := 272 }
    (Int.ofNat idx) 2 stk rfl hcfg hact (by dsimp [s0]; rw [whirD13_blob1_ops_size]; decide)
    blob1_op_272 hfitIdx hfit2 rfl
  rw [show (if Int.ofNat idx < 2 then Int.ofNat idx else 2) = min (Int.ofNat idx) 2 from by
    have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 := by omega
    rcases hc with h | h | h | h | h <;> rw [h] <;> decide] at h2
  have h60bytes : ByteArray.mk #[0x3c] = encodeScriptNum 60 := (encodeScriptNum_of_pos_bytes 60 [0x3c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have h3 := step1_push { s0 with stack := encodeScriptNum (min (Int.ofNat idx) 2) :: stk, ip := 273 }
    (.direct 1) (ByteArray.mk #[0x3c]) rfl hcfg hact (by dsimp [s0]; rw [whirD13_blob1_ops_size]; decide)
    blob1_op_273 (by decide) (by decide)
  rw [h60bytes] at h3
  have h4 := step1_add { s0 with stack := encodeScriptNum 60 :: encodeScriptNum (min (Int.ofNat idx) 2) :: stk, ip := 274 }
    (min (Int.ofNat idx) 2) 60 stk rfl hcfg hact (by dsimp [s0]; rw [whirD13_blob1_ops_size]; decide)
    blob1_op_274 hfitM hfit60 hfitId rfl
  have hlook : fnLookup fn (encodeScriptNum (min (Int.ofNat idx) 2 + 60)) =
      some (expectedRoleBody idx) := by
    have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 := by omega
    rcases hcases with h | h | h | h | h <;> rw [h]
    · exact fnLookup_of_hasTable htbl fnLookup_role_head
    · exact fnLookup_of_hasTable htbl fnLookup_role_code
    · exact fnLookup_of_hasTable htbl fnLookup_role_t0
    · exact fnLookup_of_hasTable htbl fnLookup_role_t0
    · exact fnLookup_of_hasTable htbl fnLookup_role_t0
  have h5 : RunsTo 1
      { s0 with stack := encodeScriptNum (min (Int.ofNat idx) 2 + 60) :: stk, ip := 275 }
      { s0 with
        ops := roleOps, ip := 0,
        controlStack := .callFrame whirD13_blob1_ops 276 cs :: ctrl } := by
    apply runsTo_step_eq _ _ .opInvoke rfl (by dsimp [s0]; rw [whirD13_blob1_ops_size]; decide) blob1_op_275
    unfold stepOne stepActive
    simp only [s0, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlook, hdec]
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5

/-- Helper: forward execution of the 5-iteration covenant-pinning loop in `whirD13_R_ops` (`ip = 5..13`). -/
private theorem whirD13_R_loop_forward (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray) (h5 : tx.sourceOutputs.size = 5)
    (hAllR : ∀ k : Nat, (hk : k < 5) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirD13_R) :
    RunsTo 45
      {
        ops := whirD13_R_ops, ip := 5, codeSep := 0,
        stack := encodeScriptNum 0 :: sk, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none }
      {
        ops := whirD13_R_ops, ip := 14, codeSep := 0,
        stack := encodeScriptNum 5 :: sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none } := by
  have hiter : ∀ i : Nat, (hi : i < 5) →
      RunsTo 9
        {
          ops := whirD13_R_ops, ip := 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none }
        {
          ops := whirD13_R_ops, ip := if i + 1 = 5 then 14 else 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
          controlStack := if i + 1 = 5 then [] else [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } := by
    intro i hi
    have hfitI := fitsNum_small i (by omega)
    have hfitI1 := fitsNum_small (i + 1) (by omega)
    have hfit5 := fitsNum_small 5 (by decide)
    have h0 := step1_dup 
      {
        ops := whirD13_R_ops, ip := 5, codeSep := 0,
        stack := encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none }
      (encodeScriptNum (Int.ofNat i)) sk rfl rfl (by dsimp; decide) rfl rfl
    have h1 : RunsTo 1 
      {
        ops := whirD13_R_ops, ip := 6, codeSep := 0,
        stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: sk,
        altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none }
        {
          ops := whirD13_R_ops, ip := 7, codeSep := 0,
          stack := whirD13_R :: encodeScriptNum (Int.ofNat i) :: sk,
          altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } := by
      apply runsTo_step_eq _ _ .opUtxoBytecode rfl (by dsimp; decide) rfl
      unfold stepOne stepActive
      have hU : tx.sourceOutputs[i]? = some (tx.sourceOutputs[i]'(by omega)) := Array.getElem?_eq_getElem (by omega)
      have hnotNeg : ¬ (Int.ofNat i < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
      have htoNat : (Int.ofNat i).toNat = i := rfl
      simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 decodeNum_okCfg_encode hcfg hfitI, hnotNeg, htoNat, hU, hAllR i hi]
      exact pushChecked_okCfg hcfg (by change whirD13_R.size ≤ 10000; rw [whirD13_R_size]; decide) _
    have h2 : RunsTo 1 
      {
        ops := whirD13_R_ops, ip := 7, codeSep := 0,
        stack := whirD13_R :: encodeScriptNum (Int.ofNat i) :: sk,
        altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none }
        {
          ops := whirD13_R_ops, ip := 8, codeSep := 0,
          stack := whirD13_R :: whirD13_R :: encodeScriptNum (Int.ofNat i) :: sk,
          altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } := by
      apply runsTo_step_eq _ _ .opActiveBytecode rfl (by dsimp; decide) rfl
      unfold stepOne stepActive
      have hsub : whirD13_R_ops.extract 0 whirD13_R_ops.size = whirD13_R_ops :=
        Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
      simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsub, whirD13_encode_R]
      exact pushChecked_okCfg hcfg (by change whirD13_R.size ≤ 10000; rw [whirD13_R_size]; decide) _
    have h3 := step1_equalVerify 
      {
        ops := whirD13_R_ops, ip := 8, codeSep := 0,
        stack := whirD13_R :: whirD13_R :: encodeScriptNum (Int.ofNat i) :: sk,
        altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none }
      whirD13_R whirD13_R (encodeScriptNum (Int.ofNat i) :: sk) rfl rfl (by dsimp; decide) rfl rfl rfl
    have h4 := step1_1add 
      {
        ops := whirD13_R_ops, ip := 9, codeSep := 0,
        stack := encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none }
      (Int.ofNat i) sk rfl hcfg rfl (by dsimp; decide) rfl hfitI (by exact hfitI1) rfl
    have h5s := step1_dup 
      {
        ops := whirD13_R_ops, ip := 10, codeSep := 0,
        stack := encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none }
      (encodeScriptNum (Int.ofNat (i + 1))) sk rfl rfl (by dsimp; decide) rfl rfl
    have h6 := step1_smallInt 
      {
        ops := whirD13_R_ops, ip := 11, codeSep := 0,
        stack := encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: sk,
        altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none } 5 rfl rfl (by dsimp; decide) rfl
    have h7 := step1_numEqual 
      {
        ops := whirD13_R_ops, ip := 12, codeSep := 0,
        stack := encodeScriptNum 5 :: encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: sk,
        altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none }
      (Int.ofNat (i + 1)) 5 (encodeScriptNum (Int.ofNat (i + 1)) :: sk)
      rfl hcfg rfl (by dsimp; decide) rfl hfitI1 hfit5 rfl
    have h8 : RunsTo 1 
      {
        ops := whirD13_R_ops, ip := 13, codeSep := 0,
        stack := encodeBool (Int.ofNat (i + 1) == 5) :: encodeScriptNum (Int.ofNat (i + 1)) :: sk,
        altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none }
        {
          ops := whirD13_R_ops, ip := if i + 1 = 5 then 14 else 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
          controlStack := if i + 1 = 5 then [] else [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } := by
      apply runsTo_step_eq _ _ .opUntil rfl (by dsimp; decide) rfl
      unfold stepOne
      by_cases h5eq : i + 1 = 5
      · simp [h5eq, executionIsActive, encodeBool, toBool, toBoolBytes]
      · have hne : (Int.ofNat (i + 1) == 5) = false := by simp; omega
        rw [hne]
        simp [h5eq, executionIsActive, encodeBool, toBool, toBoolBytes]
    exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5s) h6) h7) h8
  have r0 := hiter 0 (by decide)
  have r1 := hiter 1 (by decide)
  have r2 := hiter 2 (by decide)
  have r3 := hiter 3 (by decide)
  have r4 := hiter 4 (by decide)
  simp only [show (0 + 1 = 5) ↔ False by decide, show (1 + 1 = 5) ↔ False by decide,
             show (2 + 1 = 5) ↔ False by decide, show (3 + 1 = 5) ↔ False by decide,
             show (4 + 1 = 5) ↔ True by decide, ↓reduceIte] at r0 r1 r2 r3 r4
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans r0 r1) r2) r3) r4

/-- **Shipped `R.hex` + `blob1.hex` End-to-End Dispatch Theorem (`whirD13_R_e2e_dispatch`):**
    On ANY 5-input `whir-m1-d13` transaction `tx` where all 5 inputs are locked by exact `whirD13_R`
    and Input 1 carries `0x4d9526 || whirD13_blob1 || tail` (with `size ≤ 10,000` B), executing
    exact `whirD13_R_ops` on Input `k ∈ {0, 1, 2, 3, 4}` (under BOTH `VmConfig.bch2026` AND
    `VmConfig.unbounded`!) passes all covenant checks, authenticates `whirD13_blob1` via
    `whirD13_sha256_blob1`, installs all 90 `OP_DEFINE`s of `whirD13_fnTable`, and enters the
    exact dispatched role (`0 ↦ fnBody_60 / ROLE_HEAD`, `1 ↦ fnBody_61 / ROLE_CODE`,
    `2..4 ↦ fnBody_62 / ROLE_T0`) in exactly `344` steps! -/
private theorem whirD13_R_e2e_dispatch_aux (blob : ByteArray)
    (hblobSz : blob.size = 9877) (hsha : Sha256.sha256 blob = whirD13_codeHash)
    (hdecBlob : decodeBytecode blob = some whirD13_blob1_ops)
    (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray) (tail : ByteArray) (roleOps : Array Opcode)
    (h5in : tx.inputs.size = 5) (h5src : tx.sourceOutputs.size = 5) (hidx : inputIdx < 5)
    (hAllR : ∀ k : Nat, (hk : k < 5) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirD13_R)
    (hIn1 : (tx.inputs[1]'(by omega)).unlockingBytecode = ByteArray.mk #[0x4d, 0x95, 0x26] ++ blob ++ tail)
    (hIn1Sz : (tx.inputs[1]'(by omega)).unlockingBytecode.size ≤ 10000)
    (hdecRole : decodeBytecode (expectedRoleBody inputIdx) = some roleOps) :
    RunsTo 345
      {
        ops := whirD13_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      {
        ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [
        .callFrame whirD13_blob1_ops 276 0,
        .callFrame whirD13_R_ops 33 0
        ],
        fnTable := whirD13_fnTable ++ [(ByteArray.mk #[0x81], blob)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
  let st0 : VmState := {
    ops := whirD13_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
    controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
  have hfit5 := fitsNum_small 5 (by decide)
  have h0 : RunsTo 1 st0 { st0 with stack := encodeScriptNum 5 :: sk, ip := 1 } := by
    apply runsTo_step_eq _ _ .opTxInputCount rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive; simp only [st0, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h5in]; rfl
  have h1 := step1_smallInt { st0 with stack := encodeScriptNum 5 :: sk, ip := 1 } 5 rfl rfl (by dsimp [st0]; decide) rfl
  have h2 := step1_numEqualVerify { st0 with stack := encodeScriptNum 5 :: encodeScriptNum 5 :: sk, ip := 2 }
    5 5 sk rfl hcfg rfl (by dsimp [st0]; decide) rfl hfit5 hfit5 rfl rfl
  have h3 := step1_push { st0 with ip := 3 } .op0 ByteArray.empty rfl hcfg rfl (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h4 := runsTo_begin { st0 with stack := ByteArray.empty :: sk, ip := 4 } rfl rfl (by dsimp [st0]; decide) rfl
  have hLoop := whirD13_R_loop_forward tx inputIdx cfg hcfg sk h5src hAllR
  have h14 := step1_drop { st0 with stack := encodeScriptNum 5 :: sk, ip := 14 } (encodeScriptNum 5) sk rfl rfl (by dsimp [st0]; decide) rfl rfl
  have h15 := step1_smallInt { st0 with ip := 15 } 1 rfl rfl (by dsimp [st0]; decide) rfl
  have h16 := step1_inputBytecode { st0 with stack := encodeScriptNum 1 :: sk, ip := 16 } 1 (tx.inputs[1]'(by omega)) sk
    rfl hcfg rfl (by dsimp [st0]; decide) rfl (fitsNum_small 1 (by decide)) rfl (Array.getElem?_eq_getElem (by dsimp [st0]; omega)) hIn1Sz
  let u1 := ByteArray.mk #[0x4d, 0x95, 0x26] ++ blob ++ tail
  have h16' : RunsTo 1 { st0 with stack := encodeScriptNum 1 :: sk, ip := 16 } { st0 with stack := u1 :: sk, ip := 17 } := by
    have hEq : (tx.inputs[1]'(by omega)).unlockingBytecode = u1 := hIn1
    rw [hEq] at h16; exact h16
  have h17 := step1_smallInt { st0 with stack := u1 :: sk, ip := 17 } 3 rfl rfl (by dsimp [st0]; decide) rfl
  have hu1_ge3 : 3 ≤ u1.size := by
    change 3 ≤ u1.data.size; simp [u1, ba_data_append, Array.size_append]
  have h18 := step1_split { st0 with stack := encodeScriptNum 3 :: u1 :: sk, ip := 18 } 3 u1 sk
    rfl hcfg rfl (by dsimp [st0]; decide) rfl (fitsNum_small 3 (by decide)) rfl hu1_ge3
  have hex3_0 : u1.extract 0 3 = ByteArray.mk #[0x4d, 0x95, 0x26] := by
    apply ba_ext
    rw [ba_data_extract _ 0 3 (by decide)]
    apply Array.toList_inj.mp
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, u1, ba_data_append, Array.toList_append]
    rw [List.append_assoc, List.take_append_of_le_length (by decide)]; rfl
  have hex3_1 : u1.extract 3 u1.size = blob ++ tail := by
    apply ba_ext
    rw [ba_data_extract _ 3 u1.size hu1_ge3]
    apply Array.toList_inj.mp
    have hu1Sz : u1.size = 3 + blob.data.size + tail.data.size := by
      change u1.data.size = _; simp only [u1, ba_data_append, Array.size_append]; rfl
    rw [hu1Sz]
    simp only [Array.toList_extract, List.extract_eq_take_drop, u1, ba_data_append, Array.toList_append]
    rw [List.append_assoc, List.drop_append_of_le_length (by decide)]
    have hd3 : List.drop 3 ([77, 149, 38] : List UInt8) = [] := rfl
    change List.take (3 + blob.data.size + tail.data.size - 3)
      (List.drop 3 ([77, 149, 38] : List UInt8) ++ (blob.data.toList ++ tail.data.toList)) = _
    rw [hd3, List.nil_append]
    apply List.take_of_length_le
    rw [List.length_append, Array.length_toList, Array.length_toList]; omega
  rw [hex3_0, hex3_1] at h18
  have h19 := step1_swap { st0 with stack := (blob ++ tail) :: ByteArray.mk #[0x4d, 0x95, 0x26] :: sk, ip := 19 }
    (blob ++ tail) (ByteArray.mk #[0x4d, 0x95, 0x26]) sk rfl rfl (by dsimp [st0]; decide) rfl rfl
  have h20 := step1_push { st0 with stack := ByteArray.mk #[0x4d, 0x95, 0x26] :: (blob ++ tail) :: sk, ip := 20 }
    (.direct 3) (ByteArray.mk #[0x4d, 0x95, 0x26]) rfl hcfg rfl (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h21 := step1_equalVerify { st0 with stack := ByteArray.mk #[0x4d, 0x95, 0x26] :: ByteArray.mk #[0x4d, 0x95, 0x26] :: (blob ++ tail) :: sk, ip := 21 }
    (ByteArray.mk #[0x4d, 0x95, 0x26]) (ByteArray.mk #[0x4d, 0x95, 0x26]) ((blob ++ tail) :: sk) rfl rfl (by dsimp [st0]; decide) rfl rfl rfl
  have h9877b : ByteArray.mk #[0x95, 0x26] = encodeScriptNum (Int.ofNat 9877) :=
    (encodeScriptNum_of_pos_bytes 9877 [0x95, 0x26] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have h22 := step1_push { st0 with stack := (blob ++ tail) :: sk, ip := 22 }
    (.direct 2) (ByteArray.mk #[0x95, 0x26]) rfl hcfg rfl (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [h9877b] at h22
  have hrem_ge : 9877 ≤ (blob ++ tail).size := by
    change 9877 ≤ (blob ++ tail).data.size
    rw [ba_data_append, Array.size_append]
    have hb : blob.data.size = 9877 := hblobSz
    omega
  have h23 := step1_split { st0 with stack := encodeScriptNum (Int.ofNat 9877) :: (blob ++ tail) :: sk, ip := 23 }
    9877 (blob ++ tail) sk rfl hcfg rfl (by dsimp [st0]; decide) rfl (fitsNum_small 9877 (by decide)) rfl hrem_ge
  have hexBlob : (blob ++ tail).extract 0 9877 = blob := by
    apply ba_ext
    rw [ba_data_extract _ 0 9877 (by decide)]
    apply Array.toList_inj.mp
    have hb : blob.data.toList.length = 9877 := hblobSz
    simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append, List.drop_zero, Nat.sub_zero]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [hexBlob] at h23
  have h24 := step1_drop { st0 with stack := (blob ++ tail).extract 9877 (blob ++ tail).size :: blob :: sk, ip := 24 }
    _ (blob :: sk) rfl rfl (by dsimp [st0]; decide) rfl rfl
  have h25 := step1_dup { st0 with stack := blob :: sk, ip := 25 } blob sk rfl rfl (by dsimp [st0]; decide) rfl rfl
  have h26 := step1_sha256 { st0 with stack := blob :: blob :: sk, ip := 26 } blob (blob :: sk) rfl rfl (by dsimp [st0]; decide) rfl rfl
  rw [hsha] at h26
  have h27 := step1_push { st0 with stack := whirD13_codeHash :: blob :: sk, ip := 27 }
    (.direct 32) whirD13_codeHash rfl hcfg rfl (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h28 := step1_equalVerify { st0 with stack := whirD13_codeHash :: whirD13_codeHash :: blob :: sk, ip := 28 }
    whirD13_codeHash whirD13_codeHash (blob :: sk) rfl rfl (by dsimp [st0]; decide) rfl rfl rfl
  have h29 := step1_op1Negate { st0 with stack := blob :: sk, ip := 29 } rfl rfl (by dsimp [st0]; decide) rfl
  have h30 := define_spec { st0 with stack := ByteArray.mk #[0x81] :: blob :: sk, ip := 30 }
    (ByteArray.mk #[0x81]) blob sk rfl rfl (by dsimp [st0]; decide) rfl rfl (Nat.le_trans (by decide) hcfg.2.2.2) rfl
  have h31 := step1_op1Negate { st0 with fnTable := [(ByteArray.mk #[0x81], blob)], ip := 31 } rfl rfl (by dsimp [st0]; decide) rfl
  have h32 : RunsTo 1
      { st0 with stack := ByteArray.mk #[0x81] :: sk, fnTable := [(ByteArray.mk #[0x81], blob)], ip := 32 }
      { st0 with
        ops := whirD13_blob1_ops, ip := 0,
        controlStack := [.callFrame whirD13_R_ops 33 0],
        fnTable := [(ByteArray.mk #[0x81], blob)] } := by
    apply runsTo_step_eq _ _ .opInvoke rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive
    have hlk : fnLookup [(ByteArray.mk #[0x81], blob)] (ByteArray.mk #[0x81]) = some blob := rfl
    simp only [st0, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlk, hdecBlob]
  have hdisjNeg1 : ∀ id ∈ whirD13_defPairs.map Prod.fst,
      fnLookup [(ByteArray.mk #[0x81], blob)] id = none := by
    intro id hid
    have hne : (ByteArray.mk #[0x81] == id) = false := by
      apply Classical.byContradiction; intro h
      have htrue : (id == ByteArray.mk #[0x81]) = true := by
        have heq : ByteArray.mk #[0x81] = id := eq_of_beq (by cases hb : (ByteArray.mk #[0x81] == id) <;> simp_all)
        rw [heq]; exact beq_self_eq_true _
      have hany : blob1Keys.any (fun k => k == ByteArray.mk #[0x81]) = true :=
        List.any_eq_true.mpr ⟨id, hid, htrue⟩
      rw [blob1_no_neg1] at hany; cases hany
    simp [fnLookup, hne]
  have hInstall := whirD13_blob1_install_table
    { st0 with
      ops := whirD13_blob1_ops, ip := 0,
      controlStack := [.callFrame whirD13_R_ops 33 0],
      fnTable := [(ByteArray.mk #[0x81], blob)] }
    rfl hcfg rfl rfl rfl hdisjNeg1
  have hDispatch := whirD13_blob1_dispatch
    { st0 with
      ops := whirD13_blob1_ops, ip := 270,
      controlStack := [.callFrame whirD13_R_ops 33 0],
      fnTable := whirD13_fnTable ++ [(ByteArray.mk #[0x81], blob)] }
    roleOps rfl hcfg rfl rfl rfl ⟨[(ByteArray.mk #[0x81], blob)], rfl⟩ hidx hdecRole
  have hPre : RunsTo 5 st0 { st0 with stack := encodeScriptNum 0 :: sk, controlStack := [.loop 4 false], ip := 5 } :=
    runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4
  have hA := runsTo_trans hPre hLoop
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h14 h15) h16') h17) h18) h19) h20
  have hC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h21 h22) h23) h24) h25) h26) h27) h28
  have hD := runsTo_trans (runsTo_trans (runsTo_trans h29 h30) h31) h32
  have hE := runsTo_trans hInstall hDispatch
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hA hB) hC) hD) hE

theorem whirD13_R_e2e_dispatch (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray) (tail : ByteArray) (roleOps : Array Opcode)
    (h5in : tx.inputs.size = 5) (h5src : tx.sourceOutputs.size = 5) (hidx : inputIdx < 5)
    (hAllR : ∀ k : Nat, (hk : k < 5) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirD13_R)
    (hIn1 : (tx.inputs[1]'(by omega)).unlockingBytecode = ByteArray.mk #[0x4d, 0x95, 0x26] ++ whirD13_blob1 ++ tail)
    (hIn1Sz : (tx.inputs[1]'(by omega)).unlockingBytecode.size ≤ 10000)
    (hdecRole : decodeBytecode (expectedRoleBody inputIdx) = some roleOps) :
    RunsTo 345
      {
        ops := whirD13_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      {
        ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [
        .callFrame whirD13_blob1_ops 276 0,
        .callFrame whirD13_R_ops 33 0
        ],
        fnTable := whirD13_fnTable ++ [(ByteArray.mk #[0x81], whirD13_blob1)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } :=
  whirD13_R_e2e_dispatch_aux whirD13_blob1 whirD13_blob1_size whirD13_sha256_blob1 whirD13_decode_blob1
    tx inputIdx cfg hcfg sk tail roleOps h5in h5src hidx hAllR hIn1 hIn1Sz hdecRole

/-! ## Section 2: Function Table Lookups & Decoded ASTs for Shipped `whirD13_blob1` Functions -/

/-- Convenience macro-free helper: prove `fnLookup whirD13_fnTable id = some body` cleanly. -/
theorem fnLookup_17 : fnLookup whirD13_fnTable (ByteArray.mk #[0x11]) = some fnBody_17 := by
  rfl
theorem fnLookup_15 : fnLookup whirD13_fnTable (ByteArray.mk #[0x0f]) = some fnBody_15 := by
  rfl
theorem fnLookup_32 : fnLookup whirD13_fnTable (ByteArray.mk #[0x20]) = some fnBody_32 := by
  rfl
theorem fnLookup_23 : fnLookup whirD13_fnTable (ByteArray.mk #[0x17]) = some fnBody_23 := by
  rfl
theorem fnLookup_25 : fnLookup whirD13_fnTable (ByteArray.mk #[0x19]) = some fnBody_25 := by
  rfl
theorem fnLookup_44 : fnLookup whirD13_fnTable (ByteArray.mk #[0x2c]) = some fnBody_44 := by
  rfl
theorem fnLookup_68 : fnLookup whirD13_fnTable (ByteArray.mk #[0x44]) = some fnBody_68 := by
  rfl
theorem fnLookup_63 : fnLookup whirD13_fnTable (ByteArray.mk #[0x3f]) = some fnBody_63 := by
  rfl
theorem fnLookup_66 : fnLookup whirD13_fnTable (ByteArray.mk #[0x42]) = some fnBody_66 := by
  rfl
theorem fnLookup_24 : fnLookup whirD13_fnTable (ByteArray.mk #[0x18]) = some fnBody_24 := by
  rfl
theorem fnLookup_71 : fnLookup whirD13_fnTable (ByteArray.mk #[0x47]) = some fnBody_71 := by
  rfl
theorem fnLookup_6 : fnLookup whirD13_fnTable (ByteArray.mk #[0x06]) = some fnBody_6 := by
  rfl
theorem fnLookup_11 : fnLookup whirD13_fnTable (ByteArray.mk #[0x0b]) = some fnBody_11 := by
  rfl
theorem fnLookup_1 : fnLookup whirD13_fnTable (ByteArray.mk #[0x01]) = some fnBody_1 := by
  rfl
theorem fnLookup_7 : fnLookup whirD13_fnTable (ByteArray.mk #[0x07]) = some fnBody_7 := by
  rfl
theorem fnLookup_3 : fnLookup whirD13_fnTable (ByteArray.mk #[0x03]) = some fnBody_3 := by
  rfl
theorem fnLookup_4 : fnLookup whirD13_fnTable (ByteArray.mk #[0x04]) = some fnBody_4 := by
  rfl
theorem fnLookup_8 : fnLookup whirD13_fnTable (ByteArray.mk #[0x08]) = some fnBody_8 := by
  rfl
theorem fnLookup_35 : fnLookup whirD13_fnTable (ByteArray.mk #[0x23]) = some fnBody_35 := by
  rfl
theorem fnLookup_40 : fnLookup whirD13_fnTable (ByteArray.mk #[0x28]) = some fnBody_40 := by
  rfl
theorem fnLookup_2 : fnLookup whirD13_fnTable (ByteArray.mk #[0x02]) = some fnBody_2 := by
  rfl
theorem fnLookup_5 : fnLookup whirD13_fnTable (ByteArray.mk #[0x05]) = some fnBody_5 := by
  rfl
theorem fnLookup_29 : fnLookup whirD13_fnTable (ByteArray.mk #[0x1d]) = some fnBody_29 := by
  rfl
theorem fnLookup_16 : fnLookup whirD13_fnTable (ByteArray.mk #[0x10]) = some fnBody_16 := by
  rfl
theorem fnLookup_28 : fnLookup whirD13_fnTable (ByteArray.mk #[0x1c]) = some fnBody_28 := by
  rfl
theorem fnLookup_0 : fnLookup whirD13_fnTable ByteArray.empty = some fnBody_0 := by
  rfl
theorem fnLookup_22 : fnLookup whirD13_fnTable (ByteArray.mk #[0x16]) = some fnBody_22 := by
  rfl
theorem fnLookup_82 : fnLookup whirD13_fnTable (ByteArray.mk #[0x52]) = some fnBody_82 := by
  rfl
theorem fnLookup_18 : fnLookup whirD13_fnTable (ByteArray.mk #[0x12]) = some fnBody_18 := by
  rfl
theorem fnLookup_14 : fnLookup whirD13_fnTable (ByteArray.mk #[0x0e]) = some fnBody_14 := by
  rfl
theorem fnLookup_75 : fnLookup whirD13_fnTable (ByteArray.mk #[0x4b]) = some fnBody_75 := by
  rfl
theorem fnLookup_26 : fnLookup whirD13_fnTable (ByteArray.mk #[0x1a]) = some fnBody_26 := by
  rfl
theorem fnLookup_19 : fnLookup whirD13_fnTable (ByteArray.mk #[0x13]) = some fnBody_19 := by
  rfl
theorem fnLookup_30 : fnLookup whirD13_fnTable (ByteArray.mk #[0x1e]) = some fnBody_30 := by
  rfl
theorem fnLookup_33 : fnLookup whirD13_fnTable (ByteArray.mk #[0x21]) = some fnBody_33 := by
  rfl
theorem fnLookup_69 : fnLookup whirD13_fnTable (ByteArray.mk #[0x45]) = some fnBody_69 := by
  rfl
theorem fnLookup_45 : fnLookup whirD13_fnTable (ByteArray.mk #[0x2d]) = some fnBody_45 := by
  rfl
theorem fnLookup_81 : fnLookup whirD13_fnTable (ByteArray.mk #[0x51]) = some fnBody_81 := by
  rfl
theorem fnLookup_46 : fnLookup whirD13_fnTable (ByteArray.mk #[0x2e]) = some fnBody_46 := by
  rfl
theorem fnLookup_27 : fnLookup whirD13_fnTable (ByteArray.mk #[0x1b]) = some fnBody_27 := by
  rfl
theorem fnLookup_73 : fnLookup whirD13_fnTable (ByteArray.mk #[0x49]) = some fnBody_73 := by
  rfl
theorem fnLookup_9 : fnLookup whirD13_fnTable (ByteArray.mk #[0x09]) = some fnBody_9 := by
  rfl
theorem fnLookup_70 : fnLookup whirD13_fnTable (ByteArray.mk #[0x46]) = some fnBody_70 := by
  rfl

/-! ## Section 3: Tier 1 & Tier 2 Certified `OP_DEFINE` Functions from Exact `whirD13_blob1` -/

/-- Exact decoded AST of `fnBody_17` (`P_CONST`, 10 B). -/
def fnOps_17 : Array Opcode := #[.push (.direct 9) pGoldilocksBytes]
theorem decode_fnBody_17 : decodeBytecode fnBody_17 = some fnOps_17 := by
  rw [show fnBody_17 = encodeBytecode fnOps_17 by decide]
  exact decodeBytecode_encodeBytecode fnOps_17 (by unfold fnOps_17; rw [List.all_toArray]; decide)

/-- **Certified `fnBody_17` (`P_CONST`, 10 B):** pushes `encodeScriptNum P`. -/
theorem cert_fn17_P_CONST :
    FnSpec fnOps_17 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 1 ∧ sout = encodeScriptNum P :: sin ∧ altOut = alt ∧ fnOut = fn) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, hsout, halt, hfn⟩ cs ctrl hact
  subst hcost; subst hsout; subst halt; subst hfn
  have h := step1_push
    {
      ops := fnOps_17, ip := 0, codeSep := cs, stack := sin, altStack := altOut,
      controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp; decide) rfl (by decide) (by decide)
  simpa [encodeScriptNum_pGoldilocks, fnOps_17] using h

/-- Exact decoded AST of `fnBody_15` (`P_PK`, 44 B). -/
def fnOps_15 : Array Opcode := #[.push (.direct 43) pPackedBytes]
theorem decode_fnBody_15 : decodeBytecode fnBody_15 = some fnOps_15 := by
  rw [show fnBody_15 = encodeBytecode fnOps_15 by decide]
  exact decodeBytecode_encodeBytecode fnOps_15 (by unfold fnOps_15; rw [List.all_toArray]; decide)

/-- **Certified `fnBody_15` (`P_PK`, 44 B):** pushes `encodeScriptNum P_PACKED`. -/
theorem cert_fn15_P_PK :
    FnSpec fnOps_15 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 1 ∧ sout = encodeScriptNum P_PACKED :: sin ∧ altOut = alt ∧ fnOut = fn) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, hsout, halt, hfn⟩ cs ctrl hact
  subst hcost; subst hsout; subst halt; subst hfn
  have h := step1_push
    {
      ops := fnOps_15, ip := 0, codeSep := cs, stack := sin, altStack := altOut,
      controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    (.direct 43) pPackedBytes rfl hcfg hact (by dsimp; decide) rfl (by decide) (by decide)
  simpa [encodeScriptNum_pPacked, fnOps_15] using h

/-- Exact decoded AST of `fnBody_32` (`DUP3_TOP`, 6 B). -/
def fnOps_32 : Array Opcode := #[.opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick]
theorem decode_fnBody_32 : decodeBytecode fnBody_32 = some fnOps_32 := by
  rw [show fnBody_32 = encodeBytecode fnOps_32 by decide]
  exact decodeBytecode_encodeBytecode fnOps_32 (by unfold fnOps_32; rw [List.all_toArray]; decide)

/-- **Certified `fnBody_32` (`DUP3_TOP`, 6 B):** duplicates the top 3 stack items (`EF3` triple). -/
theorem cert_fn32_DUP3_TOP :
    FnSpec fnOps_32 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 6 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ c2 c1 c0 rest, sin = c2 :: c1 :: c0 :: rest ∧
        sout = c2 :: c1 :: c0 :: c2 :: c1 :: c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, c2, c1, c0, rest, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let s0 : VmState := {
    ops := fnOps_32, ip := 0, codeSep := cs, stack := c2 :: c1 :: c0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hf2 := fitsNum_small 2 (by decide)
  have h0 := step1_smallInt s0 2 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := step1_pick { s0 with stack := encodeScriptNum 2 :: c2 :: c1 :: c0 :: rest, ip := 1 }
    2 c0 (c2 :: c1 :: c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hf2 rfl rfl
  have h2 := step1_smallInt { s0 with stack := c0 :: c2 :: c1 :: c0 :: rest, ip := 2 } 2 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := step1_pick { s0 with stack := encodeScriptNum 2 :: c0 :: c2 :: c1 :: c0 :: rest, ip := 3 }
    2 c1 (c0 :: c2 :: c1 :: c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hf2 rfl rfl
  have h4 := step1_smallInt { s0 with stack := c1 :: c0 :: c2 :: c1 :: c0 :: rest, ip := 4 } 2 rfl hact (by dsimp [s0]; decide) rfl
  have h5 := step1_pick { s0 with stack := encodeScriptNum 2 :: c1 :: c0 :: c2 :: c1 :: c0 :: rest, ip := 5 }
    2 c2 (c1 :: c0 :: c2 :: c1 :: c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hf2 rfl rfl
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5

/-- Exact decoded AST of `fnBody_23` (`SLICE_24`, 6 B). -/
def fnOps_23 : Array Opcode := #[.opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop]
theorem decode_fnBody_23 : decodeBytecode fnBody_23 = some fnOps_23 := by
  rw [show fnBody_23 = encodeBytecode fnOps_23 by decide]
  exact decodeBytecode_encodeBytecode fnOps_23 (by unfold fnOps_23; rw [List.all_toArray]; decide)

/-- **Certified `fnBody_23` (`SLICE_24`, 6 B):** extracts `blob.extract off (off + 24)`. -/
theorem cert_fn23_SLICE_24 :
    FnSpec fnOps_23 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 5 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (off : Nat) (blob : ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat off) ∧ off + 24 ≤ blob.size ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: rest ∧
        sout = blob.extract off (off + 24) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, off, blob, rest, hfit, hbd, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let s0 : VmState := {
    ops := fnOps_23, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat off) :: blob :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_split s0 off blob rest rfl hcfg hact (by dsimp [s0]; decide) rfl hfit rfl (by omega)
  have h1 := step1_nip { s0 with stack := blob.extract off blob.size :: blob.extract 0 off :: rest, ip := 1 }
    (blob.extract off blob.size) (blob.extract 0 off) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h24 : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) := (encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have h2 := step1_push { s0 with stack := blob.extract off blob.size :: rest, ip := 2 }
    (.direct 1) (ByteArray.mk #[0x18]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [h24] at h2
  have hszRem : (blob.extract off blob.size).size = blob.size - off := by
    rw [ba_size_extract blob off blob.size (by omega)]; omega
  have h3 := step1_split { s0 with stack := encodeScriptNum (Int.ofNat 24) :: blob.extract off blob.size :: rest, ip := 3 }
    24 (blob.extract off blob.size) rest rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 24 (by decide)) rfl (by omega)
  have h4 := step1_drop 
    { s0 with
      stack := (blob.extract off blob.size).extract 24 (blob.extract off blob.size).size ::
      (blob.extract off blob.size).extract 0 24 :: rest, ip := 4 }
    _ ((blob.extract off blob.size).extract 0 24 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have hex : (blob.extract off blob.size).extract 0 24 = blob.extract off (off + 24) := by
    simpa using ba_extract_extract blob off blob.size 0 24 (by omega) (by omega)
  have htot := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4
  rw [hex] at htot
  exact htot

/-- Exact decoded AST of `fnBody_25` (`SLICE_168`, 7 B). -/
def fnOps_25 : Array Opcode := #[.opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSplit, .opDrop]
theorem decode_fnBody_25 : decodeBytecode fnBody_25 = some fnOps_25 := by
  rw [show fnBody_25 = encodeBytecode fnOps_25 by decide]
  exact decodeBytecode_encodeBytecode fnOps_25 (by unfold fnOps_25; rw [List.all_toArray]; decide)

/-- **Certified `fnBody_25` (`SLICE_168`, 7 B):** extracts `blob.extract off (off + 168)` (7×24 B row point). -/
theorem cert_fn25_SLICE_168 :
    FnSpec fnOps_25 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 5 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (off : Nat) (blob : ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat off) ∧ off + 168 ≤ blob.size ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: rest ∧
        sout = blob.extract off (off + 168) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, off, blob, rest, hfit, hbd, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let s0 : VmState := {
    ops := fnOps_25, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat off) :: blob :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_split s0 off blob rest rfl hcfg hact (by dsimp [s0]; decide) rfl hfit rfl (by omega)
  have h1 := step1_nip { s0 with stack := blob.extract off blob.size :: blob.extract 0 off :: rest, ip := 1 }
    (blob.extract off blob.size) (blob.extract 0 off) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h168 : ByteArray.mk #[0xa8, 0x00] = encodeScriptNum (Int.ofNat 168) := (encodeScriptNum_of_pos_bytes 168 [0xa8] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have h2 := step1_push { s0 with stack := blob.extract off blob.size :: rest, ip := 2 }
    (.direct 2) (ByteArray.mk #[0xa8, 0x00]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [h168] at h2
  have hszRem : (blob.extract off blob.size).size = blob.size - off := by
    rw [ba_size_extract blob off blob.size (by omega)]; omega
  have h3 := step1_split { s0 with stack := encodeScriptNum (Int.ofNat 168) :: blob.extract off blob.size :: rest, ip := 3 }
    168 (blob.extract off blob.size) rest rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 168 (by decide)) rfl (by omega)
  have h4 := step1_drop 
    { s0 with
      stack := (blob.extract off blob.size).extract 168 (blob.extract off blob.size).size ::
      (blob.extract off blob.size).extract 0 168 :: rest, ip := 4 }
    _ ((blob.extract off blob.size).extract 0 168 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have hex : (blob.extract off blob.size).extract 0 168 = blob.extract off (off + 168) := by
    simpa using ba_extract_extract blob off blob.size 0 168 (by omega) (by omega)
  have htot := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4
  rw [hex] at htot
  exact htot

/-- Exact decoded AST of `fnBody_44` (`OBS`, 7 B). -/
def fnOps_44 : Array Opcode := #[.opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .opCat, .opSha256]
theorem decode_fnBody_44 : decodeBytecode fnBody_44 = some fnOps_44 := by
  rw [show fnBody_44 = encodeBytecode fnOps_44 by decide]
  exact decodeBytecode_encodeBytecode fnOps_44 (by unfold fnOps_44; rw [List.all_toArray]; decide)

/-- **Certified `fnBody_44` (`OBS`, 7 B):** Fiat-Shamir transcript absorb `SHA256(st || 0x00 || msg)`. -/
theorem cert_fn44_OBS :
    FnSpec fnOps_44 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 6 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (msg st : ByteArray) (rest : List ByteArray),
        st.size + 1 + msg.size ≤ 10000 ∧
        sin = msg :: st :: rest ∧
        sout = obsSpec st msg :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, msg, st, rest, hsz, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let s0 : VmState := {
    ops := fnOps_44, ip := 0, codeSep := cs, stack := msg :: st :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_swap s0 msg st rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h1 := step1_push { s0 with stack := st :: msg :: rest, ip := 1 }
    (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h2 := step1_cat { s0 with stack := ByteArray.mk #[0x00] :: st :: msg :: rest, ip := 2 }
    st (ByteArray.mk #[0x00]) (msg :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by rw [ba_data_append, Array.size_append]; change st.size + 1 ≤ 10000; omega)
  have h3 := step1_swap { s0 with stack := (st ++ ByteArray.mk #[0x00]) :: msg :: rest, ip := 3 }
    (st ++ ByteArray.mk #[0x00]) msg rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have hcatSz : (st ++ ByteArray.mk #[0x00]).size = st.size + 1 := by
    change (st ++ ByteArray.mk #[0x00]).data.size = st.data.size + 1
    rw [ba_data_append, Array.size_append]; rfl
  have h4 := step1_cat { s0 with stack := msg :: (st ++ ByteArray.mk #[0x00]) :: rest, ip := 4 }
    (st ++ ByteArray.mk #[0x00]) msg rest rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by rw [ba_data_append, Array.size_append]; change (st ++ ByteArray.mk #[0x00]).size + msg.size ≤ 10000; rw [hcatSz]; omega)
  have h5 := step1_sha256 { s0 with stack := (st ++ ByteArray.mk #[0x00] ++ msg) :: rest, ip := 5 }
    (st ++ ByteArray.mk #[0x00] ++ msg) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5

/-- Exact decoded AST of `fnBody_68` (`CHK_POW`, 17 B). -/
def fnOps_68 : Array Opcode :=
  #[.opRot, .opSmallInt 3, .opCat, .opRot, .opCat, .opSha256, .opDup, .opSmallInt 4, .opSplit, .opDrop,
    .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot, .opLessThan, .opVerify]
set_option maxRecDepth 20000 in
theorem decode_fnBody_68 : decodeBytecode fnBody_68 = some fnOps_68 := by
  rw [show fnBody_68 = encodeBytecode fnOps_68 by decide]
  exact decodeBytecode_encodeBytecode fnOps_68 (by unfold fnOps_68; rw [List.all_toArray]; decide)

/-- **Certified `fnBody_68` (`CHK_POW`, 17 B) — Compositional `FnSpec`:** -/
theorem cert_fn68_CHK_POW :
    FnSpec fnOps_68 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 16 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (limit : Int) (nonce st : ByteArray) (rest : List ByteArray),
        FitsNum limit ∧ st.size + 1 + nonce.size ≤ 10000 ∧
        chkPowValid st nonce limit ∧
        sin = encodeScriptNum limit :: nonce :: st :: rest ∧
        sout = chkPowNext st nonce :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, limit, nonce, st, rest, hfitL, hsz, hval, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let init : VmState := {
    ops := fnOps_68, ip := 0, codeSep := cs,
    stack := encodeScriptNum limit :: nonce :: st :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have htag : encodeScriptNum (Int.ofNat 3) = ByteArray.mk #[0x03] := encodeScriptNum_of_pos_bytes 3 [0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0 := step1_rot init (encodeScriptNum limit) nonce st rest rfl hact (by dsimp [init]; decide) rfl rfl
  have h1 := step1_smallInt { init with stack := st :: encodeScriptNum limit :: nonce :: rest, ip := 1 } 3 rfl hact (by dsimp [init]; decide) rfl
  rw [htag] at h1
  have h2 := step1_cat { init with stack := ByteArray.mk #[0x03] :: st :: encodeScriptNum limit :: nonce :: rest, ip := 2 }
    st (ByteArray.mk #[0x03]) (encodeScriptNum limit :: nonce :: rest) rfl hcfg hact (by dsimp [init]; decide) rfl rfl (by rw [ba_data_append, Array.size_append]; change st.size + 1 ≤ 10000; omega)
  have h3 := step1_rot { init with stack := (st ++ ByteArray.mk #[0x03]) :: encodeScriptNum limit :: nonce :: rest, ip := 3 }
    (st ++ ByteArray.mk #[0x03]) (encodeScriptNum limit) nonce rest rfl hact (by dsimp [init]; decide) rfl rfl
  have hsz1 : (st ++ ByteArray.mk #[0x03]).size = st.size + 1 := by
    change (st ++ ByteArray.mk #[0x03]).data.size = st.data.size + 1
    rw [ba_data_append, Array.size_append]; rfl
  have h4 := step1_cat { init with stack := nonce :: (st ++ ByteArray.mk #[0x03]) :: encodeScriptNum limit :: rest, ip := 4 }
    (st ++ ByteArray.mk #[0x03]) nonce (encodeScriptNum limit :: rest) rfl hcfg hact (by dsimp [init]; decide) rfl rfl (by rw [ba_data_append, Array.size_append]; change (st ++ ByteArray.mk #[0x03]).size + nonce.size ≤ 10000; rw [hsz1]; omega)
  have h5 := step1_sha256 { init with stack := (st ++ ByteArray.mk #[0x03] ++ nonce) :: encodeScriptNum limit :: rest, ip := 5 }
    (st ++ ByteArray.mk #[0x03] ++ nonce) (encodeScriptNum limit :: rest) rfl hact (by dsimp [init]; decide) rfl rfl
  let hnext := chkPowNext st nonce
  have h6 := step1_dup { init with stack := hnext :: encodeScriptNum limit :: rest, ip := 6 }
    hnext (encodeScriptNum limit :: rest) rfl hact (by dsimp [init]; decide) rfl rfl
  have h7 := step1_smallInt { init with stack := hnext :: hnext :: encodeScriptNum limit :: rest, ip := 7 } 4 rfl hact (by dsimp [init]; decide) rfl
  have hnextSz : hnext.size = 32 := sha256_size _
  have h8 := step1_split { init with stack := encodeScriptNum 4 :: hnext :: hnext :: encodeScriptNum limit :: rest, ip := 8 }
    4 hnext (hnext :: encodeScriptNum limit :: rest) rfl hcfg hact (by dsimp [init]; decide) rfl (fitsNum_small 4 (by decide)) rfl (by omega)
  have h9 := step1_drop { init with stack := hnext.extract 4 hnext.size :: hnext.extract 0 4 :: hnext :: encodeScriptNum limit :: rest, ip := 9 }
    _ (hnext.extract 0 4 :: hnext :: encodeScriptNum limit :: rest) rfl hact (by dsimp [init]; decide) rfl rfl
  have h10 := step1_push { init with stack := hnext.extract 0 4 :: hnext :: encodeScriptNum limit :: rest, ip := 10 }
    (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hact (by dsimp [init]; decide) rfl (by decide) (by decide)
  have h4sz : (hnext.extract 0 4).size = 4 := by rw [ba_size_extract hnext 0 4 (by decide), hnextSz]; decide
  have h11 := step1_cat { init with stack := ByteArray.mk #[0x00] :: hnext.extract 0 4 :: hnext :: encodeScriptNum limit :: rest, ip := 11 }
    (hnext.extract 0 4) (ByteArray.mk #[0x00]) (hnext :: encodeScriptNum limit :: rest) rfl hcfg hact (by dsimp [init]; decide) rfl rfl (by rw [ba_data_append, Array.size_append]; change (hnext.extract 0 4).size + 1 ≤ 10000; rw [h4sz]; decide)
  let word := decodeScriptNum (hnext.extract 0 4 ++ ByteArray.mk #[0x00])
  have hwordFits : FitsNum word := by
    have hnn : word = Int.ofNat (decodeNatLE (hnext.extract 0 4).data.toList) := decodeScriptNum_append_zero _
    have hlt : decodeNatLE (hnext.extract 0 4).data.toList < 256 ^ 4 := by
      have := decodeNatLE_lt_256_pow (hnext.extract 0 4).data.toList
      have hl : (hnext.extract 0 4).data.toList.length = 4 := h4sz
      rw [hl] at this; exact this
    rw [hnn]; exact fitsNum_small _ (by omega)
  have h12 := step1_bin2num { init with stack := (hnext.extract 0 4 ++ ByteArray.mk #[0x00]) :: hnext :: encodeScriptNum limit :: rest, ip := 12 }
    (hnext.extract 0 4 ++ ByteArray.mk #[0x00]) (hnext :: encodeScriptNum limit :: rest) rfl hcfg hact (by dsimp [init]; decide) rfl rfl
    (by rw [ba_data_append, Array.size_append]; change (hnext.extract 0 4).size + 1 ≤ 10000; rw [h4sz]; decide) hwordFits
  have h13 := step1_rot { init with stack := encodeScriptNum word :: hnext :: encodeScriptNum limit :: rest, ip := 13 }
    (encodeScriptNum word) hnext (encodeScriptNum limit) rest rfl hact (by dsimp [init]; decide) rfl rfl
  have h14 := step1_lt { init with stack := encodeScriptNum limit :: encodeScriptNum word :: hnext :: rest, ip := 14 }
    word limit (hnext :: rest) rfl hcfg hact (by dsimp [init]; decide) rfl hwordFits hfitL rfl
  have h15 := step1_verify { init with stack := encodeBool (decide (word < limit)) :: hnext :: rest, ip := 15 }
    (encodeBool (decide (word < limit))) (hnext :: rest) rfl hact (by dsimp [init]; decide) rfl rfl
    (by simp [show word < limit from hval, encodeBool, toBool, toBoolBytes])
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15

/-- **Certified `fnBody_68` (`CHK_POW`, 17 B) — Bidirectional `iff` Proof-of-Work Soundness:**
    Executing `fnBody_68` on `[limit, nonce, st]` terminates cleanly with `chkPowNext st nonce`
    **if and only if** `chkPowValid st nonce limit` (`u32le(SHA256(st || 0x03 || nonce)[0..4]) < limit`)! -/
theorem cert_fn68_CHK_POW_iff (limit : Int) (nonce st : ByteArray) (rest : List ByteArray)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (hfitL : FitsNum limit) (hsz : st.size + 1 + nonce.size ≤ 10000) (fuel : Nat) (hfuel : fuel ≥ 16) :
    let fin := evalOps fnOps_68 (encodeScriptNum limit :: nonce :: st :: rest) tx idx cfg fuel
    (fin.error = none ∧ fin.stack = chkPowNext st nonce :: rest ∧ fin.altStack = []) ↔
    chkPowValid st nonce limit := by
  intro fin
  constructor
  · intro ⟨hok, _, _⟩
    let init : VmState := {
      ops := fnOps_68, ip := 0, codeSep := 0,
      stack := encodeScriptNum limit :: nonce :: st :: rest, altStack := [],
      controlStack := [], fnTable := [], tx := tx, inputIndex := idx, cfg := cfg, error := none }
    have htag : encodeScriptNum (Int.ofNat 3) = ByteArray.mk #[0x03] := encodeScriptNum_of_pos_bytes 3 [0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
    have h0 := step1_rot init (encodeScriptNum limit) nonce st rest rfl rfl (by dsimp [init]; decide) rfl rfl
    have h1 := step1_smallInt { init with stack := st :: encodeScriptNum limit :: nonce :: rest, ip := 1 } 3 rfl rfl (by dsimp [init]; decide) rfl
    rw [htag] at h1
    have h2 := step1_cat { init with stack := ByteArray.mk #[0x03] :: st :: encodeScriptNum limit :: nonce :: rest, ip := 2 }
      st (ByteArray.mk #[0x03]) (encodeScriptNum limit :: nonce :: rest) rfl hcfg rfl (by dsimp [init]; decide) rfl rfl (by rw [ba_data_append, Array.size_append]; change st.size + 1 ≤ 10000; omega)
    have h3 := step1_rot { init with stack := (st ++ ByteArray.mk #[0x03]) :: encodeScriptNum limit :: nonce :: rest, ip := 3 }
      (st ++ ByteArray.mk #[0x03]) (encodeScriptNum limit) nonce rest rfl rfl (by dsimp [init]; decide) rfl rfl
    have hsz1 : (st ++ ByteArray.mk #[0x03]).size = st.size + 1 := by
      change (st ++ ByteArray.mk #[0x03]).data.size = st.data.size + 1
      rw [ba_data_append, Array.size_append]; rfl
    have h4 := step1_cat { init with stack := nonce :: (st ++ ByteArray.mk #[0x03]) :: encodeScriptNum limit :: rest, ip := 4 }
      (st ++ ByteArray.mk #[0x03]) nonce (encodeScriptNum limit :: rest) rfl hcfg rfl (by dsimp [init]; decide) rfl rfl (by rw [ba_data_append, Array.size_append]; change (st ++ ByteArray.mk #[0x03]).size + nonce.size ≤ 10000; rw [hsz1]; omega)
    have h5 := step1_sha256 { init with stack := (st ++ ByteArray.mk #[0x03] ++ nonce) :: encodeScriptNum limit :: rest, ip := 5 }
      (st ++ ByteArray.mk #[0x03] ++ nonce) (encodeScriptNum limit :: rest) rfl rfl (by dsimp [init]; decide) rfl rfl
    let hnext := chkPowNext st nonce
    have h6 := step1_dup { init with stack := hnext :: encodeScriptNum limit :: rest, ip := 6 }
      hnext (encodeScriptNum limit :: rest) rfl rfl (by dsimp [init]; decide) rfl rfl
    have h7 := step1_smallInt { init with stack := hnext :: hnext :: encodeScriptNum limit :: rest, ip := 7 } 4 rfl rfl (by dsimp [init]; decide) rfl
    have hnextSz : hnext.size = 32 := sha256_size _
    have h8 := step1_split { init with stack := encodeScriptNum 4 :: hnext :: hnext :: encodeScriptNum limit :: rest, ip := 8 }
      4 hnext (hnext :: encodeScriptNum limit :: rest) rfl hcfg rfl (by dsimp [init]; decide) rfl (fitsNum_small 4 (by decide)) rfl (by omega)
    have h9 := step1_drop { init with stack := hnext.extract 4 hnext.size :: hnext.extract 0 4 :: hnext :: encodeScriptNum limit :: rest, ip := 9 }
      _ (hnext.extract 0 4 :: hnext :: encodeScriptNum limit :: rest) rfl rfl (by dsimp [init]; decide) rfl rfl
    have h10 := step1_push { init with stack := hnext.extract 0 4 :: hnext :: encodeScriptNum limit :: rest, ip := 10 }
      (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg rfl (by dsimp [init]; decide) rfl (by decide) (by decide)
    have h4sz : (hnext.extract 0 4).size = 4 := by rw [ba_size_extract hnext 0 4 (by decide), hnextSz]; decide
    have h11 := step1_cat { init with stack := ByteArray.mk #[0x00] :: hnext.extract 0 4 :: hnext :: encodeScriptNum limit :: rest, ip := 11 }
      (hnext.extract 0 4) (ByteArray.mk #[0x00]) (hnext :: encodeScriptNum limit :: rest) rfl hcfg rfl (by dsimp [init]; decide) rfl rfl (by rw [ba_data_append, Array.size_append]; change (hnext.extract 0 4).size + 1 ≤ 10000; rw [h4sz]; decide)
    let word := decodeScriptNum (hnext.extract 0 4 ++ ByteArray.mk #[0x00])
    have hwordFits : FitsNum word := by
      have hnn : word = Int.ofNat (decodeNatLE (hnext.extract 0 4).data.toList) := decodeScriptNum_append_zero _
      have hlt : decodeNatLE (hnext.extract 0 4).data.toList < 256 ^ 4 := by
        have := decodeNatLE_lt_256_pow (hnext.extract 0 4).data.toList
        have hl : (hnext.extract 0 4).data.toList.length = 4 := h4sz
        rw [hl] at this; exact this
      rw [hnn]; exact fitsNum_small _ (by omega)
    have h12 := step1_bin2num { init with stack := (hnext.extract 0 4 ++ ByteArray.mk #[0x00]) :: hnext :: encodeScriptNum limit :: rest, ip := 12 }
      (hnext.extract 0 4 ++ ByteArray.mk #[0x00]) (hnext :: encodeScriptNum limit :: rest) rfl hcfg rfl (by dsimp [init]; decide) rfl rfl
      (by rw [ba_data_append, Array.size_append]; change (hnext.extract 0 4).size + 1 ≤ 10000; rw [h4sz]; decide) hwordFits
    have h13 := step1_rot { init with stack := encodeScriptNum word :: hnext :: encodeScriptNum limit :: rest, ip := 13 }
      (encodeScriptNum word) hnext (encodeScriptNum limit) rest rfl rfl (by dsimp [init]; decide) rfl rfl
    have h14 := step1_lt { init with stack := encodeScriptNum limit :: encodeScriptNum word :: hnext :: rest, ip := 14 }
      word limit (hnext :: rest) rfl hcfg rfl (by dsimp [init]; decide) rfl hwordFits hfitL rfl
    have hpre : RunsTo 15 init { init with stack := encodeBool (decide (word < limit)) :: hnext :: rest, ip := 15 } :=
      runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans
        (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14
    obtain ⟨k, rfl⟩ : ∃ k, fuel = 15 + (k + 1) := ⟨fuel - 16, by omega⟩
    have hrun : fin = runLoop (k + 1) { init with stack := encodeBool (decide (word < limit)) :: hnext :: rest, ip := 15 } :=
      hpre (k + 1)
    rw [hrun] at hok
    obtain ⟨ht, _, _, _⟩ := verify_extract hok rfl rfl (by decide : 15 < fnOps_68.size) rfl rfl
    apply Classical.byContradiction; intro hnot
    have hwf : ¬ (word < limit) := hnot
    simp [hwf, encodeBool, toBool, toBoolBytes] at ht
  · intro hval
    have hrun := cert_fn68_CHK_POW tx idx cfg [] (encodeScriptNum limit :: nonce :: st :: rest) []
      16 (chkPowNext st nonce :: rest) [] []
      ⟨hcfg, rfl, rfl, rfl, limit, nonce, st, rest, hfitL, hsz, hval, rfl, rfl⟩ 0 [] rfl
    have hev := runsTo_evalOps hrun rfl rfl (by dsimp; decide) hfuel
    change fin = _ at hev
    rw [hev]; exact ⟨rfl, rfl, rfl⟩

end CashVM.WhirD13Cert
