import CashVM.MiniVmV3CertBase
import CashVM.WhirM2Blake3Spec

/-!
# CashVM.MiniVmV3CertCore — Bidirectional 512-bit SWAR `progCtlCheck` Certification

Certifies the exact **40-byte, 29-opcode** 512-bit SWAR program-control validator
`mv3FnBody_87.extract 28 68` embedded inside shipped `minivm-v3/code/blob1.hex` (`ROLE_HEAD`, `fn87`):

- **`decode_mv3ProgCtlCheck`**: pure-kernel `decodeBytecode (mv3FnBody_87.extract 28 68) = some mv3ProgCtlCheck_ops`.
- **`cert_mv3_progCtlCheck_iff`**: **exact bidirectional `iff` theorem** proving that on ANY
  64-byte program control block `ctl` (`ctl.size = 64`), ANY stack tail `rest`, ANY transaction `tx`,
  ANY `cfg` (`OkCfg cfg`), and ANY `fuel ≥ 53`, executing `mv3ProgCtlCheck_ops` on `ctl :: rest`
  succeeds (`fin.error = none ∧ fin.stack = rest`) **if and only if** every one of the 32 16-bit
  little-endian control words `w_k = ctl[2k] + 256 * ctl[2k+1]` satisfies:
  `w_k < 1024 ∧ w_k % 16 ≤ 12` (exact `G1ProgValid` opcode/register validity invariant of `Air.MiniVmG1V3`).

Also provides `mv3FnSpec_of_sl` and `mv3FnSpec_of_cf` combinators for `MiniVmV3CertDag`.

**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV3Cert

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Cert
open CashVM.WhirM2Blake3SlExec
open CashVM.WhirM2Blake3Spec
open CashVM.MiniVmV3Bytes
open CashVM.MiniVmV3Decode

/-! ## Section 1: Exact Shipped 40-Byte `progCtlCheck` (`mv3FnBody_87.extract 28 68`) -/

/-- Exact 40-byte 512-bit SWAR program control validator slice inside `fn87` (`ROLE_HEAD`). -/
def mv3ProgCtlCheck_bytes : ByteArray := mv3FnBody_87.extract 28 68

/-- Exact 29 opcodes of `mv3ProgCtlCheck_bytes`. -/
def mv3ProgCtlCheck_ops : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x00]),
  .opCat,
  .push (.direct 2) (ByteArray.mk #[0x01, 0x00]),
  .opBegin,
  .opDup,
  .opCat,
  .opSize,
  .push (.direct 1) (ByteArray.mk #[0x40]),
  .opNumEqual,
  .opUntil,
  .opBin2Num,
  .opTuck,
  .push (.direct 3) (ByteArray.mk #[0x0f, 0xfc, 0x00]),
  .opMul,
  .opAnd,
  .opBin2Num,
  .opOver,
  .opSmallInt 3,
  .opMul,
  .opAdd,
  .push (.direct 1) (ByteArray.mk #[0x41]),
  .opNum2Bin,
  .opSwap,
  .push (.direct 3) (ByteArray.mk #[0x10, 0xfc, 0x00]),
  .opMul,
  .opAnd,
  .opBin2Num,
  .opNot,
  .opVerify
]

set_option maxRecDepth 80000 in
theorem decode_mv3ProgCtlCheck :
    decodeBytecode mv3ProgCtlCheck_bytes = some mv3ProgCtlCheck_ops :=
  decode_of_list_eq mv3ProgCtlCheck_bytes mv3ProgCtlCheck_ops (by decide) (by decide)

/-- Semantic validity of the `k`-th 16-bit LE program control word (`w_k < 1024 ∧ w_k % 16 ≤ 12`). -/
def mv3ProgCtlWordValid (ctl : ByteArray) (k : Nat) : Prop :=
  let w := (ctl.get! (2 * k)).toNat + 256 * (ctl.get! (2 * k + 1)).toNat
  w < 1024 ∧ w % 16 ≤ 12

/-- Complete validity predicate on a 64-byte `minivm-v3` program control block:
    all 32 16-bit LE words have `w_k < 1024` (bits 10..15 clear) and `w_k % 16 ≤ 12` (valid opcode `0..12`). -/
def mv3ProgCtlValid (ctl : ByteArray) : Prop :=
  ctl.size = 64 ∧ ∀ k : Nat, k < 32 → mv3ProgCtlWordValid ctl k

/-! ## Section 2: Bytewise SWAR & ScriptNum Helper Lemmas -/

private def mv3SwarM2 : ByteArray := ByteArray.mk #[0x01, 0x00]
private def mv3SwarM4 : ByteArray := mv3SwarM2 ++ mv3SwarM2
private def mv3SwarM8 : ByteArray := mv3SwarM4 ++ mv3SwarM4
private def mv3SwarM16 : ByteArray := mv3SwarM8 ++ mv3SwarM8
private def mv3SwarM32 : ByteArray := mv3SwarM16 ++ mv3SwarM16
private def mv3SwarM64 : ByteArray := mv3SwarM32 ++ mv3SwarM32

private def mv3SwarM : Nat := decodeNatLE mv3SwarM64.data.toList

private def mv3SwarMask1_64L : List UInt8 :=
  (List.replicate 32 [0x0f, 0xfc]).flatten

private def mv3SwarMask2_64L : List UInt8 :=
  (List.replicate 32 [0x10, 0xfc]).flatten

private def mv3SwarThree_64L : List UInt8 :=
  (List.replicate 32 [0x03, 0x00]).flatten

private def mv3SwarMask1 : ByteArray := ByteArray.mk (mv3SwarMask1_64L ++ [0x00]).toArray
private def mv3SwarMask2 : ByteArray := ByteArray.mk (mv3SwarMask2_64L ++ [0x00]).toArray

set_option maxRecDepth 80000 in
private theorem mv3SwarM64_decode :
    decodeScriptNum mv3SwarM64 = Int.ofNat mv3SwarM := by
  decide

private theorem mv3SwarM_lt : mv3SwarM < 256 ^ 64 := by
  have h := decodeNatLE_lt_256_pow mv3SwarM64.data.toList
  have hlen : mv3SwarM64.data.toList.length = 64 := by decide
  rw [hlen] at h; exact h

private theorem mv3SwarM_fits : FitsNum (Int.ofNat mv3SwarM) :=
  fitsNum_of_natAbs_lt (Int.ofNat mv3SwarM) 64 (by decide) mv3SwarM_lt

private theorem mv3_64527_bytes :
    ByteArray.mk #[0x0f, 0xfc, 0x00] = encodeScriptNum 64527 :=
  (encodeScriptNum_of_pos_bytes 64527 [0x0f, 0xfc] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem mv3_64528_bytes :
    ByteArray.mk #[0x10, 0xfc, 0x00] = encodeScriptNum 64528 :=
  (encodeScriptNum_of_pos_bytes 64528 [0x10, 0xfc] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem mv3_64_bytes :
    ByteArray.mk #[0x40] = encodeScriptNum 64 :=
  (encodeScriptNum_of_pos_bytes 64 [0x40] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem mv3_65_bytes :
    ByteArray.mk #[0x41] = encodeScriptNum 65 :=
  (encodeScriptNum_of_pos_bytes 65 [0x41] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 120000 in
private theorem mv3Swar_enc_mask1 :
    encodeScriptNum (Int.ofNat mv3SwarM * 64527) = mv3SwarMask1 := by
  change encodeScriptNum (Int.ofNat (mv3SwarM * 64527)) = mv3SwarMask1
  exact encodeScriptNum_of_pos_bytes (mv3SwarM * 64527) mv3SwarMask1_64L mv3SwarMask1
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 120000 in
private theorem mv3Swar_enc_mask2 :
    encodeScriptNum (Int.ofNat mv3SwarM * 64528) = mv3SwarMask2 := by
  change encodeScriptNum (Int.ofNat (mv3SwarM * 64528)) = mv3SwarMask2
  exact encodeScriptNum_of_pos_bytes (mv3SwarM * 64528) mv3SwarMask2_64L mv3SwarMask2
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 120000 in
private theorem mv3Swar_three_eq :
    Int.ofNat mv3SwarM * 3 = Int.ofNat (decodeNatLE mv3SwarThree_64L) := by
  decide

private theorem mv3Swar_mask1_fits : FitsNum (Int.ofNat mv3SwarM * 64527) := by
  apply fitsNum_of_natAbs_lt _ 66 (by omega)
  have hm := mv3SwarM_lt
  rw [Int.natAbs_mul]
  change mv3SwarM * 64527 < 256 ^ 66
  have h66 : 256 ^ 66 = 256 ^ 64 * 256 ^ 2 := by rw [← Nat.pow_add]
  have hlt : mv3SwarM * 64527 < 256 ^ 64 * 65536 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hm (by omega)) (Nat.mul_le_mul_left _ (by omega))
  rw [h66]; exact hlt

private theorem mv3Swar_mask2_fits : FitsNum (Int.ofNat mv3SwarM * 64528) := by
  apply fitsNum_of_natAbs_lt _ 66 (by omega)
  have hm := mv3SwarM_lt
  rw [Int.natAbs_mul]
  change mv3SwarM * 64528 < 256 ^ 66
  have h66 : 256 ^ 66 = 256 ^ 64 * 256 ^ 2 := by rw [← Nat.pow_add]
  have hlt : mv3SwarM * 64528 < 256 ^ 64 * 65536 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hm (by omega)) (Nat.mul_le_mul_left _ (by omega))
  rw [h66]; exact hlt

private theorem mv3Swar_three_fits : FitsNum (Int.ofNat mv3SwarM * 3) := by
  apply fitsNum_of_natAbs_lt _ 65 (by omega)
  have hm := mv3SwarM_lt
  rw [Int.natAbs_mul]
  change mv3SwarM * 3 < 256 ^ 65
  have h65 : 256 ^ 65 = 256 ^ 64 * 256 := Nat.pow_succ 256 64
  have hlt : mv3SwarM * 3 < 256 ^ 64 * 256 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hm (by omega)) (Nat.mul_le_mul_left _ (by omega))
  rw [h65]; exact hlt

private theorem mv3_zipBytes_eq (f : UInt8 → UInt8 → UInt8) (a b : ByteArray)
    (hsz : a.size = b.size) :
    zipBytes f a b = some (ByteArray.mk (List.zipWith f a.data.toList b.data.toList).toArray) := by
  unfold zipBytes
  have hne : (a.size != b.size) = false := by simp [hsz]
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  apply ba_ext
  apply Array.toList_inj.mp
  have hfold : ∀ (n : Nat) (hn : n ≤ a.size) (acc : ByteArray),
      (List.foldl (fun out i => out.push (f (a.get! i) (b.get! i))) acc (List.range' 0 n)).data.toList =
      acc.data.toList ++ (List.zipWith f a.data.toList b.data.toList).take n := by
    intro n
    induction n with
    | zero => intro _ acc; simp
    | succ k ih =>
      intro hk acc
      have hr : List.range' 0 (k + 1) = List.range' 0 k ++ [k] := by
        simpa [Nat.zero_add, Nat.one_mul] using List.range'_concat (s := 0) (n := k) (step := 1)
      rw [hr, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hpush : ∀ (x : ByteArray) (v : UInt8), (x.push v).data.toList = x.data.toList ++ [v] := by
        intro x v; cases x; simp [ByteArray.push]
      rw [hpush, ih (by omega) acc, List.append_assoc]
      congr 1
      have hka : k < a.data.toList.length := by change k < a.size; omega
      have hkb : k < b.data.toList.length := by change k < b.size; omega
      have hlenZ : (List.zipWith f a.data.toList b.data.toList).length = a.size := by
        rw [List.length_zipWith]; change min a.size b.size = a.size; omega
      rw [List.take_succ_eq_append_getElem (by omega)]
      congr 1; congr 1
      rw [List.getElem_zipWith]
      have hga : a.get! k = a.data.toList[k]'hka := by
        change a.data.getD k 0 = a.data[k]'(by omega)
        simp [Array.getD, show k < a.data.size by omega]
      have hgb : b.get! k = b.data.toList[k]'hkb := by
        change b.data.getD k 0 = b.data[k]'(by omega)
        simp [Array.getD, show k < b.data.size by omega]
      rw [hga, hgb]
  have h := hfold a.size (Nat.le_refl _) (ByteArray.emptyWithCapacity a.size)
  have hemp : (ByteArray.emptyWithCapacity a.size).data.toList = [] := rfl
  have hlenZ : (List.zipWith f a.data.toList b.data.toList).length = a.size := by
    rw [List.length_zipWith]; change min a.size b.size = a.size; omega
  have hId : (Id.run do
      let mut out := ByteArray.emptyWithCapacity a.size
      for i in [:a.size] do
        out := out.push (f (a.get! i) (b.get! i))
      return out) =
    List.foldl (fun out i => out.push (f (a.get! i) (b.get! i))) (ByteArray.emptyWithCapacity a.size) (List.range' 0 a.size) := by
    simp [Id.run]
  rw [hId, h, hemp, List.nil_append, ← hlenZ, List.take_length]

private theorem mv3_decodeNatLE_add_noCarry :
    ∀ (a b : List UInt8) (hlen : a.length = b.length),
      (∀ i (hi : i < a.length), (a[i]'hi).toNat + (b[i]'(by omega)).toNat < 256) →
      decodeNatLE a + decodeNatLE b = decodeNatLE (List.zipWith (· + ·) a b)
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hnc => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have h0 : x.toNat + y.toNat < 256 := hnc 0 (by simp)
    have hxy : (x + y).toNat = x.toNat + y.toNat := by
      change (x.toNat + y.toNat) % 256 = x.toNat + y.toNat
      exact Nat.mod_eq_of_lt h0
    have htail : ∀ i (hi : i < xs.length), (xs[i]'hi).toNat + (ys[i]'(by omega)).toNat < 256 := by
      intro i hi; exact hnc (i + 1) (by simp; omega)
    have ih := mv3_decodeNatLE_add_noCarry xs ys hlen htail
    simp only [List.zipWith_cons_cons, decodeNatLE, hxy]
    omega

private theorem mv3_decodeNatLE_eq_zero_iff :
    ∀ (l : List UInt8), decodeNatLE l = 0 ↔ ∀ i (hi : i < l.length), l[i]'hi = 0x00
  | [] => by simp [decodeNatLE]
  | x :: xs => by
    constructor
    · intro h i hi
      simp only [decodeNatLE] at h
      have hx0 : x.toNat = 0 := by omega
      have hxs0 : decodeNatLE xs = 0 := by omega
      cases i with
      | zero =>
        change x = 0x00
        have : x = UInt8.ofNat x.toNat := UInt8.ofNat_toNat.symm
        rw [this, hx0]; rfl
      | succ j =>
        exact (mv3_decodeNatLE_eq_zero_iff xs).mp hxs0 j (by simp at hi; omega)
    · intro hall
      have hx : x = 0x00 := hall 0 (by simp)
      have hxs : decodeNatLE xs = 0 := (mv3_decodeNatLE_eq_zero_iff xs).mpr (fun j hj => hall (j + 1) (by simp; omega))
      simp [decodeNatLE, hx, hxs]

private theorem mv3_encodeNatLE_decodeNatLE_pad :
    ∀ (l : List UInt8),
      (encodeNatLE (decodeNatLE l)).length ≤ l.length ∧
      encodeNatLE (decodeNatLE l) ++ List.replicate (l.length - (encodeNatLE (decodeNatLE l)).length) (0x00 : UInt8) = l
  | [] => by simp [decodeNatLE, encodeNatLE]
  | x :: xs => by
    have ih := mv3_encodeNatLE_decodeNatLE_pad xs
    by_cases h0 : decodeNatLE (x :: xs) = 0
    · have hall := (mv3_decodeNatLE_eq_zero_iff (x :: xs)).mp h0
      have hx : x = 0x00 := hall 0 (by simp)
      have hxs0 : decodeNatLE xs = 0 := by simp [decodeNatLE] at h0; omega
      rw [h0, encodeNatLE]
      simp only [↓reduceDIte, List.length_nil, Nat.zero_le, Nat.sub_zero, List.nil_append, true_and]
      rw [hxs0, encodeNatLE] at ih
      simp only [↓reduceDIte, List.length_nil, Nat.sub_zero, List.nil_append] at ih
      rw [List.length_cons, List.replicate_succ, hx, ih.2]
    · have hdiv : decodeNatLE (x :: xs) / 256 = decodeNatLE xs := by
        simp only [decodeNatLE]
        have hxlt : x.toNat < 256 := x.toNat_lt
        omega
      have hmod : decodeNatLE (x :: xs) % 256 = x.toNat := by
        simp only [decodeNatLE]
        have hxlt : x.toNat < 256 := x.toNat_lt
        omega
      rw [encodeNatLE]
      simp only [h0, ↓reduceDIte, hdiv, hmod, UInt8.ofNat_toNat, List.length_cons]
      refine ⟨by omega, ?_⟩
      rw [show xs.length + 1 - ((encodeNatLE (decodeNatLE xs)).length + 1) =
            xs.length - (encodeNatLE (decodeNatLE xs)).length by omega]
      rw [List.cons_append, ih.2]

private theorem mv3_splitSign_append_zero (l : List UInt8) (hne : l ≠ []) :
    splitSign (l ++ [0x00]) = (false, l ++ [0x00]) := by
  induction l with
  | nil => contradiction
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b bs =>
      have h := ih (by simp)
      simp only [List.cons_append, splitSign] at h ⊢
      rw [h]

private theorem mv3_splitSign_lt128 (l : List UInt8) (hne : l ≠ [])
    (hlast : ∀ b, l.getLast? = some b → b.toNat < 128) :
    splitSign l = (false, l) := by
  induction l with
  | nil => contradiction
  | cons a tl ih =>
    cases tl with
    | nil =>
      have ha : a.toNat < 128 := hlast a rfl
      unfold splitSign
      have hge : ¬ (a.toNat ≥ 128) := by omega
      have hmod : a.toNat % 128 = a.toNat := Nat.mod_eq_of_lt ha
      simp only [hge, decide_false, hmod, UInt8.ofNat_toNat]
    | cons b bs =>
      have h := ih (by simp) (fun c hc => hlast c (by simpa using hc))
      simp only [splitSign, h]

private theorem mv3_attachSign_false_cases (l : List UInt8) (hne : l ≠ []) :
    (attachSign false l = l ∧ splitSign (attachSign false l) = (false, l)) ∨
    (attachSign false l = l ++ [0x00] ∧ splitSign (attachSign false l) = (false, l ++ [0x00])) := by
  induction l with
  | nil => contradiction
  | cons a tl ih =>
    cases tl with
    | nil =>
      unfold attachSign
      by_cases h128 : a.toNat ≥ 128
      · right
        simp only [h128, ↓reduceIte]
        exact ⟨rfl, rfl⟩
      · left
        simp only [h128, ↓reduceIte]
        refine ⟨rfl, ?_⟩
        exact mv3_splitSign_lt128 [a] (by simp) (fun b hb => by simp at hb; subst hb; omega)
    | cons b bs =>
      rcases ih (by simp) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        rw [h1] at h2
        simp only [attachSign, h1, splitSign, h2, true_and]
      · right
        simp only [attachSign, h1, List.cons_append, true_and]
        exact mv3_splitSign_append_zero (a :: b :: bs) (by simp)

/-- For ANY byte list `l` of length `N`, `padScriptNum (encodeScriptNum (decodeNatLE l)) (N + 1)`
    equals `some (ByteArray.mk (l ++ [0x00]).toArray)`! -/
private theorem mv3_padScriptNum_encode_of_list (l : List UInt8) :
    padScriptNum (encodeScriptNum (Int.ofNat (decodeNatLE l))) (l.length + 1) =
      some (ByteArray.mk (l ++ [0x00]).toArray) := by
  unfold padScriptNum padScriptNumBytes encodeScriptNum
  simp only [List.toList_toArray]
  have hpad := mv3_encodeNatLE_decodeNatLE_pad l
  cases hn : decodeNatLE l with
  | zero =>
    have hrep : List.replicate l.length (0x00 : UInt8) = l := by
      rw [hn, encodeNatLE] at hpad
      simpa using hpad.2
    simp only [encodeScriptNumBytes, List.length_nil, Nat.not_lt_zero, ↓reduceIte,
               beq_iff_eq, show (0 : Nat) ≠ l.length + 1 by omega, splitSign,
               Bool.false_eq_true, Nat.sub_zero, Nat.add_sub_cancel, List.nil_append, Option.map_some, hrep]
  | succ k =>
    simp only [encodeScriptNumBytes]
    let m := encodeNatLE (k + 1)
    have hmlen : m.length ≤ l.length := by dsimp only [m]; rw [← hn]; exact hpad.1
    have hmpad : m ++ List.replicate (l.length - m.length) (0x00 : UInt8) = l := by dsimp only [m]; rw [← hn]; exact hpad.2
    have hmne : m ≠ [] := by
      intro hemp; rw [show m = encodeNatLE (k + 1) from rfl, encodeNatLE] at hemp
      simp at hemp
    rcases mv3_attachSign_false_cases m hmne with ⟨hatt, hsp⟩ | ⟨hatt, hsp⟩
    · rw [hatt] at hsp
      change Option.map (fun l => ByteArray.mk l.toArray)
        (if (attachSign false m).length > l.length + 1 then none
         else if ((attachSign false m).length == l.length + 1) = true then some (attachSign false m)
         else some ((splitSign (attachSign false m)).snd ++
              List.replicate (l.length + 1 - (splitSign (attachSign false m)).snd.length - 1) 0 ++
              [if (splitSign (attachSign false m)).fst = true then 128 else 0])) =
        some (ByteArray.mk (l ++ [0x00]).toArray)
      rw [hatt, hsp]
      have hnotgt : ¬ (m.length > l.length + 1) := by omega
      have hne : (m.length == l.length + 1) = false := by simp; omega
      have hsub0 : l.length + 1 - m.length - 1 = l.length - m.length := by omega
      simp only [hnotgt, ↓reduceIte, hne, Bool.false_eq_true, hsub0, Option.map_some, hmpad]
    · rw [hatt] at hsp
      change Option.map (fun l => ByteArray.mk l.toArray)
        (if (attachSign false m).length > l.length + 1 then none
         else if ((attachSign false m).length == l.length + 1) = true then some (attachSign false m)
         else some ((splitSign (attachSign false m)).snd ++
              List.replicate (l.length + 1 - (splitSign (attachSign false m)).snd.length - 1) 0 ++
              [if (splitSign (attachSign false m)).fst = true then 128 else 0])) =
        some (ByteArray.mk (l ++ [0x00]).toArray)
      rw [hatt]
      have hlen1 : (m ++ [0x00]).length = m.length + 1 := by simp
      have hnotgt : ¬ ((m ++ [0x00]).length > l.length + 1) := by omega
      by_cases heq : m.length = l.length
      · have heqb : ((m ++ [0x00]).length == l.length + 1) = true := by simp [hlen1, heq]
        have hml : m = l := by rw [heq, Nat.sub_self] at hmpad; simpa using hmpad
        rw [if_neg hnotgt, if_pos heqb, hml]; rfl
      · have hne : ((m ++ [0x00]).length == l.length + 1) = false := by simp [hlen1]; omega
        have hsub : l.length + 1 - (m.length + 1) - 1 = l.length - m.length - 1 := by omega
        have hrep1 : [0x00] ++ List.replicate (l.length - m.length - 1) (0x00 : UInt8) =
            List.replicate (l.length - m.length) (0x00 : UInt8) := by
          have hpos : l.length - m.length = (l.length - m.length - 1) + 1 := by omega
          rw [hpos, List.replicate_succ]; rfl
        rw [if_neg hnotgt, hne, hsp]
        simp only [Bool.false_eq_true, ↓reduceIte, hlen1, hsub, Option.map_some]
        congr 1; congr 1
        rw [List.append_assoc m [0x00] _, hrep1, hmpad]

set_option maxRecDepth 60000 in
private theorem mv3_swar_even_iff (x : UInt8) :
    (((x &&& 0x0f) + 3) &&& 0x10 = 0x00) ↔ x.toNat % 16 ≤ 12 := by
  have hall : ∀ n : Fin 256,
      (((UInt8.ofNat n.val &&& 0x0f) + 3) &&& 0x10 = 0x00) ↔ (UInt8.ofNat n.val).toNat % 16 ≤ 12 := by
    decide
  simpa [UInt8.ofNat_toNat] using hall ⟨x.toNat, x.toNat_lt⟩

set_option maxRecDepth 60000 in
private theorem mv3_swar_odd_iff (x : UInt8) :
    ((x &&& 0xfc) &&& 0xfc = 0x00) ↔ x.toNat < 4 := by
  have hall : ∀ n : Fin 256,
      ((UInt8.ofNat n.val &&& 0xfc) &&& 0xfc = 0x00) ↔ (UInt8.ofNat n.val).toNat < 4 := by
    decide
  simpa [UInt8.ofNat_toNat] using hall ⟨x.toNat, x.toNat_lt⟩

private theorem mv3_swar_mask1_even (k : Nat) (hk : k < 32) :
    mv3SwarMask1_64L[2 * k]'(by rw [show mv3SwarMask1_64L.length = 64 by decide]; omega) = 0x0f := by
  revert k; decide

private theorem mv3_swar_mask1_odd (k : Nat) (hk : k < 32) :
    mv3SwarMask1_64L[2 * k + 1]'(by rw [show mv3SwarMask1_64L.length = 64 by decide]; omega) = 0xfc := by
  revert k; decide

private theorem mv3_swar_mask2_even (k : Nat) (hk : k < 32) :
    mv3SwarMask2_64L[2 * k]'(by rw [show mv3SwarMask2_64L.length = 64 by decide]; omega) = 0x10 := by
  revert k; decide

private theorem mv3_swar_mask2_odd (k : Nat) (hk : k < 32) :
    mv3SwarMask2_64L[2 * k + 1]'(by rw [show mv3SwarMask2_64L.length = 64 by decide]; omega) = 0xfc := by
  revert k; decide

private theorem mv3_swar_three_even (k : Nat) (hk : k < 32) :
    mv3SwarThree_64L[2 * k]'(by rw [show mv3SwarThree_64L.length = 64 by decide]; omega) = 0x03 := by
  revert k; decide

private theorem mv3_swar_three_odd (k : Nat) (hk : k < 32) :
    mv3SwarThree_64L[2 * k + 1]'(by rw [show mv3SwarThree_64L.length = 64 by decide]; omega) = 0x00 := by
  revert k; decide

set_option maxRecDepth 60000 in
private theorem mv3_u8_and_0f_le (x : UInt8) : (x &&& 0x0f).toNat ≤ 15 := by
  have hall : ∀ n : Fin 256, (UInt8.ofNat n.val &&& 0x0f).toNat ≤ 15 := by decide
  simpa [UInt8.ofNat_toNat] using hall ⟨x.toNat, x.toNat_lt⟩

set_option maxRecDepth 60000 in
private theorem mv3_u8_and_fc_le (x : UInt8) : (x &&& 0xfc).toNat ≤ 252 := by
  have hall : ∀ n : Fin 256, (UInt8.ofNat n.val &&& 0xfc).toNat ≤ 252 := by decide
  simpa [UInt8.ofNat_toNat] using hall ⟨x.toNat, x.toNat_lt⟩

/-! ## Section 3: Bidirectional `cert_mv3_progCtlCheck_iff` Theorem -/

/-- **Bidirectional 512-bit SWAR `progCtlCheck` Certification (`mv3FnBody_87.extract 28 68`, 40 B, 29 ops):**
    On ANY 64-byte control block `ctl` (`ctl.size = 64`), ANY stack tail `rest`, ANY transaction `tx`,
    ANY `cfg` (`OkCfg cfg`), and ANY `fuel ≥ 53`, executing `mv3ProgCtlCheck_ops` succeeds with
    `fin.error = none ∧ fin.stack = rest` **if and only if** `mv3ProgCtlValid ctl` — i.e., every one
    of the 32 16-bit LE control words `w_k = ctl[2k] + 256 * ctl[2k+1]` satisfies
    `w_k < 1024 ∧ w_k % 16 ≤ 12`! -/
theorem cert_mv3_progCtlCheck_iff
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (ctl : ByteArray) (hctlSz : ctl.size = 64)
    (rest : List ByteArray) (fuel : Nat) (hfuel : fuel ≥ 53) :
    let fin := evalOps mv3ProgCtlCheck_ops (ctl :: rest) tx idx cfg fuel
    (fin.error = none ∧ fin.stack = rest) ↔ mv3ProgCtlValid ctl := by
  intro fin
  let ctl65 := ctl ++ ByteArray.mk #[0x00]
  have hctl65Sz : ctl65.size = 65 := by
    change (ctl ++ ByteArray.mk #[0x00]).data.size = 65
    rw [ba_data_append, Array.size_append]; change ctl.size + 1 = 65; omega
  have hm1Sz : mv3SwarMask1.size = 65 := by decide
  have hm2Sz : mv3SwarMask2.size = 65 := by decide
  let a64 : List UInt8 := List.zipWith (· &&& ·) ctl.data.toList mv3SwarMask1_64L
  let a65 : ByteArray := ByteArray.mk (a64 ++ [0x00]).toArray
  let b64 : List UInt8 := List.zipWith (· + ·) a64 mv3SwarThree_64L
  let b65 : ByteArray := ByteArray.mk (b64 ++ [0x00]).toArray
  let c64 : List UInt8 := List.zipWith (· &&& ·) b64 mv3SwarMask2_64L
  let c65 : ByteArray := ByteArray.mk (c64 ++ [0x00]).toArray
  have ha64Len : a64.length = 64 := by
    rw [List.length_zipWith]; change min ctl.size mv3SwarMask1_64L.length = 64
    rw [hctlSz, show mv3SwarMask1_64L.length = 64 by decide]; rfl
  have hb64Len : b64.length = 64 := by
    rw [List.length_zipWith, ha64Len, show mv3SwarThree_64L.length = 64 by decide]; rfl
  have hc64Len : c64.length = 64 := by
    rw [List.length_zipWith, hb64Len, show mv3SwarMask2_64L.length = 64 by decide]; rfl
  have ha65_eq : zipBytes (· &&& ·) ctl65 mv3SwarMask1 = some a65 := by
    rw [mv3_zipBytes_eq _ ctl65 mv3SwarMask1 (by omega)]
    congr 1; apply ba_ext; apply Array.toList_inj.mp
    simp only [ctl65, mv3SwarMask1, a65, a64, ba_data_append, Array.toList_append, List.toList_toArray]
    have hlen1 : ctl.data.toList.length = mv3SwarMask1_64L.length := by
      change ctl.size = 64; exact hctlSz
    rw [List.zipWith_append hlen1]; rfl
  have ha65_dec : decodeScriptNum a65 = Int.ofNat (decodeNatLE a64) := by
    have hba : a65 = ByteArray.mk a64.toArray ++ ByteArray.mk #[0x00] := by
      apply ba_ext; apply Array.toList_inj.mp
      simp [a65, ba_data_append, Array.toList_append]
    rw [hba, decodeScriptNum_append_zeroByte]
  have ha64_lt : decodeNatLE a64 < 256 ^ 64 := by
    have h := decodeNatLE_lt_256_pow a64; rw [ha64Len] at h; exact h
  have ha64_fits : FitsNum (Int.ofNat (decodeNatLE a64)) :=
    fitsNum_of_natAbs_lt _ 64 (by decide) ha64_lt
  have h3len : mv3SwarThree_64L.length = 64 := by decide
  have hnc : ∀ i (hi : i < a64.length), (a64[i]'hi).toNat + (mv3SwarThree_64L[i]'(by omega)).toNat < 256 := by
    intro i hi
    have hi64 : i < 64 := by omega
    by_cases hev : i % 2 = 0
    · let k := i / 2
      have hk : k < 32 := by omega
      have hik : i = 2 * k := by omega
      have ha_eq : a64[i]'hi = (ctl.data.toList[2 * k]'(by change 2 * k < ctl.size; omega)) &&& 0x0f := by
        have h1 : a64[i]'hi = a64[2 * k]'(by omega) := by congr 1
        rw [h1]; simp only [a64, List.getElem_zipWith, mv3_swar_mask1_even k hk]
      have ht_eq : mv3SwarThree_64L[i]'(by omega) = 0x03 := by
        have h1 : mv3SwarThree_64L[i]'(by omega) = mv3SwarThree_64L[2 * k]'(by omega) := by congr 1
        rw [h1]; exact mv3_swar_three_even k hk
      rw [ha_eq, ht_eq]
      have hle := mv3_u8_and_0f_le (ctl.data.toList[2 * k]'(by change 2 * k < ctl.size; omega))
      change _ + 3 < 256; omega
    · let k := i / 2
      have hk : k < 32 := by omega
      have hik : i = 2 * k + 1 := by omega
      have ha_eq : a64[i]'hi = (ctl.data.toList[2 * k + 1]'(by change 2 * k + 1 < ctl.size; omega)) &&& 0xfc := by
        have h1 : a64[i]'hi = a64[2 * k + 1]'(by omega) := by congr 1
        rw [h1]; simp only [a64, List.getElem_zipWith, mv3_swar_mask1_odd k hk]
      have ht_eq : mv3SwarThree_64L[i]'(by omega) = 0x00 := by
        have h1 : mv3SwarThree_64L[i]'(by omega) = mv3SwarThree_64L[2 * k + 1]'(by omega) := by congr 1
        rw [h1]; exact mv3_swar_three_odd k hk
      rw [ha_eq, ht_eq]
      have hle := mv3_u8_and_fc_le (ctl.data.toList[2 * k + 1]'(by change 2 * k + 1 < ctl.size; omega))
      change _ + 0 < 256; omega
  have hsum_eq : Int.ofNat (decodeNatLE a64) + Int.ofNat mv3SwarM * 3 = Int.ofNat (decodeNatLE b64) := by
    rw [mv3Swar_three_eq]
    change Int.ofNat (decodeNatLE a64 + decodeNatLE mv3SwarThree_64L) = Int.ofNat (decodeNatLE b64)
    rw [mv3_decodeNatLE_add_noCarry a64 mv3SwarThree_64L (by rw [ha64Len]; decide) hnc]
  have hb64_lt : decodeNatLE b64 < 256 ^ 64 := by
    have h := decodeNatLE_lt_256_pow b64; rw [hb64Len] at h; exact h
  have hb64_fits : FitsNum (Int.ofNat (decodeNatLE b64)) :=
    fitsNum_of_natAbs_lt _ 64 (by decide) hb64_lt
  have hb65_pad : padScriptNum (encodeScriptNum (Int.ofNat (decodeNatLE b64))) 65 = some b65 := by
    have h := mv3_padScriptNum_encode_of_list b64
    rw [hb64Len] at h; exact h
  have hb65Sz : b65.size = 65 := by
    change (b64 ++ [0x00]).toArray.size = 65; simp [hb64Len]
  have hc65_eq : zipBytes (· &&& ·) b65 mv3SwarMask2 = some c65 := by
    rw [mv3_zipBytes_eq _ b65 mv3SwarMask2 (by omega)]
    congr 1; apply ba_ext; apply Array.toList_inj.mp
    simp only [b65, mv3SwarMask2, c65, c64, List.toList_toArray]
    have hlen1 : b64.length = mv3SwarMask2_64L.length := by rw [hb64Len]; decide
    rw [List.zipWith_append hlen1]; rfl
  have hc65_dec : decodeScriptNum c65 = Int.ofNat (decodeNatLE c64) := by
    have hba : c65 = ByteArray.mk c64.toArray ++ ByteArray.mk #[0x00] := by
      apply ba_ext; apply Array.toList_inj.mp
      simp [c65, ba_data_append, Array.toList_append]
    rw [hba, decodeScriptNum_append_zeroByte]
  have hc64_lt : decodeNatLE c64 < 256 ^ 64 := by
    have h := decodeNatLE_lt_256_pow c64; rw [hc64Len] at h; exact h
  have hc64_fits : FitsNum (Int.ofNat (decodeNatLE c64)) :=
    fitsNum_of_natAbs_lt _ 64 (by decide) hc64_lt
  -- Symbolic execution of ops 0..27 (52 steps) to reach `ip = 28` (`OP_VERIFY`)
  let st0 : VmState := {
    ops := mv3ProgCtlCheck_ops, ip := 0, codeSep := 0, stack := ctl :: rest,
    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := idx, cfg := cfg, error := none }
  let st3 : VmState := { st0 with ip := 3, stack := mv3SwarM2 :: ctl65 :: rest }
  have hPre3 : RunsTo 3 st0 st3 := by
    dsimp only [st0, st3]
    apply rt_cast_cost (by decide : 1 + (1 + (1 + 0)) = 3)
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg rfl (by decide) rfl (by decide) (by decide)
    apply rt_cat hcfg rfl (by decide) rfl (by rw [ba_data_append, Array.size_append]; change ctl.size + 1 ≤ 10000; omega)
    apply rt_push (.direct 2) (ByteArray.mk #[0x01, 0x00]) hcfg rfl (by decide) rfl (by decide) (by decide)
    exact runsTo_refl _
  have hBegin : RunsTo 1 st3 { st3 with ip := 4, controlStack := [.loop 3 false] } := by
    apply runsTo_step_eq _ _ .opBegin rfl (by dsimp [st3, st0]; decide) rfl
    unfold stepOne; simp [st3, st0, executionIsActive]
  -- Helper for 1 iteration of the 6-op doubling loop (ops 4..9)
  have hLoopStep : ∀ (cur : ByteArray) (n : Nat) (hcurSz : cur.size = n) (h2le : 2 * n ≤ 64),
      RunsTo 6
        { st0 with ip := 4, stack := cur :: ctl65 :: rest, controlStack := [.loop 3 false] }
        { st0 with
          ip := (if 2 * n = 64 then 10 else 4),
          stack := (cur ++ cur) :: ctl65 :: rest,
          controlStack := (if 2 * n = 64 then [] else [.loop 3 false]) } := by
    intro cur n hcurSz h2le
    have hactL : executionIsActive [.loop 3 false] = true := rfl
    have hcatSz : (cur ++ cur).size = 2 * n := by
      change (cur ++ cur).data.size = 2 * n; rw [ba_data_append, Array.size_append]; change cur.size + cur.size = 2 * n; omega
    have hPre9 : RunsTo 5
        { st0 with ip := 4, stack := cur :: ctl65 :: rest, controlStack := [.loop 3 false] }
        { st0 with
          ip := 9,
          stack := encodeBool (Int.ofNat (2 * n) == 64) :: (cur ++ cur) :: ctl65 :: rest,
          controlStack := [.loop 3 false] } := by
      dsimp only [st0]
      apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + 0)))) = 5)
      apply rt_dup hactL (by decide) rfl
      apply rt_cat hcfg hactL (by decide) rfl (by rw [ba_data_append, Array.size_append]; change cur.size + cur.size ≤ 10000; omega)
      apply rt_size hactL (by decide) rfl
      rw [show (cur ++ cur).data.size = 2 * n from hcatSz]
      apply rt_push (.direct 1) (ByteArray.mk #[0x40]) hcfg hactL (by decide) rfl (by decide) (by decide)
      rw [mv3_64_bytes]
      apply rt_numEq hcfg hactL (by decide) rfl (fitsNum_small (2 * n) (by omega)) (fitsNum_small 64 (by decide))
      exact runsTo_refl _
    have hUntil : RunsTo 1
        { st0 with
          ip := 9,
          stack := encodeBool (Int.ofNat (2 * n) == 64) :: (cur ++ cur) :: ctl65 :: rest,
          controlStack := [.loop 3 false] }
        { st0 with
          ip := (if 2 * n = 64 then 10 else 4),
          stack := (cur ++ cur) :: ctl65 :: rest,
          controlStack := (if 2 * n = 64 then [] else [.loop 3 false]) } := by
      apply runsTo_step_eq _ _ .opUntil rfl (by dsimp [st0]; decide) rfl
      unfold stepOne
      by_cases h64 : 2 * n = 64
      · simp [st0, h64, executionIsActive, encodeBool, toBool, toBoolBytes]
      · have hne : (Int.ofNat (2 * n) == 64) = false := by simp; omega
        have htb : toBoolBytes ByteArray.empty.data.toList = false := rfl
        rw [hne]; simp [st0, h64, executionIsActive, encodeBool, toBool, htb]
    exact runsTo_trans hPre9 hUntil
  have hl1 := hLoopStep mv3SwarM2 2 (by decide) (by decide)
  have hl2 := hLoopStep mv3SwarM4 4 (by decide) (by decide)
  have hl3 := hLoopStep mv3SwarM8 8 (by decide) (by decide)
  have hl4 := hLoopStep mv3SwarM16 16 (by decide) (by decide)
  have hl5 := hLoopStep mv3SwarM32 32 (by decide) (by decide)
  simp only [show (2 * 2 = 64) ↔ False by decide, show (2 * 4 = 64) ↔ False by decide,
             show (2 * 8 = 64) ↔ False by decide, show (2 * 16 = 64) ↔ False by decide,
             show (2 * 32 = 64) ↔ True by decide, ↓reduceIte] at hl1 hl2 hl3 hl4 hl5
  have hLoopAll : RunsTo 30
      { st3 with ip := 4, controlStack := [.loop 3 false] }
      { st0 with ip := 10, stack := mv3SwarM64 :: ctl65 :: rest } :=
    runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hl1 hl2) hl3) hl4) hl5
  -- Now ops 10..27 (18 steps)
  let st10 : VmState := { st0 with ip := 10, stack := mv3SwarM64 :: ctl65 :: rest }
  let st28 : VmState := { st0 with ip := 28, stack := encodeBool (Int.ofNat (decodeNatLE c64) == 0) :: rest }
  have hStepTuck : RunsTo 1
      { st0 with ip := 11, stack := encodeScriptNum (Int.ofNat mv3SwarM) :: ctl65 :: rest }
      { st0 with ip := 12, stack := encodeScriptNum (Int.ofNat mv3SwarM) :: ctl65 :: encodeScriptNum (Int.ofNat mv3SwarM) :: rest } := by
    apply runsTo_step_eq _ _ .opTuck rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive; simp [st0, executionIsActive]
  have hStepAnd1 : RunsTo 1
      { st0 with ip := 14, stack := mv3SwarMask1 :: ctl65 :: encodeScriptNum (Int.ofNat mv3SwarM) :: rest }
      { st0 with ip := 15, stack := a65 :: encodeScriptNum (Int.ofNat mv3SwarM) :: rest } := by
    apply runsTo_step_eq _ _ .opAnd rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive; simp [st0, executionIsActive, ha65_eq]
  have hStepAnd2 : RunsTo 1
      { st0 with ip := 25, stack := mv3SwarMask2 :: b65 :: rest }
      { st0 with ip := 26, stack := c65 :: rest } := by
    apply runsTo_step_eq _ _ .opAnd rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive; simp [st0, executionIsActive, hc65_eq]
  have h10_11 : RunsTo 1 st10 { st0 with ip := 11, stack := encodeScriptNum (Int.ofNat mv3SwarM) :: ctl65 :: rest } := by
    dsimp only [st10, st0]
    apply rt_cast_cost (by decide : 1 + 0 = 1)
    apply rt_bin2num hcfg rfl (by decide) rfl (by decide) (by rw [mv3SwarM64_decode]; exact mv3SwarM_fits)
    rw [mv3SwarM64_decode]; exact runsTo_refl _
  have h12_14 : RunsTo 2
      { st0 with ip := 12, stack := encodeScriptNum (Int.ofNat mv3SwarM) :: ctl65 :: encodeScriptNum (Int.ofNat mv3SwarM) :: rest }
      { st0 with ip := 14, stack := mv3SwarMask1 :: ctl65 :: encodeScriptNum (Int.ofNat mv3SwarM) :: rest } := by
    dsimp only [st0]
    apply rt_cast_cost (by decide : 1 + (1 + 0) = 2)
    apply rt_push (.direct 3) (ByteArray.mk #[0x0f, 0xfc, 0x00]) hcfg rfl (by decide) rfl (by decide) (by decide)
    rw [mv3_64527_bytes]
    apply rt_mul hcfg rfl (by decide) rfl mv3SwarM_fits (fitsNum_small 64527 (by decide)) mv3Swar_mask1_fits
    rw [show Int.ofNat mv3SwarM * Int.ofNat 64527 = Int.ofNat mv3SwarM * 64527 from rfl, mv3Swar_enc_mask1]
    exact runsTo_refl _
  have h15_25 : RunsTo 10
      { st0 with ip := 15, stack := a65 :: encodeScriptNum (Int.ofNat mv3SwarM) :: rest }
      { st0 with ip := 25, stack := mv3SwarMask2 :: b65 :: rest } := by
    dsimp only [st0]
    apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))) = 10)
    apply rt_bin2num hcfg rfl (by decide) rfl (by change (a64 ++ [0x00]).toArray.size ≤ 10000; simp [ha64Len])
      (by rw [ha65_dec]; exact ha64_fits)
    rw [ha65_dec]
    apply rt_over rfl (by decide) rfl
    apply rt_smallInt 3 rfl (by decide) rfl
    apply rt_mul hcfg rfl (by decide) rfl mv3SwarM_fits (fitsNum_small 3 (by decide)) mv3Swar_three_fits
    apply rt_add hcfg rfl (by decide) rfl ha64_fits mv3Swar_three_fits (by rw [hsum_eq]; exact hb64_fits)
    rw [hsum_eq]
    apply rt_push (.direct 1) (ByteArray.mk #[0x41]) hcfg rfl (by decide) rfl (by decide) (by decide)
    rw [mv3_65_bytes]
    apply rt_num2bin hcfg rfl (by decide) rfl (fitsNum_small 65 (by decide)) (by decide) hb64_fits hb65_pad
    apply rt_swap rfl (by decide) rfl
    apply rt_push (.direct 3) (ByteArray.mk #[0x10, 0xfc, 0x00]) hcfg rfl (by decide) rfl (by decide) (by decide)
    rw [mv3_64528_bytes]
    apply rt_mul hcfg rfl (by decide) rfl mv3SwarM_fits (fitsNum_small 64528 (by decide)) mv3Swar_mask2_fits
    rw [show Int.ofNat mv3SwarM * Int.ofNat 64528 = Int.ofNat mv3SwarM * 64528 from rfl, mv3Swar_enc_mask2]
    exact runsTo_refl _
  have h26_28 : RunsTo 2 { st0 with ip := 26, stack := c65 :: rest } st28 := by
    dsimp only [st28, st0]
    apply rt_cast_cost (by decide : 1 + (1 + 0) = 2)
    apply rt_bin2num hcfg rfl (by decide) rfl (by change (c64 ++ [0x00]).toArray.size ≤ 10000; simp [hc64Len])
      (by rw [hc65_dec]; exact hc64_fits)
    rw [hc65_dec]
    apply rt_not hcfg rfl (by decide) rfl hc64_fits
    rw [show encodeScriptNum (if (Int.ofNat (decodeNatLE c64) == 0) = true then 1 else 0) =
             encodeBool (Int.ofNat (decodeNatLE c64) == 0) from by
        cases (Int.ofNat (decodeNatLE c64) == 0)
        · rfl
        · exact encodeScriptNum_of_pos_bytes 1 [1] (encodeBool true) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact runsTo_refl _
  have hPre52 : RunsTo 52 st0 st28 :=
    runsTo_trans (runsTo_trans (runsTo_trans hPre3 hBegin) hLoopAll)
      (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h10_11 hStepTuck) h12_14) hStepAnd1) h15_25)
        (runsTo_trans hStepAnd2 h26_28))
  have hfin28 : fin = runLoop (fuel - 52) st28 := by
    change runLoop fuel st0 = _
    have hp := hPre52 (fuel - 52)
    rw [show 52 + (fuel - 52) = fuel by omega] at hp
    exact hp
  -- Equivalence: `decodeNatLE c64 = 0 ↔ mv3ProgCtlValid ctl`
  have hget_eq : ∀ j (hj : j < ctl.size), ctl.get! j = ctl.data[j]'hj := by
    intro j hj
    change ctl.data.getD j 0 = ctl.data[j]'hj
    simp [Array.getD, show j < ctl.data.size from hj]
  have hc64_iff_valid : decodeNatLE c64 = 0 ↔ mv3ProgCtlValid ctl := by
    rw [mv3_decodeNatLE_eq_zero_iff c64]
    constructor
    · intro hall
      refine ⟨hctlSz, fun k hk => ?_⟩
      have hev0 : c64[2 * k]'(by omega) = 0x00 := hall (2 * k) (by omega)
      have hodd0 : c64[2 * k + 1]'(by omega) = 0x00 := hall (2 * k + 1) (by omega)
      simp only [c64, b64, a64, List.getElem_zipWith,
                 mv3_swar_mask1_even k hk, mv3_swar_three_even k hk, mv3_swar_mask2_even k hk,
                 mv3_swar_mask1_odd k hk, mv3_swar_three_odd k hk, mv3_swar_mask2_odd k hk] at hev0 hodd0
      have hlo : (ctl.data[2 * k]'(by change 2 * k < ctl.size; omega)).toNat % 16 ≤ 12 :=
        (mv3_swar_even_iff _).mp (by simpa using hev0)
      have hhi : (ctl.data[2 * k + 1]'(by change 2 * k + 1 < ctl.size; omega)).toNat < 4 :=
        (mv3_swar_odd_iff _).mp (by simpa using hodd0)
      unfold mv3ProgCtlWordValid; dsimp only
      rw [hget_eq (2 * k) (by omega), hget_eq (2 * k + 1) (by omega)]
      have hloLt : (ctl.data[2 * k]'(by change 2 * k < ctl.size; omega)).toNat < 256 :=
        (ctl.data[2 * k]'(by change 2 * k < ctl.size; omega)).toNat_lt
      omega
    · intro ⟨_, hval⟩ i hi
      have hi64 : i < 64 := by omega
      let k := i / 2
      have hk : k < 32 := by omega
      have hvk := hval k hk
      unfold mv3ProgCtlWordValid at hvk; dsimp only at hvk
      rw [hget_eq (2 * k) (by omega), hget_eq (2 * k + 1) (by omega)] at hvk
      have hloLt : (ctl.data[2 * k]'(by change 2 * k < ctl.size; omega)).toNat < 256 :=
        (ctl.data[2 * k]'(by change 2 * k < ctl.size; omega)).toNat_lt
      have hlo : (ctl.data[2 * k]'(by change 2 * k < ctl.size; omega)).toNat % 16 ≤ 12 := by omega
      have hhi : (ctl.data[2 * k + 1]'(by change 2 * k + 1 < ctl.size; omega)).toNat < 4 := by omega
      by_cases hev : i % 2 = 0
      · have hik : i = 2 * k := by omega
        have h1 : c64[i]'hi = c64[2 * k]'(by omega) := by congr 1
        rw [h1]
        simp only [c64, b64, a64, List.getElem_zipWith,
                   mv3_swar_mask1_even k hk, mv3_swar_three_even k hk, mv3_swar_mask2_even k hk]
        exact (mv3_swar_even_iff _).mpr hlo
      · have hik : i = 2 * k + 1 := by omega
        have h1 : c64[i]'hi = c64[2 * k + 1]'(by omega) := by congr 1
        rw [h1]
        simp only [c64, b64, a64, List.getElem_zipWith,
                   mv3_swar_mask1_odd k hk, mv3_swar_three_odd k hk, mv3_swar_mask2_odd k hk]
        simpa using (mv3_swar_odd_iff _).mpr hhi
  -- Finish bidirectional `iff` on `opVerify` at `ip = 28`
  constructor
  · intro ⟨hok, _⟩
    rw [hfin28] at hok
    apply hc64_iff_valid.mp
    by_cases h0 : decodeNatLE c64 = 0
    · exact h0
    · have hbf : (Int.ofNat (decodeNatLE c64) == 0) = false := by simp; omega
      have hst28 : st28 = { st0 with ip := 28, stack := encodeBool false :: rest } := by
        dsimp only [st28]; rw [hbf]
      rw [hst28] at hok
      obtain ⟨f', _, hstep⟩ := runLoop_step_of_ok hok rfl (by decide : 28 < mv3ProgCtlCheck_ops.size)
      rw [hstep] at hok
      have hfail : stepOne { st0 with ip := 28, stack := encodeBool false :: rest } .opVerify =
          fail { st0 with ip := 28, stack := encodeBool false :: rest } .failedVerify := by
        unfold stepOne stepActive
        have htb : toBool (encodeBool false) = false := rfl
        simp [st0, executionIsActive, htb]
      change (runLoop f' (stepOne _ .opVerify)).error = none at hok
      rw [hfail] at hok
      have herr : runLoop f' (fail { st0 with ip := 28, stack := encodeBool false :: rest } .failedVerify) =
          fail { st0 with ip := 28, stack := encodeBool false :: rest } .failedVerify := by
        cases f' <;> simp [runLoop, fail]
      rw [herr] at hok; simp [fail] at hok
  · intro hvalid
    have h0 : decodeNatLE c64 = 0 := hc64_iff_valid.mpr hvalid
    have hbt : (Int.ofNat (decodeNatLE c64) == 0) = true := by simp [h0]
    have hStepVer : RunsTo 1 st28 { st0 with ip := 29, stack := rest } := by
      dsimp only [st28]; rw [hbt]
      exact step1_verify { st0 with ip := 28, stack := encodeBool true :: rest }
        (encodeBool true) rest rfl rfl (by dsimp [st0]; decide) rfl rfl (by decide)
    have hFull53 : RunsTo 53 st0 { st0 with ip := 29, stack := rest } :=
      runsTo_trans hPre52 hStepVer
    have hfin53 : fin = runLoop (fuel - 53) { st0 with ip := 29, stack := rest } := by
      change runLoop fuel st0 = _
      have hp := hFull53 (fuel - 53)
      rw [show 53 + (fuel - 53) = fuel by omega] at hp
      exact hp
    rw [hfin53, runLoop_halt_end _ _ rfl rfl (by dsimp [st0]; decide)]
    exact ⟨rfl, rfl⟩

/-! ## Section 4: Compositional `FnSpec` Combinators for `MiniVmV3CertDag` -/

/-- Lift `slRun_full_sound` directly to `FnSpec` over `HasMiniVmV3Table`. -/
theorem mv3FnSpec_of_sl {ora : M2CalleeOracle} {ops : Array Opcode}
    (hora : ∀ fn cfg, HasMiniVmV3Table fn → OkCfg cfg → OracleSound fn cfg ora) :
    FnSpec ops (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ fnOut = fn ∧
      m2ExecSl ora ops tx idx sin alt = some (sout, altOut, cost)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, hfn, hrun⟩
  rw [hfn]
  exact slRun_full_sound hcfg (hora fn cfg htbl hcfg) hact hrun

/-- Lift `m2Exec_sound` directly to `FnSpec` over `HasMiniVmV3Table`. -/
theorem mv3FnSpec_of_cf {ora : Nat → M2CalleeOracle} {ops : Array Opcode}
    (hora : ∀ fuel fn cfg, HasMiniVmV3Table fn → OkCfg cfg → OracleSound fn cfg (ora fuel)) :
    FnSpec ops (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ fnOut = fn ∧
      ∃ fuel, m2ExecCF (ora fuel) ops fuel tx idx sin alt = some (sout, altOut, cost)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, hfn, fuel, hrun⟩
  rw [hfn]
  exact m2Exec_sound hcfg (hora fuel fn cfg htbl hcfg) hrun cs ctrl hact

end CashVM.MiniVmV3Cert
