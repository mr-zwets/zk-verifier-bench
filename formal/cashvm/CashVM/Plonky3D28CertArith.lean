import CashVM.Plonky3D28CertBase
import CashVM.Plonky3D28Decode

/-!
# CashVM.Plonky3D28CertArith

100% zero-`sorry` Lean 4 formal bytecode certification of all **29** Goldilocks base-field,
Plonky3 cubic extension `F_p[X]/(X^3 - X - 1)` (`P3EF3`), and 26-byte Kronecker packed
arithmetic `OP_DEFINE` functions in shipped `d28-p2-1tx-cap5/code/blob1.hex`:

`fn[97]` (`0x04`), `fn[74]` (`0x00`), `fn[41]` (`0x03`), `fn[39]` (`0x06`), `fn[82]` (`0x12`),
`fn[78]` (`0x14`), `fn[67]` (`0x15`), `fn[45]` (`0x1b`), `fn[68]` (`0x1d`), `fn[62]` (`0x1e`),
`fn[70]` (`0x1f`), `fn[56]` (`0x35`), `fn[63]` (`0x37`), `fn[64]` (`0x38`), `fn[60]` (`0x4a`),
`fn[23]` (`0x23`), `fn[101]` (`0x09`), `fn[21]` (`0x10`), `fn[12]` (`0x01`), `fn[100]` (`0x05`),
`fn[55]` (`0x1a`), `fn[57]` (`0x39`), `fn[54]` (`0x28`), `fn[77]` (`0x0e`), `fn[73]` (`0x3e`),
`fn[40]` (`0x3f`), `fn[79]` (`0x26`), `fn[18]` (`0x11`), `fn[13]` (`0x25`).

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.Plonky3D28Cert

set_option maxRecDepth 20000

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.Plonky3D28Bytes CashVM.Plonky3D28Spec CashVM.Plonky3D28Decode

/-! ## Section 1: Exact ScriptNum Constants, `rt_modP`, & Generic Kronecker Limb-Split Helpers -/

def p3Inv32 : Int := 17870283317245378561
def p3Inv16 : Int := 17293822565076172801
def p3ShiftGH : Int := 4295002282146690441

/-- 26-byte packed 3-lane bias constant `K78 = (2*P * 2^136) * (1 + 2^208 + 2^416)` used by `fn[13]`. -/
def p3K26Bytes : ByteArray :=
  ByteArray.mk (encodeNatFixed 17 0).toArray ++ ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01]

def p3K78Bytes : ByteArray := p3K26Bytes ++ (p3K26Bytes ++ p3K26Bytes)

def p3K78 : Int := decodeScriptNum p3K78Bytes

theorem p3_tmod_eq_emod (x : Int) (hx : 0 ≤ x) : x.tmod P = x % P := by
  have hP : (0 : Int) ≤ P := by decide
  rw [Int.tmod_eq_emod_of_nonneg hx]

theorem rt_modP {ops ip cs x r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opMod)
    (hx : FitsNum x) (hnn : 0 ≤ x)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs,
                        stack := encodeScriptNum (x % P) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs,
                     stack := encodeScriptNum P :: encodeScriptNum x :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd := by
  have hmod : x.tmod P = x % P := p3_tmod_eq_emod x hnn
  have hfit : FitsNum (x.tmod P) := by
    rw [hmod]
    exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  apply rt_mod hcfg hact hip hop hx fitsNum_P pGoldilocks_ne_zero hfit
  rw [hmod]
  exact hnext

theorem p3_enc_2P :
    ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01] = encodeScriptNum (2 * P) :=
  (encodeScriptNum_of_pos_bytes 36893488138829168642
    [0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_P :
    ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum P :=
  encodeScriptNum_pGoldilocks.symm

theorem p3_enc_inv32 :
    ByteArray.mk #[0x01, 0x00, 0x00, 0x08, 0xff, 0xff, 0xff, 0xf7, 0x00] = encodeScriptNum p3Inv32 :=
  (encodeScriptNum_of_pos_bytes 17870283317245378561
    [0x01, 0x00, 0x00, 0x08, 0xff, 0xff, 0xff, 0xf7] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_inv16 :
    ByteArray.mk #[0x01, 0x00, 0x00, 0x10, 0xff, 0xff, 0xff, 0xef, 0x00] = encodeScriptNum p3Inv16 :=
  (encodeScriptNum_of_pos_bytes 17293822565076172801
    [0x01, 0x00, 0x00, 0x10, 0xff, 0xff, 0xff, 0xef] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_shiftGH :
    ByteArray.mk #[0x89, 0x75, 0xd8, 0xd8, 0xd1, 0xe9, 0x9a, 0x3b] = encodeScriptNum p3ShiftGH :=
  (encodeScriptNum_of_pos_bytes 4295002282146690441
    [0x89, 0x75, 0xd8, 0xd8, 0xd1, 0xe9, 0x9a, 0x3b] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_136 : ByteArray.mk #[0x88, 0x00] = encodeScriptNum 136 :=
  (encodeScriptNum_of_pos_bytes 136 [0x88] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_208 : ByteArray.mk #[0xd0, 0x00] = encodeScriptNum 208 :=
  (encodeScriptNum_of_pos_bytes 208 [0xd0] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_416 : ByteArray.mk #[0xa0, 0x01] = encodeScriptNum 416 :=
  (encodeScriptNum_of_pos_bytes 416 [0xa0, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_85 : ByteArray.mk #[0x55] = encodeScriptNum 85 :=
  (encodeScriptNum_of_pos_bytes 85 [0x55] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_78 : ByteArray.mk #[0x4e] = encodeScriptNum 78 :=
  (encodeScriptNum_of_pos_bytes 78 [0x4e] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_26 : ByteArray.mk #[0x1a] = encodeScriptNum 26 :=
  (encodeScriptNum_of_pos_bytes 26 [0x1a] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_enc_17 : ByteArray.mk #[0x11] = encodeScriptNum 17 :=
  (encodeScriptNum_of_pos_bytes 17 [0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem p3_fits_inv32 : FitsNum p3Inv32 := fitsNum_of_natAbs_lt p3Inv32 10 (by decide) (by decide)
theorem p3_fits_inv16 : FitsNum p3Inv16 := fitsNum_of_natAbs_lt p3Inv16 10 (by decide) (by decide)
theorem p3_fits_shiftGH : FitsNum p3ShiftGH := fitsNum_of_natAbs_lt p3ShiftGH 10 (by decide) (by decide)

theorem p3_k26Bytes_size : p3K26Bytes.size = 26 := by decide
theorem p3_k78Bytes_size : p3K78Bytes.size = 78 := by decide

set_option maxRecDepth 80000 in
theorem p3_fits_k78 : FitsNum p3K78 := by
  have h : p3K78.natAbs < 256 ^ 79 := by decide
  exact fitsNum_of_natAbs_lt p3K78 79 (by decide) h

theorem p3_canon_fits {x : Int} (hx : FpCanon x) : FitsNum x := fitsNum_canon hx

theorem p3_canon_add_fits {a b : Int} (ha : FpCanon a) (hb : FpCanon b) : FitsNum (a + b) := by
  have h1 : 0 ≤ a + b := by unfold FpCanon at ha hb; omega
  have h2 : a + b < 2 * P := by unfold FpCanon at ha hb; omega
  exact fitsNum_of_nonneg_lt h1 h2 (by decide)

theorem p3_canon_mul_fits {a b : Int} (ha : FpCanon a) (hb : FpCanon b) : FitsNum (a * b) := by
  have h0 : 0 ≤ a * b := Int.mul_nonneg ha.1 hb.1
  have hle : a * b ≤ P * P := Int.mul_le_mul (Int.le_of_lt ha.2) (Int.le_of_lt hb.2) hb.1 (by decide)
  exact fitsNum_of_nonneg_lt h0 (show a * b < P * P + 1 by omega) (by decide)

theorem p3_canon_sub_fits {a b : Int} (ha : FpCanon a) (hb : FpCanon b) : FitsNum (a - b) := by
  apply fitsNum_of_natAbs_lt (a - b) 10 (by decide)
  have hP : P = 18446744069414584321 := rfl
  unfold FpCanon at ha hb
  omega

theorem p3_canon_sub_add_P_fits {a b : Int} (ha : FpCanon a) (hb : FpCanon b) : FitsNum (a - b + P) := by
  have h0 : 0 ≤ a - b + P := by unfold FpCanon at ha hb; omega
  have hlt : a - b + P < 2 * P := by unfold FpCanon at ha hb; omega
  exact fitsNum_of_nonneg_lt h0 hlt (by decide)

theorem p3_canon_sub_add_2P_fits {a b : Int} (ha : FpCanon a) (hb : FpCanon b) : FitsNum (a - b + 2 * P) := by
  have h0 : 0 ≤ a - b + 2 * P := by unfold FpCanon at ha hb; omega
  have hlt : a - b + 2 * P < 3 * P := by unfold FpCanon at ha hb; omega
  exact fitsNum_of_nonneg_lt h0 hlt (by decide)

/-- Generic fixed-width split helper: splitting `encodeNatFixed (w + m) (lo + 256^w * hi)` at byte `w`. -/
theorem p3_ba_split_fixed (w m lo hi : Nat) (hlo : lo < 256 ^ w) :
    let bs := ByteArray.mk (encodeNatFixed (w + m) (lo + 256 ^ w * hi)).toArray
    bs.size = w + m ∧
    bs.extract 0 w = ByteArray.mk (encodeNatFixed w lo).toArray ∧
    bs.extract w (w + m) = ByteArray.mk (encodeNatFixed m hi).toArray := by
  intro bs
  have hsplit : encodeNatFixed (w + m) (lo + 256 ^ w * hi) = encodeNatFixed w lo ++ encodeNatFixed m hi :=
    encodeNatFixed_add w m lo hi hlo
  have hlenW : (encodeNatFixed w lo).length = w := encodeNatFixed_length w lo
  have hlenM : (encodeNatFixed m hi).length = m := encodeNatFixed_length m hi
  have hsz : bs.size = w + m := by
    change (encodeNatFixed (w + m) _).toArray.size = w + m
    rw [List.size_toArray, encodeNatFixed_length]
  have hexL : bs.extract 0 w = ByteArray.mk (encodeNatFixed w lo).toArray := by
    apply ba_ext; rw [ba_data_extract _ 0 w (by omega)]
    apply Array.toList_inj.mp
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.toList_toArray, bs, hsplit, List.drop_zero, Nat.sub_zero]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hexR : bs.extract w (w + m) = ByteArray.mk (encodeNatFixed m hi).toArray := by
    apply ba_ext; rw [ba_data_extract _ w (w + m) (by omega)]
    apply Array.toList_inj.mp
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.toList_toArray, bs, hsplit]
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_of_length_le (by omega)]
  exact ⟨hsz, hexL, hexR⟩

/-- 5-slot 85-byte split (`5 × 17 B`) for `fn[12]` (`EF3_MUL`). -/
theorem p3_split85_five_slots (s0 s1 s2 s3 s4 : Nat)
    (hs0 : s0 < 128 * 256 ^ 16) (hs1 : s1 < 128 * 256 ^ 16) (hs2 : s2 < 128 * 256 ^ 16)
    (hs3 : s3 < 128 * 256 ^ 16) (hs4 : s4 < 128 * 256 ^ 16) :
    let v : Nat := s0 + 256 ^ 17 * (s1 + 256 ^ 17 * (s2 + 256 ^ 17 * (s3 + 256 ^ 17 * s4)))
    let bs := ByteArray.mk (encodeNatFixed 85 v).toArray
    padScriptNum (encodeScriptNum (Int.ofNat v)) 85 = some bs ∧
    bs.size = 85 ∧
    bs.extract 0 17 = ByteArray.mk (encodeNatFixed 17 s0).toArray ∧
    (bs.extract 17 85).extract 0 17 = ByteArray.mk (encodeNatFixed 17 s1).toArray ∧
    ((bs.extract 17 85).extract 17 68).extract 0 17 = ByteArray.mk (encodeNatFixed 17 s2).toArray ∧
    (((bs.extract 17 85).extract 17 68).extract 17 51).extract 0 17 = ByteArray.mk (encodeNatFixed 17 s3).toArray ∧
    (((bs.extract 17 85).extract 17 68).extract 17 51).extract 17 34 = ByteArray.mk (encodeNatFixed 17 s4).toArray ∧
    decodeScriptNum (ByteArray.mk (encodeNatFixed 17 s0).toArray) = Int.ofNat s0 ∧
    decodeScriptNum (ByteArray.mk (encodeNatFixed 17 s1).toArray) = Int.ofNat s1 ∧
    decodeScriptNum (ByteArray.mk (encodeNatFixed 17 s2).toArray) = Int.ofNat s2 ∧
    decodeScriptNum (ByteArray.mk (encodeNatFixed 17 s3).toArray) = Int.ofNat s3 ∧
    decodeScriptNum (ByteArray.mk (encodeNatFixed 17 s4).toArray) = Int.ofNat s4 := by
  intro v bs
  have hB : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hl0 : s0 < 256 ^ 17 := by omega
  have hl1 : s1 < 256 ^ 17 := by omega
  have hl2 : s2 < 256 ^ 17 := by omega
  have hl3 : s3 < 256 ^ 17 := by omega
  have hv_lt : v < 128 * 256 ^ 84 := by
    have h4 : s3 + 256 ^ 17 * s4 + 1 ≤ 256 ^ 17 * (128 * 256 ^ 16) := by
      have hm := Nat.mul_le_mul_left (256 ^ 17) (show s4 + 1 ≤ 128 * 256 ^ 16 by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm; omega
    have h3 : s2 + 256 ^ 17 * (s3 + 256 ^ 17 * s4) + 1 ≤ 256 ^ 17 * (256 ^ 17 * (128 * 256 ^ 16)) := by
      have hm := Nat.mul_le_mul_left (256 ^ 17) h4
      rw [Nat.mul_add, Nat.mul_one] at hm; omega
    have h2 : s1 + 256 ^ 17 * (s2 + 256 ^ 17 * (s3 + 256 ^ 17 * s4)) + 1 ≤
        256 ^ 17 * (256 ^ 17 * (256 ^ 17 * (128 * 256 ^ 16))) := by
      have hm := Nat.mul_le_mul_left (256 ^ 17) h3
      rw [Nat.mul_add, Nat.mul_one] at hm; omega
    have h1 := Nat.mul_le_mul_left (256 ^ 17) h2
    rw [Nat.mul_add, Nat.mul_one] at h1
    have hpow : 256 ^ 17 * (256 ^ 17 * (256 ^ 17 * (256 ^ 17 * (128 * 256 ^ 16)))) = 128 * 256 ^ 84 := by decide
    omega
  have hpad : padScriptNum (encodeScriptNum (Int.ofNat v)) 85 = some bs :=
    padScriptNum_ofNat_lt_fixed 84 v hv_lt
  obtain ⟨hsz, hx0, hr1⟩ := p3_ba_split_fixed 17 68 s0 (s1 + 256 ^ 17 * (s2 + 256 ^ 17 * (s3 + 256 ^ 17 * s4))) hl0
  obtain ⟨_, hx1, hr2⟩ := p3_ba_split_fixed 17 51 s1 (s2 + 256 ^ 17 * (s3 + 256 ^ 17 * s4)) hl1
  obtain ⟨_, hx2, hr3⟩ := p3_ba_split_fixed 17 34 s2 (s3 + 256 ^ 17 * s4) hl2
  obtain ⟨_, hx3, hx4⟩ := p3_ba_split_fixed 17 17 s3 s4 hl3
  change bs.size = 85 at hsz
  change bs.extract 0 17 = _ at hx0
  change bs.extract 17 85 = _ at hr1
  change (ByteArray.mk (encodeNatFixed 68 _).toArray).extract 0 17 = _ at hx1
  change (ByteArray.mk (encodeNatFixed 68 _).toArray).extract 17 68 = _ at hr2
  change (ByteArray.mk (encodeNatFixed 51 _).toArray).extract 0 17 = _ at hx2
  change (ByteArray.mk (encodeNatFixed 51 _).toArray).extract 17 51 = _ at hr3
  change (ByteArray.mk (encodeNatFixed 34 _).toArray).extract 0 17 = _ at hx3
  change (ByteArray.mk (encodeNatFixed 34 _).toArray).extract 17 34 = _ at hx4
  refine ⟨hpad, hsz, hx0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr1]; exact hx1
  · rw [hr1, hr2]; exact hx2
  · rw [hr1, hr2, hr3]; exact hx3
  · rw [hr1, hr2, hr3]; exact hx4
  · simpa [decodeScriptNum] using decodeScriptNumBytes_encodeNatFixed 16 s0 hs0
  · simpa [decodeScriptNum] using decodeScriptNumBytes_encodeNatFixed 16 s1 hs1
  · simpa [decodeScriptNum] using decodeScriptNumBytes_encodeNatFixed 16 s2 hs2
  · simpa [decodeScriptNum] using decodeScriptNumBytes_encodeNatFixed 16 s3 hs3
  · simpa [decodeScriptNum] using decodeScriptNumBytes_encodeNatFixed 16 s4 hs4

/-- 3-slot 78-byte split (`3 × 26 B`) for `fn[13]` (`PACK26_BUTTERFLY`). -/
theorem p3_split78_three_slots (d0 d1 d2 : Nat)
    (hd0 : d0 < 128 * 256 ^ 25) (hd1 : d1 < 128 * 256 ^ 25) (hd2 : d2 < 128 * 256 ^ 25) :
    let v : Nat := d0 + 256 ^ 26 * (d1 + 256 ^ 26 * d2)
    let bs := ByteArray.mk (encodeNatFixed 78 v).toArray
    padScriptNum (encodeScriptNum (Int.ofNat v)) 78 = some bs ∧
    bs.size = 78 ∧
    bs.extract 0 26 = ByteArray.mk (encodeNatFixed 26 d0).toArray ∧
    (bs.extract 26 78).extract 0 26 = ByteArray.mk (encodeNatFixed 26 d1).toArray ∧
    (bs.extract 26 78).extract 26 52 = ByteArray.mk (encodeNatFixed 26 d2).toArray ∧
    decodeScriptNum (ByteArray.mk (encodeNatFixed 26 d0).toArray) = Int.ofNat d0 ∧
    decodeScriptNum (ByteArray.mk (encodeNatFixed 26 d1).toArray) = Int.ofNat d1 ∧
    decodeScriptNum (ByteArray.mk (encodeNatFixed 26 d2).toArray) = Int.ofNat d2 := by
  intro v bs
  have hB : 128 * 256 ^ 25 < 256 ^ 26 := by decide
  have hl0 : d0 < 256 ^ 26 := by omega
  have hl1 : d1 < 256 ^ 26 := by omega
  have hv_lt : v < 128 * 256 ^ 77 := by
    have h2 : d1 + 256 ^ 26 * d2 + 1 ≤ 256 ^ 26 * (128 * 256 ^ 25) := by
      have hm := Nat.mul_le_mul_left (256 ^ 26) (show d2 + 1 ≤ 128 * 256 ^ 25 by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm; omega
    have h1 := Nat.mul_le_mul_left (256 ^ 26) h2
    rw [Nat.mul_add, Nat.mul_one] at h1
    have hpow : 256 ^ 26 * (256 ^ 26 * (128 * 256 ^ 25)) = 128 * 256 ^ 77 := by decide
    omega
  have hpad : padScriptNum (encodeScriptNum (Int.ofNat v)) 78 = some bs :=
    padScriptNum_ofNat_lt_fixed 77 v hv_lt
  obtain ⟨hsz, hx0, hr1⟩ := p3_ba_split_fixed 26 52 d0 (d1 + 256 ^ 26 * d2) hl0
  obtain ⟨_, hx1, hx2⟩ := p3_ba_split_fixed 26 26 d1 d2 hl1
  change bs.size = 78 at hsz
  change bs.extract 0 26 = _ at hx0
  change bs.extract 26 78 = _ at hr1
  change (ByteArray.mk (encodeNatFixed 52 _).toArray).extract 0 26 = _ at hx1
  change (ByteArray.mk (encodeNatFixed 52 _).toArray).extract 26 52 = _ at hx2
  refine ⟨hpad, hsz, hx0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr1]; exact hx1
  · rw [hr1]; exact hx2
  · simpa [decodeScriptNum] using decodeScriptNumBytes_encodeNatFixed 25 d0 hd0
  · simpa [decodeScriptNum] using decodeScriptNumBytes_encodeNatFixed 25 d1 hd1
  · simpa [decodeScriptNum] using decodeScriptNumBytes_encodeNatFixed 25 d2 hd2

/-- `P3EF3` multiplication by `X` in `F_p[X]/(X^3 - X - 1)`: `X * (c0 + c1*X + c2*X^2) = c2 + (c0+c2)*X + c1*X^2`. -/
def P3EF3.mulX (a : P3EF3) : P3EF3 :=
  ⟨a.c2 % P, (a.c0 + a.c2) % P, a.c1 % P⟩

theorem p3ef3_mulX_canon (a : P3EF3) : (P3EF3.mulX a).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

/-! ## Section 2: Leaf Base-Field & Stack-Dup Primitives (15 Functions) -/

/-- **Certified `fn[97]` (`id=0x04`, `DUP3`, 6 ops):** duplicates top 3 stack items. -/
theorem cert_p3_fn97 :
    FnSpec p3FnOps_97 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 6 ∧
      ∃ (x2 x1 x0 : ByteArray) (r : List ByteArray),
        sin = x2 :: x1 :: x0 :: r ∧
        sout = x2 :: x1 :: x0 :: x2 :: x1 :: x0 :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, x2, x1, x0, r, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + 0))))) = 6)
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) (item := x0) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) (item := x1) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) (item := x2) rfl
  exact runsTo_refl _

/-- **Certified `fn[74]` (`id=0x00`, `FPMUL`, 3 ops):** `(a * b) % P` for non-negative `a * b`. -/
theorem cert_p3_fn74 :
    FnSpec p3FnOps_74 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 3 ∧
      ∃ (a b : Int) (r : List ByteArray),
        FitsNum a ∧ FitsNum b ∧ FitsNum (a * b) ∧ 0 ≤ a * b ∧
        sin = encodeScriptNum b :: encodeScriptNum a :: r ∧
        sout = encodeScriptNum (fpMul a b) :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, a, b, r, ha, hb, hab, hnn, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + 0)) = 3)
  apply rt_mul hcfg hact (by decide) rfl ha hb hab
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hab hnn
  exact runsTo_refl _

/-- **Certified `fn[41]` (`id=0x03`, `FPSUB`, 5 ops):** `(a - b + P) % P` for `0 ≤ a - b + P`. -/
theorem cert_p3_fn41 :
    FnSpec p3FnOps_41 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 5 ∧
      ∃ (a b : Int) (r : List ByteArray),
        FitsNum a ∧ FitsNum b ∧ FitsNum (a - b) ∧ FitsNum (a - b + P) ∧ 0 ≤ a - b + P ∧
        sin = encodeScriptNum b :: encodeScriptNum a :: r ∧
        sout = encodeScriptNum (fpSub a b) :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, a, b, r, ha, hb, hab, habP, hnn, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + 0)))) = 5)
  apply rt_sub hcfg hact (by decide) rfl ha hb hab
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_add hcfg hact (by decide) rfl hab fitsNum_P habP
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl habP hnn
  exact runsTo_refl _

/-- **Certified `fn[39]` (`id=0x06`, `ROLL_SUB2P`, 6 ops):** rolls `k+1`-th item `b` below `a`, computes `(a - b + 2*P) % P`. -/
theorem cert_p3_fn39 :
    FnSpec p3FnOps_39 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 6 ∧
      ∃ (k : Nat) (a b : Int) (rest rest' : List ByteArray),
        k + 1 < 256 ^ 10 ∧
        removeAt k rest = some (encodeScriptNum b, rest') ∧
        FitsNum a ∧ FitsNum b ∧ FitsNum (a - b) ∧ FitsNum (a - b + 2 * P) ∧ 0 ≤ a - b + 2 * P ∧
        sin = encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum a :: rest ∧
        sout = encodeScriptNum (fpSub2P a b) :: rest') := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, k, a, b, rest, rest', hk, hrem, ha, hb, hab, hab2P, hnn, rfl, rfl⟩
  have hrem' : removeAt (k + 1) (encodeScriptNum a :: rest) = some (encodeScriptNum b, encodeScriptNum a :: rest') := by
    simp [removeAt, hrem]
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + 0))))) = 6)
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small (k + 1) hk) hrem'
  apply rt_sub hcfg hact (by decide) rfl ha hb hab
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_2P]
  apply rt_add hcfg hact (by decide) rfl hab fitsNum_2P hab2P
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hab2P hnn
  exact runsTo_refl _

/-- **Certified `fn[82]` (`id=0x12`, `PUSH_INV32`, 1 op):** pushes `encodeScriptNum p3Inv32` (`32⁻¹ mod P`). -/
theorem cert_p3_fn82 :
    FnSpec p3FnOps_82 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 1 ∧
      sout = encodeScriptNum p3Inv32 :: sin) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + 0 = 1)
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_inv32]
  exact runsTo_refl _

/-- **Certified `fn[78]` (`id=0x14`, `DUP_P`, 2 ops):** duplicates top item and pushes `P`. -/
theorem cert_p3_fn78 :
    FnSpec p3FnOps_78 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 2 ∧
      ∃ (x : ByteArray) (r : List ByteArray),
        sin = x :: r ∧ sout = encodeScriptNum P :: x :: x :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, x, r, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + 0) = 2)
  apply rt_dup hact (by decide) rfl
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  exact runsTo_refl _

/-- **Certified `fn[67]` (`id=0x15`, `PICK_ADD_MOD`, 4 ops):** picks item at `idx` from `a :: rest`, adds to `a`, mod `P`. -/
theorem cert_p3_fn67 :
    FnSpec p3FnOps_67 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 4 ∧
      ∃ (k : Nat) (a b : Int) (rest : List ByteArray),
        k < 256 ^ 10 ∧
        (encodeScriptNum a :: rest)[k]? = some (encodeScriptNum b) ∧
        FitsNum a ∧ FitsNum b ∧ FitsNum (a + b) ∧ 0 ≤ a + b ∧
        sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum a :: rest ∧
        sout = encodeScriptNum (fpAdd a b) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, k, a, b, rest, hk, hget, ha, hb, hab, hnn, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + 0))) = 4)
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small k hk) (item := encodeScriptNum b) hget
  apply rt_add hcfg hact (by decide) rfl ha hb hab
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hab hnn
  exact runsTo_refl _

/-- **Certified `fn[45]` (`id=0x1b`, `FMA_PICK4`, 9 ops):** rolls `k`-th item `x`, multiplies by `m` at depth 4, adds rolled `acc`, mod `P`. -/
theorem cert_p3_fn45 :
    FnSpec p3FnOps_45 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 9 ∧
      ∃ (k : Nat) (x m acc : Int) (a0 a1 : ByteArray) (r rest : List ByteArray),
        k < 256 ^ 10 ∧
        removeAt k rest = some (encodeScriptNum x, a0 :: a1 :: encodeScriptNum acc :: encodeScriptNum m :: r) ∧
        FitsNum x ∧ FitsNum m ∧ FitsNum (x * m) ∧ FitsNum acc ∧ FitsNum (x * m + acc) ∧ 0 ≤ x * m + acc ∧
        sin = encodeScriptNum (Int.ofNat k) :: rest ∧
        sout = encodeScriptNum ((x * m + acc) % P) :: a0 :: a1 :: encodeScriptNum m :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, k, x, m, acc, a0, a1, r, rest, hk, hrem, hx, hm, hxm, hacc, hsum, hnn, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))) = 9)
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small k hk) hrem
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) (item := encodeScriptNum m) rfl
  apply rt_mul hcfg hact (by decide) rfl hx hm hxm
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum acc) (r' := encodeScriptNum (x * m) :: a0 :: a1 :: encodeScriptNum m :: r) rfl
  apply rt_add hcfg hact (by decide) rfl hxm hacc hsum
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hsum hnn
  exact runsTo_refl _

/-- **Certified `fn[68]` (`id=0x1d`, `FMA`, 4 ops):** `(a + b * c) % P`. -/
theorem cert_p3_fn68 :
    FnSpec p3FnOps_68 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 4 ∧
      ∃ (a b c : Int) (r : List ByteArray),
        FitsNum a ∧ FitsNum b ∧ FitsNum c ∧ FitsNum (b * c) ∧ FitsNum (a + b * c) ∧ 0 ≤ a + b * c ∧
        sin = encodeScriptNum c :: encodeScriptNum b :: encodeScriptNum a :: r ∧
        sout = encodeScriptNum ((a + b * c) % P) :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, a, b, c, r, ha, hb, hc, hbc, hsum, hnn, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + 0))) = 4)
  apply rt_mul hcfg hact (by decide) rfl hb hc hbc
  apply rt_add hcfg hact (by decide) rfl ha hbc hsum
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hsum hnn
  exact runsTo_refl _

/-- **Certified `fn[62]` (`id=0x1e`, `ROLL6_ADD_MOD`, 5 ops):** rolls depth-6 item `b`, computes `(a + b) % P`. -/
theorem cert_p3_fn62 :
    FnSpec p3FnOps_62 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 5 ∧
      ∃ (a b : Int) (s1 s2 s3 s4 s5 : ByteArray) (r : List ByteArray),
        FitsNum a ∧ FitsNum b ∧ FitsNum (a + b) ∧ 0 ≤ a + b ∧
        sin = encodeScriptNum a :: s1 :: s2 :: s3 :: s4 :: s5 :: encodeScriptNum b :: r ∧
        sout = encodeScriptNum (fpAdd a b) :: s1 :: s2 :: s3 :: s4 :: s5 :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, a, b, s1, s2, s3, s4, s5, r, ha, hb, hab, hnn, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + 0)))) = 5)
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide))
    (item := encodeScriptNum b) (r' := encodeScriptNum a :: s1 :: s2 :: s3 :: s4 :: s5 :: r) rfl
  apply rt_add hcfg hact (by decide) rfl ha hb hab
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hab hnn
  exact runsTo_refl _

/-- **Certified `fn[70]` (`id=0x1f`, `ROLL_SUB_P`, 3 ops):** rolls `k+1`-th item `b` below `a`, leaves `[P, a - b]`. -/
theorem cert_p3_fn70 :
    FnSpec p3FnOps_70 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 3 ∧
      ∃ (k : Nat) (a b : Int) (rest rest' : List ByteArray),
        k + 1 < 256 ^ 10 ∧
        removeAt k rest = some (encodeScriptNum b, rest') ∧
        FitsNum a ∧ FitsNum b ∧ FitsNum (a - b) ∧
        sin = encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum a :: rest ∧
        sout = encodeScriptNum P :: encodeScriptNum (a - b) :: rest') := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, k, a, b, rest, rest', hk, hrem, ha, hb, hab, rfl, rfl⟩
  have hrem' : removeAt (k + 1) (encodeScriptNum a :: rest) = some (encodeScriptNum b, encodeScriptNum a :: rest') := by
    simp [removeAt, hrem]
  apply rt_cast_cost (by decide : 1 + (1 + (1 + 0)) = 3)
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small (k + 1) hk) hrem'
  apply rt_sub hcfg hact (by decide) rfl ha hb hab
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  exact runsTo_refl _

/-- **Certified `fn[56]` (`id=0x35`, `ROLL4_ADD2_MOD`, 6 ops):** rolls depth-4 item `c`, computes `(b + (a + c)) % P`. -/
theorem cert_p3_fn56 :
    FnSpec p3FnOps_56 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 6 ∧
      ∃ (a b c : Int) (s2 s3 : ByteArray) (r : List ByteArray),
        FitsNum a ∧ FitsNum b ∧ FitsNum c ∧ FitsNum (a + c) ∧ FitsNum (b + (a + c)) ∧ 0 ≤ b + (a + c) ∧
        sin = encodeScriptNum a :: encodeScriptNum b :: s2 :: s3 :: encodeScriptNum c :: r ∧
        sout = encodeScriptNum ((b + (a + c)) % P) :: s2 :: s3 :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, a, b, c, s2, s3, r, ha, hb, hc, hac, hsum, hnn, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + 0))))) = 6)
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide))
    (item := encodeScriptNum c) (r' := encodeScriptNum a :: encodeScriptNum b :: s2 :: s3 :: r) rfl
  apply rt_add hcfg hact (by decide) rfl ha hc hac
  apply rt_add hcfg hact (by decide) rfl hb hac hsum
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hsum hnn
  exact runsTo_refl _

/-- **Certified `fn[63]` (`id=0x37`, `ADD_OVER_ADD_MOD`, 5 ops):** `[c, b, a] ↦ [((b + c) + a) % P, a]`. -/
theorem cert_p3_fn63 :
    FnSpec p3FnOps_63 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 5 ∧
      ∃ (a b c : Int) (r : List ByteArray),
        FitsNum a ∧ FitsNum b ∧ FitsNum c ∧ FitsNum (b + c) ∧ FitsNum (b + c + a) ∧ 0 ≤ b + c + a ∧
        sin = encodeScriptNum c :: encodeScriptNum b :: encodeScriptNum a :: r ∧
        sout = encodeScriptNum ((b + c + a) % P) :: encodeScriptNum a :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, a, b, c, r, ha, hb, hc, hbc, hsum, hnn, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + 0)))) = 5)
  apply rt_add hcfg hact (by decide) rfl hb hc hbc
  apply rt_over hact (by decide) rfl
  apply rt_add hcfg hact (by decide) rfl hbc ha hsum
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hsum hnn
  exact runsTo_refl _

/-- **Certified `fn[64]` (`id=0x38`, `PICK_1ADD_MOD`, 5 ops):** picks depth-`k` item `x`, pushes `(x + 1) % P`. -/
theorem cert_p3_fn64 :
    FnSpec p3FnOps_64 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 5 ∧
      ∃ (k : Nat) (x : Int) (rest : List ByteArray),
        k < 256 ^ 10 ∧ rest[k]? = some (encodeScriptNum x) ∧
        FitsNum x ∧ FitsNum (x + 1) ∧ 0 ≤ x + 1 ∧
        sin = encodeScriptNum (Int.ofNat k) :: rest ∧
        sout = encodeScriptNum ((x + 1) % P) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, k, x, rest, hk, hget, hx, hx1, hnn, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + 0)))) = 5)
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small k hk) (item := encodeScriptNum x) hget
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_add hcfg hact (by decide) rfl hx (fitsNum_small 1 (by decide)) hx1
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hx1 hnn
  exact runsTo_refl _

/-- **Certified `fn[60]` (`id=0x4a`, `2DUP_MUL_MOD_SWAP`, 5 ops):** `[b, a] ↦ [b, (a * b) % P, a]`. -/
theorem cert_p3_fn60 :
    FnSpec p3FnOps_60 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 5 ∧
      ∃ (a b : Int) (r : List ByteArray),
        FitsNum a ∧ FitsNum b ∧ FitsNum (a * b) ∧ 0 ≤ a * b ∧
        sin = encodeScriptNum b :: encodeScriptNum a :: r ∧
        sout = encodeScriptNum b :: encodeScriptNum (fpMul a b) :: encodeScriptNum a :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, a, b, r, ha, hb, hab, hnn, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + 0)))) = 5)
  apply rt_2dup hact (by decide) rfl
  apply rt_mul hcfg hact (by decide) rfl ha hb hab
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hab hnn
  apply rt_swap hact (by decide) rfl
  exact runsTo_refl _

/-! ## Section 3: Plonky3 Cubic Extension `P3EF3` Arithmetic (12 Functions) -/

/-- **Certified `fn[23]` (`id=0x23`, `EF3_SCALE`, 20 ops):** scales `a : P3EF3` by scalar `s`. -/
theorem cert_p3_fn23 :
    FnSpec p3FnOps_23 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 20 ∧
      ∃ (a : P3EF3) (s : Int) (r : List ByteArray),
        FitsNum a.c0 ∧ FitsNum a.c1 ∧ FitsNum a.c2 ∧ FitsNum s ∧
        FitsNum (a.c0 * s) ∧ FitsNum (a.c1 * s) ∧ FitsNum (a.c2 * s) ∧
        0 ≤ a.c0 * s ∧ 0 ≤ a.c1 * s ∧ 0 ≤ a.c2 * s ∧
        sin = encodeScriptNum s :: pushP3EF3 a r ∧
        sout = pushP3EF3 (P3EF3.scale a s) r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, a, s, r, h0, h1, h2, hs, hm0, hm1, hm2, hn0, hn1, hn2, rfl, rfl⟩
  unfold pushP3EF3 P3EF3.scale
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))) = 20)
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum a.c0) (r' := encodeScriptNum s :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r) rfl
  apply rt_over hact (by decide) rfl
  apply rt_mul hcfg hact (by decide) rfl h0 hs hm0
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hm0 hn0
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum a.c1) (r' := encodeScriptNum ((a.c0 * s) % P) :: encodeScriptNum s :: encodeScriptNum a.c2 :: r) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) (item := encodeScriptNum s) rfl
  apply rt_mul hcfg hact (by decide) rfl h1 hs hm1
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hm1 hn1
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum a.c2) (r' := encodeScriptNum ((a.c1 * s) % P) :: encodeScriptNum ((a.c0 * s) % P) :: encodeScriptNum s :: r) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum s) (r' := encodeScriptNum a.c2 :: encodeScriptNum ((a.c1 * s) % P) :: encodeScriptNum ((a.c0 * s) % P) :: r) rfl
  apply rt_mul hcfg hact (by decide) rfl h2 hs hm2
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hm2 hn2
  exact runsTo_refl _

/-- **Certified `fn[101]` (`id=0x09`, `EF3_SCALE_ALIAS`, 22 steps):** alias invoking `fn[23]` (`0x23`). -/
theorem cert_p3_fn101 :
    FnSpec p3FnOps_101 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 22 ∧
      ∃ (a : P3EF3) (s : Int) (r : List ByteArray),
        FitsNum a.c0 ∧ FitsNum a.c1 ∧ FitsNum a.c2 ∧ FitsNum s ∧
        FitsNum (a.c0 * s) ∧ FitsNum (a.c1 * s) ∧ FitsNum (a.c2 * s) ∧
        0 ≤ a.c0 * s ∧ 0 ≤ a.c1 * s ∧ 0 ≤ a.c2 * s ∧
        sin = encodeScriptNum s :: pushP3EF3 a r ∧
        sout = pushP3EF3 (P3EF3.scale a s) r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, a, s, r, h0, h1, h2, hs, hm0, hm1, hm2, hn0, hn1, hn2, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + 20 + 0) = 22)
  apply rt_push (.direct 1) p3FnId_23 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn23 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_23) decode_p3FnBody_23
    ⟨hcfg, rfl, rfl, rfl, a, s, r, h0, h1, h2, hs, hm0, hm1, hm2, hn0, hn1, hn2, rfl, rfl⟩
  exact runsTo_refl _

/-- **Certified `fn[21]` (`id=0x10`, `EF3_ADD`, 21 ops):** `P3EF3.add a b`. -/
theorem cert_p3_fn21 :
    FnSpec p3FnOps_21 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 21 ∧
      ∃ (a b : P3EF3) (r : List ByteArray),
        FitsNum a.c0 ∧ FitsNum a.c1 ∧ FitsNum a.c2 ∧
        FitsNum b.c0 ∧ FitsNum b.c1 ∧ FitsNum b.c2 ∧
        FitsNum (a.c0 + b.c0) ∧ FitsNum (a.c1 + b.c1) ∧ FitsNum (a.c2 + b.c2) ∧
        0 ≤ a.c0 + b.c0 ∧ 0 ≤ a.c1 + b.c1 ∧ 0 ≤ a.c2 + b.c2 ∧
        sin = pushP3EF3 b (pushP3EF3 a r) ∧
        sout = pushP3EF3 (P3EF3.add a b) r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, a, b, r, ha0, ha1, ha2, hb0, hb1, hb2, hs0, hs1, hs2, hn0, hn1, hn2, rfl, rfl⟩
  unfold pushP3EF3 P3EF3.add
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))) = 21)
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide))
    (item := encodeScriptNum a.c0) (r' := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum b.c0) (r' := encodeScriptNum a.c0 :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r) rfl
  apply rt_add hcfg hact (by decide) rfl ha0 hb0 hs0
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hs0 hn0
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide))
    (item := encodeScriptNum a.c1) (r' := encodeScriptNum ((a.c0 + b.c0) % P) :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum a.c2 :: r) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum b.c1) (r' := encodeScriptNum a.c1 :: encodeScriptNum ((a.c0 + b.c0) % P) :: encodeScriptNum b.c2 :: encodeScriptNum a.c2 :: r) rfl
  apply rt_add hcfg hact (by decide) rfl ha1 hb1 hs1
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hs1 hn1
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum a.c2) (r' := encodeScriptNum ((a.c1 + b.c1) % P) :: encodeScriptNum ((a.c0 + b.c0) % P) :: encodeScriptNum b.c2 :: r) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum b.c2) (r' := encodeScriptNum a.c2 :: encodeScriptNum ((a.c1 + b.c1) % P) :: encodeScriptNum ((a.c0 + b.c0) % P) :: r) rfl
  apply rt_add hcfg hact (by decide) rfl ha2 hb2 hs2
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hs2 hn2
  exact runsTo_refl _

set_option maxHeartbeats 800000 in
/-- **Certified `fn[12]` (`id=0x01`, `EF3_MUL`, 63 ops):** exact 5×17B Kronecker multiplication
    in `F_p[X]/(X^3 - X - 1)` (`P3EF3.mul a b`) for any canonical `a, b : P3EF3`. -/
theorem cert_p3_fn12 :
    FnSpec p3FnOps_12 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 63 ∧
      ∃ (a b : P3EF3) (r : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = pushP3EF3 b (pushP3EF3 a r) ∧
        sout = pushP3EF3 (P3EF3.mul a b) r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, a, b, r, ha, hb, rfl, rfl⟩
  rcases ha with ⟨ha0, ha1, ha2⟩
  rcases hb with ⟨hb0, hb1, hb2⟩
  let na0 := a.c0.toNat; let na1 := a.c1.toNat; let na2 := a.c2.toNat
  let nb0 := b.c0.toNat; let nb1 := b.c1.toNat; let nb2 := b.c2.toNat
  have eA0 : a.c0 = Int.ofNat na0 := (Int.toNat_of_nonneg ha0.1).symm
  have eA1 : a.c1 = Int.ofNat na1 := (Int.toNat_of_nonneg ha1.1).symm
  have eA2 : a.c2 = Int.ofNat na2 := (Int.toNat_of_nonneg ha2.1).symm
  have eB0 : b.c0 = Int.ofNat nb0 := (Int.toNat_of_nonneg hb0.1).symm
  have eB1 : b.c1 = Int.ofNat nb1 := (Int.toNat_of_nonneg hb1.1).symm
  have eB2 : b.c2 = Int.ofNat nb2 := (Int.toNat_of_nonneg hb2.1).symm
  have hna0 : na0 < 18446744069414584321 := by have := ha0.2; unfold P pGoldilocks at this; omega
  have hna1 : na1 < 18446744069414584321 := by have := ha1.2; unfold P pGoldilocks at this; omega
  have hna2 : na2 < 18446744069414584321 := by have := ha2.2; unfold P pGoldilocks at this; omega
  have hnb0 : nb0 < 18446744069414584321 := by have := hb0.2; unfold P pGoldilocks at this; omega
  have hnb1 : nb1 < 18446744069414584321 := by have := hb1.2; unfold P pGoldilocks at this; omega
  have hnb2 : nb2 < 18446744069414584321 := by have := hb2.2; unfold P pGoldilocks at this; omega
  have hmulBound : ∀ x y : Nat, x < 18446744069414584321 → y < 18446744069414584321 →
      x * y < 18446744069414584321 * 18446744069414584321 := by
    intro x y hx hy
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right y (Nat.le_of_lt hx))
      (Nat.mul_lt_mul_of_pos_left hy (by decide))
  let s0n := na0 * nb0
  let s1n := na0 * nb1 + na1 * nb0
  let s2n := na0 * nb2 + na1 * nb1 + na2 * nb0
  let s3n := na1 * nb2 + na2 * nb1
  let s4n := na2 * nb2
  have hP2x3 : 3 * (18446744069414584321 * 18446744069414584321) < 128 * 256 ^ 16 := by decide
  have hs0lt : s0n < 128 * 256 ^ 16 := by have := hmulBound na0 nb0 hna0 hnb0; omega
  have hs1lt : s1n < 128 * 256 ^ 16 := by
    have := hmulBound na0 nb1 hna0 hnb1; have := hmulBound na1 nb0 hna1 hnb0; omega
  have hs2lt : s2n < 128 * 256 ^ 16 := by
    have := hmulBound na0 nb2 hna0 hnb2; have := hmulBound na1 nb1 hna1 hnb1; have := hmulBound na2 nb0 hna2 hnb0; omega
  have hs3lt : s3n < 128 * 256 ^ 16 := by
    have := hmulBound na1 nb2 hna1 hnb2; have := hmulBound na2 nb1 hna2 hnb1; omega
  have hs4lt : s4n < 128 * 256 ^ 16 := by have := hmulBound na2 nb2 hna2 hnb2; omega
  obtain ⟨hpad, hsz85, hx0, hx1, hx2, hx3, hx4, hd0, hd1, hd2, hd3, hd4⟩ :=
    p3_split85_five_slots s0n s1n s2n s3n s4n hs0lt hs1lt hs2lt hs3lt hs4lt
  let v : Nat := s0n + 256 ^ 17 * (s1n + 256 ^ 17 * (s2n + 256 ^ 17 * (s3n + 256 ^ 17 * s4n)))
  let bs : ByteArray := ByteArray.mk (encodeNatFixed 85 v).toArray
  have h2pow136 : Int.ofNat (2 ^ 136) = Int.ofNat (256 ^ 17) := by decide
  let t1 : Int := a.c2 * Int.ofNat (2 ^ 136)
  let t2 : Int := t1 + a.c1
  let t3 : Int := t2 * Int.ofNat (2 ^ 136)
  let A : Int := t3 + a.c0
  let u1 : Int := b.c2 * A
  let u2 : Int := u1 * Int.ofNat (2 ^ 136)
  let u3 : Int := A * b.c1
  let u4 : Int := u2 + u3
  let u5 : Int := u4 * Int.ofNat (2 ^ 136)
  let u6 : Int := b.c0 * A
  let Z : Int := u5 + u6
  have hZeq : u5 + u6 = Int.ofNat v := by
    have hofMul : ∀ x y : Nat, Int.ofNat x * Int.ofNat y = Int.ofNat (x * y) := fun _ _ => rfl
    have hofAdd : ∀ x y : Nat, Int.ofNat x + Int.ofNat y = Int.ofNat (x + y) := fun _ _ => rfl
    simp only [u5, u4, u2, u1, u3, u6, A, t3, t2, t1, v, s0n, s1n, s2n, s3n, s4n, eA0, eA1, eA2, eB0, eB1, eB2, h2pow136, hofMul, hofAdd]
    congr 1
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  have hB1 : 18446744069414584321 < 256 ^ 9 := by decide
  have hA0le : na0 < 256 ^ 9 := by omega
  have hA1le : na1 < 256 ^ 9 := by omega
  have hA2le : na2 < 256 ^ 9 := by omega
  have hB0le : nb0 < 256 ^ 9 := by omega
  have hB1le : nb1 < 256 ^ 9 := by omega
  have hB2le : nb2 < 256 ^ 9 := by omega
  -- Fast Nat bounds for all 11 intermediates!
  let nt1 := na2 * 256 ^ 17
  let nt2 := nt1 + na1
  let nt3 := nt2 * 256 ^ 17
  let nA := nt3 + na0
  let nu1 := nb2 * nA
  let nu2 := nu1 * 256 ^ 17
  let nu3 := nA * nb1
  let nu4 := nu2 + nu3
  let nu5 := nu4 * 256 ^ 17
  let nu6 := nb0 * nA
  let nZ := nu5 + nu6
  have hpowMul : ∀ a b : Nat, 256 ^ a * 256 ^ b = 256 ^ (a + b) := fun a b => (Nat.pow_add 256 a b).symm
  have hpowAddLt : ∀ a b : Nat, b ≤ a → 256 ^ a + 256 ^ b < 256 ^ (a + 1) := by
    intro a b hba
    have h1 : 256 ^ b ≤ 256 ^ a := Nat.pow_le_pow_right (by decide : 0 < 256) hba
    have h2 : 0 < 256 ^ a := Nat.pow_pos (by decide : 0 < 256)
    have h3 : 256 ^ (a + 1) = 256 ^ a * 256 := Nat.pow_succ 256 a
    omega
  have hpowLt100 : ∀ k : Nat, k < 100 → 256 ^ k < 256 ^ 100 := fun k hk =>
    Nat.pow_lt_pow_right (by decide : 1 < 256) hk
  have hnt1 : nt1 < 256 ^ 26 := by
    have h1 : nt1 < 256 ^ 9 * 256 ^ 17 := Nat.mul_lt_mul_of_pos_right hA2le (Nat.pow_pos (by decide : 0 < 256))
    simpa only [hpowMul] using h1
  have hnt2 : nt2 < 256 ^ 27 :=
    Nat.lt_trans (Nat.add_lt_add hnt1 hA1le) (hpowAddLt 26 9 (by decide))
  have hnt3 : nt3 < 256 ^ 44 := by
    have h1 : nt3 < 256 ^ 27 * 256 ^ 17 := Nat.mul_lt_mul_of_pos_right hnt2 (Nat.pow_pos (by decide : 0 < 256))
    simpa only [hpowMul] using h1
  have hnA : nA < 256 ^ 45 :=
    Nat.lt_trans (Nat.add_lt_add hnt3 hA0le) (hpowAddLt 44 9 (by decide))
  have hnu1 : nu1 < 256 ^ 54 := by
    have h1 : nu1 < 256 ^ 9 * 256 ^ 45 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hB2le)) (Nat.mul_lt_mul_of_pos_left hnA (Nat.pow_pos (by decide : 0 < 256)))
    simpa only [hpowMul] using h1
  have hnu2 : nu2 < 256 ^ 71 := by
    have h1 : nu2 < 256 ^ 54 * 256 ^ 17 := Nat.mul_lt_mul_of_pos_right hnu1 (Nat.pow_pos (by decide : 0 < 256))
    simpa only [hpowMul] using h1
  have hnu3 : nu3 < 256 ^ 54 := by
    have h1 : nu3 < 256 ^ 45 * 256 ^ 9 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hnA)) (Nat.mul_lt_mul_of_pos_left hB1le (Nat.pow_pos (by decide : 0 < 256)))
    simpa only [hpowMul] using h1
  have hnu4 : nu4 < 256 ^ 72 :=
    Nat.lt_trans (Nat.add_lt_add hnu2 hnu3) (hpowAddLt 71 54 (by decide))
  have hnu5 : nu5 < 256 ^ 89 := by
    have h1 : nu5 < 256 ^ 72 * 256 ^ 17 := Nat.mul_lt_mul_of_pos_right hnu4 (Nat.pow_pos (by decide : 0 < 256))
    simpa only [hpowMul] using h1
  have hnu6 : nu6 < 256 ^ 54 := by
    have h1 : nu6 < 256 ^ 9 * 256 ^ 45 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hB0le)) (Nat.mul_lt_mul_of_pos_left hnA (Nat.pow_pos (by decide : 0 < 256)))
    simpa only [hpowMul] using h1
  have hnZ : nZ < 256 ^ 90 :=
    Nat.lt_trans (Nat.add_lt_add hnu5 hnu6) (hpowAddLt 89 54 (by decide))
  have et1 : t1 = Int.ofNat nt1 := by simp [t1, nt1, eA2, h2pow136]
  have et2 : t2 = Int.ofNat nt2 := by simp [t2, nt2, et1, eA1]
  have et3 : t3 = Int.ofNat nt3 := by simp [t3, nt3, et2, h2pow136]
  have eA  : A  = Int.ofNat nA  := by simp [A, nA, et3, eA0]
  have eu1 : u1 = Int.ofNat nu1 := by simp [u1, nu1, eA, eB2]
  have eu2 : u2 = Int.ofNat nu2 := by simp [u2, nu2, eu1, h2pow136]
  have eu3 : u3 = Int.ofNat nu3 := by simp [u3, nu3, eA, eB1]
  have eu4 : u4 = Int.ofNat nu4 := by simp [u4, nu4, eu2, eu3]
  have eu5 : u5 = Int.ofNat nu5 := by simp [u5, nu5, eu4, h2pow136]
  have eu6 : u6 = Int.ofNat nu6 := by simp [u6, nu6, eB0, eA]
  have eZ  : Z  = Int.ofNat nZ  := by simp [Z, nZ, eu5, eu6]
  have hfit_t1 : FitsNum t1 := by rw [et1]; exact fitsNum_of_nat _ (Nat.lt_trans hnt1 (hpowLt100 26 (by decide)))
  have hfit_t2 : FitsNum t2 := by rw [et2]; exact fitsNum_of_nat _ (Nat.lt_trans hnt2 (hpowLt100 27 (by decide)))
  have hfit_t3 : FitsNum t3 := by rw [et3]; exact fitsNum_of_nat _ (Nat.lt_trans hnt3 (hpowLt100 44 (by decide)))
  have hfit_A  : FitsNum A  := by rw [eA];  exact fitsNum_of_nat _ (Nat.lt_trans hnA  (hpowLt100 45 (by decide)))
  have hfit_u1 : FitsNum u1 := by rw [eu1]; exact fitsNum_of_nat _ (Nat.lt_trans hnu1 (hpowLt100 54 (by decide)))
  have hfit_u2 : FitsNum u2 := by rw [eu2]; exact fitsNum_of_nat _ (Nat.lt_trans hnu2 (hpowLt100 71 (by decide)))
  have hfit_u3 : FitsNum u3 := by rw [eu3]; exact fitsNum_of_nat _ (Nat.lt_trans hnu3 (hpowLt100 54 (by decide)))
  have hfit_u4 : FitsNum u4 := by rw [eu4]; exact fitsNum_of_nat _ (Nat.lt_trans hnu4 (hpowLt100 72 (by decide)))
  have hfit_u5 : FitsNum u5 := by rw [eu5]; exact fitsNum_of_nat _ (Nat.lt_trans hnu5 (hpowLt100 89 (by decide)))
  have hfit_u6 : FitsNum u6 := by rw [eu6]; exact fitsNum_of_nat _ (Nat.lt_trans hnu6 (hpowLt100 54 (by decide)))
  have hfit_Z  : FitsNum Z  := by rw [eZ];  exact fitsNum_of_nat _ (Nat.lt_trans hnZ  (hpowLt100 90 (by decide)))
  have h128lt17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hfit_s0 : FitsNum (Int.ofNat s0n) := fitsNum_of_nat s0n (Nat.lt_trans hs0lt (Nat.lt_trans h128lt17 (hpowLt100 17 (by decide))))
  have hfit_s1 : FitsNum (Int.ofNat s1n) := fitsNum_of_nat s1n (Nat.lt_trans hs1lt (Nat.lt_trans h128lt17 (hpowLt100 17 (by decide))))
  have hfit_s2 : FitsNum (Int.ofNat s2n) := fitsNum_of_nat s2n (Nat.lt_trans hs2lt (Nat.lt_trans h128lt17 (hpowLt100 17 (by decide))))
  have hfit_s3 : FitsNum (Int.ofNat s3n) := fitsNum_of_nat s3n (Nat.lt_trans hs3lt (Nat.lt_trans h128lt17 (hpowLt100 17 (by decide))))
  have hfit_s4 : FitsNum (Int.ofNat s4n) := fitsNum_of_nat s4n (Nat.lt_trans hs4lt (Nat.lt_trans h128lt17 (hpowLt100 17 (by decide))))
  have hfit_s43 : FitsNum (Int.ofNat s4n + Int.ofNat s3n) := by
    rw [show Int.ofNat s4n + Int.ofNat s3n = Int.ofNat (s4n + s3n) from rfl]
    apply fitsNum_of_nat
    exact Nat.lt_trans (Nat.lt_trans (Nat.add_lt_add (Nat.lt_trans hs4lt h128lt17) (Nat.lt_trans hs3lt h128lt17)) (hpowAddLt 17 17 (Nat.le_refl 17))) (hpowLt100 18 (by decide))
  have hfit_s431 : FitsNum (Int.ofNat s4n + Int.ofNat s3n + Int.ofNat s1n) := by
    rw [show Int.ofNat s4n + Int.ofNat s3n + Int.ofNat s1n = Int.ofNat (s4n + s3n + s1n) from rfl]
    apply fitsNum_of_nat
    have h43 : s4n + s3n < 256 ^ 18 := Nat.lt_trans (Nat.add_lt_add (Nat.lt_trans hs4lt h128lt17) (Nat.lt_trans hs3lt h128lt17)) (hpowAddLt 17 17 (Nat.le_refl 17))
    exact Nat.lt_trans (Nat.lt_trans (Nat.add_lt_add h43 (Nat.lt_trans hs1lt h128lt17)) (hpowAddLt 18 17 (by decide))) (hpowLt100 19 (by decide))
  have hfit_s30 : FitsNum (Int.ofNat s3n + Int.ofNat s0n) := by
    rw [show Int.ofNat s3n + Int.ofNat s0n = Int.ofNat (s3n + s0n) from rfl]
    apply fitsNum_of_nat
    exact Nat.lt_trans (Nat.lt_trans (Nat.add_lt_add (Nat.lt_trans hs3lt h128lt17) (Nat.lt_trans hs0lt h128lt17)) (hpowAddLt 17 17 (Nat.le_refl 17))) (hpowLt100 18 (by decide))
  have hfit_s24 : FitsNum (Int.ofNat s2n + Int.ofNat s4n) := by
    rw [show Int.ofNat s2n + Int.ofNat s4n = Int.ofNat (s2n + s4n) from rfl]
    apply fitsNum_of_nat
    exact Nat.lt_trans (Nat.lt_trans (Nat.add_lt_add (Nat.lt_trans hs2lt h128lt17) (Nat.lt_trans hs4lt h128lt17)) (hpowAddLt 17 17 (Nat.le_refl 17))) (hpowLt100 18 (by decide))
  have hsz_bs : bs.size = 85 := hsz85
  have hsz_17_0 : (ByteArray.mk (encodeNatFixed 17 s0n).toArray).size = 17 := by
    change (encodeNatFixed 17 s0n).toArray.size = 17; rw [List.size_toArray, encodeNatFixed_length]
  have hsz_17_1 : (ByteArray.mk (encodeNatFixed 17 s1n).toArray).size = 17 := by
    change (encodeNatFixed 17 s1n).toArray.size = 17; rw [List.size_toArray, encodeNatFixed_length]
  have hsz_17_2 : (ByteArray.mk (encodeNatFixed 17 s2n).toArray).size = 17 := by
    change (encodeNatFixed 17 s2n).toArray.size = 17; rw [List.size_toArray, encodeNatFixed_length]
  have hsz_17_3 : (ByteArray.mk (encodeNatFixed 17 s3n).toArray).size = 17 := by
    change (encodeNatFixed 17 s3n).toArray.size = 17; rw [List.size_toArray, encodeNatFixed_length]
  have hsz_17_4 : (ByteArray.mk (encodeNatFixed 17 s4n).toArray).size = 17 := by
    change (encodeNatFixed 17 s4n).toArray.size = 17; rw [List.size_toArray, encodeNatFixed_length]
  have hsz_68 : (bs.extract 17 85).size = 68 := by rw [ba_size_extract _ _ _ (by decide), hsz_bs]; decide
  have hsz_51 : ((bs.extract 17 85).extract 17 68).size = 51 := by rw [ba_size_extract _ _ _ (by decide), hsz_68]; decide
  have hsz_34 : (((bs.extract 17 85).extract 17 68).extract 17 51).size = 34 := by rw [ba_size_extract _ _ _ (by decide), hsz_51]; decide
  have hszOps : p3FnOps_12.size = 63 := p3FnOps_12_size
  have op0 : ∀ i (hi : i < 40), p3FnOps_12[i]'(by rw [hszOps]; omega) = p3Fn12_c0[i]'hi := fun i hi => by
    simpa [Nat.zero_add] using p3Fn12_op_c0 i hi
  have op1 : ∀ i (hi : i < 23), p3FnOps_12[40 + i]'(by rw [hszOps]; omega) = p3Fn12_c1[i]'hi := p3Fn12_op_c1
  unfold pushP3EF3 P3EF3.mul
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 63)
  apply rt_smallInt 3 hact (by rw [hszOps]; decide) (op0 0 (by decide))
  apply rt_roll hcfg hact (by rw [hszOps]; decide) (op0 1 (by decide)) (fitsNum_small 3 (by decide))
    (item := encodeScriptNum a.c2) (r' := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: r) rfl
  apply rt_push (.direct 2) _ hcfg hact (by rw [hszOps]; decide) (op0 2 (by decide)) (by decide) (by decide)
  rw [p3_enc_136]
  apply rt_lshift hcfg hact (by rw [hszOps]; decide) (op0 3 (by decide)) (fitsNum_canon ha2) (fitsNum_small 136 (by decide)) (by decide) hfit_t1
  apply rt_smallInt 4 hact (by rw [hszOps]; decide) (op0 4 (by decide))
  apply rt_roll hcfg hact (by rw [hszOps]; decide) (op0 5 (by decide)) (fitsNum_small 4 (by decide))
    (item := encodeScriptNum a.c1) (r' := encodeScriptNum t1 :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: r) rfl
  apply rt_add hcfg hact (by rw [hszOps]; decide) (op0 6 (by decide)) hfit_t1 (fitsNum_canon ha1) hfit_t2
  apply rt_push (.direct 2) _ hcfg hact (by rw [hszOps]; decide) (op0 7 (by decide)) (by decide) (by decide)
  rw [p3_enc_136]
  apply rt_lshift hcfg hact (by rw [hszOps]; decide) (op0 8 (by decide)) hfit_t2 (fitsNum_small 136 (by decide)) (by decide) hfit_t3
  apply rt_smallInt 4 hact (by rw [hszOps]; decide) (op0 9 (by decide))
  apply rt_roll hcfg hact (by rw [hszOps]; decide) (op0 10 (by decide)) (fitsNum_small 4 (by decide))
    (item := encodeScriptNum a.c0) (r' := encodeScriptNum t3 :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: r) rfl
  apply rt_add hcfg hact (by rw [hszOps]; decide) (op0 11 (by decide)) hfit_t3 (fitsNum_canon ha0) hfit_A
  apply rt_tuck hact (by rw [hszOps]; decide) (op0 12 (by decide))
  apply rt_mul hcfg hact (by rw [hszOps]; decide) (op0 13 (by decide)) (fitsNum_canon hb2) hfit_A hfit_u1
  apply rt_push (.direct 2) _ hcfg hact (by rw [hszOps]; decide) (op0 14 (by decide)) (by decide) (by decide)
  rw [p3_enc_136]
  apply rt_lshift hcfg hact (by rw [hszOps]; decide) (op0 15 (by decide)) hfit_u1 (fitsNum_small 136 (by decide)) (by decide) hfit_u2
  apply rt_over hact (by rw [hszOps]; decide) (op0 16 (by decide))
  apply rt_smallInt 3 hact (by rw [hszOps]; decide) (op0 17 (by decide))
  apply rt_roll hcfg hact (by rw [hszOps]; decide) (op0 18 (by decide)) (fitsNum_small 3 (by decide))
    (item := encodeScriptNum b.c1) (r' := encodeScriptNum A :: encodeScriptNum u2 :: encodeScriptNum A :: encodeScriptNum b.c0 :: r) rfl
  apply rt_mul hcfg hact (by rw [hszOps]; decide) (op0 19 (by decide)) hfit_A (fitsNum_canon hb1) hfit_u3
  apply rt_add hcfg hact (by rw [hszOps]; decide) (op0 20 (by decide)) hfit_u2 hfit_u3 hfit_u4
  apply rt_push (.direct 2) _ hcfg hact (by rw [hszOps]; decide) (op0 21 (by decide)) (by decide) (by decide)
  rw [p3_enc_136]
  apply rt_lshift hcfg hact (by rw [hszOps]; decide) (op0 22 (by decide)) hfit_u4 (fitsNum_small 136 (by decide)) (by decide) hfit_u5
  apply rt_rot hact (by rw [hszOps]; decide) (op0 23 (by decide))
  apply rt_rot hact (by rw [hszOps]; decide) (op0 24 (by decide))
  apply rt_mul hcfg hact (by rw [hszOps]; decide) (op0 25 (by decide)) (fitsNum_canon hb0) hfit_A hfit_u6
  apply rt_add hcfg hact (by rw [hszOps]; decide) (op0 26 (by decide)) hfit_u5 hfit_u6 hfit_Z
  apply rt_push (.direct 1) _ hcfg hact (by rw [hszOps]; decide) (op0 27 (by decide)) (by decide) (by decide)
  rw [p3_enc_85, hZeq]
  apply rt_num2bin hcfg hact (by rw [hszOps]; decide) (op0 28 (by decide)) (fitsNum_small 85 (by decide)) (by decide) (by rw [← hZeq]; exact hfit_Z) hpad
  apply rt_push (.direct 1) _ hcfg hact (by rw [hszOps]; decide) (op0 29 (by decide)) (by decide) (by decide)
  rw [p3_enc_17]
  apply rt_split hcfg hact (by rw [hszOps]; decide) (op0 30 (by decide)) (fitsNum_small 17 (by decide)) (by rw [hsz_bs]; decide)
  rw [hsz_bs, hx0]
  apply rt_push (.direct 1) _ hcfg hact (by rw [hszOps]; decide) (op0 31 (by decide)) (by decide) (by decide)
  rw [p3_enc_17]
  apply rt_split hcfg hact (by rw [hszOps]; decide) (op0 32 (by decide)) (fitsNum_small 17 (by decide)) (by rw [hsz_68]; decide)
  rw [hsz_68, hx1]
  apply rt_push (.direct 1) _ hcfg hact (by rw [hszOps]; decide) (op0 33 (by decide)) (by decide) (by decide)
  rw [p3_enc_17]
  apply rt_split hcfg hact (by rw [hszOps]; decide) (op0 34 (by decide)) (fitsNum_small 17 (by decide)) (by rw [hsz_51]; decide)
  rw [hsz_51, hx2]
  apply rt_push (.direct 1) _ hcfg hact (by rw [hszOps]; decide) (op0 35 (by decide)) (by decide) (by decide)
  rw [p3_enc_17]
  apply rt_split hcfg hact (by rw [hszOps]; decide) (op0 36 (by decide)) (fitsNum_small 17 (by decide)) (by rw [hsz_34]; decide)
  rw [hsz_34, hx3, hx4]
  apply rt_bin2num hcfg hact (by rw [hszOps]; decide) (op0 37 (by decide)) (by change (ByteArray.mk (encodeNatFixed 17 s4n).toArray).size ≤ 10000; rw [hsz_17_4]; decide) (by rw [hd4]; exact hfit_s4)
  rw [hd4]
  apply rt_swap hact (by rw [hszOps]; decide) (op0 38 (by decide))
  apply rt_bin2num hcfg hact (by rw [hszOps]; decide) (op0 39 (by decide)) (by change (ByteArray.mk (encodeNatFixed 17 s3n).toArray).size ≤ 10000; rw [hsz_17_3]; decide) (by rw [hd3]; exact hfit_s3)
  rw [hd3]
  apply rt_2dup hact (by rw [hszOps]; decide) (op1 0 (by decide))
  apply rt_add hcfg hact (by rw [hszOps]; decide) (op1 1 (by decide)) hfit_s4 hfit_s3 hfit_s43
  apply rt_smallInt 4 hact (by rw [hszOps]; decide) (op1 2 (by decide))
  apply rt_roll hcfg hact (by rw [hszOps]; decide) (op1 3 (by decide)) (fitsNum_small 4 (by decide))
    (item := ByteArray.mk (encodeNatFixed 17 s1n).toArray)
    (r' := encodeScriptNum (Int.ofNat s4n + Int.ofNat s3n) :: encodeScriptNum (Int.ofNat s3n) :: encodeScriptNum (Int.ofNat s4n) :: ByteArray.mk (encodeNatFixed 17 s2n).toArray :: ByteArray.mk (encodeNatFixed 17 s0n).toArray :: r) rfl
  apply rt_bin2num hcfg hact (by rw [hszOps]; decide) (op1 4 (by decide)) (by change (ByteArray.mk (encodeNatFixed 17 s1n).toArray).size ≤ 10000; rw [hsz_17_1]; decide) (by rw [hd1]; exact hfit_s1)
  rw [hd1]
  apply rt_add hcfg hact (by rw [hszOps]; decide) (op1 5 (by decide)) hfit_s43 hfit_s1 hfit_s431
  apply rt_push (.direct 9) _ hcfg hact (by rw [hszOps]; decide) (op1 6 (by decide)) (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by rw [hszOps]; decide) (op1 7 (by decide)) hfit_s431 (Int.natCast_nonneg (s4n + s3n + s1n))
  apply rt_toAlt hact (by rw [hszOps]; decide) (op1 8 (by decide))
  apply rt_smallInt 3 hact (by rw [hszOps]; decide) (op1 9 (by decide))
  apply rt_roll hcfg hact (by rw [hszOps]; decide) (op1 10 (by decide)) (fitsNum_small 3 (by decide))
    (item := ByteArray.mk (encodeNatFixed 17 s0n).toArray)
    (r' := encodeScriptNum (Int.ofNat s3n) :: encodeScriptNum (Int.ofNat s4n) :: ByteArray.mk (encodeNatFixed 17 s2n).toArray :: r) rfl
  apply rt_bin2num hcfg hact (by rw [hszOps]; decide) (op1 11 (by decide)) (by change (ByteArray.mk (encodeNatFixed 17 s0n).toArray).size ≤ 10000; rw [hsz_17_0]; decide) (by rw [hd0]; exact hfit_s0)
  rw [hd0]
  apply rt_add hcfg hact (by rw [hszOps]; decide) (op1 12 (by decide)) hfit_s3 hfit_s0 hfit_s30
  apply rt_push (.direct 9) _ hcfg hact (by rw [hszOps]; decide) (op1 13 (by decide)) (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by rw [hszOps]; decide) (op1 14 (by decide)) hfit_s30 (Int.natCast_nonneg (s3n + s0n))
  apply rt_rot hact (by rw [hszOps]; decide) (op1 15 (by decide))
  apply rt_bin2num hcfg hact (by rw [hszOps]; decide) (op1 16 (by decide)) (by change (ByteArray.mk (encodeNatFixed 17 s2n).toArray).size ≤ 10000; rw [hsz_17_2]; decide) (by rw [hd2]; exact hfit_s2)
  rw [hd2]
  apply rt_rot hact (by rw [hszOps]; decide) (op1 17 (by decide))
  apply rt_add hcfg hact (by rw [hszOps]; decide) (op1 18 (by decide)) hfit_s2 hfit_s4 hfit_s24
  apply rt_push (.direct 9) _ hcfg hact (by rw [hszOps]; decide) (op1 19 (by decide)) (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by rw [hszOps]; decide) (op1 20 (by decide)) hfit_s24 (Int.natCast_nonneg (s2n + s4n))
  apply rt_fromAlt hact (by rw [hszOps]; decide) (op1 21 (by decide))
  apply rt_swap hact (by rw [hszOps]; decide) (op1 22 (by decide))
  have hc0 : Int.ofNat s3n + Int.ofNat s0n = a.c0 * b.c0 + (a.c1 * b.c2 + a.c2 * b.c1) := by
    rw [eA0, eA1, eA2, eB0, eB1, eB2]
    exact congrArg Int.ofNat (Nat.add_comm _ _)
  have hc1 : Int.ofNat s4n + Int.ofNat s3n + Int.ofNat s1n =
      (a.c0 * b.c1 + a.c1 * b.c0) + (a.c1 * b.c2 + a.c2 * b.c1) + a.c2 * b.c2 := by
    rw [eA0, eA1, eA2, eB0, eB1, eB2]
    exact congrArg Int.ofNat (by dsimp only [s4n, s3n, s1n]; omega)
  have hc2 : Int.ofNat s2n + Int.ofNat s4n = (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) + a.c2 * b.c2 := by
    rw [eA0, eA1, eA2, eB0, eB1, eB2]
    rfl
  rw [hc0, hc1, hc2]
  exact runsTo_refl _

/-- **Certified `fn[100]` (`id=0x05`, `EF3_SQ`, 73 steps):** `P3EF3.sq a` via `0x04` (`DUP3`) + `0x01` (`EF3_MUL`). -/
theorem cert_p3_fn100 :
    FnSpec p3FnOps_100 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 73 ∧
      ∃ (a : P3EF3) (r : List ByteArray),
        a.canonical ∧
        sin = pushP3EF3 a r ∧
        sout = pushP3EF3 (P3EF3.sq a) r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, a, r, ha, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + 6 + (1 + (1 + 63 + 0))) = 73)
  apply rt_smallInt 4 hact (by decide) rfl
  rw [show encodeScriptNum (Int.ofNat 4) = p3FnId_97 from encodeScriptNum_of_pos_bytes 4 [4] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  apply rt_invoke cert_p3_fn97 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_97) decode_p3FnBody_97
    ⟨hcfg, rfl, rfl, rfl, encodeScriptNum a.c2, encodeScriptNum a.c1, encodeScriptNum a.c0, r, rfl, rfl⟩
  apply rt_smallInt 1 hact (by decide) rfl
  rw [show encodeScriptNum (Int.ofNat 1) = p3FnId_12 from encodeScriptNum_of_pos_bytes 1 [1] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  apply rt_invoke cert_p3_fn12 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
    ⟨hcfg, rfl, rfl, rfl, a, a, r, ha, ha, rfl, rfl⟩
  exact runsTo_refl _

/-- **Certified `fn[55]` (`id=0x1a`, `NEG_MOD_P`, 8 steps):** rolls depth-2 item `x`, computes `(2*P - x) % P`. -/
theorem cert_p3_fn55 :
    FnSpec p3FnOps_55 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 8 ∧
      ∃ (x : Int) (s0 s1 : ByteArray) (r : List ByteArray),
        FitsNum x ∧ FitsNum (2 * P - x) ∧ 0 ≤ 2 * P - x ∧
        sin = s0 :: s1 :: encodeScriptNum x :: r ∧
        sout = encodeScriptNum ((2 * P - x) % P) :: s0 :: s1 :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, x, s0, s1, r, hx, h2px, hnn, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + 3 + (1 + 0)))) = 8)
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_2P]
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_push (.direct 1) p3FnId_70 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn70 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_70) decode_p3FnBody_70
    ⟨hcfg, rfl, rfl, rfl, 2, 2 * P, x, s0 :: s1 :: encodeScriptNum x :: r, s0 :: s1 :: r,
      by decide, rfl, fitsNum_2P, hx, h2px, rfl, rfl⟩
  apply rt_modP hcfg hact (by decide) rfl h2px hnn
  exact runsTo_refl _

/-- **Certified `fn[57]` (`id=0x39`, `SUB_FROM_P`, 8 steps):** rolls depth-5 item `x`, computes `(P - x) % P`. -/
theorem cert_p3_fn57 :
    FnSpec p3FnOps_57 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 8 ∧
      ∃ (x : Int) (s0 s1 s2 s3 s4 : ByteArray) (r : List ByteArray),
        FitsNum x ∧ FitsNum (P - x) ∧ 0 ≤ P - x ∧
        sin = s0 :: s1 :: s2 :: s3 :: s4 :: encodeScriptNum x :: r ∧
        sout = encodeScriptNum ((P - x) % P) :: s0 :: s1 :: s2 :: s3 :: s4 :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, x, s0, s1, s2, s3, s4, r, hx, hpx, hnn, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + 3 + (1 + 0)))) = 8)
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_push (.direct 1) p3FnId_70 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn70 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_70) decode_p3FnBody_70
    ⟨hcfg, rfl, rfl, rfl, 5, P, x, s0 :: s1 :: s2 :: s3 :: s4 :: encodeScriptNum x :: r,
      s0 :: s1 :: s2 :: s3 :: s4 :: r, by decide, rfl, fitsNum_P, hx, hpx, rfl, rfl⟩
  apply rt_modP hcfg hact (by decide) rfl hpx hnn
  exact runsTo_refl _

/-- **Certified `fn[54]` (`id=0x28`, `EF3_SUB`, 33 steps):** `P3EF3.sub a b` via 3× `fn[39]` (`0x06`). -/
theorem cert_p3_fn54 :
    FnSpec p3FnOps_54 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 33 ∧
      ∃ (a b : P3EF3) (r : List ByteArray),
        FitsNum a.c0 ∧ FitsNum a.c1 ∧ FitsNum a.c2 ∧
        FitsNum b.c0 ∧ FitsNum b.c1 ∧ FitsNum b.c2 ∧
        FitsNum (a.c0 - b.c0) ∧ FitsNum (a.c0 - b.c0 + 2 * P) ∧ 0 ≤ a.c0 - b.c0 + 2 * P ∧
        FitsNum (a.c1 - b.c1) ∧ FitsNum (a.c1 - b.c1 + 2 * P) ∧ 0 ≤ a.c1 - b.c1 + 2 * P ∧
        FitsNum (a.c2 - b.c2) ∧ FitsNum (a.c2 - b.c2 + 2 * P) ∧ 0 ≤ a.c2 - b.c2 + 2 * P ∧
        sin = pushP3EF3 b (pushP3EF3 a r) ∧
        sout = pushP3EF3 (P3EF3.sub a b) r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, a, b, r, ha0, ha1, ha2, hb0, hb1, hb2, hd0, hd0p, hn0, hd1, hd1p, hn1, hd2, hd2p, hn2, rfl, rfl⟩
  have h6 : encodeScriptNum (Int.ofNat 6) = p3FnId_39 :=
    encodeScriptNum_of_pos_bytes 6 [6] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold pushP3EF3 P3EF3.sub
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + 6 + (1 + (1 + (1 + (1 + (1 + 6 + (1 + (1 + (1 + (1 + (1 + 6 + 0)))))))))))))) = 33)
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide))
    (item := encodeScriptNum a.c0) (r' := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  rw [h6]
  apply rt_invoke cert_p3_fn39 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_39) decode_p3FnBody_39
    ⟨hcfg, rfl, rfl, rfl, 2, a.c0, b.c0,
      encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r,
      encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r,
      by decide, rfl, ha0, hb0, hd0, hd0p, hn0, rfl, rfl⟩
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide))
    (item := encodeScriptNum a.c1) (r' := encodeScriptNum (fpSub2P a.c0 b.c0) :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum a.c2 :: r) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  rw [h6]
  apply rt_invoke cert_p3_fn39 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_39) decode_p3FnBody_39
    ⟨hcfg, rfl, rfl, rfl, 2, a.c1, b.c1,
      encodeScriptNum (fpSub2P a.c0 b.c0) :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum a.c2 :: r,
      encodeScriptNum (fpSub2P a.c0 b.c0) :: encodeScriptNum b.c2 :: encodeScriptNum a.c2 :: r,
      by decide, rfl, ha1, hb1, hd1, hd1p, hn1, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum a.c2) (r' := encodeScriptNum (fpSub2P a.c1 b.c1) :: encodeScriptNum (fpSub2P a.c0 b.c0) :: encodeScriptNum b.c2 :: r) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  rw [h6]
  apply rt_invoke cert_p3_fn39 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_39) decode_p3FnBody_39
    ⟨hcfg, rfl, rfl, rfl, 2, a.c2, b.c2,
      encodeScriptNum (fpSub2P a.c1 b.c1) :: encodeScriptNum (fpSub2P a.c0 b.c0) :: encodeScriptNum b.c2 :: r,
      encodeScriptNum (fpSub2P a.c1 b.c1) :: encodeScriptNum (fpSub2P a.c0 b.c0) :: r,
      by decide, rfl, ha2, hb2, hd2, hd2p, hn2, rfl, rfl⟩
  exact runsTo_refl _

/-- **Certified `fn[77]` (`id=0x0e`, `DET2`, 23 steps):** `fpSub (fpMul a b) (fpMul c d)`. -/
theorem cert_p3_fn77 :
    FnSpec p3FnOps_77 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 23 ∧
      ∃ (a b c d : Int) (r : List ByteArray),
        FitsNum a ∧ FitsNum b ∧ FitsNum c ∧ FitsNum d ∧
        FitsNum (a * b) ∧ 0 ≤ a * b ∧ FitsNum (c * d) ∧ 0 ≤ c * d ∧
        sin = encodeScriptNum d :: encodeScriptNum c :: encodeScriptNum b :: encodeScriptNum a :: r ∧
        sout = encodeScriptNum (fpSub (fpMul a b) (fpMul c d)) :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, a, b, c, d, r, ha, hb, hc, hd, hab, hnab, hcd, hncd, rfl, rfl⟩
  have h3 : encodeScriptNum (Int.ofNat 3) = p3FnId_41 :=
    encodeScriptNum_of_pos_bytes 3 [3] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcab := fpMul_canon a b
  have hccd := fpMul_canon c d
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + 5 + 0))))))))))) = 23)
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum a) (r' := encodeScriptNum d :: encodeScriptNum c :: encodeScriptNum b :: r) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum b) (r' := encodeScriptNum a :: encodeScriptNum d :: encodeScriptNum c :: r) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, a, b, encodeScriptNum d :: encodeScriptNum c :: r, ha, hb, hab, hnab, rfl, rfl⟩
  apply rt_rot hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, c, d, encodeScriptNum (fpMul a b) :: r, hc, hd, hcd, hncd, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  rw [h3]
  apply rt_invoke cert_p3_fn41 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_41) decode_p3FnBody_41
    ⟨hcfg, rfl, rfl, rfl, fpMul a b, fpMul c d, r, fitsNum_canon hcab, fitsNum_canon hccd,
      p3_canon_sub_fits hcab hccd, p3_canon_sub_add_P_fits hcab hccd,
      by unfold FpCanon at hcab hccd; omega, rfl, rfl⟩
  exact runsTo_refl _

/-- **Certified `fn[73]` (`id=0x3e`, `SUB_GH_OVER`, 9 steps):** subtracts `p3ShiftGH` mod `P`, then `OP_OVER`. -/
theorem cert_p3_fn73 :
    FnSpec p3FnOps_73 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 9 ∧
      ∃ (a : Int) (b : ByteArray) (r : List ByteArray),
        FitsNum a ∧ FitsNum (a - p3ShiftGH) ∧ FitsNum (a - p3ShiftGH + P) ∧ 0 ≤ a - p3ShiftGH + P ∧
        sin = encodeScriptNum a :: b :: r ∧
        sout = b :: encodeScriptNum (fpSub a p3ShiftGH) :: b :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, a, b, r, ha, hsub, hsubP, hnn, rfl, rfl⟩
  have h3 : encodeScriptNum (Int.ofNat 3) = p3FnId_41 :=
    encodeScriptNum_of_pos_bytes 3 [3] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  apply rt_cast_cost (by decide : 1 + (1 + (1 + 5 + (1 + 0))) = 9)
  apply rt_push (.direct 8) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_shiftGH]
  apply rt_smallInt 3 hact (by decide) rfl
  rw [h3]
  apply rt_invoke cert_p3_fn41 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_41) decode_p3FnBody_41
    ⟨hcfg, rfl, rfl, rfl, a, p3ShiftGH, b :: r, ha, p3_fits_shiftGH, hsub, hsubP, hnn, rfl, rfl⟩
  apply rt_over hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `fn[40]` (`id=0x3f`, `DUP_MUL_X`, 18 steps):** pushes `P3EF3.mulX a` above `a`. -/
theorem cert_p3_fn40 :
    FnSpec p3FnOps_40 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 18 ∧
      ∃ (a : P3EF3) (r : List ByteArray),
        FitsNum a.c0 ∧ FitsNum a.c1 ∧ FitsNum a.c2 ∧ FitsNum (a.c0 + a.c2) ∧
        0 ≤ a.c0 ∧ 0 ≤ a.c1 ∧ 0 ≤ a.c2 ∧
        sin = pushP3EF3 a r ∧
        sout = pushP3EF3 (P3EF3.mulX a) (pushP3EF3 a r)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, a, r, h0, h1, h2, h02, hn0, hn1, hn2, rfl, rfl⟩
  unfold pushP3EF3 P3EF3.mulX
  apply rt_cast_cost (by decide : 1 + (1 + 2 + (1 + (1 + (1 + (1 + (1 + (1 + 4 + (1 + (1 + (1 + (1 + 0))))))))))) = 18)
  apply rt_push (.direct 1) p3FnId_78 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn78 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_78) decode_p3FnBody_78
    ⟨hcfg, rfl, rfl, rfl, encodeScriptNum a.c2, encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: r, rfl, rfl⟩
  apply rt_modP hcfg hact (by decide) rfl h2 hn2
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum a.c0) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_push (.direct 1) p3FnId_67 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn67 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_67) decode_p3FnBody_67
    ⟨hcfg, rfl, rfl, rfl, 2, a.c0, a.c2,
      encodeScriptNum (a.c2 % P) :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: r,
      by decide, rfl, h0, h2, h02, by omega, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum a.c1) rfl
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl h1 hn1
  exact runsTo_refl _

/-- Loop invariant for `fn[79]` (`id=0x26`, `EF3_POW2K`): `k` squarings in `81 * k` steps. -/
private theorem p3_fn79_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (r alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true) :
    ∀ (k : Nat) (a : P3EF3), 1 ≤ k → k < 256 ^ 10 → a.canonical →
      RunsTo (81 * k)
        { ops := p3FnOps_79, ip := 1, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat k) :: pushP3EF3 a r, altStack := alt,
          controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_79, ip := 9, codeSep := cs,
          stack := encodeScriptNum 0 :: pushP3EF3 (P3EF3.pow2k a k) r, altStack := alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 0 false :: ctrl) = true := by simp [executionIsActive, hact]
  have h5 : encodeScriptNum (Int.ofNat 5) = p3FnId_100 :=
    encodeScriptNum_of_pos_bytes 5 [5] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  intro k
  induction k with
  | zero => intro _ h1; omega
  | succ m ih =>
    intro a _ hlt ha
    have hfitM1 : FitsNum (Int.ofNat (m + 1)) := fitsNum_small (m + 1) hlt
    have hsubEq : Int.ofNat (m + 1) - 1 = Int.ofNat m := by simp only [Int.ofNat_eq_natCast]; omega
    have hfitM : FitsNum (Int.ofNat (m + 1) - 1) := by rw [hsubEq]; exact fitsNum_small m (by omega)
    cases m with
    | zero =>
      apply rt_cast_cost (by decide : 1 + (1 + (1 + 73 + (1 + (1 + (1 + (1 + 1)))))) = 81 * 1)
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_smallInt 5 hact1 (by decide) rfl
      rw [h5]
      apply rt_invoke cert_p3_fn100 hact1 (by decide) rfl
        (p3FnLookup_of_hasTable htbl p3FnLookup_100) decode_p3FnBody_100
        ⟨hcfg, htbl, rfl, rfl, rfl, a, r, ha, rfl, rfl⟩
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_1sub hcfg hact1 (by decide) rfl hfitM1 hfitM
      rw [hsubEq]
      apply rt_dup hact1 (by decide) rfl
      apply rt_not hcfg hact1 (by decide) rfl (fitsNum_small 0 (by decide))
      have h1enc : encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) = ByteArray.mk #[1] :=
        encodeScriptNum_of_pos_bytes 1 [1] _ (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [h1enc]
      exact runsTo_until_exit
        { ops := p3FnOps_79, ip := 8, codeSep := cs,
          stack := ByteArray.mk #[1] :: encodeScriptNum 0 :: pushP3EF3 (P3EF3.sq a) r,
          altStack := alt, controlStack := .loop 0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        0 ctrl _ _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
    | succ m' =>
      apply rt_cast_cost (by omega : 1 + (1 + (1 + 73 + (1 + (1 + (1 + (1 + (1 + 81 * (m' + 1)))))))) = 81 * (m' + 1 + 1))
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_smallInt 5 hact1 (by decide) rfl
      rw [h5]
      apply rt_invoke cert_p3_fn100 hact1 (by decide) rfl
        (p3FnLookup_of_hasTable htbl p3FnLookup_100) decode_p3FnBody_100
        ⟨hcfg, htbl, rfl, rfl, rfl, a, r, ha, rfl, rfl⟩
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_1sub hcfg hact1 (by decide) rfl hfitM1 hfitM
      rw [hsubEq]
      apply rt_dup hact1 (by decide) rfl
      apply rt_not hcfg hact1 (by decide) rfl (fitsNum_small (m' + 1) (by omega))
      have hnotFalse : ((Int.ofNat (m' + 1)) == 0) = false := rfl
      rw [hnotFalse]
      have hcont := runsTo_until_continue
        { ops := p3FnOps_79, ip := 8, codeSep := cs,
          stack := encodeScriptNum (if false = true then 1 else 0) :: encodeScriptNum (Int.ofNat (m' + 1)) :: pushP3EF3 (P3EF3.sq a) r,
          altStack := alt, controlStack := .loop 0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        0 ctrl _ _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
      apply runsTo_trans hcont
      dsimp only
      exact ih (P3EF3.sq a) (by omega) (by omega) (p3ef3_sq_canon a)

/-- **Certified `fn[79]` (`id=0x26`, `EF3_POW2K`, `2 + 81 * k` steps):** computes `a^(2^k)` in `P3EF3`. -/
theorem cert_p3_fn79 :
    FnSpec p3FnOps_79 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (a : P3EF3) (r : List ByteArray),
        1 ≤ k ∧ k < 256 ^ 10 ∧ a.canonical ∧ cost = 2 + 81 * k ∧
        sin = encodeScriptNum (Int.ofNat k) :: pushP3EF3 a r ∧
        sout = pushP3EF3 (P3EF3.pow2k a k) r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, k, a, r, hk1, hkLt, ha, rfl, rfl, rfl⟩
  apply rt_cast_cost (by omega : 1 + (81 * k + (1 + 0)) = 2 + 81 * k)
  have hbeg := runsTo_begin
    { ops := p3FnOps_79, ip := 0, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat k) :: pushP3EF3 a r, altStack := altOut,
      controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (by dsimp; decide) rfl
  apply runsTo_trans hbeg
  dsimp only
  apply runsTo_trans (p3_fn79_loop tx idx cfg hcfg fnOut htbl r altOut cs ctrl hact k a hk1 hkLt ha)
  apply rt_drop hact (by decide) rfl
  exact runsTo_refl _

/-! ## Section 4: 26-Byte Packed Kronecker Columns & Butterfly (2 Functions) -/

theorem p3_ofNat_pow (a b : Nat) : Int.ofNat (a ^ b) = (a : Int) ^ b := by
  induction b with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Int.pow_succ, ← ih]; rfl

theorem p3_B208_eq : Int.ofNat (2 ^ 208) = B208 := p3_ofNat_pow 2 208
theorem p3_B416_eq : Int.ofNat (2 ^ 416) = B416 := p3_ofNat_pow 2 416
theorem p3_pow8_mul (n : Nat) : 2 ^ (8 * n) = 256 ^ n := by rw [Nat.pow_mul]
theorem p3_pow2_208 : 2 ^ 208 = 256 ^ 26 := (show 208 = 8 * 26 from rfl) ▸ p3_pow8_mul 26
theorem p3_pow2_416 : 2 ^ 416 = 256 ^ 52 := (show 416 = 8 * 52 from rfl) ▸ p3_pow8_mul 52

private theorem p3_fn18_fits_lin (x y z : Nat) (hx : x < 2 * 256 ^ 9) (hy : y < 2 * 256 ^ 9) (hz : z < 2 * 256 ^ 9) :
    FitsNum (Int.ofNat x + Int.ofNat y * Int.ofNat (2 ^ 208) + Int.ofNat z * Int.ofNat (2 ^ 416)) := by
  have hofMul : ∀ a b : Nat, Int.ofNat a * Int.ofNat b = Int.ofNat (a * b) := fun _ _ => rfl
  have hofAdd : ∀ a b : Nat, Int.ofNat a + Int.ofNat b = Int.ofNat (a + b) := fun _ _ => rfl
  rw [p3_pow2_208, p3_pow2_416, hofMul, hofMul, hofAdd, hofAdd]
  have h1 : x < 256 ^ 65 := Nat.lt_of_lt_of_le (Nat.lt_trans hx (by decide : 2 * 256 ^ 9 < 256 ^ 10)) (Nat.pow_le_pow_right (by decide) (by decide))
  have h2 : y * 256 ^ 26 < 256 ^ 65 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_trans hy (by decide : 2 * 256 ^ 9 < 256 ^ 10)) (Nat.pow_pos (by decide))) (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide))
  have h3 : z * 256 ^ 52 < 256 ^ 65 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_trans hz (by decide : 2 * 256 ^ 9 < 256 ^ 10)) (Nat.pow_pos (by decide))) (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide))
  have hsum : x + y * 256 ^ 26 + z * 256 ^ 52 < 256 ^ 100 := by
    have ha := Nat.add_lt_add (Nat.add_lt_add h1 h2) h3
    rw [show 256 ^ 65 + 256 ^ 65 + 256 ^ 65 = 3 * 256 ^ 65 from by rw [Nat.succ_mul, Nat.two_mul]] at ha
    exact Nat.lt_of_lt_of_le (Nat.lt_trans ha (Nat.mul_lt_mul_of_pos_right (by decide : 3 < 256) (Nat.pow_pos (by decide))))
      (by rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by decide))
  exact fitsNum_of_nat _ hsum

private theorem p3_fn18_fits_s26 (y : Nat) (hy : y < 2 * 256 ^ 9) : FitsNum (Int.ofNat y * Int.ofNat (2 ^ 208)) := by
  have h := p3_fn18_fits_lin 0 y 0 (by decide) hy (by decide)
  rw [show Int.ofNat 0 = (0 : Int) from rfl, Int.zero_add, Int.zero_mul, Int.add_zero] at h
  exact h

private theorem p3_fn18_fits_r26 (x y : Nat) (hx : x < 2 * 256 ^ 9) (hy : y < 2 * 256 ^ 9) :
    FitsNum (Int.ofNat x + Int.ofNat y * Int.ofNat (2 ^ 208)) := by
  have h := p3_fn18_fits_lin x y 0 hx hy (by decide)
  rw [show Int.ofNat 0 = (0 : Int) from rfl, Int.zero_mul, Int.add_zero] at h
  exact h

private theorem p3_fn18_fits_s52 (z : Nat) (hz : z < 2 * 256 ^ 9) : FitsNum (Int.ofNat z * Int.ofNat (2 ^ 416)) := by
  have h := p3_fn18_fits_lin 0 0 z (by decide) (by decide) hz
  rw [show Int.ofNat 0 = (0 : Int) from rfl, Int.zero_mul, Int.zero_add, Int.zero_add] at h
  exact h

private theorem p3_fn18_fits_all (a : P3EF3) (ha : a.canonical) :
    FitsNum (a.c1 * Int.ofNat (2 ^ 208)) ∧
    FitsNum (a.c0 + a.c1 * Int.ofNat (2 ^ 208)) ∧
    FitsNum (a.c2 * Int.ofNat (2 ^ 416)) ∧
    FitsNum (a.c0 + a.c1 * Int.ofNat (2 ^ 208) + a.c2 * Int.ofNat (2 ^ 416)) ∧
    FitsNum ((a.c0 + a.c2) * Int.ofNat (2 ^ 208)) ∧
    FitsNum (a.c2 + (a.c0 + a.c2) * Int.ofNat (2 ^ 208)) ∧
    FitsNum (a.c1 * Int.ofNat (2 ^ 416)) ∧
    FitsNum (a.c2 + (a.c0 + a.c2) * Int.ofNat (2 ^ 208) + a.c1 * Int.ofNat (2 ^ 416)) ∧
    FitsNum ((a.c2 + a.c1) * Int.ofNat (2 ^ 208)) ∧
    FitsNum (a.c1 + (a.c2 + a.c1) * Int.ofNat (2 ^ 208)) ∧
    FitsNum ((a.c0 + a.c2) * Int.ofNat (2 ^ 416)) ∧
    FitsNum (a.c1 + (a.c2 + a.c1) * Int.ofNat (2 ^ 208) + (a.c0 + a.c2) * Int.ofNat (2 ^ 416)) := by
  rcases ha with ⟨ha0, ha1, ha2⟩
  let n0 := a.c0.toNat; let n1 := a.c1.toNat; let n2 := a.c2.toNat
  have e0 : a.c0 = Int.ofNat n0 := (Int.toNat_of_nonneg ha0.1).symm
  have e1 : a.c1 = Int.ofNat n1 := (Int.toNat_of_nonneg ha1.1).symm
  have e2 : a.c2 = Int.ofNat n2 := (Int.toNat_of_nonneg ha2.1).symm
  have hB1 : 18446744069414584321 < 256 ^ 9 := by decide
  have hn0 : n0 < 256 ^ 9 := by have := ha0.2; unfold P pGoldilocks at this; omega
  have hn1 : n1 < 256 ^ 9 := by have := ha1.2; unfold P pGoldilocks at this; omega
  have hn2 : n2 < 256 ^ 9 := by have := ha2.2; unfold P pGoldilocks at this; omega
  have hle2 : ∀ k : Nat, k < 256 ^ 9 → k < 2 * 256 ^ 9 := fun k hk =>
    Nat.lt_of_lt_of_le hk (Nat.le_mul_of_pos_left _ (by decide))
  have hadd2 : ∀ x y : Nat, x < 256 ^ 9 → y < 256 ^ 9 → x + y < 2 * 256 ^ 9 := fun _ _ hx hy => by
    rw [Nat.two_mul]; exact Nat.add_lt_add hx hy
  have hofAdd : ∀ x y : Nat, Int.ofNat x + Int.ofNat y = Int.ofNat (x + y) := fun _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact p3_fn18_fits_s26 n1 (hle2 _ hn1)
  · rw [e0, e1]; exact p3_fn18_fits_r26 n0 n1 (hle2 _ hn0) (hle2 _ hn1)
  · rw [e2]; exact p3_fn18_fits_s52 n2 (hle2 _ hn2)
  · rw [e0, e1, e2]; exact p3_fn18_fits_lin n0 n1 n2 (hle2 _ hn0) (hle2 _ hn1) (hle2 _ hn2)
  · rw [e0, e2, hofAdd]; exact p3_fn18_fits_s26 (n0 + n2) (hadd2 _ _ hn0 hn2)
  · rw [e0, e2, hofAdd]; exact p3_fn18_fits_r26 n2 (n0 + n2) (hle2 _ hn2) (hadd2 _ _ hn0 hn2)
  · rw [e1]; exact p3_fn18_fits_s52 n1 (hle2 _ hn1)
  · rw [e0, e1, e2, hofAdd]; exact p3_fn18_fits_lin n2 (n0 + n2) n1 (hle2 _ hn2) (hadd2 _ _ hn0 hn2) (hle2 _ hn1)
  · rw [e1, e2, hofAdd]; exact p3_fn18_fits_s26 (n2 + n1) (hadd2 _ _ hn2 hn1)
  · rw [e1, e2, hofAdd]; exact p3_fn18_fits_r26 n1 (n2 + n1) (hle2 _ hn1) (hadd2 _ _ hn2 hn1)
  · rw [e0, e2, hofAdd]; exact p3_fn18_fits_s52 (n0 + n2) (hadd2 _ _ hn0 hn2)
  · rw [e0, e1, e2, hofAdd, hofAdd]; exact p3_fn18_fits_lin n1 (n2 + n1) (n0 + n2) (hle2 _ hn1) (hadd2 _ _ hn2 hn1) (hadd2 _ _ hn0 hn2)

/-- **Certified `fn[18]` (`id=0x11`, `COLSK26`, 43 ops):** computes `(R0, R1, R2) = p3Colsk26 a`. -/
theorem cert_p3_fn18 :
    FnSpec p3FnOps_18 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 43 ∧
      ∃ (a : P3EF3) (r : List ByteArray),
        a.canonical ∧
        sin = pushP3EF3 a r ∧
        sout =
          encodeScriptNum (p3Colsk26 a).2.2 ::
          encodeScriptNum (p3Colsk26 a).2.1 ::
          encodeScriptNum (p3Colsk26 a).1 :: r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, a, r, ha, rfl, rfl⟩
  obtain ⟨hf_1s, hf_r0a, hf_2s4, hf_r0, hf_02s, hf_r1a, hf_1s4, hf_r1, hf_21s, hf_r2a, hf_02s4, hf_r2⟩ :=
    p3_fn18_fits_all a ha
  rcases ha with ⟨ha0, ha1, ha2⟩
  have h208 : Int.ofNat (2 ^ 208) = B208 := p3_B208_eq
  have h416 : Int.ofNat (2 ^ 416) = B416 := p3_B416_eq
  have h02 : FitsNum (a.c0 + a.c2) := p3_canon_add_fits ha0 ha2
  have h21 : FitsNum (a.c2 + a.c1) := p3_canon_add_fits ha2 ha1
  unfold pushP3EF3 p3Colsk26
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))))) = 43)
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) (item := encodeScriptNum a.c0) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) (item := encodeScriptNum a.c1) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_208]
  apply rt_lshift hcfg hact (by decide) rfl (fitsNum_canon ha1) (fitsNum_small 208 (by decide)) (by decide) hf_1s
  apply rt_add hcfg hact (by decide) rfl (fitsNum_canon ha0) hf_1s hf_r0a
  apply rt_over hact (by decide) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_416]
  apply rt_lshift hcfg hact (by decide) rfl (fitsNum_canon ha2) (fitsNum_small 416 (by decide)) (by decide) hf_2s4
  apply rt_add hcfg hact (by decide) rfl hf_r0a hf_2s4 hf_r0
  rw [h208, h416]
  apply rt_over hact (by decide) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) (item := encodeScriptNum a.c0) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum a.c2) rfl
  apply rt_add hcfg hact (by decide) rfl (fitsNum_canon ha0) (fitsNum_canon ha2) h02
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_208]
  apply rt_lshift hcfg hact (by decide) rfl h02 (fitsNum_small 208 (by decide)) (by decide) hf_02s
  apply rt_add hcfg hact (by decide) rfl (fitsNum_canon ha2) hf_02s hf_r1a
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum a.c1) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_416]
  apply rt_lshift hcfg hact (by decide) rfl (fitsNum_canon ha1) (fitsNum_small 416 (by decide)) (by decide) hf_1s4
  apply rt_add hcfg hact (by decide) rfl hf_r1a hf_1s4 hf_r1
  rw [h208, h416]
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum a.c1) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum a.c2) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide))
    (item := encodeScriptNum a.c1)
    (r' := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum (a.c2 + (a.c0 + a.c2) * B208 + a.c1 * B416) :: encodeScriptNum (a.c0 + a.c1 * B208 + a.c2 * B416) :: encodeScriptNum a.c2 :: encodeScriptNum a.c0 :: r) rfl
  apply rt_add hcfg hact (by decide) rfl (fitsNum_canon ha2) (fitsNum_canon ha1) h21
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_208]
  apply rt_lshift hcfg hact (by decide) rfl h21 (fitsNum_small 208 (by decide)) (by decide) hf_21s
  apply rt_add hcfg hact (by decide) rfl (fitsNum_canon ha1) hf_21s hf_r2a
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide))
    (item := encodeScriptNum a.c0)
    (r' := encodeScriptNum (a.c1 + (a.c2 + a.c1) * Int.ofNat (2 ^ 208)) :: encodeScriptNum (a.c2 + (a.c0 + a.c2) * B208 + a.c1 * B416) :: encodeScriptNum (a.c0 + a.c1 * B208 + a.c2 * B416) :: encodeScriptNum a.c2 :: r) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide))
    (item := encodeScriptNum a.c2)
    (r' := encodeScriptNum a.c0 :: encodeScriptNum (a.c1 + (a.c2 + a.c1) * Int.ofNat (2 ^ 208)) :: encodeScriptNum (a.c2 + (a.c0 + a.c2) * B208 + a.c1 * B416) :: encodeScriptNum (a.c0 + a.c1 * B208 + a.c2 * B416) :: r) rfl
  apply rt_add hcfg hact (by decide) rfl (fitsNum_canon ha0) (fitsNum_canon ha2) h02
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_416]
  apply rt_lshift hcfg hact (by decide) rfl h02 (fitsNum_small 416 (by decide)) (by decide) hf_02s4
  apply rt_add hcfg hact (by decide) rfl hf_r2a hf_02s4 hf_r2
  rw [h208, h416, Int.add_comm a.c2 a.c1]
  exact runsTo_refl _

/-- **Certified `fn[13]` (`id=0x25`, `PACK26_BUTTERFLY`, 53 ops):** exact 26-byte packed
    FRI butterfly `(x + y) + ((d2 % P) * r2 + (d1 % P) * r1 + (d0 % P) * r0) * w`. -/
theorem cert_p3_fn13 :
    FnSpec p3FnOps_13 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 53 ∧
      ∃ (x y w r0 r1 r2 : Int) (d0 d1 d2 : Nat) (rest : List ByteArray),
        d0 < 128 * 256 ^ 25 ∧ d1 < 128 * 256 ^ 25 ∧ d2 < 128 * 256 ^ 25 ∧
        x - y + p3K78 = Int.ofNat (d0 + 256 ^ 26 * (d1 + 256 ^ 26 * d2)) ∧
        FitsNum x ∧ FitsNum y ∧ FitsNum w ∧ FitsNum r0 ∧ FitsNum r1 ∧ FitsNum r2 ∧
        FitsNum (x + y) ∧ FitsNum (x - y) ∧
        let m0 := Int.ofNat d0 % P
        let m1 := Int.ofNat d1 % P
        let m2 := Int.ofNat d2 % P
        FitsNum (m2 * r2) ∧ FitsNum (m1 * r1) ∧ FitsNum (m2 * r2 + m1 * r1) ∧
        FitsNum (m0 * r0) ∧ FitsNum (m2 * r2 + m1 * r1 + m0 * r0) ∧
        FitsNum ((m2 * r2 + m1 * r1 + m0 * r0) * w) ∧
        FitsNum ((x + y) + (m2 * r2 + m1 * r1 + m0 * r0) * w) ∧
        sin = encodeScriptNum y :: encodeScriptNum x :: encodeScriptNum w ::
              encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: rest ∧
        sout = encodeScriptNum ((x + y) + (m2 * r2 + m1 * r1 + m0 * r0) * w) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, x, y, w, r0, r1, r2, d0, d1, d2, rest,
    hd0lt, hd1lt, hd2lt, hdiffEq, hx, hy, hw, hr0, hr1, hr2, hxyAdd, hxySub,
    hm2r2, hm1r1, hs21, hm0r0, hs210, hsw, hout, rfl, rfl⟩
  obtain ⟨hpad, hsz78, hx0, hx1, hx2, hd0, hd1, hd2⟩ := p3_split78_three_slots d0 d1 d2 hd0lt hd1lt hd2lt
  let v : Nat := d0 + 256 ^ 26 * (d1 + 256 ^ 26 * d2)
  let bs : ByteArray := ByteArray.mk (encodeNatFixed 78 v).toArray
  have hfitV : FitsNum (Int.ofNat v) := by
    have hv_lt : v < 128 * 256 ^ 77 := by
      have hB : 128 * 256 ^ 25 < 256 ^ 26 := by decide
      have h2 : d1 + 256 ^ 26 * d2 + 1 ≤ 256 ^ 26 * (128 * 256 ^ 25) := by
        have hm := Nat.mul_le_mul_left (256 ^ 26) (show d2 + 1 ≤ 128 * 256 ^ 25 by omega)
        rw [Nat.mul_add, Nat.mul_one] at hm; omega
      have h1 := Nat.mul_le_mul_left (256 ^ 26) h2
      rw [Nat.mul_add, Nat.mul_one] at h1
      have hpow : 256 ^ 26 * (256 ^ 26 * (128 * 256 ^ 25)) = 128 * 256 ^ 77 := by decide
      omega
    exact fitsNum_of_nat v (Nat.lt_trans hv_lt (by decide))
  have hfitDiff : FitsNum (x - y + p3K78) := by rw [hdiffEq]; exact hfitV
  have hfitD0 : FitsNum (Int.ofNat d0) := fitsNum_of_nat d0 (Nat.lt_trans hd0lt (by decide))
  have hfitD1 : FitsNum (Int.ofNat d1) := fitsNum_of_nat d1 (Nat.lt_trans hd1lt (by decide))
  have hfitD2 : FitsNum (Int.ofNat d2) := fitsNum_of_nat d2 (Nat.lt_trans hd2lt (by decide))
  have hfitM0 : FitsNum (Int.ofNat d0 % P) := fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hfitM1 : FitsNum (Int.ofNat d1 % P) := fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hfitM2 : FitsNum (Int.ofNat d2 % P) := fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hpad0_17 : padScriptNum (encodeScriptNum 0) 17 = some (ByteArray.mk (encodeNatFixed 17 0).toArray) :=
    padScriptNum_ofNat_lt_fixed 16 0 (by decide)
  have hsz17_0 : (ByteArray.mk (encodeNatFixed 17 0).toArray).size = 17 := by decide
  have hsz52 : (bs.extract 26 78).size = 52 := by rw [ba_size_extract _ _ _ (by decide), hsz78]; decide
  have hsz26_0 : (ByteArray.mk (encodeNatFixed 26 d0).toArray).size = 26 := by
    change (encodeNatFixed 26 d0).toArray.size = 26; rw [List.size_toArray, encodeNatFixed_length]
  have hsz26_1 : (ByteArray.mk (encodeNatFixed 26 d1).toArray).size = 26 := by
    change (encodeNatFixed 26 d1).toArray.size = 26; rw [List.size_toArray, encodeNatFixed_length]
  have hsz26_2 : (ByteArray.mk (encodeNatFixed 26 d2).toArray).size = 26 := by
    change (encodeNatFixed 26 d2).toArray.size = 26; rw [List.size_toArray, encodeNatFixed_length]
  have hszOps : p3FnOps_13.size = 53 := p3FnOps_13_size
  have op0 : ∀ i (hi : i < 40), p3FnOps_13[i]'(by rw [hszOps]; omega) = p3Fn13_c0[i]'hi := fun i hi => by
    simpa [Nat.zero_add] using p3Fn13_op_c0 i hi
  have op1 : ∀ i (hi : i < 13), p3FnOps_13[40 + i]'(by rw [hszOps]; omega) = p3Fn13_c1[i]'hi := p3Fn13_op_c1
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))) = 53)
  apply rt_2dup hact (by rw [hszOps]; decide) (op0 0 (by decide))
  apply rt_add hcfg hact (by rw [hszOps]; decide) (op0 1 (by decide)) hx hy hxyAdd
  apply rt_rot hact (by rw [hszOps]; decide) (op0 2 (by decide))
  apply rt_rot hact (by rw [hszOps]; decide) (op0 3 (by decide))
  apply rt_sub hcfg hact (by rw [hszOps]; decide) (op0 4 (by decide)) hx hy hxySub
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [hszOps]; decide) (op0 5 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) _ hcfg hact (by rw [hszOps]; decide) (op0 6 (by decide)) (by decide) (by decide)
  rw [p3_enc_17, show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_num2bin hcfg hact (by rw [hszOps]; decide) (op0 7 (by decide)) (fitsNum_small 17 (by decide)) (by decide) (fitsNum_small 0 (by decide)) hpad0_17
  apply rt_push (.direct 9) _ hcfg hact (by rw [hszOps]; decide) (op0 8 (by decide)) (by decide) (by decide)
  apply rt_cat hcfg hact (by rw [hszOps]; decide) (op0 9 (by decide)) (by change p3K26Bytes.size ≤ 10000; rw [p3_k26Bytes_size]; decide)
  change RunsTo _ { ops := p3FnOps_13, ip := 10, codeSep := cs, stack := p3K26Bytes :: _, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
  apply rt_dup hact (by rw [hszOps]; decide) (op0 10 (by decide))
  apply rt_dup hact (by rw [hszOps]; decide) (op0 11 (by decide))
  apply rt_cat hcfg hact (by rw [hszOps]; decide) (op0 12 (by decide)) (by rw [ba_data_append, Array.size_append]; change p3K26Bytes.size + p3K26Bytes.size ≤ 10000; rw [p3_k26Bytes_size]; decide)
  apply rt_cat hcfg hact (by rw [hszOps]; decide) (op0 13 (by decide)) (by change p3K78Bytes.size ≤ 10000; rw [p3_k78Bytes_size]; decide)
  change RunsTo _ { ops := p3FnOps_13, ip := 14, codeSep := cs, stack := p3K78Bytes :: _, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
  apply rt_bin2num hcfg hact (by rw [hszOps]; decide) (op0 14 (by decide)) (by change p3K78Bytes.size ≤ 10000; rw [p3_k78Bytes_size]; decide) p3_fits_k78
  change RunsTo _ { ops := p3FnOps_13, ip := 15, codeSep := cs, stack := encodeScriptNum p3K78 :: _, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
  apply rt_add hcfg hact (by rw [hszOps]; decide) (op0 15 (by decide)) hxySub p3_fits_k78 hfitDiff
  apply rt_push (.direct 1) _ hcfg hact (by rw [hszOps]; decide) (op0 16 (by decide)) (by decide) (by decide)
  rw [p3_enc_78, hdiffEq]
  apply rt_num2bin hcfg hact (by rw [hszOps]; decide) (op0 17 (by decide)) (fitsNum_small 78 (by decide)) (by decide) hfitV hpad
  apply rt_push (.direct 1) _ hcfg hact (by rw [hszOps]; decide) (op0 18 (by decide)) (by decide) (by decide)
  rw [p3_enc_26]
  apply rt_split hcfg hact (by rw [hszOps]; decide) (op0 19 (by decide)) (fitsNum_small 26 (by decide)) (by rw [hsz78]; decide)
  rw [hsz78, hx0]
  apply rt_push (.direct 1) _ hcfg hact (by rw [hszOps]; decide) (op0 20 (by decide)) (by decide) (by decide)
  rw [p3_enc_26]
  apply rt_split hcfg hact (by rw [hszOps]; decide) (op0 21 (by decide)) (fitsNum_small 26 (by decide)) (by rw [hsz52]; decide)
  rw [hsz52, hx1, hx2]
  apply rt_smallInt 2 hact (by rw [hszOps]; decide) (op0 22 (by decide))
  apply rt_roll hcfg hact (by rw [hszOps]; decide) (op0 23 (by decide)) (fitsNum_small 2 (by decide))
    (item := ByteArray.mk (encodeNatFixed 26 d0).toArray)
    (r' := ByteArray.mk (encodeNatFixed 26 d2).toArray :: ByteArray.mk (encodeNatFixed 26 d1).toArray :: encodeScriptNum (x + y) :: encodeScriptNum w :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: rest) rfl
  apply rt_bin2num hcfg hact (by rw [hszOps]; decide) (op0 24 (by decide)) (by change (ByteArray.mk (encodeNatFixed 26 d0).toArray).size ≤ 10000; rw [hsz26_0]; decide) (by rw [hd0]; exact hfitD0)
  rw [hd0]
  apply rt_push (.direct 9) _ hcfg hact (by rw [hszOps]; decide) (op0 25 (by decide)) (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by rw [hszOps]; decide) (op0 26 (by decide)) hfitD0 (Int.natCast_nonneg d0)
  apply rt_smallInt 2 hact (by rw [hszOps]; decide) (op0 27 (by decide))
  apply rt_roll hcfg hact (by rw [hszOps]; decide) (op0 28 (by decide)) (fitsNum_small 2 (by decide))
    (item := ByteArray.mk (encodeNatFixed 26 d1).toArray)
    (r' := encodeScriptNum (Int.ofNat d0 % P) :: ByteArray.mk (encodeNatFixed 26 d2).toArray :: encodeScriptNum (x + y) :: encodeScriptNum w :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: rest) rfl
  apply rt_bin2num hcfg hact (by rw [hszOps]; decide) (op0 29 (by decide)) (by change (ByteArray.mk (encodeNatFixed 26 d1).toArray).size ≤ 10000; rw [hsz26_1]; decide) (by rw [hd1]; exact hfitD1)
  rw [hd1]
  apply rt_push (.direct 9) _ hcfg hact (by rw [hszOps]; decide) (op0 30 (by decide)) (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by rw [hszOps]; decide) (op0 31 (by decide)) hfitD1 (Int.natCast_nonneg d1)
  apply rt_smallInt 2 hact (by rw [hszOps]; decide) (op0 32 (by decide))
  apply rt_roll hcfg hact (by rw [hszOps]; decide) (op0 33 (by decide)) (fitsNum_small 2 (by decide))
    (item := ByteArray.mk (encodeNatFixed 26 d2).toArray)
    (r' := encodeScriptNum (Int.ofNat d1 % P) :: encodeScriptNum (Int.ofNat d0 % P) :: encodeScriptNum (x + y) :: encodeScriptNum w :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: rest) rfl
  apply rt_bin2num hcfg hact (by rw [hszOps]; decide) (op0 34 (by decide)) (by change (ByteArray.mk (encodeNatFixed 26 d2).toArray).size ≤ 10000; rw [hsz26_2]; decide) (by rw [hd2]; exact hfitD2)
  rw [hd2]
  apply rt_push (.direct 9) _ hcfg hact (by rw [hszOps]; decide) (op0 35 (by decide)) (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by rw [hszOps]; decide) (op0 36 (by decide)) hfitD2 (Int.natCast_nonneg d2)
  apply rt_smallInt 5 hact (by rw [hszOps]; decide) (op0 37 (by decide))
  apply rt_roll hcfg hact (by rw [hszOps]; decide) (op0 38 (by decide)) (fitsNum_small 5 (by decide))
    (item := encodeScriptNum r2)
    (r' := encodeScriptNum (Int.ofNat d2 % P) :: encodeScriptNum (Int.ofNat d1 % P) :: encodeScriptNum (Int.ofNat d0 % P) :: encodeScriptNum (x + y) :: encodeScriptNum w :: encodeScriptNum r1 :: encodeScriptNum r0 :: rest) rfl
  apply rt_mul hcfg hact (by rw [hszOps]; decide) (op0 39 (by decide)) hfitM2 hr2 hm2r2
  apply rt_swap hact (by rw [hszOps]; decide) (op1 0 (by decide))
  apply rt_smallInt 5 hact (by rw [hszOps]; decide) (op1 1 (by decide))
  apply rt_roll hcfg hact (by rw [hszOps]; decide) (op1 2 (by decide)) (fitsNum_small 5 (by decide))
    (item := encodeScriptNum r1)
    (r' := encodeScriptNum (Int.ofNat d1 % P) :: encodeScriptNum (Int.ofNat d2 % P * r2) :: encodeScriptNum (Int.ofNat d0 % P) :: encodeScriptNum (x + y) :: encodeScriptNum w :: encodeScriptNum r0 :: rest) rfl
  apply rt_mul hcfg hact (by rw [hszOps]; decide) (op1 3 (by decide)) hfitM1 hr1 hm1r1
  apply rt_add hcfg hact (by rw [hszOps]; decide) (op1 4 (by decide)) hm2r2 hm1r1 hs21
  apply rt_swap hact (by rw [hszOps]; decide) (op1 5 (by decide))
  apply rt_smallInt 4 hact (by rw [hszOps]; decide) (op1 6 (by decide))
  apply rt_roll hcfg hact (by rw [hszOps]; decide) (op1 7 (by decide)) (fitsNum_small 4 (by decide))
    (item := encodeScriptNum r0)
    (r' := encodeScriptNum (Int.ofNat d0 % P) :: encodeScriptNum (Int.ofNat d2 % P * r2 + Int.ofNat d1 % P * r1) :: encodeScriptNum (x + y) :: encodeScriptNum w :: rest) rfl
  apply rt_mul hcfg hact (by rw [hszOps]; decide) (op1 8 (by decide)) hfitM0 hr0 hm0r0
  apply rt_add hcfg hact (by rw [hszOps]; decide) (op1 9 (by decide)) hs21 hm0r0 hs210
  apply rt_rot hact (by rw [hszOps]; decide) (op1 10 (by decide))
  apply rt_mul hcfg hact (by rw [hszOps]; decide) (op1 11 (by decide)) hs210 hw hsw
  apply rt_add hcfg hact (by rw [hszOps]; decide) (op1 12 (by decide)) hxyAdd hsw hout
  exact runsTo_refl _

end CashVM.Plonky3D28Cert
