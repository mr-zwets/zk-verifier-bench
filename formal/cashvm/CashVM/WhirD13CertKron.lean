import CashVM.WhirD13CertArith

/-!
# CashVM.WhirD13CertKron

Direct zero-`sorry` Lean 4 certification of 11 Kronecker multiplication, Poseidon2 S-box,
precomputed column-multiply, and cross-input binding `OP_DEFINE` functions extracted directly
from the exact shipped 9,877-byte `whir-m1-d13/code/blob1.hex` (`whirD13_blob1`):

- `fnBody_28` (`MULE_PK`, 70 B) — packed Kronecker multiplication `pack17 (EF3.mul a b)`
- `fnBody_0` (`MULE`, 37 B) — unpacked `EF3.mul a b` (compositional call to `fnBody_4`)
- `fnBody_22` (`SQE`, 26 B) — unpacked `EF3.sq a` (compositional call to `fnBody_4`)
- `fnBody_82` (`SBOX7_PK`, 16 B) — `sbox7PkSpec x = pack17 (EF3.sbox7 x)` (4× calls to `fnBody_28`)
- `fnBody_18` (`COLSK`, 53 B) — precomputed rotation triple `colsk a = (R0, R1, R2)` (2× calls to `fnBody_24`)
- `fnBody_14` (`MUL_COL17_PK`, 57 B) — linear combination `mulCol17Pk (R0, R1, R2) b`
- `fnBody_75` (`MUL_COL17_CANON`, 81 B) — canonical `pack17 (EF3.mul a b)` via `unpack17_mulCol17Pk`
- `fnBody_26` (`MULE_DUP3`, 8 B) — non-destructive `EF3.mul a b` preserving `a` (call to `fnBody_0`)
- `fnBody_19` (`GET_ONE_M_MULE`, 6 B) — `a · (1 - blob[off..off+24])` (calls to `1, 16, 0`)
- `fnBody_63` (`READ_IN1_AUX48`, 20 B) — cross-input extraction of `(PV_24B, PW_24B)` from Input 1
- `fnBody_66` (`READ_HEAD_SHARED`, 25 B) — cross-input `OP_PUSHDATA2` extraction of `SHARED` from Input 0

ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`.
-/

namespace CashVM.WhirD13Cert

open CashVM
open CashVM.Hoare
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec

/-! ## Shared 11-Op Kronecker 85-Byte Product & `X³ - 7` Folding Engine -/

def muleFold85Ops : Array Opcode :=
  #[.opMul,
    .push (.direct 1) (ByteArray.mk #[0x55]), .opNum2Bin,
    .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit,
    .opBin2Num, .opSmallInt 7, .opMul,
    .opSwap, .opBin2Num, .opAdd]

/-- Pure algebraic Kronecker 85-byte product & `X³ - 7` fold lemma for canonical `a, b : EF3`. -/
theorem mule_fold85_algebra (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    let a0 := a.c0.toNat; let a1 := a.c1.toNat; let a2 := a.c2.toNat
    let b0 := b.c0.toNat; let b1 := b.c1.toNat; let b2 := b.c2.toNat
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
    lo < 128 * 256 ^ 50 ∧
    hi < 128 * 256 ^ 33 ∧
    r0 < 128 * 256 ^ 16 ∧
    r1 < 128 * 256 ^ 16 ∧
    r2 < 128 * 256 ^ 16 ∧
    pack17 a * pack17 b = Int.ofNat (lo + 256 ^ 51 * hi) ∧
    Int.ofNat lo + Int.ofNat hi * 7 = Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) ∧
    Int.ofNat r0 % P = (EF3.mul a b).c0 ∧
    Int.ofNat r1 % P = (EF3.mul a b).c1 ∧
    Int.ofNat r2 % P = (EF3.mul a b).c2 := by
  intro a0 a1 a2 b0 b1 b2 s0 s1 s2 s3 s4 lo hi r0 r1 r2
  have hPnat : ∀ x : Int, FpCanon x → x.toNat < 18446744069414584321 := fun x hx => by
    have hof : Int.ofNat x.toNat = x := Int.toNat_of_nonneg hx.1
    have hlt : Int.ofNat x.toNat < Int.ofNat 18446744069414584321 := by rw [hof]; exact hx.2
    exact Int.ofNat_lt.mp hlt
  have ha0 : a0 < 18446744069414584321 := hPnat a.c0 ha.1
  have ha1 : a1 < 18446744069414584321 := hPnat a.c1 ha.2.1
  have ha2 : a2 < 18446744069414584321 := hPnat a.c2 ha.2.2
  have hb0 : b0 < 18446744069414584321 := hPnat b.c0 hb.1
  have hb1 : b1 < 18446744069414584321 := hPnat b.c1 hb.2.1
  have hb2 : b2 < 18446744069414584321 := hPnat b.c2 hb.2.2
  let Pnat : Nat := 18446744069414584321
  have hmulLt : ∀ u v : Nat, u < Pnat → v < Pnat → u * v < Pnat * Pnat := fun u v hu hv => by
    have h1 : u * v ≤ (Pnat - 1) * v := Nat.mul_le_mul_right v (by omega)
    have h2 : (Pnat - 1) * v ≤ (Pnat - 1) * (Pnat - 1) := Nat.mul_le_mul_left (Pnat - 1) (by omega)
    have h3 : (Pnat - 1) * (Pnat - 1) < Pnat * Pnat := by decide
    omega
  have hs0 : s0 < Pnat * Pnat := hmulLt a0 b0 ha0 hb0
  have hs1 : s1 < 2 * (Pnat * Pnat) := by
    have := hmulLt a0 b1 ha0 hb1; have := hmulLt a1 b0 ha1 hb0; omega
  have hs2 : s2 < 3 * (Pnat * Pnat) := by
    have := hmulLt a0 b2 ha0 hb2; have := hmulLt a1 b1 ha1 hb1; have := hmulLt a2 b0 ha2 hb0; omega
  have hs3 : s3 < 2 * (Pnat * Pnat) := by
    have := hmulLt a1 b2 ha1 hb2; have := hmulLt a2 b1 ha2 hb1; omega
  have hs4 : s4 < Pnat * Pnat := hmulLt a2 b2 ha2 hb2
  have h15pp : 15 * (Pnat * Pnat) < 128 * 256 ^ 16 := by
    have hP64 : Pnat < 2 ^ 64 := by decide
    have hpp : Pnat * Pnat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt hP64 hP64
    have hpow : 15 * (2 ^ 64 * 2 ^ 64) ≤ 128 * 256 ^ 16 := by
      have h1 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
      have h2 : 128 * 256 ^ 16 = 128 * (2 ^ 8) ^ 16 := rfl
      rw [h1, h2, ← Nat.pow_mul]
      exact Nat.mul_le_mul_right (2 ^ 128) (by decide : 15 ≤ 128)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hpp (by decide)) hpow
  have hr0 : r0 < 128 * 256 ^ 16 := by
    have hlt : r0 < 15 * (Pnat * Pnat) := by
      dsimp [r0]
      have h7 : 7 * s3 < 7 * (2 * (Pnat * Pnat)) := Nat.mul_lt_mul_of_pos_left hs3 (by decide)
      have hsum : s0 + 7 * s3 < Pnat * Pnat + 7 * (2 * (Pnat * Pnat)) := Nat.add_lt_add hs0 h7
      have heq : Pnat * Pnat + 7 * (2 * (Pnat * Pnat)) = 15 * (Pnat * Pnat) := by
        let x := Pnat * Pnat; change x + 7 * (2 * x) = 15 * x; omega
      exact heq ▸ hsum
    exact Nat.lt_trans hlt h15pp
  have hr1 : r1 < 128 * 256 ^ 16 := by
    have hlt : r1 < 15 * (Pnat * Pnat) := by
      dsimp [r1]
      have h7 : 7 * s4 < 7 * (Pnat * Pnat) := Nat.mul_lt_mul_of_pos_left hs4 (by decide)
      have hsum : s1 + 7 * s4 < 2 * (Pnat * Pnat) + 7 * (Pnat * Pnat) := Nat.add_lt_add hs1 h7
      have hle : 2 * (Pnat * Pnat) + 7 * (Pnat * Pnat) ≤ 15 * (Pnat * Pnat) := by
        let x := Pnat * Pnat; change 2 * x + 7 * x ≤ 15 * x; omega
      exact Nat.lt_of_lt_of_le hsum hle
    exact Nat.lt_trans hlt h15pp
  have hr2 : r2 < 128 * 256 ^ 16 := by
    have hlt : r2 < 15 * (Pnat * Pnat) := by
      dsimp [r2]
      have hle : 3 * (Pnat * Pnat) ≤ 15 * (Pnat * Pnat) := by
        let x := Pnat * Pnat; change 3 * x ≤ 15 * x; omega
      exact Nat.lt_of_lt_of_le hs2 hle
    exact Nat.lt_trans hlt h15pp
  have h256 : 128 * 256 ^ 16 < 256 ^ 17 := by
    rw [show (256 ^ 17 : Nat) = 256 * 256 ^ 16 by rw [Nat.pow_succ, Nat.mul_comm]]
    exact Nat.mul_lt_mul_of_pos_right (by decide : 128 < 256) (Nat.pow_pos (by decide : 0 < 256))
  have hlo : lo < 128 * 256 ^ 50 := by
    have hstep1 : s1 + 256 ^ 17 * s2 + 1 ≤ 256 ^ 17 * (128 * 256 ^ 16) := by
      have : s2 + 1 ≤ 128 * 256 ^ 16 := by omega
      have hm := Nat.mul_le_mul_left (256 ^ 17) this
      rw [Nat.mul_add, Nat.mul_one] at hm; omega
    have hm2 := Nat.mul_le_mul_left (256 ^ 17) hstep1
    rw [Nat.mul_add, Nat.mul_one] at hm2
    have h50 : 256 ^ 17 * (256 ^ 17 * (128 * 256 ^ 16)) = 128 * 256 ^ 50 := by
      calc 256 ^ 17 * (256 ^ 17 * (128 * 256 ^ 16))
          = 128 * (256 ^ 17 * (256 ^ 17 * 256 ^ 16)) := by ac_rfl
        _ = 128 * 256 ^ 50 := by rw [← Nat.pow_add, ← Nat.pow_add]
    omega
  have hhi : hi < 128 * 256 ^ 33 := by
    have : s4 + 1 ≤ 128 * 256 ^ 16 := by omega
    have hm := Nat.mul_le_mul_left (256 ^ 17) this
    rw [Nat.mul_add, Nat.mul_one] at hm
    have h33 : 256 ^ 17 * (128 * 256 ^ 16) = 128 * 256 ^ 33 := by
      calc 256 ^ 17 * (128 * 256 ^ 16)
          = 128 * (256 ^ 17 * 256 ^ 16) := by ac_rfl
        _ = 128 * 256 ^ 33 := by rw [← Nat.pow_add]
    omega
  have hca0 : Int.ofNat a0 = a.c0 := Int.toNat_of_nonneg ha.1.1
  have hca1 : Int.ofNat a1 = a.c1 := Int.toNat_of_nonneg ha.2.1.1
  have hca2 : Int.ofNat a2 = a.c2 := Int.toNat_of_nonneg ha.2.2.1
  have hcb0 : Int.ofNat b0 = b.c0 := Int.toNat_of_nonneg hb.1.1
  have hcb1 : Int.ofNat b1 = b.c1 := Int.toNat_of_nonneg hb.2.1.1
  have hcb2 : Int.ofNat b2 = b.c2 := Int.toNat_of_nonneg hb.2.2.1
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  have hB3 : (256 : Nat) ^ 51 = 256 ^ 17 * (256 ^ 17 * 256 ^ 17) := by decide
  have hprod : pack17 a * pack17 b = Int.ofNat (lo + 256 ^ 51 * hi) := by
    unfold pack17
    rw [← hca0, ← hca1, ← hca2, ← hcb0, ← hcb1, ← hcb2, hB1, hB2]
    change Int.ofNat ((a0 + a1 * 256 ^ 17 + a2 * (256 ^ 17 * 256 ^ 17)) *
                      (b0 + b1 * 256 ^ 17 + b2 * (256 ^ 17 * 256 ^ 17))) =
           Int.ofNat (lo + 256 ^ 51 * hi)
    congr 1
    simp only [lo, hi, s0, s1, s2, s3, s4, hB3]
    let B : Nat := 256 ^ 17
    change (a0 + a1 * B + a2 * (B * B)) * (b0 + b1 * B + b2 * (B * B)) =
      a0 * b0 + B * (a0 * b1 + a1 * b0 + B * (a0 * b2 + a1 * b1 + a2 * b0)) +
      B * (B * B) * (a1 * b2 + a2 * b1 + B * (a2 * b2))
    simp only [Nat.add_mul, Nat.mul_add]
    have e1 : a1 * B * b0 = B * (a1 * b0) := by rw [Nat.mul_assoc, Nat.mul_comm B b0, ← Nat.mul_assoc, Nat.mul_comm a1 b0, Nat.mul_comm (b0 * a1) B, Nat.mul_comm b0 a1]
    have e2 : a0 * (b1 * B) = B * (a0 * b1) := by rw [Nat.mul_comm b1 B, ← Nat.mul_assoc, Nat.mul_comm a0 B, Nat.mul_assoc]
    have e3 : a1 * B * (b1 * B) = B * (B * (a1 * b1)) := by
      calc a1 * B * (b1 * B) = (a1 * b1) * (B * B) := by rw [Nat.mul_assoc, ← Nat.mul_assoc B b1 B, Nat.mul_comm B b1, Nat.mul_assoc b1 B B, ← Nat.mul_assoc]
        _ = B * (B * (a1 * b1)) := by rw [Nat.mul_comm (a1 * b1) (B * B), Nat.mul_assoc]
    have e4 : a0 * (b2 * (B * B)) = B * (B * (a0 * b2)) := by
      calc a0 * (b2 * (B * B)) = (a0 * b2) * (B * B) := (Nat.mul_assoc a0 b2 (B * B)).symm
        _ = B * (B * (a0 * b2)) := by rw [Nat.mul_comm (a0 * b2) (B * B), Nat.mul_assoc]
    have e5 : a2 * (B * B) * b0 = B * (B * (a2 * b0)) := by
      calc a2 * (B * B) * b0 = (a2 * b0) * (B * B) := by rw [Nat.mul_assoc, Nat.mul_comm (B * B) b0, ← Nat.mul_assoc]
        _ = B * (B * (a2 * b0)) := by rw [Nat.mul_comm (a2 * b0) (B * B), Nat.mul_assoc]
    have e6 : a1 * B * (b2 * (B * B)) = B * (B * B) * (a1 * b2) := by
      calc a1 * B * (b2 * (B * B)) = (a1 * b2) * (B * (B * B)) := by
            rw [Nat.mul_assoc a1 B, ← Nat.mul_assoc B b2 (B * B), Nat.mul_comm B b2, Nat.mul_assoc b2 B (B * B), ← Nat.mul_assoc]
        _ = B * (B * B) * (a1 * b2) := Nat.mul_comm _ _
    have e7 : a2 * (B * B) * (b1 * B) = B * (B * B) * (a2 * b1) := by
      calc a2 * (B * B) * (b1 * B) = (a2 * b1) * ((B * B) * B) := by
            rw [Nat.mul_assoc a2 (B * B), ← Nat.mul_assoc (B * B) b1 B, Nat.mul_comm (B * B) b1, Nat.mul_assoc b1 (B * B) B, ← Nat.mul_assoc]
        _ = B * (B * B) * (a2 * b1) := by rw [Nat.mul_assoc B B B, Nat.mul_comm]
    have e8 : a2 * (B * B) * (b2 * (B * B)) = B * (B * B) * (B * (a2 * b2)) := by
      calc a2 * (B * B) * (b2 * (B * B)) = (a2 * b2) * ((B * B) * (B * B)) := by
            rw [Nat.mul_assoc a2 (B * B), ← Nat.mul_assoc (B * B) b2 (B * B), Nat.mul_comm (B * B) b2, Nat.mul_assoc b2 (B * B) (B * B), ← Nat.mul_assoc]
        _ = B * (B * B) * (B * (a2 * b2)) := by
            rw [Nat.mul_comm (a2 * b2) _, Nat.mul_assoc B B (B * B), ← Nat.mul_assoc (B * (B * B)) B (a2 * b2)]
            simp only [Nat.mul_assoc]
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    omega
  have hfold : Int.ofNat lo + Int.ofNat hi * 7 = Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) := by
    change Int.ofNat (lo + hi * 7) = Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))
    congr 1
    simp only [lo, hi, r0, r1, r2, Nat.mul_add, Nat.add_mul]
    have h7 : 256 ^ 17 * s4 * 7 = 256 ^ 17 * (7 * s4) := by rw [Nat.mul_assoc, Nat.mul_comm s4 7]
    rw [h7]; omega
  have hc0 : Int.ofNat r0 % P = (EF3.mul a b).c0 := by
    unfold EF3.mul; dsimp only; rw [← hca0, ← hca1, ← hca2, ← hcb0, ← hcb1, ← hcb2]; rfl
  have hc1 : Int.ofNat r1 % P = (EF3.mul a b).c1 := by
    unfold EF3.mul; dsimp only; rw [← hca0, ← hca1, ← hca2, ← hcb0, ← hcb1, ← hcb2]; rfl
  have hc2 : Int.ofNat r2 % P = (EF3.mul a b).c2 := by
    unfold EF3.mul; dsimp only; rw [← hca0, ← hca1, ← hca2, ← hcb0, ← hcb1, ← hcb2]; rfl
  exact ⟨hlo, hhi, hr0, hr1, hr2, hprod, hfold, hc0, hc1, hc2⟩

/-- Reusable 11-op Kronecker product & `X³ - 7` fold step (`MUL 85 NUM2BIN 51 SPLIT BIN2NUM 7 MUL SWAP BIN2NUM ADD`). -/
theorem run_mule_fold85 (ops : Array Opcode) (base : Nat) (hszOps : base + 11 ≤ ops.size)
    (hblock : ∀ k : Nat, (hk : k < 11) → ops[base + k]'(by omega) = muleFold85Ops[k]'hk)
    (st : VmState) (a b : EF3) (rest : List ByteArray) (ha : a.canonical) (hb : b.canonical)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = ops) (hip : st.ip = base)
    (hs : st.stack = encodeScriptNum (pack17 b) :: encodeScriptNum (pack17 a) :: rest) :
    let a0 := a.c0.toNat; let a1 := a.c1.toNat; let a2 := a.c2.toNat
    let b0 := b.c0.toNat; let b1 := b.c1.toNat; let b2 := b.c2.toNat
    let r0 := a0 * b0 + 7 * (a1 * b2 + a2 * b1)
    let r1 := a0 * b1 + a1 * b0 + 7 * (a2 * b2)
    let r2 := a0 * b2 + a1 * b1 + a2 * b0
    RunsTo 11 st
      { st with
        stack := encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest,
        ip := base + 11 } := by
  cases st with | mk ops0 ip0 cs sk0 alt ctrl fn tx idx cfg err =>
  dsimp only at he hcfg hact hops hip hs ⊢
  cases hops; cases hip; cases he; cases hs
  let a0 := a.c0.toNat; let a1 := a.c1.toNat; let a2 := a.c2.toNat
  let b0 := b.c0.toNat; let b1 := b.c1.toNat; let b2 := b.c2.toNat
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
  have ⟨hlo, hhi, hr0, hr1, hr2, hprod, hfold, _, _, _⟩ := mule_fold85_algebra a b ha hb
  let bs85 := ByteArray.mk (encodeNatFixed 85 (lo + 256 ^ 51 * hi)).toArray
  have ⟨hpad85, hsz85, hexLo, hexHi, hdecLo, hdecHi⟩ := split85_at_51 lo hi hlo hhi
  have hlo' : lo < 128 * 256 ^ 50 := hlo
  have hhi' : hi < 128 * 256 ^ 33 := hhi
  have hr0' : r0 < 128 * 256 ^ 16 := hr0
  have hr1' : r1 < 128 * 256 ^ 16 := hr1
  have hr2' : r2 < 128 * 256 ^ 16 := hr2
  have hprodFits : FitsNum (pack17 a * pack17 b) := by
    rw [hprod]
    have hlt : lo + 256 ^ 51 * hi < 256 ^ 85 := by
      have h1 : lo < 256 ^ 51 := by
        have hlt50 : 128 * 256 ^ 50 < 256 ^ 51 := by decide
        omega
      have h2 : hi + 1 ≤ 128 * 256 ^ 33 := by omega
      have hm := Nat.mul_le_mul_left (256 ^ 51) h2
      rw [Nat.mul_add, Nat.mul_one] at hm
      have h85 : 256 ^ 51 * (128 * 256 ^ 33) < 256 ^ 85 := by decide
      omega
    exact fitsNum_of_nonneg_lt (bound := Int.ofNat (256 ^ 85)) (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt) (by decide)
  have hloFits : FitsNum (Int.ofNat lo) :=
    fitsNum_of_nonneg_lt (bound := Int.ofNat (128 * 256 ^ 50)) (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlo) (by decide)
  have hhiFits : FitsNum (Int.ofNat hi) :=
    fitsNum_of_nonneg_lt (bound := Int.ofNat (128 * 256 ^ 33)) (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hhi) (by decide)
  have hhi7Fits : FitsNum (Int.ofNat hi * 7) :=
    fitsNum_of_nonneg_lt (bound := Int.ofNat (128 * 256 ^ 33) * 7)
      (Int.mul_nonneg (Int.natCast_nonneg _) (by decide))
      (Int.mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hhi) (by decide)) (by decide)
  have hresFits : FitsNum (Int.ofNat lo + Int.ofNat hi * 7) := by
    rw [hfold]
    have hlt : r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2) < 256 ^ 51 := by
      have h256 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
      have h1 : r1 + 256 ^ 17 * r2 + 1 ≤ 256 ^ 17 * (128 * 256 ^ 16) := by
        have : r2 + 1 ≤ 128 * 256 ^ 16 := by omega
        have hm := Nat.mul_le_mul_left (256 ^ 17) this
        rw [Nat.mul_add, Nat.mul_one] at hm
        omega
      have hm2 := Nat.mul_le_mul_left (256 ^ 17) h1
      rw [Nat.mul_add, Nat.mul_one] at hm2
      have h50 : 256 ^ 17 * (256 ^ 17 * (128 * 256 ^ 16)) < 256 ^ 51 := by decide
      omega
    exact fitsNum_of_nonneg_lt (bound := Int.ofNat (256 ^ 51)) (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt) (by decide)
  have hloSz : (ByteArray.mk (encodeNatFixed 51 lo).toArray).data.size = 51 := by
    rw [List.size_toArray, encodeNatFixed_length]
  have hhiSz : (ByteArray.mk (encodeNatFixed 34 hi).toArray).data.size = 34 := by
    rw [List.size_toArray, encodeNatFixed_length]
  let st0 : VmState := {
    ops := ops, ip := base, codeSep := cs,
    stack := encodeScriptNum (pack17 b) :: encodeScriptNum (pack17 a) :: rest,
    altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_mul st0 (pack17 a) (pack17 b) rest rfl hcfg hact (by dsimp [st0]; omega) (hblock 0 (by decide))
    (fitsNum_pack17 ha) (fitsNum_pack17 hb) hprodFits rfl
  rw [hprod] at h0
  have h1 := step1_push { st0 with stack := encodeScriptNum (Int.ofNat (lo + 256 ^ 51 * hi)) :: rest, ip := base + 1 }
    (.direct 1) (ByteArray.mk #[0x55]) rfl hcfg hact (by dsimp [st0]; omega) (hblock 1 (by decide)) (by decide) (by decide)
  rw [← encodeScriptNum_85] at h1
  have h2 := step1_num2bin { st0 with stack := encodeScriptNum (Int.ofNat 85) :: encodeScriptNum (Int.ofNat (lo + 256 ^ 51 * hi)) :: rest, ip := base + 2 }
    85 (Int.ofNat (lo + 256 ^ 51 * hi)) bs85 rest rfl hcfg hact (by dsimp [st0]; omega) (hblock 2 (by decide))
    (fitsNum_small 85 (by decide)) (by decide) (by rw [← hprod]; exact hprodFits) rfl hpad85
  have h3 := step1_push { st0 with stack := bs85 :: rest, ip := base + 3 }
    (.direct 1) (ByteArray.mk #[0x33]) rfl hcfg hact (by dsimp [st0]; omega) (hblock 3 (by decide)) (by decide) (by decide)
  rw [← encodeScriptNum_51] at h3
  have h4 := step1_split { st0 with stack := encodeScriptNum (Int.ofNat 51) :: bs85 :: rest, ip := base + 4 }
    51 bs85 rest rfl hcfg hact (by dsimp [st0]; omega) (hblock 4 (by decide)) (fitsNum_small 51 (by decide)) rfl (by rw [hsz85]; decide)
  rw [hsz85, hexLo, hexHi] at h4
  have h5 := step1_bin2num { st0 with stack := ByteArray.mk (encodeNatFixed 34 hi).toArray :: ByteArray.mk (encodeNatFixed 51 lo).toArray :: rest, ip := base + 5 }
    (ByteArray.mk (encodeNatFixed 34 hi).toArray) (ByteArray.mk (encodeNatFixed 51 lo).toArray :: rest)
    rfl hcfg hact (by dsimp [st0]; omega) (hblock 5 (by decide)) rfl (by rw [hhiSz]; decide) (by rw [hdecHi]; exact hhiFits)
  rw [hdecHi] at h5
  have h6 := step1_smallInt { st0 with stack := encodeScriptNum (Int.ofNat hi) :: ByteArray.mk (encodeNatFixed 51 lo).toArray :: rest, ip := base + 6 }
    7 rfl hact (by dsimp [st0]; omega) (hblock 6 (by decide))
  have h7 := step1_mul { st0 with stack := encodeScriptNum 7 :: encodeScriptNum (Int.ofNat hi) :: ByteArray.mk (encodeNatFixed 51 lo).toArray :: rest, ip := base + 7 }
    (Int.ofNat hi) 7 (ByteArray.mk (encodeNatFixed 51 lo).toArray :: rest)
    rfl hcfg hact (by dsimp [st0]; omega) (hblock 7 (by decide)) hhiFits (fitsNum_small 7 (by decide)) hhi7Fits rfl
  have h8 := step1_swap { st0 with stack := encodeScriptNum (Int.ofNat hi * 7) :: ByteArray.mk (encodeNatFixed 51 lo).toArray :: rest, ip := base + 8 }
    (encodeScriptNum (Int.ofNat hi * 7)) (ByteArray.mk (encodeNatFixed 51 lo).toArray) rest
    rfl hact (by dsimp [st0]; omega) (hblock 8 (by decide)) rfl
  have h9 := step1_bin2num { st0 with stack := ByteArray.mk (encodeNatFixed 51 lo).toArray :: encodeScriptNum (Int.ofNat hi * 7) :: rest, ip := base + 9 }
    (ByteArray.mk (encodeNatFixed 51 lo).toArray) (encodeScriptNum (Int.ofNat hi * 7) :: rest)
    rfl hcfg hact (by dsimp [st0]; omega) (hblock 9 (by decide)) rfl (by rw [hloSz]; decide) (by rw [hdecLo]; exact hloFits)
  rw [hdecLo] at h9
  have h10 := step1_add { st0 with stack := encodeScriptNum (Int.ofNat lo) :: encodeScriptNum (Int.ofNat hi * 7) :: rest, ip := base + 10 }
    (Int.ofNat hi * 7) (Int.ofNat lo) rest rfl hcfg hact (by dsimp [st0]; omega) (hblock 10 (by decide))
    hhi7Fits hloFits (by rw [Int.add_comm]; exact hresFits) rfl
  rw [Int.add_comm (Int.ofNat hi * 7), hfold] at h10
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h6 h7) h8) h9) h10
  exact runsTo_trans hA hB

/-! ## Certified `fnBody_28` (`MULE_PK`, 70 B), `fnBody_0` (`MULE`, 37 B), `fnBody_22` (`SQE`, 26 B), `fnBody_82` (`SBOX7_PK`, 16 B) -/

def fnOps_28 : Array Opcode := muleFold85Ops ++ fnOps_8

theorem decode_fnBody_28 : decodeBytecode fnBody_28 = some fnOps_28 :=
  decode_of_list_eq fnBody_28 fnOps_28 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- **Certified `fnBody_28` (`MULE_PK`, 70 B):** packed Kronecker multiplication `pack17 (EF3.mul a b)`
    on the exact shipped bytecode of `whir-m1-d13`! -/
theorem cert_fn28_MULE_PK :
    FnSpec fnOps_28 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 34 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum (pack17 b) :: encodeScriptNum (pack17 a) :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.mul a b)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, a, b, rest, ha, hb, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have ⟨_, _, hr0, hr1, hr2, _, _, hc0, hc1, hc2⟩ := mule_fold85_algebra a b ha hb
  let s0 : VmState := {
    ops := fnOps_28, ip := 0, codeSep := cs,
    stack := encodeScriptNum (pack17 b) :: encodeScriptNum (pack17 a) :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hfold := run_mule_fold85 fnOps_28 0 (by decide)
    (fun k hk => by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    s0 a b rest ha hb rfl hcfg hact rfl rfl rfl
  let a0 := a.c0.toNat; let a1 := a.c1.toNat; let a2 := a.c2.toNat
  let b0 := b.c0.toNat; let b1 := b.c1.toNat; let b2 := b.c2.toNat
  let r0 := a0 * b0 + 7 * (a1 * b2 + a2 * b1)
  let r1 := a0 * b1 + a1 * b0 + 7 * (a2 * b2)
  let r2 := a0 * b2 + a1 * b1 + a2 * b0
  have hcan := run_canon17_block fnOps_28 11 (by decide)
    (fun k hk => by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
                k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
                k = 20 ∨ k = 21 ∨ k = 22 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    { s0 with stack := encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest, ip := 11 }
    r0 r1 r2 rest hr0 hr1 hr2 rfl hcfg hact rfl rfl rfl
  have htot := runsTo_trans hfold hcan
  have hmulEq : (⟨Int.ofNat r0 % P, Int.ofNat r1 % P, Int.ofNat r2 % P⟩ : EF3) = EF3.mul a b := by
    cases hm : EF3.mul a b with | mk m0 m1 m2 =>
    rw [hm] at hc0 hc1 hc2; dsimp only at hc0 hc1 hc2; rw [hc0, hc1, hc2]
  rw [hmulEq] at htot
  exact htot

def fnOps_0 : Array Opcode :=
  pack17SixOps ++ #[.opToAltStack] ++ pack17SixOps ++ #[.opFromAltStack] ++ muleFold85Ops ++ #[.opSmallInt 4, .opInvoke]

theorem decode_fnBody_0 : decodeBytecode fnBody_0 = some fnOps_0 :=
  decode_of_list_eq fnBody_0 fnOps_0 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- **Certified `fnBody_0` (`MULE`, 37 B):** exact Goldilocks³ multiplication `EF3.mul a b`
    via Kronecker packing, 85-byte fold, and compositional call to `fnBody_4` (`UNPK_SK`). -/
theorem cert_fn0_MULE :
    FnSpec fnOps_0 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13Table fn ∧ cost = 46 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.mul a b).c2 ::
               encodeScriptNum (EF3.mul a b).c1 ::
               encodeScriptNum (EF3.mul a b).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, a, b, rest, ha, hb, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have ⟨_, _, hr0, hr1, hr2, _, _, hc0, hc1, hc2⟩ := mule_fold85_algebra a b ha hb
  let s0 : VmState := {
    ops := fnOps_0, ip := 0, codeSep := cs,
    stack := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
             encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hpB := run_pack17_six fnOps_0 0 (by decide)
    (fun k hk => by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    s0 b (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) hb rfl hcfg hact rfl rfl rfl
  have hta := step1_toAltStack { s0 with stack := encodeScriptNum (pack17 b) :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 6 }
    (encodeScriptNum (pack17 b)) (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have hpA := run_pack17_six fnOps_0 7 (by decide)
    (fun k hk => by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (pack17 b) :: altOut, ip := 7 }
    a rest ha rfl hcfg hact rfl rfl rfl
  have hfa := step1_fromAltStack { s0 with stack := encodeScriptNum (pack17 a) :: rest, altStack := encodeScriptNum (pack17 b) :: altOut, ip := 13 }
    (encodeScriptNum (pack17 b)) altOut rfl hact (by dsimp [s0]; decide) rfl rfl
  have hfold := run_mule_fold85 fnOps_0 14 (by decide)
    (fun k hk => by have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
                    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    { s0 with stack := encodeScriptNum (pack17 b) :: encodeScriptNum (pack17 a) :: rest, ip := 14 }
    a b rest ha hb rfl hcfg hact rfl rfl rfl
  let a0 := a.c0.toNat; let a1 := a.c1.toNat; let a2 := a.c2.toNat
  let b0 := b.c0.toNat; let b1 := b.c1.toNat; let b2 := b.c2.toNat
  let r0 := a0 * b0 + 7 * (a1 * b2 + a2 * b1)
  let r1 := a0 * b1 + a1 * b0 + 7 * (a2 * b2)
  let r2 := a0 * b2 + a1 * b1 + a2 * b0
  have h4b : encodeScriptNum (Int.ofNat 4) = ByteArray.mk #[0x04] :=
    encodeScriptNum_of_pos_bytes 4 [0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h25 := step1_smallInt { s0 with stack := encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest, ip := 25 }
    4 rfl hact (by dsimp [s0]; decide) rfl
  rw [h4b] at h25
  have h26 := invoke_spec_fn cert_fn4_UNPK_SK
    { s0 with stack := ByteArray.mk #[0x04] :: encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest, ip := 26 }
    (ByteArray.mk #[0x04]) fnBody_4
    (encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest)
    (encodeScriptNum (Int.ofNat r2 % P) :: encodeScriptNum (Int.ofNat r1 % P) :: encodeScriptNum (Int.ofNat r0 % P) :: rest)
    altOut fnOut 19
    rfl hact (by dsimp [s0]; decide) rfl rfl (fnLookup_of_hasTable htbl fnLookup_4) decode_fnBody_4
    ⟨hcfg, rfl, rfl, rfl, r0, r1, r2, rest, hr0, hr1, hr2, rfl, rfl⟩
  have htot := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hpB hta) hpA) hfa) hfold) h25) h26
  rw [hc0, hc1, hc2] at htot
  exact htot

def fnOps_22 : Array Opcode :=
  pack17SixOps ++ #[.opDup] ++ muleFold85Ops ++ #[.opSmallInt 4, .opInvoke]

theorem decode_fnBody_22 : decodeBytecode fnBody_22 = some fnOps_22 :=
  decode_of_list_eq fnBody_22 fnOps_22 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- **Certified `fnBody_22` (`SQE`, 26 B):** exact Goldilocks³ squaring `EF3.sq a`
    via Kronecker packing, 85-byte fold, and compositional call to `fnBody_4` (`UNPK_SK`). -/
theorem cert_fn22_SQE :
    FnSpec fnOps_22 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13Table fn ∧ cost = 39 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (rest : List ByteArray),
        a.canonical ∧
        sin = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.sq a).c2 ::
               encodeScriptNum (EF3.sq a).c1 ::
               encodeScriptNum (EF3.sq a).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, a, rest, ha, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have ⟨_, _, hr0, hr1, hr2, _, _, hc0, hc1, hc2⟩ := mule_fold85_algebra a a ha ha
  let s0 : VmState := {
    ops := fnOps_22, ip := 0, codeSep := cs,
    stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hpA := run_pack17_six fnOps_22 0 (by decide)
    (fun k hk => by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    s0 a rest ha rfl hcfg hact rfl rfl rfl
  have hdup := step1_dup { s0 with stack := encodeScriptNum (pack17 a) :: rest, ip := 6 }
    (encodeScriptNum (pack17 a)) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have hfold := run_mule_fold85 fnOps_22 7 (by decide)
    (fun k hk => by have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
                    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    { s0 with stack := encodeScriptNum (pack17 a) :: encodeScriptNum (pack17 a) :: rest, ip := 7 }
    a a rest ha ha rfl hcfg hact rfl rfl rfl
  let a0 := a.c0.toNat; let a1 := a.c1.toNat; let a2 := a.c2.toNat
  let r0 := a0 * a0 + 7 * (a1 * a2 + a2 * a1)
  let r1 := a0 * a1 + a1 * a0 + 7 * (a2 * a2)
  let r2 := a0 * a2 + a1 * a1 + a2 * a0
  have h4b : encodeScriptNum (Int.ofNat 4) = ByteArray.mk #[0x04] :=
    encodeScriptNum_of_pos_bytes 4 [0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h18 := step1_smallInt { s0 with stack := encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest, ip := 18 }
    4 rfl hact (by dsimp [s0]; decide) rfl
  rw [h4b] at h18
  have h19 := invoke_spec_fn cert_fn4_UNPK_SK
    { s0 with stack := ByteArray.mk #[0x04] :: encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest, ip := 19 }
    (ByteArray.mk #[0x04]) fnBody_4
    (encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest)
    (encodeScriptNum (Int.ofNat r2 % P) :: encodeScriptNum (Int.ofNat r1 % P) :: encodeScriptNum (Int.ofNat r0 % P) :: rest)
    altOut fnOut 19
    rfl hact (by dsimp [s0]; decide) rfl rfl (fnLookup_of_hasTable htbl fnLookup_4) decode_fnBody_4
    ⟨hcfg, rfl, rfl, rfl, r0, r1, r2, rest, hr0, hr1, hr2, rfl, rfl⟩
  have htot := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hpA hdup) hfold) h18) h19
  rw [hc0, hc1, hc2] at htot
  exact htot

def fnOps_82 : Array Opcode :=
  #[.opDup, .opDup, .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke,
    .opOver, .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke,
    .opDup, .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke]

theorem decode_fnBody_82 : decodeBytecode fnBody_82 = some fnOps_82 :=
  decode_of_list_eq fnBody_82 fnOps_82 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- **Certified `fnBody_82` (`SBOX7_PK`, 16 B):** exact Poseidon2 degree-7 S-box
    `pack17 x ↦ pack17 (EF3.sbox7 x) = sbox7PkSpec x` via 4 compositional calls to `fnBody_28` (`MULE_PK`)! -/
theorem cert_fn82_SBOX7_PK :
    FnSpec fnOps_82 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13Table fn ∧ cost = 148 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x : EF3) (rest : List ByteArray),
        x.canonical ∧
        sin = encodeScriptNum (pack17 x) :: rest ∧
        sout = encodeScriptNum (sbox7PkSpec x) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, x, rest, hx, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let x2 := EF3.sq x
  let x3 := EF3.mul x2 x
  let x6 := EF3.sq x3
  let x7 := EF3.mul x6 x
  have hx2 : x2.canonical := EF3.sq_canonical x
  have hx3 : x3.canonical := EF3.mul_canonical x2 x
  have hx6 : x6.canonical := EF3.sq_canonical x3
  have hlk28 := fnLookup_of_hasTable htbl fnLookup_28
  let s0 : VmState := {
    ops := fnOps_82, ip := 0, codeSep := cs, stack := encodeScriptNum (pack17 x) :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_dup s0 (encodeScriptNum (pack17 x)) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h1 := step1_dup { s0 with stack := encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x) :: rest, ip := 1 }
    (encodeScriptNum (pack17 x)) (encodeScriptNum (pack17 x) :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h2 := step1_push { s0 with stack := encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x) :: rest, ip := 2 }
    (.direct 1) (ByteArray.mk #[0x1c]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h3 := invoke_spec_fn cert_fn28_MULE_PK
    { s0 with stack := ByteArray.mk #[0x1c] :: encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x) :: rest, ip := 3 }
    (ByteArray.mk #[0x1c]) fnBody_28
    (encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x) :: rest)
    (encodeScriptNum (pack17 x2) :: encodeScriptNum (pack17 x) :: rest) altOut fnOut 34
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk28 decode_fnBody_28
    ⟨hcfg, rfl, rfl, rfl, x, x, encodeScriptNum (pack17 x) :: rest, hx, hx, rfl, rfl⟩
  have h4 := step1_over { s0 with stack := encodeScriptNum (pack17 x2) :: encodeScriptNum (pack17 x) :: rest, ip := 4 }
    (encodeScriptNum (pack17 x2)) (encodeScriptNum (pack17 x)) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h5 := step1_push { s0 with stack := encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x2) :: encodeScriptNum (pack17 x) :: rest, ip := 5 }
    (.direct 1) (ByteArray.mk #[0x1c]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h6 := invoke_spec_fn cert_fn28_MULE_PK
    { s0 with stack := ByteArray.mk #[0x1c] :: encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x2) :: encodeScriptNum (pack17 x) :: rest, ip := 6 }
    (ByteArray.mk #[0x1c]) fnBody_28
    (encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x2) :: encodeScriptNum (pack17 x) :: rest)
    (encodeScriptNum (pack17 x3) :: encodeScriptNum (pack17 x) :: rest) altOut fnOut 34
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk28 decode_fnBody_28
    ⟨hcfg, rfl, rfl, rfl, x2, x, encodeScriptNum (pack17 x) :: rest, hx2, hx, rfl, rfl⟩
  have h7 := step1_dup { s0 with stack := encodeScriptNum (pack17 x3) :: encodeScriptNum (pack17 x) :: rest, ip := 7 }
    (encodeScriptNum (pack17 x3)) (encodeScriptNum (pack17 x) :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h8 := step1_push { s0 with stack := encodeScriptNum (pack17 x3) :: encodeScriptNum (pack17 x3) :: encodeScriptNum (pack17 x) :: rest, ip := 8 }
    (.direct 1) (ByteArray.mk #[0x1c]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h9 := invoke_spec_fn cert_fn28_MULE_PK
    { s0 with stack := ByteArray.mk #[0x1c] :: encodeScriptNum (pack17 x3) :: encodeScriptNum (pack17 x3) :: encodeScriptNum (pack17 x) :: rest, ip := 9 }
    (ByteArray.mk #[0x1c]) fnBody_28
    (encodeScriptNum (pack17 x3) :: encodeScriptNum (pack17 x3) :: encodeScriptNum (pack17 x) :: rest)
    (encodeScriptNum (pack17 x6) :: encodeScriptNum (pack17 x) :: rest) altOut fnOut 34
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk28 decode_fnBody_28
    ⟨hcfg, rfl, rfl, rfl, x3, x3, encodeScriptNum (pack17 x) :: rest, hx3, hx3, rfl, rfl⟩
  have h10 := step1_push { s0 with stack := encodeScriptNum (pack17 x6) :: encodeScriptNum (pack17 x) :: rest, ip := 10 }
    (.direct 1) (ByteArray.mk #[0x1c]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h11 := invoke_spec_fn cert_fn28_MULE_PK
    { s0 with stack := ByteArray.mk #[0x1c] :: encodeScriptNum (pack17 x6) :: encodeScriptNum (pack17 x) :: rest, ip := 11 }
    (ByteArray.mk #[0x1c]) fnBody_28
    (encodeScriptNum (pack17 x6) :: encodeScriptNum (pack17 x) :: rest)
    (encodeScriptNum (pack17 (EF3.mul x x6)) :: rest) altOut fnOut 34
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk28 decode_fnBody_28
    ⟨hcfg, rfl, rfl, rfl, x, x6, rest, hx, hx6, rfl, rfl⟩
  have hcomm : EF3.mul x x6 = EF3.sbox7 x := EF3.mul_comm x x6
  have htot := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11
  rw [hcomm] at htot
  exact htot

/-! ## Certified Column-Kronecker Engine: `fnBody_18` (`COLSK`), `fnBody_14` (`MUL_COL17_PK`), `fnBody_75` (`MUL_COL17_CANON`) -/

def fnOps_18 : Array Opcode :=
  #[.opDup, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSmallInt 2, .opPick, .opAdd,
    .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSmallInt 3, .opPick, .opAdd, .opToAltStack,
    .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke,
    .opOver, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSmallInt 3, .opPick, .opAdd,
    .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opOver, .opAdd, .opToAltStack,
    .opRot, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd,
    .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap,
    .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opAdd,
    .opFromAltStack, .opFromAltStack, .opSwap, .opRot]

theorem decode_fnBody_18 : decodeBytecode fnBody_18 = some fnOps_18 :=
  decode_of_list_eq fnBody_18 fnOps_18 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- **Certified `fnBody_18` (`COLSK`, 53 B):** precomputes the 3 Kronecker rotation columns
    `colsk a = (R0, R1, R2)` (`R2 :: R1 :: R0`) via 2 compositional calls to `fnBody_24` (`MUL7_MOD_P`). -/
theorem cert_fn18_COLSK :
    FnSpec fnOps_18 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13Table fn ∧ cost = 51 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (rest : List ByteArray),
        a.canonical ∧
        sin = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (colsk a).2.2 ::
               encodeScriptNum (colsk a).2.1 ::
               encodeScriptNum (colsk a).1 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, a, rest, ha, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let w2 := (7 * a.c2) % P
  let w1 := (7 * a.c1) % P
  have hw2 : FpCanon w2 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw1 : FpCanon w1 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hshFits : ∀ x : Int, FpCanon x → FitsNum (x * Int.ofNat (2 ^ 136)) := fun x hx =>
    fitsNum_of_nonneg_lt (bound := P * Int.ofNat (2 ^ 136)) (Int.mul_nonneg hx.1 (by decide))
      (Int.mul_lt_mul_of_pos_right hx.2 (by decide)) (by decide)
  have hadd1Fits : ∀ x y : Int, FpCanon x → FpCanon y → FitsNum (x * Int.ofNat (2 ^ 136) + y) := fun x y hx hy =>
    fitsNum_of_nonneg_lt (bound := P * Int.ofNat (2 ^ 136) + P)
      (Int.add_nonneg (Int.mul_nonneg hx.1 (by decide)) hy.1)
      (by have := Int.mul_lt_mul_of_pos_right hx.2 (by decide : (0 : Int) < Int.ofNat (2 ^ 136)); have := hy.2; omega) (by decide)
  have hsh2Fits : ∀ x y : Int, FpCanon x → FpCanon y → FitsNum ((x * Int.ofNat (2 ^ 136) + y) * Int.ofNat (2 ^ 136)) := fun x y hx hy =>
    fitsNum_of_nonneg_lt (bound := (P * Int.ofNat (2 ^ 136) + P) * Int.ofNat (2 ^ 136))
      (Int.mul_nonneg (Int.add_nonneg (Int.mul_nonneg hx.1 (by decide)) hy.1) (by decide))
      (Int.mul_lt_mul_of_pos_right (by have := Int.mul_lt_mul_of_pos_right hx.2 (by decide : (0 : Int) < Int.ofNat (2 ^ 136)); have := hy.2; omega) (by decide)) (by decide)
  have hpkFits : ∀ x y z : Int, FpCanon x → FpCanon y → FpCanon z →
      FitsNum ((x * Int.ofNat (2 ^ 136) + y) * Int.ofNat (2 ^ 136) + z) := fun x y z hx hy hz => by
    rw [pack17_horner]; exact fitsNum_pack17 ⟨hz, hy, hx⟩
  have hf136 := fitsNum_small 136 (by decide)
  have hf2 := fitsNum_small 2 (by decide)
  have hf3 := fitsNum_small 3 (by decide)
  have hlk24 := fnLookup_of_hasTable htbl fnLookup_24
  let R0 := (colsk a).1
  let R1 := (colsk a).2.1
  let R2 := (colsk a).2.2
  have hR0 : (a.c2 * Int.ofNat (2 ^ 136) + a.c1) * Int.ofNat (2 ^ 136) + a.c0 = R0 := pack17_horner a.c0 a.c1 a.c2
  have hR1 : (a.c1 * Int.ofNat (2 ^ 136) + a.c0) * Int.ofNat (2 ^ 136) + w2 = R1 := pack17_horner w2 a.c0 a.c1
  have hR2 : (a.c0 * Int.ofNat (2 ^ 136) + w2) * Int.ofNat (2 ^ 136) + w1 = R2 := pack17_horner w1 w2 a.c0
  let s0 : VmState := {
    ops := fnOps_18, ip := 0, codeSep := cs,
    stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  -- 0..11: compute R0 -> alt
  have h0 := step1_dup s0 (encodeScriptNum a.c2) (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h1 := step1_push { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 1 }
    (.direct 2) (ByteArray.mk #[0x88, 0x00]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_136] at h1
  have h2 := step1_lshiftnum { s0 with stack := encodeScriptNum (Int.ofNat 136) :: encodeScriptNum a.c2 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 2 }
    a.c2 136 (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon ha.2.2) hf136 (by decide) (hshFits _ ha.2.2) rfl
  have h3 := step1_smallInt { s0 with stack := encodeScriptNum (a.c2 * Int.ofNat (2 ^ 136)) :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 3 }
    2 rfl hact (by dsimp [s0]; decide) rfl
  have h4 := step1_pick { s0 with stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum (a.c2 * Int.ofNat (2 ^ 136)) :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 4 }
    2 (encodeScriptNum a.c1) (encodeScriptNum (a.c2 * Int.ofNat (2 ^ 136)) :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl hf2 rfl rfl
  have h5 := step1_add { s0 with stack := encodeScriptNum a.c1 :: encodeScriptNum (a.c2 * Int.ofNat (2 ^ 136)) :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 5 }
    (a.c2 * Int.ofNat (2 ^ 136)) a.c1 (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (hshFits _ ha.2.2) (fitsNum_canon ha.2.1) (hadd1Fits _ _ ha.2.2 ha.2.1) rfl
  have h6 := step1_push { s0 with stack := encodeScriptNum (a.c2 * Int.ofNat (2 ^ 136) + a.c1) :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 6 }
    (.direct 2) (ByteArray.mk #[0x88, 0x00]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_136] at h6
  have h7 := step1_lshiftnum { s0 with stack := encodeScriptNum (Int.ofNat 136) :: encodeScriptNum (a.c2 * Int.ofNat (2 ^ 136) + a.c1) :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 7 }
    (a.c2 * Int.ofNat (2 ^ 136) + a.c1) 136 (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (hadd1Fits _ _ ha.2.2 ha.2.1) hf136 (by decide) (hsh2Fits _ _ ha.2.2 ha.2.1) rfl
  have h8 := step1_smallInt { s0 with stack := encodeScriptNum ((a.c2 * Int.ofNat (2 ^ 136) + a.c1) * Int.ofNat (2 ^ 136)) :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 8 }
    3 rfl hact (by dsimp [s0]; decide) rfl
  have h9 := step1_pick { s0 with stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum ((a.c2 * Int.ofNat (2 ^ 136) + a.c1) * Int.ofNat (2 ^ 136)) :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 9 }
    3 (encodeScriptNum a.c0) (encodeScriptNum ((a.c2 * Int.ofNat (2 ^ 136) + a.c1) * Int.ofNat (2 ^ 136)) :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl hf3 rfl rfl
  have h10 := step1_add { s0 with stack := encodeScriptNum a.c0 :: encodeScriptNum ((a.c2 * Int.ofNat (2 ^ 136) + a.c1) * Int.ofNat (2 ^ 136)) :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 10 }
    ((a.c2 * Int.ofNat (2 ^ 136) + a.c1) * Int.ofNat (2 ^ 136)) a.c0 (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (hsh2Fits _ _ ha.2.2 ha.2.1) (fitsNum_canon ha.1) (hpkFits _ _ _ ha.2.2 ha.2.1 ha.1) rfl
  rw [hR0] at h10
  have h11 := step1_toAltStack { s0 with stack := encodeScriptNum R0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 11 }
    (encodeScriptNum R0) (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  -- 12..24: w2 = 7*a2 mod P, compute R1 -> alt
  have h12 := step1_push { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum R0 :: altOut, ip := 12 }
    (.direct 1) (ByteArray.mk #[0x18]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h13 := invoke_spec_fn cert_fn24_MUL7_MOD_P
    { s0 with stack := ByteArray.mk #[0x18] :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum R0 :: altOut, ip := 13 }
    (ByteArray.mk #[0x18]) fnBody_24
    (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    (encodeScriptNum ((a.c2 * 7) % P) :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    (encodeScriptNum R0 :: altOut) fnOut 6
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk24 decode_fnBody_24
    ⟨hcfg, htbl, rfl, rfl, rfl, a.c2, encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ha.2.2, rfl, rfl⟩
  rw [show (a.c2 * 7) % P = w2 by rw [Int.mul_comm]] at h13
  have h14 := step1_over { s0 with stack := encodeScriptNum w2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum R0 :: altOut, ip := 14 }
    (encodeScriptNum w2) (encodeScriptNum a.c1) (encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h15 := step1_push { s0 with stack := encodeScriptNum a.c1 :: encodeScriptNum w2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum R0 :: altOut, ip := 15 }
    (.direct 2) (ByteArray.mk #[0x88, 0x00]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_136] at h15
  have h16 := step1_lshiftnum { s0 with stack := encodeScriptNum (Int.ofNat 136) :: encodeScriptNum a.c1 :: encodeScriptNum w2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum R0 :: altOut, ip := 16 }
    a.c1 136 (encodeScriptNum w2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon ha.2.1) hf136 (by decide) (hshFits _ ha.2.1) rfl
  have h17 := step1_smallInt { s0 with stack := encodeScriptNum (a.c1 * Int.ofNat (2 ^ 136)) :: encodeScriptNum w2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum R0 :: altOut, ip := 17 }
    3 rfl hact (by dsimp [s0]; decide) rfl
  have h18 := step1_pick { s0 with stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum (a.c1 * Int.ofNat (2 ^ 136)) :: encodeScriptNum w2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum R0 :: altOut, ip := 18 }
    3 (encodeScriptNum a.c0) (encodeScriptNum (a.c1 * Int.ofNat (2 ^ 136)) :: encodeScriptNum w2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl hf3 rfl rfl
  have h19 := step1_add { s0 with stack := encodeScriptNum a.c0 :: encodeScriptNum (a.c1 * Int.ofNat (2 ^ 136)) :: encodeScriptNum w2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum R0 :: altOut, ip := 19 }
    (a.c1 * Int.ofNat (2 ^ 136)) a.c0 (encodeScriptNum w2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (hshFits _ ha.2.1) (fitsNum_canon ha.1) (hadd1Fits _ _ ha.2.1 ha.1) rfl
  have h20 := step1_push { s0 with stack := encodeScriptNum (a.c1 * Int.ofNat (2 ^ 136) + a.c0) :: encodeScriptNum w2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum R0 :: altOut, ip := 20 }
    (.direct 2) (ByteArray.mk #[0x88, 0x00]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_136] at h20
  have h21 := step1_lshiftnum { s0 with stack := encodeScriptNum (Int.ofNat 136) :: encodeScriptNum (a.c1 * Int.ofNat (2 ^ 136) + a.c0) :: encodeScriptNum w2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum R0 :: altOut, ip := 21 }
    (a.c1 * Int.ofNat (2 ^ 136) + a.c0) 136 (encodeScriptNum w2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (hadd1Fits _ _ ha.2.1 ha.1) hf136 (by decide) (hsh2Fits _ _ ha.2.1 ha.1) rfl
  have h22 := step1_over { s0 with stack := encodeScriptNum ((a.c1 * Int.ofNat (2 ^ 136) + a.c0) * Int.ofNat (2 ^ 136)) :: encodeScriptNum w2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum R0 :: altOut, ip := 22 }
    (encodeScriptNum ((a.c1 * Int.ofNat (2 ^ 136) + a.c0) * Int.ofNat (2 ^ 136))) (encodeScriptNum w2) (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hact (by dsimp [s0]; decide) rfl rfl
  have h23 := step1_add { s0 with stack := encodeScriptNum w2 :: encodeScriptNum ((a.c1 * Int.ofNat (2 ^ 136) + a.c0) * Int.ofNat (2 ^ 136)) :: encodeScriptNum w2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum R0 :: altOut, ip := 23 }
    ((a.c1 * Int.ofNat (2 ^ 136) + a.c0) * Int.ofNat (2 ^ 136)) w2 (encodeScriptNum w2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (hsh2Fits _ _ ha.2.1 ha.1) (fitsNum_canon hw2) (hpkFits _ _ _ ha.2.1 ha.1 hw2) rfl
  rw [hR1] at h23
  have h24 := step1_toAltStack { s0 with stack := encodeScriptNum R1 :: encodeScriptNum w2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum R0 :: altOut, ip := 24 }
    (encodeScriptNum R1) (encodeScriptNum w2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  -- 25..38: compute R2 + reorder (R2 :: R1 :: R0)
  have h25 := step1_rot { s0 with stack := encodeScriptNum w2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum R1 :: encodeScriptNum R0 :: altOut, ip := 25 }
    (encodeScriptNum w2) (encodeScriptNum a.c1) (encodeScriptNum a.c0) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h26 := step1_push { s0 with stack := encodeScriptNum a.c0 :: encodeScriptNum w2 :: encodeScriptNum a.c1 :: rest, altStack := encodeScriptNum R1 :: encodeScriptNum R0 :: altOut, ip := 26 }
    (.direct 2) (ByteArray.mk #[0x88, 0x00]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_136] at h26
  have h27 := step1_lshiftnum { s0 with stack := encodeScriptNum (Int.ofNat 136) :: encodeScriptNum a.c0 :: encodeScriptNum w2 :: encodeScriptNum a.c1 :: rest, altStack := encodeScriptNum R1 :: encodeScriptNum R0 :: altOut, ip := 27 }
    a.c0 136 (encodeScriptNum w2 :: encodeScriptNum a.c1 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon ha.1) hf136 (by decide) (hshFits _ ha.1) rfl
  have h28 := step1_add { s0 with stack := encodeScriptNum (a.c0 * Int.ofNat (2 ^ 136)) :: encodeScriptNum w2 :: encodeScriptNum a.c1 :: rest, altStack := encodeScriptNum R1 :: encodeScriptNum R0 :: altOut, ip := 28 }
    w2 (a.c0 * Int.ofNat (2 ^ 136)) (encodeScriptNum a.c1 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon hw2) (hshFits _ ha.1) (by rw [Int.add_comm]; exact hadd1Fits _ _ ha.1 hw2) rfl
  rw [Int.add_comm w2] at h28
  have h29 := step1_push { s0 with stack := encodeScriptNum (a.c0 * Int.ofNat (2 ^ 136) + w2) :: encodeScriptNum a.c1 :: rest, altStack := encodeScriptNum R1 :: encodeScriptNum R0 :: altOut, ip := 29 }
    (.direct 2) (ByteArray.mk #[0x88, 0x00]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_136] at h29
  have h30 := step1_lshiftnum { s0 with stack := encodeScriptNum (Int.ofNat 136) :: encodeScriptNum (a.c0 * Int.ofNat (2 ^ 136) + w2) :: encodeScriptNum a.c1 :: rest, altStack := encodeScriptNum R1 :: encodeScriptNum R0 :: altOut, ip := 30 }
    (a.c0 * Int.ofNat (2 ^ 136) + w2) 136 (encodeScriptNum a.c1 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (hadd1Fits _ _ ha.1 hw2) hf136 (by decide) (hsh2Fits _ _ ha.1 hw2) rfl
  have h31 := step1_swap { s0 with stack := encodeScriptNum ((a.c0 * Int.ofNat (2 ^ 136) + w2) * Int.ofNat (2 ^ 136)) :: encodeScriptNum a.c1 :: rest, altStack := encodeScriptNum R1 :: encodeScriptNum R0 :: altOut, ip := 31 }
    (encodeScriptNum ((a.c0 * Int.ofNat (2 ^ 136) + w2) * Int.ofNat (2 ^ 136))) (encodeScriptNum a.c1) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h32 := step1_push { s0 with stack := encodeScriptNum a.c1 :: encodeScriptNum ((a.c0 * Int.ofNat (2 ^ 136) + w2) * Int.ofNat (2 ^ 136)) :: rest, altStack := encodeScriptNum R1 :: encodeScriptNum R0 :: altOut, ip := 32 }
    (.direct 1) (ByteArray.mk #[0x18]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h33 := invoke_spec_fn cert_fn24_MUL7_MOD_P
    { s0 with stack := ByteArray.mk #[0x18] :: encodeScriptNum a.c1 :: encodeScriptNum ((a.c0 * Int.ofNat (2 ^ 136) + w2) * Int.ofNat (2 ^ 136)) :: rest, altStack := encodeScriptNum R1 :: encodeScriptNum R0 :: altOut, ip := 33 }
    (ByteArray.mk #[0x18]) fnBody_24
    (encodeScriptNum a.c1 :: encodeScriptNum ((a.c0 * Int.ofNat (2 ^ 136) + w2) * Int.ofNat (2 ^ 136)) :: rest)
    (encodeScriptNum ((a.c1 * 7) % P) :: encodeScriptNum ((a.c0 * Int.ofNat (2 ^ 136) + w2) * Int.ofNat (2 ^ 136)) :: rest)
    (encodeScriptNum R1 :: encodeScriptNum R0 :: altOut) fnOut 6
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk24 decode_fnBody_24
    ⟨hcfg, htbl, rfl, rfl, rfl, a.c1, encodeScriptNum ((a.c0 * Int.ofNat (2 ^ 136) + w2) * Int.ofNat (2 ^ 136)) :: rest, ha.2.1, rfl, rfl⟩
  rw [show (a.c1 * 7) % P = w1 by rw [Int.mul_comm]] at h33
  have h34 := step1_add { s0 with stack := encodeScriptNum w1 :: encodeScriptNum ((a.c0 * Int.ofNat (2 ^ 136) + w2) * Int.ofNat (2 ^ 136)) :: rest, altStack := encodeScriptNum R1 :: encodeScriptNum R0 :: altOut, ip := 34 }
    ((a.c0 * Int.ofNat (2 ^ 136) + w2) * Int.ofNat (2 ^ 136)) w1 rest
    rfl hcfg hact (by dsimp [s0]; decide) rfl (hsh2Fits _ _ ha.1 hw2) (fitsNum_canon hw1) (hpkFits _ _ _ ha.1 hw2 hw1) rfl
  rw [hR2] at h34
  have h35 := step1_fromAltStack { s0 with stack := encodeScriptNum R2 :: rest, altStack := encodeScriptNum R1 :: encodeScriptNum R0 :: altOut, ip := 35 }
    (encodeScriptNum R1) (encodeScriptNum R0 :: altOut) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h36 := step1_fromAltStack { s0 with stack := encodeScriptNum R1 :: encodeScriptNum R2 :: rest, altStack := encodeScriptNum R0 :: altOut, ip := 36 }
    (encodeScriptNum R0) altOut rfl hact (by dsimp [s0]; decide) rfl rfl
  have h37 := step1_swap { s0 with stack := encodeScriptNum R0 :: encodeScriptNum R1 :: encodeScriptNum R2 :: rest, ip := 37 }
    (encodeScriptNum R0) (encodeScriptNum R1) (encodeScriptNum R2 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h38 := step1_rot { s0 with stack := encodeScriptNum R1 :: encodeScriptNum R0 :: encodeScriptNum R2 :: rest, ip := 38 }
    (encodeScriptNum R1) (encodeScriptNum R0) (encodeScriptNum R2) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h12 h13) h14) h15) h16) h17) h18) h19) h20) h21) h22) h23) h24
  have hC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h25 h26) h27) h28) h29) h30) h31) h32) h33) h34) h35) h36) h37) h38
  exact runsTo_trans (runsTo_trans hA hB) hC

def fnOps_14 : Array Opcode :=
  split51PrefixOps ++
  #[.opBin2Num, .push (.direct 9) pGoldilocksBytes, .opMod, .opSmallInt 3, .opRoll, .opMul,
    .opSwap, .opBin2Num, .push (.direct 9) pGoldilocksBytes, .opMod, .opSmallInt 3, .opRoll, .opMul, .opAdd,
    .opSwap, .opBin2Num, .push (.direct 9) pGoldilocksBytes, .opMod, .opRot, .opMul, .opAdd]

theorem decode_fnBody_14 : decodeBytecode fnBody_14 = some fnOps_14 :=
  decode_of_list_eq fnBody_14 fnOps_14 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- **Certified `fnBody_14` (`MUL_COL17_PK`, 57 B):** exact packed linear combination
    `mulCol17Pk (colsk a) b` given precomputed `colsk a = (R0, R1, R2)` and any 3-slot `b` (`x_i < 2^135`). -/
theorem cert_fn14_MUL_COL17_PK :
    FnSpec fnOps_14 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 27 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (x0 x1 x2 : Nat) (rest : List ByteArray),
        a.canonical ∧ x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        let b : EF3 := ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
        sin = encodeScriptNum (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) ::
              encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: rest ∧
        sout = encodeScriptNum (mulCol17Pk (colsk a) b) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, a, x0, x1, x2, rest, ha, hx0, hx1, hx2, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let b : EF3 := ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
  let R0 := (colsk a).1; let R1 := (colsk a).2.1; let R2 := (colsk a).2.2
  have hw2 : FpCanon ((7 * a.c2) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw1 : FpCanon ((7 * a.c1) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hRbd : ∀ u0 u1 u2 : Int, FpCanon u0 → FpCanon u1 → FpCanon u2 →
      0 ≤ pack17 ⟨u0, u1, u2⟩ ∧ pack17 ⟨u0, u1, u2⟩ < B136 * B272 := fun u0 u1 u2 hu0 hu1 hu2 => by
    unfold pack17; dsimp only
    have hb : (0 : Int) < B136 := by decide
    have hb2 : (0 : Int) < B272 := by decide
    have hp : P < B136 := by decide
    have m1 : u1 * B136 ≤ (B136 - 1) * B136 := Int.mul_le_mul_of_nonneg_right (by have := hu1.2; omega) (by omega)
    have m2 : u2 * B272 ≤ (B136 - 1) * B272 := Int.mul_le_mul_of_nonneg_right (by have := hu2.2; omega) (by omega)
    have heq : (B136 - 1) * B136 + (B136 - 1) * B272 + B136 = B136 * B272 := by
      have : B272 = B136 * B136 := by decide
      rw [this]; simp only [Int.sub_mul, Int.one_mul]; omega
    exact ⟨Int.add_nonneg (Int.add_nonneg hu0.1 (Int.mul_nonneg hu1.1 (by omega))) (Int.mul_nonneg hu2.1 (by omega)),
           by have := hu0.2; omega⟩
  have hR0b : 0 ≤ R0 ∧ R0 < B136 * B272 := hRbd a.c0 a.c1 a.c2 ha.1 ha.2.1 ha.2.2
  have hR1b : 0 ≤ R1 ∧ R1 < B136 * B272 := hRbd _ a.c0 a.c1 hw2 ha.1 ha.2.1
  have hR2b : 0 ≤ R2 ∧ R2 < B136 * B272 := hRbd _ _ a.c0 hw1 hw2 ha.1
  have hR0f : FitsNum R0 := fitsNum_of_nonneg_lt (bound := B136 * B272) hR0b.1 hR0b.2 (by decide)
  have hR1f : FitsNum R1 := fitsNum_of_nonneg_lt (bound := B136 * B272) hR1b.1 hR1b.2 (by decide)
  have hR2f : FitsNum R2 := fitsNum_of_nonneg_lt (bound := B136 * B272) hR2b.1 hR2b.2 (by decide)
  have hb0 : FpCanon b.c0 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hb1 : FpCanon b.c1 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hb2 : FpCanon b.c2 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hprodBd : ∀ c r : Int, FpCanon c → (0 ≤ r ∧ r < B136 * B272) → 0 ≤ c * r ∧ c * r < P * (B136 * B272) := fun c r hc hr =>
    ⟨Int.mul_nonneg hc.1 hr.1, by
      have h1 : c * r ≤ P * r := Int.mul_le_mul_of_nonneg_right (by have := hc.2; omega) hr.1
      have h2 : P * r < P * (B136 * B272) := Int.mul_lt_mul_of_pos_left hr.2 pGoldilocks_pos
      omega⟩
  have hp2 := hprodBd b.c2 R2 hb2 hR2b
  have hp1 := hprodBd b.c1 R1 hb1 hR1b
  have hp0 := hprodBd b.c0 R0 hb0 hR0b
  have hfp2 : FitsNum (b.c2 * R2) := fitsNum_of_nonneg_lt (bound := P * (B136 * B272)) hp2.1 hp2.2 (by decide)
  have hfp1 : FitsNum (b.c1 * R1) := fitsNum_of_nonneg_lt (bound := P * (B136 * B272)) hp1.1 hp1.2 (by decide)
  have hfp0 : FitsNum (b.c0 * R0) := fitsNum_of_nonneg_lt (bound := P * (B136 * B272)) hp0.1 hp0.2 (by decide)
  have hfs21 : FitsNum (b.c2 * R2 + b.c1 * R1) := fitsNum_of_nonneg_lt (bound := 2 * (P * (B136 * B272)))
    (Int.add_nonneg hp2.1 hp1.1) (by omega) (by decide)
  have hfs210 : FitsNum (b.c2 * R2 + b.c1 * R1 + b.c0 * R0) := fitsNum_of_nonneg_lt (bound := 3 * (P * (B136 * B272)))
    (Int.add_nonneg (Int.add_nonneg hp2.1 hp1.1) hp0.1) (by omega) (by decide)
  let s0b := ByteArray.mk (encodeNatFixed 17 x0).toArray
  let s1b := ByteArray.mk (encodeNatFixed 17 x1).toArray
  let s2b := ByteArray.mk (encodeNatFixed 17 x2).toArray
  have hd0 := slot17_decode x0 hx0; have hd1 := slot17_decode x1 hx1; have hd2 := slot17_decode x2 hx2
  have htm0 : Int.tmod (Int.ofNat x0) P = b.c0 := tmod_eq_emod_of_nonneg _ _ (Int.natCast_nonneg _) (by decide)
  have htm1 : Int.tmod (Int.ofNat x1) P = b.c1 := tmod_eq_emod_of_nonneg _ _ (Int.natCast_nonneg _) (by decide)
  have htm2 : Int.tmod (Int.ofNat x2) P = b.c2 := tmod_eq_emod_of_nonneg _ _ (Int.natCast_nonneg _) (by decide)
  let s0 : VmState := {
    ops := fnOps_14, ip := 0, codeSep := cs,
    stack := encodeScriptNum (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) ::
             encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hpre := run_split51_prefix fnOps_14 0 (by decide)
    (fun k hk => by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    s0 x0 x1 x2 (encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest) hx0 hx1 hx2 rfl hcfg hact rfl rfl rfl
  -- b2 * R2
  have h6 := step1_bin2num { s0 with stack := s2b :: s1b :: s0b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest, ip := 6 }
    s2b (s1b :: s0b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by rw [slot17_size]; decide) (by rw [hd2]; exact fitsNum_slot17 hx2)
  rw [hd2] at h6
  have h7 := step1_push { s0 with stack := encodeScriptNum (Int.ofNat x2) :: s1b :: s0b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest, ip := 7 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h7
  have h8 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (Int.ofNat x2) :: s1b :: s0b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest, ip := 8 }
    (Int.ofNat x2) P (s1b :: s0b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_slot17 hx2) fitsNum_P pGoldilocks_ne_zero (by rw [htm2]; exact fitsNum_canon hb2) rfl
  rw [htm2] at h8
  have h9 := step1_smallInt { s0 with stack := encodeScriptNum b.c2 :: s1b :: s0b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest, ip := 9 }
    3 rfl hact (by dsimp [s0]; decide) rfl
  have h10 := step1_roll { s0 with stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum b.c2 :: s1b :: s0b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest, ip := 10 }
    3 (encodeScriptNum R2)
    (encodeScriptNum b.c2 :: s1b :: s0b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest)
    (encodeScriptNum b.c2 :: s1b :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h11 := step1_mul { s0 with stack := encodeScriptNum R2 :: encodeScriptNum b.c2 :: s1b :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest, ip := 11 }
    b.c2 R2 (s1b :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon hb2) hR2f hfp2 rfl
  -- + b1 * R1
  have h12 := step1_swap { s0 with stack := encodeScriptNum (b.c2 * R2) :: s1b :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest, ip := 12 }
    (encodeScriptNum (b.c2 * R2)) s1b (s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h13 := step1_bin2num { s0 with stack := s1b :: encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest, ip := 13 }
    s1b (encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by rw [slot17_size]; decide) (by rw [hd1]; exact fitsNum_slot17 hx1)
  rw [hd1] at h13
  have h14 := step1_push { s0 with stack := encodeScriptNum (Int.ofNat x1) :: encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest, ip := 14 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h14
  have h15 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (Int.ofNat x1) :: encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest, ip := 15 }
    (Int.ofNat x1) P (encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_slot17 hx1) fitsNum_P pGoldilocks_ne_zero (by rw [htm1]; exact fitsNum_canon hb1) rfl
  rw [htm1] at h15
  have h16 := step1_smallInt { s0 with stack := encodeScriptNum b.c1 :: encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest, ip := 16 }
    3 rfl hact (by dsimp [s0]; decide) rfl
  have h17 := step1_roll { s0 with stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum b.c1 :: encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest, ip := 17 }
    3 (encodeScriptNum R1)
    (encodeScriptNum b.c1 :: encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest)
    (encodeScriptNum b.c1 :: encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h18 := step1_mul { s0 with stack := encodeScriptNum R1 :: encodeScriptNum b.c1 :: encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R0 :: rest, ip := 18 }
    b.c1 R1 (encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon hb1) hR1f hfp1 rfl
  have h19 := step1_add { s0 with stack := encodeScriptNum (b.c1 * R1) :: encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R0 :: rest, ip := 19 }
    (b.c2 * R2) (b.c1 * R1) (s0b :: encodeScriptNum R0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hfp2 hfp1 hfs21 rfl
  -- + b0 * R0
  have h20 := step1_swap { s0 with stack := encodeScriptNum (b.c2 * R2 + b.c1 * R1) :: s0b :: encodeScriptNum R0 :: rest, ip := 20 }
    (encodeScriptNum (b.c2 * R2 + b.c1 * R1)) s0b (encodeScriptNum R0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h21 := step1_bin2num { s0 with stack := s0b :: encodeScriptNum (b.c2 * R2 + b.c1 * R1) :: encodeScriptNum R0 :: rest, ip := 21 }
    s0b (encodeScriptNum (b.c2 * R2 + b.c1 * R1) :: encodeScriptNum R0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by rw [slot17_size]; decide) (by rw [hd0]; exact fitsNum_slot17 hx0)
  rw [hd0] at h21
  have h22 := step1_push { s0 with stack := encodeScriptNum (Int.ofNat x0) :: encodeScriptNum (b.c2 * R2 + b.c1 * R1) :: encodeScriptNum R0 :: rest, ip := 22 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h22
  have h23 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (Int.ofNat x0) :: encodeScriptNum (b.c2 * R2 + b.c1 * R1) :: encodeScriptNum R0 :: rest, ip := 23 }
    (Int.ofNat x0) P (encodeScriptNum (b.c2 * R2 + b.c1 * R1) :: encodeScriptNum R0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_slot17 hx0) fitsNum_P pGoldilocks_ne_zero (by rw [htm0]; exact fitsNum_canon hb0) rfl
  rw [htm0] at h23
  have h24 := step1_rot { s0 with stack := encodeScriptNum b.c0 :: encodeScriptNum (b.c2 * R2 + b.c1 * R1) :: encodeScriptNum R0 :: rest, ip := 24 }
    (encodeScriptNum b.c0) (encodeScriptNum (b.c2 * R2 + b.c1 * R1)) (encodeScriptNum R0) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h25 := step1_mul { s0 with stack := encodeScriptNum R0 :: encodeScriptNum b.c0 :: encodeScriptNum (b.c2 * R2 + b.c1 * R1) :: rest, ip := 25 }
    b.c0 R0 (encodeScriptNum (b.c2 * R2 + b.c1 * R1) :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon hb0) hR0f hfp0 rfl
  have h26 := step1_add { s0 with stack := encodeScriptNum (b.c0 * R0) :: encodeScriptNum (b.c2 * R2 + b.c1 * R1) :: rest, ip := 26 }
    (b.c2 * R2 + b.c1 * R1) (b.c0 * R0) rest rfl hcfg hact (by dsimp [s0]; decide) rfl hfs21 hfp0 hfs210 rfl
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hpre h6) h7) h8) h9) h10) h11
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h12 h13) h14) h15) h16) h17) h18) h19
  have hC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h20 h21) h22) h23) h24) h25) h26
  have htot := runsTo_trans (runsTo_trans hA hB) hC
  rw [show b.c2 * R2 + b.c1 * R1 + b.c0 * R0 = mulCol17Pk (colsk a) b by unfold mulCol17Pk; dsimp only [R0, R1, R2]; omega] at htot
  exact htot

def fnOps_75 : Array Opcode :=
  split51PrefixOps ++
  #[.opBin2Num, .opSmallInt 3, .opRoll, .opMul,
    .opSwap, .opBin2Num, .opSmallInt 3, .opRoll, .opMul, .opAdd,
    .opSwap, .opBin2Num, .opRot, .opMul, .opAdd] ++
  fnOps_8

theorem decode_fnBody_75 : decodeBytecode fnBody_75 = some fnOps_75 :=
  decode_of_list_eq fnBody_75 fnOps_75 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- **Certified `fnBody_75` (`MUL_COL17_CANON`, 81 B):** canonical precomputed column multiply
    `pack17 (EF3.mul a b)` from `colsk a = (R0, R1, R2)` and canonical `pack17 b`! -/
theorem cert_fn75_MUL_COL17_CANON :
    FnSpec fnOps_75 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 44 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum (pack17 b) ::
              encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.mul a b)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, a, b, rest, ha, hb, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let R0 := (colsk a).1; let R1 := (colsk a).2.1; let R2 := (colsk a).2.2
  have hPnat : ∀ x : Int, FpCanon x → x.toNat < 18446744069414584321 := fun x hx => by
    have hof : Int.ofNat x.toNat = x := Int.toNat_of_nonneg hx.1
    exact Int.ofNat_lt.mp (by change Int.ofNat x.toNat < P; rw [hof]; exact hx.2)
  have h128 : 18446744069414584321 < 128 * 256 ^ 16 := by decide
  have hb0_lt : b.c0.toNat < 128 * 256 ^ 16 := by have := hPnat b.c0 hb.1; omega
  have hb1_lt : b.c1.toNat < 128 * 256 ^ 16 := by have := hPnat b.c1 hb.2.1; omega
  have hb2_lt : b.c2.toNat < 128 * 256 ^ 16 := by have := hPnat b.c2 hb.2.2; omega
  have hpkB : pack17 b = Int.ofNat (b.c0.toNat + 256 ^ 17 * (b.c1.toNat + 256 ^ 17 * b.c2.toNat)) := by
    unfold pack17
    have h0 := Int.toNat_of_nonneg hb.1.1; have h1 := Int.toNat_of_nonneg hb.2.1.1; have h2 := Int.toNat_of_nonneg hb.2.2.1
    have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
    rw [← h0, ← h1, ← h2, hB1, hB2]
    change Int.ofNat (b.c0.toNat + b.c1.toNat * 256 ^ 17 + b.c2.toNat * (256 ^ 17 * 256 ^ 17)) =
           Int.ofNat (b.c0.toNat + 256 ^ 17 * (b.c1.toNat + 256 ^ 17 * b.c2.toNat))
    congr 1
    rw [Nat.mul_add, Nat.mul_comm (256 ^ 17) b.c1.toNat, Nat.mul_comm (256 ^ 17) (256 ^ 17 * b.c2.toNat), Nat.mul_comm (256 ^ 17) b.c2.toNat, ← Nat.add_assoc, Nat.mul_assoc]
  let w1n := ((7 * a.c1) % P).toNat
  let w2n := ((7 * a.c2) % P).toNat
  have hw1 : FpCanon ((7 * a.c1) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw2 : FpCanon ((7 * a.c2) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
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
  have hR0b := hRbd a.c0 a.c1 a.c2 ha.1 ha.2.1 ha.2.2
  have hR1b := hRbd _ a.c0 a.c1 hw2 ha.1 ha.2.1
  have hR2b := hRbd _ _ a.c0 hw1 hw2 ha.1
  have hR0f : FitsNum R0 := fitsNum_of_nonneg_lt (bound := B136 * B272) hR0b.1 hR0b.2 (by decide)
  have hR1f : FitsNum R1 := fitsNum_of_nonneg_lt (bound := B136 * B272) hR1b.1 hR1b.2 (by decide)
  have hR2f : FitsNum R2 := fitsNum_of_nonneg_lt (bound := B136 * B272) hR2b.1 hR2b.2 (by decide)
  have hprodBd : ∀ c r : Int, FpCanon c → (0 ≤ r ∧ r < B136 * B272) → 0 ≤ c * r ∧ c * r < P * (B136 * B272) := fun c r hc hr =>
    ⟨Int.mul_nonneg hc.1 hr.1, by
      have h1 : c * r ≤ P * r := Int.mul_le_mul_of_nonneg_right (by have := hc.2; omega) hr.1
      have h2 : P * r < P * (B136 * B272) := Int.mul_lt_mul_of_pos_left hr.2 pGoldilocks_pos; omega⟩
  have hp2 := hprodBd b.c2 R2 hb.2.2 hR2b
  have hp1 := hprodBd b.c1 R1 hb.2.1 hR1b
  have hp0 := hprodBd b.c0 R0 hb.1 hR0b
  have hfp2 : FitsNum (b.c2 * R2) := fitsNum_of_nonneg_lt (bound := P * (B136 * B272)) hp2.1 hp2.2 (by decide)
  have hfp1 : FitsNum (b.c1 * R1) := fitsNum_of_nonneg_lt (bound := P * (B136 * B272)) hp1.1 hp1.2 (by decide)
  have hfp0 : FitsNum (b.c0 * R0) := fitsNum_of_nonneg_lt (bound := P * (B136 * B272)) hp0.1 hp0.2 (by decide)
  have hfs21 : FitsNum (b.c2 * R2 + b.c1 * R1) := fitsNum_of_nonneg_lt (bound := 2 * (P * (B136 * B272))) (Int.add_nonneg hp2.1 hp1.1) (by omega) (by decide)
  have hfs210 : FitsNum (b.c2 * R2 + b.c1 * R1 + b.c0 * R0) := fitsNum_of_nonneg_lt (bound := 3 * (P * (B136 * B272))) (Int.add_nonneg (Int.add_nonneg hp2.1 hp1.1) hp0.1) (by omega) (by decide)
  -- Express linear combination as 3 slots t0, t1, t2 < 128*256^16
  let t0 := b.c0.toNat * a.c0.toNat + b.c1.toNat * w2n + b.c2.toNat * w1n
  let t1 := b.c0.toNat * a.c1.toNat + b.c1.toNat * a.c0.toNat + b.c2.toNat * w2n
  let t2 := b.c0.toNat * a.c2.toNat + b.c1.toNat * a.c1.toNat + b.c2.toNat * a.c0.toNat
  let Pnat : Nat := 18446744069414584321
  have hml : ∀ u v : Nat, u < Pnat → v < Pnat → u * v < Pnat * Pnat := fun u v hu hv => by
    have h1 : u * v ≤ (Pnat - 1) * v := Nat.mul_le_mul_right v (by omega)
    have h2 : (Pnat - 1) * v ≤ (Pnat - 1) * (Pnat - 1) := Nat.mul_le_mul_left (Pnat - 1) (by omega)
    have h3 : (Pnat - 1) * (Pnat - 1) < Pnat * Pnat := by decide
    omega
  have h3pp : 3 * (Pnat * Pnat) < 128 * 256 ^ 16 := by decide
  have ht0 : t0 < 128 * 256 ^ 16 := by
    have h1 := hml _ _ (hPnat b.c0 hb.1) (hPnat a.c0 ha.1)
    have h2 := hml _ _ (hPnat b.c1 hb.2.1) (hPnat _ hw2)
    have h3 := hml _ _ (hPnat b.c2 hb.2.2) (hPnat _ hw1)
    dsimp only [t0, w1n, w2n]; omega
  have ht1 : t1 < 128 * 256 ^ 16 := by
    have h1 := hml _ _ (hPnat b.c0 hb.1) (hPnat a.c1 ha.2.1)
    have h2 := hml _ _ (hPnat b.c1 hb.2.1) (hPnat a.c0 ha.1)
    have h3 := hml _ _ (hPnat b.c2 hb.2.2) (hPnat _ hw2)
    dsimp only [t1, w2n]; omega
  have ht2 : t2 < 128 * 256 ^ 16 := by
    have h1 := hml _ _ (hPnat b.c0 hb.1) (hPnat a.c2 ha.2.2)
    have h2 := hml _ _ (hPnat b.c1 hb.2.1) (hPnat a.c1 ha.2.1)
    have h3 := hml _ _ (hPnat b.c2 hb.2.2) (hPnat a.c0 ha.1)
    dsimp only [t2]; omega
  have hlinEq : b.c2 * R2 + b.c1 * R1 + b.c0 * R0 = Int.ofNat (t0 + 256 ^ 17 * (t1 + 256 ^ 17 * t2)) := by
    have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
    have ha0 := Int.toNat_of_nonneg ha.1.1; have ha1 := Int.toNat_of_nonneg ha.2.1.1; have ha2 := Int.toNat_of_nonneg ha.2.2.1
    have hb0e := Int.toNat_of_nonneg hb.1.1; have hb1e := Int.toNat_of_nonneg hb.2.1.1; have hb2e := Int.toNat_of_nonneg hb.2.2.1
    have hw1e : Int.ofNat w1n = (7 * a.c1) % P := Int.toNat_of_nonneg hw1.1
    have hw2e : Int.ofNat w2n = (7 * a.c2) % P := Int.toNat_of_nonneg hw2.1
    dsimp only [R0, R1, R2, colsk]
    rw [← hw1e, ← hw2e, ← ha0, ← ha1, ← ha2, ← hb0e, ← hb1e, ← hb2e, hB1, hB2]
    change Int.ofNat (b.c2.toNat * (w1n + w2n * 256 ^ 17 + a.c0.toNat * (256 ^ 17 * 256 ^ 17)) +
                      b.c1.toNat * (w2n + a.c0.toNat * 256 ^ 17 + a.c1.toNat * (256 ^ 17 * 256 ^ 17)) +
                      b.c0.toNat * (a.c0.toNat + a.c1.toNat * 256 ^ 17 + a.c2.toNat * (256 ^ 17 * 256 ^ 17))) =
           Int.ofNat (t0 + 256 ^ 17 * (t1 + 256 ^ 17 * t2))
    congr 1
    let B := 256 ^ 17
    change b.c2.toNat * (w1n + w2n * B + a.c0.toNat * (B * B)) +
           b.c1.toNat * (w2n + a.c0.toNat * B + a.c1.toNat * (B * B)) +
           b.c0.toNat * (a.c0.toNat + a.c1.toNat * B + a.c2.toNat * (B * B)) =
           (b.c0.toNat * a.c0.toNat + b.c1.toNat * w2n + b.c2.toNat * w1n) +
           B * ((b.c0.toNat * a.c1.toNat + b.c1.toNat * a.c0.toNat + b.c2.toNat * w2n) +
                B * (b.c0.toNat * a.c2.toNat + b.c1.toNat * a.c1.toNat + b.c2.toNat * a.c0.toNat))
    simp only [Nat.mul_add, Nat.add_mul]
    have e1 : b.c2.toNat * (w2n * B) = B * (b.c2.toNat * w2n) := by rw [← Nat.mul_assoc, Nat.mul_comm]
    have e2 : b.c1.toNat * (a.c0.toNat * B) = B * (b.c1.toNat * a.c0.toNat) := by rw [← Nat.mul_assoc, Nat.mul_comm]
    have e3 : b.c0.toNat * (a.c1.toNat * B) = B * (b.c0.toNat * a.c1.toNat) := by rw [← Nat.mul_assoc, Nat.mul_comm]
    have e4 : b.c2.toNat * (a.c0.toNat * (B * B)) = B * (B * (b.c2.toNat * a.c0.toNat)) := by rw [← Nat.mul_assoc, Nat.mul_comm _ (B * B), Nat.mul_assoc]
    have e5 : b.c1.toNat * (a.c1.toNat * (B * B)) = B * (B * (b.c1.toNat * a.c1.toNat)) := by rw [← Nat.mul_assoc, Nat.mul_comm _ (B * B), Nat.mul_assoc]
    have e6 : b.c0.toNat * (a.c2.toNat * (B * B)) = B * (B * (b.c0.toNat * a.c2.toNat)) := by rw [← Nat.mul_assoc, Nat.mul_comm _ (B * B), Nat.mul_assoc]
    rw [e1, e2, e3, e4, e5, e6]; omega
  let s0b := ByteArray.mk (encodeNatFixed 17 b.c0.toNat).toArray
  let s1b := ByteArray.mk (encodeNatFixed 17 b.c1.toNat).toArray
  let s2b := ByteArray.mk (encodeNatFixed 17 b.c2.toNat).toArray
  have hd0 : decodeScriptNum s0b = b.c0 := by dsimp only [s0b]; rw [slot17_decode _ hb0_lt]; exact Int.toNat_of_nonneg hb.1.1
  have hd1 : decodeScriptNum s1b = b.c1 := by dsimp only [s1b]; rw [slot17_decode _ hb1_lt]; exact Int.toNat_of_nonneg hb.2.1.1
  have hd2 : decodeScriptNum s2b = b.c2 := by dsimp only [s2b]; rw [slot17_decode _ hb2_lt]; exact Int.toNat_of_nonneg hb.2.2.1
  let s0 : VmState := {
    ops := fnOps_75, ip := 0, codeSep := cs,
    stack := encodeScriptNum (pack17 b) :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hpre := run_split51_prefix fnOps_75 0 (by decide)
    (fun k hk => by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    s0 b.c0.toNat b.c1.toNat b.c2.toNat (encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest)
    hb0_lt hb1_lt hb2_lt rfl hcfg hact rfl rfl (by dsimp only [s0]; rw [hpkB])
  have h6 := step1_bin2num { s0 with stack := s2b :: s1b :: s0b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest, ip := 6 }
    s2b (s1b :: s0b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by rw [slot17_size]; decide) (by rw [hd2]; exact fitsNum_canon hb.2.2)
  rw [hd2] at h6
  have h7 := step1_smallInt { s0 with stack := encodeScriptNum b.c2 :: s1b :: s0b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest, ip := 7 }
    3 rfl hact (by dsimp [s0]; decide) rfl
  have h8 := step1_roll { s0 with stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum b.c2 :: s1b :: s0b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest, ip := 8 }
    3 (encodeScriptNum R2)
    (encodeScriptNum b.c2 :: s1b :: s0b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest)
    (encodeScriptNum b.c2 :: s1b :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h9 := step1_mul { s0 with stack := encodeScriptNum R2 :: encodeScriptNum b.c2 :: s1b :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest, ip := 9 }
    b.c2 R2 (s1b :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon hb.2.2) hR2f hfp2 rfl
  have h10 := step1_swap { s0 with stack := encodeScriptNum (b.c2 * R2) :: s1b :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest, ip := 10 }
    (encodeScriptNum (b.c2 * R2)) s1b (s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h11 := step1_bin2num { s0 with stack := s1b :: encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest, ip := 11 }
    s1b (encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by rw [slot17_size]; decide) (by rw [hd1]; exact fitsNum_canon hb.2.1)
  rw [hd1] at h11
  have h12 := step1_smallInt { s0 with stack := encodeScriptNum b.c1 :: encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest, ip := 12 }
    3 rfl hact (by dsimp [s0]; decide) rfl
  have h13 := step1_roll { s0 with stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum b.c1 :: encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest, ip := 13 }
    3 (encodeScriptNum R1)
    (encodeScriptNum b.c1 :: encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest)
    (encodeScriptNum b.c1 :: encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h14 := step1_mul { s0 with stack := encodeScriptNum R1 :: encodeScriptNum b.c1 :: encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R0 :: rest, ip := 14 }
    b.c1 R1 (encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon hb.2.1) hR1f hfp1 rfl
  have h15 := step1_add { s0 with stack := encodeScriptNum (b.c1 * R1) :: encodeScriptNum (b.c2 * R2) :: s0b :: encodeScriptNum R0 :: rest, ip := 15 }
    (b.c2 * R2) (b.c1 * R1) (s0b :: encodeScriptNum R0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hfp2 hfp1 hfs21 rfl
  have h16 := step1_swap { s0 with stack := encodeScriptNum (b.c2 * R2 + b.c1 * R1) :: s0b :: encodeScriptNum R0 :: rest, ip := 16 }
    (encodeScriptNum (b.c2 * R2 + b.c1 * R1)) s0b (encodeScriptNum R0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h17 := step1_bin2num { s0 with stack := s0b :: encodeScriptNum (b.c2 * R2 + b.c1 * R1) :: encodeScriptNum R0 :: rest, ip := 17 }
    s0b (encodeScriptNum (b.c2 * R2 + b.c1 * R1) :: encodeScriptNum R0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by rw [slot17_size]; decide) (by rw [hd0]; exact fitsNum_canon hb.1)
  rw [hd0] at h17
  have h18 := step1_rot { s0 with stack := encodeScriptNum b.c0 :: encodeScriptNum (b.c2 * R2 + b.c1 * R1) :: encodeScriptNum R0 :: rest, ip := 18 }
    (encodeScriptNum b.c0) (encodeScriptNum (b.c2 * R2 + b.c1 * R1)) (encodeScriptNum R0) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h19 := step1_mul { s0 with stack := encodeScriptNum R0 :: encodeScriptNum b.c0 :: encodeScriptNum (b.c2 * R2 + b.c1 * R1) :: rest, ip := 19 }
    b.c0 R0 (encodeScriptNum (b.c2 * R2 + b.c1 * R1) :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon hb.1) hR0f hfp0 rfl
  have h20 := step1_add { s0 with stack := encodeScriptNum (b.c0 * R0) :: encodeScriptNum (b.c2 * R2 + b.c1 * R1) :: rest, ip := 20 }
    (b.c2 * R2 + b.c1 * R1) (b.c0 * R0) rest rfl hcfg hact (by dsimp [s0]; decide) rfl hfs21 hfp0 hfs210 rfl
  rw [hlinEq] at h20
  have hcan := run_canon17_block fnOps_75 21 (by decide)
    (fun k hk => by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
                k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
                k = 20 ∨ k = 21 ∨ k = 22 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    { s0 with stack := encodeScriptNum (Int.ofNat (t0 + 256 ^ 17 * (t1 + 256 ^ 17 * t2))) :: rest, ip := 21 }
    t0 t1 t2 rest ht0 ht1 ht2 rfl hcfg hact rfl rfl rfl
  -- Prove ⟨Int.ofNat t0 % P, Int.ofNat t1 % P, Int.ofNat t2 % P⟩ = EF3.mul a b via unpack17_mulCol17Pk!
  have hunp : (⟨Int.ofNat t0 % P, Int.ofNat t1 % P, Int.ofNat t2 % P⟩ : EF3) = EF3.mul a b := by
    have h1 := unpack17_mulCol17Pk a b ha hb
    have h2 : mulCol17Pk (colsk a) b = Int.ofNat t0 + Int.ofNat t1 * B136 + Int.ofNat t2 * B272 := by
      have hcomm : mulCol17Pk (colsk a) b = b.c2 * R2 + b.c1 * R1 + b.c0 * R0 := by unfold mulCol17Pk; dsimp only [R0, R1, R2]; omega
      rw [hcomm, hlinEq]
      have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
      have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
      rw [hB1, hB2]; change Int.ofNat _ = Int.ofNat _; congr 1
      rw [Nat.mul_add, Nat.mul_comm (256 ^ 17) t1, ← Nat.mul_assoc, Nat.mul_comm (256 ^ 17 * 256 ^ 17) t2, ← Nat.add_assoc]
    have hltB : 128 * 256 ^ 16 < 256 ^ 17 := by decide
    have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hlimbs := limbs3_extract (Int.ofNat t0) (Int.ofNat t1) (Int.ofNat t2)
      ⟨Int.natCast_nonneg _, by rw [hB1]; exact Int.ofNat_lt.mpr (by omega)⟩
      ⟨Int.natCast_nonneg _, by rw [hB1]; exact Int.ofNat_lt.mpr (by omega)⟩
    rw [h2] at h1
    unfold unpack17 at h1
    dsimp only at hlimbs h1
    rw [hlimbs.1, hlimbs.2.1, hlimbs.2.2] at h1
    exact h1
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hpre h6) h7) h8) h9) h10
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h11 h12) h13) h14) h15) h16
  have hC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h17 h18) h19) h20) hcan
  have htot := runsTo_trans (runsTo_trans hA hB) hC
  rw [hunp] at htot
  exact htot

/-! ## Certified Compositional Combinators: `fnBody_26` (`MULE_DUP3`) & `fnBody_19` (`GET_ONE_M_MULE`) -/

def fnOps_26 : Array Opcode :=
  #[.opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick,
    .push .op0 ByteArray.empty, .opInvoke]

theorem decode_fnBody_26 : decodeBytecode fnBody_26 = some fnOps_26 :=
  decode_of_list_eq fnBody_26 fnOps_26 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- **Certified `fnBody_26` (`MULE_DUP3`, 8 B):** computes `EF3.mul b a = EF3.mul a b` while preserving `a` underneath! -/
theorem cert_fn26_MULE_DUP3 :
    FnSpec fnOps_26 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13Table fn ∧ cost = 54 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.mul a b).c2 ::
               encodeScriptNum (EF3.mul a b).c1 ::
               encodeScriptNum (EF3.mul a b).c0 ::
               encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, a, b, rest, ha, hb, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hf5 := fitsNum_small 5 (by decide)
  let s0 : VmState := {
    ops := fnOps_26, ip := 0, codeSep := cs,
    stack := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
             encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_smallInt s0 5 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := step1_pick { s0 with stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 1 }
    5 (encodeScriptNum a.c0) _ rfl hcfg hact (by dsimp [s0]; decide) rfl hf5 rfl rfl
  have h2 := step1_smallInt { s0 with stack := encodeScriptNum a.c0 :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 2 }
    5 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := step1_pick { s0 with stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum a.c0 :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 3 }
    5 (encodeScriptNum a.c1) _ rfl hcfg hact (by dsimp [s0]; decide) rfl hf5 rfl rfl
  have h4 := step1_smallInt { s0 with stack := encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 4 }
    5 rfl hact (by dsimp [s0]; decide) rfl
  have h5 := step1_pick { s0 with stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 5 }
    5 (encodeScriptNum a.c2) _ rfl hcfg hact (by dsimp [s0]; decide) rfl hf5 rfl rfl
  have h6 := step1_push { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 6 }
    .op0 ByteArray.empty rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h7 := invoke_spec_fn cert_fn0_MULE
    { s0 with stack := ByteArray.empty :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 7 }
    ByteArray.empty fnBody_0
    (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    (encodeScriptNum (EF3.mul b a).c2 :: encodeScriptNum (EF3.mul b a).c1 :: encodeScriptNum (EF3.mul b a).c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    altOut fnOut 46
    rfl hact (by dsimp [s0]; decide) rfl rfl (fnLookup_of_hasTable htbl fnLookup_0) decode_fnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, b, a, encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, hb, ha, rfl, rfl⟩
  rw [EF3.mul_comm b a] at h7
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7

def fnOps_19 : Array Opcode :=
  #[.opSmallInt 1, .opInvoke, .opSmallInt 16, .opInvoke, .push .op0 ByteArray.empty, .opInvoke]

theorem decode_fnBody_19 : decodeBytecode fnBody_19 = some fnOps_19 :=
  decode_of_list_eq fnBody_19 fnOps_19 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- **Certified `fnBody_19` (`GET_ONE_M_MULE`, 6 B):** compositional `GET_EF` (`1`) → `ONE_M` (`16`) → `MULE` (`0`). -/
theorem cert_fn19_GET_ONE_M_MULE :
    FnSpec fnOps_19 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13Table fn ∧ cost = 106 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (off : Nat) (blob : ByteArray) (a : EF3) (rest : List ByteArray),
        FitsNum (Int.ofNat off) ∧ off + 24 ≤ blob.size ∧ a.canonical ∧
        let b := decodeEF3_24 (blob.extract off (off + 24))
        b.canonical ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.mul a (EF3.oneMinus b)).c2 ::
               encodeScriptNum (EF3.mul a (EF3.oneMinus b)).c1 ::
               encodeScriptNum (EF3.mul a (EF3.oneMinus b)).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, off, blob, a, rest, hfit, hbd, ha, hb, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let b := decodeEF3_24 (blob.extract off (off + 24))
  let s0 : VmState := {
    ops := fnOps_19, ip := 0, codeSep := cs,
    stack := encodeScriptNum (Int.ofNat off) :: blob :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h1b : encodeScriptNum (Int.ofNat 1) = ByteArray.mk #[0x01] :=
    encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h16b : encodeScriptNum (Int.ofNat 16) = ByteArray.mk #[0x10] :=
    encodeScriptNum_of_pos_bytes 16 [0x10] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0 := step1_smallInt s0 1 rfl hact (by dsimp [s0]; decide) rfl
  rw [h1b] at h0
  have h1 := invoke_spec_fn cert_fn1_GET_EF
    { s0 with stack := ByteArray.mk #[0x01] :: encodeScriptNum (Int.ofNat off) :: blob :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 1 }
    (ByteArray.mk #[0x01]) fnBody_1
    (encodeScriptNum (Int.ofNat off) :: blob :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    (encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    altOut fnOut 25
    rfl hact (by dsimp [s0]; decide) rfl rfl (fnLookup_of_hasTable htbl fnLookup_1) decode_fnBody_1
    ⟨hcfg, htbl, rfl, rfl, rfl, off, blob, encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, hfit, hbd, rfl, rfl⟩
  have h2 := step1_smallInt { s0 with stack := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 2 }
    16 rfl hact (by dsimp [s0]; decide) rfl
  rw [h16b] at h2
  have h3 := invoke_spec_fn cert_fn16_ONE_M
    { s0 with stack := ByteArray.mk #[0x10] :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 3 }
    (ByteArray.mk #[0x10]) fnBody_16
    (encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    (encodeScriptNum (EF3.oneMinus b).c2 :: encodeScriptNum (EF3.oneMinus b).c1 :: encodeScriptNum (EF3.oneMinus b).c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    altOut fnOut 29
    rfl hact (by dsimp [s0]; decide) rfl rfl (fnLookup_of_hasTable htbl fnLookup_16) decode_fnBody_16
    ⟨hcfg, htbl, rfl, rfl, rfl, b, encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, hb, rfl, rfl⟩
  have h4 := step1_push { s0 with stack := encodeScriptNum (EF3.oneMinus b).c2 :: encodeScriptNum (EF3.oneMinus b).c1 :: encodeScriptNum (EF3.oneMinus b).c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 4 }
    .op0 ByteArray.empty rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h5 := invoke_spec_fn cert_fn0_MULE
    { s0 with stack := ByteArray.empty :: encodeScriptNum (EF3.oneMinus b).c2 :: encodeScriptNum (EF3.oneMinus b).c1 :: encodeScriptNum (EF3.oneMinus b).c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 5 }
    ByteArray.empty fnBody_0
    (encodeScriptNum (EF3.oneMinus b).c2 :: encodeScriptNum (EF3.oneMinus b).c1 :: encodeScriptNum (EF3.oneMinus b).c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    (encodeScriptNum (EF3.mul a (EF3.oneMinus b)).c2 :: encodeScriptNum (EF3.mul a (EF3.oneMinus b)).c1 :: encodeScriptNum (EF3.mul a (EF3.oneMinus b)).c0 :: rest)
    altOut fnOut 46
    rfl hact (by dsimp [s0]; decide) rfl rfl (fnLookup_of_hasTable htbl fnLookup_0) decode_fnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, a, EF3.oneMinus b, rest, ha, EF3.sub_canonical EF3.one b, rfl, rfl⟩
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5

/-! ## Certified Cross-Input Binding Extractors: `fnBody_63` (`READ_IN1_AUX48`) & `fnBody_66` (`READ_HEAD_SHARED`) -/

def fnOps_63 : Array Opcode :=
  #[.opSmallInt 1, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0x98, 0x26]), .opSplit, .opNip,
    .opSmallInt 1, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x30]), .opEqualVerify,
    .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opDrop,
    .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit]

theorem decode_fnBody_63 : decodeBytecode fnBody_63 = some fnOps_63 :=
  decode_of_list_eq fnBody_63 fnOps_63 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

private theorem ba_extract_append_right (a b : ByteArray) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  have hle : a.size ≤ (a ++ b).size := by
    change a.data.size ≤ (a ++ b).data.size; rw [ba_data_append, Array.size_append]; omega
  apply ba_ext
  rw [ba_data_extract _ a.size (a ++ b).size hle]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append]
  have hlen : a.size = a.data.toList.length := rfl
  rw [hlen, List.drop_left]
  apply List.take_of_length_le
  change b.data.size ≤ (a ++ b).data.size - a.data.size
  rw [ba_data_append, Array.size_append]; omega

/-- **Certified `fnBody_63` (`READ_IN1_AUX48`, 20 B):** cross-input extraction & push-tag verification
    of exact 48-byte `AUX48 = (PV_24B, PW_24B)` right after the 9,880-byte `codeBlob` push in Input 1! -/
theorem cert_fn63_READ_IN1_AUX48 :
    FnSpec fnOps_63 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 15 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (in1 : TxInput) (prefix9880 pv pw tail : ByteArray),
        tx.inputs[1]? = some in1 ∧
        in1.unlockingBytecode = prefix9880 ++ ByteArray.mk #[0x30] ++ pv ++ pw ++ tail ∧
        in1.unlockingBytecode.size ≤ 10000 ∧
        prefix9880.size = 9880 ∧ pv.size = 24 ∧ pw.size = 24 ∧
        sout = pw :: pv :: sin) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, in1, pre, pv, pw, tail, hin1, hbytes, hszMax, hpreSz, hpvSz, hpwSz, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsout
  let u1 := in1.unlockingBytecode
  have hu1Eq : u1 = pre ++ (ByteArray.mk #[0x30] ++ (pv ++ (pw ++ tail))) := by
    rw [show u1 = in1.unlockingBytecode from rfl, hbytes]
    apply ba_ext; apply Array.toList_inj.mp
    simp only [ba_data_append, Array.toList_append, List.append_assoc]
  have hpreL : pre.data.toList.length = 9880 := hpreSz
  have hpvL : pv.data.toList.length = 24 := hpvSz
  have hpwL : pw.data.toList.length = 24 := hpwSz
  have hu1Sz : u1.size = 9880 + 1 + 24 + 24 + tail.size := by
    change u1.data.size = _
    rw [hu1Eq]; simp only [ba_data_append, Array.size_append]
    change pre.size + (1 + (pv.size + (pw.size + tail.size))) = _; omega
  have hex9880 : u1.extract 9880 u1.size = ByteArray.mk #[0x30] ++ (pv ++ (pw ++ tail)) := by
    rw [← hpreSz, hu1Eq]; exact ba_extract_append_right pre (ByteArray.mk #[0x30] ++ (pv ++ (pw ++ tail)))
  let r1 := ByteArray.mk #[0x30] ++ (pv ++ (pw ++ tail))
  have hr1Sz : r1.size = 1 + 24 + 24 + tail.size := by
    change r1.data.size = _; simp only [r1, ba_data_append, Array.size_append]
    change 1 + (pv.size + (pw.size + tail.size)) = _; omega
  have hexTag : r1.extract 0 1 = ByteArray.mk #[0x30] := by
    apply ba_ext; rw [ba_data_extract _ 0 1 (by decide)]; apply Array.toList_inj.mp
    simp only [r1, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, ba_data_append, Array.toList_append]
    rw [List.take_append_of_le_length (by decide)]; rfl
  have hexAfterTag : r1.extract 1 r1.size = pv ++ (pw ++ tail) := by
    apply ba_ext; rw [ba_data_extract _ 1 r1.size (by omega)]; apply Array.toList_inj.mp
    simp only [r1, Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append]
    rw [List.drop_append_of_le_length (by decide)]
    change List.take (r1.size - 1) (List.drop 1 ([0x30] : List UInt8) ++ (pv.data.toList ++ (pw.data.toList ++ tail.data.toList))) = _
    rw [show List.drop 1 ([0x30] : List UInt8) = [] from rfl, List.nil_append]
    apply List.take_of_length_le
    simp only [List.length_append, Array.length_toList]; change pv.size + (pw.size + tail.size) ≤ r1.size - 1; omega
  let r2 := pv ++ (pw ++ tail)
  have hr2Sz : r2.size = 24 + 24 + tail.size := by
    change r2.data.size = _; simp only [r2, ba_data_append, Array.size_append]
    change pv.size + (pw.size + tail.size) = _; omega
  have hexAux48 : r2.extract 0 48 = pv ++ pw := by
    apply ba_ext; rw [ba_data_extract _ 0 48 (by decide)]; apply Array.toList_inj.mp
    simp only [r2, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, ba_data_append, Array.toList_append, ← List.append_assoc]
    rw [List.take_append_of_le_length (by simp [hpvL, hpwL]), List.take_of_length_le (by simp [hpvL, hpwL])]
  have hauxSz : (pv ++ pw).size = 48 := by
    change (pv ++ pw).data.size = 48; rw [ba_data_append, Array.size_append]; change pv.size + pw.size = 48; omega
  have hexPv : (pv ++ pw).extract 0 24 = pv := by
    apply ba_ext; rw [ba_data_extract _ 0 24 (by decide)]; apply Array.toList_inj.mp
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, ba_data_append, Array.toList_append]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hexPw : (pv ++ pw).extract 24 48 = pw := by
    apply ba_ext; rw [ba_data_extract _ 24 48 (by decide)]; apply Array.toList_inj.mp
    simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append]
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_of_length_le (by omega)]
  let s0 : VmState := {
    ops := fnOps_63, ip := 0, codeSep := cs, stack := sin, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_smallInt s0 1 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := step1_inputBytecode { s0 with stack := encodeScriptNum (Int.ofNat 1) :: sin, ip := 1 }
    1 in1 sin rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 1 (by decide)) rfl hin1 hszMax
  have h2 := step1_push { s0 with stack := u1 :: sin, ip := 2 }
    (.direct 2) (ByteArray.mk #[0x98, 0x26]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_9880] at h2
  have h3 := step1_split { s0 with stack := encodeScriptNum (Int.ofNat 9880) :: u1 :: sin, ip := 3 }
    9880 u1 sin rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 9880 (by decide)) rfl (by omega)
  rw [hex9880] at h3
  have h4 := step1_nip { s0 with stack := r1 :: u1.extract 0 9880 :: sin, ip := 4 }
    r1 (u1.extract 0 9880) sin rfl hact (by dsimp [s0]; decide) rfl rfl
  have h5 := step1_smallInt { s0 with stack := r1 :: sin, ip := 5 } 1 rfl hact (by dsimp [s0]; decide) rfl
  have h6 := step1_split { s0 with stack := encodeScriptNum (Int.ofNat 1) :: r1 :: sin, ip := 6 }
    1 r1 sin rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 1 (by decide)) rfl (by omega)
  rw [hexTag, hexAfterTag] at h6
  have h7 := step1_swap { s0 with stack := r2 :: ByteArray.mk #[0x30] :: sin, ip := 7 }
    r2 (ByteArray.mk #[0x30]) sin rfl hact (by dsimp [s0]; decide) rfl rfl
  have h8 := step1_push { s0 with stack := ByteArray.mk #[0x30] :: r2 :: sin, ip := 8 }
    (.direct 1) (ByteArray.mk #[0x30]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h9 := step1_equalVerify { s0 with stack := ByteArray.mk #[0x30] :: ByteArray.mk #[0x30] :: r2 :: sin, ip := 9 }
    (ByteArray.mk #[0x30]) (ByteArray.mk #[0x30]) (r2 :: sin) rfl hact (by dsimp [s0]; decide) rfl rfl rfl
  have h10 := step1_push { s0 with stack := r2 :: sin, ip := 10 }
    (.direct 1) (ByteArray.mk #[0x30]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_48] at h10
  have h11 := step1_split { s0 with stack := encodeScriptNum (Int.ofNat 48) :: r2 :: sin, ip := 11 }
    48 r2 sin rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 48 (by decide)) rfl (by omega)
  rw [hexAux48] at h11
  have h12 := step1_drop { s0 with stack := r2.extract 48 r2.size :: (pv ++ pw) :: sin, ip := 12 }
    (r2.extract 48 r2.size) ((pv ++ pw) :: sin) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h13 := step1_push { s0 with stack := (pv ++ pw) :: sin, ip := 13 }
    (.direct 1) (ByteArray.mk #[0x18]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_24] at h13
  have h14 := step1_split { s0 with stack := encodeScriptNum (Int.ofNat 24) :: (pv ++ pw) :: sin, ip := 14 }
    24 (pv ++ pw) sin rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 24 (by decide)) rfl (by omega)
  rw [hauxSz, hexPv, hexPw] at h14
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h8 h9) h10) h11) h12) h13) h14
  exact runsTo_trans hA hB

def fnOps_66 : Array Opcode :=
  #[.push .op0 ByteArray.empty, .opInputBytecode,
    .push (.direct 2) (ByteArray.mk #[0x14, 0x1a]), .opSplit, .opNip,
    .opSmallInt 1, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x4d]), .opEqualVerify,
    .opSmallInt 2, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num,
    .opOver, .opSize, .opNip, .opNumEqualVerify, .opDup]

theorem decode_fnBody_66 : decodeBytecode fnBody_66 = some fnOps_66 :=
  decode_of_list_eq fnBody_66 fnOps_66 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- **Certified `fnBody_66` (`READ_HEAD_SHARED`, 25 B):** cross-input extraction & exact `OP_PUSHDATA2`
    length check of the `SHARED` witness blob from Input 0 at offset `6676`! -/
theorem cert_fn66_READ_HEAD_SHARED :
    FnSpec fnOps_66 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 21 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (in0 : TxInput) (phead len2 shared : ByteArray),
        tx.inputs[0]? = some in0 ∧
        in0.unlockingBytecode = phead ++ ByteArray.mk #[0x4d] ++ len2 ++ shared ∧
        in0.unlockingBytecode.size ≤ 10000 ∧
        phead.size = 6676 ∧ len2.size = 2 ∧
        decodeScriptNum (len2 ++ ByteArray.mk #[0x00]) = Int.ofNat shared.size ∧
        sout = shared :: shared :: sin) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, in0, phead, len2, shared, hin0, hbytes, hszMax, hpheadSz, hlen2Sz, hlenEq, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsout
  let u0 := in0.unlockingBytecode
  have hu0Eq : u0 = phead ++ (ByteArray.mk #[0x4d] ++ (len2 ++ shared)) := by
    rw [show u0 = in0.unlockingBytecode from rfl, hbytes]
    apply ba_ext; apply Array.toList_inj.mp
    simp only [ba_data_append, Array.toList_append, List.append_assoc]
  have hpheadL : phead.data.toList.length = 6676 := hpheadSz
  have hlen2L : len2.data.toList.length = 2 := hlen2Sz
  have hu0Sz : u0.size = 6676 + 1 + 2 + shared.size := by
    change u0.data.size = _; rw [hu0Eq]; simp only [ba_data_append, Array.size_append]
    change phead.size + (1 + (len2.size + shared.size)) = _; omega
  have hex6676 : u0.extract 6676 u0.size = ByteArray.mk #[0x4d] ++ (len2 ++ shared) := by
    rw [← hpheadSz, hu0Eq]; exact ba_extract_append_right phead (ByteArray.mk #[0x4d] ++ (len2 ++ shared))
  let r1 := ByteArray.mk #[0x4d] ++ (len2 ++ shared)
  have hr1Sz : r1.size = 1 + 2 + shared.size := by
    change r1.data.size = _; simp only [r1, ba_data_append, Array.size_append]
    change 1 + (len2.size + shared.size) = _; omega
  have hexTag : r1.extract 0 1 = ByteArray.mk #[0x4d] := by
    apply ba_ext; rw [ba_data_extract _ 0 1 (by decide)]; apply Array.toList_inj.mp
    simp only [r1, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, ba_data_append, Array.toList_append]
    rw [List.take_append_of_le_length (by decide)]; rfl
  have hexAfterTag : r1.extract 1 r1.size = len2 ++ shared := by
    apply ba_ext; rw [ba_data_extract _ 1 r1.size (by omega)]; apply Array.toList_inj.mp
    simp only [r1, Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append]
    rw [List.drop_append_of_le_length (by decide)]
    change List.take (r1.size - 1) (List.drop 1 ([0x4d] : List UInt8) ++ (len2.data.toList ++ shared.data.toList)) = _
    rw [show List.drop 1 ([0x4d] : List UInt8) = [] from rfl, List.nil_append]
    apply List.take_of_length_le
    simp only [List.length_append, Array.length_toList]; change len2.size + shared.size ≤ r1.size - 1; omega
  let r2 := len2 ++ shared
  have hr2Sz : r2.size = 2 + shared.size := by
    change r2.data.size = _; simp only [r2, ba_data_append, Array.size_append]; change len2.size + shared.size = _; omega
  have hexLen2 : r2.extract 0 2 = len2 := by
    apply ba_ext; rw [ba_data_extract _ 0 2 (by decide)]; apply Array.toList_inj.mp
    simp only [r2, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, ba_data_append, Array.toList_append]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hexSh : r2.extract 2 r2.size = shared := by
    apply ba_ext; rw [ba_data_extract _ 2 r2.size (by omega)]; apply Array.toList_inj.mp
    simp only [r2, Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append]
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
    apply List.take_of_length_le; rw [Array.length_toList]; change shared.size ≤ r2.size - 2; omega
  have hshFits : FitsNum (Int.ofNat shared.size) :=
    fitsNum_small shared.size (by have : u0.size ≤ 10000 := hszMax; omega)
  have hcatSz : (len2 ++ ByteArray.mk #[0x00]).data.size = 3 := by
    rw [ba_data_append, Array.size_append]; change len2.size + 1 = 3; omega
  let s0 : VmState := {
    ops := fnOps_66, ip := 0, codeSep := cs, stack := sin, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push s0 .op0 ByteArray.empty rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h1 := step1_inputBytecode { s0 with stack := ByteArray.empty :: sin, ip := 1 }
    0 in0 sin rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 0 (by decide)) rfl hin0 hszMax
  have h2 := step1_push { s0 with stack := u0 :: sin, ip := 2 }
    (.direct 2) (ByteArray.mk #[0x14, 0x1a]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_6676] at h2
  have h3 := step1_split { s0 with stack := encodeScriptNum (Int.ofNat 6676) :: u0 :: sin, ip := 3 }
    6676 u0 sin rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 6676 (by decide)) rfl (by omega)
  rw [hex6676] at h3
  have h4 := step1_nip { s0 with stack := r1 :: u0.extract 0 6676 :: sin, ip := 4 }
    r1 (u0.extract 0 6676) sin rfl hact (by dsimp [s0]; decide) rfl rfl
  have h5 := step1_smallInt { s0 with stack := r1 :: sin, ip := 5 } 1 rfl hact (by dsimp [s0]; decide) rfl
  have h6 := step1_split { s0 with stack := encodeScriptNum (Int.ofNat 1) :: r1 :: sin, ip := 6 }
    1 r1 sin rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 1 (by decide)) rfl (by omega)
  rw [hexTag, hexAfterTag] at h6
  have h7 := step1_swap { s0 with stack := r2 :: ByteArray.mk #[0x4d] :: sin, ip := 7 }
    r2 (ByteArray.mk #[0x4d]) sin rfl hact (by dsimp [s0]; decide) rfl rfl
  have h8 := step1_push { s0 with stack := ByteArray.mk #[0x4d] :: r2 :: sin, ip := 8 }
    (.direct 1) (ByteArray.mk #[0x4d]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h9 := step1_equalVerify { s0 with stack := ByteArray.mk #[0x4d] :: ByteArray.mk #[0x4d] :: r2 :: sin, ip := 9 }
    (ByteArray.mk #[0x4d]) (ByteArray.mk #[0x4d]) (r2 :: sin) rfl hact (by dsimp [s0]; decide) rfl rfl rfl
  have h10 := step1_smallInt { s0 with stack := r2 :: sin, ip := 10 } 2 rfl hact (by dsimp [s0]; decide) rfl
  have h11 := step1_split { s0 with stack := encodeScriptNum (Int.ofNat 2) :: r2 :: sin, ip := 11 }
    2 r2 sin rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 2 (by decide)) rfl (by omega)
  rw [hexLen2, hexSh] at h11
  have h12 := step1_swap { s0 with stack := shared :: len2 :: sin, ip := 12 }
    shared len2 sin rfl hact (by dsimp [s0]; decide) rfl rfl
  have h13 := step1_push { s0 with stack := len2 :: shared :: sin, ip := 13 }
    (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h14 := step1_cat { s0 with stack := ByteArray.mk #[0x00] :: len2 :: shared :: sin, ip := 14 }
    len2 (ByteArray.mk #[0x00]) (shared :: sin) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by omega)
  have h15 := step1_bin2num { s0 with stack := (len2 ++ ByteArray.mk #[0x00]) :: shared :: sin, ip := 15 }
    (len2 ++ ByteArray.mk #[0x00]) (shared :: sin) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by omega) (by rw [hlenEq]; exact hshFits)
  rw [hlenEq] at h15
  have h16 := step1_over { s0 with stack := encodeScriptNum (Int.ofNat shared.size) :: shared :: sin, ip := 16 }
    (encodeScriptNum (Int.ofNat shared.size)) shared sin rfl hact (by dsimp [s0]; decide) rfl rfl
  have h17 := step1_size { s0 with stack := shared :: encodeScriptNum (Int.ofNat shared.size) :: shared :: sin, ip := 17 }
    shared (encodeScriptNum (Int.ofNat shared.size) :: shared :: sin) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h18 := step1_nip { s0 with stack := encodeScriptNum (Int.ofNat shared.size) :: shared :: encodeScriptNum (Int.ofNat shared.size) :: shared :: sin, ip := 18 }
    (encodeScriptNum (Int.ofNat shared.size)) shared (encodeScriptNum (Int.ofNat shared.size) :: shared :: sin) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h19 := step1_numEqualVerify { s0 with stack := encodeScriptNum (Int.ofNat shared.size) :: encodeScriptNum (Int.ofNat shared.size) :: shared :: sin, ip := 19 }
    (Int.ofNat shared.size) (Int.ofNat shared.size) (shared :: sin) rfl hcfg hact (by dsimp [s0]; decide) rfl hshFits hshFits rfl rfl
  have h20 := step1_dup { s0 with stack := shared :: sin, ip := 20 } shared sin rfl hact (by dsimp [s0]; decide) rfl rfl
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h8 h9) h10) h11) h12) h13) h14) h15
  have hC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h16 h17) h18) h19) h20
  exact runsTo_trans (runsTo_trans hA hB) hC

end CashVM.WhirD13Cert
