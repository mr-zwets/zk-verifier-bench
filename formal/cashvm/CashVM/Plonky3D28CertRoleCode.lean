/-
  Plonky3D28CertRoleCode.lean
  ============================
  100% pure-kernel Hoare certification of `fn[0]` (`id=0x03e9 = 1001`, Input 1, `ROLE_CODE`,
  2,272 B, 326 ops, 3 loops, 0 ifs) in shipped `d28-p2-1tx-cap5/code/blob1.hex`.

  Composes:
    - `fn[43]` (read & split 9,803B HEAD from Input 0)
    - `fn[42]` (full Fiat-Shamir SHA-256 + 2× PoW-28 transcript)
    - `fn[79]`, `fn[100]`, `fn[7]` (k=2,4,8 radix-2 Lagrange basis expansion)
    - `fn[9]` × 16 (Kronecker base-2^136 sparse/dense round-constant fold over 720B blob)
    - `fn[14]` (unpack 11 EF3 round constants) & `fn[84]` × 2 (unpack 51+51 openings)
    - `fn[88]` × 16 (concrete AIR constraint DAG chunks for constraints [0, 24))
    - `fn[12]` & `fn[36]` (multiply by vanishing cofactor `M4`, encode 24B, verify `== aux24`)
    - stack drain & return `[encodeScriptNum 1]`.

  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

import CashVM.Plonky3D28CertFriDeepC
import CashVM.Plonky3D28CertDag
import CashVM.Plonky3D28CertTranscript

namespace CashVM.Plonky3D28Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.Plonky3D28Bytes CashVM.Plonky3D28Spec CashVM.Plonky3D28Decode

/-! ## Local Helpers & Encoded Constants -/

/-- Extract the byte payload of a push opcode (for zero-duplication chunk references). -/
def p3OpPushData : Opcode → ByteArray
  | .push _ b => b
  | _ => ByteArray.empty

private theorem p3_fn0_lt (ip : Nat) (h : ip < 326) : ip < p3FnOps_0.size := by
  rw [p3FnOps_0_size]; exact h

private theorem p3r0_get_eq {ops : Array Opcode} {i j : Nat} (heq : i = j)
    (hi : i < ops.size) (hj : j < ops.size) (op : Opcode) (h : ops[j]'hj = op) : ops[i]'hi = op := by
  subst heq; exact h

private theorem p3r0_fits_nat (n : Nat) (h : n < 256 ^ 16) : FitsNum (Int.ofNat n) :=
  fitsNum_of_natAbs_lt (Int.ofNat n) 16 (by decide) h

private theorem p3r0_fits_of_bounds {x : Int} (hlo : -(256 ^ 17 : Int) < x) (hhi : x < (256 ^ 17 : Int)) :
    FitsNum x := fitsNum_of_natAbs_lt x 17 (by decide) (by omega)

private theorem p3r0_canon_fits {x : Int} (h : FpCanon x) : FitsNum x :=
  fitsNum_of_nonneg_lt h.1 h.2 (by unfold P pGoldilocks; decide)

private theorem p3r0_fpSub_canon {a b : Int} : FpCanon (fpSub a b) :=
  ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide),
   Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩

private theorem p3r0_fpAdd_canon {a b : Int} : FpCanon (fpAdd a b) :=
  ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide),
   Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩

private theorem p3r0_fpMul_canon {a b : Int} : FpCanon (fpMul a b) :=
  ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide),
   Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩

private theorem p3r0_mul_canon_fits {a b : Int} (ha : FpCanon a) (hb : FpCanon b) :
    FitsNum (a * b) ∧ 0 ≤ a * b := by
  have hPpos : (0 : Int) < P := by unfold P pGoldilocks; decide
  have hlt : a * b < P * P :=
    Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (by have := hb.2; omega) ha.1)
      (Int.mul_lt_mul_of_pos_right ha.2 hPpos)
  exact ⟨fitsNum_of_nonneg_lt (Int.mul_nonneg ha.1 hb.1) hlt (by unfold P pGoldilocks; decide),
         Int.mul_nonneg ha.1 hb.1⟩

private theorem p3r0_ef3_fits {a : P3EF3} (ha : a.canonical) :
    FitsNum a.c0 ∧ FitsNum a.c1 ∧ FitsNum a.c2 :=
  ⟨p3r0_canon_fits ha.1, p3r0_canon_fits ha.2.1, p3r0_canon_fits ha.2.2⟩

private theorem p3r0_ef3_mul_canon {a b : P3EF3} : (P3EF3.mul a b).canonical := by
  unfold P3EF3.mul P3EF3.canonical FpCanon
  have hP : (0 : Int) < P := by unfold P pGoldilocks; decide
  exact ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩,
         ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩,
         ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩⟩

private theorem p3r0_ef3_sq_canon {a : P3EF3} : (P3EF3.sq a).canonical :=
  p3r0_ef3_mul_canon

private theorem p3r0_ef3_scale_canon {a : P3EF3} {s : Int} : (P3EF3.scale a s).canonical :=
  ⟨p3r0_fpMul_canon, p3r0_fpMul_canon, p3r0_fpMul_canon⟩

private theorem p3r0_ef3_pow2k_canon {a : P3EF3} (ha : a.canonical) (k : Nat) :
    (P3EF3.pow2k a k).canonical := by
  induction k generalizing a with
  | zero => exact ha
  | succ k ih => exact ih p3r0_ef3_sq_canon

private theorem p3r0_ef3_add_canon {a b : P3EF3} : (P3EF3.add a b).canonical :=
  ⟨p3r0_fpAdd_canon, p3r0_fpAdd_canon, p3r0_fpAdd_canon⟩

private theorem p3r0_ef3_sub_canon {a b : P3EF3} : (P3EF3.sub a b).canonical := by
  unfold P3EF3.sub P3EF3.canonical FpCanon
  have hP : (0 : Int) < P := by unfold P pGoldilocks; decide
  exact ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩,
         ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩,
         ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩⟩

private theorem p3r0_fn7_out_canon {z : P3EF3} {g w : Int} {xs : List P3EF3} :
    ∀ y ∈ p3Fn7Out z g w xs, y.canonical := by
  have hstep : ∀ (w0 : Int) (ts adds subs : List P3EF3),
      (∀ y ∈ adds, y.canonical) → (∀ y ∈ subs, y.canonical) →
      (∀ y ∈ (p3Fn7Step z g w0 ts adds subs).1, y.canonical) ∧
      (∀ y ∈ (p3Fn7Step z g w0 ts adds subs).2, y.canonical) := by
    intro w0 ts
    induction ts generalizing w0 with
    | nil => intro adds subs ha hs; exact ⟨ha, hs⟩
    | cons x ts ih =>
      intro adds subs ha hs
      apply ih (fpMul w0 g)
      · intro y hy; rcases List.mem_cons.mp hy with rfl | hy'; exact p3r0_ef3_add_canon; exact ha y hy'
      · intro y hy; rcases List.mem_cons.mp hy with rfl | hy'; exact p3r0_ef3_sub_canon; exact hs y hy'
  intro y hy
  unfold p3Fn7Out at hy
  have h := hstep w xs [] [] (by intro _ h; cases h) (by intro _ h; cases h)
  cases hEq : p3Fn7Step z g w xs [] [] with
  | mk adds subs =>
    rw [hEq] at h hy
    rcases List.mem_append.mp hy with hy' | hy'
    · exact h.2 y hy'
    · exact h.1 y hy'

private theorem p3r0_fn7_out_len (z : P3EF3) (g w : Int) (xs : List P3EF3) :
    (p3Fn7Out z g w xs).length = 2 * xs.length := by
  have hstep : ∀ (w0 : Int) (ts adds subs : List P3EF3),
      (p3Fn7Step z g w0 ts adds subs).1.length = adds.length + ts.length ∧
      (p3Fn7Step z g w0 ts adds subs).2.length = subs.length + ts.length := by
    intro w0 ts
    induction ts generalizing w0 with
    | nil => intro adds subs; simp [p3Fn7Step]
    | cons x ts ih =>
      intro adds subs
      have h := ih (fpMul w0 g) (P3EF3.add x (P3EF3.scale (P3EF3.mul x z) w0) :: adds) (P3EF3.sub x (P3EF3.scale (P3EF3.mul x z) w0) :: subs)
      simp only [p3Fn7Step, List.length_cons] at h ⊢; omega
  unfold p3Fn7Out
  have h := hstep w xs [] []
  cases hEq : p3Fn7Step z g w xs [] [] with
  | mk adds subs =>
    rw [hEq] at h; simp at h ⊢; omega

private theorem p3r0_enc_1 : encodeScriptNum (Int.ofNat 1) = p3FnId_12 :=
  encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3r0_enc_2 : encodeScriptNum (Int.ofNat 2) = p3FnId_88 :=
  encodeScriptNum_of_pos_bytes 2 [0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3r0_enc_3 : encodeScriptNum (Int.ofNat 3) = p3FnId_41 :=
  encodeScriptNum_of_pos_bytes 3 [0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3r0_enc_4 : encodeScriptNum (Int.ofNat 4) = p3FnId_97 :=
  encodeScriptNum_of_pos_bytes 4 [0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3r0_enc_5 : encodeScriptNum (Int.ofNat 5) = p3FnId_100 :=
  encodeScriptNum_of_pos_bytes 5 [0x05] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3r0_enc_9 : encodeScriptNum (Int.ofNat 9) = p3FnId_101 :=
  encodeScriptNum_of_pos_bytes 9 [0x09] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3r0_enc_20 : ByteArray.mk #[0x14] = encodeScriptNum (Int.ofNat 20) :=
  (encodeScriptNum_of_pos_bytes 20 [0x14] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_26 : ByteArray.mk #[0x1a] = encodeScriptNum (Int.ofNat 26) :=
  (encodeScriptNum_of_pos_bytes 26 [0x1a] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_30 : ByteArray.mk #[0x1e] = encodeScriptNum (Int.ofNat 30) :=
  (encodeScriptNum_of_pos_bytes 30 [0x1e] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_31 : ByteArray.mk #[0x1f] = encodeScriptNum (Int.ofNat 31) :=
  (encodeScriptNum_of_pos_bytes 31 [0x1f] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_32 : ByteArray.mk #[0x20] = encodeScriptNum (Int.ofNat 32) :=
  (encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_33 : ByteArray.mk #[0x21] = encodeScriptNum (Int.ofNat 33) :=
  (encodeScriptNum_of_pos_bytes 33 [0x21] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_36 : ByteArray.mk #[0x24] = encodeScriptNum (Int.ofNat 36) :=
  (encodeScriptNum_of_pos_bytes 36 [0x24] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_37 : ByteArray.mk #[0x25] = encodeScriptNum (Int.ofNat 37) :=
  (encodeScriptNum_of_pos_bytes 37 [0x25] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_38 : ByteArray.mk #[0x26] = encodeScriptNum (Int.ofNat 38) :=
  (encodeScriptNum_of_pos_bytes 38 [0x26] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_39 : ByteArray.mk #[0x27] = encodeScriptNum (Int.ofNat 39) :=
  (encodeScriptNum_of_pos_bytes 39 [0x27] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_50 : ByteArray.mk #[0x32] = encodeScriptNum (Int.ofNat 50) :=
  (encodeScriptNum_of_pos_bytes 50 [0x32] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_90 : ByteArray.mk #[0x5a] = encodeScriptNum (Int.ofNat 90) :=
  (encodeScriptNum_of_pos_bytes 90 [0x5a] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_129 : ByteArray.mk #[0x81, 0x00] = encodeScriptNum (Int.ofNat 129) :=
  (encodeScriptNum_of_pos_bytes 129 [0x81] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_139 : ByteArray.mk #[0x8b, 0x00] = encodeScriptNum (Int.ofNat 139) :=
  (encodeScriptNum_of_pos_bytes 139 [0x8b] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_140 : ByteArray.mk #[0x8c, 0x00] = encodeScriptNum (Int.ofNat 140) :=
  (encodeScriptNum_of_pos_bytes 140 [0x8c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_141 : ByteArray.mk #[0x8d, 0x00] = encodeScriptNum (Int.ofNat 141) :=
  (encodeScriptNum_of_pos_bytes 141 [0x8d] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_144 : ByteArray.mk #[0x90, 0x00] = encodeScriptNum (Int.ofNat 144) :=
  (encodeScriptNum_of_pos_bytes 144 [0x90] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_624 : ByteArray.mk #[0x70, 0x02] = encodeScriptNum (Int.ofNat 624) :=
  (encodeScriptNum_of_pos_bytes 624 [0x70, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

/-- Butterfly generator constants in `fn[0]`. -/
def p3Fn0G2 : Int := 18446462594437873665
def p3Fn0G4 : Int := 1099511627520
def p3Fn0G8 : Int := 68719476736
def p3Fn0KronG0 : Int := 18446673700670423041
def p3Fn0KronBits2 : Int := 714429781
def p3Fn0KronBits1 : Int := 1431656107

private theorem p3r0_enc_g2 : ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xfe, 0xff, 0x00] = encodeScriptNum p3Fn0G2 :=
  (encodeScriptNum_of_pos_bytes 18446462594437873665 [0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xfe, 0xff] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_g4 : ByteArray.mk #[0x00, 0xff, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum p3Fn0G4 :=
  (encodeScriptNum_of_pos_bytes 1099511627520 [0x00, 0xff, 0xff, 0xff, 0xff] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_g8 : ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x10] = encodeScriptNum p3Fn0G8 :=
  (encodeScriptNum_of_pos_bytes 68719476736 [0x00, 0x00, 0x00, 0x00, 0x10] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_kg0 : ByteArray.mk #[0x01, 0x40, 0x00, 0x00, 0xff, 0xbf, 0xff, 0xff, 0x00] = encodeScriptNum p3Fn0KronG0 :=
  (encodeScriptNum_of_pos_bytes 18446673700670423041 [0x01, 0x40, 0x00, 0x00, 0xff, 0xbf, 0xff, 0xff] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_kb2 : ByteArray.mk #[0x55, 0x55, 0x95, 0x2a] = encodeScriptNum p3Fn0KronBits2 :=
  (encodeScriptNum_of_pos_bytes 714429781 [0x55, 0x55, 0x95, 0x2a] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3r0_enc_kb1 : ByteArray.mk #[0xab, 0x56, 0x55, 0x55] = encodeScriptNum p3Fn0KronBits1 :=
  (encodeScriptNum_of_pos_bytes 1431656107 [0xab, 0x56, 0x55, 0x55] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem p3r0_g2_canon : FpCanon p3Fn0G2 := ⟨by unfold p3Fn0G2; decide, by unfold p3Fn0G2 P pGoldilocks; decide⟩
private theorem p3r0_g4_canon : FpCanon p3Fn0G4 := ⟨by unfold p3Fn0G4; decide, by unfold p3Fn0G4 P pGoldilocks; decide⟩
private theorem p3r0_g8_canon : FpCanon p3Fn0G8 := ⟨by unfold p3Fn0G8; decide, by unfold p3Fn0G8 P pGoldilocks; decide⟩
private theorem p3r0_kg0_canon : FpCanon p3Fn0KronG0 := ⟨by unfold p3Fn0KronG0; decide, by unfold p3Fn0KronG0 P pGoldilocks; decide⟩
private theorem p3r0_one_canon : FpCanon (1 : Int) := ⟨by decide, by unfold P pGoldilocks; decide⟩
private theorem p3r0_inv32_canon : FpCanon p3Inv32 := ⟨by unfold p3Inv32; decide, by unfold p3Inv32 P pGoldilocks; decide⟩

private theorem p3r0_not_succ_toBool (n : Nat) :
    toBool (encodeScriptNum (if (Int.ofNat (n + 1) == 0) = true then 1 else 0)) = false := by
  have h : (Int.ofNat (n + 1) == 0) = false := beq_false_of_ne (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero n))
  rw [h]; exact toBool_zero_false

/-! ## Inductive Run Specifications for `fn[0]`'s Kronecker Loop & 16-Chunk DAG Chain -/

/-- Exact relational trace of `n` iterations of `fn[9]` folding basis elements `as` against `blob`. -/
inductive P3Fn9LoopRun :
    Nat → Int → Int → Int → P3EF3 → ByteArray → P3EF3 → List P3EF3 →
    Int → Int → Int → P3EF3 → ByteArray → Nat → Prop where
  | nil {b1 b2 g c blob b} :
      P3Fn9LoopRun 0 b1 b2 g c blob b [] b1 b2 g c blob 0
  | cons {n b1 b2 g c blob b a as b1e b2e ge ce blobe restCost m1 m2} :
      FpCanon g → a.canonical → b.canonical →
      FitsNum c.c0 → FitsNum c.c1 → FitsNum c.c2 →
      0 ≤ b1 → FitsNum b1 → FitsNum (Int.fdiv b1 4) →
      0 ≤ b2 → FitsNum b2 → FitsNum (Int.fdiv b2 4) →
      (let e2 := P3EF3.scale (P3EF3.mul a b) g
       let e3 := P3EF3.add a e2
       let e4 := P3EF3.sub a e2
       let af1 := blob.extract 1 blob.size
       let ch1 := af1.extract 0 (8 * m1)
       let bl1 := af1.extract (8 * m1) af1.size
       let v1 := p3KronBaseVal ch1 m1
       let v1' := p3KronTagVal v1 (Int.tmod b1 4)
       let c1 : P3EF3 := ⟨e4.c0 * v1' + c.c0, e4.c1 * v1' + c.c1, e4.c2 * v1' + c.c2⟩
       let af2 := bl1.extract 1 bl1.size
       let ch2 := af2.extract 0 (8 * m2)
       let v2 := p3KronBaseVal ch2 m2
       let v2' := p3KronTagVal v2 (Int.tmod b2 4)
       let c2 : P3EF3 := ⟨e3.c0 * v2' + c1.c0, e3.c1 * v2' + c1.c1, e3.c2 * v2' + c1.c2⟩
       1 + 8 * m1 ≤ blob.size ∧ decodeScriptNum (blob.extract 0 1) = Int.ofNat (8 * m1) ∧ 17 + 17 * m1 ≤ 10000 ∧
       FitsNum v1 ∧ FitsNum v1' ∧
       FitsNum (e4.c2 * v1') ∧ FitsNum (e4.c1 * v1') ∧ FitsNum (e4.c0 * v1') ∧
       FitsNum c1.c2 ∧ FitsNum c1.c1 ∧ FitsNum c1.c0 ∧
       1 + 8 * m2 ≤ bl1.size ∧ decodeScriptNum (bl1.extract 0 1) = Int.ofNat (8 * m2) ∧ 17 + 17 * m2 ≤ 10000 ∧
       FitsNum v2 ∧ FitsNum v2' ∧
       FitsNum (e3.c2 * v2') ∧ FitsNum (e3.c1 * v2') ∧ FitsNum (e3.c0 * v2') ∧
       FitsNum c2.c2 ∧ FitsNum c2.c1 ∧ FitsNum c2.c0) →
      (let e2 := P3EF3.scale (P3EF3.mul a b) g
       let e3 := P3EF3.add a e2
       let e4 := P3EF3.sub a e2
       let af1 := blob.extract 1 blob.size
       let ch1 := af1.extract 0 (8 * m1)
       let bl1 := af1.extract (8 * m1) af1.size
       let v1 := p3KronBaseVal ch1 m1
       let v1' := p3KronTagVal v1 (Int.tmod b1 4)
       let c1 : P3EF3 := ⟨e4.c0 * v1' + c.c0, e4.c1 * v1' + c.c1, e4.c2 * v1' + c.c2⟩
       let af2 := bl1.extract 1 bl1.size
       let ch2 := af2.extract 0 (8 * m2)
       let bl2 := af2.extract (8 * m2) af2.size
       let v2 := p3KronBaseVal ch2 m2
       let v2' := p3KronTagVal v2 (Int.tmod b2 4)
       let c2 : P3EF3 := ⟨e3.c0 * v2' + c1.c0, e3.c1 * v2' + c1.c1, e3.c2 * v2' + c1.c2⟩
       P3Fn9LoopRun n (Int.fdiv b1 4) (Int.fdiv b2 4) (fpMul g p3Fn9StepG) c2 bl2 b as b1e b2e ge ce blobe restCost) →
      P3Fn9LoopRun (n + 1) b1 b2 g c blob b (a :: as) b1e b2e ge ce blobe
        ((244 + p3Fn11Cost m1 + p3Fn11Cost m2) + restCost)

/-- Sequential execution of a list of DAG bytecode chunks via `fn[88]`. -/
inductive P3DagChainRun (tx : Tx) (idx : Nat) (cfg : VmConfig)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) :
    List ByteArray → List ByteArray → List ByteArray → Nat → Prop where
  | nil {s} : P3DagChainRun tx idx cfg fn alt [] s s 0
  | cons {ch chs s0 s1 s2 c1 c2} :
      P3DagStreamRun tx idx cfg fn alt ch s0 s1 c1 →
      P3DagChainRun tx idx cfg fn alt chs s1 s2 c2 →
      P3DagChainRun tx idx cfg fn alt (ch :: chs) s0 s2 ((5 + c1) + c2)

/-- The 16 concrete AIR constraint DAG chunks embedded in `fn[0]`. -/
def p3Fn0DagChunks : List ByteArray :=
  [p3OpPushData (p3Fn0_c7[11]), p3OpPushData (p3Fn0_c7[14]), p3OpPushData (p3Fn0_c8[0]), p3OpPushData (p3Fn0_c8[3]), p3OpPushData (p3Fn0_c9[0]), p3OpPushData (p3Fn0_c9[3]), p3OpPushData (p3Fn0_c10[0]), p3OpPushData (p3Fn0_c10[3]), p3OpPushData (p3Fn0_c11[0]), p3OpPushData (p3Fn0_c11[3]), p3OpPushData (p3Fn0_c12[0]), p3OpPushData (p3Fn0_c12[3]), p3OpPushData (p3Fn0_c13[0]), p3OpPushData (p3Fn0_c13[3]), p3OpPushData (p3Fn0_c14[0]), p3OpPushData (p3Fn0_c14[3])]

/-- Pure mathematical Lagrange basis (16 canonical `P3EF3`s) computed by `fn[0]` from `zeta`. -/
def p3Fn0Basis16 (zeta : P3EF3) : List P3EF3 :=
  let p1 := P3EF3.pow2k zeta 5
  let sq5 := P3EF3.sq p1
  let sq6 := P3EF3.sq sq5
  let sq7 := P3EF3.sq sq6
  let sq8 := P3EF3.sq sq7
  let sc9 := P3EF3.scale sq8 p3Inv32
  let b0 : P3EF3 := ⟨fpAdd p3Inv32 sc9.c0, sc9.c1, sc9.c2⟩
  let b1 : P3EF3 := ⟨fpSub p3Inv32 sc9.c0, (P - sc9.c1) % P, (P - sc9.c2) % P⟩
  let l4 := p3Fn7Out sq7 p3Fn0G2 1 [b0, b1]
  let l8 := p3Fn7Out sq6 p3Fn0G4 1 l4.reverse
  p3Fn7Out sq5 p3Fn0G8 1 l8.reverse

/-- Vanishing cofactor `M4 = (zeta - 1) * (zeta - shiftGH)` computed by `fn[0]`. -/
def p3Fn0M4 (zeta : P3EF3) : P3EF3 :=
  P3EF3.mul ⟨fpSub zeta.c0 1, zeta.c1, zeta.c2⟩ ⟨fpSub zeta.c0 p3ShiftGH, zeta.c1, zeta.c2⟩

/-! ## Loop Lemmas for `fn[0]` -/

private theorem p3_fn0_kron_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (n : Nat) (b1 b2 g : Int) (c : P3EF3) (blob : ByteArray) (b : P3EF3) (as : List P3EF3)
    (b1e b2e ge : Int) (ce : P3EF3) (blobe : ByteArray) (loopCost : Nat) (rest : List ByteArray)
    (hn1 : 1 ≤ n) (hnMax : n < 256 ^ 8)
    (hrun : P3Fn9LoopRun n b1 b2 g c blob b as b1e b2e ge ce blobe loopCost) :
    RunsTo loopCost
      { ops := p3FnOps_0, ip := 196, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum b1 :: encodeScriptNum b2 ::
                 encodeScriptNum g :: pushP3EF3 c (blob :: pushP3EF3 b (pushP3EF3List as rest)),
        altStack := alt, controlStack := .loop 195 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_0, ip := 201, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum b1e :: encodeScriptNum b2e ::
                 encodeScriptNum ge :: pushP3EF3 ce (blobe :: pushP3EF3 b rest),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 195 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction hrun with
  | nil => omega
  | @cons n' b1 b2 g c blob b a as b1e b2e ge ce blobe restCost m1 m2
      hg ha hb hfc0 hfc1 hfc2 hb10 hfb1 hfb1d hb20 hfb2 hfb2d hstep hrest ih =>
    rcases hstep with ⟨hbl1Sz, hlen1, hm1Max, hfv1, hfv1', hfm12, hfm11, hfm10, hfc12, hfc11, hfc10,
      hbl2Sz, hlen2, hm2Max, hfv2, hfv2', hfm22, hfm21, hfm20, hfc22, hfc21, hfc20⟩
    have hfitN : FitsNum (Int.ofNat (n' + 1)) := p3r0_fits_nat (n' + 1) (by omega)
    have hfitN1 : FitsNum (Int.ofNat (n' + 1) - 1) := by
      rw [show (Int.ofNat (n' + 1) - 1 : Int) = Int.ofNat n' from by simp only [Int.ofNat_eq_coe]; omega]
      exact p3r0_fits_nat n' (by omega)
    have hsubEq : (Int.ofNat (n' + 1) - 1 : Int) = Int.ofNat n' := by simp only [Int.ofNat_eq_coe]; omega
    cases n' with
    | zero =>
      cases hrest
      apply rt_cast_cost (by omega : 1 + ((1 + (239 + p3Fn11Cost m1 + p3Fn11Cost m2)) + (1 + (1 + (1 + 0)))) = (244 + p3Fn11Cost m1 + p3Fn11Cost m2) + 0)
      apply rt_push (.direct 1) p3FnId_9 hcfg hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 8 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_p3_fn9 hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 9 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_9) decode_p3FnBody_9
        ⟨hcfg, htbl, rfl, rfl, Int.ofNat 1, b1, b2, g, a, b, c, blob, m1, m2, pushP3EF3List [] rest,
         hfitN, hfitN1, hg, ha, hb, hfc0, hfc1, hfc2, hb10, hfb1, hfb1d, hb20, hfb2, hfb2d,
         hbl1Sz, hlen1, hm1Max, hfv1, hfv1', hfm12, hfm11, hfm10, hfc12, hfc11, hfc10,
         hbl2Sz, hlen2, hm2Max, hfv2, hfv2', hfm22, hfm21, hfm20, hfc22, hfc21, hfc20, rfl, rfl, rfl⟩
      rw [hsubEq]
      apply rt_dup hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 10 (by decide))
      apply rt_not hcfg hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 11 (by decide)) (fitsNum_small 0 (by decide))
      exact runsTo_until_exit
        { ops := p3FnOps_0, ip := 200, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) :: encodeScriptNum 0 ::
                   encodeScriptNum (Int.fdiv b1 4) :: encodeScriptNum (Int.fdiv b2 4) ::
                   encodeScriptNum (fpMul g p3Fn9StepG) :: _,
          altStack := alt, controlStack := .loop 195 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        195 ctrl _ _ rfl hact (p3_fn0_lt 200 (by decide)) (p3r0_get_eq rfl _ _ _ (p3Fn0_op_c6 12 (by decide))) rfl rfl toBool_one_true
    | succ k =>
      apply rt_cast_cost (by omega : 1 + ((1 + (239 + p3Fn11Cost m1 + p3Fn11Cost m2)) + (1 + (1 + (1 + restCost)))) = (244 + p3Fn11Cost m1 + p3Fn11Cost m2) + restCost)
      apply rt_push (.direct 1) p3FnId_9 hcfg hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 8 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_p3_fn9 hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 9 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_9) decode_p3FnBody_9
        ⟨hcfg, htbl, rfl, rfl, Int.ofNat (k + 1 + 1), b1, b2, g, a, b, c, blob, m1, m2, pushP3EF3List as rest,
         hfitN, hfitN1, hg, ha, hb, hfc0, hfc1, hfc2, hb10, hfb1, hfb1d, hb20, hfb2, hfb2d,
         hbl1Sz, hlen1, hm1Max, hfv1, hfv1', hfm12, hfm11, hfm10, hfc12, hfc11, hfc10,
         hbl2Sz, hlen2, hm2Max, hfv2, hfv2', hfm22, hfm21, hfm20, hfc22, hfc21, hfc20, rfl, rfl, rfl⟩
      rw [hsubEq]
      apply rt_dup hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 10 (by decide))
      apply rt_not hcfg hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 11 (by decide)) (p3r0_fits_nat (k + 1) (by omega))
      apply runsTo_trans (runsTo_until_continue
        { ops := p3FnOps_0, ip := 200, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (k + 1) == 0) = true then 1 else 0) :: encodeScriptNum (Int.ofNat (k + 1)) ::
                   encodeScriptNum (Int.fdiv b1 4) :: encodeScriptNum (Int.fdiv b2 4) ::
                   encodeScriptNum (fpMul g p3Fn9StepG) :: _,
          altStack := alt, controlStack := .loop 195 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        195 ctrl _ _ rfl hact (p3_fn0_lt 200 (by decide)) (p3r0_get_eq rfl _ _ _ (p3Fn0_op_c6 12 (by decide))) rfl rfl (p3r0_not_succ_toBool k))
      exact ih (by omega) (by omega)

private theorem p3_fn0_nip_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (nips rest : List ByteArray) (hne : nips.length ≥ 1) (hmax : nips.length < 256 ^ 8) :
    RunsTo (5 * nips.length)
      { ops := p3FnOps_0, ip := 292, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat nips.length) :: (nips ++ rest),
        altStack := alt, controlStack := .loop 291 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_0, ip := 297, codeSep := cs,
        stack := encodeScriptNum 0 :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 291 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction nips with
  | nil => simp at hne
  | cons x xs ih =>
    have hfitN : FitsNum (Int.ofNat (xs.length + 1)) := p3r0_fits_nat (xs.length + 1) (by simp at hmax; omega)
    have hfitN1 : FitsNum (Int.ofNat (xs.length + 1) - 1) := by
      rw [show (Int.ofNat (xs.length + 1) - 1 : Int) = Int.ofNat xs.length from by simp only [Int.ofNat_eq_coe]; omega]
      exact p3r0_fits_nat xs.length (by simp at hmax; omega)
    cases xs with
    | nil =>
      apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + 1))) = 5 * 1)
      apply rt_nip hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 11 (by decide))
      apply rt_1sub hcfg hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 12 (by decide)) (fitsNum_small 1 (by decide)) (fitsNum_small 0 (by decide))
      apply rt_dup hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 13 (by decide))
      apply rt_not hcfg hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 14 (by decide)) (fitsNum_small 0 (by decide))
      exact runsTo_until_exit
        { ops := p3FnOps_0, ip := 296, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) :: encodeScriptNum 0 :: rest,
          altStack := alt, controlStack := .loop 291 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        291 ctrl _ _ rfl hact (p3_fn0_lt 296 (by decide)) (p3r0_get_eq rfl _ _ _ (p3Fn0_op_c14 15 (by decide))) rfl rfl toBool_one_true
    | cons y ys =>
      apply rt_cast_cost (by simp only [List.length_cons]; omega : 1 + (1 + (1 + (1 + (1 + 5 * (y :: ys).length)))) = 5 * (x :: y :: ys).length)
      apply rt_nip hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 11 (by decide))
      apply rt_1sub hcfg hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 12 (by decide)) hfitN hfitN1
      rw [show (Int.ofNat ((y :: ys).length + 1) - 1 : Int) = Int.ofNat (ys.length + 1) from by simp only [List.length_cons, Int.ofNat_eq_coe]; omega]
      apply rt_dup hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 13 (by decide))
      apply rt_not hcfg hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 14 (by decide)) (p3r0_fits_nat (ys.length + 1) (by simp at hmax; omega))
      apply runsTo_trans (runsTo_until_continue
        { ops := p3FnOps_0, ip := 296, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (ys.length + 1) == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat (ys.length + 1)) :: (y :: ys ++ rest),
          altStack := alt, controlStack := .loop 291 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        291 ctrl _ _ rfl hact (p3_fn0_lt 296 (by decide)) (p3r0_get_eq rfl _ _ _ (p3Fn0_op_c14 15 (by decide))) rfl rfl (p3r0_not_succ_toBool ys.length))
      exact ih (by simp) (by simp only [List.length_cons] at hmax ⊢; omega)

private theorem p3_fn0_drain_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (s : List ByteArray) (hne : s.length ≥ 1) (hmax : s.length < 256 ^ 8) :
    RunsTo (4 * s.length)
      { ops := p3FnOps_0, ip := 321, codeSep := cs,
        stack := s, altStack := alt, controlStack := .loop 320 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_0, ip := 325, codeSep := cs,
        stack := [], altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 320 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction s with
  | nil => simp at hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      apply rt_cast_cost (by omega : 1 + (1 + (1 + 1)) = 4 * 1)
      apply rt_drop hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c15 0 (by decide))
      apply rt_depth hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c15 1 (by decide))
      apply rt_not hcfg hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c15 2 (by decide)) (fitsNum_small 0 (by decide))
      exact runsTo_until_exit
        { ops := p3FnOps_0, ip := 324, codeSep := cs,
          stack := [encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0)],
          altStack := alt, controlStack := .loop 320 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        320 ctrl _ _ rfl hact (p3_fn0_lt 324 (by decide)) (p3r0_get_eq rfl _ _ _ (p3Fn0_op_c15 3 (by decide))) rfl rfl toBool_one_true
    | cons y ys =>
      apply rt_cast_cost (by simp only [List.length_cons]; omega : 1 + (1 + (1 + (1 + 4 * (y :: ys).length))) = 4 * (x :: y :: ys).length)
      apply rt_drop hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c15 0 (by decide))
      apply rt_depth hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c15 1 (by decide))
      apply rt_not hcfg hact1 (p3_fn0_lt _ (by decide)) (p3Fn0_op_c15 2 (by decide)) (p3r0_fits_nat (ys.length + 1) (by simp at hmax; omega))
      apply runsTo_trans (runsTo_until_continue
        { ops := p3FnOps_0, ip := 324, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (ys.length + 1) == 0) = true then 1 else 0) :: y :: ys,
          altStack := alt, controlStack := .loop 320 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        320 ctrl _ _ rfl hact (p3_fn0_lt 324 (by decide)) (p3r0_get_eq rfl _ _ _ (p3Fn0_op_c15 3 (by decide))) rfl rfl (p3r0_not_succ_toBool ys.length))
      exact ih (by simp) (by simp only [List.length_cons] at hmax ⊢; omega)

/-! ## Segment Lemmas for `fn[0]` (`seg0 .. seg6`) -/

private theorem p3_fn0_seg0 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (inp0 : TxInput) (h aux24 codeBlob : ByteArray)
    (hinp0 : tx.inputs[0]? = some inp0)
    (hunlock : inp0.unlockingBytecode = p3HeadPrefix ++ h) (hhSz : h.size = 9803)
    (hauxSz : aux24.size = 24)
    (htrValid : let s1 := h.extract 3072 h.size
                let s2 := s1.extract 3072 s1.size
                let s3 := s2.extract 2256 s2.size
                let s4 := s3.extract 1024 s3.size
                let s5 := s4.extract 291 s4.size
                let s6 := s5.extract 32 s5.size
                let s7 := s6.extract 32 s6.size
                let s8 := s7.extract 8 s7.size
                p3TranscriptValid (h.extract 0 3072) (s2.extract 0 2256) (s7.extract 0 8)
                  (s3.extract 0 1024) (s8.extract 0 8) (s1.extract 0 3072)
                  (s8.extract 8 s8.size) (s5.extract 0 32) (s6.extract 0 32)) :
    let s1 := h.extract 3072 h.size
    let s2 := s1.extract 3072 s1.size
    let s3 := s2.extract 2256 s2.size
    let s4 := s3.extract 1024 s3.size
    let s5 := s4.extract 291 s4.size
    let s6 := s5.extract 32 s5.size
    let s7 := s6.extract 32 s6.size
    let s8 := s7.extract 8 s7.size
    let tr := p3TranscriptEval (h.extract 0 3072) (s2.extract 0 2256) (s7.extract 0 8)
                (s3.extract 0 1024) (s8.extract 0 8) (s1.extract 0 3072)
                (s8.extract 8 s8.size) (s5.extract 0 32) (s6.extract 0 32)
                (p3TrUnpackU64Push (s5.extract 0 32) 4 [s2.extract 0 2256, aux24, codeBlob])
    RunsTo 1421
      { ops := p3FnOps_0, ip := 0, codeSep := cs,
        stack := [aux24, codeBlob], altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_0, ip := 26, codeSep := cs,
        stack := tr.qDig :: tr.qStack, altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only at htrValid ⊢
  let s1 := h.extract 3072 h.size
  let s2 := s1.extract 3072 s1.size
  let s3 := s2.extract 2256 s2.size
  let s4 := s3.extract 1024 s3.size
  let s5 := s4.extract 291 s4.size
  let s6 := s5.extract 32 s5.size
  let s7 := s6.extract 32 s6.size
  let s8 := s7.extract 8 s7.size
  let s9 := s8.extract 8 s8.size
  have hs1 : s1.size = 6731 := by rw [ba_size_extract h 3072 h.size (by omega)]; omega
  have hs2 : s2.size = 3659 := by rw [ba_size_extract s1 3072 s1.size (by omega)]; omega
  have hs3 : s3.size = 1403 := by rw [ba_size_extract s2 2256 s2.size (by omega)]; omega
  have hs4 : s4.size = 379 := by rw [ba_size_extract s3 1024 s3.size (by omega)]; omega
  have hs5 : s5.size = 88 := by rw [ba_size_extract s4 291 s4.size (by omega)]; omega
  have hs6 : s6.size = 56 := by rw [ba_size_extract s5 32 s5.size (by omega)]; omega
  have hs7 : s7.size = 24 := by rw [ba_size_extract s6 32 s6.size (by omega)]; omega
  have hs8 : s8.size = 16 := by rw [ba_size_extract s7 8 s7.size (by omega)]; omega
  have hf0Sz : (h.extract 0 3072).size = 3072 := by rw [ba_size_extract h 0 3072 (by decide)]; omega
  have hf1Sz : (s1.extract 0 3072).size = 3072 := by rw [ba_size_extract s1 0 3072 (by decide)]; omega
  have hf2Sz : (s2.extract 0 2256).size = 2256 := by rw [ba_size_extract s2 0 2256 (by decide)]; omega
  have hf3Sz : (s3.extract 0 1024).size = 1024 := by rw [ba_size_extract s3 0 1024 (by decide)]; omega
  have hf5Sz : (s5.extract 0 32).size = 32 := by rw [ba_size_extract s5 0 32 (by decide)]; omega
  have hf6Sz : (s6.extract 0 32).size = 32 := by rw [ba_size_extract s6 0 32 (by decide)]; omega
  have hf7Sz : (s7.extract 0 8).size = 8 := by rw [ba_size_extract s7 0 8 (by decide)]; omega
  have hf8Sz : (s8.extract 0 8).size = 8 := by rw [ba_size_extract s8 0 8 (by decide)]; omega
  have hf9Sz : s9.size = 8 := by rw [ba_size_extract s8 8 s8.size (by omega)]; omega
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 31) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 1364) + 0))))))))))))))))))))))))) = 1421)
  apply rt_depth hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 0 (by decide))
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 1 (by decide))
  apply rt_numEqVerify hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 2 (by decide)) (fitsNum_small 2 (by decide)) (fitsNum_small 2 (by decide)) rfl
  apply rt_dup hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 3 (by decide))
  apply rt_size hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 4 (by decide))
  apply rt_nip hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 5 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 6 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_24, show aux24.data.size = 24 from hauxSz]
  apply rt_numEqVerify hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 7 (by decide)) (fitsNum_small 24 (by decide)) (fitsNum_small 24 (by decide)) rfl
  apply rt_push (.direct 1) p3FnId_43 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 8 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn43 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 9 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_43) decode_p3FnBody_43
    ⟨hcfg, htbl, rfl, rfl, rfl, inp0, h, [aux24, codeBlob], hinp0, hunlock, hhSz, rfl, rfl⟩
  dsimp only [p3SplitHeadStack]
  apply rt_smallInt 5 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 10 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 11 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 12 (by decide))
  apply rt_smallInt 8 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 13 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 14 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_smallInt 7 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 15 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 16 (by decide)) (fitsNum_small 7 (by decide)) rfl
  apply rt_smallInt 4 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 17 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 18 (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_smallInt 7 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 19 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 20 (by decide)) (fitsNum_small 7 (by decide)) rfl
  apply rt_smallInt 5 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 21 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 22 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 8 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 23 (by decide))
  apply rt_push (.direct 1) p3FnId_42 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 24 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn42 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 25 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_42) decode_p3FnBody_42
    ⟨hcfg, htbl, rfl, rfl, rfl, 8,
     h.extract 0 3072, s2.extract 0 2256, s7.extract 0 8, s3.extract 0 1024, s8.extract 0 8,
     s1.extract 0 3072, s9, s5.extract 0 32, s6.extract 0 32,
     [s1.extract 0 3072, aux24, codeBlob], [aux24, codeBlob],
     by decide, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
     hf5Sz, hf6Sz, htrValid, rfl, rfl⟩
  exact runsTo_refl _

private theorem p3_fn0_seg1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (qDig : ByteArray) (qs : List ByteArray) (bt1 bt0 zeta alpha : P3EF3)
    (u3 u2 u1 u0 f2 aux24 codeBlob : ByteArray)
    (hqsLen : qs.length = 17) (hzeta : zeta.canonical) :
    RunsTo 505
      { ops := p3FnOps_0, ip := 26, codeSep := cs,
        stack := qDig :: (qs ++ pushP3EF3 bt1 (pushP3EF3 bt0 (pushP3EF3 zeta (pushP3EF3 alpha
                   [u3, u2, u1, u0, f2, aux24, codeBlob])))),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_0, ip := 74, codeSep := cs,
        stack := pushP3EF3 (P3EF3.pow2k zeta 5) (pushP3EF3 zeta (pushP3EF3 alpha [f2, aux24, codeBlob])),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  match qs, hqsLen with
  | [q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0], _ =>
  simp only [List.cons_append, List.nil_append]
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 11) + (1 + (1 + (1 + (1 + ((1 + 12) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 9) + (1 + (1 + ((1 + 12) + (1 + ((1 + 6) + (1 + (1 + ((1 + (2 + 81 * 5)) + 0))))))))))))))))))))))))))))))))))))))))))))))) = 505)
  apply rt_push (.direct 1) (ByteArray.mk #[0x21]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 26 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_33]
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 27 (by decide)) (fitsNum_small 33 (by decide)) rfl
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 28 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 29 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_32]
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 30 (by decide)) (fitsNum_small 32 (by decide)) rfl
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 31 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 32 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_31]
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 33 (by decide)) (fitsNum_small 31 (by decide)) rfl
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 34 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x1e]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 35 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_30]
  apply rt_push (.direct 1) p3FnId_65 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 36 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn65 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 37 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_65) decode_p3FnBody_65
    ⟨hcfg, rfl, rfl, rfl, 30, u3, encodeScriptNum bt0.c2, encodeScriptNum bt0.c1, encodeScriptNum bt0.c0, _,
     [qDig, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0,
      encodeScriptNum bt1.c2, encodeScriptNum bt1.c1, encodeScriptNum bt1.c0],
     pushP3EF3 zeta (pushP3EF3 alpha [f2, aux24, codeBlob]), by decide, rfl, rfl, rfl, rfl⟩
  simp only [List.cons_append, List.nil_append]
  apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 38 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_20]
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c0 39 (by decide)) (fitsNum_small 20 (by decide)) rfl
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 0 (by decide))
  apply rt_push (.direct 1) p3FnId_59 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 1 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn59 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 2 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_59) decode_p3FnBody_59
    ⟨hcfg, rfl, rfl, rfl,
     [qDig, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2],
     pushP3EF3 zeta (pushP3EF3 alpha [f2, aux24, codeBlob]),
     q1, q0, encodeScriptNum bt1.c2, encodeScriptNum bt1.c1, rfl, rfl, rfl⟩
  simp only [List.cons_append, List.nil_append]
  apply rt_smallInt 15 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 3 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 4 (by decide)) (fitsNum_small 15 (by decide)) rfl
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 5 (by decide))
  apply rt_smallInt 14 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 6 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 7 (by decide)) (fitsNum_small 14 (by decide)) rfl
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 8 (by decide))
  apply rt_smallInt 13 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 9 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 10 (by decide)) (fitsNum_small 13 (by decide)) rfl
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 11 (by decide))
  apply rt_smallInt 12 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 12 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 13 (by decide)) (fitsNum_small 12 (by decide)) rfl
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 14 (by decide))
  apply rt_smallInt 11 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 15 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 16 (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 17 (by decide))
  apply rt_smallInt 10 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 18 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 19 (by decide)) (fitsNum_small 10 (by decide)) rfl
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 20 (by decide))
  apply rt_smallInt 9 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 21 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 22 (by decide)) (fitsNum_small 9 (by decide)) rfl
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 23 (by decide))
  apply rt_push (.direct 1) p3FnId_85 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 24 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn85 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 25 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_85) decode_p3FnBody_85
    ⟨hcfg, rfl, rfl, rfl, qDig, q16, q15, q14, q13, q12, q11, q10, q9,
     pushP3EF3 zeta (pushP3EF3 alpha [f2, aux24, codeBlob]), rfl, rfl⟩
  apply rt_smallInt 5 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 26 (by decide))
  apply rt_push (.direct 1) p3FnId_71 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 27 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn71 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 28 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_71) decode_p3FnBody_71
    ⟨hcfg, rfl, rfl, rfl, 5, q12, qDig, q16, q15, q14, q13, _,
     pushP3EF3 zeta (pushP3EF3 alpha [f2, aux24, codeBlob]), by decide, rfl, rfl, rfl⟩
  apply rt_smallInt 4 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 29 (by decide))
  rw [p3r0_enc_4]
  apply rt_invoke cert_p3_fn97 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 30 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_97) decode_p3FnBody_97
    ⟨hcfg, rfl, rfl, rfl, _, _, _, _, rfl, rfl⟩
  apply rt_smallInt 5 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 31 (by decide))
  apply rt_push (.direct 1) p3FnId_79 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 32 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn79 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 33 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_79) decode_p3FnBody_79
    ⟨hcfg, htbl, rfl, rfl, 5, zeta, _, by decide, by decide, hzeta, rfl, rfl, rfl⟩
  exact runsTo_refl _

private theorem p3_fn0_seg2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (p1 zeta : P3EF3) (rest : List ByteArray)
    (hp1 : p1.canonical) (hzeta : zeta.canonical) :
    let m4 := p3Fn0M4 zeta
    let sq5 := P3EF3.sq p1
    let sq6 := P3EF3.sq sq5
    let sq7 := P3EF3.sq sq6
    let sq8 := P3EF3.sq sq7
    let sc9 := P3EF3.scale sq8 p3Inv32
    let b0 : P3EF3 := ⟨fpAdd p3Inv32 sc9.c0, sc9.c1, sc9.c2⟩
    let b1 : P3EF3 := ⟨fpSub p3Inv32 sc9.c0, (P - sc9.c1) % P, (P - sc9.c2) % P⟩
    RunsTo 523
      { ops := p3FnOps_0, ip := 74, codeSep := cs,
        stack := pushP3EF3 p1 (pushP3EF3 zeta rest),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_0, ip := 145, codeSep := cs,
        stack := pushP3EF3 b1 (pushP3EF3 b0 (pushP3EF3 sq7 (pushP3EF3 sq6 (pushP3EF3 sq5
                   (pushP3EF3 p1 (pushP3EF3 m4 (pushP3EF3 p1 rest))))))),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let m4 := p3Fn0M4 zeta
  let sq5 := P3EF3.sq p1
  let sq6 := P3EF3.sq sq5
  let sq7 := P3EF3.sq sq6
  let sq8 := P3EF3.sq sq7
  let sc9 := P3EF3.scale sq8 p3Inv32
  have hsq5c : sq5.canonical := p3r0_ef3_sq_canon
  have hsq6c : sq6.canonical := p3r0_ef3_sq_canon
  have hsq7c : sq7.canonical := p3r0_ef3_sq_canon
  have hsq8c : sq8.canonical := p3r0_ef3_sq_canon
  have hsc9c : sc9.canonical := p3r0_ef3_scale_canon
  have hP2 : 2 * P < (256 ^ 17 : Int) := by unfold P pGoldilocks; decide
  have hshBounds : 0 ≤ p3ShiftGH ∧ p3ShiftGH < P := ⟨by unfold p3ShiftGH; decide, by unfold p3ShiftGH P pGoldilocks; decide⟩
  have ⟨hz0l, hz0u⟩ := hzeta.1
  have ⟨hsc0l, hsc0u⟩ := hsc9c.1
  have ⟨hsc1l, hsc1u⟩ := hsc9c.2.1
  have ⟨hsc2l, hsc2u⟩ := hsc9c.2.2
  have ⟨hinv0, hinvu⟩ := p3r0_inv32_canon
  have hm0 := p3r0_mul_canon_fits hsq8c.1 p3r0_inv32_canon
  have hm1 := p3r0_mul_canon_fits hsq8c.2.1 p3r0_inv32_canon
  have hm2 := p3r0_mul_canon_fits hsq8c.2.2 p3r0_inv32_canon
  have hzc1 : (⟨fpSub zeta.c0 1, zeta.c1, zeta.c2⟩ : P3EF3).canonical := ⟨p3r0_fpSub_canon, hzeta.2.1, hzeta.2.2⟩
  have hzc2 : (⟨fpSub zeta.c0 p3ShiftGH, zeta.c1, zeta.c2⟩ : P3EF3).canonical := ⟨p3r0_fpSub_canon, hzeta.2.1, hzeta.2.2⟩
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + ((1 + 5) + (1 + (1 + (1 + ((1 + 9) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 63) + (1 + (1 + (1 + (1 + ((1 + 9) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 6) + (1 + ((1 + 73) + (1 + ((1 + 6) + (1 + ((1 + 73) + (1 + ((1 + 6) + (1 + ((1 + 73) + (1 + ((1 + 6) + (1 + ((1 + 73) + (1 + ((1 + 1) + (1 + ((1 + 22) + (1 + ((1 + 1) + (1 + (1 + ((1 + 4) + (1 + (1 + (1 + (1 + (1 + ((1 + 1) + (1 + (1 + (1 + ((1 + 5) + (1 + ((1 + 8) + (1 + ((1 + 8) + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 523)
  -- ip 74..99: M4
  apply rt_smallInt 5 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 34 (by decide))
  apply rt_pick hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 35 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum zeta.c0) rfl
  apply rt_smallInt 1 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 36 (by decide))
  apply rt_smallInt 3 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 37 (by decide))
  rw [p3r0_enc_3]
  apply rt_invoke cert_p3_fn41 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 38 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_41) decode_p3FnBody_41
    ⟨hcfg, rfl, rfl, rfl, zeta.c0, 1, _, p3r0_canon_fits hzeta.1, fitsNum_small 1 (by decide),
     p3r0_fits_of_bounds (by omega) (by omega), p3r0_fits_of_bounds (by omega) (by omega), by omega, rfl, rfl⟩
  apply rt_smallInt 6 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c1 39 (by decide))
  apply rt_pick hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 0 (by decide)) (fitsNum_small 6 (by decide)) (item := encodeScriptNum zeta.c0) rfl
  apply rt_push (.direct 1) p3FnId_73 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 1 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn73 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 2 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_73) decode_p3FnBody_73
    ⟨hcfg, htbl, rfl, rfl, rfl, zeta.c0, encodeScriptNum (fpSub zeta.c0 1), _, p3r0_canon_fits hzeta.1,
     p3r0_fits_of_bounds (by omega) (by omega), p3r0_fits_of_bounds (by omega) (by omega), by omega, rfl, rfl⟩
  apply rt_smallInt 7 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 3 (by decide))
  apply rt_pick hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 4 (by decide)) (fitsNum_small 7 (by decide)) (item := encodeScriptNum zeta.c1) rfl
  apply rt_smallInt 7 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 5 (by decide))
  apply rt_pick hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 6 (by decide)) (fitsNum_small 7 (by decide)) (item := encodeScriptNum zeta.c2) rfl
  apply rt_smallInt 3 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 7 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 8 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 9 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 9 (by decide))
  apply rt_pick hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 10 (by decide)) (fitsNum_small 9 (by decide)) (item := encodeScriptNum zeta.c1) rfl
  apply rt_smallInt 9 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 11 (by decide))
  apply rt_pick hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 12 (by decide)) (fitsNum_small 9 (by decide)) (item := encodeScriptNum zeta.c2) rfl
  apply rt_smallInt 1 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 13 (by decide))
  rw [p3r0_enc_1]
  apply rt_invoke cert_p3_fn12 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 14 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
    ⟨hcfg, rfl, rfl, rfl, ⟨fpSub zeta.c0 1, zeta.c1, zeta.c2⟩, ⟨fpSub zeta.c0 p3ShiftGH, zeta.c1, zeta.c2⟩, _,
     hzc1, hzc2, rfl, rfl⟩
  apply rt_smallInt 3 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 15 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 16 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 17 (by decide))
  apply rt_push (.direct 1) p3FnId_85 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 18 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn85 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 19 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_85) decode_p3FnBody_85
    ⟨hcfg, rfl, rfl, rfl, _, _, _, _, _, _, _, _, _, rest, rfl, rfl⟩
  -- ip 100..125: pick p1, sq^4 -> sq5..sq8, scale by inv32
  apply rt_smallInt 5 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 20 (by decide))
  apply rt_pick hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 21 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum p1.c0) rfl
  apply rt_smallInt 5 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 22 (by decide))
  apply rt_pick hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 23 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum p1.c1) rfl
  apply rt_smallInt 5 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 24 (by decide))
  apply rt_pick hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 25 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum p1.c2) rfl
  apply rt_smallInt 4 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 26 (by decide))
  rw [p3r0_enc_4]
  apply rt_invoke cert_p3_fn97 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 27 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_97) decode_p3FnBody_97 ⟨hcfg, rfl, rfl, rfl, _, _, _, _, rfl, rfl⟩
  apply rt_smallInt 5 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 28 (by decide))
  rw [p3r0_enc_5]
  apply rt_invoke cert_p3_fn100 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 29 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_100) decode_p3FnBody_100 ⟨hcfg, htbl, rfl, rfl, rfl, p1, _, hp1, rfl, rfl⟩
  apply rt_smallInt 4 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 30 (by decide))
  rw [p3r0_enc_4]
  apply rt_invoke cert_p3_fn97 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 31 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_97) decode_p3FnBody_97 ⟨hcfg, rfl, rfl, rfl, _, _, _, _, rfl, rfl⟩
  apply rt_smallInt 5 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 32 (by decide))
  rw [p3r0_enc_5]
  apply rt_invoke cert_p3_fn100 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 33 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_100) decode_p3FnBody_100 ⟨hcfg, htbl, rfl, rfl, rfl, sq5, _, hsq5c, rfl, rfl⟩
  apply rt_smallInt 4 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 34 (by decide))
  rw [p3r0_enc_4]
  apply rt_invoke cert_p3_fn97 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 35 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_97) decode_p3FnBody_97 ⟨hcfg, rfl, rfl, rfl, _, _, _, _, rfl, rfl⟩
  apply rt_smallInt 5 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 36 (by decide))
  rw [p3r0_enc_5]
  apply rt_invoke cert_p3_fn100 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 37 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_100) decode_p3FnBody_100 ⟨hcfg, htbl, rfl, rfl, rfl, sq6, _, hsq6c, rfl, rfl⟩
  apply rt_smallInt 4 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 38 (by decide))
  rw [p3r0_enc_4]
  apply rt_invoke cert_p3_fn97 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c2 39 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_97) decode_p3FnBody_97 ⟨hcfg, rfl, rfl, rfl, _, _, _, _, rfl, rfl⟩
  apply rt_smallInt 5 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 0 (by decide))
  rw [p3r0_enc_5]
  apply rt_invoke cert_p3_fn100 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 1 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_100) decode_p3FnBody_100 ⟨hcfg, htbl, rfl, rfl, rfl, sq7, _, hsq7c, rfl, rfl⟩
  apply rt_push (.direct 1) p3FnId_82 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 2 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn82 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 3 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_82) decode_p3FnBody_82 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  apply rt_smallInt 9 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 4 (by decide))
  rw [p3r0_enc_9]
  have ⟨hf80, hf81, hf82⟩ := p3r0_ef3_fits hsq8c
  apply rt_invoke cert_p3_fn101 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 5 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_101) decode_p3FnBody_101
    ⟨hcfg, htbl, rfl, rfl, rfl, sq8, p3Inv32, _, hf80, hf81, hf82, p3r0_canon_fits p3r0_inv32_canon,
     hm0.1, hm1.1, hm2.1, hm0.2, hm1.2, hm2.2, rfl, rfl⟩
  -- ip 126..144: build [b1, b0]
  apply rt_push (.direct 1) p3FnId_82 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 6 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn82 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 7 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_82) decode_p3FnBody_82 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  apply rt_smallInt 3 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 8 (by decide))
  apply rt_push (.direct 1) p3FnId_67 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 9 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn67 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 10 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_67) decode_p3FnBody_67
    ⟨hcfg, rfl, rfl, rfl, 3, p3Inv32, sc9.c0, _, by decide, rfl,
     p3r0_canon_fits p3r0_inv32_canon, p3r0_canon_fits hsc9c.1, p3r0_fits_of_bounds (by omega) (by omega), by omega, rfl, rfl⟩
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 11 (by decide))
  apply rt_pick hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 12 (by decide)) (fitsNum_small 2 (by decide)) (item := encodeScriptNum sc9.c1) rfl
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 13 (by decide))
  apply rt_pick hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 14 (by decide)) (fitsNum_small 2 (by decide)) (item := encodeScriptNum sc9.c2) rfl
  apply rt_push (.direct 1) p3FnId_82 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 15 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn82 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 16 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_82) decode_p3FnBody_82 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  apply rt_smallInt 6 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 17 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 18 (by decide)) (fitsNum_small 6 (by decide)) rfl
  apply rt_smallInt 3 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 19 (by decide))
  rw [p3r0_enc_3]
  apply rt_invoke cert_p3_fn41 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 20 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_41) decode_p3FnBody_41
    ⟨hcfg, rfl, rfl, rfl, p3Inv32, sc9.c0, _, p3r0_canon_fits p3r0_inv32_canon, p3r0_canon_fits hsc9c.1,
     p3r0_fits_of_bounds (by omega) (by omega), p3r0_fits_of_bounds (by omega) (by omega), by omega, rfl, rfl⟩
  apply rt_push (.direct 1) p3FnId_57 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 21 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn57 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 22 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_57) decode_p3FnBody_57
    ⟨hcfg, htbl, rfl, rfl, rfl, sc9.c1, _, _, _, _, _, _, p3r0_canon_fits hsc9c.2.1,
     p3r0_fits_of_bounds (by omega) (by omega), by omega, rfl, rfl⟩
  apply rt_push (.direct 1) p3FnId_57 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 23 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn57 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 24 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_57) decode_p3FnBody_57
    ⟨hcfg, htbl, rfl, rfl, rfl, sc9.c2, _, _, _, _, _, _, p3r0_canon_fits hsc9c.2.2,
     p3r0_fits_of_bounds (by omega) (by omega), by omega, rfl, rfl⟩
  exact runsTo_refl _

private theorem p3_fn0_roll3_after (l : List P3EF3) (a : P3EF3) (r : List ByteArray) :
    removeAt (3 * l.length + 2) (pushP3EF3List l (pushP3EF3 a r)) =
      some (encodeScriptNum a.c0, pushP3EF3List l (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r)) ∧
    removeAt (3 * l.length + 2) (encodeScriptNum a.c0 :: pushP3EF3List l (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r)) =
      some (encodeScriptNum a.c1, encodeScriptNum a.c0 :: pushP3EF3List l (encodeScriptNum a.c2 :: r)) ∧
    removeAt (3 * l.length + 2) (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: pushP3EF3List l (encodeScriptNum a.c2 :: r)) =
      some (encodeScriptNum a.c2, encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: pushP3EF3List l r) := by
  have h1 : ∀ (ls : List P3EF3) (x : ByteArray) (r1 r2 : List ByteArray),
      removeAt (3 * ls.length + r1.length) (pushP3EF3List ls (r1 ++ x :: r2)) =
        some (x, pushP3EF3List ls (r1 ++ r2)) := by
    intro ls x r1 r2
    induction ls with
    | nil =>
      simp only [pushP3EF3List, List.length_nil, Nat.mul_zero, Nat.zero_add]
      induction r1 with
      | nil => rfl
      | cons hd tl ih => simp only [List.length_cons, List.cons_append, removeAt, ih]
    | cons hd tl ih =>
      simp only [pushP3EF3List, pushP3EF3, List.length_cons]
      have : 3 * (tl.length + 1) + r1.length = (3 * tl.length + r1.length) + 3 := by omega
      rw [this]; simp only [removeAt, ih]
  refine ⟨?_, ?_, ?_⟩
  · simpa [pushP3EF3] using h1 l (encodeScriptNum a.c0) [encodeScriptNum a.c2, encodeScriptNum a.c1] r
  · have h2 := h1 l (encodeScriptNum a.c1) [encodeScriptNum a.c2] r
    simp only [List.length_singleton, List.cons_append, List.nil_append] at h2
    have hidx : 3 * l.length + 2 = (3 * l.length + 1) + 1 := by omega
    rw [hidx]; simp only [removeAt, h2]
  · have h3 := h1 l (encodeScriptNum a.c2) [] r
    simp only [List.length_nil, Nat.add_zero, List.nil_append] at h3
    have hidx : 3 * l.length + 2 = (3 * l.length) + 1 + 1 := by omega
    rw [hidx]; simp only [removeAt, h3]

private theorem p3_fn0_seg3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (b1 b0 sq7 sq6 sq5 p1 : P3EF3) (rest : List ByteArray)
    (hb1 : b1.canonical) (hb0 : b0.canonical) (hsq7 : sq7.canonical) (hsq6 : sq6.canonical)
    (hsq5 : sq5.canonical) :
    let l4 := p3Fn7Out sq7 p3Fn0G2 1 [b0, b1]
    let l8 := p3Fn7Out sq6 p3Fn0G4 1 l4.reverse
    let l16 := p3Fn7Out sq5 p3Fn0G8 1 l8.reverse
    RunsTo 3499
      { ops := p3FnOps_0, ip := 145, codeSep := cs,
        stack := pushP3EF3 b1 (pushP3EF3 b0 (pushP3EF3 sq7 (pushP3EF3 sq6 (pushP3EF3 sq5 (pushP3EF3 p1 rest))))),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_0, ip := 196, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 16) :: encodeScriptNum p3Fn0KronBits1 ::
                 encodeScriptNum p3Fn0KronBits2 :: encodeScriptNum p3Fn0KronG0 ::
                 pushP3EF3 ⟨0, 0, 0⟩ (p3Fn0_p5 :: pushP3EF3 p1 (pushP3EF3List l16 rest)),
        altStack := alt, controlStack := .loop 195 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let l4 := p3Fn7Out sq7 p3Fn0G2 1 [b0, b1]
  let l8 := p3Fn7Out sq6 p3Fn0G4 1 l4.reverse
  let l16 := p3Fn7Out sq5 p3Fn0G8 1 l8.reverse
  have hl4Len : l4.length = 4 := p3r0_fn7_out_len sq7 p3Fn0G2 1 [b0, b1]
  have hl8Len : l8.length = 8 := by rw [show l8.length = 2 * l4.reverse.length from p3r0_fn7_out_len _ _ _ _, List.length_reverse, hl4Len]
  have hl16Len : l16.length = 16 := by rw [show l16.length = 2 * l8.reverse.length from p3r0_fn7_out_len _ _ _ _, List.length_reverse, hl8Len]
  have hl4c : ∀ x ∈ l4.reverse, x.canonical := fun x hx => p3r0_fn7_out_canon x (List.mem_reverse.mp hx)
  have hl8c : ∀ x ∈ l8.reverse, x.canonical := fun x hx => p3r0_fn7_out_canon x (List.mem_reverse.mp hx)
  have ⟨hr4a, hr4b, hr4c⟩ := p3_fn0_roll3_after l4 sq6 (pushP3EF3 sq5 (pushP3EF3 p1 rest))
  have ⟨hr8a, hr8b, hr8c⟩ := p3_fn0_roll3_after l8 sq5 (pushP3EF3 p1 rest)
  have ⟨hr16a, hr16b, hr16c⟩ := p3_fn0_roll3_after l16 p1 rest
  rw [hl4Len] at hr4a hr4b hr4c
  rw [hl8Len] at hr8a hr8b hr8c
  rw [hl16Len] at hr16a hr16b hr16c
  have hp5Sz : p3Fn0_p5.data.size = 720 := p3Fn0_p5_size
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + (248 * 2 - 8)) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + (248 * 4 - 8)) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + (248 * 8 - 8)) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))))))))))))) = 3499)
  -- ip 145..156: roll sq7, k=2 butterfly
  apply rt_smallInt 8 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 25 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 26 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_smallInt 8 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 27 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 28 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_smallInt 8 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 29 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 30 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_smallInt 1 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 31 (by decide))
  apply rt_push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xfe, 0xff, 0x00]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 32 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_g2]
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 33 (by decide))
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 34 (by decide))
  apply rt_push (.direct 1) p3FnId_7 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 35 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn7 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 36 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_7) decode_p3FnBody_7
    ⟨hcfg, htbl, rfl, rfl, 2, p3Fn0G2, 1, sq7, [b0, b1], pushP3EF3 sq6 (pushP3EF3 sq5 (pushP3EF3 p1 rest)),
     by decide, by decide, rfl, p3r0_g2_canon, p3r0_one_canon, hsq7,
     (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact hb0; rcases List.mem_cons.mp hx' with rfl | hx''; exact hb1; cases hx''),
     rfl, rfl, rfl⟩
  -- ip 157..168: roll sq6 (14), k=4 butterfly
  apply rt_smallInt 14 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 37 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 38 (by decide)) (fitsNum_small 14 (by decide)) hr4a
  apply rt_smallInt 14 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c3 39 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 0 (by decide)) (fitsNum_small 14 (by decide)) hr4b
  apply rt_smallInt 14 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 1 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 2 (by decide)) (fitsNum_small 14 (by decide)) hr4c
  apply rt_smallInt 1 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 3 (by decide))
  apply rt_push (.direct 6) (ByteArray.mk #[0x00, 0xff, 0xff, 0xff, 0xff, 0x00]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 4 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_g4]
  apply rt_smallInt 4 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 5 (by decide))
  apply rt_smallInt 4 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 6 (by decide))
  apply rt_push (.direct 1) p3FnId_7 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 7 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn7 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 8 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_7) decode_p3FnBody_7
    ⟨hcfg, htbl, rfl, rfl, 4, p3Fn0G4, 1, sq6, l4.reverse, pushP3EF3 sq5 (pushP3EF3 p1 rest),
     by decide, by decide, by rw [List.length_reverse, hl4Len], p3r0_g4_canon, p3r0_one_canon, hsq6, hl4c,
     rfl, by simp only [List.reverse_reverse, pushP3EF3]; rfl, rfl⟩
  -- ip 169..180: roll sq5 (26), k=8 butterfly
  apply rt_push (.direct 1) (ByteArray.mk #[0x1a]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 9 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_26]
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 10 (by decide)) (fitsNum_small 26 (by decide)) hr8a
  apply rt_push (.direct 1) (ByteArray.mk #[0x1a]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 11 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_26]
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 12 (by decide)) (fitsNum_small 26 (by decide)) hr8b
  apply rt_push (.direct 1) (ByteArray.mk #[0x1a]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 13 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_26]
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 14 (by decide)) (fitsNum_small 26 (by decide)) hr8c
  apply rt_smallInt 1 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 15 (by decide))
  apply rt_push (.direct 5) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x10]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 16 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_g8]
  apply rt_smallInt 8 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 17 (by decide))
  apply rt_smallInt 8 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 18 (by decide))
  apply rt_push (.direct 1) p3FnId_7 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 19 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn7 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 20 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_7) decode_p3FnBody_7
    ⟨hcfg, htbl, rfl, rfl, 8, p3Fn0G8, 1, sq5, l8.reverse, pushP3EF3 p1 rest,
     by decide, by decide, by rw [List.length_reverse, hl8Len], p3r0_g8_canon, p3r0_one_canon, hsq5, hl8c,
     rfl, by simp only [List.reverse_reverse, pushP3EF3]; rfl, rfl⟩
  -- ip 181..195: roll p1 (50), push 720B blob, 0,0,0, kg0, kb2, kb1, 16, BEGIN
  apply rt_push (.direct 1) (ByteArray.mk #[0x32]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 21 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_50]
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 22 (by decide)) (fitsNum_small 50 (by decide)) hr16a
  apply rt_push (.direct 1) (ByteArray.mk #[0x32]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 23 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_50]
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 24 (by decide)) (fitsNum_small 50 (by decide)) hr16b
  apply rt_push (.direct 1) (ByteArray.mk #[0x32]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 25 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_50]
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c4 26 (by decide)) (fitsNum_small 50 (by decide)) hr16c
  apply rt_push .pushData2 p3Fn0_p5 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c5 0 (by decide)) (by dsimp only [isMinimalPush]; rw [hp5Sz]; decide) (by omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 0 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 1 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 2 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 9) (ByteArray.mk #[0x01, 0x40, 0x00, 0x00, 0xff, 0xbf, 0xff, 0xff, 0x00]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 3 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_kg0]
  apply rt_push (.direct 4) (ByteArray.mk #[0x55, 0x55, 0x95, 0x2a]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 4 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_kb2]
  apply rt_push (.direct 4) (ByteArray.mk #[0xab, 0x56, 0x55, 0x55]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 5 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_kb1]
  apply rt_smallInt 16 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 6 (by decide))
  exact runsTo_begin
    { ops := p3FnOps_0, ip := 195, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat 16) :: encodeScriptNum p3Fn0KronBits1 ::
               encodeScriptNum p3Fn0KronBits2 :: encodeScriptNum p3Fn0KronG0 ::
               pushP3EF3 ⟨0, 0, 0⟩ (p3Fn0_p5 :: pushP3EF3 p1 (pushP3EF3List l16 rest)),
      altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (p3_fn0_lt 195 (by decide)) (p3r0_get_eq rfl _ _ _ (p3Fn0_op_c6 7 (by decide)))

private theorem p3_unpack17x3_len (n : Nat) (b0 b1 b2 : ByteArray) (r : List ByteArray) :
    (p3Unpack17x3Push b0 b1 b2 n r).length = 3 * n + r.length := by
  induction n generalizing b0 b1 b2 r with
  | zero => change r.length = 3 * 0 + r.length; omega
  | succ k ih =>
    change (p3Unpack17x3Push _ _ _ k (_ :: _ :: _ :: r)).length = 3 * (k + 1) + r.length
    rw [ih]; simp only [List.length_cons]; omega

private theorem p3_unpackU64Push_len (n : Nat) (bs : ByteArray) (r : List ByteArray) :
    (p3UnpackU64Push bs n r).length = n + r.length := by
  induction n generalizing bs r with
  | zero => change r.length = 0 + r.length; omega
  | succ k ih =>
    change (p3UnpackU64Push _ k (_ :: r)).length = (k + 1) + r.length
    rw [ih]; simp only [List.length_cons]; omega

private theorem p3_list_get_append {α : Type} (l1 l2 : List α) (n : Nat) :
    (l1 ++ l2)[l1.length + n]? = l2[n]? := by
  induction l1 with
  | nil => simp
  | cons a t ih => simpa [Nat.succ_add] using ih

private theorem p3_unpack17x3_split (n : Nat) (b0 b1 b2 : ByteArray) (r : List ByteArray) :
    p3Unpack17x3Push b0 b1 b2 n r = p3Unpack17x3Push b0 b1 b2 n [] ++ r := by
  have hgen : ∀ m x0 x1 x2 r1 r2,
      p3Unpack17x3Push x0 x1 x2 m (r1 ++ r2) = p3Unpack17x3Push x0 x1 x2 m r1 ++ r2 := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _; rfl
    | succ k ih =>
      intro x0 x1 x2 r1 r2
      exact ih (x0.extract 17 x0.size) (x1.extract 17 x1.size) (x2.extract 17 x2.size)
        (encodeScriptNum (decodeScriptNum (x2.extract 0 17) % P) ::
         encodeScriptNum (decodeScriptNum (x1.extract 0 17) % P) ::
         encodeScriptNum (decodeScriptNum (x0.extract 0 17) % P) :: r1) r2
  exact hgen n b0 b1 b2 [] r

private theorem p3_unpackU64_split (n : Nat) (bs : ByteArray) (r : List ByteArray) :
    p3UnpackU64Push bs n r = p3UnpackU64Push bs n [] ++ r := by
  have hgen : ∀ m x r1 r2, p3UnpackU64Push x m (r1 ++ r2) = p3UnpackU64Push x m r1 ++ r2 := by
    intro m
    induction m with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro x r1 r2
      exact ih (x.extract 8 x.size) (encodeScriptNum (decodeScriptNum (x.extract 0 8 ++ zeroByte)) :: r1) r2
  exact hgen n bs [] r

private theorem p3_rem_app (l1 l2 : List ByteArray) (k : Nat) (x : ByteArray) (l2' : List ByteArray)
    (h : removeAt k l2 = some (x, l2')) : removeAt (l1.length + k) (l1 ++ l2) = some (x, l1 ++ l2') := by
  induction l1 with
  | nil => simpa using h
  | cons a t ih => simp only [List.length_cons, List.cons_append, Nat.succ_add, removeAt, ih]

private theorem p3_fn0_seg4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (b1e b2e ge : Int) (ce p1 m4 alpha : P3EF3) (b0 b1 b2 f2 aux24 codeBlob : ByteArray)
    (hfc0 : FitsNum ce.c0) (hfc1 : FitsNum ce.c1) (hfc2 : FitsNum ce.c2)
    (hp0 : padScriptNum (encodeScriptNum ce.c0) 187 = some b0 ∧ b0.size = 187)
    (hp1 : padScriptNum (encodeScriptNum ce.c1) 187 = some b1 ∧ b1.size = 187)
    (hp2 : padScriptNum (encodeScriptNum ce.c2) 187 = some b2 ∧ b2.size = 187)
    (hnn : p3Unpack17x3Nonneg 11 b0 b1 b2)
    (hf2Sz : f2.size = 2256) :
    let rc := p3Unpack17x3Push b0 b1 b2 11 []
    let op1 := p3UnpackU64Push ((f2.extract 144 f2.size).extract 0 408) 51 []
    let op2 := p3UnpackU64Push ((f2.extract 624 f2.size).extract 0 408) 51 []
    RunsTo 1416
      { ops := p3FnOps_0, ip := 201, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum b1e :: encodeScriptNum b2e :: encodeScriptNum ge ::
                 pushP3EF3 ce (ByteArray.empty :: pushP3EF3 p1 (pushP3EF3 m4 (pushP3EF3 p1 (pushP3EF3 alpha [f2, aux24, codeBlob])))),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_0, ip := 239, codeSep := cs,
        stack := op2 ++ op1 ++ rc ++ pushP3EF3 m4 (pushP3EF3 alpha [aux24, codeBlob]),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hrcLen0 : (p3Unpack17x3Push b0 b1 b2 11 []).length = 33 := p3_unpack17x3_len 11 b0 b1 b2 []
  have hop1Len0 : (p3UnpackU64Push ((f2.extract 144 f2.size).extract 0 408) 51 []).length = 51 := p3_unpackU64Push_len 51 _ []
  have hop2Len0 : (p3UnpackU64Push ((f2.extract 624 f2.size).extract 0 408) 51 []).length = 51 := p3_unpackU64Push_len 51 _ []
  have hrcSplit : ∀ r, p3Unpack17x3Push b0 b1 b2 11 r = p3Unpack17x3Push b0 b1 b2 11 [] ++ r := p3_unpack17x3_split 11 b0 b1 b2
  have hopSplit1 : ∀ r, p3UnpackU64Push ((f2.extract 144 f2.size).extract 0 408) 51 r = p3UnpackU64Push ((f2.extract 144 f2.size).extract 0 408) 51 [] ++ r := p3_unpackU64_split 51 _
  have hopSplit2 : ∀ r, p3UnpackU64Push ((f2.extract 624 f2.size).extract 0 408) 51 r = p3UnpackU64Push ((f2.extract 624 f2.size).extract 0 408) 51 [] ++ r := p3_unpackU64_split 51 _
  generalize p3Unpack17x3Push b0 b1 b2 11 [] = rc at hrcLen0 hrcSplit ⊢
  generalize p3UnpackU64Push ((f2.extract 144 f2.size).extract 0 408) 51 [] = op1 at hop1Len0 hopSplit1 ⊢
  generalize p3UnpackU64Push ((f2.extract 624 f2.size).extract 0 408) 51 [] = op2 at hop2Len0 hopSplit2 ⊢
  have hrm38 : removeAt 38 (rc ++ pushP3EF3 m4 (pushP3EF3 p1 (pushP3EF3 alpha [f2, aux24, codeBlob]))) =
      some (encodeScriptNum p1.c0, rc ++ pushP3EF3 m4 (encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: pushP3EF3 alpha [f2, aux24, codeBlob])) := by
    rw [show (38 : Nat) = rc.length + 5 from by omega]
    exact p3_rem_app rc _ 5 _ _ rfl
  have hrm37 : removeAt 37 (rc ++ pushP3EF3 m4 (encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: pushP3EF3 alpha [f2, aux24, codeBlob])) =
      some (encodeScriptNum p1.c1, rc ++ pushP3EF3 m4 (encodeScriptNum p1.c2 :: pushP3EF3 alpha [f2, aux24, codeBlob])) := by
    rw [show (37 : Nat) = rc.length + 4 from by omega]
    exact p3_rem_app rc _ 4 _ _ rfl
  have hrm36 : removeAt 36 (rc ++ pushP3EF3 m4 (encodeScriptNum p1.c2 :: pushP3EF3 alpha [f2, aux24, codeBlob])) =
      some (encodeScriptNum p1.c2, rc ++ pushP3EF3 m4 (pushP3EF3 alpha [f2, aux24, codeBlob])) := by
    rw [show (36 : Nat) = rc.length + 3 from by omega]
    exact p3_rem_app rc _ 3 _ _ rfl
  have hpk39 : (rc ++ pushP3EF3 m4 (pushP3EF3 alpha [f2, aux24, codeBlob]))[39]? = some f2 := by
    rw [show (39 : Nat) = rc.length + 6 from by omega]
    exact p3_list_get_append rc _ 6
  have hpk90 : (op1 ++ rc ++ pushP3EF3 m4 (pushP3EF3 alpha [f2, aux24, codeBlob]))[90]? = some f2 := by
    rw [show (90 : Nat) = (op1 ++ rc).length + 6 from by simp only [List.length_append, hop1Len0, hrcLen0]]
    exact p3_list_get_append (op1 ++ rc) _ 6
  have hrm141 : removeAt 141 (op2 ++ op1 ++ rc ++ pushP3EF3 m4 (pushP3EF3 alpha [f2, aux24, codeBlob])) =
      some (f2, op2 ++ op1 ++ rc ++ pushP3EF3 m4 (pushP3EF3 alpha [aux24, codeBlob])) := by
    rw [show (141 : Nat) = (op2 ++ op1 ++ rc).length + 6 from by simp only [List.length_append, hop2Len0, hop1Len0, hrcLen0]]
    exact p3_rem_app (op2 ++ op1 ++ rc) _ 6 _ _ rfl
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + ((1 + 9) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 331) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 519) + (1 + (1 + (1 + (1 + ((1 + 519) + (1 + (1 + (1 + 0))))))))))))))))))))))))))))))))))))) = 1416)
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 13 (by decide))
  apply rt_smallInt 6 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 14 (by decide))
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 15 (by decide)) (fitsNum_small 6 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 16 (by decide)) (by decide) (by decide)
  apply rt_eqVerify hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 17 (by decide)) rfl
  apply rt_push (.direct 1) p3FnId_85 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 18 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn85 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 19 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_85) decode_p3FnBody_85
    ⟨hcfg, rfl, rfl, rfl, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩
  apply rt_rot hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 20 (by decide))
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 21 (by decide))
  apply rt_nip hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 22 (by decide))
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 23 (by decide))
  apply rt_rot hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 24 (by decide))
  apply rt_rot hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 25 (by decide))
  apply rt_rot hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 26 (by decide))
  apply rt_push (.direct 1) p3FnId_14 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 27 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn14 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 28 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_14) decode_p3FnBody_14
    ⟨hcfg, rfl, rfl, rfl, ce.c0, ce.c1, ce.c2, b0, b1, b2, _, hfc0, hfc1, hfc2,
     hp0.1, hp0.2, hp1.1, hp1.2, hp2.1, hp2.2, hnn, rfl, rfl⟩
  rw [hrcSplit]
  apply rt_push (.direct 1) (ByteArray.mk #[0x26]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 29 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_38]
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 30 (by decide)) (fitsNum_small 38 (by decide)) (item := encodeScriptNum p1.c0) (r' := rc ++ pushP3EF3 m4 (encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: pushP3EF3 alpha [f2, aux24, codeBlob])) hrm38
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 31 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x25]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 32 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_37]
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 33 (by decide)) (fitsNum_small 37 (by decide)) (item := encodeScriptNum p1.c1) (r' := rc ++ pushP3EF3 m4 (encodeScriptNum p1.c2 :: pushP3EF3 alpha [f2, aux24, codeBlob])) hrm37
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 34 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x24]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 35 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_36]
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 36 (by decide)) (fitsNum_small 36 (by decide)) (item := encodeScriptNum p1.c2) (r' := rc ++ pushP3EF3 m4 (pushP3EF3 alpha [f2, aux24, codeBlob])) hrm36
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 37 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x27]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 38 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_39]
  apply rt_pick hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c6 39 (by decide)) (fitsNum_small 39 (by decide)) (item := f2) hpk39
  apply rt_push (.direct 2) (ByteArray.mk #[0x90, 0x00]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c7 0 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_144]
  apply rt_push (.direct 1) p3FnId_84 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c7 1 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn84 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c7 2 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_84) decode_p3FnBody_84
    ⟨hcfg, htbl, rfl, rfl, rfl, 144, f2, _, by decide, by omega, rfl, rfl⟩
  rw [hopSplit1, ← List.append_assoc]
  apply rt_push (.direct 1) (ByteArray.mk #[0x5a]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c7 3 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_90]
  apply rt_pick hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c7 4 (by decide)) (fitsNum_small 90 (by decide)) (item := f2) hpk90
  apply rt_push (.direct 2) (ByteArray.mk #[0x70, 0x02]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c7 5 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_624]
  apply rt_push (.direct 1) p3FnId_84 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c7 6 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn84 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c7 7 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_84) decode_p3FnBody_84
    ⟨hcfg, htbl, rfl, rfl, rfl, 624, f2, _, by decide, by omega, rfl, rfl⟩
  rw [hopSplit2, ← List.append_assoc, ← List.append_assoc]
  apply rt_push (.direct 2) (ByteArray.mk #[0x8d, 0x00]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c7 8 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_141]
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c7 9 (by decide)) (fitsNum_small 141 (by decide)) (item := f2) (r' := op2 ++ op1 ++ rc ++ pushP3EF3 m4 (pushP3EF3 alpha [aux24, codeBlob])) hrm141
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c7 10 (by decide))
  exact runsTo_refl _

private theorem p3_fn0_seg5 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (s0 sOut : List ByteArray) (chainCost : Nat)
    (hchain : P3DagChainRun tx idx cfg fn alt p3Fn0DagChunks s0 sOut chainCost) :
    RunsTo chainCost
      { ops := p3FnOps_0, ip := 239, codeSep := cs,
        stack := s0, altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_0, ip := 287, codeSep := cs,
        stack := sOut, altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  unfold p3Fn0DagChunks at hchain
  cases hchain with | @cons _ _ _ _ _ c1_0 c2_0 hrun0 hchain =>
  apply rt_cast_cost (by omega : 1 + (1 + ((1 + (2 + c1_0)) + c2_0)) = (5 + c1_0) + c2_0)
  have hlen0 : (p3OpPushData (p3Fn0_c7[11])).data.size = 74 := rfl
  apply rt_push (.direct 74) (p3OpPushData (p3Fn0_c7[11])) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c7 11 (by decide)) (by decide) (by omega)
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c7 12 (by decide))
  rw [p3r0_enc_2]
  apply rt_invoke cert_p3_fn88 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c7 13 (by decide)) (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88 ⟨hcfg, rfl, rfl, p3OpPushData (p3Fn0_c7[11]), _, _, _, hrun0, rfl, rfl, rfl⟩
  cases hchain with | @cons _ _ _ _ _ c1_1 c2_1 hrun1 hchain =>
  apply rt_cast_cost (by omega : 1 + (1 + ((1 + (2 + c1_1)) + c2_1)) = (5 + c1_1) + c2_1)
  have hlen1 : (p3OpPushData (p3Fn0_c7[14])).data.size = 74 := rfl
  apply rt_push (.direct 74) (p3OpPushData (p3Fn0_c7[14])) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c7 14 (by decide)) (by decide) (by omega)
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c7 15 (by decide))
  rw [p3r0_enc_2]
  apply rt_invoke cert_p3_fn88 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c7 16 (by decide)) (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88 ⟨hcfg, rfl, rfl, p3OpPushData (p3Fn0_c7[14]), _, _, _, hrun1, rfl, rfl, rfl⟩
  cases hchain with | @cons _ _ _ _ _ c1_2 c2_2 hrun2 hchain =>
  apply rt_cast_cost (by omega : 1 + (1 + ((1 + (2 + c1_2)) + c2_2)) = (5 + c1_2) + c2_2)
  have hlen2 : (p3OpPushData (p3Fn0_c8[0])).data.size = 74 := rfl
  apply rt_push (.direct 74) (p3OpPushData (p3Fn0_c8[0])) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c8 0 (by decide)) (by decide) (by omega)
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c8 1 (by decide))
  rw [p3r0_enc_2]
  apply rt_invoke cert_p3_fn88 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c8 2 (by decide)) (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88 ⟨hcfg, rfl, rfl, p3OpPushData (p3Fn0_c8[0]), _, _, _, hrun2, rfl, rfl, rfl⟩
  cases hchain with | @cons _ _ _ _ _ c1_3 c2_3 hrun3 hchain =>
  apply rt_cast_cost (by omega : 1 + (1 + ((1 + (2 + c1_3)) + c2_3)) = (5 + c1_3) + c2_3)
  have hlen3 : (p3OpPushData (p3Fn0_c8[3])).data.size = 75 := rfl
  apply rt_push (.direct 75) (p3OpPushData (p3Fn0_c8[3])) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c8 3 (by decide)) (by decide) (by omega)
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c8 4 (by decide))
  rw [p3r0_enc_2]
  apply rt_invoke cert_p3_fn88 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c8 5 (by decide)) (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88 ⟨hcfg, rfl, rfl, p3OpPushData (p3Fn0_c8[3]), _, _, _, hrun3, rfl, rfl, rfl⟩
  cases hchain with | @cons _ _ _ _ _ c1_4 c2_4 hrun4 hchain =>
  apply rt_cast_cost (by omega : 1 + (1 + ((1 + (2 + c1_4)) + c2_4)) = (5 + c1_4) + c2_4)
  have hlen4 : (p3OpPushData (p3Fn0_c9[0])).data.size = 75 := rfl
  apply rt_push (.direct 75) (p3OpPushData (p3Fn0_c9[0])) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c9 0 (by decide)) (by decide) (by omega)
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c9 1 (by decide))
  rw [p3r0_enc_2]
  apply rt_invoke cert_p3_fn88 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c9 2 (by decide)) (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88 ⟨hcfg, rfl, rfl, p3OpPushData (p3Fn0_c9[0]), _, _, _, hrun4, rfl, rfl, rfl⟩
  cases hchain with | @cons _ _ _ _ _ c1_5 c2_5 hrun5 hchain =>
  apply rt_cast_cost (by omega : 1 + (1 + ((1 + (2 + c1_5)) + c2_5)) = (5 + c1_5) + c2_5)
  have hlen5 : (p3OpPushData (p3Fn0_c9[3])).data.size = 75 := rfl
  apply rt_push (.direct 75) (p3OpPushData (p3Fn0_c9[3])) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c9 3 (by decide)) (by decide) (by omega)
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c9 4 (by decide))
  rw [p3r0_enc_2]
  apply rt_invoke cert_p3_fn88 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c9 5 (by decide)) (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88 ⟨hcfg, rfl, rfl, p3OpPushData (p3Fn0_c9[3]), _, _, _, hrun5, rfl, rfl, rfl⟩
  cases hchain with | @cons _ _ _ _ _ c1_6 c2_6 hrun6 hchain =>
  apply rt_cast_cost (by omega : 1 + (1 + ((1 + (2 + c1_6)) + c2_6)) = (5 + c1_6) + c2_6)
  have hlen6 : (p3OpPushData (p3Fn0_c10[0])).data.size = 75 := rfl
  apply rt_push (.direct 75) (p3OpPushData (p3Fn0_c10[0])) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c10 0 (by decide)) (by decide) (by omega)
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c10 1 (by decide))
  rw [p3r0_enc_2]
  apply rt_invoke cert_p3_fn88 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c10 2 (by decide)) (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88 ⟨hcfg, rfl, rfl, p3OpPushData (p3Fn0_c10[0]), _, _, _, hrun6, rfl, rfl, rfl⟩
  cases hchain with | @cons _ _ _ _ _ c1_7 c2_7 hrun7 hchain =>
  apply rt_cast_cost (by omega : 1 + (1 + ((1 + (2 + c1_7)) + c2_7)) = (5 + c1_7) + c2_7)
  have hlen7 : (p3OpPushData (p3Fn0_c10[3])).data.size = 75 := rfl
  apply rt_push (.direct 75) (p3OpPushData (p3Fn0_c10[3])) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c10 3 (by decide)) (by decide) (by omega)
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c10 4 (by decide))
  rw [p3r0_enc_2]
  apply rt_invoke cert_p3_fn88 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c10 5 (by decide)) (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88 ⟨hcfg, rfl, rfl, p3OpPushData (p3Fn0_c10[3]), _, _, _, hrun7, rfl, rfl, rfl⟩
  cases hchain with | @cons _ _ _ _ _ c1_8 c2_8 hrun8 hchain =>
  apply rt_cast_cost (by omega : 1 + (1 + ((1 + (2 + c1_8)) + c2_8)) = (5 + c1_8) + c2_8)
  have hlen8 : (p3OpPushData (p3Fn0_c11[0])).data.size = 75 := rfl
  apply rt_push (.direct 75) (p3OpPushData (p3Fn0_c11[0])) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c11 0 (by decide)) (by decide) (by omega)
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c11 1 (by decide))
  rw [p3r0_enc_2]
  apply rt_invoke cert_p3_fn88 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c11 2 (by decide)) (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88 ⟨hcfg, rfl, rfl, p3OpPushData (p3Fn0_c11[0]), _, _, _, hrun8, rfl, rfl, rfl⟩
  cases hchain with | @cons _ _ _ _ _ c1_9 c2_9 hrun9 hchain =>
  apply rt_cast_cost (by omega : 1 + (1 + ((1 + (2 + c1_9)) + c2_9)) = (5 + c1_9) + c2_9)
  have hlen9 : (p3OpPushData (p3Fn0_c11[3])).data.size = 74 := rfl
  apply rt_push (.direct 74) (p3OpPushData (p3Fn0_c11[3])) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c11 3 (by decide)) (by decide) (by omega)
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c11 4 (by decide))
  rw [p3r0_enc_2]
  apply rt_invoke cert_p3_fn88 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c11 5 (by decide)) (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88 ⟨hcfg, rfl, rfl, p3OpPushData (p3Fn0_c11[3]), _, _, _, hrun9, rfl, rfl, rfl⟩
  cases hchain with | @cons _ _ _ _ _ c1_10 c2_10 hrun10 hchain =>
  apply rt_cast_cost (by omega : 1 + (1 + ((1 + (2 + c1_10)) + c2_10)) = (5 + c1_10) + c2_10)
  have hlen10 : (p3OpPushData (p3Fn0_c12[0])).data.size = 75 := rfl
  apply rt_push (.direct 75) (p3OpPushData (p3Fn0_c12[0])) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c12 0 (by decide)) (by decide) (by omega)
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c12 1 (by decide))
  rw [p3r0_enc_2]
  apply rt_invoke cert_p3_fn88 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c12 2 (by decide)) (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88 ⟨hcfg, rfl, rfl, p3OpPushData (p3Fn0_c12[0]), _, _, _, hrun10, rfl, rfl, rfl⟩
  cases hchain with | @cons _ _ _ _ _ c1_11 c2_11 hrun11 hchain =>
  apply rt_cast_cost (by omega : 1 + (1 + ((1 + (2 + c1_11)) + c2_11)) = (5 + c1_11) + c2_11)
  have hlen11 : (p3OpPushData (p3Fn0_c12[3])).data.size = 74 := rfl
  apply rt_push (.direct 74) (p3OpPushData (p3Fn0_c12[3])) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c12 3 (by decide)) (by decide) (by omega)
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c12 4 (by decide))
  rw [p3r0_enc_2]
  apply rt_invoke cert_p3_fn88 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c12 5 (by decide)) (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88 ⟨hcfg, rfl, rfl, p3OpPushData (p3Fn0_c12[3]), _, _, _, hrun11, rfl, rfl, rfl⟩
  cases hchain with | @cons _ _ _ _ _ c1_12 c2_12 hrun12 hchain =>
  apply rt_cast_cost (by omega : 1 + (1 + ((1 + (2 + c1_12)) + c2_12)) = (5 + c1_12) + c2_12)
  have hlen12 : (p3OpPushData (p3Fn0_c13[0])).data.size = 74 := rfl
  apply rt_push (.direct 74) (p3OpPushData (p3Fn0_c13[0])) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c13 0 (by decide)) (by decide) (by omega)
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c13 1 (by decide))
  rw [p3r0_enc_2]
  apply rt_invoke cert_p3_fn88 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c13 2 (by decide)) (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88 ⟨hcfg, rfl, rfl, p3OpPushData (p3Fn0_c13[0]), _, _, _, hrun12, rfl, rfl, rfl⟩
  cases hchain with | @cons _ _ _ _ _ c1_13 c2_13 hrun13 hchain =>
  apply rt_cast_cost (by omega : 1 + (1 + ((1 + (2 + c1_13)) + c2_13)) = (5 + c1_13) + c2_13)
  have hlen13 : (p3OpPushData (p3Fn0_c13[3])).data.size = 74 := rfl
  apply rt_push (.direct 74) (p3OpPushData (p3Fn0_c13[3])) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c13 3 (by decide)) (by decide) (by omega)
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c13 4 (by decide))
  rw [p3r0_enc_2]
  apply rt_invoke cert_p3_fn88 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c13 5 (by decide)) (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88 ⟨hcfg, rfl, rfl, p3OpPushData (p3Fn0_c13[3]), _, _, _, hrun13, rfl, rfl, rfl⟩
  cases hchain with | @cons _ _ _ _ _ c1_14 c2_14 hrun14 hchain =>
  apply rt_cast_cost (by omega : 1 + (1 + ((1 + (2 + c1_14)) + c2_14)) = (5 + c1_14) + c2_14)
  have hlen14 : (p3OpPushData (p3Fn0_c14[0])).data.size = 75 := rfl
  apply rt_push (.direct 75) (p3OpPushData (p3Fn0_c14[0])) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 0 (by decide)) (by decide) (by omega)
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 1 (by decide))
  rw [p3r0_enc_2]
  apply rt_invoke cert_p3_fn88 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 2 (by decide)) (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88 ⟨hcfg, rfl, rfl, p3OpPushData (p3Fn0_c14[0]), _, _, _, hrun14, rfl, rfl, rfl⟩
  cases hchain with | @cons _ _ _ _ _ c1_15 c2_15 hrun15 hchain =>
  apply rt_cast_cost (by omega : 1 + (1 + ((1 + (2 + c1_15)) + c2_15)) = (5 + c1_15) + c2_15)
  have hlen15 : (p3OpPushData (p3Fn0_c14[3])).data.size = 12 := rfl
  apply rt_push (.direct 12) (p3OpPushData (p3Fn0_c14[3])) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 3 (by decide)) (by decide) (by omega)
  apply rt_smallInt 2 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 4 (by decide))
  rw [p3r0_enc_2]
  apply rt_invoke cert_p3_fn88 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 5 (by decide)) (p3FnLookup_of_hasTable htbl p3FnLookup_88) decode_p3FnBody_88 ⟨hcfg, rfl, rfl, p3OpPushData (p3Fn0_c14[3]), _, _, _, hrun15, rfl, rfl, rfl⟩
  cases hchain
  exact runsTo_refl _

private theorem p3_fn0_seg6a (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray))
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (air0 : P3EF3) (nips tail : List ByteArray) (hnips : nips.length = 129) :
    RunsTo 654
      { ops := p3FnOps_0, ip := 287, codeSep := cs,
        stack := pushP3EF3 air0 (nips ++ tail),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_0, ip := 301, codeSep := cs,
        stack := pushP3EF3 air0 tail,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (5 * 129 + (1 + (1 + (1 + (1 + 0))))))))) = 654)
  apply rt_toAlt hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 6 (by decide))
  apply rt_toAlt hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 7 (by decide))
  apply rt_toAlt hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 8 (by decide))
  apply rt_push (.direct 2) (ByteArray.mk #[0x81, 0x00]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 9 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_129]
  apply runsTo_trans (runsTo_begin
    { ops := p3FnOps_0, ip := 291, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat 129) :: (nips ++ tail),
      altStack := encodeScriptNum air0.c0 :: encodeScriptNum air0.c1 :: encodeScriptNum air0.c2 :: alt,
      controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (p3_fn0_lt 291 (by decide)) (p3r0_get_eq rfl _ _ _ (p3Fn0_op_c14 10 (by decide))))
  apply runsTo_trans (by
    have h := p3_fn0_nip_loop tx idx cfg hcfg fn
      (encodeScriptNum air0.c0 :: encodeScriptNum air0.c1 :: encodeScriptNum air0.c2 :: alt)
      cs ctrl hact nips tail (by omega) (by omega)
    rw [hnips] at h; exact h)
  apply rt_drop hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 16 (by decide))
  apply rt_fromAlt hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 17 (by decide))
  apply rt_fromAlt hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 18 (by decide))
  apply rt_fromAlt hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 19 (by decide))
  exact runsTo_refl _

private theorem p3_fn0_seg6b (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (air0 m4 : P3EF3) (mid rest : List ByteArray)
    (hmid : mid.length = 135) (hair0 : air0.canonical) (hm4 : m4.canonical) :
    RunsTo 71
      { ops := p3FnOps_0, ip := 301, codeSep := cs,
        stack := pushP3EF3 air0 (mid ++ pushP3EF3 m4 rest),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_0, ip := 309, codeSep := cs,
        stack := pushP3EF3 (P3EF3.mul air0 m4) (mid ++ rest),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hrm140a : removeAt 140 (pushP3EF3 air0 (mid ++ pushP3EF3 m4 rest)) =
      some (encodeScriptNum m4.c0, pushP3EF3 air0 (mid ++ encodeScriptNum m4.c2 :: encodeScriptNum m4.c1 :: rest)) := by
    rw [show (140 : Nat) = (pushP3EF3 air0 mid).length + 2 from by simp only [pushP3EF3, List.length_cons, hmid]]
    exact p3_rem_app (pushP3EF3 air0 mid) _ 2 _ _ rfl
  have hrm140b : removeAt 140 (encodeScriptNum m4.c0 :: pushP3EF3 air0 (mid ++ encodeScriptNum m4.c2 :: encodeScriptNum m4.c1 :: rest)) =
      some (encodeScriptNum m4.c1, encodeScriptNum m4.c0 :: pushP3EF3 air0 (mid ++ encodeScriptNum m4.c2 :: rest)) := by
    rw [show (140 : Nat) = (encodeScriptNum m4.c0 :: pushP3EF3 air0 mid).length + 1 from by simp only [pushP3EF3, List.length_cons, hmid]]
    exact p3_rem_app (encodeScriptNum m4.c0 :: pushP3EF3 air0 mid) _ 1 _ _ rfl
  have hrm140c : removeAt 140 (encodeScriptNum m4.c1 :: encodeScriptNum m4.c0 :: pushP3EF3 air0 (mid ++ encodeScriptNum m4.c2 :: rest)) =
      some (encodeScriptNum m4.c2, encodeScriptNum m4.c1 :: encodeScriptNum m4.c0 :: pushP3EF3 air0 (mid ++ rest)) := by
    rw [show (140 : Nat) = (encodeScriptNum m4.c1 :: encodeScriptNum m4.c0 :: pushP3EF3 air0 mid).length + 0 from by simp only [pushP3EF3, List.length_cons, hmid]]
    exact p3_rem_app (encodeScriptNum m4.c1 :: encodeScriptNum m4.c0 :: pushP3EF3 air0 mid) _ 0 _ _ rfl
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 63) + 0))))))) = 71)
  apply rt_push (.direct 2) (ByteArray.mk #[0x8c, 0x00]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 20 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_140]
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 21 (by decide)) (fitsNum_small 140 (by decide)) (item := encodeScriptNum m4.c0) (r' := pushP3EF3 air0 (mid ++ encodeScriptNum m4.c2 :: encodeScriptNum m4.c1 :: rest)) hrm140a
  apply rt_push (.direct 2) (ByteArray.mk #[0x8c, 0x00]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 22 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_140]
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 23 (by decide)) (fitsNum_small 140 (by decide)) (item := encodeScriptNum m4.c1) (r' := encodeScriptNum m4.c0 :: pushP3EF3 air0 (mid ++ encodeScriptNum m4.c2 :: rest)) hrm140b
  apply rt_push (.direct 2) (ByteArray.mk #[0x8c, 0x00]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 24 (by decide)) (by decide) (by decide)
  rw [p3r0_enc_140]
  apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 25 (by decide)) (fitsNum_small 140 (by decide)) (item := encodeScriptNum m4.c2) (r' := encodeScriptNum m4.c1 :: encodeScriptNum m4.c0 :: pushP3EF3 air0 (mid ++ rest)) hrm140c
  apply rt_smallInt 1 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 26 (by decide))
  rw [p3r0_enc_1]
  apply rt_invoke cert_p3_fn12 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 27 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
    ⟨hcfg, rfl, rfl, rfl, air0, m4, _, hair0, hm4, rfl, rfl⟩
  exact runsTo_refl _

private theorem p3_fn0_seg6c (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (prod alpha : P3EF3) (mid : List ByteArray) (e0 e1 e2 aux24 codeBlob : ByteArray)
    (hmid : mid.length = 135) (hprod : prod.canonical)
    (he0 : padScriptNum (encodeScriptNum prod.c0) 9 = some e0 ∧ e0.size = 9)
    (he1 : padScriptNum (encodeScriptNum prod.c1) 9 = some e1 ∧ e1.size = 9)
    (he2 : padScriptNum (encodeScriptNum prod.c2) 9 = some e2 ∧ e2.size = 9)
    (hauxEq : p3Encode24 prod = aux24) :
    RunsTo 592
      { ops := p3FnOps_0, ip := 309, codeSep := cs,
        stack := pushP3EF3 prod (mid ++ pushP3EF3 alpha [aux24, codeBlob]),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_0, ip := 326, codeSep := cs,
        stack := [encodeScriptNum 1],
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have ⟨hf0, hf1, hf2⟩ := p3r0_ef3_fits hprod
  have h1 : RunsTo 31
      { ops := p3FnOps_0, ip := 309, codeSep := cs,
        stack := pushP3EF3 prod (mid ++ pushP3EF3 alpha [aux24, codeBlob]),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_0, ip := 317, codeSep := cs,
        stack := aux24 :: (mid ++ pushP3EF3 alpha [aux24, codeBlob]),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 23) + 0))))))) = 31)
    apply rt_rot hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 28 (by decide))
    apply rt_rot hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 29 (by decide))
    apply rt_rot hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 30 (by decide))
    apply rt_rot hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 31 (by decide))
    apply rt_rot hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 32 (by decide))
    apply rt_rot hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 33 (by decide))
    apply rt_push (.direct 1) p3FnId_36 hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 34 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_p3_fn36 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 35 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_36) decode_p3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, prod, e0, e1, e2, _, hf0, hf1, hf2,
       he0.1, he0.2, he1.1, he1.2, he2.1, he2.2, rfl, rfl⟩
    rw [hauxEq]; exact runsTo_refl _
  have hrm139 : removeAt 139 (aux24 :: (mid ++ pushP3EF3 alpha [aux24, codeBlob])) =
      some (aux24, aux24 :: (mid ++ pushP3EF3 alpha [codeBlob])) := by
    rw [show (139 : Nat) = (aux24 :: mid).length + 3 from by simp only [List.length_cons, hmid]]
    exact p3_rem_app (aux24 :: mid) _ 3 _ _ rfl
  have hdrainLen : (mid ++ pushP3EF3 alpha [codeBlob]).length = 139 := by simp [pushP3EF3, hmid]
  have h2 : RunsTo 561
      { ops := p3FnOps_0, ip := 317, codeSep := cs,
        stack := aux24 :: (mid ++ pushP3EF3 alpha [aux24, codeBlob]),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_0, ip := 326, codeSep := cs,
        stack := [encodeScriptNum 1],
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (4 * 139 + (1 + 0))))) = 561)
    apply rt_push (.direct 2) (ByteArray.mk #[0x8b, 0x00]) hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 36 (by decide)) (by decide) (by decide)
    rw [p3r0_enc_139]
    apply rt_roll hcfg hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 37 (by decide)) (fitsNum_small 139 (by decide)) (item := aux24) (r' := aux24 :: (mid ++ pushP3EF3 alpha [codeBlob])) hrm139
    apply rt_eqVerify hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c14 38 (by decide)) rfl
    apply runsTo_trans (runsTo_begin
      { ops := p3FnOps_0, ip := 320, codeSep := cs,
        stack := mid ++ pushP3EF3 alpha [codeBlob],
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      rfl hact (p3_fn0_lt 320 (by decide)) (p3r0_get_eq rfl _ _ _ (p3Fn0_op_c14 39 (by decide))))
    apply runsTo_trans (by
      have h := p3_fn0_drain_loop tx idx cfg hcfg fn alt cs ctrl hact (mid ++ pushP3EF3 alpha [codeBlob]) (by omega) (by omega)
      rw [hdrainLen] at h; exact h)
    apply rt_smallInt 1 hact (p3_fn0_lt _ (by decide)) (p3Fn0_op_c15 4 (by decide))
    exact runsTo_refl _
  exact rt_cast_cost (by omega : 31 + 561 = 592) (runsTo_trans h1 h2)

/-! ## Master Specification & Certification of `fn[0]` (`ROLE_CODE`, Input 1) -/

/-- Exact validity predicate & step cost for `fn[0]` (`ROLE_CODE`, Input 1):
    reads 9,803B HEAD from `tx.inputs[0]`, executes the Fiat-Shamir + 2× PoW-28 transcript,
    computes the 16-element Lagrange basis from `zeta`, folds the 720B Kronecker round-constant
    table, unpacks 11 EF3 round constants and 51+51 openings from `f2`, runs the 16 concrete
    AIR constraint DAG chunks, multiplies `air0 * M4`, and verifies `encode24(air0 * M4) = aux24`. -/
def P3RoleCodeValid (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (alt : List ByteArray) (aux24 codeBlob : ByteArray) (cost : Nat) : Prop :=
  ∃ (inp0 : TxInput) (h : ByteArray),
    tx.inputs[0]? = some inp0 ∧
    inp0.unlockingBytecode = p3HeadPrefix ++ h ∧
    h.size = 9803 ∧
    aux24.size = 24 ∧
    let s1 := h.extract 3072 h.size
    let s2 := s1.extract 3072 s1.size
    let s3 := s2.extract 2256 s2.size
    let s4 := s3.extract 1024 s3.size
    let s5 := s4.extract 291 s4.size
    let s6 := s5.extract 32 s5.size
    let s7 := s6.extract 32 s6.size
    let s8 := s7.extract 8 s7.size
    let f0 := h.extract 0 3072
    let f1 := s1.extract 0 3072
    let f2 := s2.extract 0 2256
    let f3 := s3.extract 0 1024
    let f5 := s5.extract 0 32
    let f6 := s6.extract 0 32
    let f7 := s7.extract 0 8
    let f8 := s8.extract 0 8
    let f9 := s8.extract 8 s8.size
    p3TranscriptValid f0 f2 f7 f3 f8 f1 f9 f5 f6 ∧
    let tr := p3TranscriptEval f0 f2 f7 f3 f8 f1 f9 f5 f6 (p3TrUnpackU64Push f5 4 [f2, aux24, codeBlob])
    let p1 := P3EF3.pow2k tr.zeta 5
    let m4 := p3Fn0M4 tr.zeta
    let l16 := p3Fn0Basis16 tr.zeta
    ∃ (b1e b2e ge : Int) (ce air0 : P3EF3) (b0 b1 b2 e0 e1 e2 : ByteArray)
      (nips mid : List ByteArray) (kronCost chainCost : Nat),
      P3Fn9LoopRun 16 p3Fn0KronBits1 p3Fn0KronBits2 p3Fn0KronG0 ⟨0, 0, 0⟩ p3Fn0_p5 p1 l16
        b1e b2e ge ce ByteArray.empty kronCost ∧
      FitsNum ce.c0 ∧ FitsNum ce.c1 ∧ FitsNum ce.c2 ∧
      padScriptNum (encodeScriptNum ce.c0) 187 = some b0 ∧ b0.size = 187 ∧
      padScriptNum (encodeScriptNum ce.c1) 187 = some b1 ∧ b1.size = 187 ∧
      padScriptNum (encodeScriptNum ce.c2) 187 = some b2 ∧ b2.size = 187 ∧
      p3Unpack17x3Nonneg 11 b0 b1 b2 ∧
      (let rc := p3Unpack17x3Push b0 b1 b2 11 []
       let op1 := p3UnpackU64Push ((f2.extract 144 f2.size).extract 0 408) 51 []
       let op2 := p3UnpackU64Push ((f2.extract 624 f2.size).extract 0 408) 51 []
       P3DagChainRun tx idx cfg fn alt p3Fn0DagChunks
         (op2 ++ op1 ++ rc ++ pushP3EF3 m4 (pushP3EF3 tr.alpha [aux24, codeBlob]))
         (pushP3EF3 air0 (nips ++ mid ++ pushP3EF3 m4 (pushP3EF3 tr.alpha [aux24, codeBlob])))
         chainCost) ∧
      nips.length = 129 ∧ mid.length = 135 ∧ air0.canonical ∧
      padScriptNum (encodeScriptNum (P3EF3.mul air0 m4).c0) 9 = some e0 ∧ e0.size = 9 ∧
      padScriptNum (encodeScriptNum (P3EF3.mul air0 m4).c1) 9 = some e1 ∧ e1.size = 9 ∧
      padScriptNum (encodeScriptNum (P3EF3.mul air0 m4).c2) 9 = some e2 ∧ e2.size = 9 ∧
      p3Encode24 (P3EF3.mul air0 m4) = aux24 ∧
      cost = 8681 + kronCost + chainCost

private theorem p3r0_wordBE_nonneg (bs : ByteArray) : 0 ≤ p3WordBE bs := by
  unfold p3WordBE; exact Int.ofNat_zero_le _

private theorem p3r0_fsWord_nonneg (dig buf : ByteArray) : 0 ≤ (p3FsWord dig buf).2.2 := by
  unfold p3FsWord
  by_cases h : (buf.size == 0) = true
  · simp only [h, ↓reduceIte]; exact p3r0_wordBE_nonneg _
  · simp only [h, ↓reduceIte]; exact p3r0_wordBE_nonneg _

private theorem p3r0_tr_qStack (f0 f2 f7 f3 f8 f1 f9 f5 f6 : ByteArray) (baseAcc : List ByteArray) :
    let tr := p3TranscriptEval f0 f2 f7 f3 f8 f1 f9 f5 f6 baseAcc
    ∃ qs : List ByteArray, qs.length = 17 ∧
      tr.qStack = qs ++ pushP3EF3 tr.beta1 (pushP3EF3 tr.beta0 (pushP3EF3 tr.zeta (pushP3EF3 tr.alpha baseAcc))) := by
  have hsq : ∀ (n : Nat) (dig buf : ByteArray) (acc : List ByteArray),
      ∃ qs : List ByteArray, qs.length = n ∧ (p3SqueezeQueries n dig buf acc).2.2 = qs ++ acc := by
    intro n
    induction n with
    | zero => intro dig buf acc; exact ⟨[], rfl, rfl⟩
    | succ k ih =>
      intro dig buf acc
      unfold p3SqueezeQueries
      rcases ih _ _ (_ :: acc) with ⟨qs', hlen, heq⟩
      refine ⟨qs' ++ [_], by simp [hlen], by simpa [List.append_assoc] using heq⟩
  unfold p3TranscriptEval pushP3EF3
  dsimp only
  exact hsq 17 _ _ _

private theorem p3r0_tr_zeta_canon (f0 f2 f7 f3 f8 f1 f9 f5 f6 : ByteArray) (baseAcc : List ByteArray)
    (hvalid : p3TranscriptValid f0 f2 f7 f3 f8 f1 f9 f5 f6) :
    (p3TranscriptEval f0 f2 f7 f3 f8 f1 f9 f5 f6 baseAcc).zeta.canonical := by
  have hsqEF3 : ∀ dig buf, p3SqueezeEF3Valid dig buf →
      (⟨(p3SqueezeEF3 dig buf).2.2.1, (p3SqueezeEF3 dig buf).2.2.2.1, (p3SqueezeEF3 dig buf).2.2.2.2⟩ : P3EF3).canonical := by
    intro dig buf hv
    unfold p3SqueezeEF3Valid p3FsFpValid at hv
    unfold p3SqueezeEF3
    dsimp only at hv ⊢
    have h1 := p3r0_fsWord_nonneg dig buf
    generalize p3FsWord dig buf = r1 at hv h1 ⊢
    have h2 := p3r0_fsWord_nonneg r1.1 r1.2.1
    generalize p3FsWord r1.1 r1.2.1 = r2 at hv h2 ⊢
    have h3 := p3r0_fsWord_nonneg r2.1 r2.2.1
    exact ⟨⟨h1, hv.1⟩, ⟨h2, hv.2.1⟩, ⟨h3, hv.2.2⟩⟩
  have hzeq :
      let h1 := Sha256.sha256 ((((p3Fn3Dom1 ++ f0.extract 0 1024) ++ p3Fn3VkDigest) ++ f5) ++ f6)
      let e1 := p3SqueezeEF3 h1 h1
      let h2 := Sha256.sha256 (e1.1 ++ f0.extract 1024 f0.size)
      let e2 := p3SqueezeEF3 h2 h2
      (p3TranscriptEval f0 f2 f7 f3 f8 f1 f9 f5 f6 baseAcc).zeta = ⟨e2.2.2.1, e2.2.2.2.1, e2.2.2.2.2⟩ := rfl
  rw [hzeq]
  exact hsqEF3 _ _ hvalid.2.2.2.1

private theorem p3r0_tr_shape (f0 f2 f7 f3 f8 f1 f9 f5 f6 : ByteArray)
    (aux24 codeBlob : ByteArray)
    (hvalid : p3TranscriptValid f0 f2 f7 f3 f8 f1 f9 f5 f6) :
    let tr := p3TranscriptEval f0 f2 f7 f3 f8 f1 f9 f5 f6 (p3TrUnpackU64Push f5 4 [f2, aux24, codeBlob])
    tr.zeta.canonical ∧
    ∃ (qs : List ByteArray) (u3 u2 u1 u0 : ByteArray),
      qs.length = 17 ∧
      tr.qStack = qs ++ pushP3EF3 tr.beta1 (pushP3EF3 tr.beta0 (pushP3EF3 tr.zeta (pushP3EF3 tr.alpha
        [u3, u2, u1, u0, f2, aux24, codeBlob]))) := by
  refine ⟨p3r0_tr_zeta_canon f0 f2 f7 f3 f8 f1 f9 f5 f6 _ hvalid, ?_⟩
  have hunp : ∃ u3 u2 u1 u0, p3TrUnpackU64Push f5 4 [f2, aux24, codeBlob] = [u3, u2, u1, u0, f2, aux24, codeBlob] :=
    ⟨_, _, _, _, rfl⟩
  rcases hunp with ⟨u3, u2, u1, u0, hunpEq⟩
  have htrq := p3r0_tr_qStack f0 f2 f7 f3 f8 f1 f9 f5 f6 (p3TrUnpackU64Push f5 4 [f2, aux24, codeBlob])
  dsimp only at htrq
  rcases htrq with ⟨qs, hqsLen, hqsEq⟩
  refine ⟨qs, u3, u2, u1, u0, hqsLen, ?_⟩
  rw [← hunpEq]
  exact hqsEq

/-- **Certified `fn[0]` (`id=0x03e9 = 1001`, `ROLE_CODE`, Input 1, 326 ops, 3 loops, 0 ifs):**
    end-to-end pure-kernel Hoare certification of the entire Input 1 AIR-evaluation role. -/
theorem cert_p3_fn0 :
    FnSpec p3FnOps_0 (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (aux24 codeBlob : ByteArray),
        sin = [aux24, codeBlob] ∧
        P3RoleCodeValid tx idx cfg fn alt aux24 codeBlob cost ∧
        sout = [encodeScriptNum 1]) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, aux24, codeBlob, rfl, hvalid, rfl⟩
  rcases hvalid with ⟨inp0, h, hinp0, hunlock, hhSz, hauxSz, htrValid,
    b1e, b2e, ge, ce, air0, b0, b1, b2, e0, e1, e2, nips, mid, kronCost, chainCost,
    hkron, hfc0, hfc1, hfc2, hp0a, hp0b, hp1a, hp1b, hp2a, hp2b, hnn,
    hchain, hnips, hmid, hair0, he0a, he0b, he1a, he1b, he2a, he2b, hauxEq, rfl⟩
  let s1 := h.extract 3072 h.size
  let s2 := s1.extract 3072 s1.size
  let s3 := s2.extract 2256 s2.size
  let s4 := s3.extract 1024 s3.size
  let s5 := s4.extract 291 s4.size
  let s6 := s5.extract 32 s5.size
  let s7 := s6.extract 32 s6.size
  let s8 := s7.extract 8 s7.size
  have hs1 : s1.size = 6731 := by rw [ba_size_extract h 3072 h.size (by omega)]; omega
  have hs2 : s2.size = 3659 := by rw [ba_size_extract s1 3072 s1.size (by omega)]; omega
  have hs3 : s3.size = 1403 := by rw [ba_size_extract s2 2256 s2.size (by omega)]; omega
  have hs4 : s4.size = 379 := by rw [ba_size_extract s3 1024 s3.size (by omega)]; omega
  have hs5 : s5.size = 88 := by rw [ba_size_extract s4 291 s4.size (by omega)]; omega
  have hf2Sz : (s2.extract 0 2256).size = 2256 := by rw [ba_size_extract s2 0 2256 (by decide)]; omega
  have hf5Sz : (s5.extract 0 32).size = 32 := by rw [ba_size_extract s5 0 32 (by decide)]; omega
  let tr := p3TranscriptEval (h.extract 0 3072) (s2.extract 0 2256) (s7.extract 0 8)
    (s3.extract 0 1024) (s8.extract 0 8) (s1.extract 0 3072) (s8.extract 8 s8.size)
    (s5.extract 0 32) (s6.extract 0 32)
    (p3TrUnpackU64Push (s5.extract 0 32) 4 [s2.extract 0 2256, aux24, codeBlob])
  have hshape := p3r0_tr_shape (h.extract 0 3072) (s2.extract 0 2256) (s7.extract 0 8)
    (s3.extract 0 1024) (s8.extract 0 8) (s1.extract 0 3072) (s8.extract 8 s8.size)
    (s5.extract 0 32) (s6.extract 0 32) aux24 codeBlob htrValid
  rcases hshape with ⟨hzeta, qs, u3, u2, u1, u0, hqsLen, hqStack⟩
  let p1 := P3EF3.pow2k tr.zeta 5
  let m4 := p3Fn0M4 tr.zeta
  let sq5 := P3EF3.sq p1
  let sq6 := P3EF3.sq sq5
  let sq7 := P3EF3.sq sq6
  let sq8 := P3EF3.sq sq7
  let sc9 := P3EF3.scale sq8 p3Inv32
  let b0v : P3EF3 := ⟨fpAdd p3Inv32 sc9.c0, sc9.c1, sc9.c2⟩
  let b1v : P3EF3 := ⟨fpSub p3Inv32 sc9.c0, (P - sc9.c1) % P, (P - sc9.c2) % P⟩
  have hp1c : p1.canonical := p3r0_ef3_pow2k_canon hzeta 5
  have hsq5c : sq5.canonical := p3r0_ef3_sq_canon
  have hsq6c : sq6.canonical := p3r0_ef3_sq_canon
  have hsq7c : sq7.canonical := p3r0_ef3_sq_canon
  have hsc9c : sc9.canonical := p3r0_ef3_scale_canon
  have hb0c : b0v.canonical := ⟨p3r0_fpAdd_canon, hsc9c.2.1, hsc9c.2.2⟩
  have hb1c : b1v.canonical :=
    ⟨p3r0_fpSub_canon,
     ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide), Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩,
     ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide), Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩⟩
  have hm4c : m4.canonical := p3r0_ef3_mul_canon
  have h0 := p3_fn0_seg0 tx idx cfg hcfg fnOut htbl altOut cs ctrl hact inp0 h aux24 codeBlob hinp0 hunlock hhSz hauxSz htrValid
  dsimp only at h0
  change RunsTo _ _ { ops := p3FnOps_0, ip := 26, codeSep := cs, stack := tr.qDig :: tr.qStack, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } at h0
  rw [hqStack] at h0
  have h1 := p3_fn0_seg1 tx idx cfg hcfg fnOut htbl altOut cs ctrl hact tr.qDig qs tr.beta1 tr.beta0 tr.zeta tr.alpha u3 u2 u1 u0 (s2.extract 0 2256) aux24 codeBlob hqsLen hzeta
  have h2 := p3_fn0_seg2 tx idx cfg hcfg fnOut htbl altOut cs ctrl hact p1 tr.zeta (pushP3EF3 tr.alpha [s2.extract 0 2256, aux24, codeBlob]) hp1c hzeta
  have h3 := p3_fn0_seg3 tx idx cfg hcfg fnOut htbl altOut cs ctrl hact b1v b0v sq7 sq6 sq5 p1 (pushP3EF3 m4 (pushP3EF3 p1 (pushP3EF3 tr.alpha [s2.extract 0 2256, aux24, codeBlob]))) hb1c hb0c hsq7c hsq6c hsq5c
  have hk := p3_fn0_kron_loop tx idx cfg hcfg fnOut htbl altOut cs ctrl hact 16
    p3Fn0KronBits1 p3Fn0KronBits2 p3Fn0KronG0 ⟨0, 0, 0⟩ p3Fn0_p5 p1 (p3Fn0Basis16 tr.zeta)
    b1e b2e ge ce ByteArray.empty kronCost (pushP3EF3 m4 (pushP3EF3 p1 (pushP3EF3 tr.alpha [s2.extract 0 2256, aux24, codeBlob]))) (by decide) (by decide) hkron
  have h4 := p3_fn0_seg4 tx idx cfg hcfg fnOut htbl altOut cs ctrl hact b1e b2e ge ce p1 m4 tr.alpha b0 b1 b2 (s2.extract 0 2256) aux24 codeBlob
    hfc0 hfc1 hfc2 ⟨hp0a, hp0b⟩ ⟨hp1a, hp1b⟩ ⟨hp2a, hp2b⟩ hnn hf2Sz
  have h5 := p3_fn0_seg5 tx idx cfg hcfg fnOut htbl altOut cs ctrl hact _ _ chainCost hchain
  have h6a := p3_fn0_seg6a tx idx cfg hcfg fnOut altOut cs ctrl hact air0 nips (mid ++ pushP3EF3 m4 (pushP3EF3 tr.alpha [aux24, codeBlob])) hnips
  rw [← List.append_assoc] at h6a
  have h6b := p3_fn0_seg6b tx idx cfg hcfg fnOut htbl altOut cs ctrl hact air0 m4 mid (pushP3EF3 tr.alpha [aux24, codeBlob]) hmid hair0 hm4c
  have h6c := p3_fn0_seg6c tx idx cfg hcfg fnOut htbl altOut cs ctrl hact (P3EF3.mul air0 m4) tr.alpha mid e0 e1 e2 aux24 codeBlob
    hmid p3r0_ef3_mul_canon ⟨he0a, he0b⟩ ⟨he1a, he1b⟩ ⟨he2a, he2b⟩ hauxEq
  apply rt_cast_cost (by omega : 1421 + (505 + (523 + (3499 + (kronCost + (1416 + (chainCost + (654 + (71 + 592)))))))) = 8681 + kronCost + chainCost)
  rw [p3FnOps_0_size]
  exact runsTo_trans h0 (runsTo_trans h1 (runsTo_trans h2 (runsTo_trans h3 (runsTo_trans hk (runsTo_trans h4 (runsTo_trans h5 (runsTo_trans h6a (runsTo_trans h6b h6c))))))))

end CashVM.Plonky3D28Cert
