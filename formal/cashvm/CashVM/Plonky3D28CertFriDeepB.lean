import CashVM.Plonky3D28CertFriDeepA

/-!
# CashVM.Plonky3D28CertFriDeepB

Module E (Part B): **5 / 102** core FRI / DEEP / algebraic inversion functions of `d28-p2-1tx-cap5`:
- `fn[22]` (`0x2d`, 44 ops, 137 steps) — FRI/DEEP quotient evaluation `(u - a) * (c + v0 * b + w)`
- `fn[17]` (`0x4d`, 49 ops, 148 steps) — barycentric denominator prefix step `acc' = acc * (g * z - 1)`
- `fn[8]`  (`0x45`, 65 ops, 1244 steps) — 16-ary packed-26 FRI butterfly fold (4-iter loop + final `fn[19]`)
- `fn[10]` (`0x0d`, 102 ops, 168 steps) — 16-entry bit-reversed Goldilocks power table `[x^0..x^15]`
- `fn[5]`  (`0x2c`, 121 ops, 433 steps) — Cayley-Hamilton characteristic polynomial, norm & adjugate in `EF3`

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

namespace CashVM.Plonky3D28Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.Plonky3D28Bytes CashVM.Plonky3D28Spec CashVM.Plonky3D28Decode

/-! ## Local Constants & Helpers -/

/-- Step multiplier used in `fn[17]` (`0x00fffffffeff000001 = 18446744069397807105`). -/
def p3Fn17Step : Int := 18446744069397807105

private theorem p3b_enc_1 : encodeScriptNum (Int.ofNat 1) = p3FnId_12 :=
  encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3b_enc_3 : encodeScriptNum (Int.ofNat 3) = p3FnId_41 :=
  encodeScriptNum_of_pos_bytes 3 [0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3b_enc_5 : encodeScriptNum (Int.ofNat 5) = p3FnId_100 :=
  encodeScriptNum_of_pos_bytes 5 [0x05] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3b_enc_9 : encodeScriptNum (Int.ofNat 9) = p3FnId_101 :=
  encodeScriptNum_of_pos_bytes 9 [0x09] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3b_enc_14 : encodeScriptNum (Int.ofNat 14) = p3FnId_77 :=
  encodeScriptNum_of_pos_bytes 14 [0x0e] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3b_enc_15 : encodeScriptNum (Int.ofNat 15) = p3FnId_98 :=
  encodeScriptNum_of_pos_bytes 15 [0x0f] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3b_enc_17 : ByteArray.mk #[0x11] = encodeScriptNum (Int.ofNat 17) :=
  (encodeScriptNum_of_pos_bytes 17 [0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3b_enc_18 : ByteArray.mk #[0x12] = encodeScriptNum (Int.ofNat 18) :=
  (encodeScriptNum_of_pos_bytes 18 [0x12] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3b_enc_19 : ByteArray.mk #[0x13] = encodeScriptNum (Int.ofNat 19) :=
  (encodeScriptNum_of_pos_bytes 19 [0x13] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3b_enc_fn17Step :
    ByteArray.mk #[0x01, 0x00, 0x00, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum p3Fn17Step :=
  (encodeScriptNum_of_pos_bytes 18446744069397807105 [0x01, 0x00, 0x00, 0xff, 0xfe, 0xff, 0xff, 0xff] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem p3b_canon_fits {x : Int} (h : FpCanon x) : FitsNum x :=
  fitsNum_of_nonneg_lt h.1 h.2 (by unfold P pGoldilocks; decide)

private theorem p3b_fpMul_canon {a b : Int} : FpCanon (fpMul a b) :=
  ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide),
   Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩

private theorem p3b_fpAdd_canon {a b : Int} : FpCanon (fpAdd a b) :=
  ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide),
   Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩

private theorem p3b_fpSub_canon {a b : Int} : FpCanon (fpSub a b) :=
  ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide),
   Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩

private theorem p3b_mul_canon_fits {a b : Int} (ha : FpCanon a) (hb : FpCanon b) :
    FitsNum (a * b) ∧ 0 ≤ a * b := by
  rcases ha with ⟨ha0, haLt⟩; rcases hb with ⟨hb0, hbLt⟩
  have hnn : 0 ≤ a * b := Int.mul_nonneg ha0 hb0
  have hPpos : (0 : Int) < P := by unfold P pGoldilocks; decide
  have h1 : a * b ≤ a * P := Int.mul_le_mul_of_nonneg_left (by omega) ha0
  have h2 : a * P < P * P := Int.mul_lt_mul_of_pos_right haLt hPpos
  have hPP : P * P < (256 ^ 16 : Int) := by unfold P pGoldilocks; decide
  exact ⟨fitsNum_of_nonneg_lt hnn (show a * b < (256 ^ 16 : Int) by omega) (by decide), hnn⟩

private theorem p3b_add_canon_fits {a b : Int} (ha : FpCanon a) (hb : FpCanon b) :
    FitsNum (a + b) ∧ 0 ≤ a + b := by
  rcases ha with ⟨ha0, haLt⟩; rcases hb with ⟨hb0, hbLt⟩
  have h2P : 2 * P < (256 ^ 10 : Int) := by unfold P pGoldilocks; decide
  exact ⟨fitsNum_of_nonneg_lt (by omega) (show a + b < (256 ^ 10 : Int) by omega) (by decide), by omega⟩

private theorem p3b_add3_canon_fits {a b c : Int} (ha : FpCanon a) (hb : FpCanon b) (hc : FpCanon c) :
    FitsNum (b + c) ∧ FitsNum (b + c + a) ∧ 0 ≤ b + c + a := by
  rcases ha with ⟨ha0, haLt⟩; rcases hb with ⟨hb0, hbLt⟩; rcases hc with ⟨hc0, hcLt⟩
  have h3P : 3 * P < (256 ^ 10 : Int) := by unfold P pGoldilocks; decide
  exact ⟨fitsNum_of_nonneg_lt (by omega) (show b + c < (256 ^ 10 : Int) by omega) (by decide),
         fitsNum_of_nonneg_lt (by omega) (show b + c + a < (256 ^ 10 : Int) by omega) (by decide),
         by omega⟩

private theorem p3b_sub_canon_fits {a b : Int} (ha : FpCanon a) (hb : FpCanon b) :
    FitsNum (a - b) ∧ FitsNum (a - b + P) ∧ 0 ≤ a - b + P := by
  rcases ha with ⟨ha0, haLt⟩; rcases hb with ⟨hb0, hbLt⟩
  have hP : P < (256 ^ 9 : Int) := by unfold P pGoldilocks; decide
  have habs : (a - b).natAbs < 256 ^ 100 := by
    have hlt1 : a - b < (256 ^ 9 : Int) := by omega
    have hlt2 : -(256 ^ 9 : Int) < a - b := by omega
    have h9 : (256 ^ 9 : Nat) < 256 ^ 100 := by
      have : 256 ^ 9 ≤ 256 ^ 99 := Nat.pow_le_pow_right (by decide) (by decide)
      have : 256 ^ 99 < 256 ^ 100 := Nat.pow_lt_pow_right (by decide) (by decide)
      omega
    omega
  have h2P : 2 * P < (256 ^ 10 : Int) := by unfold P pGoldilocks; decide
  exact ⟨fitsNum_of_lt_256_pow_100 (a - b) habs,
         fitsNum_of_nonneg_lt (by omega) (show a - b + P < (256 ^ 10 : Int) by omega) (by decide),
         by omega⟩

private theorem p3b_sub2P_canon_fits {a b : Int} (ha : FpCanon a) (hb : FpCanon b) :
    FitsNum (a - b) ∧ FitsNum (a - b + 2 * P) ∧ 0 ≤ a - b + 2 * P := by
  have h1 := p3b_sub_canon_fits ha hb
  rcases ha with ⟨ha0, haLt⟩; rcases hb with ⟨hb0, hbLt⟩
  have h3P : 3 * P < (256 ^ 10 : Int) := by unfold P pGoldilocks; decide
  exact ⟨h1.1, fitsNum_of_nonneg_lt (by omega) (show a - b + 2 * P < (256 ^ 10 : Int) by omega) (by decide), by omega⟩

private theorem p3b_ef3_sq_canon {a : P3EF3} : (P3EF3.sq a).canonical := by
  unfold P3EF3.sq P3EF3.mul P3EF3.canonical FpCanon
  have hP : (0 : Int) < P := by unfold P pGoldilocks; decide
  exact ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩,
         ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩,
         ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩⟩

private theorem p3b_ef3_scale_canon {a : P3EF3} {s : Int} : (P3EF3.scale a s).canonical :=
  ⟨p3b_fpMul_canon, p3b_fpMul_canon, p3b_fpMul_canon⟩

private theorem p3b_ef3_mulX_canon {a : P3EF3} (_ : a.canonical) : (P3EF3.mulX a).canonical :=
  p3ef3_mulX_canon a

private theorem p3b_ef3_sub_canon {a b : P3EF3} : (P3EF3.sub a b).canonical := by
  unfold P3EF3.sub P3EF3.canonical FpCanon
  have hP : (0 : Int) < P := by unfold P pGoldilocks; decide
  exact ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩,
         ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩,
         ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩⟩

private theorem p3b_fn17Step_canon : FpCanon p3Fn17Step :=
  ⟨by unfold p3Fn17Step; decide, by unfold p3Fn17Step P pGoldilocks; decide⟩

private theorem p3b_one_canon : FpCanon (1 : Int) :=
  ⟨by decide, by unfold P pGoldilocks; decide⟩

private theorem p3_fn8_lt (k : Nat) (h : k < 65) : k < p3FnOps_8.size := by rw [p3FnOps_8_size]; exact h
private theorem p3_fn10_lt (k : Nat) (h : k < 102) : k < p3FnOps_10.size := by rw [p3FnOps_10_size]; exact h
private theorem p3_fn5_lt (k : Nat) (h : k < 121) : k < p3FnOps_5.size := by rw [p3FnOps_5_size]; exact h

private theorem p3_get_eq {ops : Array Opcode} {i j : Nat} (heq : i = j)
    (hi : i < ops.size) (hj : j < ops.size) (op : Opcode) (h : ops[j]'hj = op) : ops[i]'hi = op := by
  subst heq; exact h

/-! ## `fn[22]` (`0x2d`, 44 ops, cost 137): FRI/DEEP Quotient Evaluation -/

/-- Exact result of `fn[22]` (`0x2d`): `(u - a) * (c + v0 * b + w)`. -/
def p3Fn22Val (c b a u : P3EF3) (w v0 : Int) : P3EF3 :=
  P3EF3.mul
    ⟨fpSub u.c0 a.c0, fpSub u.c1 a.c1, fpSub u.c2 a.c2⟩
    ⟨fpAdd (w + b.c0 * v0) c.c0, fpAdd (b.c1 * v0) c.c1, fpAdd (b.c2 * v0) c.c2⟩

/-- **Certified `fn[22]` (`id=0x2d`, 137 steps):** evaluates `(u - a) * (c + v0 * b + w)` in `EF3`. -/
theorem cert_p3_fn22 :
    FnSpec p3FnOps_22 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 137 ∧
      ∃ (c b a u : P3EF3) (w v0 : Int) (r : List ByteArray),
        c.canonical ∧ b.canonical ∧ a.canonical ∧ u.canonical ∧ FpCanon w ∧ FpCanon v0 ∧
        sin = pushP3EF3 c (pushP3EF3 b (pushP3EF3 a (pushP3EF3 u (encodeScriptNum w :: encodeScriptNum v0 :: r)))) ∧
        sout = pushP3EF3 (p3Fn22Val c b a u w v0) r) := by
  intro tx i cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, c, b, a, u, w, v0, r, hc, hb, ha, hu, hw, hv0, rfl, rfl⟩
  have hsu0 := p3b_sub_canon_fits hu.1 ha.1
  have hsu1 := p3b_sub_canon_fits hu.2.1 ha.2.1
  have hsu2 := p3b_sub_canon_fits hu.2.2 ha.2.2
  have hmb0 := p3b_mul_canon_fits hb.1 hv0
  have hmb1 := p3b_mul_canon_fits hb.2.1 hv0
  have hmb2 := p3b_mul_canon_fits hb.2.2 hv0
  have hPP : P * P + 2 * P < (256 ^ 17 : Int) := by unfold P pGoldilocks; decide
  have hPpos : (0 : Int) < P := by unfold P pGoldilocks; decide
  have hmb0Lt : b.c0 * v0 < P * P :=
    Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (by have := hv0.2; omega) hb.1.1)
      (Int.mul_lt_mul_of_pos_right hb.1.2 hPpos)
  have hmb1Lt : b.c1 * v0 < P * P :=
    Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (by have := hv0.2; omega) hb.2.1.1)
      (Int.mul_lt_mul_of_pos_right hb.2.1.2 hPpos)
  have hmb2Lt : b.c2 * v0 < P * P :=
    Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (by have := hv0.2; omega) hb.2.2.1)
      (Int.mul_lt_mul_of_pos_right hb.2.2.2 hPpos)
  have hwb0 : FitsNum (w + b.c0 * v0) :=
    fitsNum_of_nonneg_lt (by have := hw.1; omega) (show w + b.c0 * v0 < (256 ^ 17 : Int) by have := hw.2; omega) (by decide)
  have hwb0c0 : FitsNum (w + b.c0 * v0 + c.c0) :=
    fitsNum_of_nonneg_lt (by have := hw.1; have := hc.1.1; omega) (show w + b.c0 * v0 + c.c0 < (256 ^ 17 : Int) by have := hw.2; have := hc.1.2; omega) (by decide)
  have hmb1c1 : FitsNum (b.c1 * v0 + c.c1) :=
    fitsNum_of_nonneg_lt (by have := hc.2.1.1; omega) (show b.c1 * v0 + c.c1 < (256 ^ 17 : Int) by have := hc.2.1.2; omega) (by decide)
  have hmb2c2 : FitsNum (b.c2 * v0 + c.c2) :=
    fitsNum_of_nonneg_lt (by have := hc.2.2.1; omega) (show b.c2 * v0 + c.c2 < (256 ^ 17 : Int) by have := hc.2.2.2; omega) (by decide)
  have hLCan : (⟨fpSub u.c0 a.c0, fpSub u.c1 a.c1, fpSub u.c2 a.c2⟩ : P3EF3).canonical :=
    ⟨p3b_fpSub_canon, p3b_fpSub_canon, p3b_fpSub_canon⟩
  have hRCan : (⟨fpAdd (w + b.c0 * v0) c.c0, fpAdd (b.c1 * v0) c.c1, fpAdd (b.c2 * v0) c.c2⟩ : P3EF3).canonical :=
    ⟨p3b_fpAdd_canon, p3b_fpAdd_canon, p3b_fpAdd_canon⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + 5 + (1 + (1 + (1 + (1 + (1 + (1 + 5 + (1 + (1 + (1 + (1 + (1 + (1 + 5 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 5 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 5 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 5 + (1 + (1 + 63 + 0))))))))))))))))))))))))))))))))))))))))))) = 137)
  apply rt_smallInt 11 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 11 (by decide)) (item := encodeScriptNum u.c0) rfl
  apply rt_smallInt 9 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 9 (by decide)) (item := encodeScriptNum a.c0) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [p3b_enc_3]
  apply rt_invoke cert_p3_fn41 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_41) decode_p3FnBody_41
    ⟨hcfg, rfl, rfl, rfl, u.c0, a.c0,
      pushP3EF3 c (pushP3EF3 b (encodeScriptNum a.c2 :: encodeScriptNum a.c1 ::
        encodeScriptNum u.c2 :: encodeScriptNum u.c1 :: encodeScriptNum w :: encodeScriptNum v0 :: r)),
      p3b_canon_fits hu.1, p3b_canon_fits ha.1, hsu0.1, hsu0.2.1, hsu0.2.2, rfl, rfl⟩
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) (item := encodeScriptNum u.c1) rfl
  apply rt_smallInt 9 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 9 (by decide)) (item := encodeScriptNum a.c1) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [p3b_enc_3]
  apply rt_invoke cert_p3_fn41 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_41) decode_p3FnBody_41
    ⟨hcfg, rfl, rfl, rfl, u.c1, a.c1,
      encodeScriptNum (fpSub u.c0 a.c0) :: pushP3EF3 c (pushP3EF3 b (encodeScriptNum a.c2 ::
        encodeScriptNum u.c2 :: encodeScriptNum w :: encodeScriptNum v0 :: r)),
      p3b_canon_fits hu.2.1, p3b_canon_fits ha.2.1, hsu1.1, hsu1.2.1, hsu1.2.2, rfl, rfl⟩
  apply rt_smallInt 9 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 9 (by decide)) (item := encodeScriptNum u.c2) rfl
  apply rt_smallInt 9 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 9 (by decide)) (item := encodeScriptNum a.c2) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [p3b_enc_3]
  apply rt_invoke cert_p3_fn41 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_41) decode_p3FnBody_41
    ⟨hcfg, rfl, rfl, rfl, u.c2, a.c2,
      encodeScriptNum (fpSub u.c1 a.c1) :: encodeScriptNum (fpSub u.c0 a.c0) ::
      pushP3EF3 c (pushP3EF3 b (encodeScriptNum w :: encodeScriptNum v0 :: r)),
      p3b_canon_fits hu.2.2, p3b_canon_fits ha.2.2, hsu2.1, hsu2.2.1, hsu2.2.2, rfl, rfl⟩
  apply rt_smallInt 9 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 9 (by decide)) (item := encodeScriptNum w) rfl
  apply rt_smallInt 9 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 9 (by decide)) (item := encodeScriptNum b.c0) rfl
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) (item := encodeScriptNum v0) rfl
  apply rt_mul hcfg hact (by decide) rfl (p3b_canon_fits hb.1) (p3b_canon_fits hv0) hmb0.1
  apply rt_add hcfg hact (by decide) rfl (p3b_canon_fits hw) hmb0.1 hwb0
  apply rt_push (.direct 1) p3FnId_62 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn62 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_62) decode_p3FnBody_62
    ⟨hcfg, rfl, rfl, rfl, w + b.c0 * v0, c.c0,
      encodeScriptNum (fpSub u.c2 a.c2), encodeScriptNum (fpSub u.c1 a.c1), encodeScriptNum (fpSub u.c0 a.c0),
      encodeScriptNum c.c2, encodeScriptNum c.c1,
      encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum v0 :: r,
      hwb0, p3b_canon_fits hc.1, hwb0c0, by have := hw.1; have := hc.1.1; omega, rfl, rfl⟩
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) (item := encodeScriptNum b.c1) rfl
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) (item := encodeScriptNum v0) rfl
  apply rt_mul hcfg hact (by decide) rfl (p3b_canon_fits hb.2.1) (p3b_canon_fits hv0) hmb1.1
  apply rt_push (.direct 1) p3FnId_62 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn62 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_62) decode_p3FnBody_62
    ⟨hcfg, rfl, rfl, rfl, b.c1 * v0, c.c1,
      encodeScriptNum (fpAdd (w + b.c0 * v0) c.c0), encodeScriptNum (fpSub u.c2 a.c2),
      encodeScriptNum (fpSub u.c1 a.c1), encodeScriptNum (fpSub u.c0 a.c0), encodeScriptNum c.c2,
      encodeScriptNum b.c2 :: encodeScriptNum v0 :: r,
      hmb1.1, p3b_canon_fits hc.2.1, hmb1c1, by have := hc.2.1.1; omega, rfl, rfl⟩
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum b.c2) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) (item := encodeScriptNum v0) rfl
  apply rt_mul hcfg hact (by decide) rfl (p3b_canon_fits hb.2.2) (p3b_canon_fits hv0) hmb2.1
  apply rt_push (.direct 1) p3FnId_62 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn62 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_62) decode_p3FnBody_62
    ⟨hcfg, rfl, rfl, rfl, b.c2 * v0, c.c2,
      encodeScriptNum (fpAdd (b.c1 * v0) c.c1), encodeScriptNum (fpAdd (w + b.c0 * v0) c.c0),
      encodeScriptNum (fpSub u.c2 a.c2), encodeScriptNum (fpSub u.c1 a.c1), encodeScriptNum (fpSub u.c0 a.c0),
      r, hmb2.1, p3b_canon_fits hc.2.2, hmb2c2, by have := hc.2.2.1; omega, rfl, rfl⟩
  apply rt_smallInt 1 hact (by decide) rfl
  rw [p3b_enc_1]
  apply rt_invoke cert_p3_fn12 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
    ⟨hcfg, rfl, rfl, rfl,
      ⟨fpSub u.c0 a.c0, fpSub u.c1 a.c1, fpSub u.c2 a.c2⟩,
      ⟨fpAdd (w + b.c0 * v0) c.c0, fpAdd (b.c1 * v0) c.c1, fpAdd (b.c2 * v0) c.c2⟩,
      r, hLCan, hRCan, rfl, rfl⟩
  exact runsTo_refl _

/-! ## `fn[17]` (`0x4d`, 49 ops, cost 148): Barycentric Denominator Prefix Step -/

/-- Updated `EF3` factor `(g * z - 1)` for `fn[17]`. -/
def p3Fn17Factor (z : P3EF3) (g : Int) : P3EF3 :=
  let gz := P3EF3.scale z g
  ⟨fpSub gz.c0 1, gz.c1, gz.c2⟩

/-- **Certified `fn[17]` (`id=0x4d`, 148 steps):** pushes `acc` onto `altStack`,
    computes `acc' = acc * (g * z - 1)`, updates `g' = fpMul g p3Fn17Step`, and decrements `cnt - 1`. -/
theorem cert_p3_fn17 :
    FnSpec p3FnOps_17 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ fnOut = fn ∧ cost = 148 ∧
      ∃ (cnt : Int) (z : P3EF3) (g : Int) (acc : P3EF3) (r : List ByteArray),
        FitsNum cnt ∧ FitsNum (cnt - 1) ∧ z.canonical ∧ FpCanon g ∧ acc.canonical ∧
        sin = encodeScriptNum cnt :: pushP3EF3 z (encodeScriptNum g :: pushP3EF3 acc r) ∧
        sout = encodeScriptNum (cnt - 1) :: pushP3EF3 z
                 (encodeScriptNum (fpMul g p3Fn17Step) :: pushP3EF3 (P3EF3.mul acc (p3Fn17Factor z g)) r) ∧
        altOut = encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: alt) := by
  intro tx i cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, cnt, z, g, acc, r, hcnt, hcnt1, hz, hg, hacc, rfl, rfl, rfl⟩
  have hgz0 := p3b_mul_canon_fits hz.1 hg
  have hgz1 := p3b_mul_canon_fits hz.2.1 hg
  have hgz2 := p3b_mul_canon_fits hz.2.2 hg
  have hgz := p3b_ef3_scale_canon (a := z) (s := g)
  have hsub1 := p3b_sub_canon_fits hgz.1 p3b_one_canon
  have hfacCan : (p3Fn17Factor z g).canonical := ⟨p3b_fpSub_canon, hgz.2.1, hgz.2.2⟩
  have hgStep := p3b_mul_canon_fits hg p3b_fn17Step_canon
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + (1 + (1 + 5 + (1 + (1 + 6 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 63 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))))))))))) = 148)
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) (item := encodeScriptNum acc.c0) rfl
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum acc.c1) rfl
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) (item := encodeScriptNum acc.c2) rfl
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum z.c0) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum z.c1) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum z.c2) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) (item := encodeScriptNum g) rfl
  apply rt_smallInt 9 hact (by decide) rfl
  rw [p3b_enc_9]
  apply rt_invoke cert_p3_fn101 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_101) decode_p3FnBody_101
    ⟨hcfg, htbl, rfl, rfl, rfl, z, g,
      encodeScriptNum cnt :: pushP3EF3 z (encodeScriptNum g :: pushP3EF3 acc r),
      p3b_canon_fits hz.1, p3b_canon_fits hz.2.1, p3b_canon_fits hz.2.2, p3b_canon_fits hg,
      hgz0.1, hgz1.1, hgz2.1, hgz0.2, hgz1.2, hgz2.2, rfl, rfl⟩
  apply rt_rot hact (by decide) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [p3b_enc_3]
  apply rt_invoke cert_p3_fn41 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_41) decode_p3FnBody_41
    ⟨hcfg, rfl, rfl, rfl, (P3EF3.scale z g).c0, 1,
      encodeScriptNum (P3EF3.scale z g).c2 :: encodeScriptNum (P3EF3.scale z g).c1 ::
      encodeScriptNum cnt :: pushP3EF3 z (encodeScriptNum g :: pushP3EF3 acc r),
      p3b_canon_fits hgz.1, fitsNum_small 1 (by decide), hsub1.1, hsub1.2.1, hsub1.2.2, rfl, rfl⟩
  apply rt_smallInt 15 hact (by decide) rfl
  rw [p3b_enc_15]
  apply rt_invoke cert_p3_fn98 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_98) decode_p3FnBody_98
    ⟨hcfg, rfl, rfl, rfl,
      encodeScriptNum (fpSub (P3EF3.scale z g).c0 1), encodeScriptNum (P3EF3.scale z g).c2,
      encodeScriptNum (P3EF3.scale z g).c1, encodeScriptNum cnt,
      encodeScriptNum z.c2, encodeScriptNum z.c1, encodeScriptNum z.c0, encodeScriptNum g,
      encodeScriptNum acc.c2, encodeScriptNum acc.c1, encodeScriptNum acc.c0, r, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum (fpSub (P3EF3.scale z g).c0 1)) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) (item := encodeScriptNum (P3EF3.scale z g).c1) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) (item := encodeScriptNum (P3EF3.scale z g).c2) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  rw [p3b_enc_1]
  apply rt_invoke cert_p3_fn12 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
    ⟨hcfg, rfl, rfl, rfl, acc, p3Fn17Factor z g,
      encodeScriptNum cnt :: pushP3EF3 z (encodeScriptNum g :: r), hacc, hfacCan, rfl, rfl⟩
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) (item := encodeScriptNum g) rfl
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3b_enc_fn17Step]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, g, p3Fn17Step,
      pushP3EF3 (P3EF3.mul acc (p3Fn17Factor z g)) (encodeScriptNum cnt :: pushP3EF3 z r),
      p3b_canon_fits hg, p3b_canon_fits p3b_fn17Step_canon, hgStep.1, hgStep.2, rfl, rfl⟩
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) (item := encodeScriptNum cnt) rfl
  apply rt_1sub hcfg hact (by decide) rfl hcnt hcnt1
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) (item := encodeScriptNum z.c0) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) (item := encodeScriptNum z.c1) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) (item := encodeScriptNum z.c2) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum (cnt - 1)) rfl
  exact runsTo_refl _

/-! ## `fn[8]` (`0x45`, 65 ops, cost 1244): 16-Ary Packed-26 FRI Butterfly Fold -/

/-- Packed 32-byte 4-twiddle table pushed at op 0 of `fn[8]`. -/
def p3Fn8TwiddleTbl : ByteArray :=
  ByteArray.mk #[0x01, 0xf0, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff,
                 0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00,
                 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00,
                 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- Valid 4-ary butterfly fold inputs (`fn[19]`) with explicit 26-byte limb triples `(a, b, c)`. -/
def P3Bf4Valid (y0 y1 y2 y3 r0_0 r0_1 r0_2 r1_0 r1_1 r1_2 w : Int)
    (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Nat) : Prop :=
  FitsNum w ∧ FitsNum (w * p3Omega4Inv) ∧ 0 ≤ w * p3Omega4Inv ∧
  FitsNum (w * w) ∧ 0 ≤ w * w ∧
  P3Bf2Valid y0 y1 w r0_0 r0_1 r0_2 a0 a1 a2 ∧
  P3Bf2Valid y2 y3 (fpMul w p3Omega4Inv) r0_0 r0_1 r0_2 b0 b1 b2 ∧
  let lo := p3Bf2Val y0 y1 w r0_0 r0_1 r0_2 a0 a1 a2
  let hi := p3Bf2Val y2 y3 (fpMul w p3Omega4Inv) r0_0 r0_1 r0_2 b0 b1 b2
  P3Bf2Valid lo hi (fpMul w w) r1_0 r1_1 r1_2 c0 c1 c2

/-- Result of 4-ary butterfly fold (`fn[19]`). -/
def p3Bf4Val (y0 y1 y2 y3 r0_0 r0_1 r0_2 r1_0 r1_1 r1_2 w : Int)
    (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Nat) : Int :=
  let lo := p3Bf2Val y0 y1 w r0_0 r0_1 r0_2 a0 a1 a2
  let hi := p3Bf2Val y2 y3 (fpMul w p3Omega4Inv) r0_0 r0_1 r0_2 b0 b1 b2
  p3Bf2Val lo hi (fpMul w w) r1_0 r1_1 r1_2 c0 c1 c2

private theorem p3_fn8_iter (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (tbl : ByteArray) (w : Int) (r3 r2 r1 r0 : P3EF3)
    (y0 y1 y2 y3 : Int) (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Nat) (tail : List ByteArray)
    (htbl8 : 8 ≤ tbl.size) (htblMax : tbl.size ≤ 32) (hw : FpCanon w)
    (hvalid : let tw := decodeScriptNum (tbl.extract 0 8 ++ ByteArray.mk #[0])
              P3Bf4Valid y0 y1 y2 y3 r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul tw w) a0 a1 a2 b0 b1 b2 c0 c1 c2)
    (htwCan : FpCanon (decodeScriptNum (tbl.extract 0 8 ++ ByteArray.mk #[0]))) :
    let tw := decodeScriptNum (tbl.extract 0 8 ++ ByteArray.mk #[0])
    let f := p3Bf4Val y0 y1 y2 y3 r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul tw w) a0 a1 a2 b0 b1 b2 c0 c1 c2
    RunsTo 247
      { ops := p3FnOps_8, ip := 2, codeSep := cs,
        stack := tbl :: encodeScriptNum w ::
          pushP3EF3 r3 (pushP3EF3 r2 (pushP3EF3 r1 (pushP3EF3 r0
            (encodeScriptNum y3 :: encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: tail)))),
        altStack := alt, controlStack := .loop 1 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_8, ip := 39, codeSep := cs,
        stack := encodeScriptNum (if (Int.ofNat (tbl.extract 8 tbl.size).data.size == 0) = true then 1 else 0) ::
          tbl.extract 8 tbl.size :: encodeScriptNum w ::
          pushP3EF3 r3 (pushP3EF3 r2 (pushP3EF3 r1 (pushP3EF3 r0 tail))),
        altStack := encodeScriptNum f :: alt, controlStack := .loop 1 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 1 false :: ctrl) = true := by simp [executionIsActive, hact]
  let tw := decodeScriptNum (tbl.extract 0 8 ++ ByteArray.mk #[0])
  let f := p3Bf4Val y0 y1 y2 y3 r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul tw w) a0 a1 a2 b0 b1 b2 c0 c1 c2
  have h8Sz : (tbl.extract 0 8).data.size = 8 := by
    change (tbl.extract 0 8).size = 8; rw [ba_size_extract _ _ _ (by decide)]; omega
  have hcatSz : (tbl.extract 0 8 ++ ByteArray.mk #[0]).data.size = 9 := by
    rw [ba_data_append, Array.size_append, h8Sz]; decide
  have htwMul := p3b_mul_canon_fits htwCan hw
  have hremSzLe : (tbl.extract 8 tbl.size).data.size ≤ 32 := by
    change (tbl.extract 8 tbl.size).size ≤ 32; rw [ba_size_extract _ _ _ (by omega)]; omega
  rcases hvalid with ⟨hw', hwOm, hnnOm, hww, hnnWw, hv1, hv2, hv3⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 207 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))) = 247)
  apply rt_smallInt 8 hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 2 (by decide))
  apply rt_split hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 3 (by decide)) (fitsNum_small 8 (by decide)) (by change 8 ≤ tbl.size; exact htbl8)
  apply rt_swap hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 4 (by decide))
  apply rt_push (.direct 1) _ hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 5 (by decide)) (by decide) (by decide)
  apply rt_cat hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 6 (by decide)) (by rw [ba_data_append, Array.size_append, h8Sz]; decide)
  apply rt_bin2num hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 7 (by decide)) (by omega) (p3b_canon_fits htwCan)
  apply rt_smallInt 2 hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 8 (by decide))
  apply rt_pick hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 9 (by decide)) (fitsNum_small 2 (by decide)) (item := encodeScriptNum w) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 10 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 11 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, tw, w,
      tbl.extract 8 tbl.size :: encodeScriptNum w ::
        pushP3EF3 r3 (pushP3EF3 r2 (pushP3EF3 r1 (pushP3EF3 r0
          (encodeScriptNum y3 :: encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: tail)))),
      p3b_canon_fits htwCan, p3b_canon_fits hw, htwMul.1, htwMul.2, rfl, rfl⟩
  apply rt_toAlt hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 12 (by decide))
  apply rt_push (.direct 1) _ hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 13 (by decide)) (by decide) (by decide)
  rw [p3b_enc_17]
  apply rt_roll hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 14 (by decide)) (fitsNum_small 17 (by decide)) (item := encodeScriptNum y0) rfl
  apply rt_push (.direct 1) _ hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 15 (by decide)) (by decide) (by decide)
  rw [p3b_enc_17]
  apply rt_roll hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 16 (by decide)) (fitsNum_small 17 (by decide)) (item := encodeScriptNum y1) rfl
  apply rt_push (.direct 1) _ hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 17 (by decide)) (by decide) (by decide)
  rw [p3b_enc_17]
  apply rt_roll hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 18 (by decide)) (fitsNum_small 17 (by decide)) (item := encodeScriptNum y2) rfl
  apply rt_push (.direct 1) _ hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 19 (by decide)) (by decide) (by decide)
  rw [p3b_enc_17]
  apply rt_roll hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 20 (by decide)) (fitsNum_small 17 (by decide)) (item := encodeScriptNum y3) rfl
  apply rt_push (.direct 1) _ hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 21 (by decide)) (by decide) (by decide)
  rw [p3b_enc_17]
  apply rt_pick hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 22 (by decide)) (fitsNum_small 17 (by decide)) (item := encodeScriptNum r0.c0) rfl
  apply rt_push (.direct 1) _ hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 23 (by decide)) (by decide) (by decide)
  rw [p3b_enc_17]
  apply rt_pick hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 24 (by decide)) (fitsNum_small 17 (by decide)) (item := encodeScriptNum r0.c1) rfl
  apply rt_push (.direct 1) _ hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 25 (by decide)) (by decide) (by decide)
  rw [p3b_enc_17]
  apply rt_pick hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 26 (by decide)) (fitsNum_small 17 (by decide)) (item := encodeScriptNum r0.c2) rfl
  apply rt_push (.direct 1) _ hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 27 (by decide)) (by decide) (by decide)
  rw [p3b_enc_17]
  apply rt_pick hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 28 (by decide)) (fitsNum_small 17 (by decide)) (item := encodeScriptNum r1.c0) rfl
  apply rt_push (.direct 1) _ hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 29 (by decide)) (by decide) (by decide)
  rw [p3b_enc_17]
  apply rt_pick hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 30 (by decide)) (fitsNum_small 17 (by decide)) (item := encodeScriptNum r1.c1) rfl
  apply rt_push (.direct 1) _ hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 31 (by decide)) (by decide) (by decide)
  rw [p3b_enc_17]
  apply rt_pick hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 32 (by decide)) (fitsNum_small 17 (by decide)) (item := encodeScriptNum r1.c2) rfl
  apply rt_fromAlt hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 33 (by decide))
  apply rt_push (.direct 1) p3FnId_19 hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 34 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn19 hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 35 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_19) decode_p3FnBody_19
    ⟨hcfg, htbl, rfl, rfl, rfl, y0, y1, y2, y3, r0.c0, r0.c1, r0.c2, r1.c0, r1.c1, r1.c2, fpMul tw w,
      a0, a1, a2, b0, b1, b2, c0, c1, c2,
      tbl.extract 8 tbl.size :: encodeScriptNum w :: pushP3EF3 r3 (pushP3EF3 r2 (pushP3EF3 r1 (pushP3EF3 r0 tail))),
      hw', hwOm, hnnOm, hww, hnnWw, hv1, hv2, hv3, rfl, rfl⟩
  apply rt_toAlt hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 36 (by decide))
  apply rt_size hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 37 (by decide))
  apply rt_not hcfg hact1 (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 38 (by decide))
    (fitsNum_small (tbl.extract 8 tbl.size).data.size (by omega))
  exact runsTo_refl _

private theorem p3_fn8_tail (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (emptyBs : ByteArray) (w : Int) (r3 r2 r1 r0 : P3EF3)
    (f0 f1 f2 f3 : Int) (e0 e1 e2 g0 g1 g2 k0 k1 k2 : Nat) (rest : List ByteArray)
    (hw : FpCanon w)
    (hvalid : P3Bf4Valid f0 f1 f2 f3 r2.c0 r2.c1 r2.c2 r3.c0 r3.c1 r3.c2
      (fpMul (fpMul w w) (fpMul w w)) e0 e1 e2 g0 g1 g2 k0 k1 k2) :
    RunsTo 250
      { ops := p3FnOps_8, ip := 40, codeSep := cs,
        stack := emptyBs :: encodeScriptNum w :: pushP3EF3 r3 (pushP3EF3 r2 (pushP3EF3 r1 (pushP3EF3 r0 rest))),
        altStack := encodeScriptNum f0 :: encodeScriptNum f1 :: encodeScriptNum f2 :: encodeScriptNum f3 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_8, ip := p3FnOps_8.size, codeSep := cs,
        stack := encodeScriptNum (p3Bf4Val f0 f1 f2 f3 r2.c0 r2.c1 r2.c2 r3.c0 r3.c1 r3.c2
                   (fpMul (fpMul w w) (fpMul w w)) e0 e1 e2 g0 g1 g2 k0 k1 k2) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let w2 := fpMul w w
  let w4 := fpMul w2 w2
  have hww := p3b_mul_canon_fits hw hw
  have hw2w2 := p3b_mul_canon_fits (p3b_fpMul_canon (a := w) (b := w)) (p3b_fpMul_canon (a := w) (b := w))
  rcases hvalid with ⟨hw4, hw4Om, hnnOm, hw4sq, hnnSq, hv1, hv2, hv3⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + 6 + (1 + (1 + 6 + (1 + (1 + (1 + (1 + 207 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))) = 250)
  apply rt_drop hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 0 (by decide))
  apply rt_dup hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 1 (by decide))
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 2 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 3 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, w, w, pushP3EF3 r3 (pushP3EF3 r2 (pushP3EF3 r1 (pushP3EF3 r0 rest))),
      p3b_canon_fits hw, p3b_canon_fits hw, hww.1, hww.2, rfl, rfl⟩
  apply rt_dup hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 4 (by decide))
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 5 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 6 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, w2, w2, pushP3EF3 r3 (pushP3EF3 r2 (pushP3EF3 r1 (pushP3EF3 r0 rest))),
      p3b_canon_fits p3b_fpMul_canon, p3b_canon_fits p3b_fpMul_canon, hw2w2.1, hw2w2.2, rfl, rfl⟩
  apply rt_fromAlt hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 7 (by decide))
  apply rt_fromAlt hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 8 (by decide))
  apply rt_fromAlt hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 9 (by decide))
  apply rt_fromAlt hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 10 (by decide))
  apply rt_smallInt 15 hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 11 (by decide))
  rw [p3b_enc_15]
  apply rt_invoke cert_p3_fn98 hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 12 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_98) decode_p3FnBody_98
    ⟨hcfg, rfl, rfl, rfl,
      encodeScriptNum f3, encodeScriptNum f2, encodeScriptNum f1, encodeScriptNum f0, encodeScriptNum w4,
      encodeScriptNum r3.c2, encodeScriptNum r3.c1, encodeScriptNum r3.c0,
      encodeScriptNum r2.c2, encodeScriptNum r2.c1, encodeScriptNum r2.c0,
      pushP3EF3 r1 (pushP3EF3 r0 rest), rfl, rfl⟩
  apply rt_smallInt 15 hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 13 (by decide))
  rw [p3b_enc_15]
  apply rt_invoke cert_p3_fn98 hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 14 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_98) decode_p3FnBody_98
    ⟨hcfg, rfl, rfl, rfl,
      encodeScriptNum r2.c2, encodeScriptNum r2.c1, encodeScriptNum r2.c0,
      encodeScriptNum f3, encodeScriptNum f2, encodeScriptNum f1, encodeScriptNum f0, encodeScriptNum w4,
      encodeScriptNum r3.c2, encodeScriptNum r3.c1, encodeScriptNum r3.c0,
      pushP3EF3 r1 (pushP3EF3 r0 rest), rfl, rfl⟩
  apply rt_smallInt 10 hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 15 (by decide))
  apply rt_roll hcfg hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 16 (by decide)) (fitsNum_small 10 (by decide)) (item := encodeScriptNum w4) rfl
  apply rt_push (.direct 1) p3FnId_19 hcfg hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 17 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn19 hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 18 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_19) decode_p3FnBody_19
    ⟨hcfg, htbl, rfl, rfl, rfl, f0, f1, f2, f3, r2.c0, r2.c1, r2.c2, r3.c0, r3.c1, r3.c2, w4,
      e0, e1, e2, g0, g1, g2, k0, k1, k2, pushP3EF3 r1 (pushP3EF3 r0 rest),
      hw4, hw4Om, hnnOm, hw4sq, hnnSq, hv1, hv2, hv3, rfl, rfl⟩
  apply rt_nip hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 19 (by decide))
  apply rt_nip hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 20 (by decide))
  apply rt_nip hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 21 (by decide))
  apply rt_nip hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 22 (by decide))
  apply rt_nip hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 23 (by decide))
  apply rt_nip hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c1 24 (by decide))
  rw [p3FnOps_8_size]
  exact runsTo_refl _

/-- The 4 Goldilocks twiddles unpacked from `p3Fn8TwiddleTbl`. -/
def p3Fn8Tw0 : Int := decodeScriptNum (p3Fn8TwiddleTbl.extract 0 8 ++ ByteArray.mk #[0])
def p3Fn8Tw1 : Int := decodeScriptNum ((p3Fn8TwiddleTbl.extract 8 32).extract 0 8 ++ ByteArray.mk #[0])
def p3Fn8Tw2 : Int := decodeScriptNum (((p3Fn8TwiddleTbl.extract 8 32).extract 8 24).extract 0 8 ++ ByteArray.mk #[0])
def p3Fn8Tw3 : Int := decodeScriptNum ((((p3Fn8TwiddleTbl.extract 8 32).extract 8 24).extract 8 16).extract 0 8 ++ ByteArray.mk #[0])

private theorem p3_fn8_tw0_canon : FpCanon p3Fn8Tw0 := by unfold p3Fn8Tw0 p3Fn8TwiddleTbl FpCanon P pGoldilocks; decide
private theorem p3_fn8_tw1_canon : FpCanon p3Fn8Tw1 := by unfold p3Fn8Tw1 p3Fn8TwiddleTbl FpCanon P pGoldilocks; decide
private theorem p3_fn8_tw2_canon : FpCanon p3Fn8Tw2 := by unfold p3Fn8Tw2 p3Fn8TwiddleTbl FpCanon P pGoldilocks; decide
private theorem p3_fn8_tw3_canon : FpCanon p3Fn8Tw3 := by unfold p3Fn8Tw3 p3Fn8TwiddleTbl FpCanon P pGoldilocks; decide

/-- **Certified `fn[8]` (`id=0x45`, 1244 steps):** 16-ary packed-26 FRI butterfly fold over 16
    packed-26 `EF3` evaluations `y0..y15` and 4 folding challenges `r0..r3` with twiddle `w`. -/
theorem cert_p3_fn8 :
    FnSpec p3FnOps_8 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 1244 ∧
      ∃ (w : Int) (r3 r2 r1 r0 : P3EF3)
        (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 : Int)
        (t0a0 t0a1 t0a2 t0b0 t0b1 t0b2 t0c0 t0c1 t0c2 : Nat)
        (t1a0 t1a1 t1a2 t1b0 t1b1 t1b2 t1c0 t1c1 t1c2 : Nat)
        (t2a0 t2a1 t2a2 t2b0 t2b1 t2b2 t2c0 t2c1 t2c2 : Nat)
        (t3a0 t3a1 t3a2 t3b0 t3b1 t3b2 t3c0 t3c1 t3c2 : Nat)
        (fa0 fa1 fa2 fb0 fb1 fb2 fc0 fc1 fc2 : Nat)
        (rest : List ByteArray),
        FpCanon w ∧
        P3Bf4Valid y12 y13 y14 y15 r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw0 w)
          t0a0 t0a1 t0a2 t0b0 t0b1 t0b2 t0c0 t0c1 t0c2 ∧
        P3Bf4Valid y8 y9 y10 y11 r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw1 w)
          t1a0 t1a1 t1a2 t1b0 t1b1 t1b2 t1c0 t1c1 t1c2 ∧
        P3Bf4Valid y4 y5 y6 y7 r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw2 w)
          t2a0 t2a1 t2a2 t2b0 t2b1 t2b2 t2c0 t2c1 t2c2 ∧
        P3Bf4Valid y0 y1 y2 y3 r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw3 w)
          t3a0 t3a1 t3a2 t3b0 t3b1 t3b2 t3c0 t3c1 t3c2 ∧
        let f3 := p3Bf4Val y12 y13 y14 y15 r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw0 w)
          t0a0 t0a1 t0a2 t0b0 t0b1 t0b2 t0c0 t0c1 t0c2
        let f2 := p3Bf4Val y8 y9 y10 y11 r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw1 w)
          t1a0 t1a1 t1a2 t1b0 t1b1 t1b2 t1c0 t1c1 t1c2
        let f1 := p3Bf4Val y4 y5 y6 y7 r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw2 w)
          t2a0 t2a1 t2a2 t2b0 t2b1 t2b2 t2c0 t2c1 t2c2
        let f0 := p3Bf4Val y0 y1 y2 y3 r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw3 w)
          t3a0 t3a1 t3a2 t3b0 t3b1 t3b2 t3c0 t3c1 t3c2
        P3Bf4Valid f0 f1 f2 f3 r2.c0 r2.c1 r2.c2 r3.c0 r3.c1 r3.c2 (fpMul (fpMul w w) (fpMul w w))
          fa0 fa1 fa2 fb0 fb1 fb2 fc0 fc1 fc2 ∧
        sin = encodeScriptNum w ::
              pushP3EF3 r3 (pushP3EF3 r2 (pushP3EF3 r1 (pushP3EF3 r0
                (encodeScriptNum y15 :: encodeScriptNum y14 :: encodeScriptNum y13 :: encodeScriptNum y12 ::
                 encodeScriptNum y11 :: encodeScriptNum y10 :: encodeScriptNum y9 :: encodeScriptNum y8 ::
                 encodeScriptNum y7 :: encodeScriptNum y6 :: encodeScriptNum y5 :: encodeScriptNum y4 ::
                 encodeScriptNum y3 :: encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: rest)))) ∧
        sout = encodeScriptNum (p3Bf4Val f0 f1 f2 f3 r2.c0 r2.c1 r2.c2 r3.c0 r3.c1 r3.c2
                 (fpMul (fpMul w w) (fpMul w w)) fa0 fa1 fa2 fb0 fb1 fb2 fc0 fc1 fc2) :: rest) := by
  intro tx i cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, w, r3, r2, r1, r0,
    y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15,
    t0a0, t0a1, t0a2, t0b0, t0b1, t0b2, t0c0, t0c1, t0c2,
    t1a0, t1a1, t1a2, t1b0, t1b1, t1b2, t1c0, t1c1, t1c2,
    t2a0, t2a1, t2a2, t2b0, t2b1, t2b2, t2c0, t2c1, t2c2,
    t3a0, t3a1, t3a2, t3b0, t3b1, t3b2, t3c0, t3c1, t3c2,
    fa0, fa1, fa2, fb0, fb1, fb2, fc0, fc1, fc2, rest,
    hw, hv0, hv1, hv2, hv3, hvF, rfl, rfl⟩
  let tb0 := p3Fn8TwiddleTbl
  let tb1 := tb0.extract 8 32
  let tb2 := tb1.extract 8 24
  let tb3 := tb2.extract 8 16
  let tb4 := tb3.extract 8 8
  have hsz0 : tb0.size = 32 := by decide
  have hsz1 : tb1.size = 24 := by decide
  have hsz2 : tb2.size = 16 := by decide
  have hsz3 : tb3.size = 8 := by decide
  have hsz4 : tb4.data.size = 0 := by decide
  let s12 := encodeScriptNum y11 :: encodeScriptNum y10 :: encodeScriptNum y9 :: encodeScriptNum y8 ::
             encodeScriptNum y7 :: encodeScriptNum y6 :: encodeScriptNum y5 :: encodeScriptNum y4 ::
             encodeScriptNum y3 :: encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: rest
  let s8 := encodeScriptNum y7 :: encodeScriptNum y6 :: encodeScriptNum y5 :: encodeScriptNum y4 ::
            encodeScriptNum y3 :: encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: rest
  let s4 := encodeScriptNum y3 :: encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: rest
  generalize hf3Eq : p3Bf4Val y12 y13 y14 y15 r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw0 w)
    t0a0 t0a1 t0a2 t0b0 t0b1 t0b2 t0c0 t0c1 t0c2 = f3 at hvF ⊢
  generalize hf2Eq : p3Bf4Val y8 y9 y10 y11 r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw1 w)
    t1a0 t1a1 t1a2 t1b0 t1b1 t1b2 t1c0 t1c1 t1c2 = f2 at hvF ⊢
  generalize hf1Eq : p3Bf4Val y4 y5 y6 y7 r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw2 w)
    t2a0 t2a1 t2a2 t2b0 t2b1 t2b2 t2c0 t2c1 t2c2 = f1 at hvF ⊢
  generalize hf0Eq : p3Bf4Val y0 y1 y2 y3 r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw3 w)
    t3a0 t3a1 t3a2 t3b0 t3b1 t3b2 t3c0 t3c1 t3c2 = f0 at hvF ⊢
  have hop39 := p3Fn8_op_c0 39 (by decide)
  have hbeg : RunsTo 1
      { ops := p3FnOps_8, ip := 1, codeSep := cs,
        stack := tb0 :: encodeScriptNum w :: pushP3EF3 r3 (pushP3EF3 r2 (pushP3EF3 r1 (pushP3EF3 r0
          (encodeScriptNum y15 :: encodeScriptNum y14 :: encodeScriptNum y13 :: encodeScriptNum y12 :: s12)))),
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := i, cfg := cfg, error := none }
      { ops := p3FnOps_8, ip := 2, codeSep := cs,
        stack := tb0 :: encodeScriptNum w :: pushP3EF3 r3 (pushP3EF3 r2 (pushP3EF3 r1 (pushP3EF3 r0
          (encodeScriptNum y15 :: encodeScriptNum y14 :: encodeScriptNum y13 :: encodeScriptNum y12 :: s12)))),
        altStack := altOut, controlStack := .loop 1 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := i, cfg := cfg, error := none } :=
    runsTo_begin _ rfl hact (p3_fn8_lt 1 (by decide)) (p3_get_eq rfl _ _ _ (p3Fn8_op_c0 1 (by decide)))
  have hi0 := p3_fn8_iter tx i cfg hcfg fnOut htbl altOut cs ctrl hact tb0 w r3 r2 r1 r0
    y12 y13 y14 y15 t0a0 t0a1 t0a2 t0b0 t0b1 t0b2 t0c0 t0c1 t0c2 s12 (by omega) (by omega) hw hv0 p3_fn8_tw0_canon
  dsimp only at hi0
  rw [show decodeScriptNum (tb0.extract 0 8 ++ ByteArray.mk #[0]) = p3Fn8Tw0 from rfl, hf3Eq, hsz0] at hi0
  have hi1 := p3_fn8_iter tx i cfg hcfg fnOut htbl (encodeScriptNum f3 :: altOut) cs ctrl hact tb1 w r3 r2 r1 r0
    y8 y9 y10 y11 t1a0 t1a1 t1a2 t1b0 t1b1 t1b2 t1c0 t1c1 t1c2 s8 (by omega) (by omega) hw hv1 p3_fn8_tw1_canon
  dsimp only at hi1
  rw [show decodeScriptNum (tb1.extract 0 8 ++ ByteArray.mk #[0]) = p3Fn8Tw1 from rfl, hf2Eq, hsz1] at hi1
  have hi2 := p3_fn8_iter tx i cfg hcfg fnOut htbl (encodeScriptNum f2 :: encodeScriptNum f3 :: altOut) cs ctrl hact tb2 w r3 r2 r1 r0
    y4 y5 y6 y7 t2a0 t2a1 t2a2 t2b0 t2b1 t2b2 t2c0 t2c1 t2c2 s4 (by omega) (by omega) hw hv2 p3_fn8_tw2_canon
  dsimp only at hi2
  rw [show decodeScriptNum (tb2.extract 0 8 ++ ByteArray.mk #[0]) = p3Fn8Tw2 from rfl, hf1Eq, hsz2] at hi2
  have hi3 := p3_fn8_iter tx i cfg hcfg fnOut htbl (encodeScriptNum f1 :: encodeScriptNum f2 :: encodeScriptNum f3 :: altOut) cs ctrl hact tb3 w r3 r2 r1 r0
    y0 y1 y2 y3 t3a0 t3a1 t3a2 t3b0 t3b1 t3b2 t3c0 t3c1 t3c2 rest (by omega) (by omega) hw hv3 p3_fn8_tw3_canon
  dsimp only at hi3
  rw [show decodeScriptNum (tb3.extract 0 8 ++ ByteArray.mk #[0]) = p3Fn8Tw3 from rfl, hf0Eq, hsz3] at hi3
  have htail := p3_fn8_tail tx i cfg hcfg fnOut htbl altOut cs ctrl hact tb4 w r3 r2 r1 r0
    f0 f1 f2 f3 fa0 fa1 fa2 fb0 fb1 fb2 fc0 fc1 fc2 rest hw hvF
  apply rt_cast_cost (by decide : 1 + (1 + (247 + (1 + (247 + (1 + (247 + (1 + (247 + (1 + 250))))))))) = 1244)
  apply rt_push (.direct 32) _ hcfg hact (p3_fn8_lt _ (by decide)) (p3Fn8_op_c0 0 (by decide)) (by decide) (by decide)
  apply runsTo_trans hbeg
  apply runsTo_trans hi0
  rw [show (tb0.extract 8 32).data.size = 24 from hsz1]
  apply runsTo_trans (runsTo_until_continue _ 1 ctrl _ _ rfl hact (p3_fn8_lt 39 (by decide)) hop39 rfl rfl (by decide))
  apply runsTo_trans hi1
  rw [show (tb1.extract 8 24).data.size = 16 from hsz2]
  apply runsTo_trans (runsTo_until_continue _ 1 ctrl _ _ rfl hact (p3_fn8_lt 39 (by decide)) hop39 rfl rfl (by decide))
  apply runsTo_trans hi2
  rw [show (tb2.extract 8 16).data.size = 8 from hsz3]
  apply runsTo_trans (runsTo_until_continue _ 1 ctrl _ _ rfl hact (p3_fn8_lt 39 (by decide)) hop39 rfl rfl (by decide))
  apply runsTo_trans hi3
  rw [show (tb3.extract 8 8).data.size = 0 from hsz4]
  apply runsTo_trans (runsTo_until_exit _ 1 ctrl _ _ rfl hact (p3_fn8_lt 39 (by decide)) hop39 rfl rfl toBool_one_true)
  exact htail

/-! ## `fn[10]` (`0x0d`, 102 ops, cost 168): 16-Entry Bit-Reversed Power Table -/

/-- Exact 16-entry bit-reversed power table produced by `fn[10]` on `x` (head = `x^15`, last = `1`). -/
def p3PowTable16 (x : Int) (r : List ByteArray) : List ByteArray :=
  let x2 := fpMul x x
  let x4 := fpMul x2 x2
  let x8 := fpMul x4 x4
  let p0 : Int := 1
  let p8 := fpMul p0 x8
  let p4 := fpMul p0 x4
  let p12 := fpMul p8 x4
  let p2 := fpMul p0 x2
  let p10 := fpMul p8 x2
  let p6 := fpMul p4 x2
  let p14 := fpMul p12 x2
  let p1 := fpMul p0 x
  let p9 := fpMul p8 x
  let p5 := fpMul p4 x
  let p13 := fpMul p12 x
  let p3 := fpMul p2 x
  let p11 := fpMul p10 x
  let p7 := fpMul p6 x
  let p15 := fpMul p14 x
  encodeScriptNum p15 :: encodeScriptNum p7 :: encodeScriptNum p11 :: encodeScriptNum p3 ::
  encodeScriptNum p13 :: encodeScriptNum p5 :: encodeScriptNum p9 :: encodeScriptNum p1 ::
  encodeScriptNum p14 :: encodeScriptNum p6 :: encodeScriptNum p10 :: encodeScriptNum p2 ::
  encodeScriptNum p12 :: encodeScriptNum p4 :: encodeScriptNum p8 :: encodeScriptNum p0 :: r

private theorem p3_fn10_segA (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (x : Int) (hx : FpCanon x) (r : List ByteArray) :
    let x2 := fpMul x x
    let x4 := fpMul x2 x2
    let x8 := fpMul x4 x4
    let p0 : Int := 1
    let p8 := fpMul p0 x8
    let p4 := fpMul p0 x4
    let p12 := fpMul p8 x4
    let p2 := fpMul p0 x2
    let p10 := fpMul p8 x2
    let p6 := fpMul p4 x2
    let p14 := fpMul p12 x2
    RunsTo 82
      { ops := p3FnOps_10, ip := 0, codeSep := cs,
        stack := encodeScriptNum x :: r, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_10, ip := 52, codeSep := cs,
        stack := encodeScriptNum p14 :: encodeScriptNum p6 :: encodeScriptNum p10 :: encodeScriptNum p2 ::
                 encodeScriptNum p12 :: encodeScriptNum p4 :: encodeScriptNum p8 :: encodeScriptNum p0 ::
                 encodeScriptNum x8 :: encodeScriptNum x4 :: encodeScriptNum x2 :: encodeScriptNum x :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let x2 := fpMul x x
  let x4 := fpMul x2 x2
  let x8 := fpMul x4 x4
  let p0 : Int := 1
  let p8 := fpMul p0 x8
  let p4 := fpMul p0 x4
  let p12 := fpMul p8 x4
  let p2 := fpMul p0 x2
  let p10 := fpMul p8 x2
  let p6 := fpMul p4 x2
  have mxx := p3b_mul_canon_fits hx hx
  have mx2 := p3b_mul_canon_fits (p3b_fpMul_canon (a := x) (b := x)) (p3b_fpMul_canon (a := x) (b := x))
  have mx4 := p3b_mul_canon_fits (p3b_fpMul_canon (a := x2) (b := x2)) (p3b_fpMul_canon (a := x2) (b := x2))
  have m1x8 := p3b_mul_canon_fits p3b_one_canon (p3b_fpMul_canon (a := x4) (b := x4))
  have m1x4 := p3b_mul_canon_fits p3b_one_canon (p3b_fpMul_canon (a := x2) (b := x2))
  have mp8x4 := p3b_mul_canon_fits (p3b_fpMul_canon (a := p0) (b := x8)) (p3b_fpMul_canon (a := x2) (b := x2))
  have m1x2 := p3b_mul_canon_fits p3b_one_canon (p3b_fpMul_canon (a := x) (b := x))
  have mp8x2 := p3b_mul_canon_fits (p3b_fpMul_canon (a := p0) (b := x8)) (p3b_fpMul_canon (a := x) (b := x))
  have mp4x2 := p3b_mul_canon_fits (p3b_fpMul_canon (a := p0) (b := x4)) (p3b_fpMul_canon (a := x) (b := x))
  have mp12x2 := p3b_mul_canon_fits (p3b_fpMul_canon (a := p8) (b := x4)) (p3b_fpMul_canon (a := x) (b := x))
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + 3 + 0))))))))))))))))))))))))))))))))))))))))))))))))))) = 82)
  apply rt_dup hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 0 (by decide))
  apply rt_over hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 1 (by decide))
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 2 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 3 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, x, x, encodeScriptNum x :: r, p3b_canon_fits hx, p3b_canon_fits hx, mxx.1, mxx.2, rfl, rfl⟩
  apply rt_dup hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 4 (by decide))
  apply rt_over hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 5 (by decide))
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 6 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 7 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, x2, x2, encodeScriptNum x2 :: encodeScriptNum x :: r,
      p3b_canon_fits p3b_fpMul_canon, p3b_canon_fits p3b_fpMul_canon, mx2.1, mx2.2, rfl, rfl⟩
  apply rt_dup hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 8 (by decide))
  apply rt_over hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 9 (by decide))
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 10 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 11 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, x4, x4, encodeScriptNum x4 :: encodeScriptNum x2 :: encodeScriptNum x :: r,
      p3b_canon_fits p3b_fpMul_canon, p3b_canon_fits p3b_fpMul_canon, mx4.1, mx4.2, rfl, rfl⟩
  apply rt_smallInt 1 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 12 (by decide))
  apply rt_dup hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 13 (by decide))
  apply rt_smallInt 2 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 14 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 15 (by decide)) (fitsNum_small 2 (by decide)) (item := encodeScriptNum x8) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 16 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 17 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, p0, x8,
      encodeScriptNum p0 :: encodeScriptNum x8 :: encodeScriptNum x4 :: encodeScriptNum x2 :: encodeScriptNum x :: r,
      p3b_canon_fits p3b_one_canon, p3b_canon_fits p3b_fpMul_canon, m1x8.1, m1x8.2, rfl, rfl⟩
  apply rt_over hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 18 (by decide))
  apply rt_smallInt 4 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 19 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 20 (by decide)) (fitsNum_small 4 (by decide)) (item := encodeScriptNum x4) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 21 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 22 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, p0, x4,
      encodeScriptNum p8 :: encodeScriptNum p0 :: encodeScriptNum x8 :: encodeScriptNum x4 :: encodeScriptNum x2 :: encodeScriptNum x :: r,
      p3b_canon_fits p3b_one_canon, p3b_canon_fits p3b_fpMul_canon, m1x4.1, m1x4.2, rfl, rfl⟩
  apply rt_over hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 23 (by decide))
  apply rt_smallInt 5 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 24 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 25 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum x4) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 26 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 27 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, p8, x4,
      encodeScriptNum p4 :: encodeScriptNum p8 :: encodeScriptNum p0 :: encodeScriptNum x8 :: encodeScriptNum x4 :: encodeScriptNum x2 :: encodeScriptNum x :: r,
      p3b_canon_fits p3b_fpMul_canon, p3b_canon_fits p3b_fpMul_canon, mp8x4.1, mp8x4.2, rfl, rfl⟩
  apply rt_smallInt 3 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 28 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 29 (by decide)) (fitsNum_small 3 (by decide)) (item := encodeScriptNum p0) rfl
  apply rt_smallInt 7 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 30 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 31 (by decide)) (fitsNum_small 7 (by decide)) (item := encodeScriptNum x2) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 32 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 33 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, p0, x2,
      encodeScriptNum p12 :: encodeScriptNum p4 :: encodeScriptNum p8 :: encodeScriptNum p0 :: encodeScriptNum x8 :: encodeScriptNum x4 :: encodeScriptNum x2 :: encodeScriptNum x :: r,
      p3b_canon_fits p3b_one_canon, p3b_canon_fits p3b_fpMul_canon, m1x2.1, m1x2.2, rfl, rfl⟩
  apply rt_smallInt 3 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 34 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 35 (by decide)) (fitsNum_small 3 (by decide)) (item := encodeScriptNum p8) rfl
  apply rt_smallInt 8 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 36 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 37 (by decide)) (fitsNum_small 8 (by decide)) (item := encodeScriptNum x2) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 38 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c0 39 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, p8, x2,
      encodeScriptNum p2 :: encodeScriptNum p12 :: encodeScriptNum p4 :: encodeScriptNum p8 :: encodeScriptNum p0 :: encodeScriptNum x8 :: encodeScriptNum x4 :: encodeScriptNum x2 :: encodeScriptNum x :: r,
      p3b_canon_fits p3b_fpMul_canon, p3b_canon_fits p3b_fpMul_canon, mp8x2.1, mp8x2.2, rfl, rfl⟩
  apply rt_smallInt 3 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 0 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 1 (by decide)) (fitsNum_small 3 (by decide)) (item := encodeScriptNum p4) rfl
  apply rt_smallInt 9 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 2 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 3 (by decide)) (fitsNum_small 9 (by decide)) (item := encodeScriptNum x2) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 4 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 5 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, p4, x2,
      encodeScriptNum p10 :: encodeScriptNum p2 :: encodeScriptNum p12 :: encodeScriptNum p4 :: encodeScriptNum p8 :: encodeScriptNum p0 :: encodeScriptNum x8 :: encodeScriptNum x4 :: encodeScriptNum x2 :: encodeScriptNum x :: r,
      p3b_canon_fits p3b_fpMul_canon, p3b_canon_fits p3b_fpMul_canon, mp4x2.1, mp4x2.2, rfl, rfl⟩
  apply rt_smallInt 3 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 6 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 7 (by decide)) (fitsNum_small 3 (by decide)) (item := encodeScriptNum p12) rfl
  apply rt_smallInt 10 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 8 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 9 (by decide)) (fitsNum_small 10 (by decide)) (item := encodeScriptNum x2) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 10 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 11 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, p12, x2,
      encodeScriptNum p6 :: encodeScriptNum p10 :: encodeScriptNum p2 :: encodeScriptNum p12 :: encodeScriptNum p4 :: encodeScriptNum p8 :: encodeScriptNum p0 :: encodeScriptNum x8 :: encodeScriptNum x4 :: encodeScriptNum x2 :: encodeScriptNum x :: r,
      p3b_canon_fits p3b_fpMul_canon, p3b_canon_fits p3b_fpMul_canon, mp12x2.1, mp12x2.2, rfl, rfl⟩
  exact runsTo_refl _

private theorem p3_fn10_segB (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (p14 p6 p10 p2 p12 p4 p8 p0 x : Int) (x8 x4 x2 : ByteArray) (r : List ByteArray)
    (h14 : FpCanon p14) (h6 : FpCanon p6) (h10 : FpCanon p10) (h2 : FpCanon p2)
    (h12 : FpCanon p12) (h4 : FpCanon p4) (h8 : FpCanon p8) (h0 : FpCanon p0) (hx : FpCanon x) :
    RunsTo 86
      { ops := p3FnOps_10, ip := 52, codeSep := cs,
        stack := encodeScriptNum p14 :: encodeScriptNum p6 :: encodeScriptNum p10 :: encodeScriptNum p2 ::
                 encodeScriptNum p12 :: encodeScriptNum p4 :: encodeScriptNum p8 :: encodeScriptNum p0 ::
                 x8 :: x4 :: x2 :: encodeScriptNum x :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_10, ip := p3FnOps_10.size, codeSep := cs,
        stack := encodeScriptNum (fpMul p14 x) :: encodeScriptNum (fpMul p6 x) ::
                 encodeScriptNum (fpMul p10 x) :: encodeScriptNum (fpMul p2 x) ::
                 encodeScriptNum (fpMul p12 x) :: encodeScriptNum (fpMul p4 x) ::
                 encodeScriptNum (fpMul p8 x) :: encodeScriptNum (fpMul p0 x) ::
                 encodeScriptNum p14 :: encodeScriptNum p6 :: encodeScriptNum p10 :: encodeScriptNum p2 ::
                 encodeScriptNum p12 :: encodeScriptNum p4 :: encodeScriptNum p8 :: encodeScriptNum p0 :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have m0 := p3b_mul_canon_fits h0 hx
  have m8 := p3b_mul_canon_fits h8 hx
  have m4 := p3b_mul_canon_fits h4 hx
  have m12 := p3b_mul_canon_fits h12 hx
  have m2 := p3b_mul_canon_fits h2 hx
  have m10 := p3b_mul_canon_fits h10 hx
  have m6 := p3b_mul_canon_fits h6 hx
  have m14 := p3b_mul_canon_fits h14 hx
  let top16 : List ByteArray :=
    [encodeScriptNum (fpMul p14 x), encodeScriptNum (fpMul p6 x), encodeScriptNum (fpMul p10 x),
     encodeScriptNum (fpMul p2 x), encodeScriptNum (fpMul p12 x), encodeScriptNum (fpMul p4 x),
     encodeScriptNum (fpMul p8 x), encodeScriptNum (fpMul p0 x),
     encodeScriptNum p14, encodeScriptNum p6, encodeScriptNum p10, encodeScriptNum p2,
     encodeScriptNum p12, encodeScriptNum p4, encodeScriptNum p8, encodeScriptNum p0]
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + 12 + 0))))))))))))))))))))))))))))))))))))))))))))))))) = 86)
  apply rt_smallInt 7 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 12 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 13 (by decide)) (fitsNum_small 7 (by decide)) (item := encodeScriptNum p0) rfl
  apply rt_smallInt 12 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 14 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 15 (by decide)) (fitsNum_small 12 (by decide)) (item := encodeScriptNum x) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 16 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 17 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, p0, x,
      encodeScriptNum p14 :: encodeScriptNum p6 :: encodeScriptNum p10 :: encodeScriptNum p2 ::
      encodeScriptNum p12 :: encodeScriptNum p4 :: encodeScriptNum p8 :: encodeScriptNum p0 ::
      x8 :: x4 :: x2 :: encodeScriptNum x :: r,
      p3b_canon_fits h0, p3b_canon_fits hx, m0.1, m0.2, rfl, rfl⟩
  apply rt_smallInt 7 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 18 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 19 (by decide)) (fitsNum_small 7 (by decide)) (item := encodeScriptNum p8) rfl
  apply rt_smallInt 13 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 20 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 21 (by decide)) (fitsNum_small 13 (by decide)) (item := encodeScriptNum x) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 22 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 23 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, p8, x,
      encodeScriptNum (fpMul p0 x) :: encodeScriptNum p14 :: encodeScriptNum p6 :: encodeScriptNum p10 :: encodeScriptNum p2 ::
      encodeScriptNum p12 :: encodeScriptNum p4 :: encodeScriptNum p8 :: encodeScriptNum p0 ::
      x8 :: x4 :: x2 :: encodeScriptNum x :: r,
      p3b_canon_fits h8, p3b_canon_fits hx, m8.1, m8.2, rfl, rfl⟩
  apply rt_smallInt 7 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 24 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 25 (by decide)) (fitsNum_small 7 (by decide)) (item := encodeScriptNum p4) rfl
  apply rt_smallInt 14 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 26 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 27 (by decide)) (fitsNum_small 14 (by decide)) (item := encodeScriptNum x) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 28 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 29 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, p4, x,
      encodeScriptNum (fpMul p8 x) :: encodeScriptNum (fpMul p0 x) ::
      encodeScriptNum p14 :: encodeScriptNum p6 :: encodeScriptNum p10 :: encodeScriptNum p2 ::
      encodeScriptNum p12 :: encodeScriptNum p4 :: encodeScriptNum p8 :: encodeScriptNum p0 ::
      x8 :: x4 :: x2 :: encodeScriptNum x :: r,
      p3b_canon_fits h4, p3b_canon_fits hx, m4.1, m4.2, rfl, rfl⟩
  apply rt_smallInt 7 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 30 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 31 (by decide)) (fitsNum_small 7 (by decide)) (item := encodeScriptNum p12) rfl
  apply rt_smallInt 15 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 32 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 33 (by decide)) (fitsNum_small 15 (by decide)) (item := encodeScriptNum x) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 34 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 35 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, p12, x,
      encodeScriptNum (fpMul p4 x) :: encodeScriptNum (fpMul p8 x) :: encodeScriptNum (fpMul p0 x) ::
      encodeScriptNum p14 :: encodeScriptNum p6 :: encodeScriptNum p10 :: encodeScriptNum p2 ::
      encodeScriptNum p12 :: encodeScriptNum p4 :: encodeScriptNum p8 :: encodeScriptNum p0 ::
      x8 :: x4 :: x2 :: encodeScriptNum x :: r,
      p3b_canon_fits h12, p3b_canon_fits hx, m12.1, m12.2, rfl, rfl⟩
  apply rt_smallInt 7 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 36 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 37 (by decide)) (fitsNum_small 7 (by decide)) (item := encodeScriptNum p2) rfl
  apply rt_smallInt 16 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 38 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c1 39 (by decide)) (fitsNum_small 16 (by decide)) (item := encodeScriptNum x) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 0 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 1 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, p2, x,
      encodeScriptNum (fpMul p12 x) :: encodeScriptNum (fpMul p4 x) :: encodeScriptNum (fpMul p8 x) :: encodeScriptNum (fpMul p0 x) ::
      encodeScriptNum p14 :: encodeScriptNum p6 :: encodeScriptNum p10 :: encodeScriptNum p2 ::
      encodeScriptNum p12 :: encodeScriptNum p4 :: encodeScriptNum p8 :: encodeScriptNum p0 ::
      x8 :: x4 :: x2 :: encodeScriptNum x :: r,
      p3b_canon_fits h2, p3b_canon_fits hx, m2.1, m2.2, rfl, rfl⟩
  apply rt_smallInt 7 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 2 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 3 (by decide)) (fitsNum_small 7 (by decide)) (item := encodeScriptNum p10) rfl
  apply rt_push (.direct 1) _ hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 4 (by decide)) (by decide) (by decide)
  rw [p3b_enc_17]
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 5 (by decide)) (fitsNum_small 17 (by decide)) (item := encodeScriptNum x) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 6 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 7 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, p10, x,
      encodeScriptNum (fpMul p2 x) :: encodeScriptNum (fpMul p12 x) :: encodeScriptNum (fpMul p4 x) ::
      encodeScriptNum (fpMul p8 x) :: encodeScriptNum (fpMul p0 x) ::
      encodeScriptNum p14 :: encodeScriptNum p6 :: encodeScriptNum p10 :: encodeScriptNum p2 ::
      encodeScriptNum p12 :: encodeScriptNum p4 :: encodeScriptNum p8 :: encodeScriptNum p0 ::
      x8 :: x4 :: x2 :: encodeScriptNum x :: r,
      p3b_canon_fits h10, p3b_canon_fits hx, m10.1, m10.2, rfl, rfl⟩
  apply rt_smallInt 7 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 8 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 9 (by decide)) (fitsNum_small 7 (by decide)) (item := encodeScriptNum p6) rfl
  apply rt_push (.direct 1) _ hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 10 (by decide)) (by decide) (by decide)
  rw [p3b_enc_18]
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 11 (by decide)) (fitsNum_small 18 (by decide)) (item := encodeScriptNum x) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 12 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 13 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, p6, x,
      encodeScriptNum (fpMul p10 x) :: encodeScriptNum (fpMul p2 x) :: encodeScriptNum (fpMul p12 x) ::
      encodeScriptNum (fpMul p4 x) :: encodeScriptNum (fpMul p8 x) :: encodeScriptNum (fpMul p0 x) ::
      encodeScriptNum p14 :: encodeScriptNum p6 :: encodeScriptNum p10 :: encodeScriptNum p2 ::
      encodeScriptNum p12 :: encodeScriptNum p4 :: encodeScriptNum p8 :: encodeScriptNum p0 ::
      x8 :: x4 :: x2 :: encodeScriptNum x :: r,
      p3b_canon_fits h6, p3b_canon_fits hx, m6.1, m6.2, rfl, rfl⟩
  apply rt_smallInt 7 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 14 (by decide))
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 15 (by decide)) (fitsNum_small 7 (by decide)) (item := encodeScriptNum p14) rfl
  apply rt_push (.direct 1) _ hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 16 (by decide)) (by decide) (by decide)
  rw [p3b_enc_19]
  apply rt_pick hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 17 (by decide)) (fitsNum_small 19 (by decide)) (item := encodeScriptNum x) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 18 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 19 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, p14, x,
      encodeScriptNum (fpMul p6 x) :: encodeScriptNum (fpMul p10 x) :: encodeScriptNum (fpMul p2 x) ::
      encodeScriptNum (fpMul p12 x) :: encodeScriptNum (fpMul p4 x) :: encodeScriptNum (fpMul p8 x) ::
      encodeScriptNum (fpMul p0 x) ::
      encodeScriptNum p14 :: encodeScriptNum p6 :: encodeScriptNum p10 :: encodeScriptNum p2 ::
      encodeScriptNum p12 :: encodeScriptNum p4 :: encodeScriptNum p8 :: encodeScriptNum p0 ::
      x8 :: x4 :: x2 :: encodeScriptNum x :: r,
      p3b_canon_fits h14, p3b_canon_fits hx, m14.1, m14.2, rfl, rfl⟩
  apply rt_push (.direct 1) p3FnId_59 hcfg hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 20 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn59 hact (p3_fn10_lt _ (by decide)) (p3Fn10_op_c2 21 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_59) decode_p3FnBody_59
    ⟨hcfg, rfl, rfl, rfl, top16, r, x8, x4, x2, encodeScriptNum x, rfl, rfl, rfl⟩
  rw [p3FnOps_10_size]
  exact runsTo_refl _

/-- **Certified `fn[10]` (`id=0x0d`, 168 steps):** builds the 16-entry bit-reversed Goldilocks
    power table `p3PowTable16 x r` (`1, x^8, x^4, x^12, ..., x^15`). -/
theorem cert_p3_fn10 :
    FnSpec p3FnOps_10 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 168 ∧
      ∃ (x : Int) (r : List ByteArray),
        FpCanon x ∧
        sin = encodeScriptNum x :: r ∧
        sout = p3PowTable16 x r) := by
  intro tx i cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, x, r, hx, rfl, rfl⟩
  have hA := p3_fn10_segA tx i cfg hcfg fnOut htbl altOut cs ctrl hact x hx r
  let x2 := fpMul x x
  let x4 := fpMul x2 x2
  let x8 := fpMul x4 x4
  let p0 : Int := 1
  let p8 := fpMul p0 x8
  let p4 := fpMul p0 x4
  let p12 := fpMul p8 x4
  let p2 := fpMul p0 x2
  let p10 := fpMul p8 x2
  let p6 := fpMul p4 x2
  let p14 := fpMul p12 x2
  have hB := p3_fn10_segB tx i cfg hcfg fnOut htbl altOut cs ctrl hact
    p14 p6 p10 p2 p12 p4 p8 p0 x (encodeScriptNum x8) (encodeScriptNum x4) (encodeScriptNum x2) r
    p3b_fpMul_canon p3b_fpMul_canon p3b_fpMul_canon p3b_fpMul_canon
    p3b_fpMul_canon p3b_fpMul_canon p3b_fpMul_canon p3b_one_canon hx
  exact rt_cast_cost (by decide : 82 + 86 = 168) (runsTo_trans hA hB)

/-! ## `fn[5]` (`0x2c`, 121 ops, cost 433): Cayley-Hamilton Norm & Adjugate in `EF3` -/

/-- Complete Cayley-Hamilton characteristic data (`T`, `S`, `N`, `adj`) of `a ∈ F_p[X]/(X^3-X-1)`. -/
structure P3CharPolyOut where
  trace : Int
  minorSum : Int
  norm : Int
  adj : P3EF3

def p3CharPoly (a : P3EF3) : P3CharPolyOut :=
  let b := P3EF3.mulX a
  let c := P3EF3.mulX b
  let T := (a.c0 + b.c1 + c.c2) % P
  let m12 := fpSub (fpMul a.c0 b.c1) (fpMul b.c0 a.c1)
  let m13 := fpSub (fpMul a.c0 c.c2) (fpMul c.c0 a.c2)
  let m23 := fpSub (fpMul b.c1 c.c2) (fpMul c.c1 b.c2)
  let S := (m12 + m13 + m23) % P
  let m12_bc := fpSub (fpMul a.c1 b.c2) (fpMul b.c1 a.c2)
  let m12_ac := fpSub (fpMul a.c1 c.c2) (fpMul c.c1 a.c2)
  let N := fpSub (fpMul a.c0 m23 + fpMul c.c0 m12_bc) (fpMul b.c0 m12_ac)
  let d := P3EF3.sub (P3EF3.sq a) (P3EF3.scale a T)
  { trace := T, minorSum := S, norm := N, adj := ⟨fpAdd d.c0 S, d.c1, d.c2⟩ }

private theorem p3_fn5_segA (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (a : P3EF3) (ha : a.canonical) (r : List ByteArray) :
    let b := P3EF3.mulX a
    let c := P3EF3.mulX b
    let T := (a.c0 + b.c1 + c.c2) % P
    let m12 := fpSub (fpMul a.c0 b.c1) (fpMul b.c0 a.c1)
    let m13 := fpSub (fpMul a.c0 c.c2) (fpMul c.c0 a.c2)
    let m23 := fpSub (fpMul b.c1 c.c2) (fpMul c.c1 b.c2)
    let S := (m12 + m13 + m23) % P
    RunsTo 159
      { ops := p3FnOps_5, ip := 0, codeSep := cs,
        stack := pushP3EF3 a r, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_5, ip := 44, codeSep := cs,
        stack := encodeScriptNum S :: encodeScriptNum m23 :: encodeScriptNum T ::
                 pushP3EF3 c (pushP3EF3 b (pushP3EF3 a r)),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let b := P3EF3.mulX a
  let c := P3EF3.mulX b
  have hb : b.canonical := p3b_ef3_mulX_canon ha
  have hc : c.canonical := p3b_ef3_mulX_canon hb
  have ha02 := p3b_add_canon_fits ha.1 ha.2.2
  have hb02 := p3b_add_canon_fits hb.1 hb.2.2
  have hT := p3b_add3_canon_fits hc.2.2 ha.1 hb.2.1
  have h12a := p3b_mul_canon_fits ha.1 hb.2.1
  have h12b := p3b_mul_canon_fits hb.1 ha.2.1
  have h13a := p3b_mul_canon_fits ha.1 hc.2.2
  have h13b := p3b_mul_canon_fits hc.1 ha.2.2
  have h23a := p3b_mul_canon_fits hb.2.1 hc.2.2
  have h23b := p3b_mul_canon_fits hc.2.1 hb.2.2
  let T := (a.c0 + b.c1 + c.c2) % P
  let m12 := fpSub (fpMul a.c0 b.c1) (fpMul b.c0 a.c1)
  let m13 := fpSub (fpMul a.c0 c.c2) (fpMul c.c0 a.c2)
  let m23 := fpSub (fpMul b.c1 c.c2) (fpMul c.c1 b.c2)
  have hS := p3b_add3_canon_fits (p3b_fpSub_canon (a := fpMul b.c1 c.c2) (b := fpMul c.c1 b.c2))
    (p3b_fpSub_canon (a := fpMul a.c0 b.c1) (b := fpMul b.c0 a.c1))
    (p3b_fpSub_canon (a := fpMul a.c0 c.c2) (b := fpMul c.c0 a.c2))
  apply rt_cast_cost (by decide : 1 + (1 + 18 + (1 + (1 + 18 + (1 + (1 + (1 + (1 + (1 + (1 + 5 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 23 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 23 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 23 + (1 + (1 + (1 + (1 + 5 + 0))))))))))))))))))))))))))))))))))))))))))) = 159)
  apply rt_push (.direct 1) p3FnId_40 hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 0 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn40 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 1 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_40) decode_p3FnBody_40
    ⟨hcfg, htbl, rfl, rfl, rfl, a, r, p3b_canon_fits ha.1, p3b_canon_fits ha.2.1, p3b_canon_fits ha.2.2,
      ha02.1, ha.1.1, ha.2.1.1, ha.2.2.1, rfl, rfl⟩
  apply rt_push (.direct 1) p3FnId_40 hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 2 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn40 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 3 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_40) decode_p3FnBody_40
    ⟨hcfg, htbl, rfl, rfl, rfl, b, pushP3EF3 a r, p3b_canon_fits hb.1, p3b_canon_fits hb.2.1, p3b_canon_fits hb.2.2,
      hb02.1, hb.1.1, hb.2.1.1, hb.2.2.1, rfl, rfl⟩
  apply rt_smallInt 8 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 4 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 5 (by decide)) (fitsNum_small 8 (by decide)) (item := encodeScriptNum a.c0) rfl
  apply rt_smallInt 5 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 6 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 7 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum b.c1) rfl
  apply rt_push (.direct 1) p3FnId_63 hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 8 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn63 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 9 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_63) decode_p3FnBody_63
    ⟨hcfg, rfl, rfl, rfl, c.c2, a.c0, b.c1,
      encodeScriptNum c.c1 :: encodeScriptNum c.c0 :: pushP3EF3 b (pushP3EF3 a r),
      p3b_canon_fits hc.2.2, p3b_canon_fits ha.1, p3b_canon_fits hb.2.1, hT.1, hT.2.1, hT.2.2, rfl, rfl⟩
  apply rt_smallInt 9 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 10 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 11 (by decide)) (fitsNum_small 9 (by decide)) (item := encodeScriptNum a.c0) rfl
  apply rt_smallInt 6 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 12 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 13 (by decide)) (fitsNum_small 6 (by decide)) (item := encodeScriptNum b.c1) rfl
  apply rt_smallInt 8 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 14 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 15 (by decide)) (fitsNum_small 8 (by decide)) (item := encodeScriptNum b.c0) rfl
  apply rt_smallInt 11 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 16 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 17 (by decide)) (fitsNum_small 11 (by decide)) (item := encodeScriptNum a.c1) rfl
  apply rt_smallInt 14 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 18 (by decide))
  rw [p3b_enc_14]
  apply rt_invoke cert_p3_fn77 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 19 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_77) decode_p3FnBody_77
    ⟨hcfg, htbl, rfl, rfl, rfl, a.c0, b.c1, b.c0, a.c1,
      encodeScriptNum T :: pushP3EF3 c (pushP3EF3 b (pushP3EF3 a r)),
      p3b_canon_fits ha.1, p3b_canon_fits hb.2.1, p3b_canon_fits hb.1, p3b_canon_fits ha.2.1,
      h12a.1, h12a.2, h12b.1, h12b.2, rfl, rfl⟩
  apply rt_smallInt 10 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 20 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 21 (by decide)) (fitsNum_small 10 (by decide)) (item := encodeScriptNum a.c0) rfl
  apply rt_smallInt 3 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 22 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 23 (by decide)) (fitsNum_small 3 (by decide)) (item := encodeScriptNum c.c2) rfl
  apply rt_smallInt 6 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 24 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 25 (by decide)) (fitsNum_small 6 (by decide)) (item := encodeScriptNum c.c0) rfl
  apply rt_smallInt 11 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 26 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 27 (by decide)) (fitsNum_small 11 (by decide)) (item := encodeScriptNum a.c2) rfl
  apply rt_smallInt 14 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 28 (by decide))
  rw [p3b_enc_14]
  apply rt_invoke cert_p3_fn77 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 29 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_77) decode_p3FnBody_77
    ⟨hcfg, htbl, rfl, rfl, rfl, a.c0, c.c2, c.c0, a.c2,
      encodeScriptNum m12 :: encodeScriptNum T :: pushP3EF3 c (pushP3EF3 b (pushP3EF3 a r)),
      p3b_canon_fits ha.1, p3b_canon_fits hc.2.2, p3b_canon_fits hc.1, p3b_canon_fits ha.2.2,
      h13a.1, h13a.2, h13b.1, h13b.2, rfl, rfl⟩
  apply rt_smallInt 7 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 30 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 31 (by decide)) (fitsNum_small 7 (by decide)) (item := encodeScriptNum b.c1) rfl
  apply rt_smallInt 4 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 32 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 33 (by decide)) (fitsNum_small 4 (by decide)) (item := encodeScriptNum c.c2) rfl
  apply rt_smallInt 6 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 34 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 35 (by decide)) (fitsNum_small 6 (by decide)) (item := encodeScriptNum c.c1) rfl
  apply rt_smallInt 9 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 36 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 37 (by decide)) (fitsNum_small 9 (by decide)) (item := encodeScriptNum b.c2) rfl
  apply rt_smallInt 14 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 38 (by decide))
  rw [p3b_enc_14]
  apply rt_invoke cert_p3_fn77 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c0 39 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_77) decode_p3FnBody_77
    ⟨hcfg, htbl, rfl, rfl, rfl, b.c1, c.c2, c.c1, b.c2,
      encodeScriptNum m13 :: encodeScriptNum m12 :: encodeScriptNum T :: pushP3EF3 c (pushP3EF3 b (pushP3EF3 a r)),
      p3b_canon_fits hb.2.1, p3b_canon_fits hc.2.2, p3b_canon_fits hc.2.1, p3b_canon_fits hb.2.2,
      h23a.1, h23a.2, h23b.1, h23b.2, rfl, rfl⟩
  apply rt_rot hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 0 (by decide))
  apply rt_rot hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 1 (by decide))
  apply rt_push (.direct 1) p3FnId_63 hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 2 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn63 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 3 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_63) decode_p3FnBody_63
    ⟨hcfg, rfl, rfl, rfl, m23, m12, m13,
      encodeScriptNum T :: pushP3EF3 c (pushP3EF3 b (pushP3EF3 a r)),
      p3b_canon_fits p3b_fpSub_canon, p3b_canon_fits p3b_fpSub_canon, p3b_canon_fits p3b_fpSub_canon,
      hS.1, hS.2.1, hS.2.2, rfl, rfl⟩
  exact runsTo_refl _

private theorem p3_fn5_segB (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (a b c : P3EF3) (S m23 T : Int) (r : List ByteArray)
    (ha : a.canonical) (hb : b.canonical) (hc : c.canonical) (hm23 : FpCanon m23) :
    let m12_bc := fpSub (fpMul a.c1 b.c2) (fpMul b.c1 a.c2)
    let m12_ac := fpSub (fpMul a.c1 c.c2) (fpMul c.c1 a.c2)
    let N := fpSub (fpMul a.c0 m23 + fpMul c.c0 m12_bc) (fpMul b.c0 m12_ac)
    RunsTo 101
      { ops := p3FnOps_5, ip := 44, codeSep := cs,
        stack := encodeScriptNum S :: encodeScriptNum m23 :: encodeScriptNum T ::
                 pushP3EF3 c (pushP3EF3 b (pushP3EF3 a r)),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_5, ip := 85, codeSep := cs,
        stack := encodeScriptNum N :: encodeScriptNum S :: encodeScriptNum T :: pushP3EF3 a r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let m12_bc := fpSub (fpMul a.c1 b.c2) (fpMul b.c1 a.c2)
  let m12_ac := fpSub (fpMul a.c1 c.c2) (fpMul c.c1 a.c2)
  have hm0 := p3b_mul_canon_fits ha.1 hm23
  have hbc1 := p3b_mul_canon_fits ha.2.1 hb.2.2
  have hbc2 := p3b_mul_canon_fits hb.2.1 ha.2.2
  have hm1 := p3b_mul_canon_fits hc.1 (p3b_fpSub_canon (a := fpMul a.c1 b.c2) (b := fpMul b.c1 a.c2))
  have hac1 := p3b_mul_canon_fits ha.2.1 hc.2.2
  have hac2 := p3b_mul_canon_fits hc.2.1 ha.2.2
  have hm2 := p3b_mul_canon_fits hb.1 (p3b_fpSub_canon (a := fpMul a.c1 c.c2) (b := fpMul c.c1 a.c2))
  have hsum := p3b_add_canon_fits (p3b_fpMul_canon (a := a.c0) (b := m23))
    (p3b_fpMul_canon (a := c.c0) (b := m12_bc))
  have hsubN : FitsNum ((fpMul a.c0 m23 + fpMul c.c0 m12_bc) - fpMul b.c0 m12_ac) ∧
      FitsNum ((fpMul a.c0 m23 + fpMul c.c0 m12_bc) - fpMul b.c0 m12_ac + P) ∧
      0 ≤ (fpMul a.c0 m23 + fpMul c.c0 m12_bc) - fpMul b.c0 m12_ac + P := by
    rcases p3b_fpMul_canon (a := a.c0) (b := m23) with ⟨ha00, ha01⟩
    rcases p3b_fpMul_canon (a := c.c0) (b := m12_bc) with ⟨ha10, ha11⟩
    rcases p3b_fpMul_canon (a := b.c0) (b := m12_ac) with ⟨ha20, ha21⟩
    have hP : P < (256 ^ 9 : Int) := by unfold P pGoldilocks; decide
    have h3P : 3 * P < (256 ^ 10 : Int) := by unfold P pGoldilocks; decide
    have h10 : (256 ^ 10 : Nat) < 256 ^ 100 := by
      have : 256 ^ 10 ≤ 256 ^ 99 := Nat.pow_le_pow_right (by decide) (by decide)
      have : 256 ^ 99 < 256 ^ 100 := Nat.pow_lt_pow_right (by decide) (by decide)
      omega
    exact ⟨fitsNum_of_lt_256_pow_100 _ (by omega),
           fitsNum_of_nonneg_lt (by omega) (show _ < (256 ^ 10 : Int) by omega) (by decide), by omega⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 23 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 23 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + 5 + 0)))))))))))))))))))))))))))))))))))))))) = 101)
  apply rt_smallInt 11 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 4 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 5 (by decide)) (fitsNum_small 11 (by decide)) (item := encodeScriptNum a.c0) rfl
  apply rt_rot hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 6 (by decide))
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 7 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 8 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, a.c0, m23,
      encodeScriptNum S :: encodeScriptNum T :: pushP3EF3 c (pushP3EF3 b (pushP3EF3 a r)),
      p3b_canon_fits ha.1, p3b_canon_fits hm23, hm0.1, hm0.2, rfl, rfl⟩
  apply rt_smallInt 10 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 9 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 10 (by decide)) (fitsNum_small 10 (by decide)) (item := encodeScriptNum a.c1) rfl
  apply rt_smallInt 7 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 11 (by decide))
  apply rt_roll hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 12 (by decide)) (fitsNum_small 7 (by decide)) (item := encodeScriptNum b.c2) rfl
  apply rt_smallInt 8 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 13 (by decide))
  apply rt_roll hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 14 (by decide)) (fitsNum_small 8 (by decide)) (item := encodeScriptNum b.c1) rfl
  apply rt_smallInt 10 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 15 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 16 (by decide)) (fitsNum_small 10 (by decide)) (item := encodeScriptNum a.c2) rfl
  apply rt_smallInt 14 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 17 (by decide))
  rw [p3b_enc_14]
  apply rt_invoke cert_p3_fn77 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 18 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_77) decode_p3FnBody_77
    ⟨hcfg, htbl, rfl, rfl, rfl, a.c1, b.c2, b.c1, a.c2,
      encodeScriptNum (fpMul a.c0 m23) :: encodeScriptNum S :: encodeScriptNum T ::
        pushP3EF3 c (encodeScriptNum b.c0 :: pushP3EF3 a r),
      p3b_canon_fits ha.2.1, p3b_canon_fits hb.2.2, p3b_canon_fits hb.2.1, p3b_canon_fits ha.2.2,
      hbc1.1, hbc1.2, hbc2.1, hbc2.2, rfl, rfl⟩
  apply rt_smallInt 6 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 19 (by decide))
  apply rt_roll hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 20 (by decide)) (fitsNum_small 6 (by decide)) (item := encodeScriptNum c.c0) rfl
  apply rt_swap hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 21 (by decide))
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 22 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 23 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, c.c0, m12_bc,
      encodeScriptNum (fpMul a.c0 m23) :: encodeScriptNum S :: encodeScriptNum T ::
        encodeScriptNum c.c2 :: encodeScriptNum c.c1 :: encodeScriptNum b.c0 :: pushP3EF3 a r,
      p3b_canon_fits hc.1, p3b_canon_fits p3b_fpSub_canon, hm1.1, hm1.2, rfl, rfl⟩
  apply rt_smallInt 8 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 24 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 25 (by decide)) (fitsNum_small 8 (by decide)) (item := encodeScriptNum a.c1) rfl
  apply rt_smallInt 5 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 26 (by decide))
  apply rt_roll hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 27 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum c.c2) rfl
  apply rt_smallInt 6 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 28 (by decide))
  apply rt_roll hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 29 (by decide)) (fitsNum_small 6 (by decide)) (item := encodeScriptNum c.c1) rfl
  apply rt_smallInt 8 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 30 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 31 (by decide)) (fitsNum_small 8 (by decide)) (item := encodeScriptNum a.c2) rfl
  apply rt_smallInt 14 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 32 (by decide))
  rw [p3b_enc_14]
  apply rt_invoke cert_p3_fn77 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 33 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_77) decode_p3FnBody_77
    ⟨hcfg, htbl, rfl, rfl, rfl, a.c1, c.c2, c.c1, a.c2,
      encodeScriptNum (fpMul c.c0 m12_bc) :: encodeScriptNum (fpMul a.c0 m23) ::
        encodeScriptNum S :: encodeScriptNum T :: encodeScriptNum b.c0 :: pushP3EF3 a r,
      p3b_canon_fits ha.2.1, p3b_canon_fits hc.2.2, p3b_canon_fits hc.2.1, p3b_canon_fits ha.2.2,
      hac1.1, hac1.2, hac2.1, hac2.2, rfl, rfl⟩
  apply rt_smallInt 5 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 34 (by decide))
  apply rt_roll hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 35 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum b.c0) rfl
  apply rt_swap hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 36 (by decide))
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 37 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 38 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, b.c0, m12_ac,
      encodeScriptNum (fpMul c.c0 m12_bc) :: encodeScriptNum (fpMul a.c0 m23) ::
        encodeScriptNum S :: encodeScriptNum T :: pushP3EF3 a r,
      p3b_canon_fits hb.1, p3b_canon_fits p3b_fpSub_canon, hm2.1, hm2.2, rfl, rfl⟩
  apply rt_rot hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c1 39 (by decide))
  apply rt_rot hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 0 (by decide))
  apply rt_add hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 1 (by decide))
    (p3b_canon_fits p3b_fpMul_canon) (p3b_canon_fits p3b_fpMul_canon) hsum.1
  apply rt_swap hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 2 (by decide))
  apply rt_smallInt 3 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 3 (by decide))
  rw [p3b_enc_3]
  apply rt_invoke cert_p3_fn41 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 4 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_41) decode_p3FnBody_41
    ⟨hcfg, rfl, rfl, rfl, fpMul a.c0 m23 + fpMul c.c0 m12_bc, fpMul b.c0 m12_ac,
      encodeScriptNum S :: encodeScriptNum T :: pushP3EF3 a r,
      hsum.1, p3b_canon_fits p3b_fpMul_canon, hsubN.1, hsubN.2.1, hsubN.2.2, rfl, rfl⟩
  exact runsTo_refl _

private theorem p3_fn5_segC (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (a : P3EF3) (N S T : Int) (r : List ByteArray)
    (ha : a.canonical) (hS : FpCanon S) (hT : FpCanon T) :
    let d := P3EF3.sub (P3EF3.sq a) (P3EF3.scale a T)
    RunsTo 173
      { ops := p3FnOps_5, ip := 85, codeSep := cs,
        stack := encodeScriptNum N :: encodeScriptNum S :: encodeScriptNum T :: pushP3EF3 a r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_5, ip := p3FnOps_5.size, codeSep := cs,
        stack := pushP3EF3 ⟨fpAdd d.c0 S, d.c1, d.c2⟩
                   (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum (fpSub a.c0 T) ::
                    encodeScriptNum N :: encodeScriptNum S :: encodeScriptNum T :: r),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let sqA := P3EF3.sq a
  let scA := P3EF3.scale a T
  let d := P3EF3.sub sqA scA
  have hsubT := p3b_sub_canon_fits ha.1 hT
  have hmT0 := p3b_mul_canon_fits ha.1 hT
  have hmT1 := p3b_mul_canon_fits ha.2.1 hT
  have hmT2 := p3b_mul_canon_fits ha.2.2 hT
  have hsqCan : sqA.canonical := p3b_ef3_sq_canon
  have hscCan : scA.canonical := p3b_ef3_scale_canon
  have hs0 := p3b_sub2P_canon_fits hsqCan.1 hscCan.1
  have hs1 := p3b_sub2P_canon_fits hsqCan.2.1 hscCan.2.1
  have hs2 := p3b_sub2P_canon_fits hsqCan.2.2 hscCan.2.2
  have hdCan : d.canonical := p3b_ef3_sub_canon
  have hadS := p3b_add_canon_fits hdCan.1 hS
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + 5 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 73 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 33 + (1 + (1 + (1 + (1 + 4 + (1 + (1 + 0))))))))))))))))))))))))))))))))))) = 173)
  apply rt_smallInt 5 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 5 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 6 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum a.c0) rfl
  apply rt_smallInt 3 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 7 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 8 (by decide)) (fitsNum_small 3 (by decide)) (item := encodeScriptNum T) rfl
  apply rt_smallInt 3 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 9 (by decide))
  rw [p3b_enc_3]
  apply rt_invoke cert_p3_fn41 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 10 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_41) decode_p3FnBody_41
    ⟨hcfg, rfl, rfl, rfl, a.c0, T,
      encodeScriptNum N :: encodeScriptNum S :: encodeScriptNum T :: pushP3EF3 a r,
      p3b_canon_fits ha.1, p3b_canon_fits hT, hsubT.1, hsubT.2.1, hsubT.2.2, rfl, rfl⟩
  apply rt_smallInt 5 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 11 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 12 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum a.c1) rfl
  apply rt_smallInt 5 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 13 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 14 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum a.c2) rfl
  apply rt_smallInt 8 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 15 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 16 (by decide)) (fitsNum_small 8 (by decide)) (item := encodeScriptNum a.c0) rfl
  apply rt_smallInt 8 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 17 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 18 (by decide)) (fitsNum_small 8 (by decide)) (item := encodeScriptNum a.c1) rfl
  apply rt_smallInt 8 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 19 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 20 (by decide)) (fitsNum_small 8 (by decide)) (item := encodeScriptNum a.c2) rfl
  apply rt_smallInt 5 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 21 (by decide))
  rw [p3b_enc_5]
  apply rt_invoke cert_p3_fn100 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 22 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_100) decode_p3FnBody_100
    ⟨hcfg, htbl, rfl, rfl, rfl, a,
      encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum (fpSub a.c0 T) ::
        encodeScriptNum N :: encodeScriptNum S :: encodeScriptNum T :: pushP3EF3 a r,
      ha, rfl, rfl⟩
  apply rt_smallInt 11 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 23 (by decide))
  apply rt_roll hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 24 (by decide)) (fitsNum_small 11 (by decide)) (item := encodeScriptNum a.c0) rfl
  apply rt_smallInt 11 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 25 (by decide))
  apply rt_roll hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 26 (by decide)) (fitsNum_small 11 (by decide)) (item := encodeScriptNum a.c1) rfl
  apply rt_smallInt 11 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 27 (by decide))
  apply rt_roll hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 28 (by decide)) (fitsNum_small 11 (by decide)) (item := encodeScriptNum a.c2) rfl
  apply rt_smallInt 11 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 29 (by decide))
  apply rt_pick hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 30 (by decide)) (fitsNum_small 11 (by decide)) (item := encodeScriptNum T) rfl
  apply rt_smallInt 9 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 31 (by decide))
  rw [p3b_enc_9]
  apply rt_invoke cert_p3_fn101 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 32 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_101) decode_p3FnBody_101
    ⟨hcfg, htbl, rfl, rfl, rfl, a, T,
      pushP3EF3 sqA (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum (fpSub a.c0 T) ::
        encodeScriptNum N :: encodeScriptNum S :: encodeScriptNum T :: r),
      p3b_canon_fits ha.1, p3b_canon_fits ha.2.1, p3b_canon_fits ha.2.2, p3b_canon_fits hT,
      hmT0.1, hmT1.1, hmT2.1, hmT0.2, hmT1.2, hmT2.2, rfl, rfl⟩
  apply rt_push (.direct 1) p3FnId_54 hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 33 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn54 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 34 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_54) decode_p3FnBody_54
    ⟨hcfg, htbl, rfl, rfl, rfl, sqA, scA,
      encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum (fpSub a.c0 T) ::
        encodeScriptNum N :: encodeScriptNum S :: encodeScriptNum T :: r,
      p3b_canon_fits hsqCan.1, p3b_canon_fits hsqCan.2.1, p3b_canon_fits hsqCan.2.2,
      p3b_canon_fits hscCan.1, p3b_canon_fits hscCan.2.1, p3b_canon_fits hscCan.2.2,
      hs0.1, hs0.2.1, hs0.2.2, hs1.1, hs1.2.1, hs1.2.2, hs2.1, hs2.2.1, hs2.2.2, rfl, rfl⟩
  apply rt_rot hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 35 (by decide))
  apply rt_smallInt 7 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 36 (by decide))
  apply rt_push (.direct 1) p3FnId_67 hcfg hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 37 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn67 hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 38 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_67) decode_p3FnBody_67
    ⟨hcfg, rfl, rfl, rfl, 7, d.c0, S,
      encodeScriptNum d.c2 :: encodeScriptNum d.c1 ::
      encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum (fpSub a.c0 T) ::
      encodeScriptNum N :: encodeScriptNum S :: encodeScriptNum T :: r,
      by decide, rfl, p3b_canon_fits hdCan.1, p3b_canon_fits hS, hadS.1, hadS.2, rfl, rfl⟩
  apply rt_rot hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c2 39 (by decide))
  apply rt_rot hact (p3_fn5_lt _ (by decide)) (p3Fn5_op_c3 0 (by decide))
  rw [p3FnOps_5_size]
  exact runsTo_refl _

/-- **Certified `fn[5]` (`id=0x2c`, 433 steps):** computes the Cayley-Hamilton characteristic
    polynomial `(T, S, N)` and adjugate `adj = a^2 - T*a + S` for any canonical `a : P3EF3`. -/
theorem cert_p3_fn5 :
    FnSpec p3FnOps_5 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 433 ∧
      ∃ (a : P3EF3) (r : List ByteArray),
        a.canonical ∧
        sin = pushP3EF3 a r ∧
        let cp := p3CharPoly a
        sout = pushP3EF3 cp.adj
                 (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum (fpSub a.c0 cp.trace) ::
                  encodeScriptNum cp.norm :: encodeScriptNum cp.minorSum :: encodeScriptNum cp.trace :: r)) := by
  intro tx i cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, a, r, ha, rfl, rfl⟩
  let b := P3EF3.mulX a
  let c := P3EF3.mulX b
  let T := (a.c0 + b.c1 + c.c2) % P
  let m12 := fpSub (fpMul a.c0 b.c1) (fpMul b.c0 a.c1)
  let m13 := fpSub (fpMul a.c0 c.c2) (fpMul c.c0 a.c2)
  let m23 := fpSub (fpMul b.c1 c.c2) (fpMul c.c1 b.c2)
  let S := (m12 + m13 + m23) % P
  let m12_bc := fpSub (fpMul a.c1 b.c2) (fpMul b.c1 a.c2)
  let m12_ac := fpSub (fpMul a.c1 c.c2) (fpMul c.c1 a.c2)
  let N := fpSub (fpMul a.c0 m23 + fpMul c.c0 m12_bc) (fpMul b.c0 m12_ac)
  have hb : b.canonical := p3b_ef3_mulX_canon ha
  have hc : c.canonical := p3b_ef3_mulX_canon hb
  have hTCan : FpCanon T :=
    ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide),
     Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩
  have hSCan : FpCanon S :=
    ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide),
     Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩
  have hA := p3_fn5_segA tx i cfg hcfg fnOut htbl altOut cs ctrl hact a ha r
  have hB := p3_fn5_segB tx i cfg hcfg fnOut htbl altOut cs ctrl hact a b c S m23 T r ha hb hc p3b_fpSub_canon
  have hC := p3_fn5_segC tx i cfg hcfg fnOut htbl altOut cs ctrl hact a N S T r ha hSCan hTCan
  exact rt_cast_cost (by decide : 159 + (101 + 173) = 433) (runsTo_trans hA (runsTo_trans hB hC))

end CashVM.Plonky3D28Cert
