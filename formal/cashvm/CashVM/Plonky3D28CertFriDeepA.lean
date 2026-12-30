import CashVM.Plonky3D28CertArith
import CashVM.Plonky3D28CertPack

/-!
# CashVM.Plonky3D28CertFriDeepA

Module E (Part A): **12 / 102** straight-line FRI, DEEP, and vanishing-table
helper functions of `d28-p2-1tx-cap5`:
- `fn[86]` (`0x21`, 9 ops)  — indexed nibble table pick + `fpMul` + `>> 4`
- `fn[72]` (`0x3d`, 12 ops) — `EF3` square-and-multiply step `(y * x, x^2)`
- `fn[50]` (`0x33`, 16 ops) — split 24B `EF3`, unpack via `fn[69]`, multiply by `m`
- `fn[49]` (`0x32`, 17 ops) — accumulate 3rd `EF3` limb, advance `m := m * p`, `cnt - 1`
- `fn[33]` (`0x2b`, 18 ops) — cubic norm / Horner step `y - (((w - z + P) * w + x) % P) * w`
- `fn[46]` (`0x34`, 18 ops) — 4× Goldilocks squaring `y^(2^4) = y^16`
- `fn[38]` (`0x44`, 21 ops) — 1-step packed `EF3` inner product (`acc += u * m; m *= p; cnt - 1`)
- `fn[28]` (`0x46`, 36 ops) — vanishing factor step `(c0+1, c1, c2) * m`, `c^2`, `cnt - 1`
- `fn[27]` (`0x2a`, 37 ops) — 1-step packed `EF3` inner product with parked `z : P3EF3`
- `fn[26]` (`0x40`, 38 ops) — pack `EF3` low limbs `(c0 + c1*2^144 + c2*2^288)` to altStack + `m` step
- `fn[24]` (`0x47`, 40 ops) — pack `EF3` high limbs `(c0*2^432 + c1*2^576 + c2*2^720)` to altStack + `m` step
- `fn[19]` (`0x2f`, 42 ops) — 4-ary packed-26 FRI butterfly fold (3× `fn[13]` + 2× `fn[74]`)

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

namespace CashVM.Plonky3D28Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.Plonky3D28Bytes CashVM.Plonky3D28Spec CashVM.Plonky3D28Decode

/-! ## Local Constants & Arithmetic Helpers -/

/-- Inverse 4th root of unity in Goldilocks (`-2^48 mod P = 18446462594437873665`). -/
def p3Omega4Inv : Int := 18446462594437873665

private theorem p3a_enc_1 : encodeScriptNum (Int.ofNat 1) = p3FnId_12 :=
  encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3a_enc_3 : encodeScriptNum (Int.ofNat 3) = p3FnId_41 :=
  encodeScriptNum_of_pos_bytes 3 [0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3a_enc_5 : encodeScriptNum (Int.ofNat 5) = p3FnId_100 :=
  encodeScriptNum_of_pos_bytes 5 [0x05] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3a_enc_10 : encodeScriptNum (Int.ofNat 10) = p3FnId_96 :=
  encodeScriptNum_of_pos_bytes 10 [0x0a] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3a_enc_11 : encodeScriptNum (Int.ofNat 11) = p3FnId_69 :=
  encodeScriptNum_of_pos_bytes 11 [0x0b] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3a_enc_15 : encodeScriptNum (Int.ofNat 15) = p3FnId_98 :=
  encodeScriptNum_of_pos_bytes 15 [0x0f] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3a_enc_144 : ByteArray.mk #[0x90, 0x00] = encodeScriptNum (Int.ofNat 144) :=
  (encodeScriptNum_of_pos_bytes 144 [0x90] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3a_enc_288 : ByteArray.mk #[0x20, 0x01] = encodeScriptNum (Int.ofNat 288) :=
  (encodeScriptNum_of_pos_bytes 288 [0x20, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3a_enc_432 : ByteArray.mk #[0xb0, 0x01] = encodeScriptNum (Int.ofNat 432) :=
  (encodeScriptNum_of_pos_bytes 432 [0xb0, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3a_enc_576 : ByteArray.mk #[0x40, 0x02] = encodeScriptNum (Int.ofNat 576) :=
  (encodeScriptNum_of_pos_bytes 576 [0x40, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3a_enc_720 : ByteArray.mk #[0xd0, 0x02] = encodeScriptNum (Int.ofNat 720) :=
  (encodeScriptNum_of_pos_bytes 720 [0xd0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3a_enc_omega4Inv :
    ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xfe, 0xff, 0x00] = encodeScriptNum p3Omega4Inv :=
  (encodeScriptNum_of_pos_bytes 18446462594437873665 [0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xfe, 0xff] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem p3_fits_omega4Inv : FitsNum p3Omega4Inv :=
  fitsNum_of_nonneg_lt (show 0 ≤ p3Omega4Inv from by unfold p3Omega4Inv; decide)
    (show p3Omega4Inv < (256 ^ 9 : Int) from by unfold p3Omega4Inv; decide) (by decide)

private theorem p3_fits_P_a : FitsNum P :=
  fitsNum_of_nonneg_lt (show 0 ≤ P from by unfold P pGoldilocks; decide)
    (show P < (256 ^ 9 : Int) from by unfold P pGoldilocks; decide) (by decide)

private theorem p3_canonical_fits {x : Int} (h0 : 0 ≤ x) (hlt : x < P) : FitsNum x :=
  fitsNum_of_nonneg_lt h0 hlt (by unfold P pGoldilocks; decide)

private theorem p3_fpMul_canonical {a b : Int} : 0 ≤ fpMul a b ∧ fpMul a b < P := by
  unfold fpMul
  exact ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide),
         Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩

private theorem p3_fpMul_fits {a b : Int} : FitsNum (fpMul a b) :=
  p3_canonical_fits p3_fpMul_canonical.1 p3_fpMul_canonical.2

private theorem p3_mul_canonical_fits {a b : Int} (ha0 : 0 ≤ a) (ha : a < P) (hb0 : 0 ≤ b) (hb : b < P) :
    FitsNum (a * b) ∧ 0 ≤ a * b := by
  have hnn : 0 ≤ a * b := Int.mul_nonneg ha0 hb0
  have hPpos : (0 : Int) < P := by unfold P pGoldilocks; decide
  have h1 : a * b ≤ a * P := Int.mul_le_mul_of_nonneg_left (by omega) ha0
  have h2 : a * P < P * P := Int.mul_lt_mul_of_pos_right ha hPpos
  have hPP : P * P < (256 ^ 16 : Int) := by unfold P pGoldilocks; decide
  exact ⟨fitsNum_of_nonneg_lt hnn (show a * b < (256 ^ 16 : Int) by omega) (by decide), hnn⟩

private theorem p3_ef3_mul_canonical {a b : P3EF3} : (P3EF3.mul a b).canonical := by
  unfold P3EF3.mul P3EF3.canonical FpCanon
  have hP : (0 : Int) < P := by unfold P pGoldilocks; decide
  exact ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩,
         ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩,
         ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩⟩

private theorem p3_ef3_canonical_fits_c {a : P3EF3} (ha : a.canonical) :
    FitsNum a.c0 ∧ FitsNum a.c1 ∧ FitsNum a.c2 :=
  ⟨p3_canonical_fits ha.1.1 ha.1.2, p3_canonical_fits ha.2.1.1 ha.2.1.2,
   p3_canonical_fits ha.2.2.1 ha.2.2.2⟩

private theorem p3_fdiv_ofNat_a (n s : Nat) :
    Int.fdiv (Int.ofNat n) (Int.ofNat (2 ^ s)) = Int.ofNat (n / 2 ^ s) :=
  (Int.ofNat_fdiv n (2 ^ s)).symm

private theorem p3_tmod_nonneg_a (a b : Int) (ha : 0 ≤ a) : Int.tmod a b = a % b :=
  Int.tmod_eq_emod_of_nonneg ha

/-- 2-ary packed-26 butterfly result from `cert_p3_fn13` (given limbs `d0, d1, d2`). -/
def p3Bf2Val (x y w r0 r1 r2 : Int) (d0 d1 d2 : Nat) : Int :=
  let m0 := Int.ofNat d0 % P
  let m1 := Int.ofNat d1 % P
  let m2 := Int.ofNat d2 % P
  (x + y) + (m2 * r2 + m1 * r1 + m0 * r0) * w

/-- Valid `fn[13]` butterfly inputs `(x, y, w, r0, r1, r2)` with 26-byte limb decomposition `(d0, d1, d2)`. -/
def P3Bf2Valid (x y w r0 r1 r2 : Int) (d0 d1 d2 : Nat) : Prop :=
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
  FitsNum ((x + y) + (m2 * r2 + m1 * r1 + m0 * r0) * w)

/-- Unpacked 3-element `P3EF3` from the first 24 bytes of `bs` (as produced by `fn[69]`). -/
def p3UnpackEF3At0 (bs : ByteArray) : P3EF3 :=
  let b0 := bs.extract 0 24
  let b1 := b0.extract 8 b0.size
  let b2 := b1.extract 8 b1.size
  ⟨decodeScriptNum (b0.extract 0 8 ++ ByteArray.mk #[0]),
   decodeScriptNum (b1.extract 0 8 ++ ByteArray.mk #[0]),
   decodeScriptNum (b2.extract 0 8 ++ ByteArray.mk #[0])⟩

private theorem p3_unpackU64Push_3_gen (b0 : ByteArray) (r : List ByteArray) :
    p3UnpackU64Push b0 3 r =
      encodeScriptNum (decodeScriptNum (((b0.extract 8 b0.size).extract 8 (b0.extract 8 b0.size).size).extract 0 8 ++ ByteArray.mk #[0])) ::
      encodeScriptNum (decodeScriptNum ((b0.extract 8 b0.size).extract 0 8 ++ ByteArray.mk #[0])) ::
      encodeScriptNum (decodeScriptNum (b0.extract 0 8 ++ ByteArray.mk #[0])) :: r := by
  let v0 := encodeScriptNum (decodeScriptNum (b0.extract 0 8 ++ ByteArray.mk #[0]))
  let b1 := b0.extract 8 b0.size
  let v1 := encodeScriptNum (decodeScriptNum (b1.extract 0 8 ++ ByteArray.mk #[0]))
  let b2 := b1.extract 8 b1.size
  let v2 := encodeScriptNum (decodeScriptNum (b2.extract 0 8 ++ ByteArray.mk #[0]))
  let b3 := b2.extract 8 b2.size
  have h1 := p3UnpackU64Push.eq_2 b0 r 2
  have h2 := p3UnpackU64Push.eq_2 b1 (v0 :: r) 1
  have h3 := p3UnpackU64Push.eq_2 b2 (v1 :: v0 :: r) 0
  have h4 := p3UnpackU64Push.eq_1 b3 (v2 :: v1 :: v0 :: r)
  exact ((h1.trans h2).trans h3).trans h4

private theorem p3_unpackU64Push_3_eq (bs : ByteArray) (r : List ByteArray) :
    p3UnpackU64Push (bs.extract 0 24) 3 r = pushP3EF3 (p3UnpackEF3At0 bs) r := by
  unfold pushP3EF3 p3UnpackEF3At0
  dsimp only
  exact p3_unpackU64Push_3_gen (bs.extract 0 24) r

/-! ## `fn[86]` (`0x21`, 9 ops, cost 12): Indexed Nibble Table Lookup & Multiply -/

/-- **Certified `fn[86]` (`id=0x21`, 12 steps):** computes `k = base - idx`, picks `v` from depth `k`
    in `(acc :: r :: tail)`, multiplies `r * v mod P`, and shifts `acc >> 4`. -/
theorem cert_p3_fn86 :
    FnSpec p3FnOps_86 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 12 ∧
      ∃ (base idx acc : Nat) (x v : Int) (tail : List ByteArray),
        idx ≤ base ∧ base < 256 ^ 9 ∧ acc < 256 ^ 9 ∧
        (encodeScriptNum (Int.ofNat acc) :: encodeScriptNum x :: tail)[base - idx]? = some (encodeScriptNum v) ∧
        FitsNum x ∧ FitsNum v ∧ FitsNum (v * x) ∧ 0 ≤ v * x ∧
        sin = encodeScriptNum (Int.ofNat base) :: encodeScriptNum (Int.ofNat idx) ::
              encodeScriptNum (Int.ofNat acc) :: encodeScriptNum x :: tail ∧
        sout = encodeScriptNum (Int.ofNat (acc / 16)) :: encodeScriptNum (fpMul v x) :: tail) := by
  intro tx i cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, base, idx, acc, x, v, tail,
    hle, hbase, hacc, hpick, hx, hv, hvx, hnn, rfl, rfl⟩
  have hsub : Int.ofNat base - Int.ofNat idx = Int.ofNat (base - idx) := by
    simp only [Int.ofNat_eq_natCast]; omega
  have hlt10 : 256 ^ 9 < 256 ^ 10 := by decide
  have hfitBase : FitsNum (Int.ofNat base) := fitsNum_small base (by omega)
  have hfitIdx : FitsNum (Int.ofNat idx) := fitsNum_small idx (by omega)
  have hfitDiff : FitsNum (Int.ofNat (base - idx)) := fitsNum_small (base - idx) (by omega)
  have hfitAcc : FitsNum (Int.ofNat acc) := fitsNum_small acc (by omega)
  have hfitDiv : FitsNum (Int.ofNat (acc / 16)) := fitsNum_small (acc / 16) (by omega)
  have hdivEq : Int.fdiv (Int.ofNat acc) (Int.ofNat (2 ^ 4)) = Int.ofNat (acc / 16) := by
    simpa using p3_fdiv_ofNat_a acc 4
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + 0)))))))) = 12)
  apply rt_swap hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl hfitBase hfitIdx (by rw [hsub]; exact hfitDiff)
  rw [hsub]
  apply rt_pick hcfg hact (by decide) rfl hfitDiff hpick
  apply rt_rot hact (by decide) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, v, x, encodeScriptNum (Int.ofNat acc) :: tail, hv, hx, hvx, hnn, rfl, rfl⟩
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_rshift hcfg hact (by decide) rfl hfitAcc (fitsNum_small 4 (by decide)) (Int.natCast_nonneg acc)
    (by rw [hdivEq]; exact hfitDiv)
  rw [hdivEq]
  exact runsTo_refl _

/-! ## `fn[72]` (`0x3d`, 12 ops, cost 154): `EF3` Square-and-Multiply Step -/

/-- **Certified `fn[72]` (`id=0x3d`, 154 steps):** given `x, y : P3EF3`, returns `(y * x, x^2)`. -/
theorem cert_p3_fn72 :
    FnSpec p3FnOps_72 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 154 ∧
      ∃ (x y : P3EF3) (r : List ByteArray),
        x.canonical ∧ y.canonical ∧
        sin = pushP3EF3 y (pushP3EF3 x r) ∧
        sout = pushP3EF3 (P3EF3.sq x) (pushP3EF3 (P3EF3.mul y x) r)) := by
  intro tx i cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, x, y, r, hx, hy, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 63 + (1 + (1 + 6 + (1 + (1 + 73 + 0))))))))))) = 154)
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) (item := encodeScriptNum x.c0) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) (item := encodeScriptNum x.c1) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) (item := encodeScriptNum x.c2) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  rw [p3a_enc_1]
  apply rt_invoke cert_p3_fn12 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
    ⟨hcfg, rfl, rfl, rfl, y, x, pushP3EF3 x r, hy, hx, rfl, rfl⟩
  apply rt_smallInt 10 hact (by decide) rfl
  rw [p3a_enc_10]
  apply rt_invoke cert_p3_fn96 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_96) decode_p3FnBody_96
    ⟨hcfg, rfl, rfl, rfl,
      encodeScriptNum (P3EF3.mul y x).c2, encodeScriptNum (P3EF3.mul y x).c1, encodeScriptNum (P3EF3.mul y x).c0,
      encodeScriptNum x.c2, encodeScriptNum x.c1, encodeScriptNum x.c0, r, rfl, rfl⟩
  apply rt_smallInt 5 hact (by decide) rfl
  rw [p3a_enc_5]
  apply rt_invoke cert_p3_fn100 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_100) decode_p3FnBody_100
    ⟨hcfg, htbl, rfl, rfl, rfl, x, pushP3EF3 (P3EF3.mul y x) r, hx, rfl, rfl⟩
  exact runsTo_refl _

/-! ## `fn[50]` (`0x33`, 16 ops, cost 117): Split 24B `EF3`, Unpack & Multiply by `m` -/

/-- **Certified `fn[50]` (`id=0x33`, 117 steps):** splits the leading 24 bytes off `bs`,
    unpacks 3 LE `u64`s into `u : P3EF3` via `fn[69]`, and multiplies `m * u` via `fn[12]`. -/
theorem cert_p3_fn50 :
    FnSpec p3FnOps_50 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 117 ∧
      ∃ (cnt : ByteArray) (bs : ByteArray) (p m : P3EF3) (r : List ByteArray),
        24 ≤ bs.size ∧ (p3UnpackEF3At0 bs).canonical ∧ m.canonical ∧
        sin = cnt :: bs :: pushP3EF3 p (pushP3EF3 m r) ∧
        sout = pushP3EF3 (P3EF3.mul m (p3UnpackEF3At0 bs))
                 (bs.extract 24 bs.size :: cnt :: pushP3EF3 p (pushP3EF3 m r))) := by
  intro tx i cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, cnt, bs, p, m, r, h24, huCan, hmCan, rfl, rfl⟩
  have hb0Sz : (bs.extract 0 24).size = 8 * 3 := by
    rw [ba_size_extract _ _ _ (by decide)]; omega
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + 32 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 6 + (1 + (1 + 63 + 0))))))))))))))) = 117)
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_24]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 24 (by decide)) (by change 24 ≤ bs.size; exact h24)
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 11 hact (by decide) rfl
  rw [p3a_enc_11]
  apply rt_invoke cert_p3_fn69 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_69) decode_p3FnBody_69
    ⟨hcfg, rfl, rfl, 3, bs.extract 0 24, bs.extract 24 bs.size :: cnt :: pushP3EF3 p (pushP3EF3 m r),
      by decide, by decide, hb0Sz, rfl, rfl, rfl⟩
  rw [p3_unpackU64Push_3_eq]
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) (item := encodeScriptNum m.c0) rfl
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) (item := encodeScriptNum m.c1) rfl
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) (item := encodeScriptNum m.c2) rfl
  apply rt_smallInt 10 hact (by decide) rfl
  rw [p3a_enc_10]
  apply rt_invoke cert_p3_fn96 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_96) decode_p3FnBody_96
    ⟨hcfg, rfl, rfl, rfl,
      encodeScriptNum m.c2, encodeScriptNum m.c1, encodeScriptNum m.c0,
      encodeScriptNum (p3UnpackEF3At0 bs).c2, encodeScriptNum (p3UnpackEF3At0 bs).c1, encodeScriptNum (p3UnpackEF3At0 bs).c0,
      bs.extract 24 bs.size :: cnt :: pushP3EF3 p (pushP3EF3 m r), rfl, rfl⟩
  apply rt_smallInt 1 hact (by decide) rfl
  rw [p3a_enc_1]
  apply rt_invoke cert_p3_fn12 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
    ⟨hcfg, rfl, rfl, rfl, m, p3UnpackEF3At0 bs,
      bs.extract 24 bs.size :: cnt :: pushP3EF3 p (pushP3EF3 m r), hmCan, huCan, rfl, rfl⟩
  exact runsTo_refl _

/-! ## `fn[49]` (`0x32`, 17 ops, cost 86): Accumulate 3rd Limb & Advance Power -/

/-- **Certified `fn[49]` (`id=0x32`, 86 steps):** rolls `acc2` from depth `k`, adds `prod2`,
    brings `m` to top via `fn[98]`, multiplies `m * p`, rolls `cnt` and decrements `cnt - 1`. -/
theorem cert_p3_fn49 :
    FnSpec p3FnOps_49 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 86 ∧
      ∃ (k : Nat) (acc2 prod2 : Int) (s0 s1 bsRem : ByteArray) (cnt : Int) (p m : P3EF3)
        (mid rest : List ByteArray),
        k < 256 ^ 10 ∧
        removeAt k (s0 :: s1 :: encodeScriptNum prod2 :: bsRem :: encodeScriptNum cnt ::
          pushP3EF3 p (pushP3EF3 m mid)) =
          some (encodeScriptNum acc2,
            s0 :: s1 :: encodeScriptNum prod2 :: bsRem :: encodeScriptNum cnt ::
            pushP3EF3 p (pushP3EF3 m rest)) ∧
        FitsNum acc2 ∧ FitsNum prod2 ∧ FitsNum (acc2 + prod2) ∧
        FitsNum cnt ∧ FitsNum (cnt - 1) ∧
        m.canonical ∧ p.canonical ∧
        sin = encodeScriptNum (Int.ofNat k) :: s0 :: s1 :: encodeScriptNum prod2 :: bsRem ::
              encodeScriptNum cnt :: pushP3EF3 p (pushP3EF3 m mid) ∧
        sout = encodeScriptNum (cnt - 1) :: pushP3EF3 (P3EF3.mul m p)
                 (encodeScriptNum (acc2 + prod2) :: s0 :: s1 :: bsRem :: pushP3EF3 p rest)) := by
  intro tx i cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, k, acc2, prod2, s0, s1, bsRem, cnt, p, m, mid, rest,
    hkLt, hremK, hacc2, hprod2, hsum, hcnt, hcnt1, hmCan, hpCan, rfl, rfl⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + 6 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 63 + (1 + (1 + (1 + 0)))))))))))))))) = 86)
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small k hkLt) hremK
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum prod2) rfl
  apply rt_add hcfg hact (by decide) rfl hacc2 hprod2 hsum
  apply rt_smallInt 15 hact (by decide) rfl
  rw [p3a_enc_15]
  apply rt_invoke cert_p3_fn98 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_98) decode_p3FnBody_98
    ⟨hcfg, rfl, rfl, rfl,
      encodeScriptNum (acc2 + prod2), s0, s1, bsRem, encodeScriptNum cnt,
      encodeScriptNum p.c2, encodeScriptNum p.c1, encodeScriptNum p.c0,
      encodeScriptNum m.c2, encodeScriptNum m.c1, encodeScriptNum m.c0, rest, rfl, rfl⟩
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) (item := encodeScriptNum p.c0) rfl
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) (item := encodeScriptNum p.c1) rfl
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) (item := encodeScriptNum p.c2) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  rw [p3a_enc_1]
  apply rt_invoke cert_p3_fn12 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
    ⟨hcfg, rfl, rfl, rfl, m, p,
      encodeScriptNum (acc2 + prod2) :: s0 :: s1 :: bsRem :: encodeScriptNum cnt :: pushP3EF3 p rest,
      hmCan, hpCan, rfl, rfl⟩
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) (item := encodeScriptNum cnt) rfl
  apply rt_1sub hcfg hact (by decide) rfl hcnt hcnt1
  exact runsTo_refl _

/-! ## `fn[33]` (`0x2b`, 18 ops, cost 29): Cubic Norm / Horner Step -/

/-- **Certified `fn[33]` (`id=0x2b`, 29 steps):** computes
    `fpSub y (fpMul (((w - z + P) * w + x) % P) w)` from `y :: x :: z :: w :: r`. -/
theorem cert_p3_fn33 :
    FnSpec p3FnOps_33 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 29 ∧
      ∃ (w z x y : Int) (r : List ByteArray),
        FitsNum w ∧ FitsNum z ∧ FitsNum x ∧ FitsNum y ∧
        FitsNum (w - z) ∧ FitsNum (w - z + P) ∧
        FitsNum ((w - z + P) * w) ∧ FitsNum ((w - z + P) * w + x) ∧
        0 ≤ (w - z + P) * w + x ∧
        let t := ((w - z + P) * w + x) % P
        FitsNum (t * w) ∧ 0 ≤ t * w ∧
        FitsNum (y - fpMul t w) ∧ FitsNum (y - fpMul t w + P) ∧ 0 ≤ y - fpMul t w + P ∧
        sin = encodeScriptNum y :: encodeScriptNum x :: encodeScriptNum z :: encodeScriptNum w :: r ∧
        sout = encodeScriptNum (fpSub y (fpMul t w)) :: r) := by
  intro tx i cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, w, z, x, y, r,
    hw, hz, hx, hy, hwz, hwzP, hmul, hadd, hnnAdd, htw, hnnTw, hsub, hsubP, hnnSubP, rfl, rfl⟩
  let t := ((w - z + P) * w + x) % P
  have htMod : Int.tmod ((w - z + P) * w + x) P = t := p3_tmod_nonneg_a _ P hnnAdd
  have htCan : 0 ≤ t ∧ t < P :=
    ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide),
     Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩
  have hfitT : FitsNum t := p3_canonical_fits htCan.1 htCan.2
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + 5 + 0))))))))))))))))) = 29)
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum w) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_push (.direct 1) p3FnId_70 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn70 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_70) decode_p3FnBody_70
    ⟨hcfg, rfl, rfl, rfl, 2, w, z,
      encodeScriptNum y :: encodeScriptNum x :: encodeScriptNum z :: encodeScriptNum w :: r,
      encodeScriptNum y :: encodeScriptNum x :: encodeScriptNum w :: r,
      by decide, rfl, hw, hz, hwz, rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl hwz p3_fits_P_a hwzP
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum w) rfl
  apply rt_mul hcfg hact (by decide) rfl hwzP hw hmul
  apply rt_rot hact (by decide) rfl
  apply rt_add hcfg hact (by decide) rfl hmul hx hadd
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_mod hcfg hact (by decide) rfl hadd p3_fits_P_a (by unfold P pGoldilocks; decide)
    (by rw [htMod]; exact hfitT)
  rw [htMod]
  apply rt_rot hact (by decide) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, t, w, encodeScriptNum y :: r, hfitT, hw, htw, hnnTw, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  rw [p3a_enc_3]
  apply rt_invoke cert_p3_fn41 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_41) decode_p3FnBody_41
    ⟨hcfg, rfl, rfl, rfl, y, fpMul t w, r, hy, p3_fpMul_fits, hsub, hsubP, hnnSubP, rfl, rfl⟩
  exact runsTo_refl _

/-! ## `fn[46]` (`0x34`, 18 ops, cost 30): 4× Goldilocks Squaring (`y^16`) -/

/-- 4-fold Goldilocks squaring `y -> y^2 -> y^4 -> y^8 -> y^16`. -/
def p3Pow16 (y : Int) : Int :=
  let y2 := fpMul y y
  let y4 := fpMul y2 y2
  let y8 := fpMul y4 y4
  fpMul y8 y8

/-- **Certified `fn[46]` (`id=0x34`, 30 steps):** lifts `y` from depth 4 and computes `y^16 mod P`. -/
theorem cert_p3_fn46 :
    FnSpec p3FnOps_46 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 30 ∧
      ∃ (y : Int) (s0 s1 s2 s3 : ByteArray) (r : List ByteArray),
        FitsNum y ∧ FitsNum (y * y) ∧ 0 ≤ y * y ∧
        sin = s0 :: s1 :: s2 :: s3 :: encodeScriptNum y :: r ∧
        sout = encodeScriptNum (p3Pow16 y) :: s0 :: s1 :: s2 :: s3 :: r) := by
  intro tx i cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, y, s0, s1, s2, s3, r, hy, hyy, hnn, rfl, rfl⟩
  let y2 := fpMul y y
  let y4 := fpMul y2 y2
  let y8 := fpMul y4 y4
  have hy2 := p3_mul_canonical_fits p3_fpMul_canonical.1 p3_fpMul_canonical.2 p3_fpMul_canonical.1 p3_fpMul_canonical.2 (a := y2) (b := y2)
  have hy4 := p3_mul_canonical_fits p3_fpMul_canonical.1 p3_fpMul_canonical.2 p3_fpMul_canonical.1 p3_fpMul_canonical.2 (a := y4) (b := y4)
  have hy8 := p3_mul_canonical_fits p3_fpMul_canonical.1 p3_fpMul_canonical.2 p3_fpMul_canonical.1 p3_fpMul_canonical.2 (a := y8) (b := y8)
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + 3 + 0))))))))))))))))) = 30)
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) (item := encodeScriptNum y) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) (item := encodeScriptNum y) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, y, y, s0 :: s1 :: s2 :: s3 :: r, hy, hy, hyy, hnn, rfl, rfl⟩
  apply rt_dup hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, y2, y2, s0 :: s1 :: s2 :: s3 :: r, p3_fpMul_fits, p3_fpMul_fits, hy2.1, hy2.2, rfl, rfl⟩
  apply rt_dup hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, y4, y4, s0 :: s1 :: s2 :: s3 :: r, p3_fpMul_fits, p3_fpMul_fits, hy4.1, hy4.2, rfl, rfl⟩
  apply rt_dup hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, y8, y8, s0 :: s1 :: s2 :: s3 :: r, p3_fpMul_fits, p3_fpMul_fits, hy8.1, hy8.2, rfl, rfl⟩
  exact runsTo_refl _

/-! ## `fn[38]` (`0x44`, 21 ops, cost 230): 1-Step Unreduced `EF3` Opening Accumulator -/

/-- **Certified `fn[38]` (`id=0x44`, 230 steps):** consumes 24B from `bs`, adds `m * u` componentwise
    to `acc` (unreduced), updates `m := m * p`, and decrements `cnt := cnt - 1`. -/
theorem cert_p3_fn38 :
    FnSpec p3FnOps_38 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 230 ∧
      ∃ (cnt : Int) (bs : ByteArray) (p m acc : P3EF3) (r : List ByteArray),
        24 ≤ bs.size ∧ (p3UnpackEF3At0 bs).canonical ∧ p.canonical ∧ m.canonical ∧
        FitsNum cnt ∧ FitsNum (cnt - 1) ∧
        let prod := P3EF3.mul m (p3UnpackEF3At0 bs)
        FitsNum acc.c0 ∧ FitsNum acc.c1 ∧ FitsNum acc.c2 ∧
        FitsNum (acc.c0 + prod.c0) ∧ FitsNum (acc.c1 + prod.c1) ∧ FitsNum (acc.c2 + prod.c2) ∧
        sin = encodeScriptNum cnt :: bs :: pushP3EF3 p (pushP3EF3 m (pushP3EF3 acc r)) ∧
        sout = encodeScriptNum (cnt - 1) :: bs.extract 24 bs.size ::
               pushP3EF3 p (pushP3EF3 (P3EF3.mul m p)
                 (pushP3EF3 ⟨acc.c0 + prod.c0, acc.c1 + prod.c1, acc.c2 + prod.c2⟩ r))) := by
  intro tx i cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, cnt, bs, p, m, acc, r,
    h24, huCan, hpCan, hmCan, hcnt, hcnt1, hacc0, hacc1, hacc2, hs0, hs1, hs2, rfl, rfl⟩
  let prod := P3EF3.mul m (p3UnpackEF3At0 bs)
  have hprodFits := p3_ef3_canonical_fits_c (p3_ef3_mul_canonical (a := m) (b := p3UnpackEF3At0 bs))
  apply rt_cast_cost (by decide : 1 + (1 + 117 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 86 + (1 + (1 + 6 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))) = 230)
  apply rt_push (.direct 1) p3FnId_50 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn50 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_50) decode_p3FnBody_50
    ⟨hcfg, htbl, rfl, rfl, rfl, encodeScriptNum cnt, bs, p, m, pushP3EF3 acc r, h24, huCan, hmCan, rfl, rfl⟩
  apply rt_smallInt 13 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 13 (by decide)) (item := encodeScriptNum acc.c0) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum prod.c0) rfl
  apply rt_add hcfg hact (by decide) rfl hacc0 hprodFits.1 hs0
  apply rt_smallInt 12 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 12 (by decide)) (item := encodeScriptNum acc.c1) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum prod.c1) rfl
  apply rt_add hcfg hact (by decide) rfl hacc1 hprodFits.2.1 hs1
  apply rt_smallInt 11 hact (by decide) rfl
  apply rt_push (.direct 1) p3FnId_49 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn49 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_49) decode_p3FnBody_49
    ⟨hcfg, htbl, rfl, rfl, rfl, 11, acc.c2, prod.c2,
      encodeScriptNum (acc.c1 + prod.c1), encodeScriptNum (acc.c0 + prod.c0),
      bs.extract 24 bs.size, cnt, p, m, encodeScriptNum acc.c2 :: r, r,
      by decide, rfl, hacc2, hprodFits.2.2, hs2, hcnt, hcnt1, hmCan, hpCan, rfl, rfl⟩
  apply rt_smallInt 15 hact (by decide) rfl
  rw [p3a_enc_15]
  apply rt_invoke cert_p3_fn98 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_98) decode_p3FnBody_98
    ⟨hcfg, rfl, rfl, rfl,
      encodeScriptNum (cnt - 1),
      encodeScriptNum (P3EF3.mul m p).c2, encodeScriptNum (P3EF3.mul m p).c1, encodeScriptNum (P3EF3.mul m p).c0,
      encodeScriptNum (acc.c2 + prod.c2), encodeScriptNum (acc.c1 + prod.c1), encodeScriptNum (acc.c0 + prod.c0),
      bs.extract 24 bs.size, encodeScriptNum p.c2, encodeScriptNum p.c1, encodeScriptNum p.c0, r, rfl, rfl⟩
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) (item := bs.extract 24 bs.size) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) (item := encodeScriptNum (cnt - 1)) rfl
  exact runsTo_refl _

/-! ## `fn[28]` (`0x46`, 36 ops, cost 177): Vanishing Polynomial Product Step -/

/-- **Certified `fn[28]` (`id=0x46`, 177 steps):** given `cnt :: m :: c :: r`,
    computes `(cnt - 1) :: (m * (c + 1)) :: c^2 :: r`. -/
theorem cert_p3_fn28 :
    FnSpec p3FnOps_28 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 177 ∧
      ∃ (cnt : Int) (m c : P3EF3) (r : List ByteArray),
        FitsNum cnt ∧ FitsNum (cnt - 1) ∧ m.canonical ∧ c.canonical ∧
        sin = encodeScriptNum cnt :: pushP3EF3 m (pushP3EF3 c r) ∧
        sout = encodeScriptNum (cnt - 1) ::
               pushP3EF3 (P3EF3.mul m ⟨(c.c0 + 1) % P, c.c1, c.c2⟩) (pushP3EF3 (P3EF3.sq c) r)) := by
  intro tx i cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, cnt, m, c, r, hcnt, hcnt1, hmCan, hcCan, rfl, rfl⟩
  have hcFits := p3_ef3_canonical_fits_c hcCan
  have hc0p1 : FitsNum (c.c0 + 1) :=
    fitsNum_of_nonneg_lt (show 0 ≤ c.c0 + 1 by have := hcCan.1.1; omega)
      (show c.c0 + 1 < P + 1 by have := hcCan.1.2; omega) (by unfold P pGoldilocks; decide)
  have hcPlusCan : (⟨(c.c0 + 1) % P, c.c1, c.c2⟩ : P3EF3).canonical :=
    ⟨⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide),
      Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩,
     hcCan.2.1, hcCan.2.2⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + 5 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 63 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 73 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))))))))))))) = 177)
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_push (.direct 1) p3FnId_64 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn64 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_64) decode_p3FnBody_64
    ⟨hcfg, rfl, rfl, rfl, 6, c.c0, encodeScriptNum cnt :: pushP3EF3 m (pushP3EF3 c r),
      by decide, rfl, hcFits.1, hc0p1, by have := hcCan.1.1; omega, rfl, rfl⟩
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) (item := encodeScriptNum m.c0) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) (item := encodeScriptNum m.c1) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) (item := encodeScriptNum m.c2) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum ((c.c0 + 1) % P)) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum c.c1) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum c.c2) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  rw [p3a_enc_1]
  apply rt_invoke cert_p3_fn12 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
    ⟨hcfg, rfl, rfl, rfl, m, ⟨(c.c0 + 1) % P, c.c1, c.c2⟩, encodeScriptNum cnt :: pushP3EF3 c r,
      hmCan, hcPlusCan, rfl, rfl⟩
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum c.c0) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum c.c1) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum c.c2) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  rw [p3a_enc_5]
  apply rt_invoke cert_p3_fn100 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_100) decode_p3FnBody_100
    ⟨hcfg, htbl, rfl, rfl, rfl, c,
      pushP3EF3 (P3EF3.mul m ⟨(c.c0 + 1) % P, c.c1, c.c2⟩) (encodeScriptNum cnt :: r), hcCan, rfl, rfl⟩
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum cnt) rfl
  apply rt_1sub hcfg hact (by decide) rfl hcnt hcnt1
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide))
    (item := encodeScriptNum (P3EF3.mul m ⟨(c.c0 + 1) % P, c.c1, c.c2⟩).c0) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide))
    (item := encodeScriptNum (P3EF3.mul m ⟨(c.c0 + 1) % P, c.c1, c.c2⟩).c1) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide))
    (item := encodeScriptNum (P3EF3.mul m ⟨(c.c0 + 1) % P, c.c1, c.c2⟩).c2) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum (cnt - 1)) rfl
  exact runsTo_refl _

/-! ## `fn[27]` (`0x2a`, 37 ops, cost 240): 1-Step `EF3` Opening Accumulator with Parked `z` -/

/-- **Certified `fn[27]` (`id=0x2a`, 240 steps):** like `fn[38]`, but preserves a parked 3-limb
    `z : P3EF3` between `m` and `acc` (`cnt :: bs :: p :: m :: z :: acc :: r`). -/
theorem cert_p3_fn27 :
    FnSpec p3FnOps_27 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 240 ∧
      ∃ (cnt : Int) (bs : ByteArray) (p m : P3EF3) (z2 z1 z0 : ByteArray) (acc : P3EF3) (r : List ByteArray),
        24 ≤ bs.size ∧ (p3UnpackEF3At0 bs).canonical ∧ p.canonical ∧ m.canonical ∧
        FitsNum cnt ∧ FitsNum (cnt - 1) ∧
        let prod := P3EF3.mul m (p3UnpackEF3At0 bs)
        FitsNum acc.c0 ∧ FitsNum acc.c1 ∧ FitsNum acc.c2 ∧
        FitsNum (acc.c0 + prod.c0) ∧ FitsNum (acc.c1 + prod.c1) ∧ FitsNum (acc.c2 + prod.c2) ∧
        sin = encodeScriptNum cnt :: bs :: pushP3EF3 p (pushP3EF3 m (z2 :: z1 :: z0 :: pushP3EF3 acc r)) ∧
        sout = encodeScriptNum (cnt - 1) :: bs.extract 24 bs.size ::
               pushP3EF3 p (pushP3EF3 (P3EF3.mul m p)
                 (z2 :: z1 :: z0 :: pushP3EF3 ⟨acc.c0 + prod.c0, acc.c1 + prod.c1, acc.c2 + prod.c2⟩ r))) := by
  intro tx i cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, cnt, bs, p, m, z2, z1, z0, acc, r,
    h24, huCan, hpCan, hmCan, hcnt, hcnt1, hacc0, hacc1, hacc2, hs0, hs1, hs2, rfl, rfl⟩
  let prod := P3EF3.mul m (p3UnpackEF3At0 bs)
  have hprodFits := p3_ef3_canonical_fits_c (p3_ef3_mul_canonical (a := m) (b := p3UnpackEF3At0 bs))
  apply rt_cast_cost (by decide : 1 + (1 + 117 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 86 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))) = 240)
  apply rt_push (.direct 1) p3FnId_50 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn50 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_50) decode_p3FnBody_50
    ⟨hcfg, htbl, rfl, rfl, rfl, encodeScriptNum cnt, bs, p, m, z2 :: z1 :: z0 :: pushP3EF3 acc r, h24, huCan, hmCan, rfl, rfl⟩
  apply rt_smallInt 16 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 16 (by decide)) (item := encodeScriptNum acc.c0) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum prod.c0) rfl
  apply rt_add hcfg hact (by decide) rfl hacc0 hprodFits.1 hs0
  apply rt_smallInt 15 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 15 (by decide)) (item := encodeScriptNum acc.c1) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum prod.c1) rfl
  apply rt_add hcfg hact (by decide) rfl hacc1 hprodFits.2.1 hs1
  apply rt_smallInt 14 hact (by decide) rfl
  apply rt_push (.direct 1) p3FnId_49 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn49 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_49) decode_p3FnBody_49
    ⟨hcfg, htbl, rfl, rfl, rfl, 14, acc.c2, prod.c2,
      encodeScriptNum (acc.c1 + prod.c1), encodeScriptNum (acc.c0 + prod.c0),
      bs.extract 24 bs.size, cnt, p, m, z2 :: z1 :: z0 :: encodeScriptNum acc.c2 :: r, z2 :: z1 :: z0 :: r,
      by decide, rfl, hacc2, hprodFits.2.2, hs2, hcnt, hcnt1, hmCan, hpCan, rfl, rfl⟩
  apply rt_smallInt 13 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 13 (by decide)) (item := z0) rfl
  apply rt_smallInt 13 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 13 (by decide)) (item := z1) rfl
  apply rt_smallInt 13 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 13 (by decide)) (item := z2) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum (P3EF3.mul m p).c0) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum (P3EF3.mul m p).c1) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum (P3EF3.mul m p).c2) rfl
  apply rt_smallInt 13 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 13 (by decide)) (item := encodeScriptNum p.c0) rfl
  apply rt_smallInt 13 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 13 (by decide)) (item := encodeScriptNum p.c1) rfl
  apply rt_smallInt 13 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 13 (by decide)) (item := encodeScriptNum p.c2) rfl
  apply rt_smallInt 13 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 13 (by decide)) (item := bs.extract 24 bs.size) rfl
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) (item := encodeScriptNum (cnt - 1)) rfl
  exact runsTo_refl _

/-! ## `fn[26]` (`0x40`, 38 ops, cost 101) & `fn[24]` (`0x47`, 40 ops, cost 103): Packed-144 `EF3` AltStack Push + Step -/

/-- Low-limb 144-bit packed `EF3`: `c0 + c1 * 2^144 + c2 * 2^288`. -/
def p3Pack144Lo (c : P3EF3) : Int :=
  c.c0 + c.c1 * Int.ofNat (2 ^ 144) + c.c2 * Int.ofNat (2 ^ 288)

/-- High-limb 144-bit packed `EF3`: `c0 * 2^432 + c1 * 2^576 + c2 * 2^720`. -/
def p3Pack144Hi (c : P3EF3) : Int :=
  c.c0 * Int.ofNat (2 ^ 432) + c.c1 * Int.ofNat (2 ^ 576) + c.c2 * Int.ofNat (2 ^ 720)

private theorem p3_pow2_8k (k : Nat) : (2 : Nat) ^ (8 * k) = 256 ^ k := by
  rw [Nat.pow_mul]

private theorem p3_pow2_le_256_k (k : Nat) {s : Nat} (hs : s ≤ 8 * k) : 2 ^ s ≤ 256 ^ k := by
  have h1 : 2 ^ s ≤ 2 ^ (8 * k) := Nat.pow_le_pow_right (by decide) hs
  rw [p3_pow2_8k k] at h1
  exact h1

private theorem p3_shift_bound {x : Int} (hx0 : 0 ≤ x) (hx : x < P) {s : Nat} (hs : s ≤ 8 * 90) :
    0 ≤ x * Int.ofNat (2 ^ s) ∧ x * Int.ofNat (2 ^ s) < Int.ofNat (256 ^ 98) := by
  have hP : P < Int.ofNat (256 ^ 8) := by unfold P pGoldilocks; decide
  have h2sPos : (0 : Int) < Int.ofNat (2 ^ s) := Int.natCast_pos.mpr (Nat.two_pow_pos s)
  have h2sLe : Int.ofNat (2 ^ s) ≤ Int.ofNat (256 ^ 90) :=
    Int.ofNat_le.mpr (p3_pow2_le_256_k 90 hs)
  have h1 : x * Int.ofNat (2 ^ s) < Int.ofNat (256 ^ 8) * Int.ofNat (2 ^ s) :=
    Int.mul_lt_mul_of_pos_right (by omega) h2sPos
  have h2 : Int.ofNat (256 ^ 8) * Int.ofNat (2 ^ s) ≤ Int.ofNat (256 ^ 8) * Int.ofNat (256 ^ 90) :=
    Int.mul_le_mul_of_nonneg_left h2sLe (Int.natCast_nonneg _)
  have h3 : Int.ofNat (256 ^ 8) * Int.ofNat (256 ^ 90) = Int.ofNat (256 ^ 98) :=
    congrArg Int.ofNat ((Nat.pow_add 256 8 90).symm)
  exact ⟨Int.mul_nonneg hx0 (Int.natCast_nonneg _), Int.lt_of_lt_of_le h1 (h3 ▸ h2)⟩

private theorem p3_fits_of_lt_3_256_98 {z : Int} (h0 : 0 ≤ z) (hlt : z < 3 * Int.ofNat (256 ^ 98)) :
    FitsNum z := by
  have h3 : 3 * Int.ofNat (256 ^ 98) < Int.ofNat (256 ^ 100) := by
    have hsplit : (256 : Nat) ^ 100 = 256 ^ 98 * 256 ^ 2 := by rw [← Nat.pow_add]
    rw [hsplit]
    simp only [Int.ofNat_eq_natCast, Int.natCast_mul]
    have hpos : (0 : Int) < (256 ^ 98 : Nat) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
    have h4 : (3 : Int) < (256 ^ 2 : Nat) := by decide
    have := Int.mul_lt_mul_of_pos_left h4 hpos
    omega
  have hlt100 : z < Int.ofNat (256 ^ 100) := Int.lt_trans hlt h3
  have hnat : z.natAbs < 256 ^ 100 := by
    apply Int.ofNat_lt.mp
    rw [Int.natAbs_of_nonneg h0]
    exact hlt100
  exact fitsNum_of_lt_256_pow_100 z hnat

private theorem p3_fits_of_lt_256_98 {z : Int} (h0 : 0 ≤ z) (hlt : z < Int.ofNat (256 ^ 98)) :
    FitsNum z := by
  have hpos : (0 : Int) < Int.ofNat (256 ^ 98) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  have h3 : Int.ofNat (256 ^ 98) < 3 * Int.ofNat (256 ^ 98) := by
    have := Int.mul_lt_mul_of_pos_right (by decide : (1 : Int) < 3) hpos
    rw [Int.one_mul] at this; exact this
  exact p3_fits_of_lt_3_256_98 h0 (Int.lt_trans hlt h3)

private theorem p3_fits_add2 {a b : Int} (ha0 : 0 ≤ a) (ha : a < Int.ofNat (256 ^ 98))
    (hb0 : 0 ≤ b) (hb : b < Int.ofNat (256 ^ 98)) : FitsNum (a + b) := by
  have hpos : (0 : Int) < Int.ofNat (256 ^ 98) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  have hlt : a + b < 3 * Int.ofNat (256 ^ 98) := by
    have h1 := Int.add_lt_add ha hb
    have h2 : Int.ofNat (256 ^ 98) + Int.ofNat (256 ^ 98) < 3 * Int.ofNat (256 ^ 98) := by
      have : (2 : Int) * Int.ofNat (256 ^ 98) < 3 * Int.ofNat (256 ^ 98) :=
        Int.mul_lt_mul_of_pos_right (by decide) hpos
      have heq : Int.ofNat (256 ^ 98) + Int.ofNat (256 ^ 98) = 2 * Int.ofNat (256 ^ 98) := by
        rw [Int.two_mul]
      rw [heq]; exact this
    exact Int.lt_trans h1 h2
  exact p3_fits_of_lt_3_256_98 (Int.add_nonneg ha0 hb0) hlt

private theorem p3_fits_add3 {a b c : Int} (ha0 : 0 ≤ a) (ha : a < Int.ofNat (256 ^ 98))
    (hb0 : 0 ≤ b) (hb : b < Int.ofNat (256 ^ 98))
    (hc0 : 0 ≤ c) (hc : c < Int.ofNat (256 ^ 98)) : FitsNum (a + b + c) := by
  have hlt : a + b + c < 3 * Int.ofNat (256 ^ 98) := by
    have h1 := Int.add_lt_add (Int.add_lt_add ha hb) hc
    have heq : Int.ofNat (256 ^ 98) + Int.ofNat (256 ^ 98) + Int.ofNat (256 ^ 98) =
        3 * Int.ofNat (256 ^ 98) := by
      have h2 := Int.two_mul (Int.ofNat (256 ^ 98))
      have h3 : (2 : Int) * Int.ofNat (256 ^ 98) + Int.ofNat (256 ^ 98) = 3 * Int.ofNat (256 ^ 98) := by
        rw [show (3 : Int) = 2 + 1 from rfl, Int.add_mul, Int.one_mul]
      rw [← h3, ← h2]
    rw [heq] at h1; exact h1
  exact p3_fits_of_lt_3_256_98 (Int.add_nonneg (Int.add_nonneg ha0 hb0) hc0) hlt

private theorem p3_fits_shift_mul {x : Int} (hx0 : 0 ≤ x) (hx : x < P) {s : Nat} (hs : s ≤ 8 * 90) :
    FitsNum (x * Int.ofNat (2 ^ s)) := by
  have hb := p3_shift_bound hx0 hx hs
  exact p3_fits_of_lt_256_98 hb.1 hb.2

/-- **Certified `fn[26]` (`id=0x40`, 101 steps):** pushes `p3Pack144Lo c` onto `altStack`,
    advances `c := c * m`, and decrements `cnt := cnt - 1`. -/
theorem cert_p3_fn26 :
    FnSpec p3FnOps_26 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ fnOut = fn ∧ cost = 101 ∧
      ∃ (cnt : Int) (m c : P3EF3) (r : List ByteArray),
        FitsNum cnt ∧ FitsNum (cnt - 1) ∧ m.canonical ∧ c.canonical ∧
        sin = encodeScriptNum cnt :: pushP3EF3 m (pushP3EF3 c r) ∧
        sout = encodeScriptNum (cnt - 1) :: pushP3EF3 m (pushP3EF3 (P3EF3.mul c m) r) ∧
        altOut = encodeScriptNum (p3Pack144Lo c) :: alt) := by
  intro tx i cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, cnt, m, c, r, hcnt, hcnt1, hmCan, hcCan, rfl, rfl, rfl⟩
  have hcF := p3_ef3_canonical_fits_c hcCan
  have hb0 := p3_shift_bound hcCan.1.1 hcCan.1.2 (s := 0) (by decide)
  have hb1 := p3_shift_bound hcCan.2.1.1 hcCan.2.1.2 (s := 144) (by decide)
  have hb2 := p3_shift_bound hcCan.2.2.1 hcCan.2.2.2 (s := 288) (by decide)
  have hc0Lt : c.c0 < Int.ofNat (256 ^ 98) := by simpa using hb0.2
  have hc0Ge : 0 ≤ c.c0 := hcCan.1.1
  have hsh1 : FitsNum (c.c1 * Int.ofNat (2 ^ 144)) := p3_fits_of_lt_256_98 hb1.1 hb1.2
  have hsh2 : FitsNum (c.c2 * Int.ofNat (2 ^ 288)) := p3_fits_of_lt_256_98 hb2.1 hb2.2
  have ha1 : FitsNum (c.c0 + c.c1 * Int.ofNat (2 ^ 144)) :=
    p3_fits_add2 hc0Ge hc0Lt hb1.1 hb1.2
  have ha2 : FitsNum (p3Pack144Lo c) := by
    unfold p3Pack144Lo; exact p3_fits_add3 hc0Ge hc0Lt hb1.1 hb1.2 hb2.1 hb2.2
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 63 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))))))))))))))) = 101)
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum c.c0) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum c.c1) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3a_enc_144]
  apply rt_lshift hcfg hact (by decide) rfl hcF.2.1 (fitsNum_small 144 (by decide)) (by decide) hsh1
  apply rt_add hcfg hact (by decide) rfl hcF.1 hsh1 ha1
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) (item := encodeScriptNum c.c2) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3a_enc_288]
  apply rt_lshift hcfg hact (by decide) rfl hcF.2.2 (fitsNum_small 288 (by decide)) (by decide) hsh2
  apply rt_add hcfg hact (by decide) rfl ha1 hsh2 ha2
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum c.c0) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum c.c1) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum c.c2) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum m.c0) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum m.c1) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum m.c2) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  rw [p3a_enc_1]
  apply rt_invoke cert_p3_fn12 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
    ⟨hcfg, rfl, rfl, rfl, c, m, encodeScriptNum cnt :: pushP3EF3 m r, hcCan, hmCan, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum cnt) rfl
  apply rt_1sub hcfg hact (by decide) rfl hcnt hcnt1
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum m.c0) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum m.c1) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum m.c2) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum (cnt - 1)) rfl
  exact runsTo_refl _

/-- **Certified `fn[24]` (`id=0x47`, 103 steps):** pushes `p3Pack144Hi c` onto `altStack`,
    advances `c := c * m`, and decrements `cnt := cnt - 1`. -/
theorem cert_p3_fn24 :
    FnSpec p3FnOps_24 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ fnOut = fn ∧ cost = 103 ∧
      ∃ (cnt : Int) (m c : P3EF3) (r : List ByteArray),
        FitsNum cnt ∧ FitsNum (cnt - 1) ∧ m.canonical ∧ c.canonical ∧
        sin = encodeScriptNum cnt :: pushP3EF3 m (pushP3EF3 c r) ∧
        sout = encodeScriptNum (cnt - 1) :: pushP3EF3 m (pushP3EF3 (P3EF3.mul c m) r) ∧
        altOut = encodeScriptNum (p3Pack144Hi c) :: alt) := by
  intro tx i cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, cnt, m, c, r, hcnt, hcnt1, hmCan, hcCan, rfl, rfl, rfl⟩
  have hcF := p3_ef3_canonical_fits_c hcCan
  have hb0 := p3_shift_bound hcCan.1.1 hcCan.1.2 (s := 432) (by decide)
  have hb1 := p3_shift_bound hcCan.2.1.1 hcCan.2.1.2 (s := 576) (by decide)
  have hb2 := p3_shift_bound hcCan.2.2.1 hcCan.2.2.2 (s := 720) (by decide)
  have hsh0 : FitsNum (c.c0 * Int.ofNat (2 ^ 432)) := p3_fits_of_lt_256_98 hb0.1 hb0.2
  have hsh1 : FitsNum (c.c1 * Int.ofNat (2 ^ 576)) := p3_fits_of_lt_256_98 hb1.1 hb1.2
  have hsh2 : FitsNum (c.c2 * Int.ofNat (2 ^ 720)) := p3_fits_of_lt_256_98 hb2.1 hb2.2
  have ha1 : FitsNum (c.c0 * Int.ofNat (2 ^ 432) + c.c1 * Int.ofNat (2 ^ 576)) :=
    p3_fits_add2 hb0.1 hb0.2 hb1.1 hb1.2
  have ha2 : FitsNum (p3Pack144Hi c) := by
    unfold p3Pack144Hi; exact p3_fits_add3 hb0.1 hb0.2 hb1.1 hb1.2 hb2.1 hb2.2
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 63 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))))))))))))))))) = 103)
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum c.c0) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3a_enc_432]
  apply rt_lshift hcfg hact (by decide) rfl hcF.1 (fitsNum_small 432 (by decide)) (by decide) hsh0
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum c.c1) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3a_enc_576]
  apply rt_lshift hcfg hact (by decide) rfl hcF.2.1 (fitsNum_small 576 (by decide)) (by decide) hsh1
  apply rt_add hcfg hact (by decide) rfl hsh0 hsh1 ha1
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) (item := encodeScriptNum c.c2) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3a_enc_720]
  apply rt_lshift hcfg hact (by decide) rfl hcF.2.2 (fitsNum_small 720 (by decide)) (by decide) hsh2
  apply rt_add hcfg hact (by decide) rfl ha1 hsh2 ha2
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum c.c0) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum c.c1) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum c.c2) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum m.c0) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum m.c1) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum m.c2) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  rw [p3a_enc_1]
  apply rt_invoke cert_p3_fn12 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
    ⟨hcfg, rfl, rfl, rfl, c, m, encodeScriptNum cnt :: pushP3EF3 m r, hcCan, hmCan, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum cnt) rfl
  apply rt_1sub hcfg hact (by decide) rfl hcnt hcnt1
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum m.c0) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum m.c1) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum m.c2) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum (cnt - 1)) rfl
  exact runsTo_refl _

/-! ## `fn[19]` (`0x2f`, 42 ops, cost 207): 4-Ary Packed-26 FRI Butterfly Fold -/

/-- **Certified `fn[19]` (`id=0x2f`, 207 steps):** 4-ary packed-26 FRI fold combining 4 packed-26
    `EF3` evaluations `(y0, y1, y2, y3)` with folding challenges `r0, r1` and twiddle `w`
    via three `fn[13]` (`0x25`) 2-ary butterflies and two `fn[74]` (`0x00`) twiddle updates. -/
theorem cert_p3_fn19 :
    FnSpec p3FnOps_19 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 207 ∧
      ∃ (y0 y1 y2 y3 r0_0 r0_1 r0_2 r1_0 r1_1 r1_2 w : Int)
        (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Nat) (rest : List ByteArray),
        FitsNum w ∧ FitsNum (w * p3Omega4Inv) ∧ 0 ≤ w * p3Omega4Inv ∧
        FitsNum (w * w) ∧ 0 ≤ w * w ∧
        P3Bf2Valid y0 y1 w r0_0 r0_1 r0_2 a0 a1 a2 ∧
        P3Bf2Valid y2 y3 (fpMul w p3Omega4Inv) r0_0 r0_1 r0_2 b0 b1 b2 ∧
        let lo := p3Bf2Val y0 y1 w r0_0 r0_1 r0_2 a0 a1 a2
        let hi := p3Bf2Val y2 y3 (fpMul w p3Omega4Inv) r0_0 r0_1 r0_2 b0 b1 b2
        P3Bf2Valid lo hi (fpMul w w) r1_0 r1_1 r1_2 c0 c1 c2 ∧
        sin = encodeScriptNum w ::
              encodeScriptNum r1_2 :: encodeScriptNum r1_1 :: encodeScriptNum r1_0 ::
              encodeScriptNum r0_2 :: encodeScriptNum r0_1 :: encodeScriptNum r0_0 ::
              encodeScriptNum y3 :: encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: rest ∧
        sout = encodeScriptNum (p3Bf2Val lo hi (fpMul w w) r1_0 r1_1 r1_2 c0 c1 c2) :: rest) := by
  intro tx i cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, y0, y1, y2, y3, r0_0, r0_1, r0_2, r1_0, r1_1, r1_2, w,
    a0, a1, a2, b0, b1, b2, c0, c1, c2, rest, hw, hwOm, hnnOm, hww, hnnWw, hv1, hv2, hv3, rfl, rfl⟩
  let lo := p3Bf2Val y0 y1 w r0_0 r0_1 r0_2 a0 a1 a2
  let hi := p3Bf2Val y2 y3 (fpMul w p3Omega4Inv) r0_0 r0_1 r0_2 b0 b1 b2
  rcases hv1 with ⟨ha0, ha1, ha2, haEq, hfy0, hfy1, _, hfr00, hfr01, hfr02, haAdd, haSub, haM2, haM1, haM21, haM0, haS, haW, haRes⟩
  rcases hv2 with ⟨hb0, hb1, hb2, hbEq, hfy2, hfy3, hfwOm, _, _, _, hbAdd, hbSub, hbM2, hbM1, hbM21, hbM0, hbS, hbW, hbRes⟩
  rcases hv3 with ⟨hc0, hc1, hc2, hcEq, hflo, hfhi, hfww, hfr10, hfr11, hfr12, hcAdd, hcSub, hcM2, hcM1, hcM21, hcM0, hcS, hcW, hcRes⟩
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 53 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 53 + (1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + 53 + 0))))))))))))))))))))))))))))))))))))))))) = 207)
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum r0_0) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum r0_1) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) (item := encodeScriptNum r0_2) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum w) rfl
  apply rt_smallInt 14 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 14 (by decide)) (item := encodeScriptNum y0) rfl
  apply rt_smallInt 14 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 14 (by decide)) (item := encodeScriptNum y1) rfl
  apply rt_push (.direct 1) p3FnId_13 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn13 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_13) decode_p3FnBody_13
    ⟨hcfg, rfl, rfl, rfl, y0, y1, w, r0_0, r0_1, r0_2, a0, a1, a2,
      encodeScriptNum w :: encodeScriptNum r1_2 :: encodeScriptNum r1_1 :: encodeScriptNum r1_0 ::
      encodeScriptNum r0_2 :: encodeScriptNum r0_1 :: encodeScriptNum r0_0 ::
      encodeScriptNum y3 :: encodeScriptNum y2 :: rest,
      ha0, ha1, ha2, haEq, hfy0, hfy1, hw, hfr00, hfr01, hfr02, haAdd, haSub, haM2, haM1, haM21, haM0, haS, haW, haRes, rfl, rfl⟩
  apply rt_over hact (by decide) rfl
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3a_enc_omega4Inv]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, w, p3Omega4Inv,
      encodeScriptNum lo :: encodeScriptNum w :: encodeScriptNum r1_2 :: encodeScriptNum r1_1 :: encodeScriptNum r1_0 ::
      encodeScriptNum r0_2 :: encodeScriptNum r0_1 :: encodeScriptNum r0_0 ::
      encodeScriptNum y3 :: encodeScriptNum y2 :: rest,
      hw, p3_fits_omega4Inv, hwOm, hnnOm, rfl, rfl⟩
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) (item := encodeScriptNum r0_0) rfl
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) (item := encodeScriptNum r0_1) rfl
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) (item := encodeScriptNum r0_2) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum (fpMul w p3Omega4Inv)) rfl
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) (item := encodeScriptNum y2) rfl
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) (item := encodeScriptNum y3) rfl
  apply rt_push (.direct 1) p3FnId_13 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn13 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_13) decode_p3FnBody_13
    ⟨hcfg, rfl, rfl, rfl, y2, y3, fpMul w p3Omega4Inv, r0_0, r0_1, r0_2, b0, b1, b2,
      encodeScriptNum lo :: encodeScriptNum w :: encodeScriptNum r1_2 :: encodeScriptNum r1_1 :: encodeScriptNum r1_0 :: rest,
      hb0, hb1, hb2, hbEq, hfy2, hfy3, hfwOm, hfr00, hfr01, hfr02, hbAdd, hbSub, hbM2, hbM1, hbM21, hbM0, hbS, hbW, hbRes, rfl, rfl⟩
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) (item := encodeScriptNum w) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (item := encodeScriptNum w) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, w, w,
      encodeScriptNum hi :: encodeScriptNum lo :: encodeScriptNum r1_2 :: encodeScriptNum r1_1 :: encodeScriptNum r1_0 :: rest,
      hw, hw, hww, hnnWw, rfl, rfl⟩
  apply rt_rot hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_push (.direct 1) p3FnId_13 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn13 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_13) decode_p3FnBody_13
    ⟨hcfg, rfl, rfl, rfl, lo, hi, fpMul w w, r1_0, r1_1, r1_2, c0, c1, c2, rest,
      hc0, hc1, hc2, hcEq, hflo, hfhi, hfww, hfr10, hfr11, hfr12, hcAdd, hcSub, hcM2, hcM1, hcM21, hcM0, hcS, hcW, hcRes, rfl, rfl⟩
  exact runsTo_refl _

end CashVM.Plonky3D28Cert
