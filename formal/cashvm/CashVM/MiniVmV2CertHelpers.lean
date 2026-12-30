import CashVM.MiniVmV2CertBisim
import CashVM.MiniVmV2Spec

/-!
# CashVM.MiniVmV2CertHelpers

Certifies **8 core helper `OP_DEFINE` functions** of shipped `minivm-v2/code/blob1.hex`
(advancing direct certification from `56 / 83` to **`64 / 83` `OP_DEFINE` functions**):
- `fn16` (`COLSK`, 47 B): 3-column Kronecker rotation precomputation `(R0, R1, R2) = colsk a`
- `fn8`  (`ACC_STEP`, 23 B): packed 17B-slot Horner accumulation step with hoisted `colsk alpha`
- `fn31` (`UNP_ADD_DUP3_MUL`, 12 B): canonical `EF3` unpack + add + multiply by underlying scalar
- `fn37` (`AIR_BOOL_CHK`, 33 B): Booleanity check polynomial `x * (x - 1)` in `EF3`
- `fn46` (`SWAP_SPLIT24_OBS_SQZ`, 16 B): split 24B, observe into FS sponge, squeeze `EF3`, pack to alt
- `fn49` (`SPLIT_UNP_MUL_ADD_EQ`, 19 B): slice 24B, unpack `EF3`, mul-add, check equality against expected `EF3`
- `fn51` (`ALT2_UNP_COLSK_ACCUM`, 20 B): altstack double-peek + `COLSK` + `ACCUM_COL17_LOOP`
- `fn64` (`DOT_EF_8`, 44 B): `BEGIN..UNTIL` dot product of two `24*n`-byte `EF3` vectors

**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV2Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec

/-! ## Shared Canonicality & `ByteArray` Helpers -/

theorem mv2_ef3_zero_canon : EF3.zero.canonical :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

theorem mv2_ef3_add_canon (a b : EF3) : (EF3.add a b).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

theorem mv2_ef3_sub_canon (a b : EF3) : (EF3.sub a b).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

theorem mv2_ef3_mul_canon (a b : EF3) : (EF3.mul a b).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

theorem mv2_ef3_scale_canon (a : EF3) (s : Int) : (EF3.scale a s).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

theorem mv2_ba_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  change (a ++ b).data.size = a.data.size + b.data.size
  rw [ba_data_append, Array.size_append]

theorem mv2_ba_extract_append_left (a b : ByteArray) {k : Nat} (hk : a.size = k) :
    (a ++ b).extract 0 k = a := by
  apply ba_ext
  rw [ba_data_extract _ 0 k (by omega)]
  apply Array.toList_inj.mp
  rw [ba_data_append, Array.toList_extract, Array.toList_append, List.extract_eq_take_drop,
      List.drop_zero, Nat.sub_zero, ← hk]
  have ha : a.size = a.data.toList.length := rfl
  rw [ha, List.take_left]

theorem mv2_ba_extract_append_right (a b : ByteArray) {k : Nat} (hk : a.size = k) :
    (a ++ b).extract k (a ++ b).size = b := by
  apply ba_ext
  rw [ba_data_extract _ k (a ++ b).size (by rw [mv2_ba_size_append]; omega)]
  apply Array.toList_inj.mp
  rw [mv2_ba_size_append, ba_data_append, Array.toList_extract, Array.toList_append,
      List.extract_eq_take_drop, ← hk]
  have ha : a.size = a.data.toList.length := rfl
  have hlen : a.size + b.size - a.size = b.data.toList.length := by change a.size + b.size - a.size = b.size; omega
  rw [hlen, ha, List.drop_left, List.take_length]

theorem mv2_decodeEF3List_length (bs : ByteArray) (n : Nat) :
    (decodeEF3List bs n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [decodeEF3List, ih]

theorem mv2_decodeEF3List_extract_prefix (bs : ByteArray) (k m : Nat) (hkm : k ≤ m)
    (_hsz : 24 * m ≤ bs.size) :
    decodeEF3List (bs.extract 0 (24 * m)) k = decodeEF3List bs k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [decodeEF3List]
    rw [ih (by omega)]
    have hex : (bs.extract 0 (24 * m)).extract (24 * j) (24 * (j + 1)) =
               bs.extract (24 * j) (24 * (j + 1)) := by
      have h := ba_extract_extract bs 0 (24 * m) (24 * j) 24 (by omega) (by omega)
      rw [show 24 * j + 24 = 24 * (j + 1) by omega, show 0 + 24 * j = 24 * j by omega] at h
      exact h
    rw [hex]

private theorem hnat_colsk_mv2 (B a0 a1 a2 u1 u2 y0 y1 y2 : Nat) :
    y0 * (a0 + a1 * B + a2 * (B * B)) +
    y1 * (u2 + a0 * B + a1 * (B * B)) +
    y2 * (u1 + u2 * B + a0 * (B * B)) =
    (y0 * a0 + y1 * u2 + y2 * u1) +
      B * ((y0 * a1 + y1 * a0 + y2 * u2) +
        B * (y0 * a2 + y1 * a1 + y2 * a0)) := by
  have h1 : ∀ y x0 x1 x2 : Nat, y * (x0 + x1 * B + x2 * (B * B)) =
      y * x0 + B * (y * x1) + B * (B * (y * x2)) := by
    intro y x0 x1 x2
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (y * x1) B,
        ← Nat.mul_assoc y x2 (B * B), Nat.mul_comm (y * x2) (B * B), Nat.mul_assoc]
  rw [h1 y0 a0 a1 a2, h1 y1 u2 a0 a1, h1 y2 u1 u2 a0]
  simp only [Nat.mul_add]
  generalize y0 * a0 = A0; generalize y1 * u2 = A1; generalize y2 * u1 = A2
  generalize B * (y0 * a1) = B0; generalize B * (y1 * a0) = B1; generalize B * (y2 * u2) = B2
  generalize B * (B * (y0 * a2)) = C0; generalize B * (B * (y1 * a1)) = C1; generalize B * (B * (y2 * a0)) = C2
  omega

theorem mv2_mulCol17Pk_packedBound (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    PackedBound (3 * PNat * PNat) (mulCol17Pk (colsk a) b) := by
  have hw1 : FpCanon ((7 * a.c1) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw2 : FpCanon ((7 * a.c2) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hml : ∀ u v : Nat, u < PNat → v < PNat → u * v < PNat * PNat := fun u v hu hv => by
    have h1 : u * v ≤ (PNat - 1) * v := Nat.mul_le_mul_right v (by omega)
    have h2 : (PNat - 1) * v ≤ (PNat - 1) * (PNat - 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (PNat - 1) * (PNat - 1) < PNat * PNat := by decide
    omega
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
    have hcast := congrArg Int.ofNat (hnat_colsk_mv2 (256 ^ 17) a0 a1 a2 u1 u2 b0 b1 b2)
    conv at hcast => lhs; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
    dsimp only [a0, a1, a2, u1, u2, b0, b1, b2] at hcast
    conv at hcast => lhs; rw [
      Int.toNat_of_nonneg hw1.1, Int.toNat_of_nonneg hw2.1,
      Int.toNat_of_nonneg ha.1.1, Int.toNat_of_nonneg ha.2.1.1, Int.toNat_of_nonneg ha.2.2.1,
      Int.toNat_of_nonneg hb.1.1, Int.toNat_of_nonneg hb.2.1.1, Int.toNat_of_nonneg hb.2.2.1]
    simpa only [Int.ofNat_eq_natCast, Int.natCast_mul] using hcast

theorem mv2_packedBound_add {M1 M2 : Nat} {u v : Int}
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) :
    PackedBound (M1 + M2) (u + v) := by
  rcases hu with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  rcases hv with ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩
  refine ⟨x0 + y0, x1 + y1, x2 + y2, by omega, by omega, by omega, ?_⟩
  have hnat : ∀ (B : Nat),
      (x0 + B * (x1 + B * x2)) + (y0 + B * (y1 + B * y2)) =
      (x0 + y0) + B * ((x1 + y1) + B * (x2 + y2)) := by
    intro B; simp only [Nat.mul_add, Nat.add_mul]; omega
  have hcast := congrArg Int.ofNat (hnat (256 ^ 17))
  simpa only [Int.ofNat_eq_natCast, Int.natCast_add] using hcast

theorem mv2_toBool_one : toBool (encodeScriptNum 1) = true := by
  rw [show encodeScriptNum 1 = ByteArray.mk #[0x01] from
    encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide

theorem mv2_toBool_zero : toBool (encodeScriptNum 0) = false := by
  decide

theorem mv2_fitsNum_mulCol17Pk {a b : EF3} (ha : a.canonical) (hb : b.canonical) :
    FitsNum (mulCol17Pk (colsk a) b) :=
  packedBound_fitsNum (by decide) (mv2_mulCol17Pk_packedBound a b ha hb)

/-! ## Section 1: `fn16` (`COLSK`, 47 B, 43 ops) -/

def mv2FnOps_16 : Array Opcode :=
  #[.opDup, .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opSmallInt 2, .opPick, .opAdd,
    .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opSmallInt 3, .opPick, .opAdd, .opToAltStack,
    .opSmallInt 7, .opMul, .opSmallInt 15, .opInvoke, .opMod,
    .opOver, .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opSmallInt 3, .opPick, .opAdd,
    .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opOver, .opAdd, .opToAltStack,
    .opRot, .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opSwap,
    .opSmallInt 7, .opMul, .opSmallInt 15, .opInvoke, .opMod, .opAdd,
    .opFromAltStack, .opFromAltStack, .opSwap, .opRot]

set_option maxRecDepth 20000 in
theorem decode_mv2FnBody_16 : decodeBytecode mv2FnBody_16 = some mv2FnOps_16 :=
  decode_of_list_eq mv2FnBody_16 mv2FnOps_16 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_mv2_fn16_COLSK :
    FnSpec mv2FnOps_16 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 61 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (rest : List ByteArray),
        a.canonical ∧
        sin = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (colsk a).2.2 ::
               encodeScriptNum (colsk a).2.1 ::
               encodeScriptNum (colsk a).1 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, a, rest, ha, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let w2 := (a.c2 * 7) % P; let w1 := (a.c1 * 7) % P
  have hw2 : FpCanon w2 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw1 : FpCanon w1 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have h7Fits : ∀ x : Int, FpCanon x → FitsNum (x * 7) := fun x hx =>
    fitsNum_of_nonneg_lt (bound := P * 7) (Int.mul_nonneg hx.1 (by decide))
      (Int.mul_lt_mul_of_pos_right hx.2 (by decide)) (by decide)
  have hshFits : ∀ x : Int, FpCanon x → FitsNum (x * B136) := fun x hx =>
    fitsNum_of_nonneg_lt (bound := P * B136) (Int.mul_nonneg hx.1 (by decide))
      (Int.mul_lt_mul_of_pos_right hx.2 (by decide)) (by decide)
  have hadd1Fits : ∀ x y : Int, FpCanon x → FpCanon y → FitsNum (x * B136 + y) := fun x y hx hy =>
    fitsNum_of_nonneg_lt (bound := P * B136 + P)
      (Int.add_nonneg (Int.mul_nonneg hx.1 (by decide)) hy.1)
      (by have := Int.mul_lt_mul_of_pos_right hx.2 (by decide : (0 : Int) < B136); have := hy.2; omega) (by decide)
  have hsh2Fits : ∀ x y : Int, FpCanon x → FpCanon y → FitsNum ((x * B136 + y) * B136) := fun x y hx hy =>
    fitsNum_of_nonneg_lt (bound := (P * B136 + P) * B136)
      (Int.mul_nonneg (Int.add_nonneg (Int.mul_nonneg hx.1 (by decide)) hy.1) (by decide))
      (Int.mul_lt_mul_of_pos_right (by have := Int.mul_lt_mul_of_pos_right hx.2 (by decide : (0 : Int) < B136); have := hy.2; omega) (by decide)) (by decide)
  have hpkFits : ∀ x y z : Int, FpCanon x → FpCanon y → FpCanon z →
      FitsNum ((x * B136 + y) * B136 + z) := fun x y z hx hy hz => by
    have heq : B136 = Int.ofNat (2 ^ 136) := by decide
    rw [heq, pack17_horner]; exact fitsNum_pack17 ⟨hz, hy, hx⟩
  let R0 := (colsk a).1; let R1 := (colsk a).2.1; let R2 := (colsk a).2.2
  have hB136 : B136 = Int.ofNat (2 ^ 136) := by decide
  have hR0 : (a.c2 * B136 + a.c1) * B136 + a.c0 = R0 := by rw [hB136]; exact pack17_horner a.c0 a.c1 a.c2
  have hR1 : (a.c1 * B136 + a.c0) * B136 + w2 = R1 := by
    rw [hB136, show w2 = (7 * a.c2) % P by simp [w2, Int.mul_comm]]; exact pack17_horner _ a.c0 a.c1
  have hR2 : (w2 + a.c0 * B136) * B136 + w1 = R2 := by
    rw [Int.add_comm w2, hB136, show w2 = (7 * a.c2) % P by simp [w2, Int.mul_comm],
        show w1 = (7 * a.c1) % P by simp [w1, Int.mul_comm]]
    exact pack17_horner _ _ a.c0
  have hlk21 := mv2FnLookup_of_hasTable htbl mv2FnLookup_21
  have hlk15 := mv2FnLookup_of_hasTable htbl mv2FnLookup_15_num
  have hlk26 := mv2FnLookup_of_hasTable htbl mv2FnLookup_26
  have hpFits : FitsNum P := fitsNum_of_nonneg_lt (bound := P + 1) (by decide) (by decide) (by decide)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + 2 + (1 + (1 + (1 + (1 + (1 + 2 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1 + (1 + (1 + (1 + (1 + 2 + (1 + (1 + (1 + (1 + (1 + 2 + (1 + (1 + (1 + (1 + (1 + (1 + 9 + (1 + (1 + (1 + (1 + (1 + 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))))) (by decide)
  apply rt_dup hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv2_fn21_SHL_136 hact (by decide) rfl hlk21 decode_mv2FnBody_21
    ⟨hcfg, rfl, rfl, rfl, a.c2, _, fitsNum_canon ha.2.2, hshFits _ ha.2.2, rfl, rfl⟩
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  apply rt_add hcfg hact (by decide) rfl (hshFits _ ha.2.2) (fitsNum_canon ha.2.1) (hadd1Fits _ _ ha.2.2 ha.2.1)
  apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv2_fn21_SHL_136 hact (by decide) rfl hlk21 decode_mv2FnBody_21
    ⟨hcfg, rfl, rfl, rfl, a.c2 * B136 + a.c1, _, hadd1Fits _ _ ha.2.2 ha.2.1, hsh2Fits _ _ ha.2.2 ha.2.1, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_add hcfg hact (by decide) rfl (hsh2Fits _ _ ha.2.2 ha.2.1) (fitsNum_canon ha.1) (hpkFits _ _ _ ha.2.2 ha.2.1 ha.1)
  rw [hR0]
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_mul hcfg hact (by decide) rfl (fitsNum_canon ha.2.2) (fitsNum_small 7 (by decide)) (h7Fits _ ha.2.2)
  apply rt_smallInt 15 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn15_P_CONST hact (by decide) rfl hlk15 decode_mv2FnBody_15
    ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have htw2 : Int.tmod (a.c2 * 7) P = w2 := Int.tmod_eq_emod_of_nonneg (Int.mul_nonneg ha.2.2.1 (by decide))
  apply rt_mod hcfg hact (by decide) rfl (h7Fits _ ha.2.2) hpFits (by decide) (by rw [htw2]; exact fitsNum_canon hw2)
  rw [htw2]
  apply rt_over hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv2_fn21_SHL_136 hact (by decide) rfl hlk21 decode_mv2FnBody_21
    ⟨hcfg, rfl, rfl, rfl, a.c1, _, fitsNum_canon ha.2.1, hshFits _ ha.2.1, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_add hcfg hact (by decide) rfl (hshFits _ ha.2.1) (fitsNum_canon ha.1) (hadd1Fits _ _ ha.2.1 ha.1)
  apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv2_fn21_SHL_136 hact (by decide) rfl hlk21 decode_mv2FnBody_21
    ⟨hcfg, rfl, rfl, rfl, a.c1 * B136 + a.c0, _, hadd1Fits _ _ ha.2.1 ha.1, hsh2Fits _ _ ha.2.1 ha.1, rfl, rfl⟩
  apply rt_over hact (by decide) rfl
  apply rt_add hcfg hact (by decide) rfl (hsh2Fits _ _ ha.2.1 ha.1) (fitsNum_canon hw2) (hpkFits _ _ _ ha.2.1 ha.1 hw2)
  rw [hR1]
  apply rt_toAlt hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x1a]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv2_fn26_PACK17_HORNER_PART hact (by decide) rfl hlk26 decode_mv2FnBody_26
    ⟨hcfg, htbl, rfl, rfl, rfl, w2, a.c0, _, fitsNum_canon hw2, fitsNum_canon ha.1, hshFits _ ha.1,
      by rw [Int.add_comm w2]; exact hadd1Fits _ _ ha.1 hw2,
      by rw [Int.add_comm w2]; exact hsh2Fits _ _ ha.1 hw2, rfl, rfl⟩
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_mul hcfg hact (by decide) rfl (fitsNum_canon ha.2.1) (fitsNum_small 7 (by decide)) (h7Fits _ ha.2.1)
  apply rt_smallInt 15 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn15_P_CONST hact (by decide) rfl hlk15 decode_mv2FnBody_15
    ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have htw1 : Int.tmod (a.c1 * 7) P = w1 := Int.tmod_eq_emod_of_nonneg (Int.mul_nonneg ha.2.1.1 (by decide))
  apply rt_mod hcfg hact (by decide) rfl (h7Fits _ ha.2.1) hpFits (by decide) (by rw [htw1]; exact fitsNum_canon hw1)
  rw [htw1]
  apply rt_add hcfg hact (by decide) rfl
    (by rw [Int.add_comm w2]; exact hsh2Fits _ _ ha.1 hw2) (fitsNum_canon hw1)
    (by rw [Int.add_comm w2]; exact hpkFits _ _ _ ha.1 hw2 hw1)
  rw [hR2]
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  exact runsTo_refl _

/-! ## Section 2: `fn8` (`ACC_STEP`, 23 B, 19 ops) -/

def mv2FnOps_8 : Array Opcode :=
  #[.push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd,
    .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd,
    .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick,
    .opSmallInt 3, .opRoll, .opSmallInt 11, .opInvoke, .opFromAltStack, .opAdd]

theorem decode_mv2FnBody_8 : decodeBytecode mv2FnBody_8 = some mv2FnOps_8 :=
  decode_of_list_eq mv2FnBody_8 mv2FnOps_8 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

private theorem b136_bytes_eq : ByteArray.mk #[0x88, 0x00] = encodeScriptNum (Int.ofNat 136) := by
  symm; exact encodeScriptNum_of_pos_bytes 136 [0x88] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cert_mv2_fn8_ACC_STEP :
    FnSpec mv2FnOps_8 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 46 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (alpha c : EF3) (x0 x1 x2 : Nat) (rest : List ByteArray),
        alpha.canonical ∧ c.canonical ∧
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        let acc : Int := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
        let accEF : EF3 := ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
        let res : Int := mulCol17Pk (colsk alpha) accEF + pack17 c
        FitsNum res ∧
        sin = encodeScriptNum c.c2 :: encodeScriptNum c.c1 :: encodeScriptNum c.c0 ::
              encodeScriptNum acc ::
              encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
              encodeScriptNum (colsk alpha).1 :: rest ∧
        sout = encodeScriptNum res ::
               encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
               encodeScriptNum (colsk alpha).1 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, alpha, c, x0, x1, x2, rest, halpha, hc, hx0, hx1, hx2, hresF, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let accEF : EF3 := ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
  have hB136 : Int.ofNat (2 ^ 136) = B136 := by decide
  have hsh1F : FitsNum (c.c2 * Int.ofNat (2 ^ 136)) :=
    fitsNum_of_nonneg_lt (bound := P * B136) (Int.mul_nonneg hc.2.2.1 (by decide))
      (by rw [hB136]; exact Int.mul_lt_mul_of_pos_right hc.2.2.2 (by decide)) (by decide)
  have hadd1F : FitsNum (c.c2 * Int.ofNat (2 ^ 136) + c.c1) :=
    fitsNum_of_nonneg_lt (bound := P * B136 + P)
      (Int.add_nonneg (Int.mul_nonneg hc.2.2.1 (by decide)) hc.2.1.1)
      (by have := Int.mul_lt_mul_of_pos_right hc.2.2.2 (by decide : (0 : Int) < B136); have := hc.2.1.2; rw [hB136]; omega) (by decide)
  have hsh2F : FitsNum ((c.c2 * Int.ofNat (2 ^ 136) + c.c1) * Int.ofNat (2 ^ 136)) :=
    fitsNum_of_nonneg_lt (bound := (P * B136 + P) * B136)
      (Int.mul_nonneg (Int.add_nonneg (Int.mul_nonneg hc.2.2.1 (by decide)) hc.2.1.1) (by decide))
      (Int.mul_lt_mul_of_pos_right (by have := Int.mul_lt_mul_of_pos_right hc.2.2.2 (by decide : (0 : Int) < B136); have := hc.2.1.2; rw [hB136]; omega) (by decide)) (by decide)
  have hpkEq : (c.c2 * Int.ofNat (2 ^ 136) + c.c1) * Int.ofNat (2 ^ 136) + c.c0 = pack17 c :=
    pack17_horner c.c0 c.c1 c.c2
  have haddComm : c.c1 + c.c2 * Int.ofNat (2 ^ 136) = c.c2 * Int.ofNat (2 ^ 136) + c.c1 := Int.add_comm _ _
  have haddComm2 : c.c0 + (c.c2 * Int.ofNat (2 ^ 136) + c.c1) * Int.ofNat (2 ^ 136) = pack17 c := by
    rw [Int.add_comm]; exact hpkEq
  have haccEFC : accEF.canonical :=
    ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have hmulF : FitsNum (mulCol17Pk (colsk alpha) accEF) := mv2_fitsNum_mulCol17Pk halpha haccEFC
  have hlk11 := mv2FnLookup_of_hasTable htbl (show fnLookup miniVmV2_fnTable (encodeScriptNum 11) = some mv2FnBody_11 by
    rw [show encodeScriptNum 11 = ByteArray.mk #[0x0b] from encodeScriptNum_of_pos_bytes 11 [0x0b] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact mv2FnLookup_11)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 27 + (1 + (1 + 0))))))))))))))))))) (by decide)
  apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b136_bytes_eq]
  apply rt_lshift hcfg hact (by decide) rfl (fitsNum_canon hc.2.2) (fitsNum_small 136 (by decide)) (by decide) hsh1F
  apply rt_add hcfg hact (by decide) rfl (fitsNum_canon hc.2.1) hsh1F (by rw [haddComm]; exact hadd1F)
  rw [haddComm]
  apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b136_bytes_eq]
  apply rt_lshift hcfg hact (by decide) rfl hadd1F (fitsNum_small 136 (by decide)) (by decide) hsh2F
  apply rt_add hcfg hact (by decide) rfl (fitsNum_canon hc.1) hsh2F (by rw [haddComm2]; exact fitsNum_pack17 hc)
  rw [haddComm2]
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 11 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn11_MUL_COL17_PK hact (by decide) rfl hlk11 decode_mv2FnBody_11
    ⟨hcfg, rfl, rfl, rfl, alpha, x0, x1, x2, _, halpha, hx0, hx1, hx2, rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  apply rt_add hcfg hact (by decide) rfl hmulF (fitsNum_pack17 hc) hresF
  exact runsTo_refl _

/-! ## Section 3: `fn31` (`UNP_ADD_DUP3_MUL`, 12 B, 12 ops) -/

def mv2FnOps_31 : Array Opcode :=
  #[.opSmallInt 7, .opInvoke, .opSmallInt 2, .opInvoke,
    .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick,
    .opSmallInt 1, .opInvoke]

theorem decode_mv2FnBody_31 : decodeBytecode mv2FnBody_31 = some mv2FnOps_31 :=
  decode_of_list_eq mv2FnBody_31 mv2FnOps_31 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_mv2_fn31_UNP_ADD_DUP3_MUL :
    FnSpec mv2FnOps_31 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 98 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (a m : EF3) (rest : List ByteArray),
        bs.size = 24 ∧ (decodeEF3_24 bs).canonical ∧ a.canonical ∧ m.canonical ∧
        let res := EF3.mul (EF3.add a (decodeEF3_24 bs)) m
        sin = bs :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 ::
              encodeScriptNum m.c2 :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: rest ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 ::
               encodeScriptNum m.c2 :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, bs, a, m, rest, hbs, hbcan, ha, hm, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk7 := mv2FnLookup_of_hasTable htbl (show fnLookup miniVmV2_fnTable (encodeScriptNum 7) = some mv2FnBody_7 by
    rw [show encodeScriptNum 7 = ByteArray.mk #[0x07] from encodeScriptNum_of_pos_bytes 7 [0x07] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact mv2FnLookup_7)
  have hlk2 := mv2FnLookup_of_hasTable htbl (show fnLookup miniVmV2_fnTable (encodeScriptNum 2) = some mv2FnBody_2 by
    rw [show encodeScriptNum 2 = ByteArray.mk #[0x02] from encodeScriptNum_of_pos_bytes 2 [0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact mv2FnLookup_2)
  have hlk1 := mv2FnLookup_of_hasTable htbl (show fnLookup miniVmV2_fnTable (encodeScriptNum 1) = some mv2FnBody_1 by
    rw [show encodeScriptNum 1 = ByteArray.mk #[0x01] from encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact mv2FnLookup_1)
  apply rt_cast_cost (c1 := 1 + (1 + 24 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 46 + 0)))))))))))) (by decide)
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn7_UNP_EF hact (by decide) rfl hlk7 decode_mv2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, bs, _, hbs, hbcan, rfl, rfl⟩
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn2_ADDE hact (by decide) rfl hlk2 decode_mv2FnBody_2
    ⟨hcfg, rfl, rfl, rfl, a, decodeEF3_24 bs, _, ha, hbcan, rfl, rfl⟩
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn1_MULE hact (by decide) rfl hlk1 decode_mv2FnBody_1
    ⟨hcfg, htbl, rfl, rfl, rfl, EF3.add a (decodeEF3_24 bs), m, _, mv2_ef3_add_canon _ _, hm, rfl, rfl⟩
  exact runsTo_refl _

/-! ## Section 4: `fn37` (`AIR_BOOL_CHK`, 33 B, 15 ops) -/

def mv2FnOps_37 : Array Opcode :=
  #[.opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opRot,
    .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]),
    .opAdd,
    .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]),
    .opMod, .opRot, .opRot, .opSmallInt 1, .opInvoke]

theorem decode_mv2FnBody_37 : decodeBytecode mv2FnBody_37 = some mv2FnOps_37 :=
  decode_of_list_eq mv2FnBody_37 mv2FnOps_37 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

private theorem pMinus1_bytes_eq :
    ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum (P - 1) := by
  symm; exact encodeScriptNum_of_pos_bytes 18446744069414584320 [0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff] _
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cert_mv2_fn37_AIR_BOOL_CHK :
    FnSpec mv2FnOps_37 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 61 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x : EF3) (rest : List ByteArray),
        x.canonical ∧
        let res := EF3.mul x (ef3SubBase x 1)
        sin = encodeScriptNum x.c2 :: encodeScriptNum x.c1 :: encodeScriptNum x.c0 :: rest ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, x, rest, hx, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk1 := mv2FnLookup_of_hasTable htbl (show fnLookup miniVmV2_fnTable (encodeScriptNum 1) = some mv2FnBody_1 by
    rw [show encodeScriptNum 1 = ByteArray.mk #[0x01] from encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact mv2FnLookup_1)
  have hpm1F : FitsNum (P - 1) := fitsNum_of_nonneg_lt (bound := P) (by decide) (by decide) (by decide)
  have hpF : FitsNum P := fitsNum_of_nonneg_lt (bound := P + 1) (by decide) (by decide) (by decide)
  have haddF : FitsNum (x.c0 + (P - 1)) :=
    fitsNum_of_nonneg_lt (bound := P + P) (by have := hx.1.1; have : (1 : Int) ≤ P := (by decide); omega)
      (by have := hx.1.2; omega) (by decide)
  have hsubC : (ef3SubBase x 1).canonical :=
    ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have hmodEq : Int.tmod (x.c0 + (P - 1)) P = (ef3SubBase x 1).c0 := by
    have hnn : 0 ≤ x.c0 + (P - 1) := by have := hx.1.1; have : (1 : Int) ≤ P := (by decide); omega
    rw [Int.tmod_eq_emod_of_nonneg hnn]
    unfold ef3SubBase
    have h1 : (1 : Int) % P = 1 := by decide
    rw [h1]; congr 1; omega
  have hc1Eq : x.c1 = (ef3SubBase x 1).c1 := (Int.emod_eq_of_lt hx.2.1.1 hx.2.1.2).symm
  have hc2Eq : x.c2 = (ef3SubBase x 1).c2 := (Int.emod_eq_of_lt hx.2.2.1 hx.2.2.2).symm
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 46 + 0))))))))))))))) (by decide)
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [pMinus1_bytes_eq]
  apply rt_add hcfg hact (by decide) rfl (fitsNum_canon hx.1) hpm1F haddF
  apply rt_push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [show ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum P from encodeScriptNum_pGoldilocks.symm]
  apply rt_mod hcfg hact (by decide) rfl haddF hpF (by decide) (by rw [hmodEq]; exact fitsNum_canon hsubC.1)
  rw [hmodEq]
  apply rt_rot hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn1_MULE hact (by decide) rfl hlk1 decode_mv2FnBody_1
    ⟨hcfg, htbl, rfl, rfl, rfl, x, ef3SubBase x 1, rest, hx, hsubC, by rw [← hc1Eq, ← hc2Eq], rfl⟩
  exact runsTo_refl _

/-! ## Section 5: `fn46` (`SWAP_SPLIT24_OBS_SQZ`, 16 B, 13 ops) -/

def mv2FnOps_46 : Array Opcode :=
  #[.opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opRot,
    .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opSmallInt 3, .opInvoke, .opToAltStack]

theorem decode_mv2FnBody_46 : decodeBytecode mv2FnBody_46 = some mv2FnOps_46 :=
  decode_of_list_eq mv2FnBody_46 mv2FnOps_46 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

private theorem b24_eq : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) := by
  symm; exact encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cert_mv2_fn46_SWAP_SPLIT24_OBS_SQZ :
    FnSpec mv2FnOps_46 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ fnOut = fn ∧
      ∃ (st msg24 tail : ByteArray) (k : Nat) (rest : List ByteArray),
        st.size ≤ 64 ∧ msg24.size = 24 ∧ (msg24 ++ tail).size ≤ 10000 ∧
        let st1 := obsSpec st msg24
        SqzAcceptsAt k st1 ∧
        let (st2, r) := sqzEfIter k st1
        cost = 40 + 39 * (k + 1) ∧
        sin = st :: (msg24 ++ tail) :: rest ∧
        sout = st2 :: tail :: msg24 :: rest ∧
        altOut = encodeEF3_24 r :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hfn, st, msg24, tail, k, rest, hstSz, hm24, htotSz, hsqz, hcost, hsin, hsout, haltOut⟩ cs ctrl hact
  subst hfn; subst hcost; subst hsin; subst hsout; subst haltOut
  let st1 := obsSpec st msg24
  let r := (sqzEfIter k st1).2
  have hrC : r.canonical := sqzEfIter_canonical k st1 hsqz
  have hst1Sz : st1.size = 32 := sha256_size _
  have hlk34 := mv2FnLookup_of_hasTable htbl mv2FnLookup_34
  have hlk19 := mv2FnLookup_of_hasTable htbl mv2FnLookup_19
  have hlk3 := mv2FnLookup_of_hasTable htbl (show fnLookup miniVmV2_fnTable (encodeScriptNum 3) = some mv2FnBody_3 by
    rw [show encodeScriptNum 3 = ByteArray.mk #[0x03] from encodeScriptNum_of_pos_bytes 3 [0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact mv2FnLookup_3)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 6 + (1 + (1 + (1 + 39 * (k + 1)) + (1 + (1 + 20 + (1 + 0))))))))))))) (by omega)
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b24_eq]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 24 (by decide)) (by rw [mv2_ba_size_append, hm24]; omega)
  rw [mv2_ba_extract_append_left msg24 tail hm24, mv2_ba_extract_append_right msg24 tail hm24]
  apply rt_rot hact (by decide) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x22]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv2_fn34_OBS hact (by decide) rfl hlk34 decode_mv2FnBody_34
    ⟨hcfg, rfl, rfl, rfl, msg24, st, _, by omega, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv2_fn19_SQZ_EF hact (by decide) rfl hlk19 decode_mv2FnBody_19
    ⟨hcfg, rfl, rfl, k, st1, _, by omega, hsqz, rfl, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn3_PK_EF hact (by decide) rfl hlk3 decode_mv2FnBody_3
    ⟨hcfg, rfl, rfl, rfl, r, _, hrC, rfl, rfl⟩
  apply rt_toAlt hact (by decide) rfl
  exact runsTo_refl _

/-! ## Section 6: `fn49` (`SPLIT_UNP_MUL_ADD_EQ`, 19 B, 19 ops) -/

def mv2FnOps_49 : Array Opcode :=
  #[.opSplit, .opNip, .opSmallInt 7, .opInvoke, .opSmallInt 1, .opInvoke,
    .opSmallInt 2, .opInvoke, .opSmallInt 3, .opInvoke,
    .opSmallInt 7, .opRoll, .opSmallInt 7, .opRoll, .opSmallInt 7, .opRoll,
    .opSmallInt 3, .opInvoke, .opEqualVerify]

theorem decode_mv2FnBody_49 : decodeBytecode mv2FnBody_49 = some mv2FnOps_49 :=
  decode_of_list_eq mv2FnBody_49 mv2FnOps_49 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_mv2_fn49_SPLIT_UNP_MUL_ADD_EQ :
    FnSpec mv2FnOps_49 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 145 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob m0 m1 m2 m3 : ByteArray) (off : Nat) (mulBy addTo exp : EF3) (rest : List ByteArray),
        FitsNum (Int.ofNat off) ∧ blob.size = off + 24 ∧
        let v := decodeEF3_24 (blob.extract off (off + 24))
        v.canonical ∧ mulBy.canonical ∧ addTo.canonical ∧ exp.canonical ∧
        EF3.add addTo (EF3.mul mulBy v) = exp ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob ::
              encodeScriptNum mulBy.c2 :: encodeScriptNum mulBy.c1 :: encodeScriptNum mulBy.c0 ::
              encodeScriptNum addTo.c2 :: encodeScriptNum addTo.c1 :: encodeScriptNum addTo.c0 ::
              m0 :: m1 :: m2 :: m3 ::
              encodeScriptNum exp.c2 :: encodeScriptNum exp.c1 :: encodeScriptNum exp.c0 :: rest ∧
        sout = m0 :: m1 :: m2 :: m3 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, blob, m0, m1, m2, m3, off, mulBy, addTo, exp, rest, hoffF, hsz, hvC, hmulC, haddC, hexpC, heq, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let v := decodeEF3_24 (blob.extract off (off + 24))
  have hvs : (blob.extract off (off + 24)).size = 24 := by
    rw [ba_size_extract blob off (off + 24) (by omega)]; omega
  have hlk7 := mv2FnLookup_of_hasTable htbl (show fnLookup miniVmV2_fnTable (encodeScriptNum 7) = some mv2FnBody_7 by
    rw [show encodeScriptNum 7 = ByteArray.mk #[0x07] from encodeScriptNum_of_pos_bytes 7 [0x07] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact mv2FnLookup_7)
  have hlk1 := mv2FnLookup_of_hasTable htbl (show fnLookup miniVmV2_fnTable (encodeScriptNum 1) = some mv2FnBody_1 by
    rw [show encodeScriptNum 1 = ByteArray.mk #[0x01] from encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact mv2FnLookup_1)
  have hlk2 := mv2FnLookup_of_hasTable htbl (show fnLookup miniVmV2_fnTable (encodeScriptNum 2) = some mv2FnBody_2 by
    rw [show encodeScriptNum 2 = ByteArray.mk #[0x02] from encodeScriptNum_of_pos_bytes 2 [0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact mv2FnLookup_2)
  have hlk3 := mv2FnLookup_of_hasTable htbl (show fnLookup miniVmV2_fnTable (encodeScriptNum 3) = some mv2FnBody_3 by
    rw [show encodeScriptNum 3 = ByteArray.mk #[0x03] from encodeScriptNum_of_pos_bytes 3 [0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact mv2FnLookup_3)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 20 + (1 + 0))))))))))))))))))) (by decide)
  apply rt_split hcfg hact (by decide) rfl hoffF (by omega)
  rw [hsz]
  apply rt_nip hact (by decide) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn7_UNP_EF hact (by decide) rfl hlk7 decode_mv2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, blob.extract off (off + 24), _, hvs, hvC, rfl, rfl⟩
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn1_MULE hact (by decide) rfl hlk1 decode_mv2FnBody_1
    ⟨hcfg, htbl, rfl, rfl, rfl, mulBy, v, _, hmulC, hvC, rfl, rfl⟩
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn2_ADDE hact (by decide) rfl hlk2 decode_mv2FnBody_2
    ⟨hcfg, rfl, rfl, rfl, addTo, EF3.mul mulBy v, _, haddC, mv2_ef3_mul_canon _ _, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn3_PK_EF hact (by decide) rfl hlk3 decode_mv2FnBody_3
    ⟨hcfg, rfl, rfl, rfl, EF3.add addTo (EF3.mul mulBy v), _, mv2_ef3_add_canon _ _, rfl, rfl⟩
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn3_PK_EF hact (by decide) rfl hlk3 decode_mv2FnBody_3
    ⟨hcfg, rfl, rfl, rfl, exp, _, hexpC, rfl, rfl⟩
  rw [heq]
  apply rt_eqVerify hact (by decide) rfl rfl
  exact runsTo_refl _

/-! ## Section 7: `fn51` (`ALT2_UNP_COLSK_ACCUM`, 20 B, 19 ops) -/

def mv2FnOps_51 : Array Opcode :=
  #[.opFromAltStack, .opFromAltStack, .opDup, .opToAltStack, .opSwap, .opToAltStack,
    .opSmallInt 4, .opInvoke, .opSmallInt 16, .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x4d]), .opInvoke,
    .opFromAltStack, .opDup, .opToAltStack, .opSmallInt 4, .opInvoke, .opSmallInt 8, .opPick]

theorem decode_mv2FnBody_51 : decodeBytecode mv2FnBody_51 = some mv2FnOps_51 :=
  decode_of_list_eq mv2FnBody_51 mv2FnOps_51 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_mv2_fn51_ALT2_UNP_COLSK_ACCUM :
    FnSpec mv2FnOps_51 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs0 bs1 t0 t1 t2 : ByteArray) (c0 : Int) (cs : List Int) (rest : List ByteArray) (altRest : List ByteArray),
        bs0.size = 24 ∧ bs1.size = 24 ∧
        let a0 := decodeEF3_24 bs0; let a1 := decodeEF3_24 bs1
        a0.canonical ∧ a1.canonical ∧ cs ≠ [] ∧ cs.length ≤ 1000 ∧
        HornerValid a1 c0 cs ∧
        let n := cs.length + 1
        let ev := unpack17EF3 (hornerPack17 a1 c0 cs)
        cost = 156 + 47 * cs.length ∧
        alt = bs0 :: bs1 :: altRest ∧
        sin = encodeScriptNum (Int.ofNat n) :: encodeScriptNum c0 :: (cs.map encodeScriptNum ++ t0 :: t1 :: t2 :: rest) ∧
        sout = t2 :: encodeScriptNum a0.c2 :: encodeScriptNum a0.c1 :: encodeScriptNum a0.c0 ::
               encodeScriptNum ev.c2 :: encodeScriptNum ev.c1 :: encodeScriptNum ev.c0 :: t0 :: t1 :: t2 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, bs0, bs1, t0, t1, t2, c0, cs, rest, altRest, h0s, h1s, ha0, ha1, hne, hlen, hval, hcost, haltIn, hsin, hsout⟩ cs0 ctrl hact
  subst halt; subst hfn; subst hcost; subst haltIn; subst hsin; subst hsout
  have hlk4 := mv2FnLookup_of_hasTable htbl (show fnLookup miniVmV2_fnTable (encodeScriptNum 4) = some mv2FnBody_4 by
    rw [show encodeScriptNum 4 = ByteArray.mk #[0x04] from encodeScriptNum_of_pos_bytes 4 [0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact mv2FnLookup_4)
  have hlk16 := mv2FnLookup_of_hasTable htbl (show fnLookup miniVmV2_fnTable (encodeScriptNum 16) = some mv2FnBody_16 by
    rw [show encodeScriptNum 16 = ByteArray.mk #[0x10] from encodeScriptNum_of_pos_bytes 16 [0x10] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact mv2FnLookup_16)
  have hlk77 := mv2FnLookup_of_hasTable htbl mv2FnLookup_77
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 61 + (1 + (1 + (32 + 47 * cs.length) + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 0))))))))))))))))))) (by omega)
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_dup hact (by decide) rfl
  apply rt_toAlt hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn4_UNPF_FAST hact (by decide) rfl hlk4 decode_mv2FnBody_4
    ⟨hcfg, htbl, rfl, rfl, rfl, bs1, _, h1s, rfl, rfl⟩
  apply rt_smallInt 16 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn16_COLSK hact (by decide) rfl hlk16 decode_mv2FnBody_16
    ⟨hcfg, htbl, rfl, rfl, rfl, decodeEF3_24 bs1, _, ha1, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x4d]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv2_fn77_ACCUM_COL17_LOOP hact (by decide) rfl hlk77 decode_mv2FnBody_77
    ⟨hcfg, htbl, rfl, rfl, decodeEF3_24 bs1, c0, cs, t0 :: t1 :: t2 :: rest, ha1, hne, hlen, hval, rfl, rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  apply rt_dup hact (by decide) rfl
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn4_UNPF_FAST hact (by decide) rfl hlk4 decode_mv2FnBody_4
    ⟨hcfg, htbl, rfl, rfl, rfl, bs0, _, h0s, rfl, rfl⟩
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) rfl
  exact runsTo_refl _

/-! ## Section 8: `fn64` (`DOT_EF_8`, 44 B, 42 ops) -/

def mv2FnOps_64 : Array Opcode :=
  #[.push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty,
    .opBegin, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack,
    .opSmallInt 4, .opInvoke,
    .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack,
    .opSmallInt 4, .opInvoke,
    .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke,
    .opFromAltStack, .opFromAltStack, .opSwap, .opSize, .opNot, .opToAltStack,
    .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll,
    .opFromAltStack, .opUntil,
    .opSmallInt 4, .opRoll, .opDrop, .opSmallInt 3, .opRoll, .opDrop]

set_option maxRecDepth 20000 in
theorem decode_mv2FnBody_64 : decodeBytecode mv2FnBody_64 = some mv2FnOps_64 :=
  decode_of_list_eq mv2FnBody_64 mv2FnOps_64 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

private def ef3DotAcc : List EF3 → List EF3 → EF3 → EF3
  | a :: as, b :: bs, acc => ef3DotAcc as bs (EF3.add acc (EF3.mul a b))
  | _, _, acc => acc

private theorem decodeEF3List_split_head (bs : ByteArray) (n : Nat) (hsz : bs.size = 24 * (n + 1)) :
    decodeEF3List bs (n + 1) = decodeEF3_24 (bs.extract 0 24) :: decodeEF3List (bs.extract 24 (24 * (n + 1))) n := by
  induction n generalizing bs with
  | zero => simp [decodeEF3List]
  | succ m ih =>
    have hpre : decodeEF3List (bs.extract 0 (24 * (m + 1))) (m + 1) = decodeEF3List bs (m + 1) :=
      mv2_decodeEF3List_extract_prefix bs (m + 1) (m + 1) (Nat.le_refl _) (by omega)
    have hih := ih (bs.extract 0 (24 * (m + 1))) (by rw [ba_size_extract _ 0 _ (by omega)]; omega)
    rw [hpre] at hih
    change decodeEF3List bs (m + 1) ++ [decodeEF3_24 (bs.extract (24 * (m + 1)) (24 * (m + 1 + 1)))] =
           decodeEF3_24 (bs.extract 0 24) ::
             (decodeEF3List (bs.extract 24 (24 * (m + 1 + 1))) m ++
               [decodeEF3_24 ((bs.extract 24 (24 * (m + 1 + 1))).extract (24 * m) (24 * (m + 1)))])
    rw [hih, List.cons_append]
    have hhd : (bs.extract 0 (24 * (m + 1))).extract 0 24 = bs.extract 0 24 := by
      have h1 := ba_extract_extract bs 0 (24 * (m + 1)) 0 24 (by omega) (by omega)
      simpa using h1
    have htl1 : decodeEF3List ((bs.extract 0 (24 * (m + 1))).extract 24 (24 * (m + 1))) m =
                decodeEF3List (bs.extract 24 (24 * (m + 1 + 1))) m := by
      have htl := mv2_decodeEF3List_extract_prefix (bs.extract 24 (24 * (m + 1 + 1))) m m (Nat.le_refl _)
        (by rw [ba_size_extract _ 24 _ (by omega)]; omega)
      have hex : (bs.extract 0 (24 * (m + 1))).extract 24 (24 * (m + 1)) =
                 (bs.extract 24 (24 * (m + 1 + 1))).extract 0 (24 * m) := by
        have ha := ba_extract_extract bs 0 (24 * (m + 1)) 24 (24 * m) (by omega) (by omega)
        have hb := ba_extract_extract bs 24 (24 * (m + 1 + 1)) 0 (24 * m) (by omega) (by omega)
        rw [show 24 + 24 * m = 24 * (m + 1) by omega] at ha
        rw [show 0 + 24 * m = 24 * m by omega, show 24 + 0 = 24 by omega, show 24 + 24 * m = 24 * (m + 1) by omega] at hb
        rw [ha, hb]
      rw [hex]; exact htl
    have htl2 : bs.extract (24 * (m + 1)) (24 * (m + 1 + 1)) =
                (bs.extract 24 (24 * (m + 1 + 1))).extract (24 * m) (24 * (m + 1)) := by
      have hb := ba_extract_extract bs 24 (24 * (m + 1 + 1)) (24 * m) 24 (by omega) (by omega)
      rw [show 24 * m + 24 = 24 * (m + 1) by omega, show 24 + 24 * m = 24 * (m + 1) by omega,
          show 24 * (m + 1) + 24 = 24 * (m + 1 + 1) by omega] at hb
      exact hb.symm
    rw [hhd, htl1, htl2]

private theorem fn64_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (rest altOut : List ByteArray) :
    ∀ (n : Nat) (aBuf bBuf : ByteArray) (acc : EF3),
      1 ≤ n → n ≤ 128 → aBuf.size = 24 * n → bBuf.size = 24 * n →
      acc.canonical →
      (∀ i < n, (decodeEF3_24 (aBuf.extract (24 * i) (24 * (i + 1)))).canonical) →
      (∀ i < n, (decodeEF3_24 (bBuf.extract (24 * i) (24 * (i + 1)))).canonical) →
      RunsTo (138 * n)
        { ops := mv2FnOps_64, ip := 4, codeSep := cs,
          stack := encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 ::
                   bBuf :: aBuf :: rest,
          altStack := altOut, controlStack := .loop 3 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_64, ip := 36, codeSep := cs,
          stack := encodeScriptNum (ef3DotAcc (decodeEF3List aBuf n) (decodeEF3List bBuf n) acc).c2 ::
                   encodeScriptNum (ef3DotAcc (decodeEF3List aBuf n) (decodeEF3List bBuf n) acc).c1 ::
                   encodeScriptNum (ef3DotAcc (decodeEF3List aBuf n) (decodeEF3List bBuf n) acc).c0 ::
                   ByteArray.empty :: ByteArray.empty :: rest,
          altStack := altOut, controlStack := ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 3 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk4 := mv2FnLookup_of_hasTable htbl (show fnLookup miniVmV2_fnTable (encodeScriptNum 4) = some mv2FnBody_4 by
    rw [show encodeScriptNum 4 = ByteArray.mk #[0x04] from encodeScriptNum_of_pos_bytes 4 [0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact mv2FnLookup_4)
  have hlk1 := mv2FnLookup_of_hasTable htbl (show fnLookup miniVmV2_fnTable (encodeScriptNum 1) = some mv2FnBody_1 by
    rw [show encodeScriptNum 1 = ByteArray.mk #[0x01] from encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact mv2FnLookup_1)
  have hlk2 := mv2FnLookup_of_hasTable htbl (show fnLookup miniVmV2_fnTable (encodeScriptNum 2) = some mv2FnBody_2 by
    rw [show encodeScriptNum 2 = ByteArray.mk #[0x02] from encodeScriptNum_of_pos_bytes 2 [0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact mv2FnLookup_2)
  intro n
  induction n with
  | zero => intro _ _ _ h1; omega
  | succ m ih =>
    intro aBuf bBuf acc _ hm haSz hbSz hacc haC hbC
    let a0Bs := aBuf.extract 0 24
    let aTail := aBuf.extract 24 (24 * (m + 1))
    let b0Bs := bBuf.extract 0 24
    let bTail := bBuf.extract 24 (24 * (m + 1))
    let a0 := decodeEF3_24 a0Bs
    let b0 := decodeEF3_24 b0Bs
    let prod := EF3.mul a0 b0
    let acc' := EF3.add acc prod
    have ha0Sz : a0Bs.size = 24 := by rw [ba_size_extract _ 0 24 (by omega)]; omega
    have hb0Sz : b0Bs.size = 24 := by rw [ba_size_extract _ 0 24 (by omega)]; omega
    have haTailSz : aTail.size = 24 * m := by rw [ba_size_extract _ 24 _ (by omega)]; omega
    have hbTailSz : bTail.size = 24 * m := by rw [ba_size_extract _ 24 _ (by omega)]; omega
    have ha0C : a0.canonical := haC 0 (by omega)
    have hb0C : b0.canonical := hbC 0 (by omega)
    have hprodC : prod.canonical := mv2_ef3_mul_canon _ _
    have hacc'C : acc'.canonical := mv2_ef3_add_canon _ _
    have hBody : RunsTo 137
        { ops := mv2FnOps_64, ip := 4, codeSep := cs,
          stack := encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 ::
                   bBuf :: aBuf :: rest,
          altStack := altOut, controlStack := .loop 3 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_64, ip := 35, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) ::
                   encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 ::
                   bTail :: aTail :: rest,
          altStack := altOut, controlStack := .loop 3 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))))))))) (by decide)
      apply rt_smallInt 4 hact1 (by decide) rfl
      apply rt_roll hcfg hact1 (by decide) rfl (fitsNum_small 4 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      rw [b24_eq]
      apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 24 (by decide)) (by omega)
      rw [haSz]
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_smallInt 4 hact1 (by decide) rfl
      apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by decide) rfl hlk4 decode_mv2FnBody_4
        ⟨hcfg, htbl, rfl, rfl, rfl, a0Bs, _, ha0Sz, rfl, rfl⟩
      apply rt_smallInt 6 hact1 (by decide) rfl
      apply rt_roll hcfg hact1 (by decide) rfl (fitsNum_small 6 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      rw [b24_eq]
      apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 24 (by decide)) (by omega)
      rw [hbSz]
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_smallInt 4 hact1 (by decide) rfl
      apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by decide) rfl hlk4 decode_mv2FnBody_4
        ⟨hcfg, htbl, rfl, rfl, rfl, b0Bs, _, hb0Sz, rfl, rfl⟩
      apply rt_smallInt 1 hact1 (by decide) rfl
      apply rt_invoke cert_mv2_fn1_MULE hact1 (by decide) rfl hlk1 decode_mv2FnBody_1
        ⟨hcfg, htbl, rfl, rfl, rfl, a0, b0, _, ha0C, hb0C, rfl, rfl⟩
      apply rt_smallInt 2 hact1 (by decide) rfl
      apply rt_invoke cert_mv2_fn2_ADDE hact1 (by decide) rfl hlk2 decode_mv2FnBody_2
        ⟨hcfg, rfl, rfl, rfl, acc, prod, _, hacc, hprodC, rfl, rfl⟩
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_swap hact1 (by decide) rfl
      apply rt_size hact1 (by decide) rfl
      have hbTailSz' : (bBuf.extract 24 (24 * (m + 1))).data.size = 24 * m := hbTailSz
      rw [hbTailSz']
      apply rt_not hcfg hact1 (by decide) rfl (fitsNum_small (24 * m) (by omega))
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_smallInt 4 hact1 (by decide) rfl
      apply rt_roll hcfg hact1 (by decide) rfl (fitsNum_small 4 (by decide)) rfl
      apply rt_smallInt 4 hact1 (by decide) rfl
      apply rt_roll hcfg hact1 (by decide) rfl (fitsNum_small 4 (by decide)) rfl
      apply rt_smallInt 4 hact1 (by decide) rfl
      apply rt_roll hcfg hact1 (by decide) rfl (fitsNum_small 4 (by decide)) rfl
      apply rt_fromAlt hact1 (by decide) rfl
      exact runsTo_refl _
    rw [decodeEF3List_split_head aBuf m haSz, decodeEF3List_split_head bBuf m hbSz]
    simp only [ef3DotAcc]
    cases m with
    | zero =>
      have haE : aTail = ByteArray.empty := by
        apply ba_ext; apply Array.ext
        · change aTail.size = 0; rw [haTailSz]
        · intro i hi; change i < aTail.size at hi; omega
      have hbE : bTail = ByteArray.empty := by
        apply ba_ext; apply Array.ext
        · change bTail.size = 0; rw [hbTailSz]
        · intro i hi; change i < bTail.size at hi; omega
      have hcond : (Int.ofNat (24 * 0) == 0) = true := rfl
      rw [hcond, haE, hbE] at hBody
      have hExit := runsTo_until_exit
        { ops := mv2FnOps_64, ip := 35, codeSep := cs,
          stack := encodeScriptNum 1 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 ::
                   ByteArray.empty :: ByteArray.empty :: rest,
          altStack := altOut, controlStack := .loop 3 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        3 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp; decide) rfl rfl rfl mv2_toBool_one
      exact rt_cast_cost (by omega) (runsTo_trans hBody hExit)
    | succ m' =>
      have hcond : (Int.ofNat (24 * (m' + 1)) == 0) = false := by
        simp [BEq.beq]; omega
      rw [hcond] at hBody
      have hCont := runsTo_until_continue
        { ops := mv2FnOps_64, ip := 35, codeSep := cs,
          stack := encodeScriptNum 0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 ::
                   bTail :: aTail :: rest,
          altStack := altOut, controlStack := .loop 3 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        3 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp; decide) rfl rfl rfl mv2_toBool_zero
      have haTailC : ∀ i < m' + 1, (decodeEF3_24 (aTail.extract (24 * i) (24 * (i + 1)))).canonical := by
        intro i hi
        have hex := ba_extract_extract aBuf 24 (24 * (m' + 1 + 1)) (24 * i) 24 (by omega) (by omega)
        rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
            show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at hex
        dsimp only [aTail]; rw [hex]; exact haC (i + 1) (by omega)
      have hbTailC : ∀ i < m' + 1, (decodeEF3_24 (bTail.extract (24 * i) (24 * (i + 1)))).canonical := by
        intro i hi
        have hex := ba_extract_extract bBuf 24 (24 * (m' + 1 + 1)) (24 * i) 24 (by omega) (by omega)
        rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
            show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at hex
        dsimp only [bTail]; rw [hex]; exact hbC (i + 1) (by omega)
      have hrec := ih aTail bTail acc' (by omega) (by omega) haTailSz hbTailSz hacc'C haTailC hbTailC
      exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hrec)

private theorem ef3_add_assoc (a b c : EF3) :
    EF3.add (EF3.add a b) c = EF3.add a (EF3.add b c) := by
  have h : ∀ x y z : Int, ((x + y) % P + z) % P = (x + (y + z) % P) % P := fun x y z => by
    rw [Int.add_emod ((x + y) % P) z, Int.emod_emod, ← Int.add_emod, Int.add_assoc,
        Int.add_emod x (y + z), ← Int.emod_emod (y + z) P, ← Int.add_emod, Int.emod_emod]
  unfold EF3.add fAdd
  rw [h a.c0 b.c0 c.c0, h a.c1 b.c1 c.c1, h a.c2 b.c2 c.c2]

private theorem ef3_add_zero_left (a : EF3) (ha : a.canonical) :
    EF3.add EF3.zero a = a := by
  cases a; unfold EF3.add EF3.zero fAdd
  simp [Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2]

private theorem ef3DotAcc_eq_add (as bs : List EF3) (acc : EF3) (hacc : acc.canonical)
    (hlen : as.length = bs.length) :
    ef3DotAcc as bs acc = EF3.add acc (ef3Dot as bs) := by
  induction as generalizing bs acc with
  | nil =>
    cases bs with
    | nil =>
      simp only [ef3DotAcc, ef3Dot]
      cases acc; unfold EF3.add EF3.zero fAdd
      simp [Int.emod_eq_of_lt hacc.1.1 hacc.1.2, Int.emod_eq_of_lt hacc.2.1.1 hacc.2.1.2, Int.emod_eq_of_lt hacc.2.2.1 hacc.2.2.2]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [ef3DotAcc, ef3Dot]
      rw [ih bs (EF3.add acc (EF3.mul a b)) (mv2_ef3_add_canon _ _) (by simp at hlen; exact hlen), ef3_add_assoc]

theorem cert_mv2_fn64_DOT_EF_8 :
    FnSpec mv2FnOps_64 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (aBuf bBuf : ByteArray) (rest : List ByteArray),
        1 ≤ n ∧ n ≤ 128 ∧ aBuf.size = 24 * n ∧ bBuf.size = 24 * n ∧
        (∀ i < n, (decodeEF3_24 (aBuf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < n, (decodeEF3_24 (bBuf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        let dot := ef3Dot (decodeEF3List aBuf n) (decodeEF3List bBuf n)
        cost = 10 + 138 * n ∧
        sin = bBuf :: aBuf :: rest ∧
        sout = encodeScriptNum dot.c2 :: encodeScriptNum dot.c1 :: encodeScriptNum dot.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, n, aBuf, bBuf, rest, hn1, hn128, haSz, hbSz, haC, hbC, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hlenA : (decodeEF3List aBuf n).length = n := mv2_decodeEF3List_length aBuf n
  have hlenB : (decodeEF3List bBuf n).length = n := mv2_decodeEF3List_length bBuf n
  have hdotC : (ef3Dot (decodeEF3List aBuf n) (decodeEF3List bBuf n)).canonical := by
    have hgen : ∀ l1 l2, (ef3Dot l1 l2).canonical := by
      intro l1; induction l1 with
      | nil => intro l2; simp only [ef3Dot]; exact mv2_ef3_zero_canon
      | cons a as _ =>
        intro l2; cases l2 with
        | nil => simp only [ef3Dot]; exact mv2_ef3_zero_canon
        | cons b bs => simp only [ef3Dot]; exact mv2_ef3_add_canon _ _
    exact hgen _ _
  have hdotEq : ef3DotAcc (decodeEF3List aBuf n) (decodeEF3List bBuf n) EF3.zero =
      ef3Dot (decodeEF3List aBuf n) (decodeEF3List bBuf n) := by
    rw [ef3DotAcc_eq_add _ _ EF3.zero mv2_ef3_zero_canon (by rw [hlenA, hlenB]), ef3_add_zero_left _ hdotC]
  have hPre : RunsTo 4
      { ops := mv2FnOps_64, ip := 0, codeSep := cs, stack := bBuf :: aBuf :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_64, ip := 4, codeSep := cs,
        stack := encodeScriptNum EF3.zero.c2 :: encodeScriptNum EF3.zero.c1 :: encodeScriptNum EF3.zero.c0 ::
                 bBuf :: aBuf :: rest,
        altStack := altOut, controlStack := .loop 3 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
    exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
  have hLoop := fn64_loop tx idx cfg fnOut hcfg htbl cs ctrl hact rest altOut n aBuf bBuf EF3.zero hn1 hn128 haSz hbSz mv2_ef3_zero_canon haC hbC
  rw [hdotEq] at hLoop
  have hPost : RunsTo 6
      { ops := mv2FnOps_64, ip := 36, codeSep := cs,
        stack := encodeScriptNum (ef3Dot (decodeEF3List aBuf n) (decodeEF3List bBuf n)).c2 ::
                 encodeScriptNum (ef3Dot (decodeEF3List aBuf n) (decodeEF3List bBuf n)).c1 ::
                 encodeScriptNum (ef3Dot (decodeEF3List aBuf n) (decodeEF3List bBuf n)).c0 ::
                 ByteArray.empty :: ByteArray.empty :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_64, ip := mv2FnOps_64.size, codeSep := cs,
        stack := encodeScriptNum (ef3Dot (decodeEF3List aBuf n) (decodeEF3List bBuf n)).c2 ::
                 encodeScriptNum (ef3Dot (decodeEF3List aBuf n) (decodeEF3List bBuf n)).c1 ::
                 encodeScriptNum (ef3Dot (decodeEF3List aBuf n) (decodeEF3List bBuf n)).c0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
    apply rt_smallInt 4 hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) rfl
    apply rt_drop hact (by decide) rfl
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
    apply rt_drop hact (by decide) rfl
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

end CashVM.MiniVmV2Cert
