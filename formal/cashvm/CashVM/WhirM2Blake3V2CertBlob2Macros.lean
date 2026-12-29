import CashVM.WhirM2Blake3V2CertBlob2Base

/-!
# CashVM.WhirM2Blake3V2CertBlob2Macros

100% separate-specification CashVM certification of all **52 remaining helper/macro functions**
of **`blob2.hex`** (`5,428 B`, 72 `OP_DEFINE`s), completing `71 / 72` of `blob2` (all functions
except the top-level `b2Fn71 = EVAL_AIR_AND_LEAF_V2`, certified in `WhirM2Blake3V2CertBlob2Main*`).

Every single macro is proved in topological order against an independent mathematical `FnSpec`
directly over the decoded AST `m2v2B2FnOps_k` with exact step counts:
- Pure stack-pick, slice-24B, and linear-combination macros (`b2Fn1, 4, 5, 6, 7, 10, 24, 26, 27, 30, 31, 32, 34, 35, 36, 37, 40, 41, 42`)
- Packed `EF3` arithmetic, subtraction, `2^{-32}` scaling, and `CANON17` macros (`b2Fn8, 12, 13, 16, 18, 19, 21, 22, 25, 33, 38, 39, 43, 51`)
- Compound BLAKE3-v2 AIR Horner, `m2v2XorB`, `tTbl` expansion, 5-bit binary Horner, and LogUp group macros (`b2Fn3, 9, 11, 14, 15, 17, 20, 23, 28, 29, 44, 45, 46, 49, 50, 52, 53, 56, 57`)

**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO `SlExec`**, **ZERO oracle placeholders**.
-/

namespace CashVM.WhirM2Blake3V2Cert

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

/-! ## Section 1: Universal ScriptNum Encoding & Algebraic Helpers -/

theorem b2_enc_u8 (b : UInt8) (hlo : 1 ≤ b.toNat) (hhi : b.toNat ≤ 127) :
    ByteArray.mk #[b] = encodeScriptNum (Int.ofNat b.toNat) := by
  have hne : ([b] : List UInt8) ≠ [] := List.cons_ne_nil b []
  have hlast : ([b] : List UInt8).getLast? ≠ some 0x00 := by
    simp only [List.getLast?_singleton, ne_eq, Option.some.injEq]
    intro heq; rw [heq] at hlo; exact absurd hlo (by decide)
  have hval : decodeNatLE [b] = b.toNat := by simp [decodeNatLE]
  have hout : ByteArray.mk (attachSign false [b]).toArray = ByteArray.mk #[b] := by
    have hlt : ¬ (b.toNat ≥ 128) := by omega
    simp [attachSign, hlt]
  exact (encodeScriptNum_of_pos_bytes b.toNat [b] _ hne hlast hval (by omega) hout).symm

theorem b2_enc_u8_hi (b : UInt8) (hlo : 128 ≤ b.toNat) (hhi : b.toNat ≤ 255) :
    ByteArray.mk #[b, 0x00] = encodeScriptNum (Int.ofNat b.toNat) := by
  have hne : ([b] : List UInt8) ≠ [] := List.cons_ne_nil b []
  have hlast : ([b] : List UInt8).getLast? ≠ some 0x00 := by
    simp only [List.getLast?_singleton, ne_eq, Option.some.injEq]
    intro heq; rw [heq] at hlo; exact absurd hlo (by decide)
  have hval : decodeNatLE [b] = b.toNat := by simp [decodeNatLE]
  have hout : ByteArray.mk (attachSign false [b]).toArray = ByteArray.mk #[b, 0x00] := by
    have hge : b.toNat ≥ 128 := hlo
    simp [attachSign, hge]
  exact (encodeScriptNum_of_pos_bytes b.toNat [b] _ hne hlast hval (by omega) hout).symm

theorem b2_enc_288 : ByteArray.mk #[0x20, 0x01] = encodeScriptNum (Int.ofNat 288) :=
  (encodeScriptNum_of_pos_bytes 288 [0x20, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

def m2v2Inv2_32Nat : Nat := 0xFFFFFFFE00000002

theorem b2_enc_inv2_32 :
    ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum M2V2_INV_2_32 :=
  (encodeScriptNum_of_pos_bytes m2v2Inv2_32Nat [0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff] _
    (by decide) (by decide) (by unfold m2v2Inv2_32Nat; decide) (by unfold m2v2Inv2_32Nat; decide)
    (by decide)).symm

theorem b2_fits_inv2_32 : FitsNum M2V2_INV_2_32 :=
  fitsNum_small m2v2Inv2_32Nat (by unfold m2v2Inv2_32Nat; decide)

theorem b2_packedBound_mul_inv2_32 {M : Nat} {w : Int}
    (hM : M * m2v2Inv2_32Nat ≤ 128 * 256 ^ 16) (hw : PackedBound M w) :
    PackedBound (M * m2v2Inv2_32Nat) (w * M2V2_INV_2_32) ∧
    unpack17 (w * M2V2_INV_2_32) = EF3.scale (unpack17 w) M2V2_INV_2_32 :=
  b2_packedBound_mul_nat_pos (by unfold m2v2Inv2_32Nat; decide)
    (by have h128 : 128 * 256 ^ 16 ≤ 256 ^ 17 := (by decide); omega) hw

theorem b2_pack17_one : pack17 EF3.one = 1 := by
  unfold pack17 EF3.one B136 B272; decide

theorem b2_enc_pack17_one : encodeScriptNum (Int.ofNat 1) = encodeScriptNum (pack17 EF3.one) := by
  rw [b2_pack17_one]; rfl

theorem b2_ef3_scale_canon (a : EF3) (k : Int) : (EF3.scale a k).canonical := by
  unfold EF3.scale EF3.canonical FpCanon fMul
  have hP : 0 < P := by unfold P; decide
  have hPn : P ≠ 0 := by omega
  exact ⟨⟨Int.emod_nonneg _ hPn, Int.emod_lt_of_pos _ hP⟩,
         ⟨Int.emod_nonneg _ hPn, Int.emod_lt_of_pos _ hP⟩,
         ⟨Int.emod_nonneg _ hPn, Int.emod_lt_of_pos _ hP⟩⟩

theorem b2_ef3_scale_mul (a : EF3) (j k : Int) :
    EF3.scale (EF3.scale a j) k = EF3.scale a (j * k) := by
  unfold EF3.scale fMul; simp only [EF3.mk.injEq]
  have h : ∀ x : Int, ((x * j) % P * k) % P = (x * (j * k)) % P := fun x => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.mul_assoc]
  exact ⟨h _, h _, h _⟩

theorem b2_p_packed_pb : PackedBound (PNat + 1) P_PACKED := by
  refine ⟨PNat, PNat, PNat, by omega, by omega, by omega, ?_⟩
  unfold P_PACKED PNat B136 B272 P; decide

/-! ## Section 2: Level-1 Macros (Calling Only Base / `blob1` Leaves) -/

/-- `blob2 fn24` (`id = 0x43`, 2 ops, cost `2`): picks stack item at depth `161` (`0xa1`). -/
theorem cert_m2v2_b2Fn24_PICK161 :
    FnSpec m2v2B2FnOps_24 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 2 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (v : ByteArray) (rest : List ByteArray),
        rest[161]? = some v ∧ sin = rest ∧ sout = v :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, v, rest, hget, rfl, rfl⟩
  apply rt_cast_cost (show 1+(1+0) = 2 by decide)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8_hi 161 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 161 (by decide)) hget
  exact runsTo_refl _

/-- `blob2 fn40` (`id = 0x4e`, 5 ops, cost `5`): picks `rest[k]`, `rest[110]`, `rest[151]`. -/
theorem cert_m2v2_b2Fn40_PICK3_6F_99 :
    FnSpec m2v2B2FnOps_40 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 5 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (v0 v1 v2 : ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ rest[k]? = some v0 ∧ rest[110]? = some v1 ∧ rest[151]? = some v2 ∧
        sin = encodeScriptNum (Int.ofNat k) :: rest ∧ sout = v2 :: v1 :: v0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, k, v0, v1, v2, rest, hfk, hg0, hg1, hg2, rfl, rfl⟩
  apply rt_cast_cost (show 1+(1+(1+(1+(1+0)))) = 5 by decide)
  apply rt_pick hcfg hact (by decide) rfl hfk hg0
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 111 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 111 (by decide)) (by simpa using hg1)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8_hi 153 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 153 (by decide)) (by simpa using hg2)
  exact runsTo_refl _

/-- `blob2 fn41` (`id = 0x4d`, 5 ops, cost `5`): picks `rest[k]`, `rest[109]`, `rest[150]`. -/
theorem cert_m2v2_b2Fn41_PICK3_6E_98 :
    FnSpec m2v2B2FnOps_41 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 5 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (v0 v1 v2 : ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ rest[k]? = some v0 ∧ rest[109]? = some v1 ∧ rest[150]? = some v2 ∧
        sin = encodeScriptNum (Int.ofNat k) :: rest ∧ sout = v2 :: v1 :: v0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, k, v0, v1, v2, rest, hfk, hg0, hg1, hg2, rfl, rfl⟩
  apply rt_cast_cost (show 1+(1+(1+(1+(1+0)))) = 5 by decide)
  apply rt_pick hcfg hact (by decide) rfl hfk hg0
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 110 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 110 (by decide)) (by simpa using hg1)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8_hi 152 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 152 (by decide)) (by simpa using hg2)
  exact runsTo_refl _

/-- `blob2 fn42` (`id = 0x4c`, 5 ops, cost `5`): picks `rest[k]`, `rest[108]`, `rest[149]`. -/
theorem cert_m2v2_b2Fn42_PICK3_6D_97 :
    FnSpec m2v2B2FnOps_42 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 5 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (v0 v1 v2 : ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ rest[k]? = some v0 ∧ rest[108]? = some v1 ∧ rest[149]? = some v2 ∧
        sin = encodeScriptNum (Int.ofNat k) :: rest ∧ sout = v2 :: v1 :: v0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, k, v0, v1, v2, rest, hfk, hg0, hg1, hg2, rfl, rfl⟩
  apply rt_cast_cost (show 1+(1+(1+(1+(1+0)))) = 5 by decide)
  apply rt_pick hcfg hact (by decide) rfl hfk hg0
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 109 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 109 (by decide)) (by simpa using hg1)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8_hi 151 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 151 (by decide)) (by simpa using hg2)
  exact runsTo_refl _

/-- `blob2 fn6` (`id = 0x6e`, 4 ops, cost `26`): `SLICE24_PK17` then picks `rest[157]`. -/
theorem cert_m2v2_b2Fn6_SLICE_PICK9E :
    FnSpec m2v2B2FnOps_6 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 26 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob v : ByteArray) (off : Nat) (rest : List ByteArray),
        off + 24 ≤ blob.size ∧ FitsNum (Int.ofNat off) ∧ rest[157]? = some v ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: rest ∧
        sout = v :: encodeScriptNum (pack17 (decodeEF3_24 (blob.extract off (off + 24)))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, blob, v, off, rest, hle, hoff, hget, rfl, rfl⟩
  have hlk8 := m2v2B2_lk_fn54 htbl
  apply rt_cast_cost (show 1+((1+22)+(1+(1+0))) = 26 by decide)
  apply rt_smallInt 8 hact (by decide) rfl
  rw [m2v2_enc_small 8 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by decide) rfl hlk8 decode_m2v2FnBody_54
    ⟨hcfg, rfl, rfl, rfl, blob, off, rest, hle, hoff, rfl, rfl⟩
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8_hi 158 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 158 (by decide)) (by simpa using hget)
  exact runsTo_refl _

/-- `blob2 fn7` (`id = 0x6d`, 4 ops, cost `26`): `SLICE24_PK17` then picks `rest[161]`. -/
theorem cert_m2v2_b2Fn7_SLICE_PICKA2 :
    FnSpec m2v2B2FnOps_7 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 26 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob v : ByteArray) (off : Nat) (rest : List ByteArray),
        off + 24 ≤ blob.size ∧ FitsNum (Int.ofNat off) ∧ rest[161]? = some v ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: rest ∧
        sout = v :: encodeScriptNum (pack17 (decodeEF3_24 (blob.extract off (off + 24)))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, blob, v, off, rest, hle, hoff, hget, rfl, rfl⟩
  have hlk8 := m2v2B2_lk_fn54 htbl
  apply rt_cast_cost (show 1+((1+22)+(1+(1+0))) = 26 by decide)
  apply rt_smallInt 8 hact (by decide) rfl
  rw [m2v2_enc_small 8 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by decide) rfl hlk8 decode_m2v2FnBody_54
    ⟨hcfg, rfl, rfl, rfl, blob, off, rest, hle, hoff, rfl, rfl⟩
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8_hi 162 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 162 (by decide)) (by simpa using hget)
  exact runsTo_refl _

/-- `blob2 fn32` (`id = 0x4f`, 4 ops, cost `26`): `SLICE24_PK17` then picks `rest[159]`. -/
theorem cert_m2v2_b2Fn32_SLICE_PICKA0 :
    FnSpec m2v2B2FnOps_32 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 26 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob v : ByteArray) (off : Nat) (rest : List ByteArray),
        off + 24 ≤ blob.size ∧ FitsNum (Int.ofNat off) ∧ rest[159]? = some v ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: rest ∧
        sout = v :: encodeScriptNum (pack17 (decodeEF3_24 (blob.extract off (off + 24)))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, blob, v, off, rest, hle, hoff, hget, rfl, rfl⟩
  have hlk8 := m2v2B2_lk_fn54 htbl
  apply rt_cast_cost (show 1+((1+22)+(1+(1+0))) = 26 by decide)
  apply rt_smallInt 8 hact (by decide) rfl
  rw [m2v2_enc_small 8 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by decide) rfl hlk8 decode_m2v2FnBody_54
    ⟨hcfg, rfl, rfl, rfl, blob, off, rest, hle, hoff, rfl, rfl⟩
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8_hi 160 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 160 (by decide)) (by simpa using hget)
  exact runsTo_refl _

/-- `blob2 fn36` (`id = 0x44`, 4 ops, cost `26`): `SLICE24_PK17` then picks `rest[158]`. -/
theorem cert_m2v2_b2Fn36_SLICE_PICK9F :
    FnSpec m2v2B2FnOps_36 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 26 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob v : ByteArray) (off : Nat) (rest : List ByteArray),
        off + 24 ≤ blob.size ∧ FitsNum (Int.ofNat off) ∧ rest[158]? = some v ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: rest ∧
        sout = v :: encodeScriptNum (pack17 (decodeEF3_24 (blob.extract off (off + 24)))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, blob, v, off, rest, hle, hoff, hget, rfl, rfl⟩
  have hlk8 := m2v2B2_lk_fn54 htbl
  apply rt_cast_cost (show 1+((1+22)+(1+(1+0))) = 26 by decide)
  apply rt_smallInt 8 hact (by decide) rfl
  rw [m2v2_enc_small 8 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by decide) rfl hlk8 decode_m2v2FnBody_54
    ⟨hcfg, rfl, rfl, rfl, blob, off, rest, hle, hoff, rfl, rfl⟩
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8_hi 159 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 159 (by decide)) (by simpa using hget)
  exact runsTo_refl _

/-- `blob2 fn10` (`id = 0x6a`, 4 ops, cost `26`): picks `blob` at `k` and slices 24B at byte offset `288` (`col[12]`). -/
theorem cert_m2v2_b2Fn10_PICK_SLICE288 :
    FnSpec m2v2B2FnOps_10 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 26 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (blob : ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ rest[k]? = some blob ∧ 312 ≤ blob.size ∧
        sin = encodeScriptNum (Int.ofNat k) :: rest ∧
        sout = encodeScriptNum (pack17 (decodeEF3_24 (blob.extract 288 312))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, k, blob, rest, hfk, hget, hsz, rfl, rfl⟩
  have hlk8 := m2v2B2_lk_fn54 htbl
  apply rt_cast_cost (show 1+(1+(1+((1+22)+0))) = 26 by decide)
  apply rt_pick hcfg hact (by decide) rfl hfk hget
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_288]
  apply rt_smallInt 8 hact (by decide) rfl
  rw [m2v2_enc_small 8 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by decide) rfl hlk8 decode_m2v2FnBody_54
    ⟨hcfg, rfl, rfl, rfl, blob, 288, rest, hsz, fitsNum_small 288 (by decide), rfl, rfl⟩
  exact runsTo_refl _

/-- `blob2 fn5` (`id = 0x5f`, 4 ops, cost `4`): `(acc + (w << s))` then picks `rest[93]`. -/
theorem cert_m2v2_b2Fn5_LSH_ADD_PICK5E :
    FnSpec m2v2B2FnOps_5 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 4 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (s : Nat) (w acc : Int) (v : ByteArray) (rest : List ByteArray),
        s ≤ 80000 ∧ FitsNum (Int.ofNat s) ∧ FitsNum w ∧ FitsNum acc ∧
        FitsNum (w * Int.ofNat (2 ^ s)) ∧ FitsNum (acc + w * Int.ofNat (2 ^ s)) ∧
        rest[93]? = some v ∧
        sin = encodeScriptNum (Int.ofNat s) :: encodeScriptNum w :: encodeScriptNum acc :: rest ∧
        sout = v :: encodeScriptNum (acc + w * Int.ofNat (2 ^ s)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, s, w, acc, v, rest, hs80, hfs, hfw, hfa, hfl, hfad, hget, rfl, rfl⟩
  apply rt_cast_cost (show 1+(1+(1+(1+0))) = 4 by decide)
  apply rt_lshift hcfg hact (by decide) rfl hfw hfs hs80 hfl
  apply rt_add hcfg hact (by decide) rfl hfa hfl hfad
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 94 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 94 (by decide)) (by simpa using hget)
  exact runsTo_refl _

/-- `blob2 fn26` (`id = 0x45`, 4 ops, cost `4`): `acc + a * m` then picks `rest[94]`. -/
theorem cert_m2v2_b2Fn26_MUL_ADD_PICK5F :
    FnSpec m2v2B2FnOps_26 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 4 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (m a acc : Int) (v : ByteArray) (rest : List ByteArray),
        FitsNum m ∧ FitsNum a ∧ FitsNum acc ∧ FitsNum (a * m) ∧ FitsNum (acc + a * m) ∧
        rest[94]? = some v ∧
        sin = encodeScriptNum m :: encodeScriptNum a :: encodeScriptNum acc :: rest ∧
        sout = v :: encodeScriptNum (acc + a * m) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, m, a, acc, v, rest, hfm, hfa, hfacc, hfmul, hfad, hget, rfl, rfl⟩
  apply rt_cast_cost (show 1+(1+(1+(1+0))) = 4 by decide)
  apply rt_mul hcfg hact (by decide) rfl hfa hfm hfmul
  apply rt_add hcfg hact (by decide) rfl hfacc hfmul hfad
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 95 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 95 (by decide)) (by simpa using hget)
  exact runsTo_refl _

/-- `blob2 fn30` (`id = 0x40`, 4 ops, cost `4`): `acc + a * m` then picks `rest[95]`. -/
theorem cert_m2v2_b2Fn30_MUL_ADD_PICK60 :
    FnSpec m2v2B2FnOps_30 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 4 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (m a acc : Int) (v : ByteArray) (rest : List ByteArray),
        FitsNum m ∧ FitsNum a ∧ FitsNum acc ∧ FitsNum (a * m) ∧ FitsNum (acc + a * m) ∧
        rest[95]? = some v ∧
        sin = encodeScriptNum m :: encodeScriptNum a :: encodeScriptNum acc :: rest ∧
        sout = v :: encodeScriptNum (acc + a * m) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, m, a, acc, v, rest, hfm, hfa, hfacc, hfmul, hfad, hget, rfl, rfl⟩
  apply rt_cast_cost (show 1+(1+(1+(1+0))) = 4 by decide)
  apply rt_mul hcfg hact (by decide) rfl hfa hfm hfmul
  apply rt_add hcfg hact (by decide) rfl hfacc hfmul hfad
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 96 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 96 (by decide)) (by simpa using hget)
  exact runsTo_refl _

/-- `blob2 fn31` (`id = 0x3f`, 4 ops, cost `4`): `acc + a * m` then picks `rest[91]`. -/
theorem cert_m2v2_b2Fn31_MUL_ADD_PICK5C :
    FnSpec m2v2B2FnOps_31 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 4 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (m a acc : Int) (v : ByteArray) (rest : List ByteArray),
        FitsNum m ∧ FitsNum a ∧ FitsNum acc ∧ FitsNum (a * m) ∧ FitsNum (acc + a * m) ∧
        rest[91]? = some v ∧
        sin = encodeScriptNum m :: encodeScriptNum a :: encodeScriptNum acc :: rest ∧
        sout = v :: encodeScriptNum (acc + a * m) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, m, a, acc, v, rest, hfm, hfa, hfacc, hfmul, hfad, hget, rfl, rfl⟩
  apply rt_cast_cost (show 1+(1+(1+(1+0))) = 4 by decide)
  apply rt_mul hcfg hact (by decide) rfl hfa hfm hfmul
  apply rt_add hcfg hact (by decide) rfl hfacc hfmul hfad
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 92 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 92 (by decide)) (by simpa using hget)
  exact runsTo_refl _

/-- `blob2 fn34` (`id = 0x3e`, 4 ops, cost `4`): `acc + a * m` then picks `rest[96]`. -/
theorem cert_m2v2_b2Fn34_MUL_ADD_PICK61 :
    FnSpec m2v2B2FnOps_34 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 4 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (m a acc : Int) (v : ByteArray) (rest : List ByteArray),
        FitsNum m ∧ FitsNum a ∧ FitsNum acc ∧ FitsNum (a * m) ∧ FitsNum (acc + a * m) ∧
        rest[96]? = some v ∧
        sin = encodeScriptNum m :: encodeScriptNum a :: encodeScriptNum acc :: rest ∧
        sout = v :: encodeScriptNum (acc + a * m) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, m, a, acc, v, rest, hfm, hfa, hfacc, hfmul, hfad, hget, rfl, rfl⟩
  apply rt_cast_cost (show 1+(1+(1+(1+0))) = 4 by decide)
  apply rt_mul hcfg hact (by decide) rfl hfa hfm hfmul
  apply rt_add hcfg hact (by decide) rfl hfacc hfmul hfad
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 97 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 97 (by decide)) (by simpa using hget)
  exact runsTo_refl _

/-- `blob2 fn35` (`id = 0x3d`, 4 ops, cost `4`): `acc + a * m` then picks `rest[93]`. -/
theorem cert_m2v2_b2Fn35_MUL_ADD_PICK5E :
    FnSpec m2v2B2FnOps_35 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 4 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (m a acc : Int) (v : ByteArray) (rest : List ByteArray),
        FitsNum m ∧ FitsNum a ∧ FitsNum acc ∧ FitsNum (a * m) ∧ FitsNum (acc + a * m) ∧
        rest[93]? = some v ∧
        sin = encodeScriptNum m :: encodeScriptNum a :: encodeScriptNum acc :: rest ∧
        sout = v :: encodeScriptNum (acc + a * m) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, m, a, acc, v, rest, hfm, hfa, hfacc, hfmul, hfad, hget, rfl, rfl⟩
  apply rt_cast_cost (show 1+(1+(1+(1+0))) = 4 by decide)
  apply rt_mul hcfg hact (by decide) rfl hfa hfm hfmul
  apply rt_add hcfg hact (by decide) rfl hfacc hfmul hfad
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 94 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 94 (by decide)) (by simpa using hget)
  exact runsTo_refl _

/-- `blob2 fn37` (`id = 0x0d`, 4 ops, cost `4`): `acc + a * m` then picks `rest[92]`. -/
theorem cert_m2v2_b2Fn37_MUL_ADD_PICK5D :
    FnSpec m2v2B2FnOps_37 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 4 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (m a acc : Int) (v : ByteArray) (rest : List ByteArray),
        FitsNum m ∧ FitsNum a ∧ FitsNum acc ∧ FitsNum (a * m) ∧ FitsNum (acc + a * m) ∧
        rest[92]? = some v ∧
        sin = encodeScriptNum m :: encodeScriptNum a :: encodeScriptNum acc :: rest ∧
        sout = v :: encodeScriptNum (acc + a * m) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, m, a, acc, v, rest, hfm, hfa, hfacc, hfmul, hfad, hget, rfl, rfl⟩
  apply rt_cast_cost (show 1+(1+(1+(1+0))) = 4 by decide)
  apply rt_mul hcfg hact (by decide) rfl hfa hfm hfmul
  apply rt_add hcfg hact (by decide) rfl hfacc hfmul hfad
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 93 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 93 (by decide)) (by simpa using hget)
  exact runsTo_refl _

/-- `blob2 fn1` (`id = 0x58`, 5 ops, cost `27`): `SLICE24_PK17`, adds to `acc`, shifts left by `6` (`* 64`). -/
theorem cert_m2v2_b2Fn1_SLICE_ADD_LSH6 :
    FnSpec m2v2B2FnOps_1 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 27 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob : ByteArray) (off : Nat) (acc : Int) (rest : List ByteArray),
        off + 24 ≤ blob.size ∧ FitsNum (Int.ofNat off) ∧ FitsNum acc ∧
        let e := decodeEF3_24 (blob.extract off (off + 24))
        e.canonical ∧ FitsNum (acc + pack17 e) ∧ FitsNum ((acc + pack17 e) * Int.ofNat (2 ^ 6)) ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: encodeScriptNum acc :: rest ∧
        sout = encodeScriptNum ((acc + pack17 e) * Int.ofNat (2 ^ 6)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, blob, off, acc, rest, hle, hoff, hfacc, he, hfad, hfl, rfl, rfl⟩
  have hlk8 := m2v2B2_lk_fn54 htbl
  have hfe := packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound _ he)
  apply rt_cast_cost (show 1+((1+22)+(1+(1+(1+0)))) = 27 by decide)
  apply rt_smallInt 8 hact (by decide) rfl
  rw [m2v2_enc_small 8 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by decide) rfl hlk8 decode_m2v2FnBody_54
    ⟨hcfg, rfl, rfl, rfl, blob, off, encodeScriptNum acc :: rest, hle, hoff, rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl hfacc hfe hfad
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_lshift hcfg hact (by decide) rfl hfad (fitsNum_small 6 (by decide)) (by decide) hfl
  exact runsTo_refl _

/-- `blob2 fn8` (`id = 0x6c`, 6 ops, cost `29`): `(w << s)`, `CANON17`, pushes `0`, picks `rest[0]`. -/
theorem cert_m2v2_b2Fn8_LSH_CANON_0_PICK2 :
    FnSpec m2v2B2FnOps_8 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 29 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (s : Nat) (w : Int) (v0 : ByteArray) (rest : List ByteArray),
        s ≤ 80000 ∧ FitsNum (Int.ofNat s) ∧ FitsNum w ∧
        PackedBound (128 * 256 ^ 16) (w * Int.ofNat (2 ^ s)) ∧
        sin = encodeScriptNum (Int.ofNat s) :: encodeScriptNum w :: v0 :: rest ∧
        sout = v0 :: ByteArray.empty :: encodeScriptNum (pack17 (unpack17 (w * Int.ofNat (2 ^ s)))) :: v0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, s, w, v0, rest, hs80, hfs, hfw, hpb, rfl, rfl⟩
  have hlk1 := m2v2B2_lk_fn47 htbl
  have hfl := packedBound_fitsNum (Nat.le_refl _) hpb
  apply rt_cast_cost (show 1+(1+((1+23)+(1+(1+(1+0))))) = 29 by decide)
  apply rt_lshift hcfg hact (by decide) rfl hfw hfs hs80 hfl
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, w * Int.ofNat (2 ^ s), v0 :: rest, hpb, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  exact runsTo_refl _

/-- `blob2 fn12` (`id = 0x50`, 4 ops, cost `37`): `SLICE24_PK17` then `MULE_UNRED_PK`. -/
theorem cert_m2v2_b2Fn12_SLICE_MUL_UNRED :
    FnSpec m2v2B2FnOps_12 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 37 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob : ByteArray) (off ma : Nat) (wa : Int) (rest : List ByteArray),
        off + 24 ≤ blob.size ∧ FitsNum (Int.ofNat off) ∧ ma ≤ 8 ∧
        PackedBound (ma * PNat) wa ∧
        let e := decodeEF3_24 (blob.extract off (off + 24))
        e.canonical ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: encodeScriptNum wa :: rest ∧
        sout = encodeScriptNum (m2v2MulUnredPk wa (pack17 e)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, blob, off, ma, wa, rest, hle, hoff, hma, hwa, he, rfl, rfl⟩
  have hlk8 := m2v2B2_lk_fn54 htbl
  have hlk3 := m2v2B2_lk_fn49 htbl
  apply rt_cast_cost (show 1+((1+22)+(1+((1+11)+0))) = 37 by decide)
  apply rt_smallInt 8 hact (by decide) rfl
  rw [m2v2_enc_small 8 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by decide) rfl hlk8 decode_m2v2FnBody_54
    ⟨hcfg, rfl, rfl, rfl, blob, off, encodeScriptNum wa :: rest, hle, hoff, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, ma, 1, wa, pack17 (decodeEF3_24 (blob.extract off (off + 24))), rest,
     by omega, hma, by decide, hwa, sc_packedBound_mono (by omega) (pack17_packedBound _ he), rfl, rfl⟩
  exact runsTo_refl _

/-- `blob2 fn13` (`id = 0x42`, 4 ops, cost `45`): `SUB_UNRED_PK` then `MULE_PK` → `EF3.mul c (EF3.sub a b)`. -/
theorem cert_m2v2_b2Fn13_SUB_MUL :
    FnSpec m2v2B2FnOps_13 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 45 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (ma mc : Nat) (wa wc : Int) (b : EF3) (rest : List ByteArray),
        ma ≤ 7 ∧ mc ≤ 8 ∧ (ma + 1) * mc ≤ 8 ∧
        PackedBound (ma * PNat) wa ∧ PackedBound (mc * PNat) wc ∧ b.canonical ∧
        sin = encodeScriptNum (pack17 b) :: encodeScriptNum wa :: encodeScriptNum wc :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.mul (unpack17 wc) (EF3.sub (unpack17 wa) b))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, ma, mc, wa, wc, b, rest, hma, hmc, hprod, hwa, hwc, hb, rfl, rfl⟩
  have hlk46 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_60
  have hlk0 := m2v2B2_lk_fn46 htbl
  have hMaLe : ma * PNat + (PNat + 1) ≤ 128 * 256 ^ 16 := by
    have h1 : ma * PNat ≤ 7 * PNat := Nat.mul_le_mul_right PNat hma
    have h2 : 7 * PNat + (PNat + 1) ≤ 128 * 256 ^ 16 := by unfold PNat; decide
    omega
  have hMaP : ma * PNat + PNat ≤ 256 ^ 17 := by
    have h128 : 128 * 256 ^ 16 ≤ 256 ^ 17 := (by decide); omega
  have ⟨hSubB, hSubU⟩ := b2_packedBound_sub_p hMaP hwa (pack17_packedBound b hb)
  rw [unpack17_pack17 b hb] at hSubU
  apply rt_cast_cost (show 1+((1+7)+(1+((1+34)+0))) = 45 by decide)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn60_SUB_UNRED_PK hact (by decide) rfl hlk46 decode_m2v2B2FnBody_60
    ⟨hcfg, htbl, rfl, rfl, rfl, ma * PNat, wa, pack17 b, encodeScriptNum wc :: rest, hMaLe, hwa, pack17_packedBound b hb, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, mc, ma + 1, wc, wa + P_PACKED - pack17 b, rest,
     by rw [Nat.mul_comm]; exact hprod, hmc, by omega, hwc,
     sc_packedBound_mono (by rw [Nat.add_mul, Nat.one_mul]; exact Nat.le_refl _) hSubB, rfl, by rw [hSubU]⟩
  exact runsTo_refl _

/-- `blob2 fn16` (`id = 0x5e`, 5 ops, cost `16`): picks `wb` at `k`, `MULE_UNRED_PK`, then picks `rest[78]`. -/
theorem cert_m2v2_b2Fn16_PICK_MUL_UNRED_PICK4F :
    FnSpec m2v2B2FnOps_16 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 16 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k ma mb : Nat) (wa wb : Int) (v : ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ ma * mb ≤ 8 ∧ ma ≤ 8 ∧ mb ≤ 8 ∧
        PackedBound (ma * PNat) wa ∧ PackedBound (mb * PNat) wb ∧
        (encodeScriptNum wa :: rest)[k]? = some (encodeScriptNum wb) ∧
        rest[78]? = some v ∧
        sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum wa :: rest ∧
        sout = v :: encodeScriptNum (m2v2MulUnredPk wa wb) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, k, ma, mb, wa, wb, v, rest, hfk, hmab, hma, hmb, hwa, hwb, hgk, hgv, rfl, rfl⟩
  have hlk3 := m2v2B2_lk_fn49 htbl
  apply rt_cast_cost (show 1+(1+((1+11)+(1+(1+0)))) = 16 by decide)
  apply rt_pick hcfg hact (by decide) rfl hfk hgk
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, ma, mb, wa, wb, rest, hmab, hma, hmb, hwa, hwb, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 79 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 79 (by decide)) (by simpa using hgv)
  exact runsTo_refl _

/-- `blob2 fn18` (`id = 0x3b`, 3 ops, cost `42`): picks `wb` at `k` and calls `FMA_PK` (`0x10`). -/
theorem cert_m2v2_b2Fn18_PICK_FMA :
    FnSpec m2v2B2FnOps_18 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 42 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k ma mb Mc : Nat) (wa wb wc : Int) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ ma * mb ≤ 8 ∧ ma ≤ 8 ∧ mb ≤ 8 ∧
        Mc + 15 * (ma * mb) * PNat ^ 2 ≤ 128 * 256 ^ 16 ∧
        PackedBound (ma * PNat) wa ∧ PackedBound (mb * PNat) wb ∧ PackedBound Mc wc ∧
        (encodeScriptNum wa :: encodeScriptNum wc :: rest)[k]? = some (encodeScriptNum wb) ∧
        sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum wa :: encodeScriptNum wc :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.add (unpack17 wc) (EF3.mul (unpack17 wa) (unpack17 wb)))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, k, ma, mb, Mc, wa, wb, wc, rest, hfk, hmab, hma, hmb, hMc, hwa, hwb, hwc, hgk, rfl, rfl⟩
  have hlk10 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_58
  apply rt_cast_cost (show 1+(1+((1+39)+0)) = 42 by decide)
  apply rt_pick hcfg hact (by decide) rfl hfk hgk
  apply rt_smallInt 16 hact (by decide) rfl
  rw [m2v2_enc_small 16 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b2Fn58_FMA_PK hact (by decide) rfl hlk10 decode_m2v2B2FnBody_58
    ⟨hcfg, htbl, rfl, rfl, rfl, ma, mb, Mc, wa, wb, wc, rest, hmab, hma, hmb, hMc, hwa, hwb, hwc, rfl, rfl⟩
  exact runsTo_refl _

/-- `blob2 fn19` (`id = 0x0f`, 4 ops, cost `27`): picks `wb` at `k`, adds to `wa`, calls `CANON17`. -/
theorem cert_m2v2_b2Fn19_PICK_ADD_CANON :
    FnSpec m2v2B2FnOps_19 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 27 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k Ma Mb : Nat) (wa wb : Int) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ Ma + Mb ≤ 128 * 256 ^ 16 ∧
        PackedBound Ma wa ∧ PackedBound Mb wb ∧
        (encodeScriptNum wa :: rest)[k]? = some (encodeScriptNum wb) ∧
        sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum wa :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.add (unpack17 wa) (unpack17 wb))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, k, Ma, Mb, wa, wb, rest, hfk, hM, hwa, hwb, hgk, rfl, rfl⟩
  have hlk1 := m2v2B2_lk_fn47 htbl
  have hSumB := sc_packedBound_add hwa hwb
  have hSumU : unpack17 (wa + wb) = EF3.add (unpack17 wa) (unpack17 wb) :=
    sc_unpack17_add hwa hwb (by have h128 : 128 * 256 ^ 16 < 256 ^ 17 := (by decide); omega)
  apply rt_cast_cost (show 1+(1+(1+((1+23)+0))) = 27 by decide)
  apply rt_pick hcfg hact (by decide) rfl hfk hgk
  apply rt_add hcfg hact (by decide) rfl
    (packedBound_fitsNum (by omega) hwa) (packedBound_fitsNum (by omega) hwb) (packedBound_fitsNum hM hSumB)
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, wa + wb, rest, sc_packedBound_mono hM hSumB, rfl, by rw [hSumU]⟩
  exact runsTo_refl _

/-- `blob2 fn21` (`id = 0x5c`, 6 ops, cost `17`): picks `wb` at `k`, `wc + m2v2MulUnredPk wa wb`, picks `rest[89]`. -/
theorem cert_m2v2_b2Fn21_PICK_FMA_UNRED_PICK5A :
    FnSpec m2v2B2FnOps_21 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 17 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k ma mb : Nat) (wa wb wc : Int) (v : ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ ma * mb ≤ 8 ∧ ma ≤ 8 ∧ mb ≤ 8 ∧
        PackedBound (ma * PNat) wa ∧ PackedBound (mb * PNat) wb ∧
        FitsNum wc ∧ FitsNum (wc + m2v2MulUnredPk wa wb) ∧
        (encodeScriptNum wa :: encodeScriptNum wc :: rest)[k]? = some (encodeScriptNum wb) ∧
        rest[89]? = some v ∧
        sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum wa :: encodeScriptNum wc :: rest ∧
        sout = v :: encodeScriptNum (wc + m2v2MulUnredPk wa wb) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, k, ma, mb, wa, wb, wc, v, rest, hfk, hmab, hma, hmb, hwa, hwb, hfc, hfs, hgk, hgv, rfl, rfl⟩
  have hlk3 := m2v2B2_lk_fn49 htbl
  have ⟨hMulB, _⟩ := b3_mulUnredPk_props wa wb ma mb hmab hma hmb hwa hwb
  have hfm : FitsNum (m2v2MulUnredPk wa wb) := packedBound_fitsNum (by
    have h1 : 15 * (ma * mb) * PNat ^ 2 ≤ 15 * 8 * PNat ^ 2 :=
      Nat.mul_le_mul_right (PNat ^ 2) (Nat.mul_le_mul_left 15 hmab)
    have h2 : 15 * 8 * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
    omega) hMulB
  apply rt_cast_cost (show 1+(1+((1+11)+(1+(1+(1+0))))) = 17 by decide)
  apply rt_pick hcfg hact (by decide) rfl hfk hgk
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, ma, mb, wa, wb, encodeScriptNum wc :: rest, hmab, hma, hmb, hwa, hwb, rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl hfc hfm hfs
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 90 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 90 (by decide)) (by simpa using hgv)
  exact runsTo_refl _

/-- `blob2 fn22` (`id = 0x5b`, 6 ops, cost `17`): picks `wb` at `k`, `wc + m2v2MulUnredPk wa wb`, picks `rest[88]`. -/
theorem cert_m2v2_b2Fn22_PICK_FMA_UNRED_PICK59 :
    FnSpec m2v2B2FnOps_22 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 17 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k ma mb : Nat) (wa wb wc : Int) (v : ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ ma * mb ≤ 8 ∧ ma ≤ 8 ∧ mb ≤ 8 ∧
        PackedBound (ma * PNat) wa ∧ PackedBound (mb * PNat) wb ∧
        FitsNum wc ∧ FitsNum (wc + m2v2MulUnredPk wa wb) ∧
        (encodeScriptNum wa :: encodeScriptNum wc :: rest)[k]? = some (encodeScriptNum wb) ∧
        rest[88]? = some v ∧
        sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum wa :: encodeScriptNum wc :: rest ∧
        sout = v :: encodeScriptNum (wc + m2v2MulUnredPk wa wb) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, k, ma, mb, wa, wb, wc, v, rest, hfk, hmab, hma, hmb, hwa, hwb, hfc, hfs, hgk, hgv, rfl, rfl⟩
  have hlk3 := m2v2B2_lk_fn49 htbl
  have ⟨hMulB, _⟩ := b3_mulUnredPk_props wa wb ma mb hmab hma hmb hwa hwb
  have hfm : FitsNum (m2v2MulUnredPk wa wb) := packedBound_fitsNum (by
    have h1 : 15 * (ma * mb) * PNat ^ 2 ≤ 15 * 8 * PNat ^ 2 :=
      Nat.mul_le_mul_right (PNat ^ 2) (Nat.mul_le_mul_left 15 hmab)
    have h2 : 15 * 8 * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
    omega) hMulB
  apply rt_cast_cost (show 1+(1+((1+11)+(1+(1+(1+0))))) = 17 by decide)
  apply rt_pick hcfg hact (by decide) rfl hfk hgk
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, ma, mb, wa, wb, encodeScriptNum wc :: rest, hmab, hma, hmb, hwa, hwb, rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl hfc hfm hfs
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 89 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 89 (by decide)) (by simpa using hgv)
  exact runsTo_refl _

/-- `blob2 fn51` (`id = 0x4a`, 8 ops, cost `19`): picks `wb` at `k`, `wc + m2v2MulUnredPk wa wb`, picks `rest[107]` and `rest[148]`. -/
theorem cert_m2v2_b2Fn51_PICK_FMA_UNRED_PICK2 :
    FnSpec m2v2B2FnOps_51 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 19 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k ma mb : Nat) (wa wb wc : Int) (v1 v2 : ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ ma * mb ≤ 8 ∧ ma ≤ 8 ∧ mb ≤ 8 ∧
        PackedBound (ma * PNat) wa ∧ PackedBound (mb * PNat) wb ∧
        FitsNum wc ∧ FitsNum (wc + m2v2MulUnredPk wa wb) ∧
        (encodeScriptNum wa :: encodeScriptNum wc :: rest)[k]? = some (encodeScriptNum wb) ∧
        rest[107]? = some v1 ∧ rest[148]? = some v2 ∧
        sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum wa :: encodeScriptNum wc :: rest ∧
        sout = v2 :: v1 :: encodeScriptNum (wc + m2v2MulUnredPk wa wb) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, k, ma, mb, wa, wb, wc, v1, v2, rest, hfk, hmab, hma, hmb, hwa, hwb, hfc, hfs, hgk, hg1, hg2, rfl, rfl⟩
  have hlk3 := m2v2B2_lk_fn49 htbl
  have ⟨hMulB, _⟩ := b3_mulUnredPk_props wa wb ma mb hmab hma hmb hwa hwb
  have hfm : FitsNum (m2v2MulUnredPk wa wb) := packedBound_fitsNum (by
    have h1 : 15 * (ma * mb) * PNat ^ 2 ≤ 15 * 8 * PNat ^ 2 :=
      Nat.mul_le_mul_right (PNat ^ 2) (Nat.mul_le_mul_left 15 hmab)
    have h2 : 15 * 8 * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
    omega) hMulB
  apply rt_cast_cost (show 1+(1+((1+11)+(1+(1+(1+(1+(1+0))))))) = 19 by decide)
  apply rt_pick hcfg hact (by decide) rfl hfk hgk
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, ma, mb, wa, wb, encodeScriptNum wc :: rest, hmab, hma, hmb, hwa, hwb, rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl hfc hfm hfs
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 108 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 108 (by decide)) (by simpa using hg1)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8_hi 150 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 150 (by decide)) (by simpa using hg2)
  exact runsTo_refl _

/-- `blob2 fn25` (`id = 0x0e`, 4 ops, cost `27`): `acc + (w << s)` followed by `CANON17`. -/
theorem cert_m2v2_b2Fn25_LSH_ADD_CANON :
    FnSpec m2v2B2FnOps_25 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 27 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (s : Nat) (w acc : Int) (rest : List ByteArray),
        s ≤ 80000 ∧ FitsNum (Int.ofNat s) ∧ FitsNum w ∧ FitsNum acc ∧
        FitsNum (w * Int.ofNat (2 ^ s)) ∧
        PackedBound (128 * 256 ^ 16) (acc + w * Int.ofNat (2 ^ s)) ∧
        sin = encodeScriptNum (Int.ofNat s) :: encodeScriptNum w :: encodeScriptNum acc :: rest ∧
        sout = encodeScriptNum (pack17 (unpack17 (acc + w * Int.ofNat (2 ^ s)))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, s, w, acc, rest, hs80, hfs, hfw, hfa, hfl, hpb, rfl, rfl⟩
  have hlk1 := m2v2B2_lk_fn47 htbl
  apply rt_cast_cost (show 1+(1+(1+((1+23)+0))) = 27 by decide)
  apply rt_lshift hcfg hact (by decide) rfl hfw hfs hs80 hfl
  apply rt_add hcfg hact (by decide) rfl hfa hfl (packedBound_fitsNum (Nat.le_refl _) hpb)
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, acc + w * Int.ofNat (2 ^ s), rest, hpb, rfl, rfl⟩
  exact runsTo_refl _

/-- `blob2 fn33` (`id = 0x0b`, 4 ops, cost `27`): `acc + a * m` followed by `CANON17`. -/
theorem cert_m2v2_b2Fn33_MUL_ADD_CANON :
    FnSpec m2v2B2FnOps_33 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 27 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (m a acc : Int) (rest : List ByteArray),
        FitsNum m ∧ FitsNum a ∧ FitsNum acc ∧ FitsNum (a * m) ∧
        PackedBound (128 * 256 ^ 16) (acc + a * m) ∧
        sin = encodeScriptNum m :: encodeScriptNum a :: encodeScriptNum acc :: rest ∧
        sout = encodeScriptNum (pack17 (unpack17 (acc + a * m))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, m, a, acc, rest, hfm, hfa, hfacc, hfmul, hpb, rfl, rfl⟩
  have hlk1 := m2v2B2_lk_fn47 htbl
  apply rt_cast_cost (show 1+(1+(1+((1+23)+0))) = 27 by decide)
  apply rt_mul hcfg hact (by decide) rfl hfa hfm hfmul
  apply rt_add hcfg hact (by decide) rfl hfacc hfmul (packedBound_fitsNum (Nat.le_refl _) hpb)
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, acc + a * m, rest, hpb, rfl, rfl⟩
  exact runsTo_refl _

/-- `blob2 fn38` (`id = 0x68`, 6 ops, cost `29`): BLAKE3 carry extraction
    `EF3.scale (EF3.sub (unpack17 w) b) M2V2_INV_2_32`, given `w + P_PACKED` on stack and `b` at depth `k`. -/
theorem cert_m2v2_b2Fn38_CARRY_SCALE_INV2_32 :
    FnSpec m2v2B2FnOps_38 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 29 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k M : Nat) (w : Int) (b : EF3) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ M ≤ 4 * PNat ∧
        PackedBound M w ∧ b.canonical ∧
        (encodeScriptNum (w + P_PACKED) :: rest)[k]? = some (encodeScriptNum (pack17 b)) ∧
        sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum (w + P_PACKED) :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.scale (EF3.sub (unpack17 w) b) M2V2_INV_2_32)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, k, M, w, b, rest, hfk, hM, hw, hb, hgk, rfl, rfl⟩
  have hlk1 := m2v2B2_lk_fn47 htbl
  have hMle : M + (PNat + 1) ≤ 128 * 256 ^ 16 := by
    have : 4 * PNat + (PNat + 1) ≤ 128 * 256 ^ 16 := by unfold PNat; decide
    omega
  have hMP : M + PNat ≤ 256 ^ 17 := by
    have h128 : 128 * 256 ^ 16 ≤ 256 ^ 17 := (by decide); omega
  have ⟨hSubB, hSubU⟩ := b2_packedBound_sub_p hMP hw (pack17_packedBound b hb)
  rw [unpack17_pack17 b hb] at hSubU
  have hProdLe : (M + PNat) * m2v2Inv2_32Nat ≤ 128 * 256 ^ 16 := by
    have h1 : (M + PNat) * m2v2Inv2_32Nat ≤ (5 * PNat) * m2v2Inv2_32Nat :=
      Nat.mul_le_mul_right m2v2Inv2_32Nat (by omega)
    have h2 : (5 * PNat) * m2v2Inv2_32Nat ≤ 128 * 256 ^ 16 := by unfold PNat m2v2Inv2_32Nat; decide
    omega
  have ⟨hMulB, hMulU⟩ := b2_packedBound_mul_inv2_32 hProdLe hSubB
  rw [hSubU] at hMulU
  have hP1B := sc_packedBound_add hw b2_p_packed_pb
  have hfwP : FitsNum (w + P_PACKED) := packedBound_fitsNum hMle hP1B
  have hfb : FitsNum (pack17 b) := packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound b hb)
  have hfSub : FitsNum (w + P_PACKED - pack17 b) := packedBound_fitsNum (by omega) hSubB
  have hfMul : FitsNum ((w + P_PACKED - pack17 b) * M2V2_INV_2_32) := packedBound_fitsNum hProdLe hMulB
  apply rt_cast_cost (show 1+(1+(1+(1+(1+((1+23)+0))))) = 29 by decide)
  apply rt_pick hcfg hact (by decide) rfl hfk hgk
  apply rt_sub hcfg hact (by decide) rfl hfwP hfb hfSub
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_inv2_32]
  apply rt_mul hcfg hact (by decide) rfl hfSub b2_fits_inv2_32 hfMul
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, (w + P_PACKED - pack17 b) * M2V2_INV_2_32, rest,
     sc_packedBound_mono hProdLe hMulB, rfl, by rw [hMulU]⟩
  exact runsTo_refl _

/-- `blob2 fn39` (`id = 0x0a`, 4 ops, cost `68`): `SLICE24_PK17` then `SUB_MUL_PK` (`0x7b`). -/
theorem cert_m2v2_b2Fn39_SLICE_SUB_MUL :
    FnSpec m2v2B2FnOps_39 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 68 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (Mc : Nat) (blob : ByteArray) (off : Nat) (a : EF3) (wc : Int) (rest : List ByteArray),
        off + 24 ≤ blob.size ∧ FitsNum (Int.ofNat off) ∧
        Mc + (16 * PNat ^ 2 + 1) ≤ 128 * 256 ^ 16 ∧
        a.canonical ∧ PackedBound Mc wc ∧
        let e := decodeEF3_24 (blob.extract off (off + 24))
        e.canonical ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: encodeScriptNum (pack17 a) :: encodeScriptNum wc :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.sub (unpack17 wc) (EF3.mul a e))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, Mc, blob, off, a, wc, rest, hle, hoff, hMc, ha, hwc, he, rfl, rfl⟩
  have hlk8 := m2v2B2_lk_fn54 htbl
  have hlk7b := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_63
  apply rt_cast_cost (show 1+((1+22)+(1+((1+42)+0))) = 68 by decide)
  apply rt_smallInt 8 hact (by decide) rfl
  rw [m2v2_enc_small 8 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by decide) rfl hlk8 decode_m2v2FnBody_54
    ⟨hcfg, rfl, rfl, rfl, blob, off, encodeScriptNum (pack17 a) :: encodeScriptNum wc :: rest, hle, hoff, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn63_SUB_MUL_PK hact (by decide) rfl hlk7b decode_m2v2B2FnBody_63
    ⟨hcfg, htbl, rfl, rfl, rfl, Mc, a, decodeEF3_24 (blob.extract off (off + 24)), wc, rest,
     hMc, ha, he, hwc, rfl, rfl⟩
  exact runsTo_refl _

/-- `blob2 fn43` (`id = 0x7a`, 10 ops, cost `21`): `tTbl` delta prologue —
    picks `wa = rest[74]`, `wb = rest[8]`, pushes `m2v2MulUnredPk wa wb`, then picks `rest[74]` and `rest[75]`. -/
theorem cert_m2v2_b2Fn43_TTBL_DELTA_SETUP :
    FnSpec m2v2B2FnOps_43 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 21 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (ma mb : Nat) (wa wb : Int) (v2 : ByteArray) (rest : List ByteArray),
        ma * mb ≤ 8 ∧ ma ≤ 8 ∧ mb ≤ 8 ∧
        PackedBound (ma * PNat) wa ∧ PackedBound (mb * PNat) wb ∧
        rest[74]? = some (encodeScriptNum wa) ∧ rest[8]? = some (encodeScriptNum wb) ∧
        rest[75]? = some v2 ∧
        sin = rest ∧
        sout = v2 :: encodeScriptNum wa :: encodeScriptNum (m2v2MulUnredPk wa wb) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, ma, mb, wa, wb, v2, rest, hmab, hma, hmb, hwa, hwb, hg74, hg8, hg75, rfl, rfl⟩
  have hlk3 := m2v2B2_lk_fn49 htbl
  apply rt_cast_cost (show 1+(1+(1+(1+(1+((1+11)+(1+(1+(1+(1+0))))))))) = 21 by decide)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 74 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 74 (by decide)) hg74
  apply rt_smallInt 9 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 9 (by decide)) (by simpa using hg8)
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, ma, mb, wa, wb, sin, hmab, hma, hmb, hwa, hwb, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 75 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 75 (by decide)) (by simpa using hg74)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 77 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 77 (by decide)) (by simpa using hg75)
  exact runsTo_refl _

/-- `blob2 fn15` (`id = 0x75`, 9 ops, cost `98`): computes `m2v2XorB` step
    `EF3.sub (unpack17 wSum) (EF3.scale (EF3.mul a b) 2)` where `b` is picked at depth `k`. -/
theorem cert_m2v2_b2Fn15_XORB_STEP :
    FnSpec m2v2B2FnOps_15 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 98 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k M : Nat) (a b : EF3) (wSum : Int) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ M + (PNat + 1) ≤ 128 * 256 ^ 16 ∧
        a.canonical ∧ b.canonical ∧ PackedBound M wSum ∧
        (encodeScriptNum (pack17 a) :: encodeScriptNum wSum :: rest)[k]? = some (encodeScriptNum (pack17 b)) ∧
        sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum (pack17 a) :: encodeScriptNum wSum :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.sub (unpack17 wSum) (EF3.scale (EF3.mul a b) 2))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, k, M, a, b, wSum, rest, hfk, hM, ha, hb, hwS, hgk, rfl, rfl⟩
  have hlk0 := m2v2B2_lk_fn46 htbl
  have hlk1 := m2v2B2_lk_fn47 htbl
  have hlk51 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_59
  have hMulC : (EF3.mul a b).canonical := sc_ef3_mul_canon a b
  have ⟨hB2, hU2⟩ := b2_packedBound_mul_nat_pos (by decide : 0 < 2) (by unfold PNat; decide) (pack17_packedBound _ hMulC)
  rw [unpack17_pack17 _ hMulC] at hU2
  have hScC : (EF3.scale (EF3.mul a b) 2).canonical := b2_ef3_scale_canon _ _
  apply rt_cast_cost (show 1+(1+((1+34)+(1+(1+(1+((1+23)+(1+((1+32)+0)))))))) = 98 by decide)
  apply rt_pick hcfg hact (by decide) rfl hfk hgk
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 a, pack17 b, encodeScriptNum wSum :: rest,
     by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound a ha),
     sc_packedBound_mono (by omega) (pack17_packedBound b hb),
     rfl, by rw [unpack17_pack17 a ha, unpack17_pack17 b hb]⟩
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_lshift hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound _ hMulC))
    (fitsNum_small 1 (by decide)) (by decide)
    (packedBound_fitsNum (by unfold PNat; decide) hB2)
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, pack17 (EF3.mul a b) * Int.ofNat (2 ^ 1), encodeScriptNum wSum :: rest,
     sc_packedBound_mono (by unfold PNat; decide) hB2, rfl, by rw [hU2]⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn59_SUB_PK hact (by decide) rfl hlk51 decode_m2v2B2FnBody_59
    ⟨hcfg, htbl, rfl, rfl, rfl, M, wSum, pack17 (EF3.scale (EF3.mul a b) 2), rest, hM, hwS,
     pack17_packedBound _ hScC, rfl, by rw [unpack17_pack17 _ hScC]⟩
  exact runsTo_refl _

/-- `blob2 fn45` (`id = 0x0c`, 5 ops, cost `68`): AIR Horner constraint step —
    picks `b` at `k`, computes `a - b` via `SUB_UNRED_PK`, then `((acc + m*(a - b)) * x)` unreduced via `FMA_MUL_UNRED`. -/
theorem cert_m2v2_b2Fn45_PICK_SUB_HORNER :
    FnSpec m2v2B2FnOps_45 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 68 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k ma mm Mc : Nat) (wa wm wc : Int) (b x : EF3) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ ma ≤ 7 ∧ mm ≤ 8 ∧ mm * (ma + 1) ≤ 8 ∧
        Mc + 15 * (mm * (ma + 1)) * PNat ^ 2 ≤ 128 * 256 ^ 16 ∧
        PackedBound (ma * PNat) wa ∧ PackedBound (mm * PNat) wm ∧ PackedBound Mc wc ∧
        b.canonical ∧ x.canonical ∧
        (encodeScriptNum wa :: encodeScriptNum wm :: encodeScriptNum wc :: encodeScriptNum (pack17 x) :: rest)[k]? =
          some (encodeScriptNum (pack17 b)) ∧
        sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum wa :: encodeScriptNum wm ::
              encodeScriptNum wc :: encodeScriptNum (pack17 x) :: rest ∧
        sout = encodeScriptNum (m2v2MulUnredPk (pack17 (EF3.add (unpack17 wc)
                  (EF3.mul (unpack17 wm) (EF3.sub (unpack17 wa) b)))) (pack17 x)) ::
               encodeScriptNum (pack17 x) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, k, ma, mm, Mc, wa, wm, wc, b, x, rest,
    hfk, hma, hmm, hprod, hMc, hwa, hwm, hwc, hb, hx, hgk, rfl, rfl⟩
  have hlk46 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_60
  have hlk47 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_55
  have hMaLe : ma * PNat + (PNat + 1) ≤ 128 * 256 ^ 16 := by
    have h1 : ma * PNat ≤ 7 * PNat := Nat.mul_le_mul_right PNat hma
    have h2 : 7 * PNat + (PNat + 1) ≤ 128 * 256 ^ 16 := by unfold PNat; decide
    omega
  have hMaP : ma * PNat + PNat ≤ 256 ^ 17 := by
    have h128 : 128 * 256 ^ 16 ≤ 256 ^ 17 := (by decide); omega
  have ⟨hSubB, hSubU⟩ := b2_packedBound_sub_p hMaP hwa (pack17_packedBound b hb)
  rw [unpack17_pack17 b hb] at hSubU
  apply rt_cast_cost (show 1+(1+((1+7)+(1+((1+56)+0)))) = 68 by decide)
  apply rt_pick hcfg hact (by decide) rfl hfk hgk
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn60_SUB_UNRED_PK hact (by decide) rfl hlk46 decode_m2v2B2FnBody_60
    ⟨hcfg, htbl, rfl, rfl, rfl, ma * PNat, wa, pack17 b,
     encodeScriptNum wm :: encodeScriptNum wc :: encodeScriptNum (pack17 x) :: rest, hMaLe, hwa,
     pack17_packedBound b hb, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn55_FMA_MUL_UNRED hact (by decide) rfl hlk47 decode_m2v2B2FnBody_55
    ⟨hcfg, htbl, rfl, rfl, rfl, mm, ma + 1, Mc, wm, wa + P_PACKED - pack17 b, wc, x, rest,
     hprod, hmm, by omega, hMc, hwm, sc_packedBound_mono (by rw [Nat.add_mul, Nat.one_mul]; exact Nat.le_refl _) hSubB,
     hwc, hx, rfl, by rw [hSubU]⟩
  exact runsTo_refl _

/-- `blob2 fn52` (`id = 0x78`, 12 ops, cost `56`): `FMA_POP_ALT51`, then picks `rest[112]` and `rest[49..46]`. -/
theorem cert_m2v2_b2Fn52_POP_ALT_PICK5_71 :
    FnSpec m2v2B2FnOps_52 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 56 ∧ fnOut = fn ∧
      ∃ (a b t0 : EF3) (b51 tTail v0 v1 v2 v3 v4 : ByteArray) (rest altRest : List ByteArray),
        a.canonical ∧ b.canonical ∧ M2V2TTblEntry b51 t0 ∧
        rest[112]? = some v0 ∧ rest[49]? = some v1 ∧ rest[48]? = some v2 ∧
        rest[47]? = some v3 ∧ rest[46]? = some v4 ∧
        sin = encodeScriptNum (pack17 b) :: encodeScriptNum (pack17 a) :: rest ∧
        alt = (b51 ++ tTail) :: altRest ∧
        sout = v4 :: v3 :: v2 :: v1 :: v0 :: encodeScriptNum (pack17 (EF3.add t0 (EF3.mul a b))) :: rest ∧
        altOut = tTail :: altRest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, a, b, t0, b51, tTail, v0, v1, v2, v3, v4, rest, altRest,
    ha, hb, ht0, hg0, hg1, hg2, hg3, hg4, rfl, rfl, rfl, rfl⟩
  have hlk64 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_64
  apply rt_cast_cost (show 1+((1+44)+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))) = 56 by decide)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn64_FMA_POP_ALT51 hact (by decide) rfl hlk64 decode_m2v2B2FnBody_64
    ⟨hcfg, htbl, rfl, rfl, a, b, t0, b51, tTail, rest, altRest, ha, hb, ht0, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 113 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 113 (by decide)) (by simpa using hg0)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 51 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by simpa using hg1)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 51 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by simpa using hg2)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 51 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by simpa using hg3)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 51 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by simpa using hg4)
  exact runsTo_refl _

/-- `blob2 fn53` (`id = 0x65`, 12 ops, cost `56`): `FMA_POP_ALT51`, then picks `rest[111]` and `rest[48..45]`. -/
theorem cert_m2v2_b2Fn53_POP_ALT_PICK5_70 :
    FnSpec m2v2B2FnOps_53 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 56 ∧ fnOut = fn ∧
      ∃ (a b t0 : EF3) (b51 tTail v0 v1 v2 v3 v4 : ByteArray) (rest altRest : List ByteArray),
        a.canonical ∧ b.canonical ∧ M2V2TTblEntry b51 t0 ∧
        rest[111]? = some v0 ∧ rest[48]? = some v1 ∧ rest[47]? = some v2 ∧
        rest[46]? = some v3 ∧ rest[45]? = some v4 ∧
        sin = encodeScriptNum (pack17 b) :: encodeScriptNum (pack17 a) :: rest ∧
        alt = (b51 ++ tTail) :: altRest ∧
        sout = v4 :: v3 :: v2 :: v1 :: v0 :: encodeScriptNum (pack17 (EF3.add t0 (EF3.mul a b))) :: rest ∧
        altOut = tTail :: altRest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, a, b, t0, b51, tTail, v0, v1, v2, v3, v4, rest, altRest,
    ha, hb, ht0, hg0, hg1, hg2, hg3, hg4, rfl, rfl, rfl, rfl⟩
  have hlk64 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_64
  apply rt_cast_cost (show 1+((1+44)+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))) = 56 by decide)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn64_FMA_POP_ALT51 hact (by decide) rfl hlk64 decode_m2v2B2FnBody_64
    ⟨hcfg, htbl, rfl, rfl, a, b, t0, b51, tTail, rest, altRest, ha, hb, ht0, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 112 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 112 (by decide)) (by simpa using hg0)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 50 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 50 (by decide)) (by simpa using hg1)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 50 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 50 (by decide)) (by simpa using hg2)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 50 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 50 (by decide)) (by simpa using hg3)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 50 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 50 (by decide)) (by simpa using hg4)
  exact runsTo_refl _

/-- `blob2 fn56` (`id = 0x54`, 16 ops, cost `160`): `SLICE24_PK17`, `ENC4_PK`, `FMA_POP_ALT51`,
    then picks `rest[110]` and `rest[47..44]`. -/
theorem cert_m2v2_b2Fn56_SLICE_ENC4_POP_PICK5 :
    FnSpec m2v2B2FnOps_56 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 160 ∧ fnOut = fn ∧
      ∃ (blob : ByteArray) (off : Nat) (t0 t1 t2 g b1 b2 b3 ac tt0 : EF3)
        (b51 tTail v0 v1 v2 v3 v4 : ByteArray) (rest altRest : List ByteArray),
        off + 24 ≤ blob.size ∧ FitsNum (Int.ofNat off) ∧
        t0.canonical ∧ t1.canonical ∧ t2.canonical ∧
        g.canonical ∧ b1.canonical ∧ b2.canonical ∧ b3.canonical ∧ ac.canonical ∧ M2V2TTblEntry b51 tt0 ∧
        let t3 := decodeEF3_24 (blob.extract off (off + 24))
        t3.canonical ∧
        rest[110]? = some v0 ∧ rest[47]? = some v1 ∧ rest[46]? = some v2 ∧
        rest[45]? = some v3 ∧ rest[44]? = some v4 ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob ::
              encodeScriptNum (pack17 t2) :: encodeScriptNum (pack17 t1) :: encodeScriptNum (pack17 t0) ::
              encodeScriptNum (pack17 b3) :: encodeScriptNum (pack17 b2) :: encodeScriptNum (pack17 b1) ::
              encodeScriptNum (pack17 g) :: encodeScriptNum (pack17 ac) :: rest ∧
        alt = (b51 ++ tTail) :: altRest ∧
        let enc := EF3.add (EF3.add (EF3.add (EF3.add g t0) (EF3.mul b1 t1)) (EF3.mul b2 t2)) (EF3.mul b3 t3)
        sout = v4 :: v3 :: v2 :: v1 :: v0 :: encodeScriptNum (pack17 (EF3.add tt0 (EF3.mul ac enc))) :: rest ∧
        altOut = tTail :: altRest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, blob, off, t0, t1, t2, g, b1, b2, b3, ac, tt0, b51, tTail,
    v0, v1, v2, v3, v4, rest, altRest, hle, hoff, ht0, ht1, ht2, hg, hb1, hb2, hb3, hac, htt0, ht3,
    hg0, hg1, hg2, hg3, hg4, rfl, rfl, rfl, rfl⟩
  have hlk8 := m2v2B2_lk_fn54 htbl
  have hlk41 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_69
  have hlk64 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_64
  let t3 := decodeEF3_24 (blob.extract off (off + 24))
  have hEncC : (EF3.add (EF3.add (EF3.add (EF3.add g t0) (EF3.mul b1 t1)) (EF3.mul b2 t2)) (EF3.mul b3 t3)).canonical :=
    sc_ef3_add_canon _ _
  apply rt_cast_cost (show 1+((1+22)+(1+((1+78)+(1+((1+44)+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))) = 160 by decide)
  apply rt_smallInt 8 hact (by decide) rfl
  rw [m2v2_enc_small 8 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by decide) rfl hlk8 decode_m2v2FnBody_54
    ⟨hcfg, rfl, rfl, rfl, blob, off, _, hle, hoff, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn69_ENC4_PK hact (by decide) rfl hlk41 decode_m2v2B2FnBody_69
    ⟨hcfg, htbl, rfl, rfl, rfl, g, b1, b2, b3, t0, t1, t2, t3, encodeScriptNum (pack17 ac) :: rest,
     hg, hb1, hb2, hb3, ht0, ht1, ht2, ht3, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn64_FMA_POP_ALT51 hact (by decide) rfl hlk64 decode_m2v2B2FnBody_64
    ⟨hcfg, htbl, rfl, rfl, ac, _, tt0, b51, tTail, rest, altRest, hac, hEncC, htt0, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 111 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 111 (by decide)) (by simpa using hg0)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 49 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 49 (by decide)) (by simpa using hg1)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 49 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 49 (by decide)) (by simpa using hg2)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 49 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 49 (by decide)) (by simpa using hg3)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 49 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 49 (by decide)) (by simpa using hg4)
  exact runsTo_refl _

/-! ## Section 3: Level-2 & Level-3 Macros (Composing Level-1 Macros) -/

/-- `blob2 fn4` (`id = 0x60`, 4 ops, cost `28`): `SLICE24_PK17` then `b2Fn24` (`0xa1 PICK` = `rest[160]`). -/
theorem cert_m2v2_b2Fn4_SLICE_PICKA1 :
    FnSpec m2v2B2FnOps_4 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 28 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob v : ByteArray) (off : Nat) (rest : List ByteArray),
        off + 24 ≤ blob.size ∧ FitsNum (Int.ofNat off) ∧ rest[160]? = some v ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: rest ∧
        sout = v :: encodeScriptNum (pack17 (decodeEF3_24 (blob.extract off (off + 24)))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, blob, v, off, rest, hle, hoff, hget, rfl, rfl⟩
  have hlk8 := m2v2B2_lk_fn54 htbl
  have hlk43 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_24
  apply rt_cast_cost (show 1+((1+22)+(1+((1+2)+0))) = 28 by decide)
  apply rt_smallInt 8 hact (by decide) rfl
  rw [m2v2_enc_small 8 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by decide) rfl hlk8 decode_m2v2FnBody_54
    ⟨hcfg, rfl, rfl, rfl, blob, off, rest, hle, hoff, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn24_PICK161 hact (by decide) rfl hlk43 decode_m2v2B2FnBody_24
    ⟨hcfg, rfl, rfl, rfl, v, _, by simpa using hget, rfl, rfl⟩
  exact runsTo_refl _

/-- `blob2 fn27` (`id = 0x5a`, 4 ops, cost `31`): `b2Fn1` (`SLICE_ADD_LSH6`) then picks `rest[85]`. -/
theorem cert_m2v2_b2Fn27_SLICE_ADD_LSH6_PICK56 :
    FnSpec m2v2B2FnOps_27 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 31 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob v : ByteArray) (off : Nat) (acc : Int) (rest : List ByteArray),
        off + 24 ≤ blob.size ∧ FitsNum (Int.ofNat off) ∧ FitsNum acc ∧
        let e := decodeEF3_24 (blob.extract off (off + 24))
        e.canonical ∧ FitsNum (acc + pack17 e) ∧ FitsNum ((acc + pack17 e) * Int.ofNat (2 ^ 6)) ∧
        rest[85]? = some v ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: encodeScriptNum acc :: rest ∧
        sout = v :: encodeScriptNum ((acc + pack17 e) * Int.ofNat (2 ^ 6)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, blob, v, off, acc, rest, hle, hoff, hfacc, he, hfad, hfl, hget, rfl, rfl⟩
  have hlk58 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_1
  apply rt_cast_cost (show 1+((1+27)+(1+(1+0))) = 31 by decide)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn1_SLICE_ADD_LSH6 hact (by decide) rfl hlk58 decode_m2v2B2FnBody_1
    ⟨hcfg, htbl, rfl, rfl, rfl, blob, off, acc, rest, hle, hoff, hfacc, he, hfad, hfl, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 86 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 86 (by decide)) (by simpa using hget)
  exact runsTo_refl _

/-- `blob2 fn9` (`id = 0x6b`, 5 ops, cost `26`): `tTbl` inter-bit bridge —
    drops top, nips 2nd, concatenates `b1 ++ b2`, then runs `b2Fn43` (`TTBL_DELTA_SETUP`). -/
theorem cert_m2v2_b2Fn9_TTBL_CAT_SETUP :
    FnSpec m2v2B2FnOps_9 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 26 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (ma mb : Nat) (wa wb : Int) (d1 d2 b1 b2 v2 : ByteArray) (rest : List ByteArray),
        (b1 ++ b2).data.size ≤ 10000 ∧
        ma * mb ≤ 8 ∧ ma ≤ 8 ∧ mb ≤ 8 ∧
        PackedBound (ma * PNat) wa ∧ PackedBound (mb * PNat) wb ∧
        ((b1 ++ b2) :: rest)[74]? = some (encodeScriptNum wa) ∧
        ((b1 ++ b2) :: rest)[8]? = some (encodeScriptNum wb) ∧
        ((b1 ++ b2) :: rest)[75]? = some v2 ∧
        sin = d1 :: b2 :: d2 :: b1 :: rest ∧
        sout = v2 :: encodeScriptNum wa :: encodeScriptNum (m2v2MulUnredPk wa wb) :: (b1 ++ b2) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, ma, mb, wa, wb, d1, d2, b1, b2, v2, rest, hsz, hmab, hma, hmb, hwa, hwb, hg74, hg8, hg75, rfl, rfl⟩
  have hlk7a := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_43
  apply rt_cast_cost (show 1+(1+(1+(1+((1+21)+0)))) = 26 by decide)
  apply rt_drop hact (by decide) rfl
  apply rt_nip hact (by decide) rfl
  apply rt_cat hcfg hact (by decide) rfl hsz
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn43_TTBL_DELTA_SETUP hact (by decide) rfl hlk7a decode_m2v2B2FnBody_43
    ⟨hcfg, htbl, rfl, rfl, rfl, ma, mb, wa, wb, v2, (b1 ++ b2) :: rest, hmab, hma, hmb, hwa, hwb, hg74, hg8, hg75, rfl, rfl⟩
  exact runsTo_refl _

/-- `blob2 fn14` (`id = 0x76`, 6 ops, cost `48`): `b2Fn18` (`PICK_FMA`) then picks `rest[22]` and `rest[20]`. -/
theorem cert_m2v2_b2Fn14_PICK_FMA_PICK17_16 :
    FnSpec m2v2B2FnOps_14 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 48 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k ma mb Mc : Nat) (wa wb wc : Int) (v1 v2 : ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ ma * mb ≤ 8 ∧ ma ≤ 8 ∧ mb ≤ 8 ∧
        Mc + 15 * (ma * mb) * PNat ^ 2 ≤ 128 * 256 ^ 16 ∧
        PackedBound (ma * PNat) wa ∧ PackedBound (mb * PNat) wb ∧ PackedBound Mc wc ∧
        (encodeScriptNum wa :: encodeScriptNum wc :: rest)[k]? = some (encodeScriptNum wb) ∧
        rest[22]? = some v1 ∧ rest[20]? = some v2 ∧
        sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum wa :: encodeScriptNum wc :: rest ∧
        sout = v2 :: v1 :: encodeScriptNum (pack17 (EF3.add (unpack17 wc) (EF3.mul (unpack17 wa) (unpack17 wb)))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, k, ma, mb, Mc, wa, wb, wc, v1, v2, rest, hfk, hmab, hma, hmb, hMc, hwa, hwb, hwc, hgk, hg1, hg2, rfl, rfl⟩
  have hlk3b := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_18
  apply rt_cast_cost (show 1+((1+42)+(1+(1+(1+(1+0))))) = 48 by decide)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn18_PICK_FMA hact (by decide) rfl hlk3b decode_m2v2B2FnBody_18
    ⟨hcfg, htbl, rfl, rfl, rfl, k, ma, mb, Mc, wa, wb, wc, rest, hfk, hmab, hma, hmb, hMc, hwa, hwb, hwc, hgk, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 23 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 23 (by decide)) (by simpa using hg1)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 22 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 22 (by decide)) (by simpa using hg2)
  exact runsTo_refl _

/-- `blob2 fn28` (`id = 0x69`, 6 ops, cost `48`): `b2Fn18` (`PICK_FMA`) then picks `rest[90]` and `rest[20]`. -/
theorem cert_m2v2_b2Fn28_PICK_FMA_PICK5B_16 :
    FnSpec m2v2B2FnOps_28 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 48 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k ma mb Mc : Nat) (wa wb wc : Int) (v1 v2 : ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ ma * mb ≤ 8 ∧ ma ≤ 8 ∧ mb ≤ 8 ∧
        Mc + 15 * (ma * mb) * PNat ^ 2 ≤ 128 * 256 ^ 16 ∧
        PackedBound (ma * PNat) wa ∧ PackedBound (mb * PNat) wb ∧ PackedBound Mc wc ∧
        (encodeScriptNum wa :: encodeScriptNum wc :: rest)[k]? = some (encodeScriptNum wb) ∧
        rest[90]? = some v1 ∧ rest[20]? = some v2 ∧
        sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum wa :: encodeScriptNum wc :: rest ∧
        sout = v2 :: v1 :: encodeScriptNum (pack17 (EF3.add (unpack17 wc) (EF3.mul (unpack17 wa) (unpack17 wb)))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, k, ma, mb, Mc, wa, wb, wc, v1, v2, rest, hfk, hmab, hma, hmb, hMc, hwa, hwb, hwc, hgk, hg1, hg2, rfl, rfl⟩
  have hlk3b := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_18
  apply rt_cast_cost (show 1+((1+42)+(1+(1+(1+(1+0))))) = 48 by decide)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn18_PICK_FMA hact (by decide) rfl hlk3b decode_m2v2B2FnBody_18
    ⟨hcfg, htbl, rfl, rfl, rfl, k, ma, mb, Mc, wa, wb, wc, rest, hfk, hmab, hma, hmb, hMc, hwa, hwb, hwc, hgk, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 91 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 91 (by decide)) (by simpa using hg1)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 22 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 22 (by decide)) (by simpa using hg2)
  exact runsTo_refl _

/-- `blob2 fn46` (`id = 0x59`, 11 ops, cost `125`): `tTbl` doubling `del` step —
    `s1 = EF3.add wc (EF3.mul wa wb)`, then `EF3.add acc2 (EF3.mul (EF3.sub y (EF3.scale s1 2)) b3)`. -/
theorem cert_m2v2_b2Fn46_TTBL_DEL_STEP :
    FnSpec m2v2B2FnOps_46 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 125 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k ma mb Mc M2 : Nat) (wa wb wc wacc2 : Int) (y b3 : EF3) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ ma * mb ≤ 8 ∧ ma ≤ 8 ∧ mb ≤ 8 ∧
        Mc + 15 * (ma * mb) * PNat ^ 2 ≤ 128 * 256 ^ 16 ∧
        M2 + 15 * (2 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 ∧
        PackedBound (ma * PNat) wa ∧ PackedBound (mb * PNat) wb ∧ PackedBound Mc wc ∧
        PackedBound M2 wacc2 ∧ y.canonical ∧ b3.canonical ∧
        (encodeScriptNum wa :: encodeScriptNum wc :: encodeScriptNum (pack17 y) :: encodeScriptNum wacc2 :: rest)[k]? =
          some (encodeScriptNum wb) ∧
        rest[7]? = some (encodeScriptNum (pack17 b3)) ∧
        sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum wa :: encodeScriptNum wc ::
              encodeScriptNum (pack17 y) :: encodeScriptNum wacc2 :: rest ∧
        let s1 := EF3.add (unpack17 wc) (EF3.mul (unpack17 wa) (unpack17 wb))
        sout = encodeScriptNum (pack17 (EF3.add (unpack17 wacc2) (EF3.mul (EF3.sub y (EF3.scale s1 2)) b3))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, k, ma, mb, Mc, M2, wa, wb, wc, wacc2, y, b3, rest,
    hfk, hmab, hma, hmb, hMc, hM2, hwa, hwb, hwc, hw2, hy, hb3, hgk, hg7, rfl, rfl⟩
  have hlk3b := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_18
  have hlk1 := m2v2B2_lk_fn47 htbl
  have hlk46 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_60
  let s1 := EF3.add (unpack17 wc) (EF3.mul (unpack17 wa) (unpack17 wb))
  have hs1C : s1.canonical := sc_ef3_add_canon _ _
  have ⟨hB2, hU2⟩ := b2_packedBound_mul_nat_pos (by decide : 0 < 2) (by unfold PNat; decide) (pack17_packedBound s1 hs1C)
  rw [unpack17_pack17 s1 hs1C] at hU2
  have hs2C : (EF3.scale s1 2).canonical := b2_ef3_scale_canon s1 2
  have ⟨hSubB, hSubU⟩ := b2_packedBound_sub_p (M := PNat) (by unfold PNat; decide)
    (pack17_packedBound y hy) (pack17_packedBound _ hs2C)
  rw [unpack17_pack17 y hy, unpack17_pack17 _ hs2C] at hSubU
  apply rt_cast_cost (show 1+((1+42)+(1+(1+(1+((1+23)+(1+((1+7)+(1+(1+((1+42)+0)))))))))) = 125 by decide)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn18_PICK_FMA hact (by decide) rfl hlk3b decode_m2v2B2FnBody_18
    ⟨hcfg, htbl, rfl, rfl, rfl, k, ma, mb, Mc, wa, wb, wc,
     encodeScriptNum (pack17 y) :: encodeScriptNum wacc2 :: rest,
     hfk, hmab, hma, hmb, hMc, hwa, hwb, hwc, hgk, rfl, rfl⟩
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_lshift hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound s1 hs1C))
    (fitsNum_small 1 (by decide)) (by decide)
    (packedBound_fitsNum (by unfold PNat; decide) hB2)
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, pack17 s1 * Int.ofNat (2 ^ 1),
     encodeScriptNum (pack17 y) :: encodeScriptNum wacc2 :: rest,
     sc_packedBound_mono (by unfold PNat; decide) hB2, rfl, by rw [hU2]⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn60_SUB_UNRED_PK hact (by decide) rfl hlk46 decode_m2v2B2FnBody_60
    ⟨hcfg, htbl, rfl, rfl, rfl, PNat, pack17 y, pack17 (EF3.scale s1 2), encodeScriptNum wacc2 :: rest,
     by unfold PNat; decide, pack17_packedBound y hy, pack17_packedBound _ hs2C, rfl, rfl⟩
  apply rt_smallInt 9 hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn18_PICK_FMA hact (by decide) rfl hlk3b decode_m2v2B2FnBody_18
    ⟨hcfg, htbl, rfl, rfl, rfl, 9, 2, 1, M2, pack17 y + P_PACKED - pack17 (EF3.scale s1 2), pack17 b3, wacc2, rest,
     fitsNum_small 9 (by decide), by decide, by decide, by decide, hM2,
     sc_packedBound_mono (by omega) hSubB, sc_packedBound_mono (by omega) (pack17_packedBound b3 hb3),
     hw2, by simpa using hg7, rfl, by rw [hSubU, unpack17_pack17 b3 hb3]⟩
  exact runsTo_refl _

/-- `blob2 fn49` (`id = 0x56`, 9 ops, cost `110`): AIR booleanity Horner step —
    picks `y` at `k`, computes `((acc + m * (y * (y - 1))) * x)` unreduced, then picks `rest[46]`. -/
theorem cert_m2v2_b2Fn49_BOOL_HORNER_PICK30 :
    FnSpec m2v2B2FnOps_49 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 110 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k mm Mc : Nat) (wm wc : Int) (y x : EF3) (v : ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ mm ≤ 8 ∧
        Mc + 15 * (mm * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 ∧
        PackedBound (mm * PNat) wm ∧ PackedBound Mc wc ∧ y.canonical ∧ x.canonical ∧
        (encodeScriptNum wm :: encodeScriptNum wc :: encodeScriptNum (pack17 x) :: rest)[k]? =
          some (encodeScriptNum (pack17 y)) ∧
        rest[46]? = some v ∧
        sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum wm :: encodeScriptNum wc ::
              encodeScriptNum (pack17 x) :: rest ∧
        sout = v :: encodeScriptNum (m2v2MulUnredPk (pack17 (EF3.add (unpack17 wc)
                  (EF3.mul (unpack17 wm) (EF3.mul y (EF3.sub y EF3.one))))) (pack17 x)) ::
               encodeScriptNum (pack17 x) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, k, mm, Mc, wm, wc, y, x, v, rest,
    hfk, hmm, hMc, hwm, hwc, hy, hx, hgk, hgv, rfl, rfl⟩
  have hlk42 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_13
  have hlk47 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_55
  have hBoolC : (EF3.mul y (EF3.sub y EF3.one)).canonical := sc_ef3_mul_canon _ _
  apply rt_cast_cost (show 1+(1+(1+(1+((1+45)+(1+((1+56)+(1+(1+0)))))))) = 110 by decide)
  apply rt_pick hcfg hact (by decide) rfl hfk hgk
  apply rt_dup hact (by decide) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  rw [b2_enc_pack17_one]
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn13_SUB_MUL hact (by decide) rfl hlk42 decode_m2v2B2FnBody_13
    ⟨hcfg, htbl, rfl, rfl, rfl, 1, 1, pack17 y, pack17 y, EF3.one,
     encodeScriptNum wm :: encodeScriptNum wc :: encodeScriptNum (pack17 x) :: rest,
     by decide, by decide, by decide,
     sc_packedBound_mono (by omega) (pack17_packedBound y hy),
     sc_packedBound_mono (by omega) (pack17_packedBound y hy),
     b2_ef3_one_canon, rfl, by rw [unpack17_pack17 y hy]⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn55_FMA_MUL_UNRED hact (by decide) rfl hlk47 decode_m2v2B2FnBody_55
    ⟨hcfg, htbl, rfl, rfl, rfl, mm, 1, Mc, wm, pack17 (EF3.mul y (EF3.sub y EF3.one)), wc, x, rest,
     by omega, hmm, by decide, hMc, hwm, sc_packedBound_mono (by omega) (pack17_packedBound _ hBoolC),
     hwc, hx, rfl, by rw [unpack17_pack17 _ hBoolC]⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 48 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 48 (by decide)) (by simpa using hgv)
  exact runsTo_refl _

/-- `blob2 fn50` (`id = 0x71`, 22 ops, cost `49`): 5-bit binary Horner over 5 consecutive
    canonical `EF3` elements at `rest[102..106]`:
    `e4 + 2*e3 + 4*e2 + 8*e1 + 16*e0` (used for `a6lo5`, `a7lo5`, and `cVal`!). -/
theorem cert_m2v2_b2Fn50_HORNER5_BIN :
    FnSpec m2v2B2FnOps_50 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 49 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (e0 e1 e2 e3 e4 : EF3) (rest : List ByteArray),
        e0.canonical ∧ e1.canonical ∧ e2.canonical ∧ e3.canonical ∧ e4.canonical ∧
        rest[102]? = some (encodeScriptNum (pack17 e0)) ∧
        rest[103]? = some (encodeScriptNum (pack17 e1)) ∧
        rest[104]? = some (encodeScriptNum (pack17 e2)) ∧
        rest[105]? = some (encodeScriptNum (pack17 e3)) ∧
        rest[106]? = some (encodeScriptNum (pack17 e4)) ∧
        sin = rest ∧
        sout = encodeScriptNum (pack17 (EF3.add (EF3.add (EF3.add (EF3.add e4
                  (EF3.scale e3 2)) (EF3.scale e2 4)) (EF3.scale e1 8)) (EF3.scale e0 16))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, e0, e1, e2, e3, e4, rest,
    he0, he1, he2, he3, he4, hg0, hg1, hg2, hg3, hg4, rfl, rfl⟩
  have hlk0f := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_19
  have hP0 := pack17_packedBound e0 he0; have hP1 := pack17_packedBound e1 he1
  have hP2 := pack17_packedBound e2 he2; have hP3 := pack17_packedBound e3 he3
  have hP4 := pack17_packedBound e4 he4
  have ⟨hB1, hU1⟩ := b2_packedBound_mul_nat_pos (by decide : 0 < 2) (by unfold PNat; decide) hP0
  rw [unpack17_pack17 e0 he0] at hU1
  have hB1a := sc_packedBound_add hB1 hP1
  have hU1a : unpack17 (pack17 e0 * Int.ofNat 2 + pack17 e1) = EF3.add (EF3.scale e0 2) e1 := by
    rw [sc_unpack17_add hB1 hP1 (by unfold PNat; decide), hU1, unpack17_pack17 e1 he1]; rfl
  have ⟨hB2, hU2⟩ := b2_packedBound_mul_nat_pos (by decide : 0 < 2) (by unfold PNat; decide) hB1a
  rw [hU1a] at hU2
  have hB2a := sc_packedBound_add hB2 hP2
  have hU2a : unpack17 ((pack17 e0 * Int.ofNat 2 + pack17 e1) * Int.ofNat 2 + pack17 e2) =
      EF3.add (EF3.scale (EF3.add (EF3.scale e0 2) e1) 2) e2 := by
    rw [sc_unpack17_add hB2 hP2 (by unfold PNat; decide), hU2, unpack17_pack17 e2 he2]; rfl
  have ⟨hB3, hU3⟩ := b2_packedBound_mul_nat_pos (by decide : 0 < 2) (by unfold PNat; decide) hB2a
  rw [hU2a] at hU3
  have hB3a := sc_packedBound_add hB3 hP3
  have hU3a : unpack17 (((pack17 e0 * Int.ofNat 2 + pack17 e1) * Int.ofNat 2 + pack17 e2) * Int.ofNat 2 + pack17 e3) =
      EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale e0 2) e1) 2) e2) 2) e3 := by
    rw [sc_unpack17_add hB3 hP3 (by unfold PNat; decide), hU3, unpack17_pack17 e3 he3]; rfl
  have ⟨hB4, hU4⟩ := b2_packedBound_mul_nat_pos (by decide : 0 < 2) (by unfold PNat; decide) hB3a
  rw [hU3a] at hU4
  have hAlg : EF3.add (unpack17 ((((pack17 e0 * Int.ofNat 2 + pack17 e1) * Int.ofNat 2 + pack17 e2) * Int.ofNat 2 + pack17 e3) * Int.ofNat 2))
      (unpack17 (pack17 e4)) =
      EF3.add (EF3.add (EF3.add (EF3.add e4 (EF3.scale e3 2)) (EF3.scale e2 4)) (EF3.scale e1 8)) (EF3.scale e0 16) := by
    rw [hU4, unpack17_pack17 e4 he4]
    change EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale e0 2) e1) 2) e2) 2) e3) 2) e4 = _
    simp only [b2_ef3_scale_add, b2_ef3_scale_mul]
    rw [show (2 : Int) * 2 = 4 by decide, show (4 : Int) * 2 = 8 by decide, show (8 : Int) * 2 = 16 by decide]
    rw [b2_ef3_add_comm _ e4]
    repeat rw [b2_ef3_add_assoc]
    rw [b2_ef3_add_comm (e0.scale 16), b2_ef3_add_comm (e1.scale 8), b2_ef3_add_comm (e2.scale 4)]
    repeat rw [b2_ef3_add_assoc]
  apply rt_cast_cost (show 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+27)+0))))))))))))))))))))) = 49 by decide)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 102 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 102 (by decide)) hg0
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_lshift hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) hP0) (fitsNum_small 1 (by decide)) (by decide)
    (packedBound_fitsNum (by unfold PNat; decide) hB1)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 104 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 104 (by decide)) (by simpa using hg1)
  apply rt_add hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) hB1) (packedBound_fitsNum (by unfold PNat; decide) hP1)
    (packedBound_fitsNum (by unfold PNat; decide) hB1a)
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_lshift hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) hB1a) (fitsNum_small 1 (by decide)) (by decide)
    (packedBound_fitsNum (by unfold PNat; decide) hB2)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 105 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 105 (by decide)) (by simpa using hg2)
  apply rt_add hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) hB2) (packedBound_fitsNum (by unfold PNat; decide) hP2)
    (packedBound_fitsNum (by unfold PNat; decide) hB2a)
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_lshift hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) hB2a) (fitsNum_small 1 (by decide)) (by decide)
    (packedBound_fitsNum (by unfold PNat; decide) hB3)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 106 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 106 (by decide)) (by simpa using hg3)
  apply rt_add hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) hB3) (packedBound_fitsNum (by unfold PNat; decide) hP3)
    (packedBound_fitsNum (by unfold PNat; decide) hB3a)
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_lshift hcfg hact (by decide) rfl
    (packedBound_fitsNum (by unfold PNat; decide) hB3a) (fitsNum_small 1 (by decide)) (by decide)
    (packedBound_fitsNum (by unfold PNat; decide) hB4)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 107 (by decide) (by decide)]
  apply rt_smallInt 15 hact (by decide) rfl
  rw [m2v2_enc_small 15 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b2Fn19_PICK_ADD_CANON hact (by decide) rfl hlk0f decode_m2v2B2FnBody_19
    ⟨hcfg, htbl, rfl, rfl, rfl, 107, (((PNat * 2 + PNat) * 2 + PNat) * 2 + PNat) * 2, PNat,
     ((((pack17 e0 * Int.ofNat 2 + pack17 e1) * Int.ofNat 2 + pack17 e2) * Int.ofNat 2 + pack17 e3) * Int.ofNat 2),
     pack17 e4, sin,
     fitsNum_small 107 (by decide), by unfold PNat; decide, hB4, hP4, by simpa using hg4,
     rfl, by rw [hAlg]⟩
  exact runsTo_refl _

/-- `blob2 fn44` (`id = 0x66`, 7 ops, cost `388`): LogUp 4-fraction group finisher —
    pops 4th `tTbl` entry `t3` (`d3 = t3 + a*b`), combines 4 fractions `[n0..n3] / [d0..d3]`
    into `(pg, qg)`, and computes `EF3.add pg (EF3.mul qg lam)` using `lam = rest[1]`. -/
theorem cert_m2v2_b2Fn44_LOGUP_GROUP_FINISH :
    FnSpec m2v2B2FnOps_44 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 388 ∧ fnOut = fn ∧
      ∃ (a b t3 n0 n1 n2 n3 d0 d1 d2 lam : EF3) (b51 tTail : ByteArray) (rest altRest : List ByteArray),
        a.canonical ∧ b.canonical ∧ M2V2TTblEntry b51 t3 ∧
        n0.canonical ∧ n1.canonical ∧ n2.canonical ∧ n3.canonical ∧
        d0.canonical ∧ d1.canonical ∧ d2.canonical ∧ lam.canonical ∧
        rest[1]? = some (encodeScriptNum (pack17 lam)) ∧
        sin = encodeScriptNum (pack17 b) :: encodeScriptNum (pack17 a) ::
              encodeScriptNum (pack17 d2) :: encodeScriptNum (pack17 d1) :: encodeScriptNum (pack17 d0) ::
              encodeScriptNum (pack17 n3) :: encodeScriptNum (pack17 n2) ::
              encodeScriptNum (pack17 n1) :: encodeScriptNum (pack17 n0) :: rest ∧
        alt = (b51 ++ tTail) :: altRest ∧
        let d3 := EF3.add t3 (EF3.mul a b)
        let (pg, qg) := m2v2Combine4Frac [n0, n1, n2, n3] [d0, d1, d2, d3]
        sout = encodeScriptNum (pack17 (EF3.add pg (EF3.mul qg lam))) :: rest ∧
        altOut = tTail :: altRest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, a, b, t3, n0, n1, n2, n3, d0, d1, d2, lam, b51, tTail, rest, altRest,
    ha, hb, ht3, hn0, hn1, hn2, hn3, hd0, hd1, hd2, hlam, hglam, rfl, rfl, rfl, rfl⟩
  have hlk64 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_64
  have hlk7c := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_68
  have hlk3b := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_18
  let d3 := EF3.add t3 (EF3.mul a b)
  have hd3 : d3.canonical := sc_ef3_add_canon _ _
  have hPgC : (m2v2Combine4Frac [n0, n1, n2, n3] [d0, d1, d2, d3]).1.canonical := by
    unfold m2v2Combine4Frac m2v2AddFrac; dsimp only; exact sc_ef3_add_canon _ _
  have hQgC : (m2v2Combine4Frac [n0, n1, n2, n3] [d0, d1, d2, d3]).2.canonical := by
    unfold m2v2Combine4Frac m2v2AddFrac; dsimp only; exact sc_ef3_mul_canon _ _
  apply rt_cast_cost (show 1+((1+44)+(1+((1+295)+(1+(1+((1+42)+0)))))) = 388 by decide)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn64_FMA_POP_ALT51 hact (by decide) rfl hlk64 decode_m2v2B2FnBody_64
    ⟨hcfg, htbl, rfl, rfl, a, b, t3, b51, tTail, _, altRest, ha, hb, ht3, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn68_COMBINE_4FRAC hact (by decide) rfl hlk7c decode_m2v2B2FnBody_68
    ⟨hcfg, htbl, rfl, rfl, rfl, n0, n1, n2, n3, d0, d1, d2, d3, rest,
     hn0, hn1, hn2, hn3, hd0, hd1, hd2, hd3, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn18_PICK_FMA hact (by decide) rfl hlk3b decode_m2v2B2FnBody_18
    ⟨hcfg, htbl, rfl, rfl, rfl, 3, 1, 1, PNat,
     pack17 (m2v2Combine4Frac [n0, n1, n2, n3] [d0, d1, d2, d3]).2,
     pack17 lam,
     pack17 (m2v2Combine4Frac [n0, n1, n2, n3] [d0, d1, d2, d3]).1, rest,
     fitsNum_small 3 (by decide), by decide, by decide, by decide, by unfold PNat; decide,
     sc_packedBound_mono (by omega) (pack17_packedBound _ hQgC),
     sc_packedBound_mono (by omega) (pack17_packedBound lam hlam),
     pack17_packedBound _ hPgC, by simpa using hglam, rfl,
     by rw [unpack17_pack17 _ hPgC, unpack17_pack17 _ hQgC, unpack17_pack17 lam hlam]⟩
  exact runsTo_refl _

/-- `blob2 fn3` (`id = 0x61`, 4 ops, cost `470`): `ENC4_PK` followed by `b2Fn44` (`LOGUP_GROUP_FINISH`). -/
theorem cert_m2v2_b2Fn3_ENC4_LOGUP_FINISH :
    FnSpec m2v2B2FnOps_3 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 470 ∧ fnOut = fn ∧
      ∃ (t0 t1 t2 t3 g b1 b2 b3 ac tt3 n0 n1 n2 n3 d0 d1 d2 lam : EF3)
        (b51 tTail : ByteArray) (rest altRest : List ByteArray),
        t0.canonical ∧ t1.canonical ∧ t2.canonical ∧ t3.canonical ∧
        g.canonical ∧ b1.canonical ∧ b2.canonical ∧ b3.canonical ∧ ac.canonical ∧ M2V2TTblEntry b51 tt3 ∧
        n0.canonical ∧ n1.canonical ∧ n2.canonical ∧ n3.canonical ∧
        d0.canonical ∧ d1.canonical ∧ d2.canonical ∧ lam.canonical ∧
        rest[1]? = some (encodeScriptNum (pack17 lam)) ∧
        sin = encodeScriptNum (pack17 t3) :: encodeScriptNum (pack17 t2) ::
              encodeScriptNum (pack17 t1) :: encodeScriptNum (pack17 t0) ::
              encodeScriptNum (pack17 b3) :: encodeScriptNum (pack17 b2) ::
              encodeScriptNum (pack17 b1) :: encodeScriptNum (pack17 g) ::
              encodeScriptNum (pack17 ac) ::
              encodeScriptNum (pack17 d2) :: encodeScriptNum (pack17 d1) :: encodeScriptNum (pack17 d0) ::
              encodeScriptNum (pack17 n3) :: encodeScriptNum (pack17 n2) ::
              encodeScriptNum (pack17 n1) :: encodeScriptNum (pack17 n0) :: rest ∧
        alt = (b51 ++ tTail) :: altRest ∧
        let enc := EF3.add (EF3.add (EF3.add (EF3.add g t0) (EF3.mul b1 t1)) (EF3.mul b2 t2)) (EF3.mul b3 t3)
        let d3 := EF3.add tt3 (EF3.mul ac enc)
        let (pg, qg) := m2v2Combine4Frac [n0, n1, n2, n3] [d0, d1, d2, d3]
        sout = encodeScriptNum (pack17 (EF3.add pg (EF3.mul qg lam))) :: rest ∧
        altOut = tTail :: altRest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, t0, t1, t2, t3, g, b1, b2, b3, ac, tt3,
    n0, n1, n2, n3, d0, d1, d2, lam, b51, tTail, rest, altRest,
    ht0, ht1, ht2, ht3, hg, hb1, hb2, hb3, hac, htt3, hn0, hn1, hn2, hn3, hd0, hd1, hd2, hlam,
    hglam, rfl, rfl, rfl, rfl⟩
  have hlk41 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_69
  have hlk66 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_44
  have hEncC : (EF3.add (EF3.add (EF3.add (EF3.add g t0) (EF3.mul b1 t1)) (EF3.mul b2 t2)) (EF3.mul b3 t3)).canonical :=
    sc_ef3_add_canon _ _
  apply rt_cast_cost (show 1+((1+78)+(1+((1+388)+0))) = 470 by decide)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn69_ENC4_PK hact (by decide) rfl hlk41 decode_m2v2B2FnBody_69
    ⟨hcfg, htbl, rfl, rfl, rfl, g, b1, b2, b3, t0, t1, t2, t3, _, hg, hb1, hb2, hb3, ht0, ht1, ht2, ht3, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn44_LOGUP_GROUP_FINISH hact (by decide) rfl hlk66 decode_m2v2B2FnBody_44
    ⟨hcfg, htbl, rfl, rfl, ac, _, tt3, n0, n1, n2, n3, d0, d1, d2, lam, b51, tTail, rest, altRest,
     hac, hEncC, htt3, hn0, hn1, hn2, hn3, hd0, hd1, hd2, hlam, hglam, rfl, rfl, rfl, rfl⟩
  exact runsTo_refl _

/-- `blob2 fn17` (`id = 0x74`, 7 ops, cost `63`): `b2Fn53` (`POP_ALT_PICK5_70`), picks `rest[44]`, pushes `3`, picks `rest[39]`. -/
theorem cert_m2v2_b2Fn17_POP_PICK5_70_3_2E :
    FnSpec m2v2B2FnOps_17 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 63 ∧ fnOut = fn ∧
      ∃ (a b t0 : EF3) (b51 tTail v0 v1 v2 v3 v4 v5 v6 : ByteArray) (rest altRest : List ByteArray),
        a.canonical ∧ b.canonical ∧ M2V2TTblEntry b51 t0 ∧
        rest[111]? = some v0 ∧ rest[48]? = some v1 ∧ rest[47]? = some v2 ∧
        rest[46]? = some v3 ∧ rest[45]? = some v4 ∧ rest[44]? = some v5 ∧ rest[38]? = some v6 ∧
        sin = encodeScriptNum (pack17 b) :: encodeScriptNum (pack17 a) :: rest ∧
        alt = (b51 ++ tTail) :: altRest ∧
        sout = v6 :: encodeScriptNum 3 :: v5 :: v4 :: v3 :: v2 :: v1 :: v0 ::
               encodeScriptNum (pack17 (EF3.add t0 (EF3.mul a b))) :: rest ∧
        altOut = tTail :: altRest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, a, b, t0, b51, tTail, v0, v1, v2, v3, v4, v5, v6, rest, altRest,
    ha, hb, ht0, hg0, hg1, hg2, hg3, hg4, hg5, hg6, rfl, rfl, rfl, rfl⟩
  have hlk65 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_53
  apply rt_cast_cost (show 1+((1+56)+(1+(1+(1+(1+(1+0)))))) = 63 by decide)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn53_POP_ALT_PICK5_70 hact (by decide) rfl hlk65 decode_m2v2B2FnBody_53
    ⟨hcfg, htbl, rfl, rfl, a, b, t0, b51, tTail, v0, v1, v2, v3, v4, rest, altRest,
     ha, hb, ht0, hg0, hg1, hg2, hg3, hg4, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 50 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 50 (by decide)) (by simpa using hg5)
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 46 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 46 (by decide)) (by simpa using hg6)
  exact runsTo_refl _

/-- `blob2 fn20` (`id = 0x5d`, 6 ops, cost `162`): `SLICE24_PK17`, `ENC4_PK`, `b2Fn52`. -/
theorem cert_m2v2_b2Fn20_SLICE_ENC4_POP_71 :
    FnSpec m2v2B2FnOps_20 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 162 ∧ fnOut = fn ∧
      ∃ (blob : ByteArray) (off : Nat) (t0 t1 t2 g b1 b2 b3 ac tt0 : EF3)
        (b51 tTail v0 v1 v2 v3 v4 : ByteArray) (rest altRest : List ByteArray),
        off + 24 ≤ blob.size ∧ FitsNum (Int.ofNat off) ∧
        t0.canonical ∧ t1.canonical ∧ t2.canonical ∧
        g.canonical ∧ b1.canonical ∧ b2.canonical ∧ b3.canonical ∧ ac.canonical ∧ M2V2TTblEntry b51 tt0 ∧
        let t3 := decodeEF3_24 (blob.extract off (off + 24))
        t3.canonical ∧
        rest[112]? = some v0 ∧ rest[49]? = some v1 ∧ rest[48]? = some v2 ∧
        rest[47]? = some v3 ∧ rest[46]? = some v4 ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob ::
              encodeScriptNum (pack17 t2) :: encodeScriptNum (pack17 t1) :: encodeScriptNum (pack17 t0) ::
              encodeScriptNum (pack17 b3) :: encodeScriptNum (pack17 b2) :: encodeScriptNum (pack17 b1) ::
              encodeScriptNum (pack17 g) :: encodeScriptNum (pack17 ac) :: rest ∧
        alt = (b51 ++ tTail) :: altRest ∧
        let enc := EF3.add (EF3.add (EF3.add (EF3.add g t0) (EF3.mul b1 t1)) (EF3.mul b2 t2)) (EF3.mul b3 t3)
        sout = v4 :: v3 :: v2 :: v1 :: v0 :: encodeScriptNum (pack17 (EF3.add tt0 (EF3.mul ac enc))) :: rest ∧
        altOut = tTail :: altRest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, blob, off, t0, t1, t2, g, b1, b2, b3, ac, tt0, b51, tTail,
    v0, v1, v2, v3, v4, rest, altRest, hle, hoff, ht0, ht1, ht2, hg, hb1, hb2, hb3, hac, htt0, ht3,
    hg0, hg1, hg2, hg3, hg4, rfl, rfl, rfl, rfl⟩
  have hlk8 := m2v2B2_lk_fn54 htbl
  have hlk41 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_69
  have hlk78 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_52
  let t3 := decodeEF3_24 (blob.extract off (off + 24))
  have hEncC : (EF3.add (EF3.add (EF3.add (EF3.add g t0) (EF3.mul b1 t1)) (EF3.mul b2 t2)) (EF3.mul b3 t3)).canonical :=
    sc_ef3_add_canon _ _
  apply rt_cast_cost (show 1+((1+22)+(1+((1+78)+(1+((1+56)+0))))) = 162 by decide)
  apply rt_smallInt 8 hact (by decide) rfl
  rw [m2v2_enc_small 8 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by decide) rfl hlk8 decode_m2v2FnBody_54
    ⟨hcfg, rfl, rfl, rfl, blob, off, _, hle, hoff, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn69_ENC4_PK hact (by decide) rfl hlk41 decode_m2v2B2FnBody_69
    ⟨hcfg, htbl, rfl, rfl, rfl, g, b1, b2, b3, t0, t1, t2, t3, encodeScriptNum (pack17 ac) :: rest,
     hg, hb1, hb2, hb3, ht0, ht1, ht2, ht3, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn52_POP_ALT_PICK5_71 hact (by decide) rfl hlk78 decode_m2v2B2FnBody_52
    ⟨hcfg, htbl, rfl, rfl, ac, _, tt0, b51, tTail, v0, v1, v2, v3, v4, rest, altRest,
     hac, hEncC, htt0, hg0, hg1, hg2, hg3, hg4, rfl, rfl, rfl, rfl⟩
  exact runsTo_refl _

/-- `blob2 fn23` (`id = 0x73`, 9 ops, cost `165`): `SLICE24_PK17`, `ENC4_PK`, `b2Fn53`, pushes `1`, picks `rest[153]`. -/
theorem cert_m2v2_b2Fn23_SLICE_ENC4_POP_70_1_A0 :
    FnSpec m2v2B2FnOps_23 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 165 ∧ fnOut = fn ∧
      ∃ (blob : ByteArray) (off : Nat) (t0 t1 t2 g b1 b2 b3 ac tt0 : EF3)
        (b51 tTail v0 v1 v2 v3 v4 v5 : ByteArray) (rest altRest : List ByteArray),
        off + 24 ≤ blob.size ∧ FitsNum (Int.ofNat off) ∧
        t0.canonical ∧ t1.canonical ∧ t2.canonical ∧
        g.canonical ∧ b1.canonical ∧ b2.canonical ∧ b3.canonical ∧ ac.canonical ∧ M2V2TTblEntry b51 tt0 ∧
        let t3 := decodeEF3_24 (blob.extract off (off + 24))
        t3.canonical ∧
        rest[111]? = some v0 ∧ rest[48]? = some v1 ∧ rest[47]? = some v2 ∧
        rest[46]? = some v3 ∧ rest[45]? = some v4 ∧ rest[153]? = some v5 ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob ::
              encodeScriptNum (pack17 t2) :: encodeScriptNum (pack17 t1) :: encodeScriptNum (pack17 t0) ::
              encodeScriptNum (pack17 b3) :: encodeScriptNum (pack17 b2) :: encodeScriptNum (pack17 b1) ::
              encodeScriptNum (pack17 g) :: encodeScriptNum (pack17 ac) :: rest ∧
        alt = (b51 ++ tTail) :: altRest ∧
        let enc := EF3.add (EF3.add (EF3.add (EF3.add g t0) (EF3.mul b1 t1)) (EF3.mul b2 t2)) (EF3.mul b3 t3)
        sout = v5 :: encodeScriptNum 1 :: v4 :: v3 :: v2 :: v1 :: v0 ::
               encodeScriptNum (pack17 (EF3.add tt0 (EF3.mul ac enc))) :: rest ∧
        altOut = tTail :: altRest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, blob, off, t0, t1, t2, g, b1, b2, b3, ac, tt0, b51, tTail,
    v0, v1, v2, v3, v4, v5, rest, altRest, hle, hoff, ht0, ht1, ht2, hg, hb1, hb2, hb3, hac, htt0, ht3,
    hg0, hg1, hg2, hg3, hg4, hg5, rfl, rfl, rfl, rfl⟩
  have hlk8 := m2v2B2_lk_fn54 htbl
  have hlk41 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_69
  have hlk65 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_53
  let t3 := decodeEF3_24 (blob.extract off (off + 24))
  have hEncC : (EF3.add (EF3.add (EF3.add (EF3.add g t0) (EF3.mul b1 t1)) (EF3.mul b2 t2)) (EF3.mul b3 t3)).canonical :=
    sc_ef3_add_canon _ _
  apply rt_cast_cost (show 1+((1+22)+(1+((1+78)+(1+((1+56)+(1+(1+(1+0)))))))) = 165 by decide)
  apply rt_smallInt 8 hact (by decide) rfl
  rw [m2v2_enc_small 8 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by decide) rfl hlk8 decode_m2v2FnBody_54
    ⟨hcfg, rfl, rfl, rfl, blob, off, _, hle, hoff, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn69_ENC4_PK hact (by decide) rfl hlk41 decode_m2v2B2FnBody_69
    ⟨hcfg, htbl, rfl, rfl, rfl, g, b1, b2, b3, t0, t1, t2, t3, encodeScriptNum (pack17 ac) :: rest,
     hg, hb1, hb2, hb3, ht0, ht1, ht2, ht3, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn53_POP_ALT_PICK5_70 hact (by decide) rfl hlk65 decode_m2v2B2FnBody_53
    ⟨hcfg, htbl, rfl, rfl, ac, _, tt0, b51, tTail, v0, v1, v2, v3, v4, rest, altRest,
     hac, hEncC, htt0, hg0, hg1, hg2, hg3, hg4, rfl, rfl, rfl, rfl⟩
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8_hi 160 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 160 (by decide)) (by simpa using hg5)
  exact runsTo_refl _

/-- `blob2 fn29` (`id = 0x72`, 10 ops, cost `162`): picks `t4` at `k`, `ENC5_PK`, `b2Fn52`,
    picks `rest[45]`, pushes `3`, picks `rest[39]`. -/
theorem cert_m2v2_b2Fn29_PICK_ENC5_POP_71_3_2F :
    FnSpec m2v2B2FnOps_29 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 162 ∧ fnOut = fn ∧
      ∃ (k : Nat) (t0 t1 t2 t3 t4 g b1 b2 b3 b4 ac tt0 : EF3)
        (b51 tTail v0 v1 v2 v3 v4 v5 v6 : ByteArray) (rest altRest : List ByteArray),
        FitsNum (Int.ofNat k) ∧
        t0.canonical ∧ t1.canonical ∧ t2.canonical ∧ t3.canonical ∧ t4.canonical ∧
        g.canonical ∧ b1.canonical ∧ b2.canonical ∧ b3.canonical ∧ b4.canonical ∧ ac.canonical ∧ M2V2TTblEntry b51 tt0 ∧
        (encodeScriptNum (pack17 t3) :: encodeScriptNum (pack17 t2) ::
         encodeScriptNum (pack17 t1) :: encodeScriptNum (pack17 t0) ::
         encodeScriptNum (pack17 b4) :: encodeScriptNum (pack17 b3) ::
         encodeScriptNum (pack17 b2) :: encodeScriptNum (pack17 b1) ::
         encodeScriptNum (pack17 g) :: encodeScriptNum (pack17 ac) :: rest)[k]? =
          some (encodeScriptNum (pack17 t4)) ∧
        rest[112]? = some v0 ∧ rest[49]? = some v1 ∧ rest[48]? = some v2 ∧
        rest[47]? = some v3 ∧ rest[46]? = some v4 ∧ rest[45]? = some v5 ∧ rest[39]? = some v6 ∧
        sin = encodeScriptNum (Int.ofNat k) ::
              encodeScriptNum (pack17 t3) :: encodeScriptNum (pack17 t2) ::
              encodeScriptNum (pack17 t1) :: encodeScriptNum (pack17 t0) ::
              encodeScriptNum (pack17 b4) :: encodeScriptNum (pack17 b3) ::
              encodeScriptNum (pack17 b2) :: encodeScriptNum (pack17 b1) ::
              encodeScriptNum (pack17 g) :: encodeScriptNum (pack17 ac) :: rest ∧
        alt = (b51 ++ tTail) :: altRest ∧
        let enc := EF3.add (EF3.add (EF3.add (EF3.add (EF3.add g t0) (EF3.mul b1 t1)) (EF3.mul b2 t2))
                     (EF3.mul b3 t3)) (EF3.mul b4 t4)
        sout = v6 :: encodeScriptNum 3 :: v5 :: v4 :: v3 :: v2 :: v1 :: v0 ::
               encodeScriptNum (pack17 (EF3.add tt0 (EF3.mul ac enc))) :: rest ∧
        altOut = tTail :: altRest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, k, t0, t1, t2, t3, t4, g, b1, b2, b3, b4, ac, tt0, b51, tTail,
    v0, v1, v2, v3, v4, v5, v6, rest, altRest, hfk, ht0, ht1, ht2, ht3, ht4, hg, hb1, hb2, hb3, hb4,
    hac, htt0, hgk, hg0, hg1, hg2, hg3, hg4, hg5, hg6, rfl, rfl, rfl, rfl⟩
  have hlk53 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_70
  have hlk78 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_52
  have hEncC : (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add g t0) (EF3.mul b1 t1)) (EF3.mul b2 t2))
                 (EF3.mul b3 t3)) (EF3.mul b4 t4)).canonical := sc_ef3_add_canon _ _
  apply rt_cast_cost (show 1+(1+((1+96)+(1+((1+56)+(1+(1+(1+(1+(1+0))))))))) = 162 by decide)
  apply rt_pick hcfg hact (by decide) rfl hfk hgk
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn70_ENC5_PK hact (by decide) rfl hlk53 decode_m2v2B2FnBody_70
    ⟨hcfg, htbl, rfl, rfl, rfl, g, b1, b2, b3, b4, t0, t1, t2, t3, t4, encodeScriptNum (pack17 ac) :: rest,
     hg, hb1, hb2, hb3, hb4, ht0, ht1, ht2, ht3, ht4, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn52_POP_ALT_PICK5_71 hact (by decide) rfl hlk78 decode_m2v2B2FnBody_52
    ⟨hcfg, htbl, rfl, rfl, ac, _, tt0, b51, tTail, v0, v1, v2, v3, v4, rest, altRest,
     hac, hEncC, htt0, hg0, hg1, hg2, hg3, hg4, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 51 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by simpa using hg5)
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 47 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 47 (by decide)) (by simpa using hg6)
  exact runsTo_refl _

/-- `blob2 fn11` (`id = 0x77`, 5 ops, cost `165`): `b2Fn56` (`SLICE_ENC4_POP_PICK5`), pushes `1`, picks `rest[152]`. -/
theorem cert_m2v2_b2Fn11_SLICE_ENC4_POP_1_9F :
    FnSpec m2v2B2FnOps_11 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 165 ∧ fnOut = fn ∧
      ∃ (blob : ByteArray) (off : Nat) (t0 t1 t2 g b1 b2 b3 ac tt0 : EF3)
        (b51 tTail v0 v1 v2 v3 v4 v5 : ByteArray) (rest altRest : List ByteArray),
        off + 24 ≤ blob.size ∧ FitsNum (Int.ofNat off) ∧
        t0.canonical ∧ t1.canonical ∧ t2.canonical ∧
        g.canonical ∧ b1.canonical ∧ b2.canonical ∧ b3.canonical ∧ ac.canonical ∧ M2V2TTblEntry b51 tt0 ∧
        let t3 := decodeEF3_24 (blob.extract off (off + 24))
        t3.canonical ∧
        rest[110]? = some v0 ∧ rest[47]? = some v1 ∧ rest[46]? = some v2 ∧
        rest[45]? = some v3 ∧ rest[44]? = some v4 ∧ rest[152]? = some v5 ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob ::
              encodeScriptNum (pack17 t2) :: encodeScriptNum (pack17 t1) :: encodeScriptNum (pack17 t0) ::
              encodeScriptNum (pack17 b3) :: encodeScriptNum (pack17 b2) :: encodeScriptNum (pack17 b1) ::
              encodeScriptNum (pack17 g) :: encodeScriptNum (pack17 ac) :: rest ∧
        alt = (b51 ++ tTail) :: altRest ∧
        let enc := EF3.add (EF3.add (EF3.add (EF3.add g t0) (EF3.mul b1 t1)) (EF3.mul b2 t2)) (EF3.mul b3 t3)
        sout = v5 :: encodeScriptNum 1 :: v4 :: v3 :: v2 :: v1 :: v0 ::
               encodeScriptNum (pack17 (EF3.add tt0 (EF3.mul ac enc))) :: rest ∧
        altOut = tTail :: altRest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, blob, off, t0, t1, t2, g, b1, b2, b3, ac, tt0, b51, tTail,
    v0, v1, v2, v3, v4, v5, rest, altRest, hle, hoff, ht0, ht1, ht2, hg, hb1, hb2, hb3, hac, htt0, ht3,
    hg0, hg1, hg2, hg3, hg4, hg5, rfl, rfl, rfl, rfl⟩
  have hlk54 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_56
  apply rt_cast_cost (show 1+((1+160)+(1+(1+(1+0)))) = 165 by decide)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn56_SLICE_ENC4_POP_PICK5 hact (by decide) rfl hlk54 decode_m2v2B2FnBody_56
    ⟨hcfg, htbl, rfl, rfl, blob, off, t0, t1, t2, g, b1, b2, b3, ac, tt0, b51, tTail,
     v0, v1, v2, v3, v4, rest, altRest, hle, hoff, ht0, ht1, ht2, hg, hb1, hb2, hb3, hac, htt0, ht3,
     hg0, hg1, hg2, hg3, hg4, rfl, rfl, rfl, rfl⟩
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8_hi 159 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 159 (by decide)) (by simpa using hg5)
  exact runsTo_refl _

/-- `blob2 fn57` (`id = 0x49`, 16 ops, cost `84`): `b2Fn39` (`SLICE_SUB_MUL`) then picks
    `rest[109]`, `rest[46..43]`, `rest[19]`, `rest[151]`. -/
theorem cert_m2v2_b2Fn57_SLICE_SUB_MUL_PICK7 :
    FnSpec m2v2B2FnOps_57 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 84 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (Mc : Nat) (blob : ByteArray) (off : Nat) (a : EF3) (wc : Int)
        (v0 v1 v2 v3 v4 v5 v6 : ByteArray) (rest : List ByteArray),
        off + 24 ≤ blob.size ∧ FitsNum (Int.ofNat off) ∧
        Mc + (16 * PNat ^ 2 + 1) ≤ 128 * 256 ^ 16 ∧
        a.canonical ∧ PackedBound Mc wc ∧
        let e := decodeEF3_24 (blob.extract off (off + 24))
        e.canonical ∧
        rest[109]? = some v0 ∧ rest[46]? = some v1 ∧ rest[45]? = some v2 ∧
        rest[44]? = some v3 ∧ rest[43]? = some v4 ∧ rest[19]? = some v5 ∧ rest[151]? = some v6 ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: encodeScriptNum (pack17 a) :: encodeScriptNum wc :: rest ∧
        sout = v6 :: v5 :: v4 :: v3 :: v2 :: v1 :: v0 ::
               encodeScriptNum (pack17 (EF3.sub (unpack17 wc) (EF3.mul a e))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, Mc, blob, off, a, wc, v0, v1, v2, v3, v4, v5, v6, rest,
    hle, hoff, hMc, ha, hwc, he, hg0, hg1, hg2, hg3, hg4, hg5, hg6, rfl, rfl⟩
  have hlk0a := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_39
  apply rt_cast_cost (show 1+((1+68)+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))) = 84 by decide)
  apply rt_smallInt 10 hact (by decide) rfl
  rw [m2v2_enc_small 10 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b2Fn39_SLICE_SUB_MUL hact (by decide) rfl hlk0a decode_m2v2B2FnBody_39
    ⟨hcfg, htbl, rfl, rfl, rfl, Mc, blob, off, a, wc, rest, hle, hoff, hMc, ha, hwc, he, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 110 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 110 (by decide)) (by simpa using hg0)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 48 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 48 (by decide)) (by simpa using hg1)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 48 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 48 (by decide)) (by simpa using hg2)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 48 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 48 (by decide)) (by simpa using hg3)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 48 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 48 (by decide)) (by simpa using hg4)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8 25 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 25 (by decide)) (by simpa using hg5)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [b2_enc_u8_hi 158 (by decide) (by decide)]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 158 (by decide)) (by simpa using hg6)
  exact runsTo_refl _

end CashVM.WhirM2Blake3V2Cert
