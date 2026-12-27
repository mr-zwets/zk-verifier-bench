import CashVM.MiniVmV3CertBisim

/-!
# CashVM.MiniVmV3CertHelpers

Certifies **11 v3-specific helper `OP_DEFINE` functions** of shipped `minivm-v3/code/blob1.hex`,
advancing separate-spec certification from `69 / 90` to **`80 / 90`** with **ZERO `sorry`**,
**ZERO `native_decide`**, and **ZERO custom axioms**:
- `fn0`  (`id=0x34`, `READ_HEAD_EVAL_SLICE`, 8 ops): extracts `in0[4152..7224]` (3072 B final poly)
- `fn14` (`id=0x3f`, `READ_IN1_AUX48`, 15 ops): extracts `in1[8971..9019]` split into `(aux24_hi, aux24_lo)`
- `fn17` (`id=0x41`, `READ_HEAD_SHARED`, 20 ops): extracts & length-checks `OP_PUSHDATA2` `SHARED` at `in0[7568..]`
- `fn26` (`id=0x17`, `HORNER_STEP`, 9 ops): picks coeff `c`, computes `CANON17(acc + c * u15) * u16`
- `fn28` (`id=0x20`, `MK_POW_ENTRY_V3`, 11 ops): appends `pad9(cur)` to table & multiplies `cur` by `step` mod `P`
- `fn31` (`id=0x21`, `MUL_MOD_P_3X`, 15 ops): generates 3 consecutive powers `x*u, x*u^2, x*u^3` mod `P`
- `fn44` (`id=0x4b`, `MK_POW`, 38 ops): builds `n` 16-entry power tables `mkPowTablesSpec n step`
- `fn67` (`id=0x13`, `PK24_TO_17`, 17 ops): converts 24-byte `EF3` directly into `pack17 (decodeEF3_24 bs)`
- `fn69` (`id=0x05`, `SLICE24_PK17`, 7 ops): slices `blob[off..off+24]` and packs into `pack17`
- `fn71` (`id=0x1a`, `EQ_STEP_PK`, 13 ops): packed-17B `eq(a, b)` factor `2*(ab + P_PK) + 1 - a - b`
- `fn72` (`id=0x14`, `EQ_PART_PK`, 13 ops): packed-17B `colWStep` `(acc, g, z) ↦ (acc * (1 - z + g*z), g)`
-/

namespace CashVM.MiniVmV3Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec CashVM.MiniVmV2Cert
open CashVM.MiniVmV3Bytes CashVM.MiniVmV3Decode

/-! ## Section 0: Small Encoding & Packed-Arithmetic Helpers -/

theorem mv3_enc_4152 : ByteArray.mk #[0x38, 0x10] = encodeScriptNum (Int.ofNat 4152) :=
  (encodeScriptNum_of_pos_bytes 4152 [0x38, 0x10] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem mv3_enc_3072 : ByteArray.mk #[0x00, 0x0c] = encodeScriptNum (Int.ofNat 3072) :=
  (encodeScriptNum_of_pos_bytes 3072 [0x00, 0x0c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem mv3_enc_8970 : ByteArray.mk #[0x0a, 0x23] = encodeScriptNum (Int.ofNat 8970) :=
  (encodeScriptNum_of_pos_bytes 8970 [0x0a, 0x23] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem mv3_enc_48 : ByteArray.mk #[0x30] = encodeScriptNum (Int.ofNat 48) :=
  (encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem mv3_enc_7568 : ByteArray.mk #[0x90, 0x1d] = encodeScriptNum (Int.ofNat 7568) :=
  (encodeScriptNum_of_pos_bytes 7568 [0x90, 0x1d] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem mv3_fitsNum_packedBound {M : Nat} {w : Int} (hM : M < 128 * 256 ^ 16) (hw : PackedBound M w) :
    FitsNum w := by
  rcases hw with ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  have hB : (256 ^ 17 : Nat) > 0 := Nat.pow_pos (by decide)
  have hlt : x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2) < 256 ^ 51 := by
    have hlt1 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
    have hx0 : x0 < 256 ^ 17 := Nat.lt_trans h0 (Nat.lt_trans hM hlt1)
    have hx1 : x1 < 256 ^ 17 := Nat.lt_trans h1 (Nat.lt_trans hM hlt1)
    have hx2 : x2 < 256 ^ 17 := Nat.lt_trans h2 (Nat.lt_trans hM hlt1)
    have hpow : 256 ^ 51 = 256 ^ 17 * (256 ^ 17 * 256 ^ 17) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
    rw [hpow]
    have h1' : x1 + 256 ^ 17 * x2 + 1 ≤ 256 ^ 17 * 256 ^ 17 := by
      have : 256 ^ 17 * (x2 + 1) ≤ 256 ^ 17 * 256 ^ 17 := Nat.mul_le_mul_left _ hx2
      rw [Nat.mul_succ] at this; omega
    have h2' : 256 ^ 17 * (x1 + 256 ^ 17 * x2 + 1) ≤ 256 ^ 17 * (256 ^ 17 * 256 ^ 17) :=
      Nat.mul_le_mul_left _ h1'
    rw [Nat.mul_succ] at h2'; omega
  exact fitsNum_of_natAbs_lt _ 51 (by decide) hlt

theorem mv3_packedBound_scale {M : Nat} {w s : Int} (hw : PackedBound M w) (hs : FpCanon s) :
    PackedBound (M * PNat) (w * s) := by
  rcases hw with ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  have hsLt : s.toNat < PNat := fpCanon_toNat_lt hs
  have hmul : ∀ x : Nat, x < M → x * s.toNat < M * PNat := fun x hx => by
    have h1' : x * s.toNat ≤ x * PNat := Nat.mul_le_mul_left x (Nat.le_of_lt hsLt)
    have h2' : (x + 1) * PNat ≤ M * PNat := Nat.mul_le_mul_right PNat hx
    have h3' : x * PNat + PNat ≤ M * PNat := by rw [Nat.succ_mul] at h2'; exact h2'
    have hPpos : 0 < PNat := by decide
    omega
  refine ⟨x0 * s.toNat, x1 * s.toNat, x2 * s.toNat, hmul x0 h0, hmul x1 h1, hmul x2 h2, ?_⟩
  generalize hsn : s.toNat = sn at hsLt hmul ⊢
  have hsEq : s = Int.ofNat sn := by rw [← hsn]; exact (ofNat_toNat_eq hs.1).symm
  rw [hsEq]
  change Int.ofNat ((x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) * sn) = _
  apply congrArg Int.ofNat
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm]

theorem mv3_unpack17_scale {M : Nat} {w s : Int} (hM : M * PNat < 256 ^ 17)
    (hw : PackedBound M w) (hs : FpCanon s) :
    unpack17 (w * s) = EF3.scale (unpack17 w) s := by
  rcases hw with ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  have hMlt : M < 256 ^ 17 := by
    have hP : 1 ≤ PNat := by decide
    have : M * 1 ≤ M * PNat := Nat.mul_le_mul_left M hP
    omega
  have hu1 := unpack17_of_packed (Nat.lt_trans h0 hMlt) (Nat.lt_trans h1 hMlt) (Nat.lt_trans h2 hMlt)
  have hsLt : s.toNat < PNat := fpCanon_toNat_lt hs
  have hmul : ∀ x : Nat, x < M → x * s.toNat < 256 ^ 17 := fun x hx => by
    have h1' : x * s.toNat ≤ x * PNat := Nat.mul_le_mul_left x (Nat.le_of_lt hsLt)
    have h2' : x * PNat ≤ M * PNat := Nat.mul_le_mul_right PNat (Nat.le_of_lt hx)
    omega
  generalize hsn : s.toNat = sn at hsLt hmul ⊢
  have hsEq : s = Int.ofNat sn := by rw [← hsn]; exact (ofNat_toNat_eq hs.1).symm
  have hEq : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) * s =
      Int.ofNat (x0 * sn + 256 ^ 17 * (x1 * sn + 256 ^ 17 * (x2 * sn))) := by
    rw [hsEq]
    change Int.ofNat ((x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) * sn) = _
    apply congrArg Int.ofNat
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm]
  rw [hEq, unpack17_of_packed (hmul x0 h0) (hmul x1 h1) (hmul x2 h2), hu1]
  unfold EF3.scale fMul
  simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> (rw [hsEq]; change (Int.ofNat _ * Int.ofNat _) % P = _; symm; rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod])

theorem mv3_unpack17_add {M1 M2 : Nat} {u v : Int} (hM : M1 + M2 < 256 ^ 17)
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) :
    unpack17 (u + v) = EF3.add (unpack17 u) (unpack17 v) := by
  rcases hu with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  rcases hv with ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  have h1 := unpack17_of_packed (by omega : a0 < 256 ^ 17) (by omega : a1 < 256 ^ 17) (by omega : a2 < 256 ^ 17)
  have h2 := unpack17_of_packed (by omega : b0 < 256 ^ 17) (by omega : b1 < 256 ^ 17) (by omega : b2 < 256 ^ 17)
  have hEq : Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) + Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) =
      Int.ofNat ((a0 + b0) + 256 ^ 17 * ((a1 + b1) + 256 ^ 17 * (a2 + b2))) := by
    change Int.ofNat _ = _; apply congrArg Int.ofNat; simp only [Nat.mul_add]; omega
  rw [hEq, unpack17_of_packed (by omega) (by omega) (by omega), h1, h2]
  unfold EF3.add fAdd; simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> (change (Int.ofNat _ + Int.ofNat _) % P = _; rw [Int.add_emod])

/-! ## Section 1: Input Introspection Helpers (`fn0`, `fn14`, `fn17`) -/

/-- **Certified `mv3FnBody_0` (`READ_HEAD_EVAL_SLICE`, 8 ops):** extracts `in0[4152..7224]`. -/
theorem cert_mv3_fn0_READ_HEAD_EVAL_SLICE :
    FnSpec mv3FnOps_0 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 8 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (inp0 : TxInput),
        tx.inputs[0]? = some inp0 ∧
        inp0.unlockingBytecode.size ≤ 10000 ∧
        7224 ≤ inp0.unlockingBytecode.size ∧
        sout = inp0.unlockingBytecode.extract 4152 7224 :: sin) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, inp0, hin0, hle, hge, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsout
  have hremSz : (inp0.unlockingBytecode.extract 4152 inp0.unlockingBytecode.size).size =
      inp0.unlockingBytecode.size - 4152 := by
    rw [ba_size_extract inp0.unlockingBytecode 4152 inp0.unlockingBytecode.size (by omega)]; omega
  have hex : (inp0.unlockingBytecode.extract 4152 inp0.unlockingBytecode.size).extract 0 3072 =
      inp0.unlockingBytecode.extract 4152 7224 := by
    simpa [show 4152 + 0 = 4152 by rfl, show 4152 + 3072 = 7224 by rfl] using
      ba_extract_extract inp0.unlockingBytecode 4152 inp0.unlockingBytecode.size 0 3072 (by omega) (by omega)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_inputBytecode hcfg hact (by decide) rfl (fitsNum_small 0 (by decide)) hin0 hle
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_enc_4152]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 4152 (by decide)) (by omega)
  apply rt_nip hact (by decide) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_enc_3072]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 3072 (by decide)) (by rw [hremSz]; omega)
  apply rt_drop hact (by decide) rfl
  rw [hex]
  exact runsTo_refl _

/-- **Certified `mv3FnBody_14` (`READ_IN1_AUX48`, 15 ops):** reads & splits `in1[8971..9019]`. -/
theorem cert_mv3_fn14_READ_IN1_AUX48 :
    FnSpec mv3FnOps_14 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 15 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (inp1 : TxInput) (aux48 : ByteArray),
        tx.inputs[1]? = some inp1 ∧
        inp1.unlockingBytecode.size ≤ 10000 ∧
        9019 ≤ inp1.unlockingBytecode.size ∧
        inp1.unlockingBytecode.extract 8970 8971 = ByteArray.mk #[0x30] ∧
        inp1.unlockingBytecode.extract 8971 9019 = aux48 ∧
        sout = aux48.extract 24 48 :: aux48.extract 0 24 :: sin) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, inp1, aux48, hin1, hle, hge, htag, haux, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsout
  have hrem1Sz : (inp1.unlockingBytecode.extract 8970 inp1.unlockingBytecode.size).size =
      inp1.unlockingBytecode.size - 8970 := by
    rw [ba_size_extract _ 8970 _ (by omega)]; omega
  have htag' : (inp1.unlockingBytecode.extract 8970 inp1.unlockingBytecode.size).extract 0 1 =
      ByteArray.mk #[0x30] := by
    rw [ba_extract_extract _ 8970 _ 0 1 (by omega) (by omega)]; exact htag
  have hrem2Eq : (inp1.unlockingBytecode.extract 8970 inp1.unlockingBytecode.size).extract 1
      (inp1.unlockingBytecode.extract 8970 inp1.unlockingBytecode.size).size =
      inp1.unlockingBytecode.extract 8971 inp1.unlockingBytecode.size := by
    rw [hrem1Sz]
    have h := ba_extract_extract inp1.unlockingBytecode 8970 inp1.unlockingBytecode.size 1
      (inp1.unlockingBytecode.size - 8971) (by omega) (by omega)
    simpa [show 8970 + 1 = 8971 by rfl, show 1 + (inp1.unlockingBytecode.size - 8971) = inp1.unlockingBytecode.size - 8970 by omega,
           show 8971 + (inp1.unlockingBytecode.size - 8971) = inp1.unlockingBytecode.size by omega] using h
  have hrem2Sz : (inp1.unlockingBytecode.extract 8971 inp1.unlockingBytecode.size).size =
      inp1.unlockingBytecode.size - 8971 := by
    rw [ba_size_extract _ 8971 _ (by omega)]; omega
  have haux' : (inp1.unlockingBytecode.extract 8971 inp1.unlockingBytecode.size).extract 0 48 = aux48 := by
    simpa [show 8971 + 0 = 8971 by rfl, show 8971 + 48 = 9019 by rfl] using
      (ba_extract_extract inp1.unlockingBytecode 8971 inp1.unlockingBytecode.size 0 48 (by omega) (by omega)).trans haux
  have hauxSz : aux48.size = 48 := by rw [← haux, ba_size_extract _ 8971 9019 (by decide)]; omega
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))) (by decide)
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_inputBytecode hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) hin1 hle
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_enc_8970]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 8970 (by decide)) (by omega)
  apply rt_nip hact (by decide) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) (by rw [hrem1Sz]; omega)
  rw [htag', hrem2Eq]
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_eqVerify hact (by decide) rfl rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_enc_48]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 48 (by decide)) (by rw [hrem2Sz]; omega)
  apply rt_drop hact (by decide) rfl
  rw [haux']
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_enc_24]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 24 (by decide)) (by rw [hauxSz]; decide)
  rw [hauxSz]
  exact runsTo_refl _

/-- **Certified `mv3FnBody_17` (`READ_HEAD_SHARED`, 20 ops):** reads & length-checks `SHARED` at `in0[7568..]`. -/
theorem cert_mv3_fn17_READ_HEAD_SHARED :
    FnSpec mv3FnOps_17 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 23 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (inp0 : TxInput) (len2 shared : ByteArray),
        tx.inputs[0]? = some inp0 ∧
        inp0.unlockingBytecode.size ≤ 10000 ∧
        7571 ≤ inp0.unlockingBytecode.size ∧
        inp0.unlockingBytecode.extract 7568 7569 = ByteArray.mk #[0x4d] ∧
        inp0.unlockingBytecode.extract 7569 7571 = len2 ∧
        inp0.unlockingBytecode.extract 7571 inp0.unlockingBytecode.size = shared ∧
        decodeNatLE len2.data.toList = shared.size ∧
        sout = shared :: shared :: sin) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, inp0, len2, shared, hin0, hle, hge, htag, hlen2, hsh, hszEq, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsout
  have hrem1Sz : (inp0.unlockingBytecode.extract 7568 inp0.unlockingBytecode.size).size =
      inp0.unlockingBytecode.size - 7568 := by
    rw [ba_size_extract _ 7568 _ (by omega)]; omega
  have htag' : (inp0.unlockingBytecode.extract 7568 inp0.unlockingBytecode.size).extract 0 1 =
      ByteArray.mk #[0x4d] := by
    rw [ba_extract_extract _ 7568 _ 0 1 (by omega) (by omega)]; exact htag
  have hrem2Eq : (inp0.unlockingBytecode.extract 7568 inp0.unlockingBytecode.size).extract 1
      (inp0.unlockingBytecode.extract 7568 inp0.unlockingBytecode.size).size =
      inp0.unlockingBytecode.extract 7569 inp0.unlockingBytecode.size := by
    rw [hrem1Sz]
    have h := ba_extract_extract inp0.unlockingBytecode 7568 inp0.unlockingBytecode.size 1
      (inp0.unlockingBytecode.size - 7569) (by omega) (by omega)
    simpa [show 7568 + 1 = 7569 by rfl, show 1 + (inp0.unlockingBytecode.size - 7569) = inp0.unlockingBytecode.size - 7568 by omega,
           show 7569 + (inp0.unlockingBytecode.size - 7569) = inp0.unlockingBytecode.size by omega] using h
  have hrem2Sz : (inp0.unlockingBytecode.extract 7569 inp0.unlockingBytecode.size).size =
      inp0.unlockingBytecode.size - 7569 := by
    rw [ba_size_extract _ 7569 _ (by omega)]; omega
  have hlen2' : (inp0.unlockingBytecode.extract 7569 inp0.unlockingBytecode.size).extract 0 2 = len2 := by
    rw [ba_extract_extract _ 7569 _ 0 2 (by omega) (by omega)]; exact hlen2
  have hlen2Sz : len2.size = 2 := by rw [← hlen2, ba_size_extract _ 7569 7571 (by decide)]; omega
  have hsh' : (inp0.unlockingBytecode.extract 7569 inp0.unlockingBytecode.size).extract 2
      (inp0.unlockingBytecode.extract 7569 inp0.unlockingBytecode.size).size = shared := by
    rw [hrem2Sz]
    have h := ba_extract_extract inp0.unlockingBytecode 7569 inp0.unlockingBytecode.size 2
      (inp0.unlockingBytecode.size - 7571) (by omega) (by omega)
    have h2 : (inp0.unlockingBytecode.extract 7569 inp0.unlockingBytecode.size).extract 2 (inp0.unlockingBytecode.size - 7569) =
        inp0.unlockingBytecode.extract 7571 inp0.unlockingBytecode.size := by
      simpa [show 7569 + 2 = 7571 by rfl, show 2 + (inp0.unlockingBytecode.size - 7571) = inp0.unlockingBytecode.size - 7569 by omega,
             show 7571 + (inp0.unlockingBytecode.size - 7571) = inp0.unlockingBytecode.size by omega] using h
    rw [h2]; exact hsh
  have hshSzLe : shared.size ≤ 10000 := by rw [← hsh, ba_size_extract _ 7571 _ (by omega)]; omega
  have hlk23 := mv3_lk_small htbl 16 0x10 mv3FnBody_23 (mv3_enc_small 16 (by decide) (by decide)) mv3FnLookup_23
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+3+(1+(1+(1+(1+(1+0)))))))))))))))))))) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_inputBytecode hcfg hact (by decide) rfl (fitsNum_small 0 (by decide)) hin0 hle
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_enc_7568]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 7568 (by decide)) (by omega)
  apply rt_nip hact (by decide) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) (by rw [hrem1Sz]; omega)
  rw [htag', hrem2Eq]
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_eqVerify hact (by decide) rfl rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) (by rw [hrem2Sz]; omega)
  rw [hlen2', hsh']
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 16 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn23_UNP_U64_RAW hact (by decide) rfl hlk23 decode_mv3FnBody_23
    ⟨hcfg, rfl, rfl, rfl, len2, shared :: sin, by omega, rfl, rfl⟩
  rw [hszEq]
  apply rt_over hact (by decide) rfl
  apply rt_size hact (by decide) rfl
  apply rt_nip hact (by decide) rfl
  apply rt_numEqVerify hcfg hact (by decide) rfl
    (fitsNum_small shared.size (by omega)) (fitsNum_small shared.size (by omega)) rfl
  apply rt_dup hact (by decide) rfl
  exact runsTo_refl _

/-! ## Section 2: Power-Table & Horner Helpers (`fn26`, `fn28`, `fn31`, `fn44`) -/

/-- **Certified `mv3FnBody_26` (`HORNER_STEP`, 9 ops):** picks `c` at depth `k`, accumulates
    `acc + c * u15`, canonicalizes via `CANON17`, and scales by `u16`. -/
theorem cert_mv3_fn26_HORNER_STEP :
    FnSpec mv3FnOps_26 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 32 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k M : Nat) (acc c u16 u15 : Int) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧
        PackedBound M acc ∧ PackedBound PNat c ∧
        FpCanon u16 ∧ FpCanon u15 ∧
        M + PNat * PNat < 128 * 256 ^ 16 ∧
        (encodeScriptNum acc :: encodeScriptNum u16 :: encodeScriptNum u15 :: rest)[k]? = some (encodeScriptNum c) ∧
        sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum acc ::
              encodeScriptNum u16 :: encodeScriptNum u15 :: rest ∧
        sout = encodeScriptNum (pack17 (unpack17 (acc + c * u15)) * u16) ::
               encodeScriptNum u16 :: encodeScriptNum u15 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, k, M, acc, c, u16, u15, rest, hkFit, hacc, hc, hu16, hu15, hMlt, hget, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hP2lt : PNat * PNat < 128 * 256 ^ 16 := by decide
  have hMlt1 : M < 128 * 256 ^ 16 := by omega
  have hPlt1 : PNat < 128 * 256 ^ 16 := by decide
  have hcu15 : PackedBound (PNat * PNat) (c * u15) := mv3_packedBound_scale hc hu15
  have hsum : PackedBound (M + PNat * PNat) (acc + c * u15) := mv2_packedBound_add hacc hcu15
  have hcan : (unpack17 (acc + c * u15)).canonical := by
    unfold unpack17 EF3.canonical
    exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have hpk : PackedBound PNat (pack17 (unpack17 (acc + c * u15))) := pack17_packedBound _ hcan
  have hres : PackedBound (PNat * PNat) (pack17 (unpack17 (acc + c * u15)) * u16) :=
    mv3_packedBound_scale hpk hu16
  rcases hsum with ⟨x0, x1, x2, hx0, hx1, hx2, hsumEq⟩
  have hlk54 := mv3FnLookup_of_hasTable htbl mv3FnLookup_54
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+23+(1+(1+0))))))))) (by decide)
  apply rt_pick hcfg hact (by decide) rfl hkFit hget
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (n := 3) rfl
  apply rt_mul hcfg hact (by decide) rfl
    (mv3_fitsNum_packedBound hPlt1 hc) (fitsNum_canon hu15) (mv3_fitsNum_packedBound hP2lt hcu15)
  apply rt_add hcfg hact (by decide) rfl
    (mv3_fitsNum_packedBound hMlt1 hacc) (mv3_fitsNum_packedBound hP2lt hcu15)
    (mv3_fitsNum_packedBound hMlt ⟨x0, x1, x2, hx0, hx1, hx2, hsumEq⟩)
  apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (by decide) rfl (by decide) (by decide)
  have huEq : unpack17 (acc + c * u15) = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
    rw [hsumEq]
    have h128 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
    exact unpack17_of_packed (by omega) (by omega) (by omega)
  apply rt_invoke cert_mv3_fn54_CANON17 hact (by decide) rfl hlk54 decode_mv3FnBody_54
    ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, encodeScriptNum u16 :: encodeScriptNum u15 :: rest,
     by omega, by omega, by omega, by rw [hsumEq], rfl⟩
  rw [← huEq]
  apply rt_over hact (by decide) rfl
  apply rt_mul hcfg hact (by decide) rfl
    (mv3_fitsNum_packedBound hPlt1 hpk) (fitsNum_canon hu16) (mv3_fitsNum_packedBound hP2lt hres)
  exact runsTo_refl _

/-- **Certified `mv3FnBody_28` (`MK_POW_ENTRY_V3`, 11 ops):** appends 9-byte `cur` to `tbl`
    and steps `cur ↦ (cur * step) % P`. -/
theorem cert_mv3_fn28_MK_POW_ENTRY :
    FnSpec mv3FnOps_28 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 14 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (val step : Int) (tbl : ByteArray) (rest : List ByteArray),
        FpCanon val ∧ FpCanon step ∧ tbl.size + 9 ≤ 10000 ∧
        sin = encodeScriptNum val :: tbl :: encodeScriptNum step :: rest ∧
        sout = encodeScriptNum (mkPowStep val step tbl).1 ::
               (mkPowStep val step tbl).2 :: encodeScriptNum step :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, val, step, tbl, rest, hval, hstep, hsz, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hpad : padScriptNum (encodeScriptNum val) 9 = some (ByteArray.mk (encodeNatFixed 9 val.toNat).toArray) := by
    have hlt : val.toNat < 128 * 256 ^ 8 := by
      have h1 := fpCanon_toNat_lt hval
      have h2 : PNat < 128 * 256 ^ 8 := by decide
      exact Nat.lt_trans h1 h2
    have h := padScriptNum_ofNat_lt_fixed 8 val.toNat hlt
    rw [ofNat_toNat_eq hval.1] at h; exact h
  have hcatSz : (tbl ++ ByteArray.mk (encodeNatFixed 9 val.toNat).toArray).data.size ≤ 10000 := by
    have hlen9 : (ByteArray.mk (encodeNatFixed 9 val.toNat).toArray).data.size = 9 := by
      change (encodeNatFixed 9 val.toNat).toArray.size = 9
      rw [List.size_toArray]; exact encodeNatFixed_length 9 val.toNat
    rw [ba_data_append, Array.size_append, hlen9]
    change tbl.size + 9 ≤ 10000; omega
  have hlk34 := mv3FnLookup_of_hasTable htbl mv3FnLookup_34
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+3+0))))))))))) (by decide)
  apply rt_dup hact (by decide) rfl
  apply rt_smallInt 9 hact (by decide) rfl
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 9 (by decide)) (by decide) (fitsNum_canon hval) hpad
  apply rt_rot hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_cat hcfg hact (by decide) rfl hcatSz
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) (n := 2) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn34_MUL_MOD_P hact (by decide) rfl hlk34 decode_mv3FnBody_34
    ⟨hcfg, rfl, rfl, rfl, val, step,
     (tbl ++ ByteArray.mk (encodeNatFixed 9 val.toNat).toArray) :: encodeScriptNum step :: rest,
     hval.1, hval.2, hstep.1, hstep.2, rfl, rfl⟩
  exact runsTo_refl _

/-- **Certified `mv3FnBody_31` (`MUL_MOD_P_3X`, 15 ops):** computes 3 consecutive powers mod `P`. -/
theorem cert_mv3_fn31_MUL_MOD_P_3X :
    FnSpec mv3FnOps_31 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 24 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x y : Int) (rest : List ByteArray),
        FpCanon x ∧ FpCanon y ∧
        let x1 := (x * y) % P
        let x2 := (x1 * y) % P
        let x3 := (x2 * y) % P
        sin = encodeScriptNum y :: encodeScriptNum x :: rest ∧
        sout = encodeScriptNum y :: encodeScriptNum x3 :: encodeScriptNum x2 ::
               encodeScriptNum x1 :: encodeScriptNum x :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, x, y, rest, hx, hy, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let x1 := (x * y) % P
  let x2 := (x1 * y) % P
  have hx1 : FpCanon x1 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hx2 : FpCanon x2 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hlk34 := mv3FnLookup_of_hasTable htbl mv3FnLookup_34
  apply rt_cast_cost (c1 := 1+(1+(1+(1+3+(1+(1+(1+(1+(1+3+(1+(1+(1+(1+(1+3+(1+0))))))))))))))) (by decide)
  apply rt_over hact (by decide) rfl
  apply rt_over hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn34_MUL_MOD_P hact (by decide) rfl hlk34 decode_mv3FnBody_34
    ⟨hcfg, rfl, rfl, rfl, x, y, encodeScriptNum y :: encodeScriptNum x :: rest,
     hx.1, hx.2, hy.1, hy.2, rfl, rfl⟩
  apply rt_swap hact (by decide) rfl
  apply rt_over hact (by decide) rfl
  apply rt_over hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn34_MUL_MOD_P hact (by decide) rfl hlk34 decode_mv3FnBody_34
    ⟨hcfg, rfl, rfl, rfl, x1, y, encodeScriptNum y :: encodeScriptNum x1 :: encodeScriptNum x :: rest,
     hx1.1, hx1.2, hy.1, hy.2, rfl, rfl⟩
  apply rt_swap hact (by decide) rfl
  apply rt_over hact (by decide) rfl
  apply rt_over hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn34_MUL_MOD_P hact (by decide) rfl hlk34 decode_mv3FnBody_34
    ⟨hcfg, rfl, rfl, rfl, x2, y,
     encodeScriptNum y :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x :: rest,
     hx2.1, hx2.2, hy.1, hy.2, rfl, rfl⟩
  apply rt_swap hact (by decide) rfl
  exact runsTo_refl _

private theorem mv3_fpCanon_mul_mod (a b : Int) : FpCanon ((a * b) % P) :=
  ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩

private theorem mv3_ofNat_succ_sub_one (m : Nat) : Int.ofNat (m + 1) - 1 = Int.ofNat m := by
  simp only [Int.ofNat_eq_coe]; omega

private theorem mv3_encodeNotInt_nat (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum 1 = ByteArray.mk #[1]
    exact encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by simp [BEq.beq]; omega
    have h2 : (m + 1 == 0) = false := by simp [BEq.beq]
    rw [h1, h2]; rfl

private theorem mv3_padScriptNum_one_9 :
    padScriptNum (encodeScriptNum 1) 9 = some (ByteArray.mk (encodeNatFixed 9 1).toArray) := by
  have h := padScriptNum_ofNat_lt_fixed 8 1 (by decide)
  exact h

private theorem mv3_mkPowIter_add (m n : Nat) (val step : Int) (tbl : ByteArray) :
    mkPowIter (m + n) val step tbl =
      let (v1, t1) := mkPowIter m val step tbl
      mkPowIter n v1 step t1 := by
  induction m generalizing val tbl with
  | zero => simp [mkPowIter]
  | succ k ih => simp only [Nat.succ_add, mkPowIter]; exact ih _ _

private theorem mv3_mkPowIter_props (m : Nat) (val step : Int) (tbl : ByteArray) (hval : FpCanon val) :
    FpCanon (mkPowIter m val step tbl).1 ∧ (mkPowIter m val step tbl).2.size = tbl.size + 9 * m := by
  induction m generalizing val tbl with
  | zero => exact ⟨hval, by simp [mkPowIter]⟩
  | succ k ih =>
    simp only [mkPowIter, mkPowStep]
    have hv' : FpCanon ((val * step) % P) := mv3_fpCanon_mul_mod val step
    have hrec := ih ((val * step) % P) (tbl ++ ByteArray.mk (encodeNatFixed 9 val.toNat).toArray) hv'
    refine ⟨hrec.1, ?_⟩
    rw [hrec.2, mv2_ba_size_append]
    have hent : (ByteArray.mk (encodeNatFixed 9 val.toNat).toArray).size = 9 := by
      change (encodeNatFixed 9 val.toNat).toArray.size = 9
      rw [List.size_toArray]; exact encodeNatFixed_length 9 val.toNat
    rw [hent]; omega

/-- **Certified `mv3FnBody_44` (`MK_POW`, 38 ops):** builds `n` 16-entry power tables
    matching `mkPowTablesSpec n step` at exact cost `5 + 275 * n`. -/
theorem cert_mv3_fn44_MK_POW :
    FnSpec mv3FnOps_44 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (step : Int) (rest : List ByteArray),
        1 ≤ n ∧ n ≤ 64 ∧ FpCanon step ∧
        cost = 5 + 275 * n ∧
        sin = encodeScriptNum (Int.ofNat n) :: encodeScriptNum step :: rest ∧
        sout = mkPowTablesSpec n step ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, n, step, rest, hn1, hn64, hstep, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hlk28 := mv3FnLookup_of_hasTable htbl mv3FnLookup_28
  have hact1 : executionIsActive (.loop 1 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hact2 : executionIsActive (.loop 8 false :: .loop 1 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hInner : ∀ (k : Nat) (val s : Int) (tbl : ByteArray) (rStack rAlt : List ByteArray),
      1 ≤ k → k ≤ 3 → FpCanon val → FpCanon s → tbl.size + 45 * k ≤ 10000 →
      RunsTo (86 * k)
        { ops := mv3FnOps_44, ip := 9, codeSep := cs,
          stack := encodeScriptNum val :: tbl :: encodeScriptNum s :: rStack,
          altStack := encodeScriptNum (Int.ofNat k) :: rAlt,
          controlStack := .loop 8 false :: .loop 1 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_44, ip := 25, codeSep := cs,
          stack := encodeScriptNum (mkPowIter (5 * k) val s tbl).1 ::
                   (mkPowIter (5 * k) val s tbl).2 :: encodeScriptNum s :: rStack,
          altStack := encodeScriptNum 0 :: rAlt,
          controlStack := .loop 1 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ hk; omega
    | succ m ih =>
      intro val s tbl rStack rAlt _ hm hval hs hsz
      let p1 := mkPowStep val s tbl
      let p2 := mkPowStep p1.1 s p1.2
      let p3 := mkPowStep p2.1 s p2.2
      let p4 := mkPowStep p3.1 s p3.2
      let p5 := mkPowStep p4.1 s p4.2
      have hp1 : FpCanon p1.1 := mv3_fpCanon_mul_mod val s
      have hp2 : FpCanon p2.1 := mv3_fpCanon_mul_mod p1.1 s
      have hp3 : FpCanon p3.1 := mv3_fpCanon_mul_mod p2.1 s
      have hp4 : FpCanon p4.1 := mv3_fpCanon_mul_mod p3.1 s
      have hp5 : FpCanon p5.1 := mv3_fpCanon_mul_mod p4.1 s
      have heSz : ∀ x : Nat, (ByteArray.mk (encodeNatFixed 9 x).toArray).size = 9 := fun x => by
        change (encodeNatFixed 9 x).toArray.size = 9; rw [List.size_toArray]; exact encodeNatFixed_length 9 x
      have hs1 : p1.2.size = tbl.size + 9 := by dsimp [p1, mkPowStep]; rw [mv2_ba_size_append, heSz]
      have hs2 : p2.2.size = tbl.size + 18 := by dsimp [p2, mkPowStep]; rw [mv2_ba_size_append, hs1, heSz]
      have hs3 : p3.2.size = tbl.size + 27 := by dsimp [p3, mkPowStep]; rw [mv2_ba_size_append, hs2, heSz]
      have hs4 : p4.2.size = tbl.size + 36 := by dsimp [p4, mkPowStep]; rw [mv2_ba_size_append, hs3, heSz]
      have hs5 : p5.2.size = tbl.size + 45 := by dsimp [p5, mkPowStep]; rw [mv2_ba_size_append, hs4, heSz]
      have hbody : RunsTo 85
          { ops := mv3FnOps_44, ip := 9, codeSep := cs,
            stack := encodeScriptNum val :: tbl :: encodeScriptNum s :: rStack,
            altStack := encodeScriptNum (Int.ofNat (m + 1)) :: rAlt,
            controlStack := .loop 8 false :: .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_44, ip := 24, codeSep := cs,
            stack := encodeBool (m == 0) :: encodeScriptNum p5.1 :: p5.2 :: encodeScriptNum s :: rStack,
            altStack := encodeScriptNum (Int.ofNat m) :: rAlt,
            controlStack := .loop 8 false :: .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1+(1+14+(1+(1+14+(1+(1+14+(1+(1+14+(1+(1+14+(1+(1+(1+(1+(1+0))))))))))))))) (by decide)
        apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact2 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_mv3_fn28_MK_POW_ENTRY hact2 (by decide) rfl hlk28 decode_mv3FnBody_28
          ⟨hcfg, htbl, rfl, rfl, rfl, val, s, tbl, rStack, hval, hs, by omega, rfl, rfl⟩
        apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact2 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_mv3_fn28_MK_POW_ENTRY hact2 (by decide) rfl hlk28 decode_mv3FnBody_28
          ⟨hcfg, htbl, rfl, rfl, rfl, p1.1, s, p1.2, rStack, hp1, hs, by omega, rfl, rfl⟩
        apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact2 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_mv3_fn28_MK_POW_ENTRY hact2 (by decide) rfl hlk28 decode_mv3FnBody_28
          ⟨hcfg, htbl, rfl, rfl, rfl, p2.1, s, p2.2, rStack, hp2, hs, by omega, rfl, rfl⟩
        apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact2 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_mv3_fn28_MK_POW_ENTRY hact2 (by decide) rfl hlk28 decode_mv3FnBody_28
          ⟨hcfg, htbl, rfl, rfl, rfl, p3.1, s, p3.2, rStack, hp3, hs, by omega, rfl, rfl⟩
        apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact2 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_mv3_fn28_MK_POW_ENTRY hact2 (by decide) rfl hlk28 decode_mv3FnBody_28
          ⟨hcfg, htbl, rfl, rfl, rfl, p4.1, s, p4.2, rStack, hp4, hs, by omega, rfl, rfl⟩
        apply rt_fromAlt hact2 (by decide) rfl
        apply rt_1sub hcfg hact2 (by decide) rfl (fitsNum_small (m + 1) (by omega))
          (by rw [mv3_ofNat_succ_sub_one]; exact fitsNum_small m (by omega))
        rw [mv3_ofNat_succ_sub_one]
        apply rt_dup hact2 (by decide) rfl
        apply rt_toAlt hact2 (by decide) rfl
        apply rt_not hcfg hact2 (by decide) rfl (fitsNum_small m (by omega))
        rw [mv3_encodeNotInt_nat m]
        exact runsTo_refl _
      cases m with
      | zero =>
        have hunt := runsTo_until_exit
          { ops := mv3FnOps_44, ip := 24, codeSep := cs,
            stack := encodeBool true :: encodeScriptNum p5.1 :: p5.2 :: encodeScriptNum s :: rStack,
            altStack := encodeScriptNum 0 :: rAlt,
            controlStack := .loop 8 false :: .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          8 (.loop 1 false :: ctrl) (encodeBool true) _ rfl hact1 (by dsimp; decide) rfl rfl rfl (by decide)
        exact rt_cast_cost (by omega) (runsTo_trans hbody hunt)
      | succ m' =>
        have hunt := runsTo_until_continue
          { ops := mv3FnOps_44, ip := 24, codeSep := cs,
            stack := encodeBool false :: encodeScriptNum p5.1 :: p5.2 :: encodeScriptNum s :: rStack,
            altStack := encodeScriptNum (Int.ofNat (m' + 1)) :: rAlt,
            controlStack := .loop 8 false :: .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          8 (.loop 1 false :: ctrl) (encodeBool false) _ rfl hact1 (by dsimp; decide) rfl rfl rfl (by decide)
        have hrec := ih p5.1 s p5.2 rStack rAlt (by omega) (by omega) hp5 hs (by omega)
        have hiter : mkPowIter (5 * (m' + 1 + 1)) val s tbl = mkPowIter (5 * (m' + 1)) p5.1 s p5.2 := by
          rw [show 5 * (m' + 1 + 1) = 5 + 5 * (m' + 1) by omega, mv3_mkPowIter_add]; rfl
        rw [hiter]
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hbody hunt) hrec)
  have hOuter : ∀ (k : Nat) (s : Int) (acc : List ByteArray),
      1 ≤ k → k ≤ 64 → FpCanon s →
      RunsTo (275 * k)
        { ops := mv3FnOps_44, ip := 2, codeSep := cs,
          stack := encodeScriptNum s :: (acc ++ rest),
          altStack := encodeScriptNum (Int.ofNat k) :: altOut,
          controlStack := .loop 1 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_44, ip := 35, codeSep := cs,
          stack := encodeScriptNum (mkPowTablesAux k s acc).1 :: ((mkPowTablesAux k s acc).2 ++ rest),
          altStack := encodeScriptNum 0 :: altOut,
          controlStack := ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ m ih =>
      intro s acc _ hm hs
      let w := mkPowWindow s
      have hwCanon : FpCanon w.1 := (mv3_mkPowIter_props 15 s s _ hs).1
      have hpre : RunsTo 7
          { ops := mv3FnOps_44, ip := 2, codeSep := cs,
            stack := encodeScriptNum s :: (acc ++ rest),
            altStack := encodeScriptNum (Int.ofNat (m + 1)) :: altOut,
            controlStack := .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_44, ip := 9, codeSep := cs,
            stack := encodeScriptNum s :: ByteArray.mk (encodeNatFixed 9 1).toArray :: encodeScriptNum s :: (acc ++ rest),
            altStack := encodeScriptNum 3 :: encodeScriptNum (Int.ofNat (m + 1)) :: altOut,
            controlStack := .loop 8 false :: .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+1)))))) (by decide)
        apply rt_smallInt 1 hact1 (by decide) rfl
        apply rt_smallInt 9 hact1 (by decide) rfl
        apply rt_num2bin hcfg hact1 (by decide) rfl (fitsNum_small 9 (by decide)) (by decide) (fitsNum_small 1 (by decide)) mv3_padScriptNum_one_9
        apply rt_over hact1 (by decide) rfl
        apply rt_smallInt 3 hact1 (by decide) rfl
        apply rt_toAlt hact1 (by decide) rfl
        exact runsTo_begin _ rfl hact1 (by dsimp; decide) rfl
      have hmid := hInner 3 s s (ByteArray.mk (encodeNatFixed 9 1).toArray) (acc ++ rest)
        (encodeScriptNum (Int.ofNat (m + 1)) :: altOut) (by decide) (by decide) hs hs (by decide)
      have hpost : RunsTo 9
          { ops := mv3FnOps_44, ip := 25, codeSep := cs,
            stack := encodeScriptNum w.1 :: w.2 :: encodeScriptNum s :: (acc ++ rest),
            altStack := encodeScriptNum 0 :: encodeScriptNum (Int.ofNat (m + 1)) :: altOut,
            controlStack := .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_44, ip := 34, codeSep := cs,
            stack := encodeBool (m == 0) :: encodeScriptNum w.1 :: w.2 :: (acc ++ rest),
            altStack := encodeScriptNum (Int.ofNat m) :: altOut,
            controlStack := .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))) (by decide)
        apply rt_fromAlt hact1 (by decide) rfl
        apply rt_drop hact1 (by decide) rfl
        apply rt_rot hact1 (by decide) rfl
        apply rt_drop hact1 (by decide) rfl
        apply rt_fromAlt hact1 (by decide) rfl
        apply rt_1sub hcfg hact1 (by decide) rfl (fitsNum_small (m + 1) (by omega))
          (by rw [mv3_ofNat_succ_sub_one]; exact fitsNum_small m (by omega))
        rw [mv3_ofNat_succ_sub_one]
        apply rt_dup hact1 (by decide) rfl
        apply rt_toAlt hact1 (by decide) rfl
        apply rt_not hcfg hact1 (by decide) rfl (fitsNum_small m (by omega))
        rw [mv3_encodeNotInt_nat m]
        exact runsTo_refl _
      cases m with
      | zero =>
        have hunt := runsTo_until_exit
          { ops := mv3FnOps_44, ip := 34, codeSep := cs,
            stack := encodeBool true :: encodeScriptNum w.1 :: w.2 :: (acc ++ rest),
            altStack := encodeScriptNum 0 :: altOut,
            controlStack := .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          1 ctrl (encodeBool true) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans (runsTo_trans hpre hmid) hpost) hunt)
      | succ m' =>
        have hunt := runsTo_until_continue
          { ops := mv3FnOps_44, ip := 34, codeSep := cs,
            stack := encodeBool false :: encodeScriptNum w.1 :: w.2 :: (acc ++ rest),
            altStack := encodeScriptNum (Int.ofNat (m' + 1)) :: altOut,
            controlStack := .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          1 ctrl (encodeBool false) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
        have hrec := ih w.1 (w.2 :: acc) (by omega) (by omega) hwCanon
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hpre hmid) hpost) hunt) hrec)
  have hInit : RunsTo 2
      { ops := mv3FnOps_44, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum step :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut,
        tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_44, ip := 2, codeSep := cs,
        stack := encodeScriptNum step :: ([] ++ rest),
        altStack := encodeScriptNum (Int.ofNat n) :: altOut,
        controlStack := .loop 1 false :: ctrl, fnTable := fnOut,
        tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 1) (by decide)
    apply rt_toAlt hact (by decide) rfl
    exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
  have hTail : RunsTo 3
      { ops := mv3FnOps_44, ip := 35, codeSep := cs,
        stack := encodeScriptNum (mkPowTablesAux n step []).1 :: ((mkPowTablesAux n step []).2 ++ rest),
        altStack := encodeScriptNum 0 :: altOut,
        controlStack := ctrl, fnTable := fnOut,
        tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_44, ip := mv3FnOps_44.size, codeSep := cs,
        stack := mkPowTablesSpec n step ++ rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut,
        tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+0))) (by decide)
    apply rt_drop hact (by decide) rfl
    apply rt_fromAlt hact (by decide) rfl
    apply rt_drop hact (by decide) rfl
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hInit (hOuter n step [] hn1 hn64 hstep)) hTail)

/-! ## Section 3: Packed-17B `EF3` & Equality Helpers (`fn67`, `fn69`, `fn71`, `fn72`) -/

private theorem ba_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ba_ext; simp only [ba_data_append, Array.append_assoc]

/-- **Certified `mv3FnBody_67` (`PK24_TO_17`, 17 ops):** packs a 24-byte `EF3` into `pack17`. -/
theorem cert_mv3_fn67_PK24_TO_17 :
    FnSpec mv3FnOps_67 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 17 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        bs.size = 24 ∧
        sin = bs :: rest ∧
        sout = encodeScriptNum (pack17 (decodeEF3_24 bs)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, bs, rest, hbs, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let b0 := bs.extract 0 8; let b1 := bs.extract 8 16; let b2 := bs.extract 16 24
  have hremSz : (bs.extract 8 24).size = 16 := by rw [ba_size_extract bs 8 24 (by decide), hbs]; decide
  have hb1Eq : (bs.extract 8 24).extract 0 8 = b1 := ba_extract_extract bs 8 24 0 8 (by decide) (by decide)
  have hb2Eq : (bs.extract 8 24).extract 8 16 = b2 := ba_extract_extract bs 8 24 8 8 (by decide) (by decide)
  have hb0Sz : b0.size = 8 := by rw [ba_size_extract bs 0 8 (by decide), hbs]; decide
  have hb1Sz : b1.size = 8 := by rw [ba_size_extract bs 8 16 (by decide), hbs]; decide
  have hb2Sz : b2.size = 8 := by rw [ba_size_extract bs 16 24 (by decide), hbs]; decide
  have ⟨hpkEq, hpkLen, hpkFit⟩ := v2_decode_pk24_to_17_right b0 b1 b2 hb0Sz hb1Sz hb2Sz
  have hEqAssoc : (b0 ++ v2Zeros9) ++ ((b1 ++ v2Zeros9) ++ (b2 ++ ByteArray.mk #[0x00])) =
      b0 ++ (v2Zeros9 ++ (b1 ++ (v2Zeros9 ++ (b2 ++ ByteArray.mk #[0x00])))) := by
    simp only [ba_append_assoc]
  have hs_z2 : (b2 ++ ByteArray.mk #[0x00]).data.size = 9 := by rw [ba_data_append, Array.size_append]; change b2.size + 1 = 9; omega
  have hs_b1z : (b1 ++ v2Zeros9).data.size = 17 := by rw [ba_data_append, Array.size_append]; change b1.size + 9 = 17; omega
  have hs_12 : ((b1 ++ v2Zeros9) ++ (b2 ++ ByteArray.mk #[0x00])).data.size = 26 := by rw [ba_data_append, Array.size_append, hs_b1z, hs_z2]
  have hs_b0z : (b0 ++ v2Zeros9).data.size = 17 := by rw [ba_data_append, Array.size_append]; change b0.size + 9 = 17; omega
  have hs_all : ((b0 ++ v2Zeros9) ++ ((b1 ++ v2Zeros9) ++ (b2 ++ ByteArray.mk #[0x00]))).data.size = 43 := by
    rw [ba_data_append, Array.size_append, hs_b0z, hs_12]
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))))) (by decide)
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) (by omega)
  rw [hbs]
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) (by rw [hremSz]; decide)
  rw [hremSz, hb1Eq, hb2Eq]
  apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_cat hcfg hact (by decide) rfl (by rw [hs_z2]; decide)
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 9) v2Zeros9 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_cat hcfg hact (by decide) rfl (by rw [hs_b1z]; decide)
  apply rt_swap hact (by decide) rfl
  apply rt_cat hcfg hact (by decide) rfl (by rw [hs_12]; decide)
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 9) v2Zeros9 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_cat hcfg hact (by decide) rfl (by rw [hs_b0z]; decide)
  apply rt_swap hact (by decide) rfl
  apply rt_cat hcfg hact (by decide) rfl (by rw [hs_all]; decide)
  rw [hEqAssoc]
  apply rt_bin2num hcfg hact (by decide) rfl (by rw [← hEqAssoc, hs_all]; decide) (by rw [hpkEq]; exact hpkFit)
  rw [hpkEq]
  exact runsTo_refl _

/-- **Certified `mv3FnBody_69` (`SLICE24_PK17`, 7 ops):** slices 24 bytes at `off` and packs into `pack17`. -/
theorem cert_mv3_fn69_SLICE24_PK17 :
    FnSpec mv3FnOps_69 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 24 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob : ByteArray) (off : Nat) (rest : List ByteArray),
        FitsNum (Int.ofNat off) ∧ off + 24 ≤ blob.size ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: rest ∧
        sout = encodeScriptNum (pack17 (decodeEF3_24 (blob.extract off (off + 24)))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, blob, off, rest, hoff, hle, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hremSz : (blob.extract off blob.size).size = blob.size - off := by
    rw [ba_size_extract blob off blob.size (by omega)]; omega
  have hex : (blob.extract off blob.size).extract 0 24 = blob.extract off (off + 24) := by
    simpa [Nat.add_zero] using ba_extract_extract blob off blob.size 0 24 (by omega) (by omega)
  have h24Sz : (blob.extract off (off + 24)).size = 24 := by
    rw [ba_size_extract blob off (off + 24) (by omega)]; omega
  have hlk67 := mv3FnLookup_of_hasTable htbl mv3FnLookup_67
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+17+0))))))) (by decide)
  apply rt_split hcfg hact (by decide) rfl hoff (by omega)
  apply rt_nip hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_enc_24]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 24 (by decide)) (by rw [hremSz]; omega)
  apply rt_drop hact (by decide) rfl
  rw [hex]
  apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn67_PK24_TO_17 hact (by decide) rfl hlk67 decode_mv3FnBody_67
    ⟨hcfg, rfl, rfl, rfl, blob.extract off (off + 24), rest, h24Sz, rfl, rfl⟩
  exact runsTo_refl _

/-- Packed-17B `eqFactor` value produced by `fn71` (`EQ_STEP_PK`):
    `2 * (pack17 (a * b) + P_PACKED) + 1 - pack17 b - pack17 a`. -/
def eqStepPkVal (a b : EF3) : Int :=
  (pack17 (EF3.mul a b) + P_PACKED) + (pack17 (EF3.mul a b) + P_PACKED) + 1 - pack17 b - pack17 a

theorem eqStepPkVal_props (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    PackedBound (4 * PNat) (eqStepPkVal a b) ∧ unpack17 (eqStepPkVal a b) = EF3.eqFactor a b := by
  have habC : (EF3.mul a b).canonical := mv2_ef3_mul_canon a b
  have ha0 := fpCanon_toNat_lt ha.1; have ha1 := fpCanon_toNat_lt ha.2.1; have ha2 := fpCanon_toNat_lt ha.2.2
  have hb0 := fpCanon_toNat_lt hb.1; have hb1 := fpCanon_toNat_lt hb.2.1; have hb2 := fpCanon_toNat_lt hb.2.2
  have hc0 := fpCanon_toNat_lt habC.1; have hc1 := fpCanon_toNat_lt habC.2.1; have hc2 := fpCanon_toNat_lt habC.2.2
  let r0 := 2 * ((EF3.mul a b).c0.toNat + PNat) + 1 - b.c0.toNat - a.c0.toNat
  let r1 := 2 * ((EF3.mul a b).c1.toNat + PNat) - b.c1.toNat - a.c1.toNat
  let r2 := 2 * ((EF3.mul a b).c2.toNat + PNat) - b.c2.toNat - a.c2.toNat
  have hPpos : 0 < PNat := by decide
  have hr0 : r0 < 4 * PNat := by dsimp [r0]; omega
  have hr1 : r1 < 4 * PNat := by dsimp [r1]; omega
  have hr2 : r2 < 4 * PNat := by dsimp [r2]; omega
  have hEq : eqStepPkVal a b = Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) := by
    unfold eqStepPkVal pack17 P_PACKED
    have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
    have hPeq : P = Int.ofNat PNat := by decide
    rw [hB1, hB2, hPeq,
        ← ofNat_toNat_eq ha.1.1, ← ofNat_toNat_eq ha.2.1.1, ← ofNat_toNat_eq ha.2.2.1,
        ← ofNat_toNat_eq hb.1.1, ← ofNat_toNat_eq hb.2.1.1, ← ofNat_toNat_eq hb.2.2.1,
        ← ofNat_toNat_eq habC.1.1, ← ofNat_toNat_eq habC.2.1.1, ← ofNat_toNat_eq habC.2.2.1]
    have hnat : ∀ (B a0 a1 a2 b0 b1 b2 c0 c1 c2 q : Nat),
        a0 < q → a1 < q → a2 < q → b0 < q → b1 < q → b2 < q →
        (2 * (c0 + q) + 1 - b0 - a0) + B * ((2 * (c1 + q) - b1 - a1) + B * (2 * (c2 + q) - b2 - a2)) +
          (b0 + b1 * B + b2 * (B * B)) + (a0 + a1 * B + a2 * (B * B)) =
        ((c0 + c1 * B + c2 * (B * B)) + (q + q * B + q * (B * B))) +
        ((c0 + c1 * B + c2 * (B * B)) + (q + q * B + q * (B * B))) + 1 := by
      intro B a0 a1 a2 b0 b1 b2 c0 c1 c2 q ha0' ha1' ha2' hb0' hb1' hb2'
      have e0 : (2 * (c0 + q) + 1 - b0 - a0) + b0 + a0 = 2 * (c0 + q) + 1 := by omega
      have e1 : (2 * (c1 + q) - b1 - a1) + b1 + a1 = 2 * (c1 + q) := by omega
      have e2 : (2 * (c2 + q) - b2 - a2) + b2 + a2 = 2 * (c2 + q) := by omega
      have s1 : B * ((2 * (c1 + q) - b1 - a1) + B * (2 * (c2 + q) - b2 - a2)) =
          (2 * (c1 + q) - b1 - a1) * B + (2 * (c2 + q) - b2 - a2) * (B * B) := by
        rw [Nat.mul_add, Nat.mul_comm B (2 * (c1 + q) - b1 - a1), ← Nat.mul_assoc, Nat.mul_comm (B * B)]
      rw [s1]
      have g1 : (2 * (c1 + q) - b1 - a1) * B + b1 * B + a1 * B = (2 * (c1 + q)) * B := by
        rw [← Nat.add_mul, ← Nat.add_mul, e1]
      have g2 : (2 * (c2 + q) - b2 - a2) * (B * B) + b2 * (B * B) + a2 * (B * B) = (2 * (c2 + q)) * (B * B) := by
        rw [← Nat.add_mul, ← Nat.add_mul, e2]
      have k1 : 2 * (c1 + q) * B = c1 * B + q * B + (c1 * B + q * B) := by
        rw [Nat.two_mul, Nat.add_mul, Nat.add_mul]
      have k2 : 2 * (c2 + q) * (B * B) = c2 * (B * B) + q * (B * B) + (c2 * (B * B) + q * (B * B)) := by
        rw [Nat.two_mul, Nat.add_mul, Nat.add_mul]
      omega
    have hcast := congrArg Int.ofNat (hnat (256 ^ 17) a.c0.toNat a.c1.toNat a.c2.toNat
      b.c0.toNat b.c1.toNat b.c2.toNat (EF3.mul a b).c0.toNat (EF3.mul a b).c1.toNat (EF3.mul a b).c2.toNat PNat
      ha0 ha1 ha2 hb0 hb1 hb2)
    simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul] at hcast ⊢
    omega
  refine ⟨⟨r0, r1, r2, hr0, hr1, hr2, hEq⟩, ?_⟩
  have h4Plt : 4 * PNat < 256 ^ 17 := by decide
  rw [hEq, unpack17_of_packed (by omega) (by omega) (by omega)]
  have hmodEq : ∀ x y : Int, (x - y) % P = 0 → x % P = y % P := fun x y h => by
    have h0 := Int.emod_add_ediv (x - y) P
    rw [h, Int.zero_add] at h0
    have hx : x = y + P * ((x - y) / P) := by omega
    rw [hx, Int.add_mul_emod_self_left]
  unfold EF3.eqFactor EF3.add EF3.oneMinus EF3.sub EF3.one EF3.mul fAdd fSub
  simp only [EF3.mk.injEq]
  have hPeq : P = (PNat : Int) := by decide
  have h0e : Int.ofNat r0 = 2 * (EF3.mul a b).c0 + 2 * P + 1 - b.c0 - a.c0 := by
    dsimp [r0]
    have h1 := Int.natCast_sub (by omega : a.c0.toNat ≤ 2 * ((EF3.mul a b).c0.toNat + PNat) + 1 - b.c0.toNat)
    have h2 := Int.natCast_sub (by omega : b.c0.toNat ≤ 2 * ((EF3.mul a b).c0.toNat + PNat) + 1)
    simp only [Int.ofNat_eq_coe] at h1 h2 ⊢
    rw [h1, h2, Int.natCast_add, Int.natCast_mul, Int.natCast_add,
        Int.toNat_of_nonneg ha.1.1, Int.toNat_of_nonneg hb.1.1, Int.toNat_of_nonneg habC.1.1, ← hPeq]
    omega
  have h1e : Int.ofNat r1 = 2 * (EF3.mul a b).c1 + 2 * P - b.c1 - a.c1 := by
    dsimp [r1]
    have h1 := Int.natCast_sub (by omega : a.c1.toNat ≤ 2 * ((EF3.mul a b).c1.toNat + PNat) - b.c1.toNat)
    have h2 := Int.natCast_sub (by omega : b.c1.toNat ≤ 2 * ((EF3.mul a b).c1.toNat + PNat))
    simp only [Int.ofNat_eq_coe] at h1 h2 ⊢
    rw [h1, h2, Int.natCast_mul, Int.natCast_add,
        Int.toNat_of_nonneg ha.2.1.1, Int.toNat_of_nonneg hb.2.1.1, Int.toNat_of_nonneg habC.2.1.1, ← hPeq]
    omega
  have h2e : Int.ofNat r2 = 2 * (EF3.mul a b).c2 + 2 * P - b.c2 - a.c2 := by
    dsimp [r2]
    have h1 := Int.natCast_sub (by omega : a.c2.toNat ≤ 2 * ((EF3.mul a b).c2.toNat + PNat) - b.c2.toNat)
    have h2 := Int.natCast_sub (by omega : b.c2.toNat ≤ 2 * ((EF3.mul a b).c2.toNat + PNat))
    simp only [Int.ofNat_eq_coe] at h1 h2 ⊢
    rw [h1, h2, Int.natCast_mul, Int.natCast_add,
        Int.toNat_of_nonneg ha.2.2.1, Int.toNat_of_nonneg hb.2.2.1, Int.toNat_of_nonneg habC.2.2.1, ← hPeq]
    omega
  -- Helper: reduce modular polynomial identity `(2*ab + 1 - a - b) ≡ ab + (1-a)*(1-b) (mod P)`
  have hring : ∀ (A0 A1 A2 B0 B1 B2 : Int),
      let ab0 := (A0 * B0 + 7 * (A1 * B2 + A2 * B1)) % P
      let ab1 := (A0 * B1 + A1 * B0 + 7 * (A2 * B2)) % P
      let ab2 := (A0 * B2 + A1 * B1 + A2 * B0) % P
      let oa0 := (1 - A0 + P) % P; let oa1 := (0 - A1 + P) % P; let oa2 := (0 - A2 + P) % P
      let ob0 := (1 - B0 + P) % P; let ob1 := (0 - B1 + P) % P; let ob2 := (0 - B2 + P) % P
      (2 * ab0 + 2 * P + 1 - B0 - A0) % P = (ab0 + (oa0 * ob0 + 7 * (oa1 * ob2 + oa2 * ob1)) % P) % P ∧
      (2 * ab1 + 2 * P - B1 - A1) % P = (ab1 + (oa0 * ob1 + oa1 * ob0 + 7 * (oa2 * ob2)) % P) % P ∧
      (2 * ab2 + 2 * P - B2 - A2) % P = (ab2 + (oa0 * ob2 + oa1 * ob1 + oa2 * ob0) % P) % P := by
    intro A0 A1 A2 B0 B1 B2
    dsimp only
    have haddP : ∀ x : Int, (x + P) % P = x % P := fun x => by
      rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
    have hadd2P : ∀ x : Int, (x + 2 * P) % P = x % P := fun x => by
      rw [show x + 2 * P = x + P + P by omega, haddP, haddP]
    have hmulP : ∀ u v : Int, ((u + P) % P * ((v + P) % P)) % P = (u * v) % P := fun u v => by
      rw [haddP, haddP, ← Int.mul_emod]
    have hsubM : ∀ x y z : Int, (x - (y + z % P)) % P = (x - (y + z)) % P := fun x y z => by
      rw [Int.sub_emod, Int.add_emod, Int.emod_emod, ← Int.add_emod, ← Int.sub_emod]
    refine ⟨?_, ?_, ?_⟩
    · apply hmodEq
      have hm1 := hmulP (1 - A0) (1 - B0)
      have hm2 : ((0 - A1 + P) % P * ((0 - B2 + P) % P)) % P = (A1 * B2) % P := by
        rw [hmulP]; congr 1; rw [Int.zero_sub, Int.zero_sub, Int.neg_mul_neg]
      have hm3 : ((0 - A2 + P) % P * ((0 - B1 + P) % P)) % P = (A2 * B1) % P := by
        rw [hmulP]; congr 1; rw [Int.zero_sub, Int.zero_sub, Int.neg_mul_neg]
      have hterm : ((1 - A0 + P) % P * ((1 - B0 + P) % P) + 7 * ((0 - A1 + P) % P * ((0 - B2 + P) % P) + (0 - A2 + P) % P * ((0 - B1 + P) % P))) % P =
               ((1 - A0) * (1 - B0) + 7 * (A1 * B2 + A2 * B1)) % P := by
        have h23 : ((0 - A1 + P) % P * ((0 - B2 + P) % P) + (0 - A2 + P) % P * ((0 - B1 + P) % P)) % P =
            (A1 * B2 + A2 * B1) % P := by rw [Int.add_emod, hm2, hm3, ← Int.add_emod]
        rw [Int.add_emod, hm1, Int.mul_emod 7, h23, ← Int.mul_emod, ← Int.add_emod]
      rw [hterm, hsubM]
      have : (2 * ((A0 * B0 + 7 * (A1 * B2 + A2 * B1)) % P) + 2 * P + 1 - B0 - A0 -
             ((A0 * B0 + 7 * (A1 * B2 + A2 * B1)) % P + ((1 - A0) * (1 - B0) + 7 * (A1 * B2 + A2 * B1)))) % P =
             (((A0 * B0 + 7 * (A1 * B2 + A2 * B1)) % P - (A0 * B0 + 7 * (A1 * B2 + A2 * B1))) + 2 * P) % P := by
        congr 1
        have h1 : (1 - A0) * (1 - B0) = 1 - A0 - B0 + A0 * B0 := by
          rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_one]; omega
        omega
      rw [this, hadd2P, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, Int.sub_self, Int.zero_emod]
    · apply hmodEq
      have hm1 : ((1 - A0 + P) % P * ((0 - B1 + P) % P)) % P = ((1 - A0) * (-B1)) % P := by
        rw [hmulP]; congr 1; rw [Int.zero_sub]
      have hm2 : ((0 - A1 + P) % P * ((1 - B0 + P) % P)) % P = ((-A1) * (1 - B0)) % P := by
        rw [hmulP]; congr 1; rw [Int.zero_sub]
      have hm3 : ((0 - A2 + P) % P * ((0 - B2 + P) % P)) % P = (A2 * B2) % P := by
        rw [hmulP]; congr 1; rw [Int.zero_sub, Int.zero_sub, Int.neg_mul_neg]
      have hterm : ((1 - A0 + P) % P * ((0 - B1 + P) % P) + (0 - A1 + P) % P * ((1 - B0 + P) % P) + 7 * ((0 - A2 + P) % P * ((0 - B2 + P) % P))) % P =
               ((1 - A0) * (-B1) + (-A1) * (1 - B0) + 7 * (A2 * B2)) % P := by
        have h12 : ((1 - A0 + P) % P * ((0 - B1 + P) % P) + (0 - A1 + P) % P * ((1 - B0 + P) % P)) % P =
            ((1 - A0) * (-B1) + (-A1) * (1 - B0)) % P := by
          rw [Int.add_emod, hm1, hm2, ← Int.add_emod]
        rw [Int.add_emod, h12, Int.mul_emod 7, hm3, ← Int.mul_emod, ← Int.add_emod]
      rw [hterm, hsubM]
      have : (2 * ((A0 * B1 + A1 * B0 + 7 * (A2 * B2)) % P) + 2 * P - B1 - A1 -
             ((A0 * B1 + A1 * B0 + 7 * (A2 * B2)) % P + ((1 - A0) * (-B1) + (-A1) * (1 - B0) + 7 * (A2 * B2)))) % P =
             (((A0 * B1 + A1 * B0 + 7 * (A2 * B2)) % P - (A0 * B1 + A1 * B0 + 7 * (A2 * B2))) + 2 * P) % P := by
        congr 1
        have h1 : (1 - A0) * (-B1) = -B1 + A0 * B1 := by rw [Int.sub_mul, Int.one_mul, Int.mul_neg]; omega
        have h2 : (-A1) * (1 - B0) = -A1 + A1 * B0 := by rw [Int.mul_sub, Int.mul_one, Int.neg_mul]; omega
        omega
      rw [this, hadd2P, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, Int.sub_self, Int.zero_emod]
    · apply hmodEq
      have hm1 : ((1 - A0 + P) % P * ((0 - B2 + P) % P)) % P = ((1 - A0) * (-B2)) % P := by
        rw [hmulP]; congr 1; rw [Int.zero_sub]
      have hm2 : ((0 - A1 + P) % P * ((0 - B1 + P) % P)) % P = (A1 * B1) % P := by
        rw [hmulP]; congr 1; rw [Int.zero_sub, Int.zero_sub, Int.neg_mul_neg]
      have hm3 : ((0 - A2 + P) % P * ((1 - B0 + P) % P)) % P = ((-A2) * (1 - B0)) % P := by
        rw [hmulP]; congr 1; rw [Int.zero_sub]
      have hterm : ((1 - A0 + P) % P * ((0 - B2 + P) % P) + (0 - A1 + P) % P * ((0 - B1 + P) % P) + (0 - A2 + P) % P * ((1 - B0 + P) % P)) % P =
               ((1 - A0) * (-B2) + A1 * B1 + (-A2) * (1 - B0)) % P := by
        have h12 : ((1 - A0 + P) % P * ((0 - B2 + P) % P) + (0 - A1 + P) % P * ((0 - B1 + P) % P)) % P =
            ((1 - A0) * (-B2) + A1 * B1) % P := by
          rw [Int.add_emod, hm1, hm2, ← Int.add_emod]
        rw [Int.add_emod, h12, hm3, ← Int.add_emod]
      rw [hterm, hsubM]
      have : (2 * ((A0 * B2 + A1 * B1 + A2 * B0) % P) + 2 * P - B2 - A2 -
             ((A0 * B2 + A1 * B1 + A2 * B0) % P + ((1 - A0) * (-B2) + A1 * B1 + (-A2) * (1 - B0)))) % P =
             (((A0 * B2 + A1 * B1 + A2 * B0) % P - (A0 * B2 + A1 * B1 + A2 * B0)) + 2 * P) % P := by
        congr 1
        have h1 : (1 - A0) * (-B2) = -B2 + A0 * B2 := by rw [Int.sub_mul, Int.one_mul, Int.mul_neg]; omega
        have h2 : (-A2) * (1 - B0) = -A2 + A2 * B0 := by rw [Int.mul_sub, Int.mul_one, Int.neg_mul]; omega
        omega
      rw [this, hadd2P, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, Int.sub_self, Int.zero_emod]
  rw [h0e, h1e, h2e]
  exact hring a.c0 a.c1 a.c2 b.c0 b.c1 b.c2

/-- **Certified `mv3FnBody_71` (`EQ_STEP_PK`, 13 ops):** packed-17B `eq(a, b)` factor. -/
theorem cert_mv3_fn71_EQ_STEP_PK :
    FnSpec mv3FnOps_71 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 48 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum (pack17 b) :: encodeScriptNum (pack17 a) :: rest ∧
        sout = encodeScriptNum (eqStepPkVal a b) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, a, b, rest, ha, hb, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have habC : (EF3.mul a b).canonical := mv2_ef3_mul_canon a b
  have h1P : PNat < 128 * 256 ^ 16 := by decide
  have h2P : 2 * PNat < 128 * 256 ^ 16 := by decide
  have h4P : 4 * PNat < 128 * 256 ^ 16 := by decide
  have h5P : 5 * PNat < 128 * 256 ^ 16 := by decide
  have hpA := pack17_packedBound a ha
  have hpB := pack17_packedBound b hb
  have hpAB := pack17_packedBound (EF3.mul a b) habC
  have hPpk : PackedBound (2 * PNat) P_PACKED := by
    refine ⟨PNat, PNat, PNat, by decide, by decide, by decide, ?_⟩
    unfold P_PACKED
    have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
    have hPeq : P = Int.ofNat PNat := by decide
    rw [hB1, hB2, hPeq]
    change _ = Int.ofNat (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat))
    simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul]
    have h1 : (PNat : Int) * (256 ^ 17 : Nat) = (256 ^ 17 : Nat) * PNat := Int.mul_comm _ _
    have h2 : (PNat : Int) * ((256 ^ 17 : Nat) * (256 ^ 17 : Nat)) = (256 ^ 17 : Nat) * ((256 ^ 17 : Nat) * PNat) := by
      rw [Int.mul_comm, Int.mul_assoc]
    omega
  have hS1 : PackedBound (3 * PNat) (pack17 (EF3.mul a b) + P_PACKED) :=
    packedBound_mono (by omega) (mv2_packedBound_add hpAB hPpk)
  have hS2 : PackedBound (6 * PNat) ((pack17 (EF3.mul a b) + P_PACKED) + (pack17 (EF3.mul a b) + P_PACKED)) :=
    packedBound_mono (by omega) (mv2_packedBound_add hS1 hS1)
  have h1B : PackedBound PNat (1 : Int) := ⟨1, 0, 0, by decide, by decide, by decide, by simp⟩
  have hS3 : PackedBound (7 * PNat) ((pack17 (EF3.mul a b) + P_PACKED) + (pack17 (EF3.mul a b) + P_PACKED) + 1) :=
    packedBound_mono (by omega) (mv2_packedBound_add hS2 h1B)
  have hS4 : PackedBound (7 * PNat) ((pack17 (EF3.mul a b) + P_PACKED) + (pack17 (EF3.mul a b) + P_PACKED) + 1 - pack17 b) := by
    have h1 : (pack17 (EF3.mul a b) + P_PACKED) + (pack17 (EF3.mul a b) + P_PACKED) + 1 - pack17 b =
        eqStepPkVal a b + pack17 a := by unfold eqStepPkVal; omega
    rw [h1]
    exact packedBound_mono (by omega) (mv2_packedBound_add (eqStepPkVal_props a b ha hb).1 hpA)
  have h7P : 7 * PNat < 128 * 256 ^ 16 := by decide
  have hlk36 := mv3_lk_small htbl 3 0x03 mv3FnBody_36 (mv3_enc_small 3 (by decide) (by decide)) mv3FnLookup_36
  have hlk56 := mv3_lk_small htbl 14 0x0e mv3FnBody_56 (mv3_enc_small 14 (by decide) (by decide)) mv3FnLookup_56
  apply rt_cast_cost (c1 := 1+(1+(1+34+(1+(1+1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))) (by decide)
  apply rt_2dup hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn36_MULE_PK hact (by decide) rfl hlk36 decode_mv3FnBody_36
    ⟨hcfg, rfl, rfl, rfl, a, b, encodeScriptNum (pack17 b) :: encodeScriptNum (pack17 a) :: rest, ha, hb, rfl, rfl⟩
  apply rt_smallInt 14 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn56_P_PK hact (by decide) rfl hlk56 decode_mv3FnBody_56 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl
    (mv3_fitsNum_packedBound h1P hpAB) (mv3_fitsNum_packedBound h2P hPpk) (mv3_fitsNum_packedBound (by omega) hS1)
  apply rt_dup hact (by decide) rfl
  apply rt_add hcfg hact (by decide) rfl
    (mv3_fitsNum_packedBound (by omega) hS1) (mv3_fitsNum_packedBound (by omega) hS1) (mv3_fitsNum_packedBound (by omega) hS2)
  apply rt_1add hcfg hact (by decide) rfl
    (mv3_fitsNum_packedBound (by omega) hS2) (mv3_fitsNum_packedBound h7P hS3)
  apply rt_swap hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl
    (mv3_fitsNum_packedBound h7P hS3) (mv3_fitsNum_packedBound h1P hpB) (mv3_fitsNum_packedBound h7P hS4)
  apply rt_swap hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl
    (mv3_fitsNum_packedBound h7P hS4) (mv3_fitsNum_packedBound h1P hpA)
    (mv3_fitsNum_packedBound h4P (eqStepPkVal_props a b ha hb).1)
  exact runsTo_refl _

private theorem mv3_lt_pow51_of_128 {n : Nat} (h : n < 128 * 256 ^ 50) : n < 256 ^ 51 :=
  Nat.lt_trans h (by rw [show 256 ^ 51 = 256 * 256 ^ 50 by rw [Nat.pow_succ, Nat.mul_comm]]
                     exact Nat.mul_lt_mul_of_pos_right (by decide : 128 < 256) (Nat.pow_pos (by decide)))

private theorem mv3_lt_pow34_of_128 {n : Nat} (h : n < 128 * 256 ^ 33) : n < 256 ^ 34 :=
  Nat.lt_trans h (by rw [show 256 ^ 34 = 256 * 256 ^ 33 by rw [Nat.pow_succ, Nat.mul_comm]]
                     exact Nat.mul_lt_mul_of_pos_right (by decide : 128 < 256) (Nat.pow_pos (by decide)))

private theorem mv3_fitsNum_lo_hi85 {lo hi : Nat} (hlo : lo < 128 * 256 ^ 50) (hhi : hi < 128 * 256 ^ 33) :
    FitsNum (Int.ofNat (lo + 256 ^ 51 * hi)) := by
  have hlt : lo + 256 ^ 51 * hi < 256 ^ 85 := by
    have h1 : lo < 256 ^ 51 := mv3_lt_pow51_of_128 hlo
    have h2 : hi + 1 ≤ 128 * 256 ^ 33 := by omega
    have hm : 256 ^ 51 * (hi + 1) ≤ 256 ^ 51 * (128 * 256 ^ 33) := Nat.mul_le_mul_left (256 ^ 51) h2
    have h85 : 256 ^ 51 * (128 * 256 ^ 33) < 256 ^ 85 := by
      rw [Nat.mul_left_comm, ← Nat.pow_add]
      have : 256 ^ 85 = 256 * 256 ^ 84 := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [this]; exact Nat.mul_lt_mul_of_pos_right (by decide : 128 < 256) (Nat.pow_pos (by decide : 0 < 256))
    rw [Nat.mul_add, Nat.mul_one] at hm; omega
  exact fitsNum_of_natAbs_lt (Int.ofNat (lo + 256 ^ 51 * hi)) 85 (by decide) hlt

/-- General Kronecker product + `FOLD17` algebra for `< 4 * PNat` × `< PNat` lanes! -/
theorem mule_fold85_algebra_4P1P (a0 a1 a2 b0 b1 b2 : Nat)
    (ha0 : a0 < 4 * PNat) (ha1 : a1 < 4 * PNat) (ha2 : a2 < 4 * PNat)
    (hb0 : b0 < PNat) (hb1 : b1 < PNat) (hb2 : b2 < PNat) :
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
    let aEF : EF3 := ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
    let bEF : EF3 := ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩
    lo < 128 * 256 ^ 50 ∧ hi < 128 * 256 ^ 33 ∧
    r0 < 60 * PNat ^ 2 ∧ r1 < 60 * PNat ^ 2 ∧ r2 < 60 * PNat ^ 2 ∧
    Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) *
      Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) = Int.ofNat (lo + 256 ^ 51 * hi) ∧
    Int.ofNat lo + Int.ofNat hi * 7 = Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) ∧
    Int.ofNat r0 % P = (EF3.mul aEF bEF).c0 ∧
    Int.ofNat r1 % P = (EF3.mul aEF bEF).c1 ∧
    Int.ofNat r2 % P = (EF3.mul aEF bEF).c2 := by
  have hm : ∀ x y : Nat, x < 4 * PNat → y < PNat → x * y < 4 * PNat ^ 2 := fun x y hx hy => by
    have h1 : x * y ≤ 4 * PNat * y := Nat.mul_le_mul_right y (Nat.le_of_lt hx)
    have h2 : 4 * PNat * y < 4 * PNat * PNat := Nat.mul_lt_mul_of_pos_left hy (by decide)
    have h3 : 4 * PNat * PNat = 4 * PNat ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc]
    omega
  have hs0 : a0 * b0 < 4 * PNat ^ 2 := hm a0 b0 ha0 hb0
  have hs1 : a0 * b1 + a1 * b0 < 8 * PNat ^ 2 := by have := hm a0 b1 ha0 hb1; have := hm a1 b0 ha1 hb0; omega
  have hs2 : a0 * b2 + a1 * b1 + a2 * b0 < 12 * PNat ^ 2 := by
    have := hm a0 b2 ha0 hb2; have := hm a1 b1 ha1 hb1; have := hm a2 b0 ha2 hb0; omega
  have hs3 : a1 * b2 + a2 * b1 < 8 * PNat ^ 2 := by have := hm a1 b2 ha1 hb2; have := hm a2 b1 ha2 hb1; omega
  have hs4 : a2 * b2 < 4 * PNat ^ 2 := hm a2 b2 ha2 hb2
  have h12lt : 12 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
  have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hlo : (a0 * b0) + 256 ^ 17 * ((a0 * b1 + a1 * b0) + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0)) < 128 * 256 ^ 50 := by
    have hpow : 128 * 256 ^ 50 = 256 ^ 17 * (256 ^ 17 * (128 * 256 ^ 16)) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.mul_left_comm, ← Nat.pow_add]
    rw [hpow]
    have h1' : (a0 * b1 + a1 * b0) + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0) + 1 ≤ 256 ^ 17 * (128 * 256 ^ 16) := by
      have : 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0 + 1) ≤ 256 ^ 17 * (128 * 256 ^ 16) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this; omega
    have h2' : 256 ^ 17 * ((a0 * b1 + a1 * b0) + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0) + 1) ≤
        256 ^ 17 * (256 ^ 17 * (128 * 256 ^ 16)) := Nat.mul_le_mul_left _ h1'
    rw [Nat.mul_succ] at h2'; omega
  have hhi : (a1 * b2 + a2 * b1) + 256 ^ 17 * (a2 * b2) < 128 * 256 ^ 33 := by
    have hpow : 128 * 256 ^ 33 = 256 ^ 17 * (128 * 256 ^ 16) := by
      rw [Nat.mul_left_comm, ← Nat.pow_add]
    rw [hpow]
    have h1' : 256 ^ 17 * (a2 * b2 + 1) ≤ 256 ^ 17 * (128 * 256 ^ 16) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at h1'; omega
  have hprodNat : (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) * (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) =
      (a0 * b0 + 256 ^ 17 * ((a0 * b1 + a1 * b0) + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0))) +
      256 ^ 51 * ((a1 * b2 + a2 * b1) + 256 ^ 17 * (a2 * b2)) := by
    have hpow51 : 256 ^ 51 = 256 ^ 17 * (256 ^ 17 * 256 ^ 17) := by rw [← Nat.pow_add, ← Nat.pow_add]
    rw [hpow51]; generalize (256 ^ 17 : Nat) = B
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    simp only [Nat.mul_left_comm _ B _]
    omega
  have hfoldNat : (a0 * b0 + 256 ^ 17 * ((a0 * b1 + a1 * b0) + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0))) +
      ((a1 * b2 + a2 * b1) + 256 ^ 17 * (a2 * b2)) * 7 =
      (a0 * b0 + 7 * (a1 * b2 + a2 * b1)) + 256 ^ 17 * ((a0 * b1 + a1 * b0 + 7 * (a2 * b2)) + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0)) := by
    generalize (256 ^ 17 : Nat) = B
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    have h7a : a1 * b2 * 7 = 7 * (a1 * b2) := Nat.mul_comm _ 7
    have h7b : a2 * b1 * 7 = 7 * (a2 * b1) := Nat.mul_comm _ 7
    have h7c : a2 * (b2 * 7) = 7 * (a2 * b2) := by rw [← Nat.mul_assoc, Nat.mul_comm _ 7]
    rw [← Nat.mul_assoc a1 b2 7, h7a, ← Nat.mul_assoc a2 b1 7, h7b, h7c]
    omega
  have hmulM : ∀ x y : Int, (x % P * (y % P)) % P = (x * y) % P := fun x y => by
    rw [← Int.mul_emod]
  refine ⟨hlo, hhi, by omega, by omega, by omega,
          by change Int.ofNat (_ * _) = _; rw [hprodNat],
          by change Int.ofNat (_ + _ * 7) = _; rw [hfoldNat], ?_, ?_, ?_⟩
  · unfold EF3.mul; dsimp only
    change (Int.ofNat a0 * Int.ofNat b0 + 7 * (Int.ofNat a1 * Int.ofNat b2 + Int.ofNat a2 * Int.ofNat b1)) % P = _
    symm
    have h1 : (Int.ofNat a1 % P * (Int.ofNat b2 % P) + Int.ofNat a2 % P * (Int.ofNat b1 % P)) % P =
        (Int.ofNat a1 * Int.ofNat b2 + Int.ofNat a2 * Int.ofNat b1) % P := by
      rw [Int.add_emod, hmulM, hmulM, ← Int.add_emod]
    rw [Int.add_emod, hmulM, Int.mul_emod 7, h1, ← Int.mul_emod, ← Int.add_emod]
  · unfold EF3.mul; dsimp only
    change (Int.ofNat a0 * Int.ofNat b1 + Int.ofNat a1 * Int.ofNat b0 + 7 * (Int.ofNat a2 * Int.ofNat b2)) % P = _
    symm
    have h12 : (Int.ofNat a0 % P * (Int.ofNat b1 % P) + Int.ofNat a1 % P * (Int.ofNat b0 % P)) % P =
        (Int.ofNat a0 * Int.ofNat b1 + Int.ofNat a1 * Int.ofNat b0) % P := by
      rw [Int.add_emod, hmulM, hmulM, ← Int.add_emod]
    have h7m : (7 * (Int.ofNat a2 % P * (Int.ofNat b2 % P))) % P = (7 * (Int.ofNat a2 * Int.ofNat b2)) % P := by
      rw [Int.mul_emod 7 (Int.ofNat a2 % P * (Int.ofNat b2 % P)) P, hmulM (Int.ofNat a2) (Int.ofNat b2)]
      exact (Int.mul_emod 7 (Int.ofNat a2 * Int.ofNat b2) P).symm
    rw [Int.add_emod, h12, h7m, ← Int.add_emod]
  · unfold EF3.mul; dsimp only
    change (Int.ofNat a0 * Int.ofNat b2 + Int.ofNat a1 * Int.ofNat b1 + Int.ofNat a2 * Int.ofNat b0) % P = _
    symm
    have h12 : (Int.ofNat a0 % P * (Int.ofNat b2 % P) + Int.ofNat a1 % P * (Int.ofNat b1 % P)) % P =
        (Int.ofNat a0 * Int.ofNat b2 + Int.ofNat a1 * Int.ofNat b1) % P := by
      rw [Int.add_emod, hmulM, hmulM, ← Int.add_emod]
    rw [Int.add_emod, h12, hmulM, ← Int.add_emod]

/-- **Generalized `mv3FnBody_36` (`MULE_PK`, 34 ops):** supports unreduced `PackedBound (4 * PNat)` × `PackedBound PNat`! -/
theorem cert_mv3_fn36_MULE_PK_unred4P1P :
    FnSpec mv3FnOps_36 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 34 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (wa wb : Int) (rest : List ByteArray),
        PackedBound (4 * PNat) wa ∧ PackedBound PNat wb ∧
        sin = encodeScriptNum wb :: encodeScriptNum wa :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.mul (unpack17 wa) (unpack17 wb))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, wa, wb, rest, hwa, hwb, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  rcases hwa with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  rcases hwb with ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  have h4Plt : 4 * PNat < 256 ^ 17 := by decide
  have hPlt : PNat < 256 ^ 17 := by decide
  have hua : unpack17 (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) =
      ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ :=
    unpack17_of_packed (by omega) (by omega) (by omega)
  have hub : unpack17 (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) =
      ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩ :=
    unpack17_of_packed (by omega) (by omega) (by omega)
  rw [hua, hub]
  have ⟨hlo, hhi, hr0, hr1, hr2, hprod, hfold, hc0, hc1, hc2⟩ :=
    mule_fold85_algebra_4P1P a0 a1 a2 b0 b1 b2 ha0 ha1 ha2 hb0 hb1 hb2
  let s0 := a0 * b0; let s1 := a0 * b1 + a1 * b0; let s2 := a0 * b2 + a1 * b1 + a2 * b0
  let s3 := a1 * b2 + a2 * b1; let s4 := a2 * b2
  let lo := s0 + 256 ^ 17 * (s1 + 256 ^ 17 * s2)
  let hi := s3 + 256 ^ 17 * s4
  let r0 := s0 + 7 * s3; let r1 := s1 + 7 * s4; let r2 := s2
  have h60lt : 60 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
  have hr0' : r0 < 128 * 256 ^ 16 := by omega
  have hr1' : r1 < 128 * 256 ^ 16 := by omega
  have hr2' : r2 < 128 * 256 ^ 16 := by omega
  have hpkFitsA : FitsNum (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) :=
    mv3_fitsNum_packedBound (M := 4 * PNat) (by decide) ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  have hpkFitsB : FitsNum (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) :=
    mv3_fitsNum_packedBound (M := PNat) (by decide) ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  have hprodFits : FitsNum (Int.ofNat (lo + 256 ^ 51 * hi)) := mv3_fitsNum_lo_hi85 hlo hhi
  have hresFits : FitsNum (Int.ofNat lo + Int.ofNat hi * 7) := by
    rw [hfold]; exact mv3_fitsNum_packedBound (M := 60 * PNat ^ 2) h60lt ⟨r0, r1, r2, hr0, hr1, hr2, rfl⟩
  have ⟨hpad85, hsz85, hexLo, hexHi, hdecLo, hdecHi⟩ := split85_at_51 lo hi hlo hhi
  have hloFits : FitsNum (Int.ofNat lo) :=
    fitsNum_of_natAbs_lt (Int.ofNat lo) 51 (by decide) (mv3_lt_pow51_of_128 hlo)
  have hhiFits : FitsNum (Int.ofNat hi) :=
    fitsNum_of_natAbs_lt (Int.ofNat hi) 34 (by decide) (mv3_lt_pow34_of_128 hhi)
  have hhi7Fits : FitsNum (Int.ofNat hi * 7) := by
    have hlt : hi * 7 < 256 ^ 35 := by
      have h1 : hi * 7 < 128 * 256 ^ 33 * 7 := Nat.mul_lt_mul_of_pos_right hhi (by decide)
      have h2 : 128 * 256 ^ 33 * 7 < 256 ^ 35 := by
        rw [Nat.mul_right_comm, show 256 ^ 35 = 256 ^ 2 * 256 ^ 33 by rw [← Nat.pow_add]]
        exact Nat.mul_lt_mul_of_pos_right (by decide : 128 * 7 < 256 ^ 2) (Nat.pow_pos (by decide : 0 < 256))
      exact Nat.lt_trans h1 h2
    exact fitsNum_of_natAbs_lt (Int.ofNat hi * 7) 35 (by decide) hlt
  have hPre : RunsTo 11
      { ops := mv3FnOps_36, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) ::
                 encodeScriptNum (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_36, ip := 11, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))) (by decide)
    apply rt_mul hcfg hact (by decide) rfl hpkFitsA hpkFitsB (by rw [hprod]; exact hprodFits); rw [hprod]
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_enc_85]
    apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 85 (by decide)) (by decide) hprodFits hpad85
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_enc_51]
    apply rt_split hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by rw [hsz85]; decide); rw [hsz85, hexLo, hexHi]
    apply rt_bin2num hcfg hact (by decide) rfl (by rw [show (ByteArray.mk (encodeNatFixed 34 hi).toArray).data.size = 34 by simp [encodeNatFixed_length]]; decide) (by rw [hdecHi]; exact hhiFits); rw [hdecHi]
    apply rt_smallInt 7 hact (by decide) rfl
    apply rt_mul hcfg hact (by decide) rfl hhiFits (fitsNum_small 7 (by decide)) hhi7Fits
    apply rt_swap hact (by decide) rfl
    apply rt_bin2num hcfg hact (by decide) rfl (by rw [show (ByteArray.mk (encodeNatFixed 51 lo).toArray).data.size = 51 by simp [encodeNatFixed_length]]; decide) (by rw [hdecLo]; exact hloFits); rw [hdecLo]
    apply rt_add hcfg hact (by decide) rfl hhi7Fits hloFits (by rw [Int.add_comm]; exact hresFits); rw [Int.add_comm, hfold]
    exact runsTo_refl _
  have hCan := run_canon17_block mv3FnOps_36 11 (by decide)
    (fun k hk => by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
                k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
                k = 20 ∨ k = 21 ∨ k = 22 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    { ops := mv3FnOps_36, ip := 11, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest,
      altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    r0 r1 r2 rest hr0' hr1' hr2' rfl hcfg hact rfl rfl rfl
  dsimp only at hCan
  have hresEq : pack17 ⟨Int.ofNat r0 % P, Int.ofNat r1 % P, Int.ofNat r2 % P⟩ =
      pack17 (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
                      ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩) := by
    rw [hc0, hc1, hc2]
  rw [hresEq] at hCan
  exact rt_cast_cost (by decide) (runsTo_trans hPre hCan)

/-- **Certified `mv3FnBody_72` (`EQ_PART_PK`, 13 ops):** packed-17B `colWStep`
    `z :: g :: acc :: rest ↦ g :: (acc * ((1 - z) + g * z)) :: rest`. -/
theorem cert_mv3_fn72_EQ_PART_PK :
    FnSpec mv3FnOps_72 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 82 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (acc g z : EF3) (rest : List ByteArray),
        acc.canonical ∧ g.canonical ∧ z.canonical ∧
        let fac := EF3.add (ef3OneMinus z) (EF3.mul g z)
        sin = encodeScriptNum (pack17 z) :: encodeScriptNum (pack17 g) :: encodeScriptNum (pack17 acc) :: rest ∧
        sout = encodeScriptNum (pack17 g) :: encodeScriptNum (pack17 (EF3.mul fac acc)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, acc, g, z, rest, hacc, hg, hz, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hgzC : (EF3.mul g z).canonical := mv2_ef3_mul_canon g z
  have hpAcc := pack17_packedBound acc hacc
  have hpG := pack17_packedBound g hg
  have hpZ := pack17_packedBound z hz
  have hpGZ := pack17_packedBound (EF3.mul g z) hgzC
  have h1P : PNat < 128 * 256 ^ 16 := by decide
  have h2P : 2 * PNat < 128 * 256 ^ 16 := by decide
  have hPpk : PackedBound (2 * PNat) P_PACKED := by
    refine ⟨PNat, PNat, PNat, by decide, by decide, by decide, ?_⟩
    unfold P_PACKED
    have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
    have hPeq : P = Int.ofNat PNat := by decide
    rw [hB1, hB2, hPeq]
    change _ = Int.ofNat (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat))
    simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul]
    have h1 : (PNat : Int) * (256 ^ 17 : Nat) = (256 ^ 17 : Nat) * PNat := Int.mul_comm _ _
    have h2 : (PNat : Int) * ((256 ^ 17 : Nat) * (256 ^ 17 : Nat)) = (256 ^ 17 : Nat) * ((256 ^ 17 : Nat) * PNat) := by
      rw [Int.mul_comm, Int.mul_assoc]
    omega
  -- Check `pack17 (g * z) - pack17 z + P_PACKED + 1` is `PackedBound (2 * PNat)` and unpacks to `fac`
  let r0 := (EF3.mul g z).c0.toNat + PNat + 1 - z.c0.toNat
  let r1 := (EF3.mul g z).c1.toNat + PNat - z.c1.toNat
  let r2 := (EF3.mul g z).c2.toNat + PNat - z.c2.toNat
  have hz0 := fpCanon_toNat_lt hz.1; have hz1 := fpCanon_toNat_lt hz.2.1; have hz2 := fpCanon_toNat_lt hz.2.2
  have hg0 := fpCanon_toNat_lt hgzC.1; have hg1 := fpCanon_toNat_lt hgzC.2.1; have hg2 := fpCanon_toNat_lt hgzC.2.2
  have hPpos : 0 < PNat := by decide
  have hfacEq : pack17 (EF3.mul g z) - pack17 z + P_PACKED + 1 =
      Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) := by
    unfold pack17 P_PACKED
    have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
    have hPeq : P = Int.ofNat PNat := by decide
    rw [hB1, hB2, hPeq,
        ← ofNat_toNat_eq hz.1.1, ← ofNat_toNat_eq hz.2.1.1, ← ofNat_toNat_eq hz.2.2.1,
        ← ofNat_toNat_eq hgzC.1.1, ← ofNat_toNat_eq hgzC.2.1.1, ← ofNat_toNat_eq hgzC.2.2.1]
    have hnat : ∀ (B a0 a1 a2 b0 b1 b2 q : Nat), b0 < q → b1 < q → b2 < q →
        (a0 + q + 1 - b0) + B * ((a1 + q - b1) + B * (a2 + q - b2)) + (b0 + b1 * B + b2 * (B * B)) =
        (a0 + a1 * B + a2 * (B * B)) + (q + q * B + q * (B * B)) + 1 := by
      intro B a0 a1 a2 b0 b1 b2 q hb0 hb1 hb2
      have e0 : a0 + q + 1 - b0 + b0 = a0 + q + 1 := by omega
      have e1 : a1 + q - b1 + b1 = a1 + q := by omega
      have e2 : a2 + q - b2 + b2 = a2 + q := by omega
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      have s1 : B * (a1 + q - b1) = (a1 + q - b1) * B := Nat.mul_comm _ _
      have s2 : B * (B * (a2 + q - b2)) = (a2 + q - b2) * (B * B) := by rw [← Nat.mul_assoc, Nat.mul_comm]
      rw [s1, s2]
      have g1 : (a1 + q - b1) * B + b1 * B = (a1 + q) * B := by rw [← Nat.add_mul, e1]
      have g2 : (a2 + q - b2) * (B * B) + b2 * (B * B) = (a2 + q) * (B * B) := by rw [← Nat.add_mul, e2]
      rw [Nat.add_mul] at g1 g2; omega
    have hcast := congrArg Int.ofNat (hnat (256 ^ 17) (EF3.mul g z).c0.toNat (EF3.mul g z).c1.toNat (EF3.mul g z).c2.toNat
      z.c0.toNat z.c1.toNat z.c2.toNat PNat hz0 hz1 hz2)
    simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul] at hcast ⊢
    omega
  have hfacBd : PackedBound (4 * PNat) (pack17 (EF3.mul g z) - pack17 z + P_PACKED + 1) :=
    ⟨r0, r1, r2, by dsimp [r0]; omega, by dsimp [r1]; omega, by dsimp [r2]; omega, hfacEq⟩
  have h4P : 4 * PNat < 128 * 256 ^ 16 := by decide
  have hmidBd : PackedBound (2 * PNat) (pack17 (EF3.mul g z) - pack17 z + P_PACKED) := by
    refine ⟨(EF3.mul g z).c0.toNat + PNat - z.c0.toNat, r1, r2, by omega, by dsimp [r1]; omega, by dsimp [r2]; omega, ?_⟩
    have h1 : pack17 (EF3.mul g z) - pack17 z + P_PACKED =
        (pack17 (EF3.mul g z) - pack17 z + P_PACKED + 1) - 1 := (Int.add_sub_cancel _ 1).symm
    rw [h1, hfacEq]; dsimp [r0]
    have hnat : ((EF3.mul g z).c0.toNat + PNat - z.c0.toNat) + 1 =
        (EF3.mul g z).c0.toNat + PNat + 1 - z.c0.toNat := by omega
    rw [← hnat]
    have hstep : ∀ (a0 hi : Nat), Int.ofNat (a0 + 1 + hi) - 1 = Int.ofNat (a0 + hi) := by
      intro a0 hi; simp only [Int.ofNat_eq_coe, Int.natCast_add]; omega
    exact hstep _ _
  have hsubFits : FitsNum (pack17 (EF3.mul g z) - pack17 z) := by
    rcases hpGZ with ⟨g0, g1, g2, hg0', hg1', hg2', hgzE⟩
    rcases hpZ with ⟨z0, z1, z2, hz0', hz1', hz2', hzE⟩
    have hlt51 : ∀ x0 x1 x2 : Nat, x0 < PNat → x1 < PNat → x2 < PNat →
        x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2) < 256 ^ 51 := fun x0 x1 x2 hx0 hx1 hx2 => by
      have hPlt : PNat < 256 ^ 17 := by decide
      have hpow : 256 ^ 51 = 256 ^ 17 * (256 ^ 17 * 256 ^ 17) := by rw [← Nat.pow_add, ← Nat.pow_add]
      rw [hpow]
      have h1' : x1 + 256 ^ 17 * x2 + 1 ≤ 256 ^ 17 * 256 ^ 17 := by
        have := Nat.mul_le_mul_left (256 ^ 17) (Nat.lt_trans hx2 hPlt); rw [Nat.mul_succ] at this; omega
      have h2' : 256 ^ 17 * (x1 + 256 ^ 17 * x2 + 1) ≤ 256 ^ 17 * (256 ^ 17 * 256 ^ 17) := Nat.mul_le_mul_left _ h1'
      rw [Nat.mul_succ] at h2'; omega
    have h1' := hlt51 g0 g1 g2 hg0' hg1' hg2'
    have h2' := hlt51 z0 z1 z2 hz0' hz1' hz2'
    have hsubNat : ∀ (a b M : Nat), a < M → b < M → (Int.ofNat a - Int.ofNat b).natAbs < M := by
      intro a b M ha hb
      by_cases hle : b ≤ a
      · have : Int.ofNat a - Int.ofNat b = Int.ofNat (a - b) := by
          simp only [Int.ofNat_eq_coe]; exact (Int.natCast_sub hle).symm
        rw [this]; change a - b < M; omega
      · have hle2 : a ≤ b := Nat.le_of_not_le hle
        have : Int.ofNat a - Int.ofNat b = -Int.ofNat (b - a) := by
          have h := Int.natCast_sub hle2
          simp only [Int.ofNat_eq_coe] at h ⊢; omega
        rw [this, Int.natAbs_neg]; change b - a < M; omega
    have hlt : (pack17 (EF3.mul g z) - pack17 z).natAbs < 256 ^ 51 := by
      rw [hgzE, hzE]; exact hsubNat _ _ (256 ^ 51) h1' h2'
    exact fitsNum_of_natAbs_lt _ 51 (by decide) hlt
  have hfacUnp : unpack17 (pack17 (EF3.mul g z) - pack17 z + P_PACKED + 1) =
      EF3.add (ef3OneMinus z) (EF3.mul g z) := by
    have h4Plt : 4 * PNat < 256 ^ 17 := by decide
    rw [hfacEq, unpack17_of_packed (by dsimp [r0]; omega) (by dsimp [r1]; omega) (by dsimp [r2]; omega)]
    unfold ef3OneMinus EF3.add EF3.sub EF3.one fAdd fSub
    simp only [EF3.mk.injEq]
    have hPeq : P = (PNat : Int) := by decide
    have h0e : Int.ofNat r0 = (EF3.mul g z).c0 + P + 1 - z.c0 := by
      dsimp [r0]
      have hsub := Int.natCast_sub (by omega : z.c0.toNat ≤ (EF3.mul g z).c0.toNat + PNat + 1)
      simp only [Int.ofNat_eq_coe] at hsub ⊢
      rw [hsub, Int.natCast_add, Int.natCast_add, Int.toNat_of_nonneg hz.1.1, Int.toNat_of_nonneg hgzC.1.1, ← hPeq]; rfl
    have h1e : Int.ofNat r1 = (EF3.mul g z).c1 + P - z.c1 := by
      dsimp [r1]
      have hsub := Int.natCast_sub (by omega : z.c1.toNat ≤ (EF3.mul g z).c1.toNat + PNat)
      simp only [Int.ofNat_eq_coe] at hsub ⊢
      rw [hsub, Int.natCast_add, Int.toNat_of_nonneg hz.2.1.1, Int.toNat_of_nonneg hgzC.2.1.1, ← hPeq]
    have h2e : Int.ofNat r2 = (EF3.mul g z).c2 + P - z.c2 := by
      dsimp [r2]
      have hsub := Int.natCast_sub (by omega : z.c2.toNat ≤ (EF3.mul g z).c2.toNat + PNat)
      simp only [Int.ofNat_eq_coe] at hsub ⊢
      rw [hsub, Int.natCast_add, Int.toNat_of_nonneg hz.2.2.1, Int.toNat_of_nonneg hgzC.2.2.1, ← hPeq]
    rw [h0e, h1e, h2e]
    refine ⟨?_, ?_, ?_⟩
    · rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; omega
    · rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; omega
    · rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; omega
  have hlk36 := mv3_lk_small htbl 3 0x03 mv3FnBody_36 (mv3_enc_small 3 (by decide) (by decide)) mv3FnLookup_36
  have hlk56 := mv3_lk_small htbl 14 0x0e mv3FnBody_56 (mv3_enc_small 14 (by decide) (by decide)) mv3FnLookup_56
  apply rt_cast_cost (c1 := 1+(1+(1+34+(1+(1+(1+(1+1+(1+(1+(1+(1+(1+34+(1+0))))))))))))) (by decide)
  apply rt_2dup hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn36_MULE_PK hact (by decide) rfl hlk36 decode_mv3FnBody_36
    ⟨hcfg, rfl, rfl, rfl, g, z,
     encodeScriptNum (pack17 z) :: encodeScriptNum (pack17 g) :: encodeScriptNum (pack17 acc) :: rest,
     hg, hz, rfl, rfl⟩
  apply rt_swap hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl
    (mv3_fitsNum_packedBound h1P hpGZ) (mv3_fitsNum_packedBound h1P hpZ) hsubFits
  apply rt_smallInt 14 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn56_P_PK hact (by decide) rfl hlk56 decode_mv3FnBody_56 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl
    hsubFits (mv3_fitsNum_packedBound h2P hPpk) (mv3_fitsNum_packedBound h2P hmidBd)
  apply rt_1add hcfg hact (by decide) rfl
    (mv3_fitsNum_packedBound h2P hmidBd) (mv3_fitsNum_packedBound h4P hfacBd)
  apply rt_rot hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn36_MULE_PK_unred4P1P hact (by decide) rfl hlk36 decode_mv3FnBody_36
    ⟨hcfg, rfl, rfl, rfl,
     pack17 (EF3.mul g z) - pack17 z + P_PACKED + 1, pack17 acc,
     encodeScriptNum (pack17 g) :: rest,
     hfacBd, hpAcc, rfl,
     by rw [hfacUnp, unpack17_pack17 acc hacc]⟩
  apply rt_swap hact (by decide) rfl
  exact runsTo_refl _

end CashVM.MiniVmV3Cert
