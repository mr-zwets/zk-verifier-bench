import CashVM.MiniVmV2CertHelpers

/-!
# CashVM.MiniVmV2CertAirMacros

Certifies all **9 MiniVM AIR helper macros** (`fn22, fn28, fn32, fn42, fn43, fn50, fn53, fn56, fn57`)
of shipped `minivm-v2/code/blob1.hex` (advancing direct certification from `64 / 83` to **`73 / 83`**):
- `fn22` (`AIR_GET_RES_PICK`, 13 B): read `EF3` + `col[29]` (`res`) + pick `col`
- `fn28` (`AIR_ACC_ISZOP`, 18 B): `ACC_STEP` + read `isOp[7] + isOp[8]` (`isZop`)
- `fn32` (`AIR_GET_RES_SUB_VALDST`, 13 B): `fn22` + subtract `col[27]` (`valDst`) + pick `col`
- `fn42` (`AIR_SUB_IMM_MUL_ADD`, 13 B): read `col[26]` (`imm`), `SUBE`, `MULE`, `ADDE`, pick `10`
- `fn43` (`AIR_SUB_VALSRC_MUL_ADD`, 13 B): read `col[28]` (`valSrc`), `SUBE`, `MULE`, `ADDE`, pick `10`
- `fn50` (`AIR_MUL_ACC_ISOP11_AUX`, 19 B): `MULE` + `ACC_STEP` + read `isOp[11]` & `col[30]` (`aux`)
- `fn53` (`AIR_ACC_OP32`, 23 B): `ACC_STEP` + read `col[19] * col[18]` (`op32`) + pick `col`
- `fn56` (`AIR_HORNER_BIT`, 31 B): `BEGIN..UNTIL` binary bit-packing `∑ 2^k * b_k` in `EF3`
- `fn57` (`AIR_STATE_LOOP`, 44 B): 4-register `BEGIN..UNTIL` boundary loop `acc := acc * α + (col[k] - state[k])`

**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV2Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec

/-! ## Shared Byte/Int Helpers -/

private theorem mv2_b0_eq : ByteArray.empty = encodeScriptNum 0 := rfl
private theorem mv2_b18_eq : ByteArray.mk #[0x12] = encodeScriptNum (Int.ofNat 18) := by
  symm; exact encodeScriptNum_of_pos_bytes 18 [0x12] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv2_b21_eq : ByteArray.mk #[0x15] = encodeScriptNum (Int.ofNat 21) := by
  symm; exact encodeScriptNum_of_pos_bytes 21 [0x15] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv2_b24_eq : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) := by
  symm; exact encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv2_b27_eq : ByteArray.mk #[0x1b] = encodeScriptNum (Int.ofNat 27) := by
  symm; exact encodeScriptNum_of_pos_bytes 27 [0x1b] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv2_b96_eq : ByteArray.mk #[0x60] = encodeScriptNum (Int.ofNat 96) := by
  symm; exact encodeScriptNum_of_pos_bytes 96 [0x60] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv2_b168_eq : ByteArray.mk #[0xa8, 0x00] = encodeScriptNum (Int.ofNat 168) := by
  symm; exact encodeScriptNum_of_pos_bytes 168 [0xa8] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv2_b192_eq : ByteArray.mk #[0xc0, 0x00] = encodeScriptNum (Int.ofNat 192) := by
  symm; exact encodeScriptNum_of_pos_bytes 192 [0xc0] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv2_b264_eq : ByteArray.mk #[0x08, 0x01] = encodeScriptNum (Int.ofNat 264) := by
  symm; exact encodeScriptNum_of_pos_bytes 264 [0x08, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv2_b432_eq : ByteArray.mk #[0xb0, 0x01] = encodeScriptNum (Int.ofNat 432) := by
  symm; exact encodeScriptNum_of_pos_bytes 432 [0xb0, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv2_b456_eq : ByteArray.mk #[0xc8, 0x01] = encodeScriptNum (Int.ofNat 456) := by
  symm; exact encodeScriptNum_of_pos_bytes 456 [0xc8, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv2_b624_eq : ByteArray.mk #[0x70, 0x02] = encodeScriptNum (Int.ofNat 624) := by
  symm; exact encodeScriptNum_of_pos_bytes 624 [0x70, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv2_b648_eq : ByteArray.mk #[0x88, 0x02] = encodeScriptNum (Int.ofNat 648) := by
  symm; exact encodeScriptNum_of_pos_bytes 648 [0x88, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv2_b672_eq : ByteArray.mk #[0xa0, 0x02] = encodeScriptNum (Int.ofNat 672) := by
  symm; exact encodeScriptNum_of_pos_bytes 672 [0xa0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv2_b696_eq : ByteArray.mk #[0xb8, 0x02] = encodeScriptNum (Int.ofNat 696) := by
  symm; exact encodeScriptNum_of_pos_bytes 696 [0xb8, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mv2_b720_eq : ByteArray.mk #[0xd0, 0x02] = encodeScriptNum (Int.ofNat 720) := by
  symm; exact encodeScriptNum_of_pos_bytes 720 [0xd0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem lk_small {fn : List (ByteArray × ByteArray)} (htbl : HasMiniVmV2Table fn)
    (n : Nat) (b : UInt8) (body : ByteArray)
    (he : encodeScriptNum (Int.ofNat n) = ByteArray.mk #[b])
    (hlk : fnLookup miniVmV2_fnTable (ByteArray.mk #[b]) = some body) :
    fnLookup fn (encodeScriptNum (Int.ofNat n)) = some body := by
  rw [he]; exact mv2FnLookup_of_hasTable htbl hlk

private theorem enc_small (n : Nat) (hn1 : 1 ≤ n) (hn16 : n ≤ 16) :
    encodeScriptNum (Int.ofNat n) = ByteArray.mk #[UInt8.ofNat n] := by
  apply encodeScriptNum_of_pos_bytes n [UInt8.ofNat n] (ByteArray.mk #[UInt8.ofNat n])
  all_goals
    have hc : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
              n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-! ## Section 1: `fn22` (`AIR_GET_RES_PICK`, 13 B, 9 ops) -/

def mv2FnOps_22 : Array Opcode :=
  #[.push .op0 ByteArray.empty, .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x18]), .opPick,
    .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .push .op0 ByteArray.empty, .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick]

theorem decode_mv2FnBody_22 : decodeBytecode mv2FnBody_22 = some mv2FnOps_22 :=
  decode_of_list_eq mv2FnBody_22 mv2FnOps_22 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_mv2_fn22_AIR_GET_RES_PICK :
    FnSpec mv2FnOps_22 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 71 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob col : ByteArray) (off : Nat) (mid : List ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat off) ∧ off + 24 ≤ blob.size ∧ 720 ≤ col.size ∧ mid.length = 21 ∧
        let e1 := decodeEF3_24 (blob.extract off (off + 24))
        let res := decodeEF3_24 (col.extract 696 720)
        sin = encodeScriptNum (Int.ofNat off) :: blob :: (mid ++ col :: rest) ∧
        sout = col :: encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 ::
               encodeScriptNum e1.c2 :: encodeScriptNum e1.c1 :: encodeScriptNum e1.c0 ::
               (mid ++ col :: rest)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, blob, col, off, mid, rest, hoffF, hoffSz, hcolSz, hmidLen, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk0 := mv2FnLookup_of_hasTable htbl mv2FnLookup_0
  let e1 := decodeEF3_24 (blob.extract off (off + 24))
  let res := decodeEF3_24 (col.extract 696 720)
  have hpick24 : (encodeScriptNum e1.c2 :: encodeScriptNum e1.c1 :: encodeScriptNum e1.c0 ::
                  (mid ++ col :: rest))[24]? = some col := by
    change (mid ++ col :: rest)[21]? = some col
    rw [List.getElem?_append_right (by omega), hmidLen]; rfl
  have hpick27 : (encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 ::
                  encodeScriptNum e1.c2 :: encodeScriptNum e1.c1 :: encodeScriptNum e1.c0 ::
                  (mid ++ col :: rest))[27]? = some col := by
    change (mid ++ col :: rest)[21]? = some col
    rw [List.getElem?_append_right (by omega), hmidLen]; rfl
  apply rt_cast_cost (c1 := 1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 0))))))))) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by decide) rfl hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, blob, off, _, hoffF, hoffSz, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv2_b24_eq]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 24 (by decide)) hpick24
  apply rt_push (.direct 2) (ByteArray.mk #[0xb8, 0x02]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv2_b696_eq]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by decide) rfl hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, col, 696, _, fitsNum_small 696 (by decide), by omega, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x1b]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv2_b27_eq]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 27 (by decide)) hpick27
  exact runsTo_refl _

/-! ## Section 2: `fn28` (`AIR_ACC_ISZOP`, 18 B, 14 ops) -/

def mv2FnOps_28 : Array Opcode :=
  #[.opSmallInt 8, .opInvoke, .opSmallInt 7, .opPick,
    .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .push .op0 ByteArray.empty, .opInvoke,
    .opSmallInt 10, .opPick,
    .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push .op0 ByteArray.empty, .opInvoke,
    .opSmallInt 2, .opInvoke]

theorem decode_mv2FnBody_28 : decodeBytecode mv2FnBody_28 = some mv2FnOps_28 :=
  decode_of_list_eq mv2FnBody_28 mv2FnOps_28 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_mv2_fn28_AIR_ACC_ISZOP :
    FnSpec mv2FnOps_28 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 138 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (alpha c : EF3) (x0 x1 x2 : Nat) (isOp : ByteArray) (t0 t1 t2 : ByteArray) (rest : List ByteArray),
        alpha.canonical ∧ c.canonical ∧
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        216 ≤ isOp.size ∧
        let acc : Int := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
        let accEF : EF3 := ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
        let acc' : Int := mulCol17Pk (colsk alpha) accEF + pack17 c
        let op7 := decodeEF3_24 (isOp.extract 168 192)
        let op8 := decodeEF3_24 (isOp.extract 192 216)
        let isZop := EF3.add op7 op8
        FitsNum acc' ∧ op7.canonical ∧ op8.canonical ∧
        sin = encodeScriptNum c.c2 :: encodeScriptNum c.c1 :: encodeScriptNum c.c0 ::
              encodeScriptNum acc ::
              encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
              encodeScriptNum (colsk alpha).1 :: t0 :: t1 :: t2 :: isOp :: rest ∧
        sout = encodeScriptNum isZop.c2 :: encodeScriptNum isZop.c1 :: encodeScriptNum isZop.c0 ::
               encodeScriptNum acc' ::
               encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
               encodeScriptNum (colsk alpha).1 :: t0 :: t1 :: t2 :: isOp :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, alpha, c, x0, x1, x2, isOp, t0, t1, t2, rest,
     halpha, hc, hx0, hx1, hx2, hisOpSz, hacc'F, hop7C, hop8C, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk8 := lk_small htbl 8 0x08 mv2FnBody_8 (enc_small 8 (by decide) (by decide)) mv2FnLookup_8
  have hlk0 := mv2FnLookup_of_hasTable htbl mv2FnLookup_0
  have hlk2 := lk_small htbl 2 0x02 mv2FnBody_2 (enc_small 2 (by decide) (by decide)) mv2FnLookup_2
  apply rt_cast_cost (c1 := 1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + 0)))))))))))))) (by decide)
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn8_ACC_STEP hact (by decide) rfl hlk8 decode_mv2FnBody_8
    ⟨hcfg, htbl, rfl, rfl, rfl, alpha, c, x0, x1, x2, t0 :: t1 :: t2 :: isOp :: rest, halpha, hc, hx0, hx1, hx2, hacc'F, rfl, rfl⟩
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xa8, 0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv2_b168_eq]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by decide) rfl hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, isOp, 168, _, fitsNum_small 168 (by decide), by omega, rfl, rfl⟩
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv2_b192_eq]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by decide) rfl hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, isOp, 192, _, fitsNum_small 192 (by decide), by omega, rfl, rfl⟩
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn2_ADDE hact (by decide) rfl hlk2 decode_mv2FnBody_2
    ⟨hcfg, rfl, rfl, rfl, decodeEF3_24 (isOp.extract 168 192), decodeEF3_24 (isOp.extract 192 216), _, hop7C, hop8C, rfl, rfl⟩
  exact runsTo_refl _

/-! ## Section 3: `fn32` (`AIR_GET_RES_SUB_VALDST`, 13 B, 9 ops) -/

def mv2FnOps_32 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke,
    .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push .op0 ByteArray.empty, .opInvoke,
    .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick]

theorem decode_mv2FnBody_32 : decodeBytecode mv2FnBody_32 = some mv2FnOps_32 :=
  decode_of_list_eq mv2FnBody_32 mv2FnOps_32 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_mv2_fn32_AIR_GET_RES_SUB_VALDST :
    FnSpec mv2FnOps_32 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 135 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob col : ByteArray) (off : Nat) (mid : List ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat off) ∧ off + 24 ≤ blob.size ∧ 720 ≤ col.size ∧ mid.length = 21 ∧
        let e1 := decodeEF3_24 (blob.extract off (off + 24))
        let res := decodeEF3_24 (col.extract 696 720)
        let valDst := decodeEF3_24 (col.extract 648 672)
        let diff := EF3.sub res valDst
        res.canonical ∧ valDst.canonical ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: (mid ++ col :: rest) ∧
        sout = col :: encodeScriptNum diff.c2 :: encodeScriptNum diff.c1 :: encodeScriptNum diff.c0 ::
               encodeScriptNum e1.c2 :: encodeScriptNum e1.c1 :: encodeScriptNum e1.c0 ::
               (mid ++ col :: rest)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, blob, col, off, mid, rest, hoffF, hoffSz, hcolSz, hmidLen, hresC, hvdC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk22 := mv2FnLookup_of_hasTable htbl mv2FnLookup_22
  have hlk0 := mv2FnLookup_of_hasTable htbl mv2FnLookup_0
  have hlk5 := lk_small htbl 5 0x05 mv2FnBody_5 (enc_small 5 (by decide) (by decide)) mv2FnLookup_5
  let e1 := decodeEF3_24 (blob.extract off (off + 24))
  let diff := EF3.sub (decodeEF3_24 (col.extract 696 720)) (decodeEF3_24 (col.extract 648 672))
  have hpick27 : (encodeScriptNum diff.c2 :: encodeScriptNum diff.c1 :: encodeScriptNum diff.c0 ::
                  encodeScriptNum e1.c2 :: encodeScriptNum e1.c1 :: encodeScriptNum e1.c0 ::
                  (mid ++ col :: rest))[27]? = some col := by
    change (mid ++ col :: rest)[21]? = some col
    rw [List.getElem?_append_right (by omega), hmidLen]; rfl
  apply rt_cast_cost (c1 := 1 + (1 + 71 + (1 + (1 + (1 + 31 + (1 + (1 + 24 + (1 + (1 + 0))))))))) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv2_fn22_AIR_GET_RES_PICK hact (by decide) rfl hlk22 decode_mv2FnBody_22
    ⟨hcfg, htbl, rfl, rfl, rfl, blob, col, off, mid, rest, hoffF, hoffSz, hcolSz, hmidLen, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x02]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv2_b648_eq]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by decide) rfl hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, col, 648, _, fitsNum_small 648 (by decide), by omega, rfl, rfl⟩
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn5_SUBE hact (by decide) rfl hlk5 decode_mv2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, decodeEF3_24 (col.extract 696 720), decodeEF3_24 (col.extract 648 672), _, hresC, hvdC, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x1b]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv2_b27_eq]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 27 (by decide)) hpick27
  exact runsTo_refl _

/-! ## Section 4: `fn42` & `fn43` (`AIR_SUB_{IMM,VALSRC}_MUL_ADD`, 13 B each, 11 ops each) -/

def mv2FnOps_42 : Array Opcode :=
  #[.push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .push .op0 ByteArray.empty, .opInvoke,
    .opSmallInt 5, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke,
    .opSmallInt 10, .opPick]

theorem decode_mv2FnBody_42 : decodeBytecode mv2FnBody_42 = some mv2FnOps_42 :=
  decode_of_list_eq mv2FnBody_42 mv2FnOps_42 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_mv2_fn42_AIR_SUB_IMM_MUL_ADD :
    FnSpec mv2FnOps_42 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 128 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (col isOp : ByteArray) (v mulBy acc : EF3) (mid : List ByteArray) (rest : List ByteArray),
        648 ≤ col.size ∧ mid.length = 7 ∧
        let imm := decodeEF3_24 (col.extract 624 648)
        let acc' := EF3.add acc (EF3.mul mulBy (EF3.sub v imm))
        v.canonical ∧ imm.canonical ∧ mulBy.canonical ∧ acc.canonical ∧
        sin = col :: encodeScriptNum v.c2 :: encodeScriptNum v.c1 :: encodeScriptNum v.c0 ::
              encodeScriptNum mulBy.c2 :: encodeScriptNum mulBy.c1 :: encodeScriptNum mulBy.c0 ::
              encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 ::
              (mid ++ isOp :: rest) ∧
        sout = isOp :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 ::
               (mid ++ isOp :: rest)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, col, isOp, v, mulBy, acc, mid, rest, hcolSz, hmidLen, hvC, himmC, hmulC, haccC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk0 := mv2FnLookup_of_hasTable htbl mv2FnLookup_0
  have hlk5 := lk_small htbl 5 0x05 mv2FnBody_5 (enc_small 5 (by decide) (by decide)) mv2FnLookup_5
  have hlk1 := lk_small htbl 1 0x01 mv2FnBody_1 (enc_small 1 (by decide) (by decide)) mv2FnLookup_1
  have hlk2 := lk_small htbl 2 0x02 mv2FnBody_2 (enc_small 2 (by decide) (by decide)) mv2FnLookup_2
  let imm := decodeEF3_24 (col.extract 624 648)
  let acc' := EF3.add acc (EF3.mul mulBy (EF3.sub v imm))
  have hpick10 : (encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 ::
                  (mid ++ isOp :: rest))[10]? = some isOp := by
    change (mid ++ isOp :: rest)[7]? = some isOp
    rw [List.getElem?_append_right (by omega), hmidLen]; rfl
  apply rt_cast_cost (c1 := 1 + (1 + (1 + 31 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + 0))))))))))) (by decide)
  apply rt_push (.direct 2) (ByteArray.mk #[0x70, 0x02]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv2_b624_eq]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by decide) rfl hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, col, 624, _, fitsNum_small 624 (by decide), by omega, rfl, rfl⟩
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn5_SUBE hact (by decide) rfl hlk5 decode_mv2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, v, imm, _, hvC, himmC, rfl, rfl⟩
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn1_MULE hact (by decide) rfl hlk1 decode_mv2FnBody_1
    ⟨hcfg, htbl, rfl, rfl, rfl, mulBy, EF3.sub v imm, _, hmulC, mv2_ef3_sub_canon _ _, rfl, rfl⟩
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn2_ADDE hact (by decide) rfl hlk2 decode_mv2FnBody_2
    ⟨hcfg, rfl, rfl, rfl, acc, EF3.mul mulBy (EF3.sub v imm), _, haccC, mv2_ef3_mul_canon _ _, rfl, rfl⟩
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) hpick10
  exact runsTo_refl _

def mv2FnOps_43 : Array Opcode :=
  #[.push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push .op0 ByteArray.empty, .opInvoke,
    .opSmallInt 5, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke,
    .opSmallInt 10, .opPick]

theorem decode_mv2FnBody_43 : decodeBytecode mv2FnBody_43 = some mv2FnOps_43 :=
  decode_of_list_eq mv2FnBody_43 mv2FnOps_43 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_mv2_fn43_AIR_SUB_VALSRC_MUL_ADD :
    FnSpec mv2FnOps_43 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 128 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (col isOp : ByteArray) (v mulBy acc : EF3) (mid : List ByteArray) (rest : List ByteArray),
        696 ≤ col.size ∧ mid.length = 7 ∧
        let valSrc := decodeEF3_24 (col.extract 672 696)
        let acc' := EF3.add acc (EF3.mul mulBy (EF3.sub v valSrc))
        v.canonical ∧ valSrc.canonical ∧ mulBy.canonical ∧ acc.canonical ∧
        sin = col :: encodeScriptNum v.c2 :: encodeScriptNum v.c1 :: encodeScriptNum v.c0 ::
              encodeScriptNum mulBy.c2 :: encodeScriptNum mulBy.c1 :: encodeScriptNum mulBy.c0 ::
              encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 ::
              (mid ++ isOp :: rest) ∧
        sout = isOp :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 ::
               (mid ++ isOp :: rest)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, col, isOp, v, mulBy, acc, mid, rest, hcolSz, hmidLen, hvC, hvsC, hmulC, haccC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk0 := mv2FnLookup_of_hasTable htbl mv2FnLookup_0
  have hlk5 := lk_small htbl 5 0x05 mv2FnBody_5 (enc_small 5 (by decide) (by decide)) mv2FnLookup_5
  have hlk1 := lk_small htbl 1 0x01 mv2FnBody_1 (enc_small 1 (by decide) (by decide)) mv2FnLookup_1
  have hlk2 := lk_small htbl 2 0x02 mv2FnBody_2 (enc_small 2 (by decide) (by decide)) mv2FnLookup_2
  let valSrc := decodeEF3_24 (col.extract 672 696)
  let acc' := EF3.add acc (EF3.mul mulBy (EF3.sub v valSrc))
  have hpick10 : (encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 ::
                  (mid ++ isOp :: rest))[10]? = some isOp := by
    change (mid ++ isOp :: rest)[7]? = some isOp
    rw [List.getElem?_append_right (by omega), hmidLen]; rfl
  apply rt_cast_cost (c1 := 1 + (1 + (1 + 31 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + 0))))))))))) (by decide)
  apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv2_b672_eq]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by decide) rfl hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, _, fitsNum_small 672 (by decide), by omega, rfl, rfl⟩
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn5_SUBE hact (by decide) rfl hlk5 decode_mv2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, v, valSrc, _, hvC, hvsC, rfl, rfl⟩
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn1_MULE hact (by decide) rfl hlk1 decode_mv2FnBody_1
    ⟨hcfg, htbl, rfl, rfl, rfl, mulBy, EF3.sub v valSrc, _, hmulC, mv2_ef3_sub_canon _ _, rfl, rfl⟩
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn2_ADDE hact (by decide) rfl hlk2 decode_mv2FnBody_2
    ⟨hcfg, rfl, rfl, rfl, acc, EF3.mul mulBy (EF3.sub v valSrc), _, haccC, mv2_ef3_mul_canon _ _, rfl, rfl⟩
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) hpick10
  exact runsTo_refl _

/-! ## Section 5: `fn50` (`AIR_MUL_ACC_ISOP11_AUX`, 19 B, 14 ops) -/

def mv2FnOps_50 : Array Opcode :=
  #[.opSmallInt 1, .opInvoke, .opSmallInt 8, .opInvoke,
    .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .push .op0 ByteArray.empty, .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x15]), .opPick,
    .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .push .op0 ByteArray.empty, .opInvoke]

theorem decode_mv2FnBody_50 : decodeBytecode mv2FnBody_50 = some mv2FnOps_50 :=
  decode_of_list_eq mv2FnBody_50 mv2FnOps_50 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_mv2_fn50_AIR_MUL_ACC_ISOP11_AUX :
    FnSpec mv2FnOps_50 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 168 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (alpha a b : EF3) (x0 x1 x2 : Nat) (isOp col : ByteArray)
        (m0 m1 : List ByteArray) (rest : List ByteArray),
        alpha.canonical ∧ a.canonical ∧ b.canonical ∧
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        288 ≤ isOp.size ∧ 744 ≤ col.size ∧ m0.length = 3 ∧ m1.length = 10 ∧
        let acc : Int := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
        let accEF : EF3 := ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
        let prod := EF3.mul a b
        let acc' : Int := mulCol17Pk (colsk alpha) accEF + pack17 prod
        let op11 := decodeEF3_24 (isOp.extract 264 288)
        let aux := decodeEF3_24 (col.extract 720 744)
        FitsNum acc' ∧
        let tail := m0 ++ isOp :: (m1 ++ col :: rest)
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 ::
              encodeScriptNum acc ::
              encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
              encodeScriptNum (colsk alpha).1 :: tail ∧
        sout = encodeScriptNum aux.c2 :: encodeScriptNum aux.c1 :: encodeScriptNum aux.c0 ::
               encodeScriptNum op11.c2 :: encodeScriptNum op11.c1 :: encodeScriptNum op11.c0 ::
               encodeScriptNum acc' ::
               encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
               encodeScriptNum (colsk alpha).1 :: tail) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, alpha, a, b, x0, x1, x2, isOp, col, m0, m1, rest,
     halpha, ha, hb, hx0, hx1, hx2, hisSz, hcolSz, hm0, hm1, hacc'F, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk1 := lk_small htbl 1 0x01 mv2FnBody_1 (enc_small 1 (by decide) (by decide)) mv2FnLookup_1
  have hlk8 := lk_small htbl 8 0x08 mv2FnBody_8 (enc_small 8 (by decide) (by decide)) mv2FnLookup_8
  have hlk0 := mv2FnLookup_of_hasTable htbl mv2FnLookup_0
  let accEF : EF3 := ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
  let acc' : Int := mulCol17Pk (colsk alpha) accEF + pack17 (EF3.mul a b)
  let op11 := decodeEF3_24 (isOp.extract 264 288)
  let tail := m0 ++ isOp :: (m1 ++ col :: rest)
  have hpick7 : (encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: tail)[7]? = some isOp := by
    change (m0 ++ isOp :: (m1 ++ col :: rest))[3]? = some isOp
    rw [List.getElem?_append_right (by omega), hm0]; rfl
  have hpick21 : (encodeScriptNum op11.c2 :: encodeScriptNum op11.c1 :: encodeScriptNum op11.c0 ::
                  encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                  encodeScriptNum (colsk alpha).1 :: tail)[21]? = some col := by
    change (m0 ++ isOp :: (m1 ++ col :: rest))[14]? = some col
    rw [List.getElem?_append_right (by omega), hm0]
    change (m1 ++ col :: rest)[10]? = some col
    rw [List.getElem?_append_right (by omega), hm1]; rfl
  apply rt_cast_cost (c1 := 1 + (1 + 46 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + 0)))))))))))))) (by decide)
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn1_MULE hact (by decide) rfl hlk1 decode_mv2FnBody_1
    ⟨hcfg, htbl, rfl, rfl, rfl, a, b, _, ha, hb, rfl, rfl⟩
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn8_ACC_STEP hact (by decide) rfl hlk8 decode_mv2FnBody_8
    ⟨hcfg, htbl, rfl, rfl, rfl, alpha, EF3.mul a b, x0, x1, x2, tail, halpha, mv2_ef3_mul_canon _ _, hx0, hx1, hx2, hacc'F, rfl, rfl⟩
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) hpick7
  apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x01]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv2_b264_eq]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by decide) rfl hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, isOp, 264, _, fitsNum_small 264 (by decide), by omega, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv2_b21_eq]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 21 (by decide)) hpick21
  apply rt_push (.direct 2) (ByteArray.mk #[0xd0, 0x02]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv2_b720_eq]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by decide) rfl hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, col, 720, _, fitsNum_small 720 (by decide), by omega, rfl, rfl⟩
  exact runsTo_refl _

/-! ## Section 6: `fn53` (`AIR_ACC_OP32`, 23 B, 16 ops) -/

def mv2FnOps_53 : Array Opcode :=
  #[.opSmallInt 8, .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x12]), .opPick,
    .push (.direct 2) (ByteArray.mk #[0xc8, 0x01]), .push .op0 ByteArray.empty, .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x15]), .opPick,
    .push (.direct 2) (ByteArray.mk #[0xb0, 0x01]), .push .op0 ByteArray.empty, .opInvoke,
    .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick]

theorem decode_mv2FnBody_53 : decodeBytecode mv2FnBody_53 = some mv2FnOps_53 :=
  decode_of_list_eq mv2FnBody_53 mv2FnOps_53 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_mv2_fn53_AIR_ACC_OP32 :
    FnSpec mv2FnOps_53 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 170 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (alpha c : EF3) (x0 x1 x2 : Nat) (col : ByteArray) (mid : List ByteArray) (rest : List ByteArray),
        alpha.canonical ∧ c.canonical ∧
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        480 ≤ col.size ∧ mid.length = 14 ∧
        let acc : Int := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
        let accEF : EF3 := ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
        let acc' : Int := mulCol17Pk (colsk alpha) accEF + pack17 c
        let c19 := decodeEF3_24 (col.extract 456 480)
        let c18 := decodeEF3_24 (col.extract 432 456)
        let op32 := EF3.mul c19 c18
        FitsNum acc' ∧ c19.canonical ∧ c18.canonical ∧
        sin = encodeScriptNum c.c2 :: encodeScriptNum c.c1 :: encodeScriptNum c.c0 ::
              encodeScriptNum acc ::
              encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
              encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest) ∧
        sout = col :: encodeScriptNum op32.c2 :: encodeScriptNum op32.c1 :: encodeScriptNum op32.c0 ::
               encodeScriptNum acc' ::
               encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
               encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, alpha, c, x0, x1, x2, col, mid, rest,
     halpha, hc, hx0, hx1, hx2, hcolSz, hmidLen, hacc'F, hc19C, hc18C, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk8 := lk_small htbl 8 0x08 mv2FnBody_8 (enc_small 8 (by decide) (by decide)) mv2FnLookup_8
  have hlk0 := mv2FnLookup_of_hasTable htbl mv2FnLookup_0
  have hlk1 := lk_small htbl 1 0x01 mv2FnBody_1 (enc_small 1 (by decide) (by decide)) mv2FnLookup_1
  let accEF : EF3 := ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
  let acc' : Int := mulCol17Pk (colsk alpha) accEF + pack17 c
  let c19 := decodeEF3_24 (col.extract 456 480)
  let c18 := decodeEF3_24 (col.extract 432 456)
  let op32 := EF3.mul c19 c18
  have hpick18 : (encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                  encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest))[18]? = some col := by
    change (mid ++ col :: rest)[14]? = some col
    rw [List.getElem?_append_right (by omega), hmidLen]; rfl
  have hpick21a : (encodeScriptNum c19.c2 :: encodeScriptNum c19.c1 :: encodeScriptNum c19.c0 ::
                   encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                   encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest))[21]? = some col := by
    change (mid ++ col :: rest)[14]? = some col
    rw [List.getElem?_append_right (by omega), hmidLen]; rfl
  have hpick21b : (encodeScriptNum op32.c2 :: encodeScriptNum op32.c1 :: encodeScriptNum op32.c0 ::
                   encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                   encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest))[21]? = some col := by
    change (mid ++ col :: rest)[14]? = some col
    rw [List.getElem?_append_right (by omega), hmidLen]; rfl
  apply rt_cast_cost (c1 := 1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 0)))))))))))))))) (by decide)
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn8_ACC_STEP hact (by decide) rfl hlk8 decode_mv2FnBody_8
    ⟨hcfg, htbl, rfl, rfl, rfl, alpha, c, x0, x1, x2, mid ++ col :: rest, halpha, hc, hx0, hx1, hx2, hacc'F, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv2_b18_eq]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 18 (by decide)) hpick18
  apply rt_push (.direct 2) (ByteArray.mk #[0xc8, 0x01]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv2_b456_eq]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by decide) rfl hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, col, 456, _, fitsNum_small 456 (by decide), by omega, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv2_b21_eq]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 21 (by decide)) hpick21a
  apply rt_push (.direct 2) (ByteArray.mk #[0xb0, 0x01]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv2_b432_eq]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by decide) rfl hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, col, 432, _, fitsNum_small 432 (by decide), by omega, rfl, rfl⟩
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_mv2_fn1_MULE hact (by decide) rfl hlk1 decode_mv2FnBody_1
    ⟨hcfg, htbl, rfl, rfl, rfl, c19, c18, _, hc19C, hc18C, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv2_b21_eq]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 21 (by decide)) hpick21b
  exact runsTo_refl _

/-! ## Section 7: `fn56` (`AIR_HORNER_BIT`, 31 B, 29 ops) -/

def mv2FnOps_56 : Array Opcode :=
  #[.opSplit, .opDrop, .opToAltStack,
    .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty,
    .opBegin, .opSmallInt 2, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke,
    .opFromAltStack, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit,
    .opSwap, .opToAltStack, .opSmallInt 4, .opInvoke, .opSmallInt 2, .opInvoke,
    .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack, .opUntil,
    .opFromAltStack, .opDrop]

theorem decode_mv2FnBody_56 : decodeBytecode mv2FnBody_56 = some mv2FnOps_56 :=
  decode_of_list_eq mv2FnBody_56 mv2FnOps_56 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- Reverse Horner base-2 evaluation matching `fn56` (`AIR_HORNER_BIT`):
    `hornerBit2 [b_0, ..., b_{n-1}] acc` folds from MSB `b_{n-1}` down to `b_0` via `acc := 2*acc + b_k`. -/
def hornerBit2Aux : List EF3 → EF3 → EF3
  | [], acc => acc
  | b :: bs, acc => hornerBit2Aux bs (EF3.add (EF3.scale acc 2) b)

def hornerBit2Spec (bs : List EF3) : EF3 :=
  hornerBit2Aux bs.reverse EF3.zero

private theorem fn56_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (rest altOut : List ByteArray) :
    ∀ (n : Nat) (buf : ByteArray) (acc : EF3),
      1 ≤ n → n ≤ 32 → buf.size = 24 * n → acc.canonical →
      (∀ i < n, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) →
      RunsTo (73 * n)
        { ops := mv2FnOps_56, ip := 7, codeSep := cs,
          stack := encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: rest,
          altStack := buf :: altOut, controlStack := .loop 6 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_56, ip := 27, codeSep := cs,
          stack := encodeScriptNum (hornerBit2Aux (decodeEF3List buf n).reverse acc).c2 ::
                   encodeScriptNum (hornerBit2Aux (decodeEF3List buf n).reverse acc).c1 ::
                   encodeScriptNum (hornerBit2Aux (decodeEF3List buf n).reverse acc).c0 :: rest,
          altStack := ByteArray.empty :: altOut, controlStack := ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 6 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk18 := mv2FnLookup_of_hasTable htbl mv2FnLookup_18
  have hlk4 := lk_small htbl 4 0x04 mv2FnBody_4 (enc_small 4 (by decide) (by decide)) mv2FnLookup_4
  have hlk2 := lk_small htbl 2 0x02 mv2FnBody_2 (enc_small 2 (by decide) (by decide)) mv2FnLookup_2
  intro n
  induction n with
  | zero => intro _ _ h1; omega
  | succ m ih =>
    intro buf acc _ hm hbufSz hacc hbufC
    let pre := buf.extract 0 (24 * m)
    let cur := buf.extract (24 * m) (24 * (m + 1))
    let b := decodeEF3_24 cur
    let acc2 := EF3.scale acc 2
    let acc' := EF3.add acc2 b
    have hpreSz : pre.size = 24 * m := by rw [ba_size_extract _ 0 _ (by omega)]; omega
    have hcurSz : cur.size = 24 := by rw [ba_size_extract _ (24 * m) _ (by omega)]; omega
    have hbC : b.canonical := hbufC m (by omega)
    have hacc2C : acc2.canonical := mv2_ef3_scale_canon _ _
    have hacc'C : acc'.canonical := mv2_ef3_add_canon _ _
    have hsubEq : Int.ofNat buf.size - Int.ofNat 24 = Int.ofNat (24 * m) := by
      rw [hbufSz]; simp only [Int.ofNat_eq_natCast]; omega
    have hBody : RunsTo 72
        { ops := mv2FnOps_56, ip := 7, codeSep := cs,
          stack := encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: rest,
          altStack := buf :: altOut, controlStack := .loop 6 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_56, ip := 26, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) ::
                   encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest,
          altStack := pre :: altOut, controlStack := .loop 6 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + 15 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))) (by decide)
      apply rt_smallInt 2 hact1 (by decide) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_mv2_fn18_MULF hact1 (by decide) rfl hlk18 decode_mv2FnBody_18
        ⟨hcfg, rfl, rfl, rfl, acc, 2, rest, hacc, ⟨by decide, by decide⟩, rfl, rfl⟩
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_size hact1 (by decide) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      rw [mv2_b24_eq]
      apply rt_sub hcfg hact1 (by decide) rfl (fitsNum_small buf.size (by omega)) (fitsNum_small 24 (by decide))
        (by rw [hsubEq]; exact fitsNum_small (24 * m) (by omega))
      rw [hsubEq]
      apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small (24 * m) (by omega)) (by omega)
      rw [hbufSz]
      apply rt_swap hact1 (by decide) rfl
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_smallInt 4 hact1 (by decide) rfl
      apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by decide) rfl hlk4 decode_mv2FnBody_4
        ⟨hcfg, htbl, rfl, rfl, rfl, cur, _, hcurSz, rfl, rfl⟩
      apply rt_smallInt 2 hact1 (by decide) rfl
      apply rt_invoke cert_mv2_fn2_ADDE hact1 (by decide) rfl hlk2 decode_mv2FnBody_2
        ⟨hcfg, rfl, rfl, rfl, acc2, b, rest, hacc2C, hbC, rfl, rfl⟩
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_size hact1 (by decide) rfl
      have hpreSz' : (buf.extract 0 (24 * m)).data.size = 24 * m := hpreSz
      rw [hpreSz']
      apply rt_not hcfg hact1 (by decide) rfl (fitsNum_small (24 * m) (by omega))
      apply rt_swap hact1 (by decide) rfl
      apply rt_toAlt hact1 (by decide) rfl
      exact runsTo_refl _
    have hlistEq : (decodeEF3List buf (m + 1)).reverse = b :: (decodeEF3List pre m).reverse := by
      simp only [decodeEF3List, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      congr 1
      dsimp only [pre]
      rw [mv2_decodeEF3List_extract_prefix buf m m (Nat.le_refl _) (by omega)]
    rw [hlistEq]; simp only [hornerBit2Aux]
    cases m with
    | zero =>
      have hpreE : pre = ByteArray.empty := by
        apply ba_ext; apply Array.ext
        · change pre.size = 0; rw [hpreSz]
        · intro i hi; change i < pre.size at hi; omega
      have hcond : (Int.ofNat (24 * 0) == 0) = true := rfl
      rw [hcond, hpreE] at hBody
      have hExit := runsTo_until_exit
        { ops := mv2FnOps_56, ip := 26, codeSep := cs,
          stack := encodeScriptNum 1 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest,
          altStack := ByteArray.empty :: altOut, controlStack := .loop 6 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        6 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp; decide) rfl rfl rfl mv2_toBool_one
      exact rt_cast_cost (by omega) (runsTo_trans hBody hExit)
    | succ m' =>
      have hcond : (Int.ofNat (24 * (m' + 1)) == 0) = false := by simp [BEq.beq]; omega
      rw [hcond] at hBody
      have hCont := runsTo_until_continue
        { ops := mv2FnOps_56, ip := 26, codeSep := cs,
          stack := encodeScriptNum 0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest,
          altStack := pre :: altOut, controlStack := .loop 6 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        6 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp; decide) rfl rfl rfl mv2_toBool_zero
      have hpreC : ∀ i < m' + 1, (decodeEF3_24 (pre.extract (24 * i) (24 * (i + 1)))).canonical := by
        intro i hi
        have hex := ba_extract_extract buf 0 (24 * (m' + 1)) (24 * i) 24 (by omega) (by omega)
        rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 0 + 24 * i = 24 * i by omega] at hex
        dsimp only [pre]; rw [hex]; exact hbufC i (by omega)
      have hrec := ih pre acc' (by omega) (by omega) hpreSz hacc'C hpreC
      exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hrec)

theorem cert_mv2_fn56_AIR_HORNER_BIT :
    FnSpec mv2FnOps_56 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (blob : ByteArray) (rest : List ByteArray),
        1 ≤ n ∧ n ≤ 32 ∧ 24 * n ≤ blob.size ∧
        (∀ i < n, (decodeEF3_24 (blob.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        let res := hornerBit2Spec (decodeEF3List (blob.extract 0 (24 * n)) n)
        cost = 9 + 73 * n ∧
        sin = encodeScriptNum (Int.ofNat (24 * n)) :: blob :: rest ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, n, blob, rest, hn1, hn32, hsz, hcan, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  let buf := blob.extract 0 (24 * n)
  have hbufSz : buf.size = 24 * n := by rw [ba_size_extract _ 0 _ (by omega)]; omega
  have hbufC : ∀ i < n, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical := by
    intro i hi
    have hex := ba_extract_extract blob 0 (24 * n) (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 0 + 24 * i = 24 * i by omega] at hex
    dsimp only [buf]; rw [hex]; exact hcan i hi
  have hzC : EF3.zero.canonical := mv2_ef3_zero_canon
  have hPre : RunsTo 7
      { ops := mv2FnOps_56, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (24 * n)) :: blob :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_56, ip := 7, codeSep := cs,
        stack := encodeScriptNum EF3.zero.c2 :: encodeScriptNum EF3.zero.c1 :: encodeScriptNum EF3.zero.c0 :: rest,
        altStack := buf :: altOut, controlStack := .loop 6 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) (by decide)
    apply rt_split hcfg hact (by decide) rfl (fitsNum_small (24 * n) (by omega)) (by omega)
    apply rt_drop hact (by decide) rfl
    apply rt_toAlt hact (by decide) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
    exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
  have hLoop := fn56_loop tx idx cfg fnOut hcfg htbl cs ctrl hact rest altOut n buf EF3.zero hn1 hn32 hbufSz hzC hbufC
  have hPost : RunsTo 2
      { ops := mv2FnOps_56, ip := 27, codeSep := cs,
        stack := encodeScriptNum (hornerBit2Spec (decodeEF3List buf n)).c2 ::
                 encodeScriptNum (hornerBit2Spec (decodeEF3List buf n)).c1 ::
                 encodeScriptNum (hornerBit2Spec (decodeEF3List buf n)).c0 :: rest,
        altStack := ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_56, ip := mv2FnOps_56.size, codeSep := cs,
        stack := encodeScriptNum (hornerBit2Spec (decodeEF3List buf n)).c2 ::
                 encodeScriptNum (hornerBit2Spec (decodeEF3List buf n)).c1 ::
                 encodeScriptNum (hornerBit2Spec (decodeEF3List buf n)).c0 :: rest,
        altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_fromAlt hact (by decide) rfl
    apply rt_drop hact (by decide) rfl
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

/-! ## Section 8: `fn57` (`AIR_STATE_LOOP`, 44 B, 40 ops) -/

def mv2FnOps_57 : Array Opcode :=
  #[.opPick, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick,
    .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opDrop, .opToAltStack,
    .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack,
    .opSmallInt 4, .opInvoke,
    .opFromAltStack, .opFromAltStack, .opSmallInt 8, .opSplit, .opToAltStack, .opSwap, .opToAltStack,
    .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num,
    .push .op0 ByteArray.empty, .push .op0 ByteArray.empty,
    .opSmallInt 5, .opInvoke, .opSmallInt 8, .opInvoke,
    .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack, .opUntil,
    .opFromAltStack, .opDrop, .opFromAltStack]

set_option maxRecDepth 20000 in
theorem decode_mv2FnBody_57 : decodeBytecode mv2FnBody_57 = some mv2FnOps_57 :=
  decode_of_list_eq mv2FnBody_57 mv2FnOps_57 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- One packed-17B Horner accumulation step of `fn57` (`AIR_STATE_LOOP`). -/
noncomputable def airStateStep (alpha : EF3) (colSlice stSlice : ByteArray) (acc : Int) : Int :=
  let c := decodeEF3_24 colSlice
  let s : EF3 := ⟨Int.ofNat (decodeNatLE stSlice.data.toList), 0, 0⟩
  let accEF := unpack17EF3 acc
  mulCol17Pk (colsk alpha) accEF + pack17 (EF3.sub c s)

/-- `n`-step `AIR_STATE_LOOP` packed accumulator recurrence (used with `n = 4` for `stateIn` and `stateOut`). -/
noncomputable def airStateLoopSpec (alpha : EF3) : Nat → ByteArray → ByteArray → Int → Int
  | 0, _, _, acc => acc
  | k + 1, colBuf, stBuf, acc =>
    let acc' := airStateStep alpha (colBuf.extract 0 24) (stBuf.extract 0 8) acc
    airStateLoopSpec alpha k (colBuf.extract 24 colBuf.size) (stBuf.extract 8 stBuf.size) acc'

private theorem fn57_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (alpha : EF3) (halpha : alpha.canonical)
    (rest altOut : List ByteArray) :
    ∀ (n : Nat) (colBuf stBuf : ByteArray) (acc : Int),
      1 ≤ n → n ≤ 4 → colBuf.size = 24 * n → stBuf.size = 8 * n →
      (∀ i < n, (decodeEF3_24 (colBuf.extract (24 * i) (24 * (i + 1)))).canonical) →
      (∀ i < n, FpCanon (Int.ofNat (decodeNatLE (stBuf.extract (8 * i) (8 * (i + 1))).data.toList))) →
      PackedBound (4 * PNat ^ 2) acc →
      RunsTo (120 * n)
        { ops := mv2FnOps_57, ip := 9, codeSep := cs,
          stack := encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 ::
                   encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := colBuf :: stBuf :: altOut, controlStack := .loop 8 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_57, ip := 37, codeSep := cs,
          stack := encodeScriptNum (airStateLoopSpec alpha n colBuf stBuf acc) ::
                   encodeScriptNum (colsk alpha).2.2 ::
                   encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := ByteArray.empty :: ByteArray.empty :: altOut, controlStack := ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 8 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk4 := lk_small htbl 4 0x04 mv2FnBody_4 (enc_small 4 (by decide) (by decide)) mv2FnLookup_4
  have hlk5 := lk_small htbl 5 0x05 mv2FnBody_5 (enc_small 5 (by decide) (by decide)) mv2FnLookup_5
  have hlk8 := lk_small htbl 8 0x08 mv2FnBody_8 (enc_small 8 (by decide) (by decide)) mv2FnLookup_8
  intro n
  induction n with
  | zero => intro _ _ _ h1; omega
  | succ m ih =>
    intro colBuf stBuf acc _ hm hcolSz hstSz hcolC hstC haccB
    let c0Bs := colBuf.extract 0 24
    let colTail := colBuf.extract 24 colBuf.size
    let s0Bs := stBuf.extract 0 8
    let stTail := stBuf.extract 8 stBuf.size
    have hc0Sz : c0Bs.size = 24 := by rw [ba_size_extract _ 0 24 (by omega)]; omega
    have hcolTailSz : colTail.size = 24 * m := by rw [ba_size_extract _ 24 _ (by omega), hcolSz]; omega
    have hs0Sz : s0Bs.size = 8 := by rw [ba_size_extract _ 0 8 (by omega)]; omega
    have hstTailSz : stTail.size = 8 * m := by rw [ba_size_extract _ 8 _ (by omega), hstSz]; omega
    let c0 := decodeEF3_24 c0Bs
    let sVal := Int.ofNat (decodeNatLE s0Bs.data.toList)
    let sEF : EF3 := ⟨sVal, 0, 0⟩
    have hc0C : c0.canonical := hcolC 0 (by omega)
    have hsValC : FpCanon sVal := hstC 0 (by omega)
    have hsEFC : sEF.canonical := ⟨hsValC, mv2_ef3_zero_canon.2.1, mv2_ef3_zero_canon.2.2⟩
    have hdiffC : (EF3.sub c0 sEF).canonical := mv2_ef3_sub_canon _ _
    obtain ⟨x0, x1, x2, hx0, hx1, hx2, haccEq⟩ := haccB
    have h4p2 : 4 * PNat ^ 2 ≤ 128 * 256 ^ 16 := by decide
    have hx0' : x0 < 128 * 256 ^ 16 := by omega
    have hx1' : x1 < 128 * 256 ^ 16 := by omega
    have hx2' : x2 < 128 * 256 ^ 16 := by omega
    have hunpEq : unpack17EF3 acc = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
      rw [haccEq]; exact unpack17EF3_of_slots x0 x1 x2 hx0' hx1' hx2'
    let acc' := airStateStep alpha c0Bs s0Bs acc
    have hacc'Eq : acc' = mulCol17Pk (colsk alpha) ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ + pack17 (EF3.sub c0 sEF) := by
      unfold acc' airStateStep; rw [hunpEq]
    have hacc'B : PackedBound (4 * PNat ^ 2) acc' := by
      rw [hacc'Eq]
      have hmB := mv2_mulCol17Pk_packedBound alpha _ halpha
        (⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
          ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
          ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩ :
          (⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ : EF3).canonical)
      have hpB : PackedBound PNat (pack17 (EF3.sub c0 sEF)) := pack17_packedBound _ hdiffC
      exact packedBound_mono (by decide) (mv2_packedBound_add hmB hpB)
    have hacc'F : FitsNum acc' := packedBound_fitsNum (by decide) hacc'B
    have hbin2num : decodeScriptNum (s0Bs ++ ByteArray.mk #[0x00]) = sVal := by
      exact decodeScriptNum_append_zeroByte s0Bs
    have hsValF : FitsNum sVal := fitsNum_canon hsValC
    have hBody : RunsTo 119
        { ops := mv2FnOps_57, ip := 9, codeSep := cs,
          stack := encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 ::
                   encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := colBuf :: stBuf :: altOut, controlStack := .loop 8 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_57, ip := 36, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) ::
                   encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 ::
                   encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := colTail :: stTail :: altOut, controlStack := .loop 8 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))))) (by decide)
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      rw [mv2_b24_eq]
      apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 24 (by decide)) (by omega)
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_smallInt 4 hact1 (by decide) rfl
      apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by decide) rfl hlk4 decode_mv2FnBody_4
        ⟨hcfg, htbl, rfl, rfl, rfl, c0Bs, _, hc0Sz, rfl, rfl⟩
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_smallInt 8 hact1 (by decide) rfl
      apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 8 (by decide)) (by omega)
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_swap hact1 (by decide) rfl
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      have hcatSz : (stBuf.extract 0 8 ++ ByteArray.mk #[0x00]).data.size ≤ 10000 := by
        change (s0Bs ++ ByteArray.mk #[0x00]).size ≤ 10000
        rw [mv2_ba_size_append, hs0Sz]; decide
      apply rt_cat hcfg hact1 (by decide) rfl hcatSz
      apply rt_bin2num hcfg hact1 (by decide) rfl hcatSz (by rw [hbin2num]; exact hsValF)
      rw [hbin2num]
      apply rt_push .op0 ByteArray.empty hcfg hact1 (by decide) rfl (by decide) (by decide)
      apply rt_push .op0 ByteArray.empty hcfg hact1 (by decide) rfl (by decide) (by decide)
      apply rt_smallInt 5 hact1 (by decide) rfl
      apply rt_invoke cert_mv2_fn5_SUBE hact1 (by decide) rfl hlk5 decode_mv2FnBody_5
        ⟨hcfg, rfl, rfl, rfl, c0, sEF, _, hc0C, hsEFC, rfl, rfl⟩
      apply rt_smallInt 8 hact1 (by decide) rfl
      apply rt_invoke cert_mv2_fn8_ACC_STEP hact1 (by decide) rfl hlk8 decode_mv2FnBody_8
        ⟨hcfg, htbl, rfl, rfl, rfl, alpha, EF3.sub c0 sEF, x0, x1, x2, rest, halpha, hdiffC, hx0', hx1', hx2',
         by rw [← hacc'Eq]; exact hacc'F, by rw [← haccEq], by rw [← hacc'Eq]⟩
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_size hact1 (by decide) rfl
      have hcolTailSz' : (colBuf.extract 24 colBuf.size).data.size = 24 * m := hcolTailSz
      rw [hcolTailSz']
      apply rt_not hcfg hact1 (by decide) rfl (fitsNum_small (24 * m) (by omega))
      apply rt_swap hact1 (by decide) rfl
      apply rt_toAlt hact1 (by decide) rfl
      exact runsTo_refl _
    simp only [airStateLoopSpec]
    cases m with
    | zero =>
      have hcolE : colTail = ByteArray.empty := by
        apply ba_ext; apply Array.ext
        · change colTail.size = 0; rw [hcolTailSz]
        · intro i hi; change i < colTail.size at hi; omega
      have hstE : stTail = ByteArray.empty := by
        apply ba_ext; apply Array.ext
        · change stTail.size = 0; rw [hstTailSz]
        · intro i hi; change i < stTail.size at hi; omega
      have hcond : (Int.ofNat (24 * 0) == 0) = true := rfl
      rw [hcond, hcolE, hstE] at hBody
      have hExit := runsTo_until_exit
        { ops := mv2FnOps_57, ip := 36, codeSep := cs,
          stack := encodeScriptNum 1 :: encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 ::
                   encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := ByteArray.empty :: ByteArray.empty :: altOut, controlStack := .loop 8 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        8 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp; decide) rfl rfl rfl mv2_toBool_one
      exact rt_cast_cost (by omega) (runsTo_trans hBody hExit)
    | succ m' =>
      have hcond : (Int.ofNat (24 * (m' + 1)) == 0) = false := by simp [BEq.beq]; omega
      rw [hcond] at hBody
      have hCont := runsTo_until_continue
        { ops := mv2FnOps_57, ip := 36, codeSep := cs,
          stack := encodeScriptNum 0 :: encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 ::
                   encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := colTail :: stTail :: altOut, controlStack := .loop 8 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        8 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp; decide) rfl rfl rfl mv2_toBool_zero
      have hcolTailC : ∀ i < m' + 1, (decodeEF3_24 (colTail.extract (24 * i) (24 * (i + 1)))).canonical := by
        intro i hi
        have hex := ba_extract_extract colBuf 24 colBuf.size (24 * i) 24 (by omega) (by omega)
        rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
            show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at hex
        dsimp only [colTail]; rw [hex]; exact hcolC (i + 1) (by omega)
      have hstTailC : ∀ i < m' + 1, FpCanon (Int.ofNat (decodeNatLE (stTail.extract (8 * i) (8 * (i + 1))).data.toList)) := by
        intro i hi
        have hex := ba_extract_extract stBuf 8 stBuf.size (8 * i) 8 (by omega) (by omega)
        rw [show 8 * i + 8 = 8 * (i + 1) by omega, show 8 + 8 * i = 8 * (i + 1) by omega,
            show 8 * (i + 1) + 8 = 8 * (i + 1 + 1) by omega] at hex
        dsimp only [stTail]; rw [hex]; exact hstC (i + 1) (by omega)
      have hrec := ih colTail stTail acc' (by omega) (by omega) hcolTailSz hstTailSz hcolTailC hstTailC hacc'B
      exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hrec)

theorem cert_mv2_fn57_AIR_STATE_LOOP :
    FnSpec mv2FnOps_57 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 492 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (alpha : EF3) (acc : Int) (stPick : Nat) (stBytes col : ByteArray) (mid : List ByteArray) (rest : List ByteArray),
        alpha.canonical ∧ PackedBound (4 * PNat ^ 2) acc ∧ FitsNum (Int.ofNat stPick) ∧
        stBytes.size = 32 ∧ 96 ≤ col.size ∧ mid.length = 14 ∧
        (encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 ::
         encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 ::
         (mid ++ col :: rest))[stPick]? = some stBytes ∧
        (∀ i < 4, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < 4, FpCanon (Int.ofNat (decodeNatLE (stBytes.extract (8 * i) (8 * (i + 1))).data.toList))) ∧
        let acc' := airStateLoopSpec alpha 4 (col.extract 0 96) stBytes acc
        sin = encodeScriptNum (Int.ofNat stPick) :: encodeScriptNum acc ::
              encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
              encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest) ∧
        sout = ByteArray.empty :: encodeScriptNum acc' ::
               encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
               encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, alpha, acc, stPick, stBytes, col, mid, rest,
     halpha, haccB, hstPickF, hstSz, hcolSz, hmidLen, hpickSt, hcolC, hstC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let col96 := col.extract 0 96
  have hcol96Sz : col96.size = 96 := by rw [ba_size_extract _ 0 96 (by omega)]; omega
  have hcol96C : ∀ i < 4, (decodeEF3_24 (col96.extract (24 * i) (24 * (i + 1)))).canonical := by
    intro i hi
    have hex := ba_extract_extract col 0 96 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 0 + 24 * i = 24 * i by omega] at hex
    dsimp only [col96]; rw [hex]; exact hcolC i hi
  have hpick18 : (encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 ::
                  encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 ::
                  (mid ++ col :: rest))[18]? = some col := by
    change (mid ++ col :: rest)[14]? = some col
    rw [List.getElem?_append_right (by omega), hmidLen]; rfl
  have hPre : RunsTo 9
      { ops := mv2FnOps_57, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat stPick) :: encodeScriptNum acc ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest),
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_57, ip := 9, codeSep := cs,
        stack := encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 ::
                 encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest),
        altStack := col96 :: stBytes :: altOut, controlStack := .loop 8 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))) (by decide)
    apply rt_pick hcfg hact (by decide) rfl hstPickF hpickSt
    apply rt_toAlt hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [mv2_b18_eq]
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 18 (by decide)) hpick18
    apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [mv2_b96_eq]
    apply rt_split hcfg hact (by decide) rfl (fitsNum_small 96 (by decide)) (by omega)
    apply rt_drop hact (by decide) rfl
    apply rt_toAlt hact (by decide) rfl
    exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
  have hLoop := fn57_loop tx idx cfg fnOut hcfg htbl cs ctrl hact alpha halpha (mid ++ col :: rest) altOut
    4 col96 stBytes acc (by decide) (by decide) hcol96Sz hstSz hcol96C hstC haccB
  have hPost : RunsTo 3
      { ops := mv2FnOps_57, ip := 37, codeSep := cs,
        stack := encodeScriptNum (airStateLoopSpec alpha 4 col96 stBytes acc) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest),
        altStack := ByteArray.empty :: ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_57, ip := mv2FnOps_57.size, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum (airStateLoopSpec alpha 4 col96 stBytes acc) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest),
        altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_fromAlt hact (by decide) rfl
    apply rt_drop hact (by decide) rfl
    apply rt_fromAlt hact (by decide) rfl
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

end CashVM.MiniVmV2Cert
