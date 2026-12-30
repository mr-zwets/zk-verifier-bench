import CashVM.WhirD13CertKron
import CashVM.WhirD13CertKernels
import CashVM.WhirD13V2CertBase

/-!
# CashVM.WhirD13V2CertArith

Direct zero-`sorry` Lean 4 bytecode certification (Part 2) of **30 Goldilocks / `F_{p³}`
arithmetic, canonical unpacking/packing, and Kronecker-core `OP_DEFINE` functions** extracted
directly from the exact shipped `9,528`-byte `whir-m1-d13-v2/code/blob1.hex`:

- Exact byte-identical reuse from `whir-m1-d13` (8 functions):
  `1` (`ADDE`), `8` (`SUBE`), `31` (`MULF`), `6` (`CANON17`), `40` (`MULE_PK`),
  `19` (`MUL_COL17_PK`), `100` (`MUL_COL17_CANON`), `38` (`MK_POW_ENTRY`).
- Direct & compositional proofs (22 functions):
  `4` (`UNPK_SK`), `0` (`MULE`), `30` (`SQE`), `37` (`MULE_DUP3`),
  `5` (`UNP_EF` + **bidirectional `iff`**), `2` (`PK_EF`), `12` (`UNPF_FAST`),
  `16` (`GET_EF`), `3` (`PICK_GET_EF0`), `34` (`MUL7_MOD_P`), `24` (`ONE_M`),
  `15` (`PICK0_MULE`), `11` (`GET_EF_MULE`), `20` (`PICK0_SUBE`), `21` (`GET_ONE_M_MULE`),
  `25` (`PICK_OFF72_MULE`), `49` (`SWAP_PK24_TO_17`), `50` (`PK24_TO_17_ALT`),
  `39` (`MUL_MOD_P_STEP`), `89` (`MUL2_MOD_P`), `65` (`MUL_MOD_P_5X`),
  `47` (`PACK17_HORNER_PART`).

**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**.
-/

namespace CashVM.WhirD13V2Cert

set_option maxRecDepth 2000

open CashVM
open CashVM.Hoare
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes

/-! ## Section 1: 8 Byte-Identical Core Arithmetic & Kronecker Functions (`1, 8, 31, 6, 40, 19, 100, 38`) -/

theorem v2FnBody_1_eq_d13 : v2FnBody_1 = fnBody_2 := by decide
theorem decode_v2FnBody_1 : decodeBytecode v2FnBody_1 = some fnOps_2 := by
  rw [v2FnBody_1_eq_d13]; exact decode_fnBody_2
theorem v2FnLookup_1 : fnLookup whirD13v2_fnTable (encodeScriptNum 1) = some v2FnBody_1 := by
  rw [show encodeScriptNum 1 = ByteArray.mk #[0x01] from encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl
abbrev cert_v2_fn1_ADDE := @cert_fn2_ADDE

theorem v2FnBody_8_eq_d13 : v2FnBody_8 = fnBody_5 := by decide
theorem decode_v2FnBody_8 : decodeBytecode v2FnBody_8 = some fnOps_5 := by
  rw [v2FnBody_8_eq_d13]; exact decode_fnBody_5
theorem v2FnLookup_8 : fnLookup whirD13v2_fnTable (encodeScriptNum 8) = some v2FnBody_8 := by
  rw [show encodeScriptNum 8 = ByteArray.mk #[0x08] from encodeScriptNum_of_pos_bytes 8 [0x08] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl
abbrev cert_v2_fn8_SUBE := @cert_fn5_SUBE

theorem v2FnBody_31_eq_d13 : v2FnBody_31 = fnBody_29 := by decide
theorem decode_v2FnBody_31 : decodeBytecode v2FnBody_31 = some fnOps_29 := by
  rw [v2FnBody_31_eq_d13]; exact decode_fnBody_29
theorem v2FnLookup_31 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x1f]) = some v2FnBody_31 := rfl
abbrev cert_v2_fn31_MULF := @cert_fn29_MULF

theorem v2FnBody_6_eq_d13 : v2FnBody_6 = fnBody_8 := by decide
theorem decode_v2FnBody_6 : decodeBytecode v2FnBody_6 = some fnOps_8 := by
  rw [v2FnBody_6_eq_d13]; exact decode_fnBody_8
theorem v2FnLookup_6 : fnLookup whirD13v2_fnTable (encodeScriptNum 6) = some v2FnBody_6 := by
  rw [show encodeScriptNum 6 = ByteArray.mk #[0x06] from encodeScriptNum_of_pos_bytes 6 [0x06] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl
abbrev cert_v2_fn6_CANON17 := @cert_fn8_CANON17

theorem v2FnBody_40_eq_d13 : v2FnBody_40 = fnBody_28 := by decide
theorem decode_v2FnBody_40 : decodeBytecode v2FnBody_40 = some fnOps_28 := by
  rw [v2FnBody_40_eq_d13]; exact decode_fnBody_28
theorem v2FnLookup_40 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x28]) = some v2FnBody_40 := rfl
abbrev cert_v2_fn40_MULE_PK := @cert_fn28_MULE_PK

theorem v2FnBody_19_eq_d13 : v2FnBody_19 = fnBody_14 := by decide
theorem decode_v2FnBody_19 : decodeBytecode v2FnBody_19 = some fnOps_14 := by
  rw [v2FnBody_19_eq_d13]; exact decode_fnBody_14
theorem v2FnLookup_19 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x13]) = some v2FnBody_19 := rfl
abbrev cert_v2_fn19_MUL_COL17_PK := @cert_fn14_MUL_COL17_PK

theorem v2FnBody_100_eq_d13 : v2FnBody_100 = fnBody_75 := by decide
theorem decode_v2FnBody_100 : decodeBytecode v2FnBody_100 = some fnOps_75 := by
  rw [v2FnBody_100_eq_d13]; exact decode_fnBody_75
theorem v2FnLookup_100 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x64]) = some v2FnBody_100 := rfl
abbrev cert_v2_fn100_MUL_COL17_CANON := @cert_fn75_MUL_COL17_CANON

theorem v2FnBody_38_eq_d13 : v2FnBody_38 = fnBody_27 := by decide
theorem decode_v2FnBody_38 : decodeBytecode v2FnBody_38 = some fnOps_27 := by
  rw [v2FnBody_38_eq_d13]; exact decode_fnBody_27
theorem v2FnLookup_38 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x26]) = some v2FnBody_38 := rfl
abbrev cert_v2_fn38_MK_POW_ENTRY := @cert_fn27_MK_POW_ENTRY

theorem v2FnLookup_33 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x21]) = some v2FnBody_33 := rfl

/-! ## Section 2: Zero-Altstack `UNPK_SK` (`4`) & Kronecker `MULE` (`0`), `SQE` (`30`), `MULE_DUP3` (`37`) -/

def v2FnOps_4 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit,
    .opBin2Num, .push (.direct 9) pGoldilocksBytes, .opMod, .opSwap,
    .opBin2Num, .push (.direct 9) pGoldilocksBytes, .opMod, .opRot,
    .opBin2Num, .push (.direct 9) pGoldilocksBytes, .opMod, .opSwap, .opRot]

theorem decode_v2FnBody_4 : decodeBytecode v2FnBody_4 = some v2FnOps_4 :=
  decode_of_list_eq v2FnBody_4 v2FnOps_4 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem v2FnLookup_4 : fnLookup whirD13v2_fnTable (encodeScriptNum 4) = some v2FnBody_4 := by
  rw [show encodeScriptNum 4 = ByteArray.mk #[0x04] from encodeScriptNum_of_pos_bytes 4 [0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

/-- **Certified `v2FnBody_4` (`UNPK_SK`, 49 B, 19 ops):** zero-altstack unpack of a 3-slot 51B
    Kronecker integer `x0 + x1·B136 + x2·B272` (`x_i < 2^135`) into `((x2 % P) :: (x1 % P) :: (x0 % P))`. -/
theorem cert_v2_fn4_UNPK_SK :
    FnSpec v2FnOps_4 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 19 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x0 x1 x2 : Nat) (rest : List ByteArray),
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        sin = encodeScriptNum (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) :: rest ∧
        sout = encodeScriptNum (Int.ofNat x2 % P) ::
               encodeScriptNum (Int.ofNat x1 % P) ::
               encodeScriptNum (Int.ofNat x0 % P) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, x0, x1, x2, rest, hx0, hx1, hx2, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let v := x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)
  let s0b := ByteArray.mk (encodeNatFixed 17 x0).toArray
  let s1b := ByteArray.mk (encodeNatFixed 17 x1).toArray
  let s2b := ByteArray.mk (encodeNatFixed 17 x2).toArray
  let r0 := Int.ofNat x0 % P
  let r1 := Int.ofNat x1 % P
  let r2 := Int.ofNat x2 % P
  let s0 : VmState := {
    ops := v2FnOps_4, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat v) :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hpre := run_split51_prefix v2FnOps_4 0 (by decide)
    (fun k hk => by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    s0 x0 x1 x2 rest hx0 hx1 hx2 rfl hcfg hact rfl rfl rfl
  have hd0 := slot17_decode x0 hx0; have hd1 := slot17_decode x1 hx1; have hd2 := slot17_decode x2 hx2
  have htm0 : Int.tmod (Int.ofNat x0) P = r0 := tmod_eq_emod_of_nonneg _ _ (Int.natCast_nonneg _) (by decide)
  have htm1 : Int.tmod (Int.ofNat x1) P = r1 := tmod_eq_emod_of_nonneg _ _ (Int.natCast_nonneg _) (by decide)
  have htm2 : Int.tmod (Int.ofNat x2) P = r2 := tmod_eq_emod_of_nonneg _ _ (Int.natCast_nonneg _) (by decide)
  have hfm0 : FitsNum (Int.tmod (Int.ofNat x0) P) := by rw [htm0]; exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hfm1 : FitsNum (Int.tmod (Int.ofNat x1) P) := by rw [htm1]; exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hfm2 : FitsNum (Int.tmod (Int.ofNat x2) P) := by rw [htm2]; exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have h6 := step1_bin2num { s0 with stack := s2b :: s1b :: s0b :: rest, ip := 6 }
    s2b (s1b :: s0b :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by rw [slot17_size]; decide) (by rw [hd2]; exact fitsNum_slot17 hx2)
  rw [hd2] at h6
  have h7 := step1_push { s0 with stack := encodeScriptNum (Int.ofNat x2) :: s1b :: s0b :: rest, ip := 7 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h7
  have h8 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (Int.ofNat x2) :: s1b :: s0b :: rest, ip := 8 }
    (Int.ofNat x2) P (s1b :: s0b :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_slot17 hx2) fitsNum_P pGoldilocks_ne_zero hfm2 rfl
  rw [htm2] at h8
  have h9 := step1_swap { s0 with stack := encodeScriptNum r2 :: s1b :: s0b :: rest, ip := 9 }
    (encodeScriptNum r2) s1b (s0b :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h10 := step1_bin2num { s0 with stack := s1b :: encodeScriptNum r2 :: s0b :: rest, ip := 10 }
    s1b (encodeScriptNum r2 :: s0b :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by rw [slot17_size]; decide) (by rw [hd1]; exact fitsNum_slot17 hx1)
  rw [hd1] at h10
  have h11 := step1_push { s0 with stack := encodeScriptNum (Int.ofNat x1) :: encodeScriptNum r2 :: s0b :: rest, ip := 11 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h11
  have h12 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (Int.ofNat x1) :: encodeScriptNum r2 :: s0b :: rest, ip := 12 }
    (Int.ofNat x1) P (encodeScriptNum r2 :: s0b :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_slot17 hx1) fitsNum_P pGoldilocks_ne_zero hfm1 rfl
  rw [htm1] at h12
  have h13 := step1_rot { s0 with stack := encodeScriptNum r1 :: encodeScriptNum r2 :: s0b :: rest, ip := 13 }
    (encodeScriptNum r1) (encodeScriptNum r2) s0b rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h14 := step1_bin2num { s0 with stack := s0b :: encodeScriptNum r1 :: encodeScriptNum r2 :: rest, ip := 14 }
    s0b (encodeScriptNum r1 :: encodeScriptNum r2 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by rw [slot17_size]; decide) (by rw [hd0]; exact fitsNum_slot17 hx0)
  rw [hd0] at h14
  have h15 := step1_push { s0 with stack := encodeScriptNum (Int.ofNat x0) :: encodeScriptNum r1 :: encodeScriptNum r2 :: rest, ip := 15 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h15
  have h16 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (Int.ofNat x0) :: encodeScriptNum r1 :: encodeScriptNum r2 :: rest, ip := 16 }
    (Int.ofNat x0) P (encodeScriptNum r1 :: encodeScriptNum r2 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_slot17 hx0) fitsNum_P pGoldilocks_ne_zero hfm0 rfl
  rw [htm0] at h16
  have h17 := step1_swap { s0 with stack := encodeScriptNum r0 :: encodeScriptNum r1 :: encodeScriptNum r2 :: rest, ip := 17 }
    (encodeScriptNum r0) (encodeScriptNum r1) (encodeScriptNum r2 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h18 := step1_rot { s0 with stack := encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum r2 :: rest, ip := 18 }
    (encodeScriptNum r1) (encodeScriptNum r0) (encodeScriptNum r2) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hpre h6) h7) h8) h9
  have hB := runsTo_trans (runsTo_trans (runsTo_trans h10 h11) h12) h13
  have hC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h14 h15) h16) h17) h18
  exact runsTo_trans (runsTo_trans hA hB) hC

theorem v2FnBody_0_eq_d13 : v2FnBody_0 = fnBody_0 := by decide
theorem decode_v2FnBody_0 : decodeBytecode v2FnBody_0 = some fnOps_0 := by
  rw [v2FnBody_0_eq_d13]; exact decode_fnBody_0
theorem v2FnLookup_0 : fnLookup whirD13v2_fnTable (encodeScriptNum 0) = some v2FnBody_0 := rfl

/-- **Certified `v2FnBody_0` (`MULE`, 37 B):** exact Goldilocks³ multiplication `EF3.mul a b`
    composing with v2 `v2FnBody_4` (`UNPK_SK`). -/
theorem cert_v2_fn0_MULE :
    FnSpec fnOps_0 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 46 ∧ altOut = alt ∧ fnOut = fn ∧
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
    (fun k hk => by have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
                    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    s0 b (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) hb rfl hcfg hact rfl rfl rfl
  have hta := step1_toAltStack { s0 with stack := encodeScriptNum (pack17 b) :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 6 }
    (encodeScriptNum (pack17 b)) (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have hpA := run_pack17_six fnOps_0 7 (by decide)
    (fun k hk => by have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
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
  have h25 := step1_smallInt { s0 with stack := encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest, ip := 25 }
    4 rfl hact (by dsimp [s0]; decide) rfl
  have h26 := invoke_spec_fn cert_v2_fn4_UNPK_SK
    { s0 with stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest, ip := 26 }
    (encodeScriptNum 4) v2FnBody_4
    (encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest)
    (encodeScriptNum (Int.ofNat r2 % P) :: encodeScriptNum (Int.ofNat r1 % P) :: encodeScriptNum (Int.ofNat r0 % P) :: rest)
    altOut fnOut 19 rfl hact (by dsimp [s0]; decide) rfl rfl
    (v2FnLookup_of_hasTable htbl v2FnLookup_4) decode_v2FnBody_4
    ⟨hcfg, rfl, rfl, rfl, r0, r1, r2, rest, hr0, hr1, hr2, rfl, rfl⟩
  have htot := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hpB hta) hpA) hfa) hfold) h25) h26
  rw [hc0, hc1, hc2] at htot
  exact htot

theorem v2FnBody_30_eq_d13 : v2FnBody_30 = fnBody_22 := by decide
theorem decode_v2FnBody_30 : decodeBytecode v2FnBody_30 = some fnOps_22 := by
  rw [v2FnBody_30_eq_d13]; exact decode_fnBody_22
theorem v2FnLookup_30 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x1e]) = some v2FnBody_30 := rfl

/-- **Certified `v2FnBody_30` (`SQE`, 26 B):** exact Goldilocks³ squaring `EF3.sq a`
    composing with v2 `v2FnBody_4` (`UNPK_SK`). -/
theorem cert_v2_fn30_SQE :
    FnSpec fnOps_22 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 39 ∧ altOut = alt ∧ fnOut = fn ∧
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
    (fun k hk => by have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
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
  have h18 := step1_smallInt { s0 with stack := encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest, ip := 18 }
    4 rfl hact (by dsimp [s0]; decide) rfl
  have h19 := invoke_spec_fn cert_v2_fn4_UNPK_SK
    { s0 with stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest, ip := 19 }
    (encodeScriptNum 4) v2FnBody_4
    (encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest)
    (encodeScriptNum (Int.ofNat r2 % P) :: encodeScriptNum (Int.ofNat r1 % P) :: encodeScriptNum (Int.ofNat r0 % P) :: rest)
    altOut fnOut 19 rfl hact (by dsimp [s0]; decide) rfl rfl
    (v2FnLookup_of_hasTable htbl v2FnLookup_4) decode_v2FnBody_4
    ⟨hcfg, rfl, rfl, rfl, r0, r1, r2, rest, hr0, hr1, hr2, rfl, rfl⟩
  have htot := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hpA hdup) hfold) h18) h19
  rw [hc0, hc1, hc2] at htot
  exact htot

theorem v2FnBody_37_eq_d13 : v2FnBody_37 = fnBody_26 := by decide
theorem decode_v2FnBody_37 : decodeBytecode v2FnBody_37 = some fnOps_26 := by
  rw [v2FnBody_37_eq_d13]; exact decode_fnBody_26
theorem v2FnLookup_37 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x25]) = some v2FnBody_37 := rfl

/-- **Certified `v2FnBody_37` (`MULE_DUP3`, 8 B):** non-destructive `EF3.mul a b` preserving `a`. -/
theorem cert_v2_fn37_MULE_DUP3 :
    FnSpec fnOps_26 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 54 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.mul b a).c2 ::
               encodeScriptNum (EF3.mul b a).c1 ::
               encodeScriptNum (EF3.mul b a).c0 ::
               encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, a, b, rest, ha, hb, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let s0 : VmState := {
    ops := fnOps_26, ip := 0, codeSep := cs,
    stack := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
             encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hf5 : FitsNum 5 := fitsNum_small 5 (by decide)
  have h0 := step1_smallInt s0 5 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := step1_pick { s0 with stack := encodeScriptNum 5 :: s0.stack, ip := 1 }
    5 (encodeScriptNum a.c0) s0.stack rfl hcfg hact (by dsimp [s0]; decide) rfl hf5 rfl rfl
  have h2 := step1_smallInt { s0 with stack := encodeScriptNum a.c0 :: s0.stack, ip := 2 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := step1_pick { s0 with stack := encodeScriptNum 5 :: encodeScriptNum a.c0 :: s0.stack, ip := 3 }
    5 (encodeScriptNum a.c1) (encodeScriptNum a.c0 :: s0.stack) rfl hcfg hact (by dsimp [s0]; decide) rfl hf5 rfl rfl
  have h4 := step1_smallInt { s0 with stack := encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: s0.stack, ip := 4 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h5 := step1_pick { s0 with stack := encodeScriptNum 5 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: s0.stack, ip := 5 }
    5 (encodeScriptNum a.c2) (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: s0.stack) rfl hcfg hact (by dsimp [s0]; decide) rfl hf5 rfl rfl
  have h6 := step1_push { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: s0.stack, ip := 6 }
    .op0 ByteArray.empty rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h7 := invoke_spec_fn cert_v2_fn0_MULE
    { s0 with stack := ByteArray.empty :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: s0.stack, ip := 7 }
    ByteArray.empty v2FnBody_0
    (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: s0.stack)
    (encodeScriptNum (EF3.mul b a).c2 :: encodeScriptNum (EF3.mul b a).c1 :: encodeScriptNum (EF3.mul b a).c0 ::
     encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    altOut fnOut 46 rfl hact (by dsimp [s0]; decide) rfl rfl
    (v2FnLookup_of_hasTable htbl v2FnLookup_0) decode_v2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, b, a, encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, hb, ha, rfl, rfl⟩
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7

/-! ## Section 3: Canonical `F_{p³}` Unpacking (`5`, `iff`), Packing (`2`), Fast Unpack (`12`, `16`, `3`) -/

def v2FnOps_5 : Array Opcode :=
  #[.opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit,
    .opRot, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num,
    .opRot, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num,
    .opRot, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num,
    .op2Dup, .opMax, .opSmallInt 3, .opPick, .opMax,
    .push (.direct 9) pGoldilocksBytes, .opLessThan, .opVerify]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem decode_v2FnBody_5 : decodeBytecode v2FnBody_5 = some v2FnOps_5 := by
  rw [show v2FnBody_5 = encodeBytecode v2FnOps_5 by decide]
  exact decodeBytecode_encodeBytecode v2FnOps_5 (by unfold v2FnOps_5; rw [List.all_toArray]; decide)

theorem v2FnLookup_5 : fnLookup whirD13v2_fnTable (encodeScriptNum 5) = some v2FnBody_5 := by
  rw [show encodeScriptNum 5 = ByteArray.mk #[0x05] from encodeScriptNum_of_pos_bytes 5 [0x05] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

private theorem run_v2_unp_ef_prefix (st : VmState) (bs : ByteArray) (rest : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = v2FnOps_5) (hip : st.ip = 0) (hs : st.stack = bs :: rest) (hbs : bs.size = 24) :
    let a := decodeEF3_24 bs
    let m12 := if a.c1 > a.c2 then a.c1 else a.c2
    let m012 := if m12 > a.c0 then m12 else a.c0
    RunsTo 23 st
      { st with
        stack := encodeBool (decide (m012 < P)) ::
                 encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        ip := 23 } := by
  cases st with | mk ops0 ip0 cs sk0 alt ctrl fn tx idx cfg err =>
  dsimp only at he hcfg hact hops hip hs ⊢
  cases hops; cases hip; cases he; cases hs
  let s0 : VmState := {
    ops := v2FnOps_5, ip := 0, codeSep := cs, stack := bs :: rest, altStack := alt,
    controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h8 : FitsNum (Int.ofNat 8) := fitsNum_small 8 (by decide)
  have hremSz : (bs.extract 8 24).size = 16 := by rw [ba_size_extract bs 8 24 (by decide), hbs]; decide
  let b0 := bs.extract 0 8; let b1 := bs.extract 8 16; let b2 := bs.extract 16 24
  have hb1Eq : (bs.extract 8 24).extract 0 8 = b1 := ba_extract_extract bs 8 24 0 8 (by decide) (by decide)
  have hb2Eq : (bs.extract 8 24).extract 8 16 = b2 := ba_extract_extract bs 8 24 8 8 (by decide) (by decide)
  have hb0Sz : b0.size = 8 := by rw [ba_size_extract bs 0 8 (by decide), hbs]; decide
  have hb1Sz : b1.size = 8 := by rw [ba_size_extract bs 8 16 (by decide), hbs]; decide
  have hb2Sz : b2.size = 8 := by rw [ba_size_extract bs 16 24 (by decide), hbs]; decide
  have ⟨_, _, hfc0, hsz0⟩ := decode8_props b0 hb0Sz
  have ⟨_, _, hfc1, hsz1⟩ := decode8_props b1 hb1Sz
  have ⟨_, _, hfc2, hsz2⟩ := decode8_props b2 hb2Sz
  let c0 := decodeScriptNum (b0 ++ ByteArray.mk #[0x00])
  let c1 := decodeScriptNum (b1 ++ ByteArray.mk #[0x00])
  let c2 := decodeScriptNum (b2 ++ ByteArray.mk #[0x00])
  let m12 := if c1 > c2 then c1 else c2
  let m012 := if m12 > c0 then m12 else c0
  have hfm12 : FitsNum m12 := by
    by_cases h : c1 > c2
    · rw [show m12 = c1 from ite_eq_left h]; exact hfc1
    · rw [show m12 = c2 from ite_eq_right h]; exact hfc2
  have hfm012 : FitsNum m012 := by
    by_cases h : m12 > c0
    · rw [show m012 = m12 from ite_eq_left h]; exact hfm12
    · rw [show m012 = c0 from ite_eq_right h]; exact hfc0
  have h0 := step1_smallInt s0 8 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := step1_split { s0 with stack := encodeScriptNum 8 :: bs :: rest, ip := 1 }
    8 bs rest rfl hcfg hact (by dsimp [s0]; decide) rfl h8 rfl (by omega)
  rw [hbs] at h1
  have h2 := step1_smallInt { s0 with stack := bs.extract 8 24 :: b0 :: rest, ip := 2 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := step1_split { s0 with stack := encodeScriptNum 8 :: bs.extract 8 24 :: b0 :: rest, ip := 3 }
    8 (bs.extract 8 24) (b0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl h8 rfl (by omega)
  rw [hremSz, hb1Eq, hb2Eq] at h3
  have h4 := step1_rot { s0 with stack := b2 :: b1 :: b0 :: rest, ip := 4 } b2 b1 b0 rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h5 := step1_push { s0 with stack := b0 :: b2 :: b1 :: rest, ip := 5 } (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h6 := step1_cat { s0 with stack := ByteArray.mk #[0x00] :: b0 :: b2 :: b1 :: rest, ip := 6 } b0 (ByteArray.mk #[0x00]) (b2 :: b1 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by omega)
  have h7 := step1_bin2num { s0 with stack := (b0 ++ ByteArray.mk #[0x00]) :: b2 :: b1 :: rest, ip := 7 } (b0 ++ ByteArray.mk #[0x00]) (b2 :: b1 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by omega) hfc0
  have h8s := step1_rot { s0 with stack := encodeScriptNum c0 :: b2 :: b1 :: rest, ip := 8 } (encodeScriptNum c0) b2 b1 rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h9 := step1_push { s0 with stack := b1 :: encodeScriptNum c0 :: b2 :: rest, ip := 9 } (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h10 := step1_cat { s0 with stack := ByteArray.mk #[0x00] :: b1 :: encodeScriptNum c0 :: b2 :: rest, ip := 10 } b1 (ByteArray.mk #[0x00]) (encodeScriptNum c0 :: b2 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by omega)
  have h11 := step1_bin2num { s0 with stack := (b1 ++ ByteArray.mk #[0x00]) :: encodeScriptNum c0 :: b2 :: rest, ip := 11 } (b1 ++ ByteArray.mk #[0x00]) (encodeScriptNum c0 :: b2 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by omega) hfc1
  have h12 := step1_rot { s0 with stack := encodeScriptNum c1 :: encodeScriptNum c0 :: b2 :: rest, ip := 12 } (encodeScriptNum c1) (encodeScriptNum c0) b2 rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h13 := step1_push { s0 with stack := b2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest, ip := 13 } (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h14 := step1_cat { s0 with stack := ByteArray.mk #[0x00] :: b2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest, ip := 14 } b2 (ByteArray.mk #[0x00]) (encodeScriptNum c1 :: encodeScriptNum c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by omega)
  have h15 := step1_bin2num { s0 with stack := (b2 ++ ByteArray.mk #[0x00]) :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest, ip := 15 } (b2 ++ ByteArray.mk #[0x00]) (encodeScriptNum c1 :: encodeScriptNum c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by omega) hfc2
  have h16 := step1_2dup { s0 with stack := encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest, ip := 16 } (encodeScriptNum c2) (encodeScriptNum c1) (encodeScriptNum c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h17 := step1_max { s0 with stack := encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest, ip := 17 } c1 c2 (encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hfc1 hfc2 rfl
  have h18 := step1_smallInt { s0 with stack := encodeScriptNum m12 :: encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest, ip := 18 } 3 rfl hact (by dsimp [s0]; decide) rfl
  have h19 := step1_pick { s0 with stack := encodeScriptNum 3 :: encodeScriptNum m12 :: encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest, ip := 19 } 3 (encodeScriptNum c0) (encodeScriptNum m12 :: encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h20 := step1_max { s0 with stack := encodeScriptNum c0 :: encodeScriptNum m12 :: encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest, ip := 20 } m12 c0 (encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hfm12 hfc0 rfl
  have h21 := step1_push { s0 with stack := encodeScriptNum m012 :: encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest, ip := 21 } (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h21
  have h22 := step1_lt { s0 with stack := encodeScriptNum P :: encodeScriptNum m012 :: encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest, ip := 22 } m012 P (encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hfm012 fitsNum_P rfl
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h8s h9) h10) h11) h12) h13) h14) h15
  have hC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h16 h17) h18) h19) h20) h21) h22
  have hAll : RunsTo 23 s0 { s0 with stack := encodeBool (decide (m012 < P)) :: encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest, ip := 23 } :=
    runsTo_trans (runsTo_trans hA hB) hC
  have hc0 : (decodeEF3_24 bs).c0 = c0 := rfl
  have hc1 : (decodeEF3_24 bs).c1 = c1 := rfl
  have hc2 : (decodeEF3_24 bs).c2 = c2 := rfl
  rw [hc0, hc1, hc2]
  exact hAll

/-- **Certified `v2FnBody_5` (`UNP_EF`, 36 B) — Compositional `FnSpec`:** -/
theorem cert_v2_fn5_UNP_EF :
    FnSpec v2FnOps_5 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 24 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        bs.size = 24 ∧
        (decodeEF3_24 bs).canonical ∧
        sin = bs :: rest ∧
        sout = encodeScriptNum (decodeEF3_24 bs).c2 ::
               encodeScriptNum (decodeEF3_24 bs).c1 ::
               encodeScriptNum (decodeEF3_24 bs).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, bs, rest, hbs, hcan, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let a := decodeEF3_24 bs
  let m12 := if a.c1 > a.c2 then a.c1 else a.c2
  let m012 := if m12 > a.c0 then m12 else a.c0
  have hmLt : m012 < P := by
    have h0 := hcan.1.2; have h1 := hcan.2.1.2; have h2 := hcan.2.2.2
    dsimp [m012, m12]; split <;> split <;> omega
  let s0 : VmState := {
    ops := v2FnOps_5, ip := 0, codeSep := cs, stack := bs :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hpre := run_v2_unp_ef_prefix s0 bs rest rfl hcfg hact rfl rfl rfl hbs
  have h23 := step1_verify
    { s0 with stack := encodeBool (decide (m012 < P)) :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 23 }
    (encodeBool (decide (m012 < P)))
    (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hact (by dsimp [s0]; decide) rfl rfl (by simp [hmLt, encodeBool, toBool, toBoolBytes])
  exact runsTo_trans hpre h23

/-- **Certified `v2FnBody_5` (`UNP_EF`, 36 B) — Bidirectional `iff` Canonical `F_{p³}` Soundness:**
    Executing `v2FnBody_5` on a 24-byte item `bs` succeeds **if and only if** all 3 lanes of
    `decodeEF3_24 bs` are strictly `< P` (`(decodeEF3_24 bs).canonical`). -/
theorem cert_v2_fn5_UNP_EF_iff (bs : ByteArray) (rest : List ByteArray)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (hsz : bs.size = 24) (fuel : Nat) (hfuel : fuel ≥ 24) :
    let a := decodeEF3_24 bs
    let fin := evalOps v2FnOps_5 (bs :: rest) tx idx cfg fuel
    (fin.error = none ∧ fin.stack = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) ↔
    a.canonical := by
  intro a fin
  let init : VmState := {
    ops := v2FnOps_5, ip := 0, codeSep := 0, stack := bs :: rest, altStack := [],
    controlStack := [], fnTable := [], tx := tx, inputIndex := idx, cfg := cfg, error := none }
  let m12 := if a.c1 > a.c2 then a.c1 else a.c2
  let m012 := if m12 > a.c0 then m12 else a.c0
  have hb0Sz : (bs.extract 0 8).size = 8 := by rw [ba_size_extract bs 0 8 (by decide), hsz]; decide
  have hb1Sz : (bs.extract 8 16).size = 8 := by rw [ba_size_extract bs 8 16 (by decide), hsz]; decide
  have hb2Sz : (bs.extract 16 24).size = 8 := by rw [ba_size_extract bs 16 24 (by decide), hsz]; decide
  have hge0 : 0 ≤ a.c0 := by dsimp only [a, decodeEF3_24]; exact (decode8_props (bs.extract 0 8) hb0Sz).1
  have hge1 : 0 ≤ a.c1 := by dsimp only [a, decodeEF3_24]; exact (decode8_props (bs.extract 8 16) hb1Sz).1
  have hge2 : 0 ≤ a.c2 := by dsimp only [a, decodeEF3_24]; exact (decode8_props (bs.extract 16 24) hb2Sz).1
  constructor
  · intro ⟨hok, _⟩
    have hpre := run_v2_unp_ef_prefix init bs rest rfl hcfg rfl rfl rfl rfl hsz
    obtain ⟨k, rfl⟩ : ∃ k, fuel = 23 + (k + 1) := ⟨fuel - 24, by omega⟩
    have hrun : fin = runLoop (k + 1) { init with
        stack := encodeBool (decide (m012 < P)) :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        ip := 23 } := hpre (k + 1)
    rw [hrun] at hok
    obtain ⟨ht, _, _, _⟩ := verify_extract hok rfl rfl (by decide : 23 < v2FnOps_5.size) rfl rfl
    have hmLt : m012 < P := by
      apply Classical.byContradiction; intro hnot
      simp [hnot, encodeBool, toBool, toBoolBytes] at ht
    refine ⟨⟨hge0, ?_⟩, ⟨hge1, ?_⟩, ⟨hge2, ?_⟩⟩ <;> (dsimp [m012, m12] at hmLt; split at hmLt <;> split at hmLt <;> omega)
  · intro hcan
    have hrun := cert_v2_fn5_UNP_EF tx idx cfg [] (bs :: rest) [] 24
      (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) [] []
      ⟨hcfg, rfl, rfl, rfl, bs, rest, hsz, hcan, rfl, rfl⟩ 0 [] rfl
    obtain ⟨k, rfl⟩ : ∃ k, fuel = 24 + k := ⟨fuel - 24, by omega⟩
    have hfin : fin = runLoop k { init with stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 24 } := hrun k
    rw [hfin, runLoop_halt_end k _ rfl rfl (by dsimp [init]; decide)]
    exact ⟨rfl, rfl⟩

def v2FnOps_2 : Array Opcode :=
  #[.opRot, .opSmallInt 9, .opNum2Bin, .opSmallInt 8, .opSplit, .opDrop,
    .opRot, .opSmallInt 9, .opNum2Bin, .opSmallInt 8, .opSplit, .opDrop,
    .opRot, .opSmallInt 9, .opNum2Bin, .opSmallInt 8, .opSplit, .opDrop,
    .opCat, .opCat]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem decode_v2FnBody_2 : decodeBytecode v2FnBody_2 = some v2FnOps_2 := by
  rw [show v2FnBody_2 = encodeBytecode v2FnOps_2 by decide]
  exact decodeBytecode_encodeBytecode v2FnOps_2 (by unfold v2FnOps_2; rw [List.all_toArray]; decide)

theorem v2FnLookup_2 : fnLookup whirD13v2_fnTable (encodeScriptNum 2) = some v2FnBody_2 := by
  rw [show encodeScriptNum 2 = ByteArray.mk #[0x02] from encodeScriptNum_of_pos_bytes 2 [0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

private theorem ba_append_assoc (a b c : ByteArray) : a ++ (b ++ c) = (a ++ b) ++ c := by
  apply ba_ext
  simp only [ba_data_append, Array.append_assoc]

/-- **Certified `v2FnBody_2` (`PK_EF`, 20 B):** zero-altstack canonical packing `encodeEF3_24 a`. -/
theorem cert_v2_fn2_PK_EF :
    FnSpec v2FnOps_2 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 20 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (rest : List ByteArray),
        a.canonical ∧
        sin = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeEF3_24 a :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, a, rest, ha, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let s0 : VmState := {
    ops := v2FnOps_2, ip := 0, codeSep := cs,
    stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hf9 := fitsNum_small 9 (by decide); have hf8 := fitsNum_small 8 (by decide)
  let b9_0 := ByteArray.mk (encodeNatFixed 9 a.c0.toNat).toArray
  let b9_1 := ByteArray.mk (encodeNatFixed 9 a.c1.toNat).toArray
  let b9_2 := ByteArray.mk (encodeNatFixed 9 a.c2.toNat).toArray
  have hsz9_0 : b9_0.size = 9 := by change (encodeNatFixed 9 _).toArray.size = 9; rw [List.size_toArray, encodeNatFixed_length]
  have hsz9_1 : b9_1.size = 9 := by change (encodeNatFixed 9 _).toArray.size = 9; rw [List.size_toArray, encodeNatFixed_length]
  have hsz9_2 : b9_2.size = 9 := by change (encodeNatFixed 9 _).toArray.size = 9; rw [List.size_toArray, encodeNatFixed_length]
  have hex0 : b9_0.extract 0 8 = encodeFp8 a.c0 := extract8_encodeNatFixed9 _ (fpCanon_toNat_lt_256_8 _ ha.1)
  have hex1 : b9_1.extract 0 8 = encodeFp8 a.c1 := extract8_encodeNatFixed9 _ (fpCanon_toNat_lt_256_8 _ ha.2.1)
  have hex2 : b9_2.extract 0 8 = encodeFp8 a.c2 := extract8_encodeNatFixed9 _ (fpCanon_toNat_lt_256_8 _ ha.2.2)
  have h0 := step1_rot s0 (encodeScriptNum a.c2) (encodeScriptNum a.c1) (encodeScriptNum a.c0) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h1 := step1_smallInt { s0 with stack := encodeScriptNum a.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: rest, ip := 1 } 9 rfl hact (by dsimp [s0]; decide) rfl
  have h2 := step1_num2bin { s0 with stack := encodeScriptNum 9 :: encodeScriptNum a.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: rest, ip := 2 }
    9 a.c0 b9_0 (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hf9 (by decide) (fitsNum_canon ha.1) rfl (pad9_of_fpCanon a.c0 ha.1)
  have h3 := step1_smallInt { s0 with stack := b9_0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: rest, ip := 3 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h4 := step1_split { s0 with stack := encodeScriptNum 8 :: b9_0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: rest, ip := 4 }
    8 b9_0 (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hf8 rfl (by omega)
  rw [hex0] at h4
  have h5 := step1_drop { s0 with stack := b9_0.extract 8 b9_0.size :: encodeFp8 a.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: rest, ip := 5 }
    _ (encodeFp8 a.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h6 := step1_rot { s0 with stack := encodeFp8 a.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: rest, ip := 6 }
    (encodeFp8 a.c0) (encodeScriptNum a.c2) (encodeScriptNum a.c1) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h7 := step1_smallInt { s0 with stack := encodeScriptNum a.c1 :: encodeFp8 a.c0 :: encodeScriptNum a.c2 :: rest, ip := 7 } 9 rfl hact (by dsimp [s0]; decide) rfl
  have h8 := step1_num2bin { s0 with stack := encodeScriptNum 9 :: encodeScriptNum a.c1 :: encodeFp8 a.c0 :: encodeScriptNum a.c2 :: rest, ip := 8 }
    9 a.c1 b9_1 (encodeFp8 a.c0 :: encodeScriptNum a.c2 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hf9 (by decide) (fitsNum_canon ha.2.1) rfl (pad9_of_fpCanon a.c1 ha.2.1)
  have h9 := step1_smallInt { s0 with stack := b9_1 :: encodeFp8 a.c0 :: encodeScriptNum a.c2 :: rest, ip := 9 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h10 := step1_split { s0 with stack := encodeScriptNum 8 :: b9_1 :: encodeFp8 a.c0 :: encodeScriptNum a.c2 :: rest, ip := 10 }
    8 b9_1 (encodeFp8 a.c0 :: encodeScriptNum a.c2 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hf8 rfl (by omega)
  rw [hex1] at h10
  have h11 := step1_drop { s0 with stack := b9_1.extract 8 b9_1.size :: encodeFp8 a.c1 :: encodeFp8 a.c0 :: encodeScriptNum a.c2 :: rest, ip := 11 }
    _ (encodeFp8 a.c1 :: encodeFp8 a.c0 :: encodeScriptNum a.c2 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h12 := step1_rot { s0 with stack := encodeFp8 a.c1 :: encodeFp8 a.c0 :: encodeScriptNum a.c2 :: rest, ip := 12 }
    (encodeFp8 a.c1) (encodeFp8 a.c0) (encodeScriptNum a.c2) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h13 := step1_smallInt { s0 with stack := encodeScriptNum a.c2 :: encodeFp8 a.c1 :: encodeFp8 a.c0 :: rest, ip := 13 } 9 rfl hact (by dsimp [s0]; decide) rfl
  have h14 := step1_num2bin { s0 with stack := encodeScriptNum 9 :: encodeScriptNum a.c2 :: encodeFp8 a.c1 :: encodeFp8 a.c0 :: rest, ip := 14 }
    9 a.c2 b9_2 (encodeFp8 a.c1 :: encodeFp8 a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hf9 (by decide) (fitsNum_canon ha.2.2) rfl (pad9_of_fpCanon a.c2 ha.2.2)
  have h15 := step1_smallInt { s0 with stack := b9_2 :: encodeFp8 a.c1 :: encodeFp8 a.c0 :: rest, ip := 15 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h16 := step1_split { s0 with stack := encodeScriptNum 8 :: b9_2 :: encodeFp8 a.c1 :: encodeFp8 a.c0 :: rest, ip := 16 }
    8 b9_2 (encodeFp8 a.c1 :: encodeFp8 a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hf8 rfl (by omega)
  rw [hex2] at h16
  have h17 := step1_drop { s0 with stack := b9_2.extract 8 b9_2.size :: encodeFp8 a.c2 :: encodeFp8 a.c1 :: encodeFp8 a.c0 :: rest, ip := 17 }
    _ (encodeFp8 a.c2 :: encodeFp8 a.c1 :: encodeFp8 a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have hsz12 : (encodeFp8 a.c1 ++ encodeFp8 a.c2).data.size ≤ 10000 := by
    rw [ba_data_append, Array.size_append]
    have e1 := encodeFp8_size a.c1; have e2 := encodeFp8_size a.c2
    change (encodeFp8 a.c1).data.size = 8 at e1; change (encodeFp8 a.c2).data.size = 8 at e2; omega
  have h18 := step1_cat { s0 with stack := encodeFp8 a.c2 :: encodeFp8 a.c1 :: encodeFp8 a.c0 :: rest, ip := 18 }
    (encodeFp8 a.c1) (encodeFp8 a.c2) (encodeFp8 a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl hsz12
  have hsz012 : (encodeFp8 a.c0 ++ (encodeFp8 a.c1 ++ encodeFp8 a.c2)).data.size ≤ 10000 := by
    rw [ba_append_assoc]
    have := encodeEF3_24_size a; change (encodeFp8 a.c0 ++ encodeFp8 a.c1 ++ encodeFp8 a.c2).data.size = 24 at this; omega
  have h19 := step1_cat { s0 with stack := (encodeFp8 a.c1 ++ encodeFp8 a.c2) :: encodeFp8 a.c0 :: rest, ip := 19 }
    (encodeFp8 a.c0) (encodeFp8 a.c1 ++ encodeFp8 a.c2) rest rfl hcfg hact (by dsimp [s0]; decide) rfl rfl hsz012
  rw [ba_append_assoc] at h19
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h6 h7) h8) h9) h10) h11
  have hC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h12 h13) h14) h15) h16) h17) h18) h19
  exact runsTo_trans (runsTo_trans hA hB) hC

def v2FnOps_12 : Array Opcode :=
  #[.opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit,
    .opSmallInt 7, .opInvoke, .opRot,
    .opSmallInt 7, .opInvoke, .opRot,
    .opSmallInt 7, .opInvoke, .opRot]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem decode_v2FnBody_12 : decodeBytecode v2FnBody_12 = some v2FnOps_12 := by
  rw [show v2FnBody_12 = encodeBytecode v2FnOps_12 by decide]
  exact decodeBytecode_encodeBytecode v2FnOps_12 (by unfold v2FnOps_12; rw [List.all_toArray]; decide)

theorem v2FnLookup_12 : fnLookup whirD13v2_fnTable (encodeScriptNum 12) = some v2FnBody_12 := by
  rw [show encodeScriptNum 12 = ByteArray.mk #[0x0c] from encodeScriptNum_of_pos_bytes 12 [0x0c] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

/-- **Certified `v2FnBody_12` (`UNPF_FAST`, 13 B):** unpacks 24 bytes into `decodeEF3_24 bs`
    via three compositional calls to `v2FnBody_7` (`UNP_U64_RAW`). -/
theorem cert_v2_fn12_UNPF_FAST :
    FnSpec v2FnOps_12 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 22 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        bs.size = 24 ∧
        sin = bs :: rest ∧
        sout = encodeScriptNum (decodeEF3_24 bs).c2 ::
               encodeScriptNum (decodeEF3_24 bs).c1 ::
               encodeScriptNum (decodeEF3_24 bs).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, bs, rest, hbs, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let b0 := bs.extract 0 8; let b1 := bs.extract 8 16; let b2 := bs.extract 16 24
  have hremSz : (bs.extract 8 24).size = 16 := by rw [ba_size_extract bs 8 24 (by decide), hbs]; decide
  have hb1Eq : (bs.extract 8 24).extract 0 8 = b1 := ba_extract_extract bs 8 24 0 8 (by decide) (by decide)
  have hb2Eq : (bs.extract 8 24).extract 8 16 = b2 := ba_extract_extract bs 8 24 8 8 (by decide) (by decide)
  have hb0Sz : b0.size = 8 := by rw [ba_size_extract bs 0 8 (by decide), hbs]; decide
  have hb1Sz : b1.size = 8 := by rw [ba_size_extract bs 8 16 (by decide), hbs]; decide
  have hb2Sz : b2.size = 8 := by rw [ba_size_extract bs 16 24 (by decide), hbs]; decide
  let n0 := encodeScriptNum (Int.ofNat (decodeNatLE b0.data.toList))
  let n1 := encodeScriptNum (Int.ofNat (decodeNatLE b1.data.toList))
  let n2 := encodeScriptNum (Int.ofNat (decodeNatLE b2.data.toList))
  have hc0 : n0 = encodeScriptNum (decodeEF3_24 bs).c0 := by dsimp only [n0, b0, decodeEF3_24]; exact congrArg encodeScriptNum (decodeScriptNum_append_zeroByte (bs.extract 0 8)).symm
  have hc1 : n1 = encodeScriptNum (decodeEF3_24 bs).c1 := by dsimp only [n1, b1, decodeEF3_24]; exact congrArg encodeScriptNum (decodeScriptNum_append_zeroByte (bs.extract 8 16)).symm
  have hc2 : n2 = encodeScriptNum (decodeEF3_24 bs).c2 := by dsimp only [n2, b2, decodeEF3_24]; exact congrArg encodeScriptNum (decodeScriptNum_append_zeroByte (bs.extract 16 24)).symm
  let s0 : VmState := {
    ops := v2FnOps_12, ip := 0, codeSep := cs, stack := bs :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h8 : FitsNum 8 := fitsNum_small 8 (by decide)
  have h0 := step1_smallInt s0 8 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := step1_split { s0 with stack := encodeScriptNum 8 :: bs :: rest, ip := 1 } 8 bs rest rfl hcfg hact (by dsimp [s0]; decide) rfl h8 rfl (by omega)
  rw [hbs] at h1
  have h2 := step1_smallInt { s0 with stack := bs.extract 8 24 :: b0 :: rest, ip := 2 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := step1_split { s0 with stack := encodeScriptNum 8 :: bs.extract 8 24 :: b0 :: rest, ip := 3 } 8 (bs.extract 8 24) (b0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl h8 rfl (by omega)
  rw [hremSz, hb1Eq, hb2Eq] at h3
  have h4 := step1_smallInt { s0 with stack := b2 :: b1 :: b0 :: rest, ip := 4 } 7 rfl hact (by dsimp [s0]; decide) rfl
  have h5 := invoke_spec_fn cert_v2_fn7_UNP_U64_RAW
    { s0 with stack := encodeScriptNum 7 :: b2 :: b1 :: b0 :: rest, ip := 5 }
    (encodeScriptNum 7) v2FnBody_7 (b2 :: b1 :: b0 :: rest)
    (n2 :: b1 :: b0 :: rest) altOut fnOut 3
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_7) decode_v2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, b2, b1 :: b0 :: rest, by omega, rfl, rfl⟩
  have h6 := step1_rot { s0 with stack := n2 :: b1 :: b0 :: rest, ip := 6 } n2 b1 b0 rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h7 := step1_smallInt { s0 with stack := b0 :: n2 :: b1 :: rest, ip := 7 } 7 rfl hact (by dsimp [s0]; decide) rfl
  have h8s := invoke_spec_fn cert_v2_fn7_UNP_U64_RAW
    { s0 with stack := encodeScriptNum 7 :: b0 :: n2 :: b1 :: rest, ip := 8 }
    (encodeScriptNum 7) v2FnBody_7 (b0 :: n2 :: b1 :: rest)
    (n0 :: n2 :: b1 :: rest) altOut fnOut 3
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_7) decode_v2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, b0, n2 :: b1 :: rest, by omega, rfl, rfl⟩
  have h9 := step1_rot { s0 with stack := n0 :: n2 :: b1 :: rest, ip := 9 } n0 n2 b1 rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h10 := step1_smallInt { s0 with stack := b1 :: n0 :: n2 :: rest, ip := 10 } 7 rfl hact (by dsimp [s0]; decide) rfl
  have h11 := invoke_spec_fn cert_v2_fn7_UNP_U64_RAW
    { s0 with stack := encodeScriptNum 7 :: b1 :: n0 :: n2 :: rest, ip := 11 }
    (encodeScriptNum 7) v2FnBody_7 (b1 :: n0 :: n2 :: rest)
    (n1 :: n0 :: n2 :: rest) altOut fnOut 3
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_7) decode_v2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, b1, n0 :: n2 :: rest, by omega, rfl, rfl⟩
  have h12 := step1_rot { s0 with stack := n1 :: n0 :: n2 :: rest, ip := 12 } n1 n0 n2 rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h7 h8s) h9) h10) h11) h12
  have htot := runsTo_trans hA hB
  rw [hc0, hc1, hc2] at htot
  exact htot

def v2FnOps_16 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke, .opSmallInt 12, .opInvoke]
theorem decode_v2FnBody_16 : decodeBytecode v2FnBody_16 = some v2FnOps_16 :=
  decode_of_list_eq v2FnBody_16 v2FnOps_16 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_16 : fnLookup whirD13v2_fnTable (encodeScriptNum 16) = some v2FnBody_16 := by
  rw [show encodeScriptNum 16 = ByteArray.mk #[0x10] from encodeScriptNum_of_pos_bytes 16 [0x10] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

/-- **Certified `v2FnBody_16` (`GET_EF`, 5 B):** slices 24 bytes at `off` and unpacks to `EF3`. -/
theorem cert_v2_fn16_GET_EF :
    FnSpec v2FnOps_16 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 31 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob : ByteArray) (off : Nat) (rest : List ByteArray),
        FitsNum (Int.ofNat off) ∧ off + 24 ≤ blob.size ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: rest ∧
        sout = encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c2 ::
               encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c1 ::
               encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, blob, off, rest, hfit, hbd, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have h24 : (blob.extract off (off + 24)).size = 24 := by
    rw [ba_size_extract blob off (off + 24) (by omega)]; omega
  let s0 : VmState := {
    ops := v2FnOps_16, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat off) :: blob :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push s0 (.direct 1) (ByteArray.mk #[0x21]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h1 := invoke_spec_fn cert_v2_fn33_SLICE_24
    { s0 with stack := ByteArray.mk #[0x21] :: encodeScriptNum (Int.ofNat off) :: blob :: rest, ip := 1 }
    (ByteArray.mk #[0x21]) v2FnBody_33
    (encodeScriptNum (Int.ofNat off) :: blob :: rest)
    (blob.extract off (off + 24) :: rest) altOut fnOut 5
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_33) decode_v2FnBody_33
    ⟨hcfg, rfl, rfl, rfl, off, blob, rest, hfit, hbd, rfl, rfl⟩
  have h2 := step1_smallInt { s0 with stack := blob.extract off (off + 24) :: rest, ip := 2 } 12 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := invoke_spec_fn cert_v2_fn12_UNPF_FAST
    { s0 with stack := encodeScriptNum 12 :: blob.extract off (off + 24) :: rest, ip := 3 }
    (encodeScriptNum 12) v2FnBody_12
    (blob.extract off (off + 24) :: rest)
    (encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c2 ::
     encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c1 ::
     encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c0 :: rest) altOut fnOut 22
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_12) decode_v2FnBody_12
    ⟨hcfg, htbl, rfl, rfl, rfl, blob.extract off (off + 24), rest, h24, rfl, rfl⟩
  exact runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3

def v2FnOps_3 : Array Opcode := #[.opPick, .push .op0 ByteArray.empty, .opSmallInt 16, .opInvoke]
theorem decode_v2FnBody_3 : decodeBytecode v2FnBody_3 = some v2FnOps_3 :=
  decode_of_list_eq v2FnBody_3 v2FnOps_3 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_3 : fnLookup whirD13v2_fnTable (encodeScriptNum 3) = some v2FnBody_3 := by
  rw [show encodeScriptNum 3 = ByteArray.mk #[0x03] from encodeScriptNum_of_pos_bytes 3 [0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

/-- **Certified `v2FnBody_3` (`PICK_GET_EF0`, 4 B):** picks `blob` at depth `k` and unpacks `blob[0..24)`. -/
theorem cert_v2_fn3_PICK_GET_EF0 :
    FnSpec v2FnOps_3 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 35 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (blob : ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ rest[k]? = some blob ∧ 24 ≤ blob.size ∧
        sin = encodeScriptNum (Int.ofNat k) :: rest ∧
        sout = encodeScriptNum (decodeEF3_24 (blob.extract 0 24)).c2 ::
               encodeScriptNum (decodeEF3_24 (blob.extract 0 24)).c1 ::
               encodeScriptNum (decodeEF3_24 (blob.extract 0 24)).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, k, blob, rest, hfk, hget, hsz, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let s0 : VmState := {
    ops := v2FnOps_3, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat k) :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_pick s0 k blob rest rfl hcfg hact (by dsimp [s0]; decide) rfl hfk rfl hget
  have h1 := step1_push { s0 with stack := blob :: rest, ip := 1 } .op0 ByteArray.empty rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h2 := step1_smallInt { s0 with stack := ByteArray.empty :: blob :: rest, ip := 2 } 16 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := invoke_spec_fn cert_v2_fn16_GET_EF
    { s0 with stack := encodeScriptNum 16 :: ByteArray.empty :: blob :: rest, ip := 3 }
    (encodeScriptNum 16) v2FnBody_16
    (ByteArray.empty :: blob :: rest)
    (encodeScriptNum (decodeEF3_24 (blob.extract 0 24)).c2 ::
     encodeScriptNum (decodeEF3_24 (blob.extract 0 24)).c1 ::
     encodeScriptNum (decodeEF3_24 (blob.extract 0 24)).c0 :: rest) altOut fnOut 31
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_16) decode_v2FnBody_16
    ⟨hcfg, htbl, rfl, rfl, rfl, blob, 0, rest, fitsNum_small 0 (by decide), by omega, rfl, rfl⟩
  exact runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3

/-! ## Section 4: `MUL7_MOD_P` (`34`), `ONE_M` (`24`), and 5 EF3 Compositional Helpers (`15, 11, 20, 21, 25`) -/

def v2FnOps_34 : Array Opcode :=
  #[.opSmallInt 7, .opMul, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opMod]
theorem decode_v2FnBody_34 : decodeBytecode v2FnBody_34 = some v2FnOps_34 :=
  decode_of_list_eq v2FnBody_34 v2FnOps_34 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_34 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x22]) = some v2FnBody_34 := rfl

/-- **Certified `v2FnBody_34` (`MUL7_MOD_P`, 6 B):** `(x * 7) % P` for canonical `x`. -/
theorem cert_v2_fn34_MUL7_MOD_P :
    FnSpec v2FnOps_34 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 6 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x : Int) (rest : List ByteArray),
        FpCanon x ∧
        sin = encodeScriptNum x :: rest ∧
        sout = encodeScriptNum ((x * 7) % P) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, x, rest, hx, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let s0 : VmState := {
    ops := v2FnOps_34, ip := 0, codeSep := cs, stack := encodeScriptNum x :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hfx := fitsNum_canon hx
  have hf7x : FitsNum (x * 7) := fitsNum_of_nonneg_lt (Int.mul_nonneg hx.1 (by decide))
    (Int.mul_lt_mul_of_pos_right hx.2 (by decide)) (by decide)
  have hmodEq : Int.tmod (x * 7) P = (x * 7) % P := tmod_eq_emod_of_nonneg _ _ (Int.mul_nonneg hx.1 (by decide)) (by decide)
  have hfMod : FitsNum (Int.tmod (x * 7) P) := by
    rw [hmodEq]; exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have h0 := step1_smallInt s0 7 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := step1_mul { s0 with stack := encodeScriptNum 7 :: encodeScriptNum x :: rest, ip := 1 }
    x 7 rest rfl hcfg hact (by dsimp [s0]; decide) rfl hfx (fitsNum_small 7 (by decide)) hf7x rfl
  have h2 := step1_push { s0 with stack := encodeScriptNum (x * 7) :: rest, ip := 2 }
    (.direct 1) (ByteArray.mk #[0x16]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h3 := invoke_spec_fn cert_v2_fn22_P_CONST
    { s0 with stack := ByteArray.mk #[0x16] :: encodeScriptNum (x * 7) :: rest, ip := 3 }
    (ByteArray.mk #[0x16]) v2FnBody_22
    (encodeScriptNum (x * 7) :: rest) (encodeScriptNum P :: encodeScriptNum (x * 7) :: rest) altOut fnOut 1
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_22) decode_v2FnBody_22
    ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have h4 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (x * 7) :: rest, ip := 4 }
    (x * 7) P rest rfl hcfg hact (by dsimp [s0]; decide) rfl hf7x fitsNum_P pGoldilocks_ne_zero hfMod rfl
  have htot := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4
  rw [hmodEq] at htot; exact htot

private def pPlus1Bytes : ByteArray := ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]

private theorem encodeScriptNum_pPlus1 : encodeScriptNum (P + 1) = pPlus1Bytes := by
  have h : P + 1 = Int.ofNat 18446744069414584322 := by decide
  rw [h]
  exact encodeScriptNum_of_pos_bytes 18446744069414584322 [0x02, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff] _
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem v2_ef3_sub_canonical (a b : EF3) : (EF3.sub a b).canonical := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩

def v2FnOps_24 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSwap, .opSub,
    .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opMod, .opToAltStack,
    .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSwap, .opSub,
    .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opMod, .opToAltStack,
    .push (.direct 9) pPlus1Bytes, .opSwap, .opSub,
    .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opMod,
    .opFromAltStack, .opFromAltStack]

theorem decode_v2FnBody_24 : decodeBytecode v2FnBody_24 = some v2FnOps_24 :=
  decode_of_list_eq v2FnBody_24 v2FnOps_24 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem v2FnLookup_24 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x18]) = some v2FnBody_24 := rfl

/-- **Certified `v2FnBody_24` (`ONE_M`, 38 B):** computes `EF3.sub EF3.one a = 1 - a` in `F_{p³}`. -/
theorem cert_v2_fn24_ONE_M :
    FnSpec v2FnOps_24 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 29 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (rest : List ByteArray),
        a.canonical ∧
        sin = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.sub EF3.one a).c2 ::
               encodeScriptNum (EF3.sub EF3.one a).c1 ::
               encodeScriptNum (EF3.sub EF3.one a).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, a, rest, ha, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hr2 : Int.tmod (P - a.c2) P = (EF3.sub EF3.one a).c2 := by
    have hnn : 0 ≤ P - a.c2 := by have := ha.2.2.2; omega
    rw [tmod_eq_emod_of_nonneg _ _ hnn (by decide)]
    unfold EF3.sub EF3.one fSub; dsimp only
    have h2 : (P - a.c2) = (0 - a.c2) + P := by omega
    rw [h2]
  have hr1 : Int.tmod (P - a.c1) P = (EF3.sub EF3.one a).c1 := by
    have hnn : 0 ≤ P - a.c1 := by have := ha.2.1.2; omega
    rw [tmod_eq_emod_of_nonneg _ _ hnn (by decide)]
    unfold EF3.sub EF3.one fSub; dsimp only
    have h2 : (P - a.c1) = (0 - a.c1) + P := by omega
    rw [h2]
  have hr0 : Int.tmod (P + 1 - a.c0) P = (EF3.sub EF3.one a).c0 := by
    have hnn : 0 ≤ P + 1 - a.c0 := by have := ha.1.2; omega
    rw [tmod_eq_emod_of_nonneg _ _ hnn (by decide)]
    unfold EF3.sub EF3.one fSub; dsimp only
    have h2 : (P + 1 - a.c0) = (1 - a.c0) + P := by omega
    rw [h2]
  have hfP1 : FitsNum (P + 1) := fitsNum_of_nonneg_lt (bound := P + 2) (by decide) (by decide) (by decide)
  have hfSub2 : FitsNum (P - a.c2) := fitsNum_of_nonneg_lt (bound := P + 1) (by have := ha.2.2.2; omega) (by have := ha.2.2.1; omega) (by decide)
  have hfSub1 : FitsNum (P - a.c1) := fitsNum_of_nonneg_lt (bound := P + 1) (by have := ha.2.1.2; omega) (by have := ha.2.1.1; omega) (by decide)
  have hfSub0 : FitsNum (P + 1 - a.c0) := fitsNum_of_nonneg_lt (bound := P + 2) (by have := ha.1.2; omega) (by have := ha.1.1; omega) (by decide)
  have hcanR : (EF3.sub EF3.one a).canonical := v2_ef3_sub_canonical EF3.one a
  let s0 : VmState := {
    ops := v2FnOps_24, ip := 0, codeSep := cs,
    stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push s0 (.direct 1) (ByteArray.mk #[0x16]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h1 := invoke_spec_fn cert_v2_fn22_P_CONST { s0 with stack := ByteArray.mk #[0x16] :: s0.stack, ip := 1 }
    (ByteArray.mk #[0x16]) v2FnBody_22 s0.stack (encodeScriptNum P :: s0.stack) altOut fnOut 1
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_22) decode_v2FnBody_22 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have h2 := step1_swap { s0 with stack := encodeScriptNum P :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 2 }
    (encodeScriptNum P) (encodeScriptNum a.c2) (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h3 := step1_sub { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum P :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 3 }
    P a.c2 (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl fitsNum_P (fitsNum_canon ha.2.2) hfSub2 rfl
  have h4 := step1_push { s0 with stack := encodeScriptNum (P - a.c2) :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 4 }
    (.direct 1) (ByteArray.mk #[0x16]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h5 := invoke_spec_fn cert_v2_fn22_P_CONST
    { s0 with stack := ByteArray.mk #[0x16] :: encodeScriptNum (P - a.c2) :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 5 }
    (ByteArray.mk #[0x16]) v2FnBody_22
    (encodeScriptNum (P - a.c2) :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    (encodeScriptNum P :: encodeScriptNum (P - a.c2) :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) altOut fnOut 1
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_22) decode_v2FnBody_22 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have h6 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (P - a.c2) :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 6 }
    (P - a.c2) P (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hfSub2 fitsNum_P pGoldilocks_ne_zero (by rw [hr2]; exact fitsNum_canon hcanR.2.2) rfl
  rw [hr2] at h6
  have h7 := step1_toAltStack { s0 with stack := encodeScriptNum (EF3.sub EF3.one a).c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 7 }
    (encodeScriptNum (EF3.sub EF3.one a).c2) (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  let alt1 := encodeScriptNum (EF3.sub EF3.one a).c2 :: altOut
  have h8 := step1_push { s0 with stack := encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 8 }
    (.direct 1) (ByteArray.mk #[0x16]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h9 := invoke_spec_fn cert_v2_fn22_P_CONST
    { s0 with stack := ByteArray.mk #[0x16] :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 9 }
    (ByteArray.mk #[0x16]) v2FnBody_22 (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    (encodeScriptNum P :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) alt1 fnOut 1
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_22) decode_v2FnBody_22 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have h10 := step1_swap { s0 with stack := encodeScriptNum P :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 10 }
    (encodeScriptNum P) (encodeScriptNum a.c1) (encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h11 := step1_sub { s0 with stack := encodeScriptNum a.c1 :: encodeScriptNum P :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 11 }
    P a.c1 (encodeScriptNum a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl fitsNum_P (fitsNum_canon ha.2.1) hfSub1 rfl
  have h12 := step1_push { s0 with stack := encodeScriptNum (P - a.c1) :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 12 }
    (.direct 1) (ByteArray.mk #[0x16]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h13 := invoke_spec_fn cert_v2_fn22_P_CONST
    { s0 with stack := ByteArray.mk #[0x16] :: encodeScriptNum (P - a.c1) :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 13 }
    (ByteArray.mk #[0x16]) v2FnBody_22 (encodeScriptNum (P - a.c1) :: encodeScriptNum a.c0 :: rest)
    (encodeScriptNum P :: encodeScriptNum (P - a.c1) :: encodeScriptNum a.c0 :: rest) alt1 fnOut 1
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_22) decode_v2FnBody_22 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have h14 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (P - a.c1) :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 14 }
    (P - a.c1) P (encodeScriptNum a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hfSub1 fitsNum_P pGoldilocks_ne_zero (by rw [hr1]; exact fitsNum_canon hcanR.2.1) rfl
  rw [hr1] at h14
  have h15 := step1_toAltStack { s0 with stack := encodeScriptNum (EF3.sub EF3.one a).c1 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 15 }
    (encodeScriptNum (EF3.sub EF3.one a).c1) (encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  let alt2 := encodeScriptNum (EF3.sub EF3.one a).c1 :: alt1
  have h16 := step1_push { s0 with stack := encodeScriptNum a.c0 :: rest, altStack := alt2, ip := 16 }
    (.direct 9) pPlus1Bytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pPlus1] at h16
  have h17 := step1_swap { s0 with stack := encodeScriptNum (P + 1) :: encodeScriptNum a.c0 :: rest, altStack := alt2, ip := 17 }
    (encodeScriptNum (P + 1)) (encodeScriptNum a.c0) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h18 := step1_sub { s0 with stack := encodeScriptNum a.c0 :: encodeScriptNum (P + 1) :: rest, altStack := alt2, ip := 18 }
    (P + 1) a.c0 rest rfl hcfg hact (by dsimp [s0]; decide) rfl hfP1 (fitsNum_canon ha.1) hfSub0 rfl
  have h19 := step1_push { s0 with stack := encodeScriptNum (P + 1 - a.c0) :: rest, altStack := alt2, ip := 19 }
    (.direct 1) (ByteArray.mk #[0x16]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h20 := invoke_spec_fn cert_v2_fn22_P_CONST
    { s0 with stack := ByteArray.mk #[0x16] :: encodeScriptNum (P + 1 - a.c0) :: rest, altStack := alt2, ip := 20 }
    (ByteArray.mk #[0x16]) v2FnBody_22 (encodeScriptNum (P + 1 - a.c0) :: rest)
    (encodeScriptNum P :: encodeScriptNum (P + 1 - a.c0) :: rest) alt2 fnOut 1
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_22) decode_v2FnBody_22 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have h21 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (P + 1 - a.c0) :: rest, altStack := alt2, ip := 21 }
    (P + 1 - a.c0) P rest rfl hcfg hact (by dsimp [s0]; decide) rfl hfSub0 fitsNum_P pGoldilocks_ne_zero (by rw [hr0]; exact fitsNum_canon hcanR.1) rfl
  rw [hr0] at h21
  have h22 := step1_fromAltStack { s0 with stack := encodeScriptNum (EF3.sub EF3.one a).c0 :: rest, altStack := alt2, ip := 22 }
    (encodeScriptNum (EF3.sub EF3.one a).c1) alt1 rfl hact (by dsimp [s0]; decide) rfl rfl
  have h23 := step1_fromAltStack { s0 with stack := encodeScriptNum (EF3.sub EF3.one a).c1 :: encodeScriptNum (EF3.sub EF3.one a).c0 :: rest, altStack := alt1, ip := 23 }
    (encodeScriptNum (EF3.sub EF3.one a).c2) altOut rfl hact (by dsimp [s0]; decide) rfl rfl
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h8 h9) h10) h11) h12) h13) h14) h15
  have hC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h16 h17) h18) h19) h20) h21) h22) h23
  exact runsTo_trans (runsTo_trans hA hB) hC

def v2FnOps_15 : Array Opcode := #[.opSmallInt 3, .opInvoke, .push .op0 ByteArray.empty, .opInvoke]
theorem decode_v2FnBody_15 : decodeBytecode v2FnBody_15 = some v2FnOps_15 :=
  decode_of_list_eq v2FnBody_15 v2FnOps_15 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_15 : fnLookup whirD13v2_fnTable (encodeScriptNum 15) = some v2FnBody_15 := by
  rw [show encodeScriptNum 15 = ByteArray.mk #[0x0f] from encodeScriptNum_of_pos_bytes 15 [0x0f] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

/-- **Certified `v2FnBody_15` (`PICK0_MULE`, 4 B):** multiplies `a` by `decodeEF3_24 (blob[0..24))` picked at depth `k`. -/
theorem cert_v2_fn15_PICK0_MULE :
    FnSpec v2FnOps_15 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 85 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (blob : ByteArray) (a : EF3) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ a.canonical ∧
        (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)[k]? = some blob ∧
        24 ≤ blob.size ∧ (decodeEF3_24 (blob.extract 0 24)).canonical ∧
        sin = encodeScriptNum (Int.ofNat k) ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.mul a (decodeEF3_24 (blob.extract 0 24))).c2 ::
               encodeScriptNum (EF3.mul a (decodeEF3_24 (blob.extract 0 24))).c1 ::
               encodeScriptNum (EF3.mul a (decodeEF3_24 (blob.extract 0 24))).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, k, blob, a, rest, hfk, ha, hget, hsz, hbcan, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let b := decodeEF3_24 (blob.extract 0 24)
  let tail := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest
  let s0 : VmState := {
    ops := v2FnOps_15, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat k) :: tail,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_smallInt s0 3 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := invoke_spec_fn cert_v2_fn3_PICK_GET_EF0
    { s0 with stack := encodeScriptNum 3 :: encodeScriptNum (Int.ofNat k) :: tail, ip := 1 }
    (encodeScriptNum 3) v2FnBody_3 (encodeScriptNum (Int.ofNat k) :: tail)
    (encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: tail) altOut fnOut 35
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_3) decode_v2FnBody_3
    ⟨hcfg, htbl, rfl, rfl, rfl, k, blob, tail, hfk, hget, hsz, rfl, rfl⟩
  have h2 := step1_push { s0 with stack := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: tail, ip := 2 }
    .op0 ByteArray.empty rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h3 := invoke_spec_fn cert_v2_fn0_MULE
    { s0 with stack := ByteArray.empty :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: tail, ip := 3 }
    ByteArray.empty v2FnBody_0
    (encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: tail)
    (encodeScriptNum (EF3.mul a b).c2 :: encodeScriptNum (EF3.mul a b).c1 :: encodeScriptNum (EF3.mul a b).c0 :: rest)
    altOut fnOut 46 rfl hact (by dsimp [s0]; decide) rfl rfl
    (v2FnLookup_of_hasTable htbl v2FnLookup_0) decode_v2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, a, b, rest, ha, hbcan, rfl, rfl⟩
  exact runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3

def v2FnOps_11 : Array Opcode := #[.opSmallInt 16, .opInvoke, .push .op0 ByteArray.empty, .opInvoke]
theorem decode_v2FnBody_11 : decodeBytecode v2FnBody_11 = some v2FnOps_11 :=
  decode_of_list_eq v2FnBody_11 v2FnOps_11 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_11 : fnLookup whirD13v2_fnTable (encodeScriptNum 11) = some v2FnBody_11 := by
  rw [show encodeScriptNum 11 = ByteArray.mk #[0x0b] from encodeScriptNum_of_pos_bytes 11 [0x0b] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

/-- **Certified `v2FnBody_11` (`GET_EF_MULE`, 4 B):** slices `blob[off..off+24)` and multiplies into `a`. -/
theorem cert_v2_fn11_GET_EF_MULE :
    FnSpec v2FnOps_11 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 81 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob : ByteArray) (off : Nat) (a : EF3) (rest : List ByteArray),
        FitsNum (Int.ofNat off) ∧ off + 24 ≤ blob.size ∧ a.canonical ∧
        (decodeEF3_24 (blob.extract off (off + 24))).canonical ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.mul a (decodeEF3_24 (blob.extract off (off + 24)))).c2 ::
               encodeScriptNum (EF3.mul a (decodeEF3_24 (blob.extract off (off + 24)))).c1 ::
               encodeScriptNum (EF3.mul a (decodeEF3_24 (blob.extract off (off + 24)))).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, blob, off, a, rest, hfit, hbd, ha, hbcan, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let b := decodeEF3_24 (blob.extract off (off + 24))
  let tail := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest
  let s0 : VmState := {
    ops := v2FnOps_11, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat off) :: blob :: tail,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_smallInt s0 16 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := invoke_spec_fn cert_v2_fn16_GET_EF
    { s0 with stack := encodeScriptNum 16 :: encodeScriptNum (Int.ofNat off) :: blob :: tail, ip := 1 }
    (encodeScriptNum 16) v2FnBody_16 (encodeScriptNum (Int.ofNat off) :: blob :: tail)
    (encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: tail) altOut fnOut 31
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_16) decode_v2FnBody_16
    ⟨hcfg, htbl, rfl, rfl, rfl, blob, off, tail, hfit, hbd, rfl, rfl⟩
  have h2 := step1_push { s0 with stack := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: tail, ip := 2 }
    .op0 ByteArray.empty rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h3 := invoke_spec_fn cert_v2_fn0_MULE
    { s0 with stack := ByteArray.empty :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: tail, ip := 3 }
    ByteArray.empty v2FnBody_0
    (encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: tail)
    (encodeScriptNum (EF3.mul a b).c2 :: encodeScriptNum (EF3.mul a b).c1 :: encodeScriptNum (EF3.mul a b).c0 :: rest)
    altOut fnOut 46 rfl hact (by dsimp [s0]; decide) rfl rfl
    (v2FnLookup_of_hasTable htbl v2FnLookup_0) decode_v2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, a, b, rest, ha, hbcan, rfl, rfl⟩
  exact runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3

def v2FnOps_20 : Array Opcode := #[.opSmallInt 3, .opInvoke, .opSmallInt 8, .opInvoke]
theorem decode_v2FnBody_20 : decodeBytecode v2FnBody_20 = some v2FnOps_20 :=
  decode_of_list_eq v2FnBody_20 v2FnOps_20 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_20 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x14]) = some v2FnBody_20 := rfl

/-- **Certified `v2FnBody_20` (`PICK0_SUBE`, 4 B):** subtracts `decodeEF3_24 (blob[0..24))` picked at depth `k` from `a`. -/
theorem cert_v2_fn20_PICK0_SUBE :
    FnSpec v2FnOps_20 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 63 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (blob : ByteArray) (a : EF3) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ a.canonical ∧
        (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)[k]? = some blob ∧
        24 ≤ blob.size ∧ (decodeEF3_24 (blob.extract 0 24)).canonical ∧
        sin = encodeScriptNum (Int.ofNat k) ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.sub a (decodeEF3_24 (blob.extract 0 24))).c2 ::
               encodeScriptNum (EF3.sub a (decodeEF3_24 (blob.extract 0 24))).c1 ::
               encodeScriptNum (EF3.sub a (decodeEF3_24 (blob.extract 0 24))).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, k, blob, a, rest, hfk, ha, hget, hsz, hbcan, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let b := decodeEF3_24 (blob.extract 0 24)
  let tail := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest
  let s0 : VmState := {
    ops := v2FnOps_20, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat k) :: tail,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_smallInt s0 3 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := invoke_spec_fn cert_v2_fn3_PICK_GET_EF0
    { s0 with stack := encodeScriptNum 3 :: encodeScriptNum (Int.ofNat k) :: tail, ip := 1 }
    (encodeScriptNum 3) v2FnBody_3 (encodeScriptNum (Int.ofNat k) :: tail)
    (encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: tail) altOut fnOut 35
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_3) decode_v2FnBody_3
    ⟨hcfg, htbl, rfl, rfl, rfl, k, blob, tail, hfk, hget, hsz, rfl, rfl⟩
  have h2 := step1_smallInt { s0 with stack := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: tail, ip := 2 }
    8 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := invoke_spec_fn cert_v2_fn8_SUBE
    { s0 with stack := encodeScriptNum 8 :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: tail, ip := 3 }
    (encodeScriptNum 8) v2FnBody_8
    (encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: tail)
    (encodeScriptNum (EF3.sub a b).c2 :: encodeScriptNum (EF3.sub a b).c1 :: encodeScriptNum (EF3.sub a b).c0 :: rest)
    altOut fnOut 24 rfl hact (by dsimp [s0]; decide) rfl rfl
    (v2FnLookup_of_hasTable htbl v2FnLookup_8) decode_v2FnBody_8
    ⟨hcfg, rfl, rfl, rfl, a, b, rest, ha, hbcan, rfl, rfl⟩
  exact runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3

def v2FnOps_21 : Array Opcode :=
  #[.opSmallInt 16, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .push .op0 ByteArray.empty, .opInvoke]
theorem decode_v2FnBody_21 : decodeBytecode v2FnBody_21 = some v2FnOps_21 :=
  decode_of_list_eq v2FnBody_21 v2FnOps_21 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_21 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x15]) = some v2FnBody_21 := rfl

/-- **Certified `v2FnBody_21` (`GET_ONE_M_MULE`, 7 B):** computes `a * (1 - decodeEF3_24 (blob[off..off+24)))`. -/
theorem cert_v2_fn21_GET_ONE_M_MULE :
    FnSpec v2FnOps_21 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 112 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob : ByteArray) (off : Nat) (a : EF3) (rest : List ByteArray),
        FitsNum (Int.ofNat off) ∧ off + 24 ≤ blob.size ∧ a.canonical ∧
        (decodeEF3_24 (blob.extract off (off + 24))).canonical ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.mul a (EF3.sub EF3.one (decodeEF3_24 (blob.extract off (off + 24))))).c2 ::
               encodeScriptNum (EF3.mul a (EF3.sub EF3.one (decodeEF3_24 (blob.extract off (off + 24))))).c1 ::
               encodeScriptNum (EF3.mul a (EF3.sub EF3.one (decodeEF3_24 (blob.extract off (off + 24))))).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, blob, off, a, rest, hfit, hbd, ha, hbcan, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let b := decodeEF3_24 (blob.extract off (off + 24))
  let omb := EF3.sub EF3.one b
  let tail := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest
  let s0 : VmState := {
    ops := v2FnOps_21, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat off) :: blob :: tail,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_smallInt s0 16 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := invoke_spec_fn cert_v2_fn16_GET_EF
    { s0 with stack := encodeScriptNum 16 :: encodeScriptNum (Int.ofNat off) :: blob :: tail, ip := 1 }
    (encodeScriptNum 16) v2FnBody_16 (encodeScriptNum (Int.ofNat off) :: blob :: tail)
    (encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: tail) altOut fnOut 31
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_16) decode_v2FnBody_16
    ⟨hcfg, htbl, rfl, rfl, rfl, blob, off, tail, hfit, hbd, rfl, rfl⟩
  have h2 := step1_push { s0 with stack := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: tail, ip := 2 }
    (.direct 1) (ByteArray.mk #[0x18]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h3 := invoke_spec_fn cert_v2_fn24_ONE_M
    { s0 with stack := ByteArray.mk #[0x18] :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: tail, ip := 3 }
    (ByteArray.mk #[0x18]) v2FnBody_24
    (encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: tail)
    (encodeScriptNum omb.c2 :: encodeScriptNum omb.c1 :: encodeScriptNum omb.c0 :: tail) altOut fnOut 29
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_24) decode_v2FnBody_24
    ⟨hcfg, htbl, rfl, rfl, rfl, b, tail, hbcan, rfl, rfl⟩
  have h4 := step1_push { s0 with stack := encodeScriptNum omb.c2 :: encodeScriptNum omb.c1 :: encodeScriptNum omb.c0 :: tail, ip := 4 }
    .op0 ByteArray.empty rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h5 := invoke_spec_fn cert_v2_fn0_MULE
    { s0 with stack := ByteArray.empty :: encodeScriptNum omb.c2 :: encodeScriptNum omb.c1 :: encodeScriptNum omb.c0 :: tail, ip := 5 }
    ByteArray.empty v2FnBody_0
    (encodeScriptNum omb.c2 :: encodeScriptNum omb.c1 :: encodeScriptNum omb.c0 :: tail)
    (encodeScriptNum (EF3.mul a omb).c2 :: encodeScriptNum (EF3.mul a omb).c1 :: encodeScriptNum (EF3.mul a omb).c0 :: rest)
    altOut fnOut 46 rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_0) decode_v2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, a, omb, rest, ha, v2_ef3_sub_canonical EF3.one b, rfl, rfl⟩
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5

def v2FnOps_25 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opSmallInt 11, .opInvoke]
theorem decode_v2FnBody_25 : decodeBytecode v2FnBody_25 = some v2FnOps_25 :=
  decode_of_list_eq v2FnBody_25 v2FnOps_25 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_25 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x19]) = some v2FnBody_25 := rfl

/-- **Certified `v2FnBody_25` (`PICK_OFF72_MULE`, 5 B):** picks `blob` at depth `k`, slices at offset 72, and multiplies into `a`. -/
theorem cert_v2_fn25_PICK_OFF72_MULE :
    FnSpec v2FnOps_25 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 85 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (blob : ByteArray) (a : EF3) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ a.canonical ∧
        (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)[k]? = some blob ∧
        96 ≤ blob.size ∧ (decodeEF3_24 (blob.extract 72 96)).canonical ∧
        sin = encodeScriptNum (Int.ofNat k) ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.mul a (decodeEF3_24 (blob.extract 72 96))).c2 ::
               encodeScriptNum (EF3.mul a (decodeEF3_24 (blob.extract 72 96))).c1 ::
               encodeScriptNum (EF3.mul a (decodeEF3_24 (blob.extract 72 96))).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, k, blob, a, rest, hfk, ha, hget, hsz, hbcan, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have h72 : encodeScriptNum (Int.ofNat 72) = ByteArray.mk #[0x48] :=
    encodeScriptNum_of_pos_bytes 72 [0x48] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  let tail := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest
  let s0 : VmState := {
    ops := v2FnOps_25, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat k) :: tail,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_pick s0 k blob tail rfl hcfg hact (by dsimp [s0]; decide) rfl hfk rfl hget
  have h1 := step1_push { s0 with stack := blob :: tail, ip := 1 } (.direct 1) (ByteArray.mk #[0x48]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← h72] at h1
  have h2 := step1_smallInt { s0 with stack := encodeScriptNum (Int.ofNat 72) :: blob :: tail, ip := 2 } 11 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := invoke_spec_fn cert_v2_fn11_GET_EF_MULE
    { s0 with stack := encodeScriptNum 11 :: encodeScriptNum (Int.ofNat 72) :: blob :: tail, ip := 3 }
    (encodeScriptNum 11) v2FnBody_11
    (encodeScriptNum (Int.ofNat 72) :: blob :: tail)
    (encodeScriptNum (EF3.mul a (decodeEF3_24 (blob.extract 72 96))).c2 ::
     encodeScriptNum (EF3.mul a (decodeEF3_24 (blob.extract 72 96))).c1 ::
     encodeScriptNum (EF3.mul a (decodeEF3_24 (blob.extract 72 96))).c0 :: rest) altOut fnOut 81
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_11) decode_v2FnBody_11
    ⟨hcfg, htbl, rfl, rfl, rfl, blob, 72, a, rest, fitsNum_small 72 (by decide), by omega, ha, hbcan, rfl, rfl⟩
  exact runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3

/-! ## Section 5: Direct 24B→17B-Lane Kronecker Packers (`49`, `50`) & Field Pow/Horner (`39`, `89`, `65`, `47`) -/

private theorem v2_decodeNatLE_append : ∀ (l1 l2 : List UInt8),
    decodeNatLE (l1 ++ l2) = decodeNatLE l1 + decodeNatLE l2 * 256 ^ l1.length
  | [], l2 => by simp [decodeNatLE]
  | b :: bs, l2 => by
    simp only [List.cons_append, decodeNatLE, List.length_cons, Nat.pow_succ]
    rw [v2_decodeNatLE_append bs l2]
    have hmul : (decodeNatLE bs + decodeNatLE l2 * 256 ^ bs.length) * 256 =
        decodeNatLE bs * 256 + decodeNatLE l2 * (256 ^ bs.length * 256) := by
      rw [Nat.add_mul, Nat.mul_assoc]
    omega

private theorem v2_decodeNatLE_append_zeros9 (l : List UInt8) :
    decodeNatLE (l ++ [0, 0, 0, 0, 0, 0, 0, 0, 0]) = decodeNatLE l := by
  rw [v2_decodeNatLE_append]; have hz : decodeNatLE [0, 0, 0, 0, 0, 0, 0, 0, 0] = 0 := rfl; rw [hz]; omega

theorem v2_decode_pk24_to_17_right (b0 b1 b2 : ByteArray)
    (h0 : b0.size = 8) (h1 : b1.size = 8) (h2 : b2.size = 8) :
    let c0 := decodeScriptNum (b0 ++ ByteArray.mk #[0x00])
    let c1 := decodeScriptNum (b1 ++ ByteArray.mk #[0x00])
    let c2 := decodeScriptNum (b2 ++ ByteArray.mk #[0x00])
    let a : EF3 := { c0 := c0, c1 := c1, c2 := c2 }
    let packed := b0 ++ (v2Zeros9 ++ (b1 ++ (v2Zeros9 ++ (b2 ++ ByteArray.mk #[0x00]))))
    decodeScriptNum packed = pack17 a ∧ packed.data.size = 43 ∧ FitsNum (pack17 a) := by
  intro c0 c1 c2 a packed
  have hl0 : b0.data.toList.length = 8 := h0
  have hl1 : b1.data.toList.length = 8 := h1
  have hl2 : b2.data.toList.length = 8 := h2
  have hc0 : c0 = Int.ofNat (decodeNatLE b0.data.toList) := decodeScriptNum_append_zeroByte b0
  have hc1 : c1 = Int.ofNat (decodeNatLE b1.data.toList) := decodeScriptNum_append_zeroByte b1
  have hc2 : c2 = Int.ofNat (decodeNatLE b2.data.toList) := decodeScriptNum_append_zeroByte b2
  have hlt0 : decodeNatLE b0.data.toList < 256 ^ 8 := by have := decodeNatLE_lt_256_pow b0.data.toList; rw [hl0] at this; exact this
  have hlt1 : decodeNatLE b1.data.toList < 256 ^ 8 := by have := decodeNatLE_lt_256_pow b1.data.toList; rw [hl1] at this; exact this
  have hlt2 : decodeNatLE b2.data.toList < 256 ^ 8 := by have := decodeNatLE_lt_256_pow b2.data.toList; rw [hl2] at this; exact this
  let prefix42 := b0.data.toList ++ [0, 0, 0, 0, 0, 0, 0, 0, 0] ++
                  b1.data.toList ++ [0, 0, 0, 0, 0, 0, 0, 0, 0] ++ b2.data.toList
  have hpackedEq : packed = ByteArray.mk prefix42.toArray ++ ByteArray.mk #[0x00] := by
    apply ba_ext; apply Array.ext_iff.mpr; constructor
    · simp only [packed, v2Zeros9, prefix42, ba_data_append, Array.size_append, List.size_toArray,
                 List.length_append, List.length_cons, List.length_nil]
      change b0.size + (9 + (b1.size + (9 + (b2.size + 1)))) = b0.data.toList.length + 9 + b1.data.toList.length + 9 + b2.data.toList.length + 1
      omega
    · intro i hi1 hi2
      have hlist : packed.data.toList = (ByteArray.mk prefix42.toArray ++ ByteArray.mk #[0x00]).data.toList := by
        simp only [packed, v2Zeros9, prefix42, ba_data_append, Array.toList_append, List.toList_toArray, List.append_assoc]
      have hget : packed.data.toList[i]'(by simpa using hi1) =
          (ByteArray.mk prefix42.toArray ++ ByteArray.mk #[0x00]).data.toList[i]'(by simpa using hi2) := by
        simp only [hlist]
      exact hget
  have hlen : packed.data.size = 43 := by
    rw [hpackedEq, ba_data_append, Array.size_append, List.size_toArray]
    simp only [prefix42, List.length_append, List.length_cons, List.length_nil, hl0, hl1, hl2]; decide
  have hdec : decodeScriptNum packed = Int.ofNat (decodeNatLE prefix42) := by
    rw [hpackedEq, decodeScriptNum_append_zeroByte]
  have hnat : decodeNatLE prefix42 =
      decodeNatLE b0.data.toList + decodeNatLE b1.data.toList * 256 ^ 17 + decodeNatLE b2.data.toList * 256 ^ 34 := by
    dsimp only [prefix42]
    rw [v2_decodeNatLE_append, v2_decodeNatLE_append_zeros9, v2_decodeNatLE_append, v2_decodeNatLE_append_zeros9]
    simp only [List.length_append, List.length_cons, List.length_nil, hl0, hl1]
  have hpkEq : decodeScriptNum packed = pack17 a := by
    rw [hdec, hnat]; dsimp only [pack17, a]; rw [hc0, hc1, hc2]
    have h136 : ((256 ^ 17 : Nat) : Int) = B136 := by decide
    have h272 : ((256 ^ 34 : Nat) : Int) = B272 := by decide
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, h136, h272]
  have hfit : FitsNum (pack17 a) := by
    rw [← hpkEq, hdec, hnat]
    refine fitsNum_of_nonneg_lt (bound := Int.ofNat (256 ^ 45)) (Int.natCast_nonneg _) ?_ (by decide)
    have hpow : 256 ^ 8 + 256 ^ 8 * 256 ^ 17 + 256 ^ 8 * 256 ^ 34 ≤ 256 ^ 45 := by decide
    have hm1 : decodeNatLE b1.data.toList * 256 ^ 17 ≤ 256 ^ 8 * 256 ^ 17 := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt1)
    have hm2 : decodeNatLE b2.data.toList * 256 ^ 34 ≤ 256 ^ 8 * 256 ^ 34 := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt2)
    exact Int.ofNat_lt.mpr (by omega)
  exact ⟨hpkEq, hlen, hfit⟩

def v2FnOps_49 : Array Opcode :=
  #[.opSwap, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit,
    .push (.direct 1) (ByteArray.mk #[0x00]), .opCat,
    .push (.direct 9) v2Zeros9, .opSwap, .opCat, .opCat,
    .push (.direct 9) v2Zeros9, .opSwap, .opCat, .opCat, .opBin2Num]

theorem decode_v2FnBody_49 : decodeBytecode v2FnBody_49 = some v2FnOps_49 :=
  decode_of_list_eq v2FnBody_49 v2FnOps_49 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_49 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x31]) = some v2FnBody_49 := rfl

/-- **Certified `v2FnBody_49` (`SWAP_PK24_TO_17`, 35 B):** swaps under TOS and packs a 24B `EF3`
    directly into its 17B-slot Kronecker integer `pack17 (decodeEF3_24 bs)`! -/
theorem cert_v2_fn49_SWAP_PK24_TO_17 :
    FnSpec v2FnOps_49 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 16 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (top bs : ByteArray) (rest : List ByteArray),
        bs.size = 24 ∧
        sin = top :: bs :: rest ∧
        sout = encodeScriptNum (pack17 (decodeEF3_24 bs)) :: top :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, top, bs, rest, hbs, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let b0 := bs.extract 0 8; let b1 := bs.extract 8 16; let b2 := bs.extract 16 24
  have hremSz : (bs.extract 8 24).size = 16 := by rw [ba_size_extract bs 8 24 (by decide), hbs]; decide
  have hb1Eq : (bs.extract 8 24).extract 0 8 = b1 := ba_extract_extract bs 8 24 0 8 (by decide) (by decide)
  have hb2Eq : (bs.extract 8 24).extract 8 16 = b2 := ba_extract_extract bs 8 24 8 8 (by decide) (by decide)
  have hb0Sz : b0.size = 8 := by rw [ba_size_extract bs 0 8 (by decide), hbs]; decide
  have hb1Sz : b1.size = 8 := by rw [ba_size_extract bs 8 16 (by decide), hbs]; decide
  have hb2Sz : b2.size = 8 := by rw [ba_size_extract bs 16 24 (by decide), hbs]; decide
  have ⟨hpkEq, hpkLen, hpkFit⟩ := v2_decode_pk24_to_17_right b0 b1 b2 hb0Sz hb1Sz hb2Sz
  let z2 := b2 ++ ByteArray.mk #[0x00]
  let z2p := v2Zeros9 ++ z2
  let z12 := b1 ++ z2p
  let z12p := v2Zeros9 ++ z12
  let packed := b0 ++ z12p
  have hs_z2 : z2.data.size = 9 := by rw [ba_data_append, Array.size_append]; change b2.size + 1 = 9; omega
  have hs_z2p : z2p.data.size = 18 := by rw [ba_data_append, Array.size_append]; change 9 + z2.data.size = 18; omega
  have hs_z12 : z12.data.size = 26 := by rw [ba_data_append, Array.size_append]; change b1.size + z2p.data.size = 26; omega
  have hs_z12p : z12p.data.size = 35 := by rw [ba_data_append, Array.size_append]; change 9 + z12.data.size = 35; omega
  let s0 : VmState := {
    ops := v2FnOps_49, ip := 0, codeSep := cs, stack := top :: bs :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h8 : FitsNum 8 := fitsNum_small 8 (by decide)
  have h0 := step1_swap s0 top bs rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h1 := step1_smallInt { s0 with stack := bs :: top :: rest, ip := 1 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h2 := step1_split { s0 with stack := encodeScriptNum 8 :: bs :: top :: rest, ip := 2 } 8 bs (top :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl h8 rfl (by omega)
  rw [hbs] at h2
  have h3 := step1_smallInt { s0 with stack := bs.extract 8 24 :: b0 :: top :: rest, ip := 3 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h4 := step1_split { s0 with stack := encodeScriptNum 8 :: bs.extract 8 24 :: b0 :: top :: rest, ip := 4 } 8 (bs.extract 8 24) (b0 :: top :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl h8 rfl (by omega)
  rw [hremSz, hb1Eq, hb2Eq] at h4
  have h5 := step1_push { s0 with stack := b2 :: b1 :: b0 :: top :: rest, ip := 5 } (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h6 := step1_cat { s0 with stack := ByteArray.mk #[0x00] :: b2 :: b1 :: b0 :: top :: rest, ip := 6 } b2 (ByteArray.mk #[0x00]) (b1 :: b0 :: top :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by change z2.data.size ≤ 10000; omega)
  have h7 := step1_push { s0 with stack := z2 :: b1 :: b0 :: top :: rest, ip := 7 } (.direct 9) v2Zeros9 rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h8s := step1_swap { s0 with stack := v2Zeros9 :: z2 :: b1 :: b0 :: top :: rest, ip := 8 } v2Zeros9 z2 (b1 :: b0 :: top :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h9 := step1_cat { s0 with stack := z2 :: v2Zeros9 :: b1 :: b0 :: top :: rest, ip := 9 } v2Zeros9 z2 (b1 :: b0 :: top :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by change z2p.data.size ≤ 10000; omega)
  have h10 := step1_cat { s0 with stack := z2p :: b1 :: b0 :: top :: rest, ip := 10 } b1 z2p (b0 :: top :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by change z12.data.size ≤ 10000; omega)
  have h11 := step1_push { s0 with stack := z12 :: b0 :: top :: rest, ip := 11 } (.direct 9) v2Zeros9 rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h12 := step1_swap { s0 with stack := v2Zeros9 :: z12 :: b0 :: top :: rest, ip := 12 } v2Zeros9 z12 (b0 :: top :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h13 := step1_cat { s0 with stack := z12 :: v2Zeros9 :: b0 :: top :: rest, ip := 13 } v2Zeros9 z12 (b0 :: top :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by change z12p.data.size ≤ 10000; omega)
  have h14 := step1_cat { s0 with stack := z12p :: b0 :: top :: rest, ip := 14 } b0 z12p (top :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by change packed.data.size ≤ 10000; rw [hpkLen]; decide)
  have h15 := step1_bin2num { s0 with stack := packed :: top :: rest, ip := 15 } packed (top :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by rw [hpkLen]; decide) (by rw [hpkEq]; exact hpkFit)
  rw [hpkEq] at h15
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h8s h9) h10) h11) h12) h13) h14) h15
  exact runsTo_trans hA hB

def v2FnOps_50 : Array Opcode :=
  #[.opToAltStack, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit,
    .push (.direct 1) (ByteArray.mk #[0x00]),
    .push (.direct 1) (ByteArray.mk #[0x4b]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x4b]), .opInvoke,
    .opCat, .opBin2Num]

theorem decode_v2FnBody_50 : decodeBytecode v2FnBody_50 = some v2FnOps_50 :=
  decode_of_list_eq v2FnBody_50 v2FnOps_50 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_50 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x32]) = some v2FnBody_50 := rfl

/-- **Certified `v2FnBody_50` (`PK24_TO_17_ALT`, 15 B):** saves TOS to altstack and packs 24B `EF3`
    directly into `pack17 (decodeEF3_24 bs)` via two calls to `v2FnBody_75` (`PAD9_CAT_SWAP`)! -/
theorem cert_v2_fn50_PK24_TO_17_ALT :
    FnSpec v2FnOps_50 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 22 ∧ fnOut = fn ∧
      ∃ (top bs : ByteArray) (rest : List ByteArray),
        bs.size = 24 ∧
        sin = top :: bs :: rest ∧
        sout = encodeScriptNum (pack17 (decodeEF3_24 bs)) :: rest ∧
        altOut = top :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, hfn, top, bs, rest, hbs, hsin, hsout, halt⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst hsout; subst halt
  let b0 := bs.extract 0 8; let b1 := bs.extract 8 16; let b2 := bs.extract 16 24
  have hremSz : (bs.extract 8 24).size = 16 := by rw [ba_size_extract bs 8 24 (by decide), hbs]; decide
  have hb1Eq : (bs.extract 8 24).extract 0 8 = b1 := ba_extract_extract bs 8 24 0 8 (by decide) (by decide)
  have hb2Eq : (bs.extract 8 24).extract 8 16 = b2 := ba_extract_extract bs 8 24 8 8 (by decide) (by decide)
  have hb0Sz : b0.size = 8 := by rw [ba_size_extract bs 0 8 (by decide), hbs]; decide
  have hb1Sz : b1.size = 8 := by rw [ba_size_extract bs 8 16 (by decide), hbs]; decide
  have hb2Sz : b2.size = 8 := by rw [ba_size_extract bs 16 24 (by decide), hbs]; decide
  have ⟨hpkEq, hpkLen, hpkFit⟩ := v2_decode_pk24_to_17_right b0 b1 b2 hb0Sz hb1Sz hb2Sz
  let z2 := b2 ++ ByteArray.mk #[0x00]
  let b1p := b1 ++ v2Zeros9
  let z12 := b1p ++ z2
  let b0p := b0 ++ v2Zeros9
  let packedL := b0p ++ z12
  have hassocEq : packedL = b0 ++ (v2Zeros9 ++ (b1 ++ (v2Zeros9 ++ (b2 ++ ByteArray.mk #[0x00])))) := by
    simp only [packedL, b0p, z12, b1p, z2, ba_append_assoc]
  have hpkEqL : decodeScriptNum packedL = pack17 (decodeEF3_24 bs) := by rw [hassocEq]; exact hpkEq
  have hpkLenL : packedL.data.size = 43 := by rw [hassocEq]; exact hpkLen
  have hs_z2 : z2.size = 9 := by change (b2 ++ ByteArray.mk #[0x00]).data.size = 9; rw [ba_data_append, Array.size_append]; change b2.size + 1 = 9; omega
  have hs_b1p : b1p.size = 17 := by change (b1 ++ v2Zeros9).data.size = 17; rw [ba_data_append, Array.size_append]; change b1.size + 9 = 17; omega
  let s0 : VmState := {
    ops := v2FnOps_50, ip := 0, codeSep := cs, stack := top :: bs :: rest, altStack := alt,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h8 : FitsNum 8 := fitsNum_small 8 (by decide)
  have h0 := step1_toAltStack s0 top (bs :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  let alt1 := top :: alt
  have h1 := step1_smallInt { s0 with stack := bs :: rest, altStack := alt1, ip := 1 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h2 := step1_split { s0 with stack := encodeScriptNum 8 :: bs :: rest, altStack := alt1, ip := 2 } 8 bs rest rfl hcfg hact (by dsimp [s0]; decide) rfl h8 rfl (by omega)
  rw [hbs] at h2
  have h3 := step1_smallInt { s0 with stack := bs.extract 8 24 :: b0 :: rest, altStack := alt1, ip := 3 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h4 := step1_split { s0 with stack := encodeScriptNum 8 :: bs.extract 8 24 :: b0 :: rest, altStack := alt1, ip := 4 } 8 (bs.extract 8 24) (b0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl h8 rfl (by omega)
  rw [hremSz, hb1Eq, hb2Eq] at h4
  have h5 := step1_push { s0 with stack := b2 :: b1 :: b0 :: rest, altStack := alt1, ip := 5 } (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h6 := step1_push { s0 with stack := ByteArray.mk #[0x00] :: b2 :: b1 :: b0 :: rest, altStack := alt1, ip := 6 } (.direct 1) (ByteArray.mk #[0x4b]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h7 := invoke_spec_fn cert_v2_fn75_PAD9_CAT_SWAP
    { s0 with stack := ByteArray.mk #[0x4b] :: ByteArray.mk #[0x00] :: b2 :: b1 :: b0 :: rest, altStack := alt1, ip := 7 }
    (ByteArray.mk #[0x4b]) v2FnBody_75 (ByteArray.mk #[0x00] :: b2 :: b1 :: b0 :: rest)
    (z2 :: b1p :: b0 :: rest) alt1 fnOut 5
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_75) decode_v2FnBody_75
    ⟨hcfg, rfl, rfl, rfl, ByteArray.mk #[0x00], b2, b1, b0 :: rest, by change b2.size + 1 ≤ 10000; omega, by omega, rfl, rfl⟩
  have h8s := step1_push { s0 with stack := z2 :: b1p :: b0 :: rest, altStack := alt1, ip := 8 } (.direct 1) (ByteArray.mk #[0x4b]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h9 := invoke_spec_fn cert_v2_fn75_PAD9_CAT_SWAP
    { s0 with stack := ByteArray.mk #[0x4b] :: z2 :: b1p :: b0 :: rest, altStack := alt1, ip := 9 }
    (ByteArray.mk #[0x4b]) v2FnBody_75 (z2 :: b1p :: b0 :: rest)
    (z12 :: b0p :: rest) alt1 fnOut 5
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_75) decode_v2FnBody_75
    ⟨hcfg, rfl, rfl, rfl, z2, b1p, b0, rest, by omega, by omega, rfl, rfl⟩
  have h10 := step1_cat { s0 with stack := z12 :: b0p :: rest, altStack := alt1, ip := 10 } b0p z12 rest rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by change packedL.data.size ≤ 10000; omega)
  have h11 := step1_bin2num { s0 with stack := packedL :: rest, altStack := alt1, ip := 11 } packedL rest rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by omega) (by rw [hpkEqL]; exact hpkFit)
  rw [hpkEqL] at h11
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h6 h7) h8s) h9) h10) h11
  exact runsTo_trans hA hB

def v2FnOps_39 : Array Opcode :=
  #[.opOver, .opOver, .opMul, .push (.direct 9) pGoldilocksBytes, .opMod, .opSwap]
theorem decode_v2FnBody_39 : decodeBytecode v2FnBody_39 = some v2FnOps_39 :=
  decode_of_list_eq v2FnBody_39 v2FnOps_39 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_39 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x27]) = some v2FnBody_39 := rfl

private theorem fitsNum_fpMul {x y : Int} (hx : FpCanon x) (hy : FpCanon y) : FitsNum (x * y) :=
  fitsNum_of_nonneg_lt (bound := P * P) (Int.mul_nonneg hx.1 hy.1)
    (by
      have h1 : x * y ≤ (P - 1) * y := Int.mul_le_mul_of_nonneg_right (by have := hx.2; omega) hy.1
      have h2 : (P - 1) * y < (P - 1) * P := Int.mul_lt_mul_of_pos_left hy.2 (by decide)
      have h3 : (P - 1) * P < P * P := by decide
      omega) (by decide)

private theorem fpCanon_mul_mod {x y : Int} : FpCanon ((x * y) % P) :=
  ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩

/-- **Certified `v2FnBody_39` (`MUL_MOD_P_STEP`, 15 B):** geometric progression step
    `y :: x :: rest ↦ y :: ((x * y) % P) :: x :: rest`. -/
theorem cert_v2_fn39_MUL_MOD_P_STEP :
    FnSpec v2FnOps_39 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 6 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x y : Int) (rest : List ByteArray),
        FpCanon x ∧ FpCanon y ∧
        sin = encodeScriptNum y :: encodeScriptNum x :: rest ∧
        sout = encodeScriptNum y :: encodeScriptNum ((x * y) % P) :: encodeScriptNum x :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, x, y, rest, hx, hy, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have htm : Int.tmod (x * y) P = (x * y) % P := tmod_eq_emod_of_nonneg _ _ (Int.mul_nonneg hx.1 hy.1) (by decide)
  let s0 : VmState := {
    ops := v2FnOps_39, ip := 0, codeSep := cs, stack := encodeScriptNum y :: encodeScriptNum x :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_over s0 (encodeScriptNum y) (encodeScriptNum x) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h1 := step1_over { s0 with stack := encodeScriptNum x :: encodeScriptNum y :: encodeScriptNum x :: rest, ip := 1 }
    (encodeScriptNum x) (encodeScriptNum y) (encodeScriptNum x :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h2 := step1_mul { s0 with stack := encodeScriptNum y :: encodeScriptNum x :: encodeScriptNum y :: encodeScriptNum x :: rest, ip := 2 }
    x y (encodeScriptNum y :: encodeScriptNum x :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon hx) (fitsNum_canon hy) (fitsNum_fpMul hx hy) rfl
  have h3 := step1_push { s0 with stack := encodeScriptNum (x * y) :: encodeScriptNum y :: encodeScriptNum x :: rest, ip := 3 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h3
  have h4 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (x * y) :: encodeScriptNum y :: encodeScriptNum x :: rest, ip := 4 }
    (x * y) P (encodeScriptNum y :: encodeScriptNum x :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_fpMul hx hy) fitsNum_P pGoldilocks_ne_zero (by rw [htm]; exact fitsNum_canon fpCanon_mul_mod) rfl
  rw [htm] at h4
  have h5 := step1_swap { s0 with stack := encodeScriptNum ((x * y) % P) :: encodeScriptNum y :: encodeScriptNum x :: rest, ip := 5 }
    (encodeScriptNum ((x * y) % P)) (encodeScriptNum y) (encodeScriptNum x :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5

def v2FnOps_89 : Array Opcode :=
  #[.opMul, .push (.direct 9) pGoldilocksBytes, .opMod, .opMul, .push (.direct 9) pGoldilocksBytes, .opMod]
theorem decode_v2FnBody_89 : decodeBytecode v2FnBody_89 = some v2FnOps_89 :=
  decode_of_list_eq v2FnBody_89 v2FnOps_89 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_89 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x59]) = some v2FnBody_89 := rfl

/-- **Certified `v2FnBody_89` (`MUL2_MOD_P`, 24 B):** computes `(a * ((b * c) % P)) % P`. -/
theorem cert_v2_fn89_MUL2_MOD_P :
    FnSpec v2FnOps_89 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 6 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b c : Int) (rest : List ByteArray),
        FpCanon a ∧ FpCanon b ∧ FpCanon c ∧
        sin = encodeScriptNum c :: encodeScriptNum b :: encodeScriptNum a :: rest ∧
        sout = encodeScriptNum ((a * ((b * c) % P)) % P) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, a, b, c, rest, ha, hb, hc, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let bc := (b * c) % P
  have hbc : FpCanon bc := fpCanon_mul_mod
  have htm1 : Int.tmod (b * c) P = bc := tmod_eq_emod_of_nonneg _ _ (Int.mul_nonneg hb.1 hc.1) (by decide)
  have htm2 : Int.tmod (a * bc) P = (a * bc) % P := tmod_eq_emod_of_nonneg _ _ (Int.mul_nonneg ha.1 hbc.1) (by decide)
  let s0 : VmState := {
    ops := v2FnOps_89, ip := 0, codeSep := cs,
    stack := encodeScriptNum c :: encodeScriptNum b :: encodeScriptNum a :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_mul s0 b c (encodeScriptNum a :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon hb) (fitsNum_canon hc) (fitsNum_fpMul hb hc) rfl
  have h1 := step1_push { s0 with stack := encodeScriptNum (b * c) :: encodeScriptNum a :: rest, ip := 1 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h1
  have h2 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (b * c) :: encodeScriptNum a :: rest, ip := 2 }
    (b * c) P (encodeScriptNum a :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_fpMul hb hc) fitsNum_P pGoldilocks_ne_zero (by rw [htm1]; exact fitsNum_canon hbc) rfl
  rw [htm1] at h2
  have h3 := step1_mul { s0 with stack := encodeScriptNum bc :: encodeScriptNum a :: rest, ip := 3 }
    a bc rest rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon ha) (fitsNum_canon hbc) (fitsNum_fpMul ha hbc) rfl
  have h4 := step1_push { s0 with stack := encodeScriptNum (a * bc) :: rest, ip := 4 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h4
  have h5 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (a * bc) :: rest, ip := 5 }
    (a * bc) P rest rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_fpMul ha hbc) fitsNum_P pGoldilocks_ne_zero (by rw [htm2]; exact fitsNum_canon fpCanon_mul_mod) rfl
  rw [htm2] at h5
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5

def v2FnOps_65 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x27]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x27]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x27]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x27]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x27]), .opInvoke]
theorem decode_v2FnBody_65 : decodeBytecode v2FnBody_65 = some v2FnOps_65 :=
  decode_of_list_eq v2FnBody_65 v2FnOps_65 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_65 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x41]) = some v2FnBody_65 := rfl

/-- **Certified `v2FnBody_65` (`MUL_MOD_P_5X`, 15 B):** 5-step Goldilocks geometric progression
    producing `x, x·y, x·y², x·y³, x·y⁴, x·y⁵ (mod P)` with `y` preserved on TOS. -/
theorem cert_v2_fn65_MUL_MOD_P_5X :
    FnSpec v2FnOps_65 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 40 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x y : Int) (rest : List ByteArray),
        FpCanon x ∧ FpCanon y ∧
        let x1 := (x * y) % P
        let x2 := (x1 * y) % P
        let x3 := (x2 * y) % P
        let x4 := (x3 * y) % P
        let x5 := (x4 * y) % P
        sin = encodeScriptNum y :: encodeScriptNum x :: rest ∧
        sout = encodeScriptNum y :: encodeScriptNum x5 :: encodeScriptNum x4 ::
               encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, x, y, rest, hx, hy, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let x1 := (x * y) % P; let x2 := (x1 * y) % P; let x3 := (x2 * y) % P; let x4 := (x3 * y) % P; let x5 := (x4 * y) % P
  let s0 : VmState := {
    ops := v2FnOps_65, ip := 0, codeSep := cs, stack := encodeScriptNum y :: encodeScriptNum x :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push s0 (.direct 1) (ByteArray.mk #[0x27]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h1 := invoke_spec_fn cert_v2_fn39_MUL_MOD_P_STEP
    { s0 with stack := ByteArray.mk #[0x27] :: encodeScriptNum y :: encodeScriptNum x :: rest, ip := 1 }
    (ByteArray.mk #[0x27]) v2FnBody_39 (encodeScriptNum y :: encodeScriptNum x :: rest)
    (encodeScriptNum y :: encodeScriptNum x1 :: encodeScriptNum x :: rest) altOut fnOut 6
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_39) decode_v2FnBody_39
    ⟨hcfg, rfl, rfl, rfl, x, y, rest, hx, hy, rfl, rfl⟩
  have h2 := step1_push { s0 with stack := encodeScriptNum y :: encodeScriptNum x1 :: encodeScriptNum x :: rest, ip := 2 }
    (.direct 1) (ByteArray.mk #[0x27]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h3 := invoke_spec_fn cert_v2_fn39_MUL_MOD_P_STEP
    { s0 with stack := ByteArray.mk #[0x27] :: encodeScriptNum y :: encodeScriptNum x1 :: encodeScriptNum x :: rest, ip := 3 }
    (ByteArray.mk #[0x27]) v2FnBody_39 (encodeScriptNum y :: encodeScriptNum x1 :: encodeScriptNum x :: rest)
    (encodeScriptNum y :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x :: rest) altOut fnOut 6
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_39) decode_v2FnBody_39
    ⟨hcfg, rfl, rfl, rfl, x1, y, encodeScriptNum x :: rest, fpCanon_mul_mod, hy, rfl, rfl⟩
  have h4 := step1_push { s0 with stack := encodeScriptNum y :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x :: rest, ip := 4 }
    (.direct 1) (ByteArray.mk #[0x27]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h5 := invoke_spec_fn cert_v2_fn39_MUL_MOD_P_STEP
    { s0 with stack := ByteArray.mk #[0x27] :: encodeScriptNum y :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x :: rest, ip := 5 }
    (ByteArray.mk #[0x27]) v2FnBody_39 (encodeScriptNum y :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x :: rest)
    (encodeScriptNum y :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x :: rest) altOut fnOut 6
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_39) decode_v2FnBody_39
    ⟨hcfg, rfl, rfl, rfl, x2, y, encodeScriptNum x1 :: encodeScriptNum x :: rest, fpCanon_mul_mod, hy, rfl, rfl⟩
  have h6 := step1_push { s0 with stack := encodeScriptNum y :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x :: rest, ip := 6 }
    (.direct 1) (ByteArray.mk #[0x27]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h7 := invoke_spec_fn cert_v2_fn39_MUL_MOD_P_STEP
    { s0 with stack := ByteArray.mk #[0x27] :: encodeScriptNum y :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x :: rest, ip := 7 }
    (ByteArray.mk #[0x27]) v2FnBody_39 (encodeScriptNum y :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x :: rest)
    (encodeScriptNum y :: encodeScriptNum x4 :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x :: rest) altOut fnOut 6
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_39) decode_v2FnBody_39
    ⟨hcfg, rfl, rfl, rfl, x3, y, encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x :: rest, fpCanon_mul_mod, hy, rfl, rfl⟩
  have h8 := step1_push { s0 with stack := encodeScriptNum y :: encodeScriptNum x4 :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x :: rest, ip := 8 }
    (.direct 1) (ByteArray.mk #[0x27]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h9 := invoke_spec_fn cert_v2_fn39_MUL_MOD_P_STEP
    { s0 with stack := ByteArray.mk #[0x27] :: encodeScriptNum y :: encodeScriptNum x4 :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x :: rest, ip := 9 }
    (ByteArray.mk #[0x27]) v2FnBody_39 (encodeScriptNum y :: encodeScriptNum x4 :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x :: rest)
    (encodeScriptNum y :: encodeScriptNum x5 :: encodeScriptNum x4 :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x :: rest) altOut fnOut 6
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_39) decode_v2FnBody_39
    ⟨hcfg, rfl, rfl, rfl, x4, y, encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x :: rest, fpCanon_mul_mod, hy, rfl, rfl⟩
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9

def v2FnOps_47 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke]
theorem decode_v2FnBody_47 : decodeBytecode v2FnBody_47 = some v2FnOps_47 :=
  decode_of_list_eq v2FnBody_47 v2FnOps_47 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_47 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x2f]) = some v2FnBody_47 := rfl

/-- **Certified `v2FnBody_47` (`PACK17_HORNER_PART`, 7 B):** computes `(c1 + c2 * B136) * B136`. -/
theorem cert_v2_fn47_PACK17_HORNER_PART :
    FnSpec v2FnOps_47 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 9 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (c1 c2 : Int) (rest : List ByteArray),
        FitsNum c1 ∧ FitsNum c2 ∧ FitsNum (c2 * B136) ∧
        FitsNum (c1 + c2 * B136) ∧ FitsNum ((c1 + c2 * B136) * B136) ∧
        sin = encodeScriptNum c2 :: encodeScriptNum c1 :: rest ∧
        sout = encodeScriptNum ((c1 + c2 * B136) * B136) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, c1, c2, rest, hfc1, hfc2, hfsh1, hfadd, hfsh2, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let s0 : VmState := {
    ops := v2FnOps_47, ip := 0, codeSep := cs, stack := encodeScriptNum c2 :: encodeScriptNum c1 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push s0 (.direct 1) (ByteArray.mk #[0x1c]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h1 := invoke_spec_fn cert_v2_fn28_SHL_136
    { s0 with stack := ByteArray.mk #[0x1c] :: encodeScriptNum c2 :: encodeScriptNum c1 :: rest, ip := 1 }
    (ByteArray.mk #[0x1c]) v2FnBody_28 (encodeScriptNum c2 :: encodeScriptNum c1 :: rest)
    (encodeScriptNum (c2 * B136) :: encodeScriptNum c1 :: rest) altOut fnOut 2
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_28) decode_v2FnBody_28
    ⟨hcfg, rfl, rfl, rfl, c2, encodeScriptNum c1 :: rest, hfc2, hfsh1, rfl, rfl⟩
  have h2 := step1_add { s0 with stack := encodeScriptNum (c2 * B136) :: encodeScriptNum c1 :: rest, ip := 2 }
    c1 (c2 * B136) rest rfl hcfg hact (by dsimp [s0]; decide) rfl hfc1 hfsh1 hfadd rfl
  have h3 := step1_push { s0 with stack := encodeScriptNum (c1 + c2 * B136) :: rest, ip := 3 }
    (.direct 1) (ByteArray.mk #[0x1c]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h4 := invoke_spec_fn cert_v2_fn28_SHL_136
    { s0 with stack := ByteArray.mk #[0x1c] :: encodeScriptNum (c1 + c2 * B136) :: rest, ip := 4 }
    (ByteArray.mk #[0x1c]) v2FnBody_28 (encodeScriptNum (c1 + c2 * B136) :: rest)
    (encodeScriptNum ((c1 + c2 * B136) * B136) :: rest) altOut fnOut 2
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_28) decode_v2FnBody_28
    ⟨hcfg, rfl, rfl, rfl, c1 + c2 * B136, rest, hfadd, hfsh2, rfl, rfl⟩
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4

end CashVM.WhirD13V2Cert
