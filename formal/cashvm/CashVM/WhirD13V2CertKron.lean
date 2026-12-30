import CashVM.WhirD13V2CertArith

/-!
# CashVM.WhirD13V2CertKron

Direct zero-`sorry` Lean 4 bytecode certification (Part 3) of **24 Kronecker S-box,
precomputed column-multiply, Poseidon2 MDS (`M4`, `M_E`), Lagrange, sumcheck/equality-factor,
and compositional `OP_DEFINE` functions** extracted directly from the exact shipped
`9,528`-byte `whir-m1-d13-v2/code/blob1.hex`:

- S-box & Column Engine: `108` (`SBOX7_PK`), `23` (`COLSK`), `107` (`EQ_STEP`),
  `69` (`COLW_STEP`), `27` (`GET_EF_COLW_SQE`).
- EF3 & Transcript Combinators: `36` (`DUP3_PK_ALT`), `55` (`SQE_DUP3_PK_ALT`),
  `54` (`SPLIT_ROLL6_OBS`), `64` (`ADDE_PICK10_OFF48_MULE`), `73` (`SUBE_COMBO`),
  `77` (`COMBO_64_16_PICK`), `82` (`SPLIT_PK24_DIFF_P`), `83` (`SPLIT_PAIR_EQ_STEP`),
  `78` (`FINAL_CHECK_BIND`), `29` (`COL17_ACCUM_DUP3`), `71` (`COL17_ACCUM_2X_ALT`),
  `80` (`POP24_UNP_COLSK_DUP3`), `87` (`ADD_PICK30_COL17_ALT`).
- Poseidon2 MDS & Linear Layers: `57` (`M4_LIN_PAIR`), `93` (`M4_PK`),
  `46` (`ME_LIN_STEP`), `67` (`ME_PK`), `56` (`LIN_SUB_2X`), `52` (`LAGRANGE_LIN`).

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

/-! ## Section 1: `SBOX7_PK` (`108`), `COLSK` (`23`), `EQ_STEP` (`107`), `COLW_STEP` (`69`), `GET_EF_COLW_SQE` (`27`) -/

theorem v2_ef3_mul_canonical (a b : EF3) : (EF3.mul a b).canonical := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩

def v2FnOps_108 : Array Opcode :=
  #[.opDup, .opDup, .push (.direct 1) (ByteArray.mk #[0x28]), .opInvoke,
    .opOver, .push (.direct 1) (ByteArray.mk #[0x28]), .opInvoke,
    .opDup, .push (.direct 1) (ByteArray.mk #[0x28]), .opInvoke,
    .opSwap, .push (.direct 1) (ByteArray.mk #[0x28]), .opInvoke]

theorem decode_v2FnBody_108 : decodeBytecode v2FnBody_108 = some v2FnOps_108 :=
  decode_of_list_eq v2FnBody_108 v2FnOps_108 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_108 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x6c]) = some v2FnBody_108 := rfl

/-- **Certified `v2FnBody_108` (`SBOX7_PK`, 17 B):** Poseidon2 degree-7 S-box `pack17 (EF3.sbox7 x)`. -/
theorem cert_v2_fn108_SBOX7_PK :
    FnSpec v2FnOps_108 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 149 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x : EF3) (rest : List ByteArray),
        x.canonical ∧
        sin = encodeScriptNum (pack17 x) :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.sbox7 x)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, x, rest, hx, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let x2 := EF3.sq x; let x3 := EF3.mul x2 x; let x6 := EF3.sq x3
  have hx2 : x2.canonical := v2_ef3_mul_canonical x x
  have hx3 : x3.canonical := v2_ef3_mul_canonical x2 x
  have hx6 : x6.canonical := v2_ef3_mul_canonical x3 x3
  have hlk40 := v2FnLookup_of_hasTable htbl v2FnLookup_40
  let s0 : VmState := {
    ops := v2FnOps_108, ip := 0, codeSep := cs, stack := encodeScriptNum (pack17 x) :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_dup s0 (encodeScriptNum (pack17 x)) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h1 := step1_dup { s0 with stack := encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x) :: rest, ip := 1 }
    (encodeScriptNum (pack17 x)) (encodeScriptNum (pack17 x) :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h2 := step1_push { s0 with stack := encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x) :: rest, ip := 2 }
    (.direct 1) (ByteArray.mk #[0x28]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h3 := invoke_spec_fn cert_v2_fn40_MULE_PK
    { s0 with stack := ByteArray.mk #[0x28] :: encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x) :: rest, ip := 3 }
    (ByteArray.mk #[0x28]) v2FnBody_40
    (encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x) :: rest)
    (encodeScriptNum (pack17 x2) :: encodeScriptNum (pack17 x) :: rest) altOut fnOut 34
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk40 decode_v2FnBody_40
    ⟨hcfg, rfl, rfl, rfl, x, x, encodeScriptNum (pack17 x) :: rest, hx, hx, rfl, rfl⟩
  have h4 := step1_over { s0 with stack := encodeScriptNum (pack17 x2) :: encodeScriptNum (pack17 x) :: rest, ip := 4 }
    (encodeScriptNum (pack17 x2)) (encodeScriptNum (pack17 x)) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h5 := step1_push { s0 with stack := encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x2) :: encodeScriptNum (pack17 x) :: rest, ip := 5 }
    (.direct 1) (ByteArray.mk #[0x28]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h6 := invoke_spec_fn cert_v2_fn40_MULE_PK
    { s0 with stack := ByteArray.mk #[0x28] :: encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x2) :: encodeScriptNum (pack17 x) :: rest, ip := 6 }
    (ByteArray.mk #[0x28]) v2FnBody_40
    (encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x2) :: encodeScriptNum (pack17 x) :: rest)
    (encodeScriptNum (pack17 x3) :: encodeScriptNum (pack17 x) :: rest) altOut fnOut 34
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk40 decode_v2FnBody_40
    ⟨hcfg, rfl, rfl, rfl, x2, x, encodeScriptNum (pack17 x) :: rest, hx2, hx, rfl, rfl⟩
  have h7 := step1_dup { s0 with stack := encodeScriptNum (pack17 x3) :: encodeScriptNum (pack17 x) :: rest, ip := 7 }
    (encodeScriptNum (pack17 x3)) (encodeScriptNum (pack17 x) :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h8 := step1_push { s0 with stack := encodeScriptNum (pack17 x3) :: encodeScriptNum (pack17 x3) :: encodeScriptNum (pack17 x) :: rest, ip := 8 }
    (.direct 1) (ByteArray.mk #[0x28]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h9 := invoke_spec_fn cert_v2_fn40_MULE_PK
    { s0 with stack := ByteArray.mk #[0x28] :: encodeScriptNum (pack17 x3) :: encodeScriptNum (pack17 x3) :: encodeScriptNum (pack17 x) :: rest, ip := 9 }
    (ByteArray.mk #[0x28]) v2FnBody_40
    (encodeScriptNum (pack17 x3) :: encodeScriptNum (pack17 x3) :: encodeScriptNum (pack17 x) :: rest)
    (encodeScriptNum (pack17 x6) :: encodeScriptNum (pack17 x) :: rest) altOut fnOut 34
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk40 decode_v2FnBody_40
    ⟨hcfg, rfl, rfl, rfl, x3, x3, encodeScriptNum (pack17 x) :: rest, hx3, hx3, rfl, rfl⟩
  have h10 := step1_swap { s0 with stack := encodeScriptNum (pack17 x6) :: encodeScriptNum (pack17 x) :: rest, ip := 10 }
    (encodeScriptNum (pack17 x6)) (encodeScriptNum (pack17 x)) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h11 := step1_push { s0 with stack := encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x6) :: rest, ip := 11 }
    (.direct 1) (ByteArray.mk #[0x28]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h12 := invoke_spec_fn cert_v2_fn40_MULE_PK
    { s0 with stack := ByteArray.mk #[0x28] :: encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x6) :: rest, ip := 12 }
    (ByteArray.mk #[0x28]) v2FnBody_40
    (encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 x6) :: rest)
    (encodeScriptNum (pack17 (EF3.sbox7 x)) :: rest) altOut fnOut 34
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk40 decode_v2FnBody_40
    ⟨hcfg, rfl, rfl, rfl, x6, x, rest, hx6, hx, rfl, rfl⟩
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h7 h8) h9) h10) h11) h12
  exact runsTo_trans hA hB

def v2FnOps_23 : Array Opcode :=
  #[.opDup, .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .opSmallInt 2, .opPick, .opAdd,
    .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .opSmallInt 3, .opPick, .opAdd, .opToAltStack,
    .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke,
    .opOver, .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .opSmallInt 3, .opPick, .opAdd,
    .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .opOver, .opAdd, .opToAltStack,
    .opRot, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opSwap,
    .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke, .opAdd,
    .opFromAltStack, .opFromAltStack, .opSwap, .opRot]

theorem decode_v2FnBody_23 : decodeBytecode v2FnBody_23 = some v2FnOps_23 :=
  decode_of_list_eq v2FnBody_23 v2FnOps_23 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_23 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x17]) = some v2FnBody_23 := rfl

/-- **Certified `v2FnBody_23` (`COLSK`, 43 B):** precomputes the 3 Kronecker rotation columns
    `colsk a = (R0, R1, R2)` composing `28` (`SHL_136`), `34` (`MUL7_MOD_P`), and `47` (`PACK17_HORNER_PART`). -/
theorem cert_v2_fn23_COLSK :
    FnSpec v2FnOps_23 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 65 ∧ altOut = alt ∧ fnOut = fn ∧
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
  have hlk28 := v2FnLookup_of_hasTable htbl v2FnLookup_28
  have hlk34 := v2FnLookup_of_hasTable htbl v2FnLookup_34
  have hlk47 := v2FnLookup_of_hasTable htbl v2FnLookup_47
  let s0 : VmState := {
    ops := v2FnOps_23, ip := 0, codeSep := cs,
    stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_dup s0 (encodeScriptNum a.c2) (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h1 := step1_push { s0 with stack := encodeScriptNum a.c2 :: s0.stack, ip := 1 } (.direct 1) (ByteArray.mk #[0x1c]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h2 := invoke_spec_fn cert_v2_fn28_SHL_136 { s0 with stack := ByteArray.mk #[0x1c] :: encodeScriptNum a.c2 :: s0.stack, ip := 2 }
    (ByteArray.mk #[0x1c]) v2FnBody_28 (encodeScriptNum a.c2 :: s0.stack) (encodeScriptNum (a.c2 * B136) :: s0.stack) altOut fnOut 2
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk28 decode_v2FnBody_28 ⟨hcfg, rfl, rfl, rfl, a.c2, s0.stack, fitsNum_canon ha.2.2, hshFits _ ha.2.2, rfl, rfl⟩
  have h3 := step1_smallInt { s0 with stack := encodeScriptNum (a.c2 * B136) :: s0.stack, ip := 3 } 2 rfl hact (by dsimp [s0]; decide) rfl
  have h4 := step1_pick { s0 with stack := encodeScriptNum 2 :: encodeScriptNum (a.c2 * B136) :: s0.stack, ip := 4 }
    2 (encodeScriptNum a.c1) (encodeScriptNum (a.c2 * B136) :: s0.stack) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 2 (by decide)) rfl rfl
  have h5 := step1_add { s0 with stack := encodeScriptNum a.c1 :: encodeScriptNum (a.c2 * B136) :: s0.stack, ip := 5 }
    (a.c2 * B136) a.c1 s0.stack rfl hcfg hact (by dsimp [s0]; decide) rfl (hshFits _ ha.2.2) (fitsNum_canon ha.2.1) (hadd1Fits _ _ ha.2.2 ha.2.1) rfl
  have h6 := step1_push { s0 with stack := encodeScriptNum (a.c2 * B136 + a.c1) :: s0.stack, ip := 6 } (.direct 1) (ByteArray.mk #[0x1c]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h7 := invoke_spec_fn cert_v2_fn28_SHL_136 { s0 with stack := ByteArray.mk #[0x1c] :: encodeScriptNum (a.c2 * B136 + a.c1) :: s0.stack, ip := 7 }
    (ByteArray.mk #[0x1c]) v2FnBody_28 (encodeScriptNum (a.c2 * B136 + a.c1) :: s0.stack) (encodeScriptNum ((a.c2 * B136 + a.c1) * B136) :: s0.stack) altOut fnOut 2
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk28 decode_v2FnBody_28 ⟨hcfg, rfl, rfl, rfl, a.c2 * B136 + a.c1, s0.stack, hadd1Fits _ _ ha.2.2 ha.2.1, hsh2Fits _ _ ha.2.2 ha.2.1, rfl, rfl⟩
  have h8 := step1_smallInt { s0 with stack := encodeScriptNum ((a.c2 * B136 + a.c1) * B136) :: s0.stack, ip := 8 } 3 rfl hact (by dsimp [s0]; decide) rfl
  have h9 := step1_pick { s0 with stack := encodeScriptNum 3 :: encodeScriptNum ((a.c2 * B136 + a.c1) * B136) :: s0.stack, ip := 9 }
    3 (encodeScriptNum a.c0) (encodeScriptNum ((a.c2 * B136 + a.c1) * B136) :: s0.stack) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h10 := step1_add { s0 with stack := encodeScriptNum a.c0 :: encodeScriptNum ((a.c2 * B136 + a.c1) * B136) :: s0.stack, ip := 10 }
    ((a.c2 * B136 + a.c1) * B136) a.c0 s0.stack rfl hcfg hact (by dsimp [s0]; decide) rfl (hsh2Fits _ _ ha.2.2 ha.2.1) (fitsNum_canon ha.1) (hpkFits _ _ _ ha.2.2 ha.2.1 ha.1) rfl
  rw [hR0] at h10
  have h11 := step1_toAltStack { s0 with stack := encodeScriptNum R0 :: s0.stack, ip := 11 } (encodeScriptNum R0) s0.stack rfl hact (by dsimp [s0]; decide) rfl rfl
  let alt1 := encodeScriptNum R0 :: altOut
  have h12 := step1_push { s0 with altStack := alt1, ip := 12 } (.direct 1) (ByteArray.mk #[0x22]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h13 := invoke_spec_fn cert_v2_fn34_MUL7_MOD_P { s0 with stack := ByteArray.mk #[0x22] :: s0.stack, altStack := alt1, ip := 13 }
    (ByteArray.mk #[0x22]) v2FnBody_34 s0.stack (encodeScriptNum w2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) alt1 fnOut 6
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk34 decode_v2FnBody_34 ⟨hcfg, htbl, rfl, rfl, rfl, a.c2, encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ha.2.2, rfl, rfl⟩
  let st1 := encodeScriptNum w2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest
  have h14 := step1_over { s0 with stack := st1, altStack := alt1, ip := 14 } (encodeScriptNum w2) (encodeScriptNum a.c1) (encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h15 := step1_push { s0 with stack := encodeScriptNum a.c1 :: st1, altStack := alt1, ip := 15 } (.direct 1) (ByteArray.mk #[0x1c]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h16 := invoke_spec_fn cert_v2_fn28_SHL_136 { s0 with stack := ByteArray.mk #[0x1c] :: encodeScriptNum a.c1 :: st1, altStack := alt1, ip := 16 }
    (ByteArray.mk #[0x1c]) v2FnBody_28 (encodeScriptNum a.c1 :: st1) (encodeScriptNum (a.c1 * B136) :: st1) alt1 fnOut 2
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk28 decode_v2FnBody_28 ⟨hcfg, rfl, rfl, rfl, a.c1, st1, fitsNum_canon ha.2.1, hshFits _ ha.2.1, rfl, rfl⟩
  have h17 := step1_smallInt { s0 with stack := encodeScriptNum (a.c1 * B136) :: st1, altStack := alt1, ip := 17 } 3 rfl hact (by dsimp [s0]; decide) rfl
  have h18 := step1_pick { s0 with stack := encodeScriptNum 3 :: encodeScriptNum (a.c1 * B136) :: st1, altStack := alt1, ip := 18 }
    3 (encodeScriptNum a.c0) (encodeScriptNum (a.c1 * B136) :: st1) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h19 := step1_add { s0 with stack := encodeScriptNum a.c0 :: encodeScriptNum (a.c1 * B136) :: st1, altStack := alt1, ip := 19 }
    (a.c1 * B136) a.c0 st1 rfl hcfg hact (by dsimp [s0]; decide) rfl (hshFits _ ha.2.1) (fitsNum_canon ha.1) (hadd1Fits _ _ ha.2.1 ha.1) rfl
  have h20 := step1_push { s0 with stack := encodeScriptNum (a.c1 * B136 + a.c0) :: st1, altStack := alt1, ip := 20 } (.direct 1) (ByteArray.mk #[0x1c]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h21 := invoke_spec_fn cert_v2_fn28_SHL_136 { s0 with stack := ByteArray.mk #[0x1c] :: encodeScriptNum (a.c1 * B136 + a.c0) :: st1, altStack := alt1, ip := 21 }
    (ByteArray.mk #[0x1c]) v2FnBody_28 (encodeScriptNum (a.c1 * B136 + a.c0) :: st1) (encodeScriptNum ((a.c1 * B136 + a.c0) * B136) :: st1) alt1 fnOut 2
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk28 decode_v2FnBody_28 ⟨hcfg, rfl, rfl, rfl, a.c1 * B136 + a.c0, st1, hadd1Fits _ _ ha.2.1 ha.1, hsh2Fits _ _ ha.2.1 ha.1, rfl, rfl⟩
  have h22 := step1_over { s0 with stack := encodeScriptNum ((a.c1 * B136 + a.c0) * B136) :: st1, altStack := alt1, ip := 22 }
    (encodeScriptNum ((a.c1 * B136 + a.c0) * B136)) (encodeScriptNum w2) (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h23 := step1_add { s0 with stack := encodeScriptNum w2 :: encodeScriptNum ((a.c1 * B136 + a.c0) * B136) :: st1, altStack := alt1, ip := 23 }
    ((a.c1 * B136 + a.c0) * B136) w2 st1 rfl hcfg hact (by dsimp [s0]; decide) rfl (hsh2Fits _ _ ha.2.1 ha.1) (fitsNum_canon hw2) (hpkFits _ _ _ ha.2.1 ha.1 hw2) rfl
  rw [hR1] at h23
  have h24 := step1_toAltStack { s0 with stack := encodeScriptNum R1 :: st1, altStack := alt1, ip := 24 } (encodeScriptNum R1) st1 rfl hact (by dsimp [s0]; decide) rfl rfl
  let alt2 := encodeScriptNum R1 :: alt1
  have h25 := step1_rot { s0 with stack := st1, altStack := alt2, ip := 25 } (encodeScriptNum w2) (encodeScriptNum a.c1) (encodeScriptNum a.c0) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h26 := step1_push { s0 with stack := encodeScriptNum a.c0 :: encodeScriptNum w2 :: encodeScriptNum a.c1 :: rest, altStack := alt2, ip := 26 }
    (.direct 1) (ByteArray.mk #[0x2f]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have haddW2 : FitsNum (w2 + a.c0 * B136) := by rw [Int.add_comm]; exact hadd1Fits _ _ ha.1 hw2
  have hshW2 : FitsNum ((w2 + a.c0 * B136) * B136) := by rw [Int.add_comm]; exact hsh2Fits _ _ ha.1 hw2
  have hpkR2 : FitsNum ((w2 + a.c0 * B136) * B136 + w1) := by rw [Int.add_comm w2]; exact hpkFits _ _ _ ha.1 hw2 hw1
  have h27 := invoke_spec_fn cert_v2_fn47_PACK17_HORNER_PART
    { s0 with stack := ByteArray.mk #[0x2f] :: encodeScriptNum a.c0 :: encodeScriptNum w2 :: encodeScriptNum a.c1 :: rest, altStack := alt2, ip := 27 }
    (ByteArray.mk #[0x2f]) v2FnBody_47 (encodeScriptNum a.c0 :: encodeScriptNum w2 :: encodeScriptNum a.c1 :: rest)
    (encodeScriptNum ((w2 + a.c0 * B136) * B136) :: encodeScriptNum a.c1 :: rest) alt2 fnOut 9
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk47 decode_v2FnBody_47
    ⟨hcfg, htbl, rfl, rfl, rfl, w2, a.c0, encodeScriptNum a.c1 :: rest, fitsNum_canon hw2, fitsNum_canon ha.1, hshFits _ ha.1, haddW2, hshW2, rfl, rfl⟩
  have h28 := step1_swap { s0 with stack := encodeScriptNum ((w2 + a.c0 * B136) * B136) :: encodeScriptNum a.c1 :: rest, altStack := alt2, ip := 28 }
    (encodeScriptNum ((w2 + a.c0 * B136) * B136)) (encodeScriptNum a.c1) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h29 := step1_push { s0 with stack := encodeScriptNum a.c1 :: encodeScriptNum ((w2 + a.c0 * B136) * B136) :: rest, altStack := alt2, ip := 29 }
    (.direct 1) (ByteArray.mk #[0x22]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h30 := invoke_spec_fn cert_v2_fn34_MUL7_MOD_P
    { s0 with stack := ByteArray.mk #[0x22] :: encodeScriptNum a.c1 :: encodeScriptNum ((w2 + a.c0 * B136) * B136) :: rest, altStack := alt2, ip := 30 }
    (ByteArray.mk #[0x22]) v2FnBody_34 (encodeScriptNum a.c1 :: encodeScriptNum ((w2 + a.c0 * B136) * B136) :: rest)
    (encodeScriptNum w1 :: encodeScriptNum ((w2 + a.c0 * B136) * B136) :: rest) alt2 fnOut 6
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk34 decode_v2FnBody_34
    ⟨hcfg, htbl, rfl, rfl, rfl, a.c1, encodeScriptNum ((w2 + a.c0 * B136) * B136) :: rest, ha.2.1, rfl, rfl⟩
  have h31 := step1_add { s0 with stack := encodeScriptNum w1 :: encodeScriptNum ((w2 + a.c0 * B136) * B136) :: rest, altStack := alt2, ip := 31 }
    ((w2 + a.c0 * B136) * B136) w1 rest rfl hcfg hact (by dsimp [s0]; decide) rfl hshW2 (fitsNum_canon hw1) hpkR2 rfl
  rw [hR2] at h31
  have h32 := step1_fromAltStack { s0 with stack := encodeScriptNum R2 :: rest, altStack := alt2, ip := 32 } (encodeScriptNum R1) alt1 rfl hact (by dsimp [s0]; decide) rfl rfl
  have h33 := step1_fromAltStack { s0 with stack := encodeScriptNum R1 :: encodeScriptNum R2 :: rest, altStack := alt1, ip := 33 } (encodeScriptNum R0) altOut rfl hact (by dsimp [s0]; decide) rfl rfl
  have h34 := step1_swap { s0 with stack := encodeScriptNum R0 :: encodeScriptNum R1 :: encodeScriptNum R2 :: rest, ip := 34 }
    (encodeScriptNum R0) (encodeScriptNum R1) (encodeScriptNum R2 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h35 := step1_rot { s0 with stack := encodeScriptNum R1 :: encodeScriptNum R0 :: encodeScriptNum R2 :: rest, ip := 35 }
    (encodeScriptNum R1) (encodeScriptNum R0) (encodeScriptNum R2) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h12 h13) h14) h15) h16) h17) h18) h19) h20) h21) h22) h23) h24
  have hC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h25 h26) h27) h28) h29) h30) h31) h32) h33) h34) h35
  exact runsTo_trans (runsTo_trans hA hB) hC

theorem v2FnBody_107_eq_d13 : v2FnBody_107 = fnBody_81 := by decide
theorem decode_v2FnBody_107 : decodeBytecode v2FnBody_107 = some fnOps_81 := by
  rw [v2FnBody_107_eq_d13]; exact decode_fnBody_81
theorem v2FnLookup_107 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x6b]) = some v2FnBody_107 := rfl

/-- **Certified `v2FnBody_107` (`EQ_STEP`, 106 B):** equality-polynomial factor `EF3.eqFactor a b`
    composing with v2 `v2FnBody_0` (`MULE`). -/
theorem cert_v2_fn107_EQ_STEP :
    FnSpec fnOps_81 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 98 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.eqFactor a b).c2 ::
               encodeScriptNum (EF3.eqFactor a b).c1 ::
               encodeScriptNum (EF3.eqFactor a b).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, a, b, rest, ha, hb, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let m := EF3.mul a b
  have hm : m.canonical := v2_ef3_mul_canonical a b
  have hEqAlg := eqFactor_algebra a b
  let e0 := (m.c0 + m.c0 - b.c0 - a.c0 + (2 * P + 1)) % P
  let e1 := (m.c1 + m.c1 - b.c1 - a.c1 + 2 * P) % P
  let e2 := (m.c2 + m.c2 - b.c2 - a.c2 + 2 * P) % P
  have heq0 : e0 = (EF3.eqFactor a b).c0 := congrArg EF3.c0 hEqAlg
  have heq1 : e1 = (EF3.eqFactor a b).c1 := congrArg EF3.c1 hEqAlg
  have heq2 : e2 = (EF3.eqFactor a b).c2 := congrArg EF3.c2 hEqAlg
  have hPpos : 0 < P := pGoldilocks_pos
  have hfBound : ∀ z : Int, -2 * P ≤ z → z < 5 * P → FitsNum z := fun z hlo hhi => by
    refine fitsNum_of_natAbs_lt z 20 (by decide) ?_
    have hP20 : 5 * P < (256 ^ 20 : Nat) := by decide
    cases z with
    | ofNat n =>
      have hlt : (n : Int) < (256 ^ 20 : Nat) := by simp only [Int.ofNat_eq_natCast] at hhi; omega
      exact Int.ofNat_lt.mp hlt
    | negSucc n =>
      have hlt : ((n + 1 : Nat) : Int) < (256 ^ 20 : Nat) := by omega
      exact Int.ofNat_lt.mp hlt
  have hf5 : FitsNum 5 := fitsNum_small 5 (by decide)
  have hf3 : FitsNum 3 := fitsNum_small 3 (by decide)
  have hf2 : FitsNum 2 := fitsNum_small 2 (by decide)
  let base := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest
  let s0 : VmState := {
    ops := fnOps_81, ip := 0, codeSep := cs, stack := base,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_smallInt s0 5 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := step1_pick { s0 with stack := encodeScriptNum 5 :: base, ip := 1 } 5 (encodeScriptNum a.c0) base rfl hcfg hact (by dsimp [s0]; decide) rfl hf5 rfl rfl
  have h2 := step1_smallInt { s0 with stack := encodeScriptNum a.c0 :: base, ip := 2 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := step1_pick { s0 with stack := encodeScriptNum 5 :: encodeScriptNum a.c0 :: base, ip := 3 } 5 (encodeScriptNum a.c1) (encodeScriptNum a.c0 :: base) rfl hcfg hact (by dsimp [s0]; decide) rfl hf5 rfl rfl
  have h4 := step1_smallInt { s0 with stack := encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: base, ip := 4 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h5 := step1_pick { s0 with stack := encodeScriptNum 5 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: base, ip := 5 } 5 (encodeScriptNum a.c2) (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: base) rfl hcfg hact (by dsimp [s0]; decide) rfl hf5 rfl rfl
  have h6 := step1_smallInt { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: base, ip := 6 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h7 := step1_pick { s0 with stack := encodeScriptNum 5 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: base, ip := 7 } 5 (encodeScriptNum b.c0) (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: base) rfl hcfg hact (by dsimp [s0]; decide) rfl hf5 rfl rfl
  have h8 := step1_smallInt { s0 with stack := encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: base, ip := 8 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h9 := step1_pick { s0 with stack := encodeScriptNum 5 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: base, ip := 9 } 5 (encodeScriptNum b.c1) (encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: base) rfl hcfg hact (by dsimp [s0]; decide) rfl hf5 rfl rfl
  have h10 := step1_smallInt { s0 with stack := encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: base, ip := 10 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h11 := step1_pick { s0 with stack := encodeScriptNum 5 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: base, ip := 11 } 5 (encodeScriptNum b.c2) (encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: base) rfl hcfg hact (by dsimp [s0]; decide) rfl hf5 rfl rfl
  have h12 := step1_push { s0 with stack := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: base, ip := 12 } .op0 ByteArray.empty rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h13 := invoke_spec_fn cert_v2_fn0_MULE
    { s0 with stack := ByteArray.empty :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: base, ip := 13 }
    ByteArray.empty v2FnBody_0
    (encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: base)
    (encodeScriptNum m.c2 :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: base) altOut fnOut 46
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_0) decode_v2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, a, b, base, ha, hb, rfl, rfl⟩
  -- c2 lane (ip 14..26)
  have htm2 : Int.tmod (m.c2 + m.c2 - b.c2 - a.c2 + 2 * P) P = e2 :=
    tmod_eq_emod_of_nonneg _ _ (by have := hm.2.2.1; have := ha.2.2.2; have := hb.2.2.2; omega) (by decide)
  have h14 := step1_dup { s0 with stack := encodeScriptNum m.c2 :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: base, ip := 14 } (encodeScriptNum m.c2) _ rfl hact (by dsimp [s0]; decide) rfl rfl
  have h15 := step1_add { s0 with stack := encodeScriptNum m.c2 :: encodeScriptNum m.c2 :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: base, ip := 15 }
    m.c2 m.c2 _ rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon hm.2.2) (fitsNum_canon hm.2.2) (hfBound _ (by have := hm.2.2.1; omega) (by have := hm.2.2.2; omega)) rfl
  have h16 := step1_smallInt { s0 with stack := encodeScriptNum (m.c2 + m.c2) :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: base, ip := 16 } 3 rfl hact (by dsimp [s0]; decide) rfl
  have h17 := step1_roll { s0 with stack := encodeScriptNum 3 :: encodeScriptNum (m.c2 + m.c2) :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: base, ip := 17 }
    3 (encodeScriptNum b.c2) (encodeScriptNum (m.c2 + m.c2) :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: base)
    (encodeScriptNum (m.c2 + m.c2) :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl hf3 rfl rfl
  have h18 := step1_sub { s0 with stack := encodeScriptNum b.c2 :: encodeScriptNum (m.c2 + m.c2) :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 18 }
    (m.c2 + m.c2) b.c2 _ rfl hcfg hact (by dsimp [s0]; decide) rfl (hfBound _ (by have := hm.2.2.1; omega) (by have := hm.2.2.2; omega)) (fitsNum_canon hb.2.2) (hfBound _ (by have := hm.2.2.1; have := hb.2.2.2; omega) (by have := hm.2.2.2; have := hb.2.2.1; omega)) rfl
  have h19 := step1_smallInt { s0 with stack := encodeScriptNum (m.c2 + m.c2 - b.c2) :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 19 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h20 := step1_roll { s0 with stack := encodeScriptNum 5 :: encodeScriptNum (m.c2 + m.c2 - b.c2) :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 20 }
    5 (encodeScriptNum a.c2) _ (encodeScriptNum (m.c2 + m.c2 - b.c2) :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl hf5 rfl rfl
  let rem1 := encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest
  have h21 := step1_sub { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum (m.c2 + m.c2 - b.c2) :: rem1, ip := 21 }
    (m.c2 + m.c2 - b.c2) a.c2 rem1 rfl hcfg hact (by dsimp [s0]; decide) rfl (hfBound _ (by have := hm.2.2.1; have := hb.2.2.2; omega) (by have := hm.2.2.2; have := hb.2.2.1; omega)) (fitsNum_canon ha.2.2) (hfBound _ (by have := hm.2.2.1; have := ha.2.2.2; have := hb.2.2.2; omega) (by have := hm.2.2.2; have := ha.2.2.1; have := hb.2.2.1; omega)) rfl
  have h22 := step1_push { s0 with stack := encodeScriptNum (m.c2 + m.c2 - b.c2 - a.c2) :: rem1, ip := 22 } (.direct 9) p2GoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_2P] at h22
  have h23 := step1_add { s0 with stack := encodeScriptNum (2 * P) :: encodeScriptNum (m.c2 + m.c2 - b.c2 - a.c2) :: rem1, ip := 23 }
    (m.c2 + m.c2 - b.c2 - a.c2) (2 * P) rem1 rfl hcfg hact (by dsimp [s0]; decide) rfl (hfBound _ (by have := hm.2.2.1; have := ha.2.2.2; have := hb.2.2.2; omega) (by have := hm.2.2.2; have := ha.2.2.1; have := hb.2.2.1; omega)) fitsNum_2P (hfBound _ (by have := hm.2.2.1; have := ha.2.2.2; have := hb.2.2.2; omega) (by have := hm.2.2.2; have := ha.2.2.1; have := hb.2.2.1; omega)) rfl
  have h24 := step1_push { s0 with stack := encodeScriptNum (m.c2 + m.c2 - b.c2 - a.c2 + 2 * P) :: rem1, ip := 24 } (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h24
  have h25 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (m.c2 + m.c2 - b.c2 - a.c2 + 2 * P) :: rem1, ip := 25 }
    (m.c2 + m.c2 - b.c2 - a.c2 + 2 * P) P rem1 rfl hcfg hact (by dsimp [s0]; decide) rfl (hfBound _ (by have := hm.2.2.1; have := ha.2.2.2; have := hb.2.2.2; omega) (by have := hm.2.2.2; have := ha.2.2.1; have := hb.2.2.1; omega)) fitsNum_P pGoldilocks_ne_zero (by rw [htm2]; exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩) rfl
  rw [htm2, heq2] at h25
  have h26 := step1_toAltStack { s0 with stack := encodeScriptNum (EF3.eqFactor a b).c2 :: rem1, ip := 26 } (encodeScriptNum (EF3.eqFactor a b).c2) rem1 rfl hact (by dsimp [s0]; decide) rfl rfl
  -- c1 lane (ip 27..39)
  let alt1 := encodeScriptNum (EF3.eqFactor a b).c2 :: altOut
  have htm1 : Int.tmod (m.c1 + m.c1 - b.c1 - a.c1 + 2 * P) P = e1 :=
    tmod_eq_emod_of_nonneg _ _ (by have := hm.2.1.1; have := ha.2.1.2; have := hb.2.1.2; omega) (by decide)
  have h27 := step1_dup { s0 with stack := rem1, altStack := alt1, ip := 27 } (encodeScriptNum m.c1) _ rfl hact (by dsimp [s0]; decide) rfl rfl
  have h28 := step1_add { s0 with stack := encodeScriptNum m.c1 :: rem1, altStack := alt1, ip := 28 }
    m.c1 m.c1 _ rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon hm.2.1) (fitsNum_canon hm.2.1) (hfBound _ (by have := hm.2.1.1; omega) (by have := hm.2.1.2; omega)) rfl
  have h29 := step1_smallInt { s0 with stack := encodeScriptNum (m.c1 + m.c1) :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 29 } 2 rfl hact (by dsimp [s0]; decide) rfl
  have h30 := step1_roll { s0 with stack := encodeScriptNum 2 :: encodeScriptNum (m.c1 + m.c1) :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 30 }
    2 (encodeScriptNum b.c1) _ (encodeScriptNum (m.c1 + m.c1) :: encodeScriptNum m.c0 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl hf2 rfl rfl
  have h31 := step1_sub { s0 with stack := encodeScriptNum b.c1 :: encodeScriptNum (m.c1 + m.c1) :: encodeScriptNum m.c0 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 31 }
    (m.c1 + m.c1) b.c1 _ rfl hcfg hact (by dsimp [s0]; decide) rfl (hfBound _ (by have := hm.2.1.1; omega) (by have := hm.2.1.2; omega)) (fitsNum_canon hb.2.1) (hfBound _ (by have := hm.2.1.1; have := hb.2.1.2; omega) (by have := hm.2.1.2; have := hb.2.1.1; omega)) rfl
  have h32 := step1_smallInt { s0 with stack := encodeScriptNum (m.c1 + m.c1 - b.c1) :: encodeScriptNum m.c0 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 32 } 3 rfl hact (by dsimp [s0]; decide) rfl
  have h33 := step1_roll { s0 with stack := encodeScriptNum 3 :: encodeScriptNum (m.c1 + m.c1 - b.c1) :: encodeScriptNum m.c0 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 33 }
    3 (encodeScriptNum a.c1) _ (encodeScriptNum (m.c1 + m.c1 - b.c1) :: encodeScriptNum m.c0 :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl hf3 rfl rfl
  let rem2 := encodeScriptNum m.c0 :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest
  have h34 := step1_sub { s0 with stack := encodeScriptNum a.c1 :: encodeScriptNum (m.c1 + m.c1 - b.c1) :: rem2, altStack := alt1, ip := 34 }
    (m.c1 + m.c1 - b.c1) a.c1 rem2 rfl hcfg hact (by dsimp [s0]; decide) rfl (hfBound _ (by have := hm.2.1.1; have := hb.2.1.2; omega) (by have := hm.2.1.2; have := hb.2.1.1; omega)) (fitsNum_canon ha.2.1) (hfBound _ (by have := hm.2.1.1; have := ha.2.1.2; have := hb.2.1.2; omega) (by have := hm.2.1.2; have := ha.2.1.1; have := hb.2.1.1; omega)) rfl
  have h35 := step1_push { s0 with stack := encodeScriptNum (m.c1 + m.c1 - b.c1 - a.c1) :: rem2, altStack := alt1, ip := 35 } (.direct 9) p2GoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_2P] at h35
  have h36 := step1_add { s0 with stack := encodeScriptNum (2 * P) :: encodeScriptNum (m.c1 + m.c1 - b.c1 - a.c1) :: rem2, altStack := alt1, ip := 36 }
    (m.c1 + m.c1 - b.c1 - a.c1) (2 * P) rem2 rfl hcfg hact (by dsimp [s0]; decide) rfl (hfBound _ (by have := hm.2.1.1; have := ha.2.1.2; have := hb.2.1.2; omega) (by have := hm.2.1.2; have := ha.2.1.1; have := hb.2.1.1; omega)) fitsNum_2P (hfBound _ (by have := hm.2.1.1; have := ha.2.1.2; have := hb.2.1.2; omega) (by have := hm.2.1.2; have := ha.2.1.1; have := hb.2.1.1; omega)) rfl
  have h37 := step1_push { s0 with stack := encodeScriptNum (m.c1 + m.c1 - b.c1 - a.c1 + 2 * P) :: rem2, altStack := alt1, ip := 37 } (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h37
  have h38 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (m.c1 + m.c1 - b.c1 - a.c1 + 2 * P) :: rem2, altStack := alt1, ip := 38 }
    (m.c1 + m.c1 - b.c1 - a.c1 + 2 * P) P rem2 rfl hcfg hact (by dsimp [s0]; decide) rfl (hfBound _ (by have := hm.2.1.1; have := ha.2.1.2; have := hb.2.1.2; omega) (by have := hm.2.1.2; have := ha.2.1.1; have := hb.2.1.1; omega)) fitsNum_P pGoldilocks_ne_zero (by rw [htm1]; exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩) rfl
  rw [htm1, heq1] at h38
  have h39 := step1_toAltStack { s0 with stack := encodeScriptNum (EF3.eqFactor a b).c1 :: rem2, altStack := alt1, ip := 39 } (encodeScriptNum (EF3.eqFactor a b).c1) rem2 rfl hact (by dsimp [s0]; decide) rfl rfl
  -- c0 lane (ip 40..51)
  let alt2 := encodeScriptNum (EF3.eqFactor a b).c1 :: alt1
  have htm0 : Int.tmod (m.c0 + m.c0 - b.c0 - a.c0 + (2 * P + 1)) P = e0 :=
    tmod_eq_emod_of_nonneg _ _ (by have := hm.1.1; have := ha.1.2; have := hb.1.2; omega) (by decide)
  have h40 := step1_dup { s0 with stack := rem2, altStack := alt2, ip := 40 } (encodeScriptNum m.c0) _ rfl hact (by dsimp [s0]; decide) rfl rfl
  have h41 := step1_add { s0 with stack := encodeScriptNum m.c0 :: rem2, altStack := alt2, ip := 41 }
    m.c0 m.c0 _ rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon hm.1) (fitsNum_canon hm.1) (hfBound _ (by have := hm.1.1; omega) (by have := hm.1.2; omega)) rfl
  have h42 := step1_swap { s0 with stack := encodeScriptNum (m.c0 + m.c0) :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := alt2, ip := 42 }
    (encodeScriptNum (m.c0 + m.c0)) (encodeScriptNum b.c0) (encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h43 := step1_sub { s0 with stack := encodeScriptNum b.c0 :: encodeScriptNum (m.c0 + m.c0) :: encodeScriptNum a.c0 :: rest, altStack := alt2, ip := 43 }
    (m.c0 + m.c0) b.c0 (encodeScriptNum a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (hfBound _ (by have := hm.1.1; omega) (by have := hm.1.2; omega)) (fitsNum_canon hb.1) (hfBound _ (by have := hm.1.1; have := hb.1.2; omega) (by have := hm.1.2; have := hb.1.1; omega)) rfl
  have h44 := step1_swap { s0 with stack := encodeScriptNum (m.c0 + m.c0 - b.c0) :: encodeScriptNum a.c0 :: rest, altStack := alt2, ip := 44 }
    (encodeScriptNum (m.c0 + m.c0 - b.c0)) (encodeScriptNum a.c0) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h45 := step1_sub { s0 with stack := encodeScriptNum a.c0 :: encodeScriptNum (m.c0 + m.c0 - b.c0) :: rest, altStack := alt2, ip := 45 }
    (m.c0 + m.c0 - b.c0) a.c0 rest rfl hcfg hact (by dsimp [s0]; decide) rfl (hfBound _ (by have := hm.1.1; have := hb.1.2; omega) (by have := hm.1.2; have := hb.1.1; omega)) (fitsNum_canon ha.1) (hfBound _ (by have := hm.1.1; have := ha.1.2; have := hb.1.2; omega) (by have := hm.1.2; have := ha.1.1; have := hb.1.1; omega)) rfl
  have h46 := step1_push { s0 with stack := encodeScriptNum (m.c0 + m.c0 - b.c0 - a.c0) :: rest, altStack := alt2, ip := 46 } (.direct 9) p2Plus1Bytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_2P1] at h46
  have h47 := step1_add { s0 with stack := encodeScriptNum (2 * P + 1) :: encodeScriptNum (m.c0 + m.c0 - b.c0 - a.c0) :: rest, altStack := alt2, ip := 47 }
    (m.c0 + m.c0 - b.c0 - a.c0) (2 * P + 1) rest rfl hcfg hact (by dsimp [s0]; decide) rfl (hfBound _ (by have := hm.1.1; have := ha.1.2; have := hb.1.2; omega) (by have := hm.1.2; have := ha.1.1; have := hb.1.1; omega)) fitsNum_2P1 (hfBound _ (by have := hm.1.1; have := ha.1.2; have := hb.1.2; omega) (by have := hm.1.2; have := ha.1.1; have := hb.1.1; omega)) rfl
  have h48 := step1_push { s0 with stack := encodeScriptNum (m.c0 + m.c0 - b.c0 - a.c0 + (2 * P + 1)) :: rest, altStack := alt2, ip := 48 } (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h48
  have h49 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (m.c0 + m.c0 - b.c0 - a.c0 + (2 * P + 1)) :: rest, altStack := alt2, ip := 49 }
    (m.c0 + m.c0 - b.c0 - a.c0 + (2 * P + 1)) P rest rfl hcfg hact (by dsimp [s0]; decide) rfl (hfBound _ (by have := hm.1.1; have := ha.1.2; have := hb.1.2; omega) (by have := hm.1.2; have := ha.1.1; have := hb.1.1; omega)) fitsNum_P pGoldilocks_ne_zero (by rw [htm0]; exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩) rfl
  rw [htm0, heq0] at h49
  have h50 := step1_fromAltStack { s0 with stack := encodeScriptNum (EF3.eqFactor a b).c0 :: rest, altStack := alt2, ip := 50 } (encodeScriptNum (EF3.eqFactor a b).c1) alt1 rfl hact (by dsimp [s0]; decide) rfl rfl
  have h51 := step1_fromAltStack { s0 with stack := encodeScriptNum (EF3.eqFactor a b).c1 :: encodeScriptNum (EF3.eqFactor a b).c0 :: rest, altStack := alt1, ip := 51 } (encodeScriptNum (EF3.eqFactor a b).c2) altOut rfl hact (by dsimp [s0]; decide) rfl rfl
  have pA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13
  have pB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h14 h15) h16) h17) h18) h19) h20) h21) h22) h23) h24) h25) h26
  have pC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h27 h28) h29) h30) h31) h32) h33) h34) h35) h36) h37) h38) h39
  have pD := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h40 h41) h42) h43) h44) h45) h46) h47) h48) h49) h50) h51
  exact runsTo_trans (runsTo_trans (runsTo_trans pA pB) pC) pD

def v2FnOps_69 : Array Opcode :=
  #[.opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick,
    .opSmallInt 1, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opSmallInt 8, .opInvoke,
    .push .op0 ByteArray.empty, .opInvoke,
    .opRot, .opSmallInt 1, .opAdd, .push (.direct 9) pGoldilocksBytes, .opMod, .opRot, .opRot,
    .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll,
    .push .op0 ByteArray.empty, .opInvoke,
    .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll]

theorem decode_v2FnBody_69 : decodeBytecode v2FnBody_69 = some v2FnOps_69 :=
  decode_of_list_eq v2FnBody_69 v2FnOps_69 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_69 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x45]) = some v2FnBody_69 := rfl

/-- **Certified `v2FnBody_69` (`COLW_STEP`, 43 B):** column-weight update `((1 - z) + g·z)·acc`
    preserving `g` on top, composing v2 `8` (`SUBE`) and `0` (`MULE`). -/
theorem cert_v2_fn69_COLW_STEP :
    FnSpec v2FnOps_69 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 150 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (acc g z : EF3) (rest : List ByteArray),
        acc.canonical ∧ g.canonical ∧ z.canonical ∧
        let fac := EF3.addBase (EF3.mul z (EF3.sub g EF3.one)) 1
        let acc' := EF3.mul fac acc
        sin = encodeScriptNum z.c2 :: encodeScriptNum z.c1 :: encodeScriptNum z.c0 ::
              encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 ::
              encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: rest ∧
        sout = encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 ::
               encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, acc, g, z, rest, hacc, hg, hz, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let gm1 := EF3.sub g EF3.one
  let pr := EF3.mul z gm1
  let fac := EF3.addBase pr 1
  let acc' := EF3.mul fac acc
  have hgm1 : gm1.canonical := v2_ef3_sub_canonical g EF3.one
  have hpr : pr.canonical := v2_ef3_mul_canonical z gm1
  have hfac : fac.canonical := by
    refine ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
            ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
            ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have hf1 : FitsNum (pr.c0 + 1) := fitsNum_of_nonneg_lt (bound := P + 1) (by have := hpr.1.1; omega) (by have := hpr.1.2; omega) (by decide)
  have htm : Int.tmod (pr.c0 + 1) P = fac.c0 := tmod_eq_emod_of_nonneg _ _ (by have := hpr.1.1; omega) (by decide)
  have hfac1 : pr.c1 = fac.c1 := (Int.emod_eq_of_lt hpr.2.1.1 hpr.2.1.2).symm
  have hfac2 : pr.c2 = fac.c2 := (Int.emod_eq_of_lt hpr.2.2.1 hpr.2.2.2).symm
  have h1c : EF3.one.canonical := ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  let accS := encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: rest
  let gS := encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: accS
  let base := encodeScriptNum z.c2 :: encodeScriptNum z.c1 :: encodeScriptNum z.c0 :: gS
  let s0 : VmState := {
    ops := v2FnOps_69, ip := 0, codeSep := cs, stack := base,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hf5 := fitsNum_small 5 (by decide); have hf8 := fitsNum_small 8 (by decide)
  have h0 := step1_smallInt s0 5 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := step1_pick { s0 with stack := encodeScriptNum 5 :: base, ip := 1 } 5 (encodeScriptNum g.c0) base rfl hcfg hact (by dsimp [s0]; decide) rfl hf5 rfl rfl
  have h2 := step1_smallInt { s0 with stack := encodeScriptNum g.c0 :: base, ip := 2 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := step1_pick { s0 with stack := encodeScriptNum 5 :: encodeScriptNum g.c0 :: base, ip := 3 } 5 (encodeScriptNum g.c1) (encodeScriptNum g.c0 :: base) rfl hcfg hact (by dsimp [s0]; decide) rfl hf5 rfl rfl
  have h4 := step1_smallInt { s0 with stack := encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: base, ip := 4 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h5 := step1_pick { s0 with stack := encodeScriptNum 5 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: base, ip := 5 } 5 (encodeScriptNum g.c2) (encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: base) rfl hcfg hact (by dsimp [s0]; decide) rfl hf5 rfl rfl
  have h6 := step1_smallInt { s0 with stack := encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: base, ip := 6 } 1 rfl hact (by dsimp [s0]; decide) rfl
  have h7 := step1_push { s0 with stack := encodeScriptNum 1 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: base, ip := 7 } .op0 ByteArray.empty rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h8 := step1_push { s0 with stack := ByteArray.empty :: encodeScriptNum 1 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: base, ip := 8 } .op0 ByteArray.empty rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h9 := step1_smallInt { s0 with stack := ByteArray.empty :: ByteArray.empty :: encodeScriptNum 1 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: base, ip := 9 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h10 := invoke_spec_fn cert_v2_fn8_SUBE
    { s0 with stack := encodeScriptNum 8 :: ByteArray.empty :: ByteArray.empty :: encodeScriptNum 1 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: base, ip := 10 }
    (encodeScriptNum 8) v2FnBody_8
    (ByteArray.empty :: ByteArray.empty :: encodeScriptNum 1 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: base)
    (encodeScriptNum gm1.c2 :: encodeScriptNum gm1.c1 :: encodeScriptNum gm1.c0 :: base) altOut fnOut 24
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_8) decode_v2FnBody_8
    ⟨hcfg, rfl, rfl, rfl, g, EF3.one, base, hg, h1c, rfl, rfl⟩
  have h11 := step1_push { s0 with stack := encodeScriptNum gm1.c2 :: encodeScriptNum gm1.c1 :: encodeScriptNum gm1.c0 :: base, ip := 11 } .op0 ByteArray.empty rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h12 := invoke_spec_fn cert_v2_fn0_MULE
    { s0 with stack := ByteArray.empty :: encodeScriptNum gm1.c2 :: encodeScriptNum gm1.c1 :: encodeScriptNum gm1.c0 :: base, ip := 12 }
    ByteArray.empty v2FnBody_0
    (encodeScriptNum gm1.c2 :: encodeScriptNum gm1.c1 :: encodeScriptNum gm1.c0 :: base)
    (encodeScriptNum pr.c2 :: encodeScriptNum pr.c1 :: encodeScriptNum pr.c0 :: gS) altOut fnOut 46
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_0) decode_v2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, z, gm1, gS, hz, hgm1, rfl, rfl⟩
  have h13 := step1_rot { s0 with stack := encodeScriptNum pr.c2 :: encodeScriptNum pr.c1 :: encodeScriptNum pr.c0 :: gS, ip := 13 }
    (encodeScriptNum pr.c2) (encodeScriptNum pr.c1) (encodeScriptNum pr.c0) gS rfl hact (by dsimp [s0]; decide) rfl rfl
  have h14 := step1_smallInt { s0 with stack := encodeScriptNum pr.c0 :: encodeScriptNum pr.c2 :: encodeScriptNum pr.c1 :: gS, ip := 14 } 1 rfl hact (by dsimp [s0]; decide) rfl
  have h15 := step1_add { s0 with stack := encodeScriptNum 1 :: encodeScriptNum pr.c0 :: encodeScriptNum pr.c2 :: encodeScriptNum pr.c1 :: gS, ip := 15 }
    pr.c0 1 (encodeScriptNum pr.c2 :: encodeScriptNum pr.c1 :: gS) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon hpr.1) (fitsNum_small 1 (by decide)) hf1 rfl
  have h16 := step1_push { s0 with stack := encodeScriptNum (pr.c0 + 1) :: encodeScriptNum pr.c2 :: encodeScriptNum pr.c1 :: gS, ip := 16 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h16
  have h17 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (pr.c0 + 1) :: encodeScriptNum pr.c2 :: encodeScriptNum pr.c1 :: gS, ip := 17 }
    (pr.c0 + 1) P (encodeScriptNum pr.c2 :: encodeScriptNum pr.c1 :: gS) rfl hcfg hact (by dsimp [s0]; decide) rfl hf1 fitsNum_P pGoldilocks_ne_zero (by rw [htm]; exact fitsNum_canon hfac.1) rfl
  rw [htm] at h17
  have h18 := step1_rot { s0 with stack := encodeScriptNum fac.c0 :: encodeScriptNum pr.c2 :: encodeScriptNum pr.c1 :: gS, ip := 18 }
    (encodeScriptNum fac.c0) (encodeScriptNum pr.c2) (encodeScriptNum pr.c1) gS rfl hact (by dsimp [s0]; decide) rfl rfl
  have h19 := step1_rot { s0 with stack := encodeScriptNum pr.c1 :: encodeScriptNum fac.c0 :: encodeScriptNum pr.c2 :: gS, ip := 19 }
    (encodeScriptNum pr.c1) (encodeScriptNum fac.c0) (encodeScriptNum pr.c2) gS rfl hact (by dsimp [s0]; decide) rfl rfl
  rw [hfac1, hfac2] at h19
  have h18' : RunsTo 1 { s0 with stack := encodeScriptNum fac.c0 :: encodeScriptNum pr.c2 :: encodeScriptNum pr.c1 :: gS, ip := 18 }
      { s0 with stack := encodeScriptNum pr.c1 :: encodeScriptNum fac.c0 :: encodeScriptNum pr.c2 :: gS, ip := 19 } := h18
  have h19' : RunsTo 1 { s0 with stack := encodeScriptNum pr.c1 :: encodeScriptNum fac.c0 :: encodeScriptNum pr.c2 :: gS, ip := 19 }
      { s0 with stack := encodeScriptNum fac.c2 :: encodeScriptNum fac.c1 :: encodeScriptNum fac.c0 :: gS, ip := 20 } := by
    rw [hfac1, hfac2]; exact h19
  let facS := encodeScriptNum fac.c2 :: encodeScriptNum fac.c1 :: encodeScriptNum fac.c0 :: gS
  have h20 := step1_smallInt { s0 with stack := facS, ip := 20 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h21 := step1_roll { s0 with stack := encodeScriptNum 8 :: facS, ip := 21 }
    8 (encodeScriptNum acc.c0) facS
    (encodeScriptNum fac.c2 :: encodeScriptNum fac.c1 :: encodeScriptNum fac.c0 ::
     encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 ::
     encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl hf8 rfl rfl
  have h22 := step1_smallInt { s0 with stack := encodeScriptNum acc.c0 :: encodeScriptNum fac.c2 :: encodeScriptNum fac.c1 :: encodeScriptNum fac.c0 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: rest, ip := 22 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h23 := step1_roll { s0 with stack := encodeScriptNum 8 :: encodeScriptNum acc.c0 :: encodeScriptNum fac.c2 :: encodeScriptNum fac.c1 :: encodeScriptNum fac.c0 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: rest, ip := 23 }
    8 (encodeScriptNum acc.c1) _
    (encodeScriptNum acc.c0 :: encodeScriptNum fac.c2 :: encodeScriptNum fac.c1 :: encodeScriptNum fac.c0 ::
     encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc.c2 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl hf8 rfl rfl
  have h24 := step1_smallInt { s0 with stack := encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: encodeScriptNum fac.c2 :: encodeScriptNum fac.c1 :: encodeScriptNum fac.c0 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc.c2 :: rest, ip := 24 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h25 := step1_roll { s0 with stack := encodeScriptNum 8 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: encodeScriptNum fac.c2 :: encodeScriptNum fac.c1 :: encodeScriptNum fac.c0 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc.c2 :: rest, ip := 25 }
    8 (encodeScriptNum acc.c2) _
    (encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: encodeScriptNum fac.c2 :: encodeScriptNum fac.c1 :: encodeScriptNum fac.c0 ::
     encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl hf8 rfl rfl
  let gR := encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: rest
  have h26 := step1_push { s0 with stack := encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: encodeScriptNum fac.c2 :: encodeScriptNum fac.c1 :: encodeScriptNum fac.c0 :: gR, ip := 26 }
    .op0 ByteArray.empty rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h27 := invoke_spec_fn cert_v2_fn0_MULE
    { s0 with stack := ByteArray.empty :: encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: encodeScriptNum fac.c2 :: encodeScriptNum fac.c1 :: encodeScriptNum fac.c0 :: gR, ip := 27 }
    ByteArray.empty v2FnBody_0
    (encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: encodeScriptNum fac.c2 :: encodeScriptNum fac.c1 :: encodeScriptNum fac.c0 :: gR)
    (encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: gR) altOut fnOut 46
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_0) decode_v2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, fac, acc, gR, hfac, hacc, rfl, rfl⟩
  let acc'S := encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: gR
  have h28 := step1_smallInt { s0 with stack := acc'S, ip := 28 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h29 := step1_roll { s0 with stack := encodeScriptNum 5 :: acc'S, ip := 29 }
    5 (encodeScriptNum g.c0) acc'S
    (encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl hf5 rfl rfl
  have h30 := step1_smallInt { s0 with stack := encodeScriptNum g.c0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: rest, ip := 30 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h31 := step1_roll { s0 with stack := encodeScriptNum 5 :: encodeScriptNum g.c0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: rest, ip := 31 }
    5 (encodeScriptNum g.c1) _
    (encodeScriptNum g.c0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: encodeScriptNum g.c2 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl hf5 rfl rfl
  have h32 := step1_smallInt { s0 with stack := encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: encodeScriptNum g.c2 :: rest, ip := 32 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h33 := step1_roll { s0 with stack := encodeScriptNum 5 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: encodeScriptNum g.c2 :: rest, ip := 33 }
    5 (encodeScriptNum g.c2) _
    (encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl hf5 rfl rfl
  have pA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12
  have pB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h13 h14) h15) h16) h17) h18') h19') h20) h21) h22) h23
  have pC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h24 h25) h26) h27) h28) h29) h30) h31) h32) h33
  exact runsTo_trans (runsTo_trans pA pB) pC

def v2FnOps_27 : Array Opcode :=
  #[.opSmallInt 16, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke]
theorem decode_v2FnBody_27 : decodeBytecode v2FnBody_27 = some v2FnOps_27 :=
  decode_of_list_eq v2FnBody_27 v2FnOps_27 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_27 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x1b]) = some v2FnBody_27 := rfl

/-- **Certified `v2FnBody_27` (`GET_EF_COLW_SQE`, 8 B):** slices `z = blob[off..off+24)`, updates
    column weight `acc'`, and squares `g ↦ g²`. -/
theorem cert_v2_fn27_GET_EF_COLW_SQE :
    FnSpec v2FnOps_27 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 226 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob : ByteArray) (off : Nat) (acc g : EF3) (rest : List ByteArray),
        FitsNum (Int.ofNat off) ∧ off + 24 ≤ blob.size ∧
        acc.canonical ∧ g.canonical ∧ (decodeEF3_24 (blob.extract off (off + 24))).canonical ∧
        let z := decodeEF3_24 (blob.extract off (off + 24))
        let acc' := EF3.mul (EF3.addBase (EF3.mul z (EF3.sub g EF3.one)) 1) acc
        let g2 := EF3.sq g
        sin = encodeScriptNum (Int.ofNat off) :: blob ::
              encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 ::
              encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: rest ∧
        sout = encodeScriptNum g2.c2 :: encodeScriptNum g2.c1 :: encodeScriptNum g2.c0 ::
               encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, blob, off, acc, g, rest, hfit, hbd, hacc, hg, hz, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let z := decodeEF3_24 (blob.extract off (off + 24))
  let acc' := EF3.mul (EF3.addBase (EF3.mul z (EF3.sub g EF3.one)) 1) acc
  let g2 := EF3.sq g
  let tail := encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 ::
              encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: rest
  let s0 : VmState := {
    ops := v2FnOps_27, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat off) :: blob :: tail,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_smallInt s0 16 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := invoke_spec_fn cert_v2_fn16_GET_EF { s0 with stack := encodeScriptNum 16 :: encodeScriptNum (Int.ofNat off) :: blob :: tail, ip := 1 }
    (encodeScriptNum 16) v2FnBody_16 (encodeScriptNum (Int.ofNat off) :: blob :: tail)
    (encodeScriptNum z.c2 :: encodeScriptNum z.c1 :: encodeScriptNum z.c0 :: tail) altOut fnOut 31
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_16) decode_v2FnBody_16
    ⟨hcfg, htbl, rfl, rfl, rfl, blob, off, tail, hfit, hbd, rfl, rfl⟩
  have h2 := step1_push { s0 with stack := encodeScriptNum z.c2 :: encodeScriptNum z.c1 :: encodeScriptNum z.c0 :: tail, ip := 2 }
    (.direct 1) (ByteArray.mk #[0x45]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h3 := invoke_spec_fn cert_v2_fn69_COLW_STEP
    { s0 with stack := ByteArray.mk #[0x45] :: encodeScriptNum z.c2 :: encodeScriptNum z.c1 :: encodeScriptNum z.c0 :: tail, ip := 3 }
    (ByteArray.mk #[0x45]) v2FnBody_69 (encodeScriptNum z.c2 :: encodeScriptNum z.c1 :: encodeScriptNum z.c0 :: tail)
    (encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest) altOut fnOut 150
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_69) decode_v2FnBody_69
    ⟨hcfg, htbl, rfl, rfl, rfl, acc, g, z, rest, hacc, hg, hz, rfl, rfl⟩
  have h4 := step1_push { s0 with stack := encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest, ip := 4 }
    (.direct 1) (ByteArray.mk #[0x1e]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h5 := invoke_spec_fn cert_v2_fn30_SQE
    { s0 with stack := ByteArray.mk #[0x1e] :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest, ip := 5 }
    (ByteArray.mk #[0x1e]) v2FnBody_30
    (encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest)
    (encodeScriptNum g2.c2 :: encodeScriptNum g2.c1 :: encodeScriptNum g2.c0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest) altOut fnOut 39
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_30) decode_v2FnBody_30
    ⟨hcfg, htbl, rfl, rfl, rfl, g, encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest, hg, rfl, rfl⟩
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5

/-! ## Section 2: 13 EF3 & Transcript Compositional Helpers (`36, 55, 54, 64, 73, 77, 82, 83, 78, 29, 71, 80, 87`) -/

theorem v2FnLookup_18 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x12]) = some v2FnBody_18 := rfl
theorem v2FnLookup_66 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x42]) = some v2FnBody_66 := rfl
theorem v2FnLookup_17 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x11]) = some v2FnBody_17 := rfl

def v2FnOps_36 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 2, .opInvoke, .opToAltStack]
theorem decode_v2FnBody_36 : decodeBytecode v2FnBody_36 = some v2FnOps_36 := decode_of_list_eq v2FnBody_36 v2FnOps_36 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_36 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x24]) = some v2FnBody_36 := rfl

/-- **Certified `v2FnBody_36` (`DUP3_PK_ALT`, 6 B):** duplicates `a`, packs to 24B, pushes to altstack. -/
theorem cert_v2_fn36_DUP3_PK_ALT :
    FnSpec v2FnOps_36 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 31 ∧ fnOut = fn ∧
      ∃ (a : EF3) (rest : List ByteArray),
        a.canonical ∧
        sin = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        altOut = encodeEF3_24 a :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, hfn, a, rest, ha, hsin, hsout, halt⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst hsout; subst halt
  let aS := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest
  let s0 : VmState := { ops := v2FnOps_36, ip := 0, codeSep := cs, stack := aS, altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push s0 (.direct 1) (ByteArray.mk #[0x12]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h1 := invoke_spec_fn cert_v2_fn18_DUP3_TOP { s0 with stack := ByteArray.mk #[0x12] :: aS, ip := 1 }
    (ByteArray.mk #[0x12]) v2FnBody_18 aS (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: aS) alt fnOut 6
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_18) decode_v2FnBody_18
    ⟨hcfg, rfl, rfl, rfl, encodeScriptNum a.c2, encodeScriptNum a.c1, encodeScriptNum a.c0, rest, rfl, rfl⟩
  have h2 := step1_smallInt { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: aS, ip := 2 } 2 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := invoke_spec_fn cert_v2_fn2_PK_EF { s0 with stack := encodeScriptNum 2 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: aS, ip := 3 }
    (encodeScriptNum 2) v2FnBody_2 (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: aS) (encodeEF3_24 a :: aS) alt fnOut 20
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_2) decode_v2FnBody_2 ⟨hcfg, rfl, rfl, rfl, a, aS, ha, rfl, rfl⟩
  have h4 := step1_toAltStack { s0 with stack := encodeEF3_24 a :: aS, ip := 4 } (encodeEF3_24 a) aS rfl hact (by dsimp [s0]; decide) rfl rfl
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4

def v2FnOps_55 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke]
theorem decode_v2FnBody_55 : decodeBytecode v2FnBody_55 = some v2FnOps_55 := decode_of_list_eq v2FnBody_55 v2FnOps_55 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_55 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x37]) = some v2FnBody_55 := rfl

/-- **Certified `v2FnBody_55` (`SQE_DUP3_PK_ALT`, 9 B):** squares `a`, saves `encodeEF3_24 (a²)` to alt, leaves 2 copies of `a²`. -/
theorem cert_v2_fn55_SQE_DUP3_PK_ALT :
    FnSpec v2FnOps_55 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 82 ∧ fnOut = fn ∧
      ∃ (a : EF3) (rest : List ByteArray),
        a.canonical ∧
        let a2 := EF3.sq a
        sin = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum a2.c2 :: encodeScriptNum a2.c1 :: encodeScriptNum a2.c0 ::
               encodeScriptNum a2.c2 :: encodeScriptNum a2.c1 :: encodeScriptNum a2.c0 :: rest ∧
        altOut = encodeEF3_24 a2 :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, hfn, a, rest, ha, hsin, hsout, halt⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst hsout; subst halt
  let a2 := EF3.sq a; have ha2 : a2.canonical := v2_ef3_mul_canonical a a
  let a2S := encodeScriptNum a2.c2 :: encodeScriptNum a2.c1 :: encodeScriptNum a2.c0 :: rest
  let s0 : VmState := { ops := v2FnOps_55, ip := 0, codeSep := cs, stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push s0 (.direct 1) (ByteArray.mk #[0x1e]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h1 := invoke_spec_fn cert_v2_fn30_SQE { s0 with stack := ByteArray.mk #[0x1e] :: s0.stack, ip := 1 }
    (ByteArray.mk #[0x1e]) v2FnBody_30 s0.stack a2S alt fnOut 39
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_30) decode_v2FnBody_30 ⟨hcfg, htbl, rfl, rfl, rfl, a, rest, ha, rfl, rfl⟩
  have h2 := step1_push { s0 with stack := a2S, ip := 2 } (.direct 1) (ByteArray.mk #[0x24]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h3 := invoke_spec_fn cert_v2_fn36_DUP3_PK_ALT { s0 with stack := ByteArray.mk #[0x24] :: a2S, ip := 3 }
    (ByteArray.mk #[0x24]) v2FnBody_36 a2S a2S (encodeEF3_24 a2 :: alt) fnOut 31
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_36) decode_v2FnBody_36 ⟨hcfg, htbl, rfl, rfl, a2, rest, ha2, rfl, rfl, rfl⟩
  have h4 := step1_push { s0 with stack := a2S, altStack := encodeEF3_24 a2 :: alt, ip := 4 } (.direct 1) (ByteArray.mk #[0x12]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h5 := invoke_spec_fn cert_v2_fn18_DUP3_TOP { s0 with stack := ByteArray.mk #[0x12] :: a2S, altStack := encodeEF3_24 a2 :: alt, ip := 5 }
    (ByteArray.mk #[0x12]) v2FnBody_18 a2S (encodeScriptNum a2.c2 :: encodeScriptNum a2.c1 :: encodeScriptNum a2.c0 :: a2S) (encodeEF3_24 a2 :: alt) fnOut 6
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_18) decode_v2FnBody_18
    ⟨hcfg, rfl, rfl, rfl, encodeScriptNum a2.c2, encodeScriptNum a2.c1, encodeScriptNum a2.c0, rest, rfl, rfl⟩
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5

def v2FnOps_54 : Array Opcode :=
  #[.opSplit, .opSmallInt 6, .opRoll, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x42]), .opInvoke]
theorem decode_v2FnBody_54 : decodeBytecode v2FnBody_54 = some v2FnOps_54 := decode_of_list_eq v2FnBody_54 v2FnOps_54 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_54 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x36]) = some v2FnBody_54 := rfl

/-- **Certified `v2FnBody_54` (`SPLIT_ROLL6_OBS`, 8 B):** splits `bs` at `n`, rolls transcript state from depth 6, observes `bs[0..n)`. -/
theorem cert_v2_fn54_SPLIT_ROLL6_OBS :
    FnSpec v2FnOps_54 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 13 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (bs x1 x2 x3 x4 st : ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat n) ∧ n ≤ bs.size ∧ st.size + 1 + n ≤ 10000 ∧
        sin = encodeScriptNum (Int.ofNat n) :: bs :: x1 :: x2 :: x3 :: x4 :: st :: rest ∧
        sout = obsSpec st (bs.extract 0 n) :: bs.extract n bs.size :: bs.extract 0 n :: x1 :: x2 :: x3 :: x4 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, n, bs, x1, x2, x3, x4, st, rest, hfnFit, hnle, hsz, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hpreSz : (bs.extract 0 n).size = n := by rw [ba_size_extract bs 0 n (by omega)]; omega
  let s0 : VmState := { ops := v2FnOps_54, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat n) :: bs :: x1 :: x2 :: x3 :: x4 :: st :: rest, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_split s0 n bs (x1 :: x2 :: x3 :: x4 :: st :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hfnFit rfl hnle
  have h1 := step1_smallInt { s0 with stack := bs.extract n bs.size :: bs.extract 0 n :: x1 :: x2 :: x3 :: x4 :: st :: rest, ip := 1 } 6 rfl hact (by dsimp [s0]; decide) rfl
  have h2 := step1_roll { s0 with stack := encodeScriptNum 6 :: bs.extract n bs.size :: bs.extract 0 n :: x1 :: x2 :: x3 :: x4 :: st :: rest, ip := 2 }
    6 st (bs.extract n bs.size :: bs.extract 0 n :: x1 :: x2 :: x3 :: x4 :: st :: rest)
    (bs.extract n bs.size :: bs.extract 0 n :: x1 :: x2 :: x3 :: x4 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 6 (by decide)) rfl rfl
  have h3 := step1_smallInt { s0 with stack := st :: bs.extract n bs.size :: bs.extract 0 n :: x1 :: x2 :: x3 :: x4 :: rest, ip := 3 } 2 rfl hact (by dsimp [s0]; decide) rfl
  have h4 := step1_pick { s0 with stack := encodeScriptNum 2 :: st :: bs.extract n bs.size :: bs.extract 0 n :: x1 :: x2 :: x3 :: x4 :: rest, ip := 4 }
    2 (bs.extract 0 n) (st :: bs.extract n bs.size :: bs.extract 0 n :: x1 :: x2 :: x3 :: x4 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 2 (by decide)) rfl rfl
  have h5 := step1_push { s0 with stack := bs.extract 0 n :: st :: bs.extract n bs.size :: bs.extract 0 n :: x1 :: x2 :: x3 :: x4 :: rest, ip := 5 }
    (.direct 1) (ByteArray.mk #[0x42]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h6 := invoke_spec_fn cert_v2_fn66_OBS
    { s0 with stack := ByteArray.mk #[0x42] :: bs.extract 0 n :: st :: bs.extract n bs.size :: bs.extract 0 n :: x1 :: x2 :: x3 :: x4 :: rest, ip := 6 }
    (ByteArray.mk #[0x42]) v2FnBody_66
    (bs.extract 0 n :: st :: bs.extract n bs.size :: bs.extract 0 n :: x1 :: x2 :: x3 :: x4 :: rest)
    (obsSpec st (bs.extract 0 n) :: bs.extract n bs.size :: bs.extract 0 n :: x1 :: x2 :: x3 :: x4 :: rest) altOut fnOut 6
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_66) decode_v2FnBody_66
    ⟨hcfg, rfl, rfl, rfl, bs.extract 0 n, st, bs.extract n bs.size :: bs.extract 0 n :: x1 :: x2 :: x3 :: x4 :: rest, by omega, rfl, rfl⟩
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6

def v2FnOps_64 : Array Opcode :=
  #[.opSmallInt 1, .opInvoke, .opSmallInt 10, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opSmallInt 11, .opInvoke]
theorem decode_v2FnBody_64 : decodeBytecode v2FnBody_64 = some v2FnOps_64 := decode_of_list_eq v2FnBody_64 v2FnOps_64 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_64 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x40]) = some v2FnBody_64 := rfl

/-- **Certified `v2FnBody_64` (`ADDE_PICK10_OFF48_MULE`, 8 B):** computes `(a + b) * decodeEF3_24 (blob[48..72))`. -/
theorem cert_v2_fn64_ADDE_PICK10_OFF48_MULE :
    FnSpec v2FnOps_64 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 104 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (blob : ByteArray) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        let ab := EF3.add a b
        (encodeScriptNum ab.c2 :: encodeScriptNum ab.c1 :: encodeScriptNum ab.c0 :: rest)[10]? = some blob ∧
        72 ≤ blob.size ∧ (decodeEF3_24 (blob.extract 48 72)).canonical ∧
        let res := EF3.mul ab (decodeEF3_24 (blob.extract 48 72))
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, a, b, blob, rest, ha, hb, hget, hsz, hbc, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let ab := EF3.add a b
  have hab : ab.canonical := ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have h48 : encodeScriptNum (Int.ofNat 48) = ByteArray.mk #[0x30] :=
    encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  let abS := encodeScriptNum ab.c2 :: encodeScriptNum ab.c1 :: encodeScriptNum ab.c0 :: rest
  let s0 : VmState := {
    ops := v2FnOps_64, ip := 0, codeSep := cs,
    stack := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_smallInt s0 1 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := invoke_spec_fn cert_v2_fn1_ADDE { s0 with stack := encodeScriptNum 1 :: s0.stack, ip := 1 }
    (encodeScriptNum 1) v2FnBody_1 s0.stack abS altOut fnOut 16
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_1) decode_v2FnBody_1 ⟨hcfg, rfl, rfl, rfl, a, b, rest, ha, hb, rfl, rfl⟩
  have h2 := step1_smallInt { s0 with stack := abS, ip := 2 } 10 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := step1_pick { s0 with stack := encodeScriptNum 10 :: abS, ip := 3 } 10 blob abS rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 10 (by decide)) rfl hget
  have h4 := step1_push { s0 with stack := blob :: abS, ip := 4 } (.direct 1) (ByteArray.mk #[0x30]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← h48] at h4
  have h5 := step1_smallInt { s0 with stack := encodeScriptNum (Int.ofNat 48) :: blob :: abS, ip := 5 } 11 rfl hact (by dsimp [s0]; decide) rfl
  have h6 := invoke_spec_fn cert_v2_fn11_GET_EF_MULE
    { s0 with stack := encodeScriptNum 11 :: encodeScriptNum (Int.ofNat 48) :: blob :: abS, ip := 6 }
    (encodeScriptNum 11) v2FnBody_11 (encodeScriptNum (Int.ofNat 48) :: blob :: abS)
    (encodeScriptNum (EF3.mul ab (decodeEF3_24 (blob.extract 48 72))).c2 ::
     encodeScriptNum (EF3.mul ab (decodeEF3_24 (blob.extract 48 72))).c1 ::
     encodeScriptNum (EF3.mul ab (decodeEF3_24 (blob.extract 48 72))).c0 :: rest) altOut fnOut 81
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_11) decode_v2FnBody_11
    ⟨hcfg, htbl, rfl, rfl, rfl, blob, 48, ab, rest, fitsNum_small 48 (by decide), by omega, hab, hbc, rfl, rfl⟩
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6

def v2FnOps_73 : Array Opcode :=
  #[.opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opSmallInt 15, .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .opSmallInt 9, .opSmallInt 3, .opInvoke]
theorem decode_v2FnBody_73 : decodeBytecode v2FnBody_73 = some v2FnOps_73 := decode_of_list_eq v2FnBody_73 v2FnOps_73 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_73 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x49]) = some v2FnBody_73 := rfl

/-- **Certified `v2FnBody_73` (`SUBE_COMBO`, 12 B):** compositional chain `8` (`SUBE`) → `15` (`PICK0_MULE`)
    → `64` (`ADDE_PICK10_OFF48_MULE`) → `3` (`PICK_GET_EF0`). -/
theorem cert_v2_fn73_SUBE_COMBO :
    FnSpec v2FnOps_73 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 258 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (prev a b : EF3) (bl1 bl2 bl3 : ByteArray) (rest : List ByteArray),
        prev.canonical ∧ a.canonical ∧ b.canonical ∧
        let d := EF3.sub a b
        let prevS := encodeScriptNum prev.c2 :: encodeScriptNum prev.c1 :: encodeScriptNum prev.c0 :: rest
        (encodeScriptNum d.c2 :: encodeScriptNum d.c1 :: encodeScriptNum d.c0 :: prevS)[17]? = some bl1 ∧
        24 ≤ bl1.size ∧ (decodeEF3_24 (bl1.extract 0 24)).canonical ∧
        let m1 := EF3.mul d (decodeEF3_24 (bl1.extract 0 24))
        let s1 := EF3.add prev m1
        (encodeScriptNum s1.c2 :: encodeScriptNum s1.c1 :: encodeScriptNum s1.c0 :: rest)[10]? = some bl2 ∧
        72 ≤ bl2.size ∧ (decodeEF3_24 (bl2.extract 48 72)).canonical ∧
        let m2 := EF3.mul s1 (decodeEF3_24 (bl2.extract 48 72))
        (encodeScriptNum m2.c2 :: encodeScriptNum m2.c1 :: encodeScriptNum m2.c0 :: rest)[9]? = some bl3 ∧
        24 ≤ bl3.size ∧
        let c3 := decodeEF3_24 (bl3.extract 0 24)
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: prevS ∧
        sout = encodeScriptNum c3.c2 :: encodeScriptNum c3.c1 :: encodeScriptNum c3.c0 ::
               encodeScriptNum m2.c2 :: encodeScriptNum m2.c1 :: encodeScriptNum m2.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, prev, a, b, bl1, bl2, bl3, rest, hprev, ha, hb, hg1, hs1, hc1, hg2, hs2, hc2, hg3, hs3, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let d := EF3.sub a b
  let prevS := encodeScriptNum prev.c2 :: encodeScriptNum prev.c1 :: encodeScriptNum prev.c0 :: rest
  let dS := encodeScriptNum d.c2 :: encodeScriptNum d.c1 :: encodeScriptNum d.c0 :: prevS
  let m1 := EF3.mul d (decodeEF3_24 (bl1.extract 0 24))
  let m1S := encodeScriptNum m1.c2 :: encodeScriptNum m1.c1 :: encodeScriptNum m1.c0 :: prevS
  let s1 := EF3.add prev m1
  let m2 := EF3.mul s1 (decodeEF3_24 (bl2.extract 48 72))
  let m2S := encodeScriptNum m2.c2 :: encodeScriptNum m2.c1 :: encodeScriptNum m2.c0 :: rest
  let c3 := decodeEF3_24 (bl3.extract 0 24)
  have h17 : encodeScriptNum (Int.ofNat 17) = ByteArray.mk #[0x11] :=
    encodeScriptNum_of_pos_bytes 17 [0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  let s0 : VmState := {
    ops := v2FnOps_73, ip := 0, codeSep := cs,
    stack := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: prevS,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_smallInt s0 8 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := invoke_spec_fn cert_v2_fn8_SUBE { s0 with stack := encodeScriptNum 8 :: s0.stack, ip := 1 }
    (encodeScriptNum 8) v2FnBody_8 s0.stack dS altOut fnOut 24
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_8) decode_v2FnBody_8 ⟨hcfg, rfl, rfl, rfl, a, b, prevS, ha, hb, rfl, rfl⟩
  have h2 := step1_push { s0 with stack := dS, ip := 2 } (.direct 1) (ByteArray.mk #[0x11]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← h17] at h2
  have h3 := step1_smallInt { s0 with stack := encodeScriptNum (Int.ofNat 17) :: dS, ip := 3 } 15 rfl hact (by dsimp [s0]; decide) rfl
  have h4 := invoke_spec_fn cert_v2_fn15_PICK0_MULE { s0 with stack := encodeScriptNum 15 :: encodeScriptNum (Int.ofNat 17) :: dS, ip := 4 }
    (encodeScriptNum 15) v2FnBody_15 (encodeScriptNum (Int.ofNat 17) :: dS) m1S altOut fnOut 85
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_15) decode_v2FnBody_15
    ⟨hcfg, htbl, rfl, rfl, rfl, 17, bl1, d, prevS, fitsNum_small 17 (by decide), v2_ef3_sub_canonical a b, hg1, hs1, hc1, rfl, rfl⟩
  have h5 := step1_push { s0 with stack := m1S, ip := 5 } (.direct 1) (ByteArray.mk #[0x40]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h6 := invoke_spec_fn cert_v2_fn64_ADDE_PICK10_OFF48_MULE { s0 with stack := ByteArray.mk #[0x40] :: m1S, ip := 6 }
    (ByteArray.mk #[0x40]) v2FnBody_64 m1S m2S altOut fnOut 104
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_64) decode_v2FnBody_64
    ⟨hcfg, htbl, rfl, rfl, rfl, prev, m1, bl2, rest, hprev, v2_ef3_mul_canonical _ _, hg2, hs2, hc2, rfl, rfl⟩
  have h7 := step1_smallInt { s0 with stack := m2S, ip := 7 } 9 rfl hact (by dsimp [s0]; decide) rfl
  have h8 := step1_smallInt { s0 with stack := encodeScriptNum 9 :: m2S, ip := 8 } 3 rfl hact (by dsimp [s0]; decide) rfl
  have h9 := invoke_spec_fn cert_v2_fn3_PICK_GET_EF0 { s0 with stack := encodeScriptNum 3 :: encodeScriptNum 9 :: m2S, ip := 9 }
    (encodeScriptNum 3) v2FnBody_3 (encodeScriptNum 9 :: m2S)
    (encodeScriptNum c3.c2 :: encodeScriptNum c3.c1 :: encodeScriptNum c3.c0 :: m2S) altOut fnOut 35
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_3) decode_v2FnBody_3
    ⟨hcfg, htbl, rfl, rfl, rfl, 9, bl3, m2S, fitsNum_small 9 (by decide), hg3, hs3, rfl, rfl⟩
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9

def v2FnOps_77 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .opSmallInt 14, .opPick,
    .push (.direct 1) (ByteArray.mk #[0x30]), .opSmallInt 16, .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02])]
theorem decode_v2FnBody_77 : decodeBytecode v2FnBody_77 = some v2FnOps_77 := decode_of_list_eq v2FnBody_77 v2FnOps_77 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_77 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x4d]) = some v2FnBody_77 := rfl

/-- **Certified `v2FnBody_77` (`COMBO_64_16_PICK`, 15 B):** runs `64`, picks & unpacks `bl2[48..72)`, picks `bl3`, pushes `672`. -/
theorem cert_v2_fn77_COMBO_64_16_PICK :
    FnSpec v2FnOps_77 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 145 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (bl1 bl2 bl3 : ByteArray) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        let ab := EF3.add a b
        (encodeScriptNum ab.c2 :: encodeScriptNum ab.c1 :: encodeScriptNum ab.c0 :: rest)[10]? = some bl1 ∧
        72 ≤ bl1.size ∧ (decodeEF3_24 (bl1.extract 48 72)).canonical ∧
        let res := EF3.mul ab (decodeEF3_24 (bl1.extract 48 72))
        let resS := encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest
        resS[14]? = some bl2 ∧ 72 ≤ bl2.size ∧
        let u := decodeEF3_24 (bl2.extract 48 72)
        let uS := encodeScriptNum u.c2 :: encodeScriptNum u.c1 :: encodeScriptNum u.c0 :: resS
        uS[27]? = some bl3 ∧
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = ByteArray.mk #[0xa0, 0x02] :: bl3 :: uS) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, a, b, bl1, bl2, bl3, rest, ha, hb, hg1, hs1, hc1, hg2, hs2, hg3, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let ab := EF3.add a b; let res := EF3.mul ab (decodeEF3_24 (bl1.extract 48 72))
  let resS := encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest
  let u := decodeEF3_24 (bl2.extract 48 72)
  let uS := encodeScriptNum u.c2 :: encodeScriptNum u.c1 :: encodeScriptNum u.c0 :: resS
  have h48 : encodeScriptNum (Int.ofNat 48) = ByteArray.mk #[0x30] := encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h27 : encodeScriptNum (Int.ofNat 27) = ByteArray.mk #[0x1b] := encodeScriptNum_of_pos_bytes 27 [0x1b] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  let s0 : VmState := {
    ops := v2FnOps_77, ip := 0, codeSep := cs,
    stack := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push s0 (.direct 1) (ByteArray.mk #[0x40]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h1 := invoke_spec_fn cert_v2_fn64_ADDE_PICK10_OFF48_MULE { s0 with stack := ByteArray.mk #[0x40] :: s0.stack, ip := 1 }
    (ByteArray.mk #[0x40]) v2FnBody_64 s0.stack resS altOut fnOut 104
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_64) decode_v2FnBody_64
    ⟨hcfg, htbl, rfl, rfl, rfl, a, b, bl1, rest, ha, hb, hg1, hs1, hc1, rfl, rfl⟩
  have h2 := step1_smallInt { s0 with stack := resS, ip := 2 } 14 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := step1_pick { s0 with stack := encodeScriptNum 14 :: resS, ip := 3 } 14 bl2 resS rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 14 (by decide)) rfl hg2
  have h4 := step1_push { s0 with stack := bl2 :: resS, ip := 4 } (.direct 1) (ByteArray.mk #[0x30]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← h48] at h4
  have h5 := step1_smallInt { s0 with stack := encodeScriptNum (Int.ofNat 48) :: bl2 :: resS, ip := 5 } 16 rfl hact (by dsimp [s0]; decide) rfl
  have h6 := invoke_spec_fn cert_v2_fn16_GET_EF { s0 with stack := encodeScriptNum 16 :: encodeScriptNum (Int.ofNat 48) :: bl2 :: resS, ip := 6 }
    (encodeScriptNum 16) v2FnBody_16 (encodeScriptNum (Int.ofNat 48) :: bl2 :: resS) uS altOut fnOut 31
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_16) decode_v2FnBody_16
    ⟨hcfg, htbl, rfl, rfl, rfl, bl2, 48, resS, fitsNum_small 48 (by decide), by omega, rfl, rfl⟩
  have h7 := step1_push { s0 with stack := uS, ip := 7 } (.direct 1) (ByteArray.mk #[0x1b]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← h27] at h7
  have h8 := step1_pick { s0 with stack := encodeScriptNum (Int.ofNat 27) :: uS, ip := 8 } 27 bl3 uS rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 27 (by decide)) rfl hg3
  have h9 := step1_push { s0 with stack := bl3 :: uS, ip := 9 } (.direct 2) (ByteArray.mk #[0xa0, 0x02]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9

def v2FnOps_82 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke, .opToAltStack,
    .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke,
    .opSmallInt 2, .opPick, .opSub, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke]
theorem decode_v2FnBody_82 : decodeBytecode v2FnBody_82 = some v2FnOps_82 := decode_of_list_eq v2FnBody_82 v2FnOps_82 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_82 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x52]) = some v2FnBody_82 := rfl

/-- **Certified `v2FnBody_82` (`SPLIT_PK24_DIFF_P`, 19 B):** splits two 24B `EF3`s into Kronecker integers,
    pushes first + two tails to alt, computes `pack17 b - y` (where `y` is at depth 2) and pushes `P_PK`. -/
theorem cert_v2_fn82_SPLIT_PK24_DIFF_P :
    FnSpec v2FnOps_82 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 59 ∧ fnOut = fn ∧
      ∃ (bs1 bs2 x : ByteArray) (y : Int) (rest : List ByteArray),
        24 ≤ bs1.size ∧ 24 ≤ bs2.size ∧ FitsNum y ∧
        let a := decodeEF3_24 (bs1.extract 0 24)
        let b := decodeEF3_24 (bs2.extract 0 24)
        FitsNum (pack17 b - y) ∧
        sin = bs1 :: bs2 :: x :: encodeScriptNum y :: rest ∧
        sout = encodeScriptNum (pack17 ⟨P, P, P⟩) :: encodeScriptNum (pack17 b - y) :: x :: encodeScriptNum y :: rest ∧
        altOut = bs2.extract 24 bs2.size :: encodeScriptNum (pack17 a) :: bs1.extract 24 bs1.size :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, hfn, bs1, bs2, x, y, rest, h1sz, h2sz, hfy, hfd, hsin, hsout, halt⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst hsout; subst halt
  have h24 : encodeScriptNum (Int.ofNat 24) = ByteArray.mk #[0x18] := encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hp1Sz : (bs1.extract 0 24).size = 24 := by rw [ba_size_extract bs1 0 24 (by omega)]; omega
  have hp2Sz : (bs2.extract 0 24).size = 24 := by rw [ba_size_extract bs2 0 24 (by omega)]; omega
  let a := decodeEF3_24 (bs1.extract 0 24); let b := decodeEF3_24 (bs2.extract 0 24)
  have hfb : FitsNum (pack17 b) := by
    have hs0 : ((bs2.extract 0 24).extract 0 8).size = 8 := by rw [ba_size_extract _ 0 8 (by decide), hp2Sz]; decide
    have hs1 : ((bs2.extract 0 24).extract 8 16).size = 8 := by rw [ba_size_extract _ 8 16 (by decide), hp2Sz]; decide
    have hs2 : ((bs2.extract 0 24).extract 16 24).size = 8 := by rw [ba_size_extract _ 16 24 (by decide), hp2Sz]; decide
    exact (v2_decode_pk24_to_17_right _ _ _ hs0 hs1 hs2).2.2
  have hlk50 := v2FnLookup_of_hasTable htbl v2FnLookup_50
  let tail := x :: encodeScriptNum y :: rest
  let s0 : VmState := { ops := v2FnOps_82, ip := 0, codeSep := cs, stack := bs1 :: bs2 :: tail, altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push s0 (.direct 1) (ByteArray.mk #[0x18]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← h24] at h0
  have h1 := step1_split { s0 with stack := encodeScriptNum (Int.ofNat 24) :: bs1 :: bs2 :: tail, ip := 1 } 24 bs1 (bs2 :: tail) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 24 (by decide)) rfl h1sz
  have h2 := step1_push { s0 with stack := bs1.extract 24 bs1.size :: bs1.extract 0 24 :: bs2 :: tail, ip := 2 } (.direct 1) (ByteArray.mk #[0x32]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  let alt1 := bs1.extract 24 bs1.size :: alt
  have h3 := invoke_spec_fn cert_v2_fn50_PK24_TO_17_ALT
    { s0 with stack := ByteArray.mk #[0x32] :: bs1.extract 24 bs1.size :: bs1.extract 0 24 :: bs2 :: tail, ip := 3 }
    (ByteArray.mk #[0x32]) v2FnBody_50 (bs1.extract 24 bs1.size :: bs1.extract 0 24 :: bs2 :: tail)
    (encodeScriptNum (pack17 a) :: bs2 :: tail) alt1 fnOut 22
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk50 decode_v2FnBody_50 ⟨hcfg, htbl, rfl, rfl, bs1.extract 24 bs1.size, bs1.extract 0 24, bs2 :: tail, hp1Sz, rfl, rfl, rfl⟩
  have h4 := step1_toAltStack { s0 with stack := encodeScriptNum (pack17 a) :: bs2 :: tail, altStack := alt1, ip := 4 } (encodeScriptNum (pack17 a)) (bs2 :: tail) rfl hact (by dsimp [s0]; decide) rfl rfl
  let alt2 := encodeScriptNum (pack17 a) :: alt1
  have h5 := step1_push { s0 with stack := bs2 :: tail, altStack := alt2, ip := 5 } (.direct 1) (ByteArray.mk #[0x18]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← h24] at h5
  have h6 := step1_split { s0 with stack := encodeScriptNum (Int.ofNat 24) :: bs2 :: tail, altStack := alt2, ip := 6 } 24 bs2 tail rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 24 (by decide)) rfl h2sz
  have h7 := step1_push { s0 with stack := bs2.extract 24 bs2.size :: bs2.extract 0 24 :: tail, altStack := alt2, ip := 7 } (.direct 1) (ByteArray.mk #[0x32]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  let alt3 := bs2.extract 24 bs2.size :: alt2
  have h8 := invoke_spec_fn cert_v2_fn50_PK24_TO_17_ALT
    { s0 with stack := ByteArray.mk #[0x32] :: bs2.extract 24 bs2.size :: bs2.extract 0 24 :: tail, altStack := alt2, ip := 8 }
    (ByteArray.mk #[0x32]) v2FnBody_50 (bs2.extract 24 bs2.size :: bs2.extract 0 24 :: tail)
    (encodeScriptNum (pack17 b) :: tail) alt3 fnOut 22
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk50 decode_v2FnBody_50 ⟨hcfg, htbl, rfl, rfl, bs2.extract 24 bs2.size, bs2.extract 0 24, tail, hp2Sz, rfl, rfl, rfl⟩
  have h9 := step1_smallInt { s0 with stack := encodeScriptNum (pack17 b) :: tail, altStack := alt3, ip := 9 } 2 rfl hact (by dsimp [s0]; decide) rfl
  have h10 := step1_pick { s0 with stack := encodeScriptNum 2 :: encodeScriptNum (pack17 b) :: tail, altStack := alt3, ip := 10 } 2 (encodeScriptNum y) (encodeScriptNum (pack17 b) :: tail) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 2 (by decide)) rfl rfl
  have h11 := step1_sub { s0 with stack := encodeScriptNum y :: encodeScriptNum (pack17 b) :: tail, altStack := alt3, ip := 11 }
    (pack17 b) y tail rfl hcfg hact (by dsimp [s0]; decide) rfl hfb hfy hfd rfl
  have h12 := step1_push { s0 with stack := encodeScriptNum (pack17 b - y) :: tail, altStack := alt3, ip := 12 } (.direct 1) (ByteArray.mk #[0x11]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h13 := invoke_spec_fn cert_v2_fn17_P_PK
    { s0 with stack := ByteArray.mk #[0x11] :: encodeScriptNum (pack17 b - y) :: tail, altStack := alt3, ip := 13 }
    (ByteArray.mk #[0x11]) v2FnBody_17 (encodeScriptNum (pack17 b - y) :: tail)
    (encodeScriptNum (pack17 ⟨P, P, P⟩) :: encodeScriptNum (pack17 b - y) :: tail) alt3 fnOut 1
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_17) decode_v2FnBody_17 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h7 h8) h9) h10) h11) h12) h13
  exact runsTo_trans hA hB

def v2FnOps_83 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSwap,
    .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack,
    .opSmallInt 12, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 12, .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x6b]), .opInvoke]
theorem decode_v2FnBody_83 : decodeBytecode v2FnBody_83 = some v2FnOps_83 := decode_of_list_eq v2FnBody_83 v2FnOps_83 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_83 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x53]) = some v2FnBody_83 := rfl

/-- **Certified `v2FnBody_83` (`SPLIT_PAIR_EQ_STEP`, 18 B):** pops 24B heads from two byte vectors,
    pushes their tails to alt, unpacks both via `12` (`UNPF_FAST`), and computes `EF3.eqFactor` via `107` (`EQ_STEP`). -/
theorem cert_v2_fn83_SPLIT_PAIR_EQ_STEP :
    FnSpec v2FnOps_83 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 157 ∧ fnOut = fn ∧
      ∃ (bs1 bs2 : ByteArray) (rest : List ByteArray),
        24 ≤ bs1.size ∧ 24 ≤ bs2.size ∧
        let a := decodeEF3_24 (bs2.extract 0 24)
        let b := decodeEF3_24 (bs1.extract 0 24)
        a.canonical ∧ b.canonical ∧
        sin = bs1 :: bs2 :: rest ∧
        sout = encodeScriptNum (EF3.eqFactor a b).c2 ::
               encodeScriptNum (EF3.eqFactor a b).c1 ::
               encodeScriptNum (EF3.eqFactor a b).c0 :: rest ∧
        altOut = bs2.extract 24 bs2.size :: bs1.extract 24 bs1.size :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, hfn, bs1, bs2, rest, h1sz, h2sz, ha, hb, hsin, hsout, halt⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst hsout; subst halt
  have h24 : encodeScriptNum (Int.ofNat 24) = ByteArray.mk #[0x18] := encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hp1Sz : (bs1.extract 0 24).size = 24 := by rw [ba_size_extract bs1 0 24 (by omega)]; omega
  have hp2Sz : (bs2.extract 0 24).size = 24 := by rw [ba_size_extract bs2 0 24 (by omega)]; omega
  let a := decodeEF3_24 (bs2.extract 0 24); let b := decodeEF3_24 (bs1.extract 0 24)
  let alt1 := bs1.extract 24 bs1.size :: alt
  let alt2 := bs2.extract 24 bs2.size :: alt1
  let s0 : VmState := { ops := v2FnOps_83, ip := 0, codeSep := cs, stack := bs1 :: bs2 :: rest, altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push s0 (.direct 1) (ByteArray.mk #[0x18]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide); rw [← h24] at h0
  have h1 := step1_split { s0 with stack := encodeScriptNum (Int.ofNat 24) :: bs1 :: bs2 :: rest, ip := 1 } 24 bs1 (bs2 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 24 (by decide)) rfl h1sz
  have h2 := step1_toAltStack { s0 with stack := bs1.extract 24 bs1.size :: bs1.extract 0 24 :: bs2 :: rest, ip := 2 } (bs1.extract 24 bs1.size) (bs1.extract 0 24 :: bs2 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h3 := step1_swap { s0 with stack := bs1.extract 0 24 :: bs2 :: rest, altStack := alt1, ip := 3 } (bs1.extract 0 24) bs2 rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h4 := step1_push { s0 with stack := bs2 :: bs1.extract 0 24 :: rest, altStack := alt1, ip := 4 } (.direct 1) (ByteArray.mk #[0x18]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide); rw [← h24] at h4
  have h5 := step1_split { s0 with stack := encodeScriptNum (Int.ofNat 24) :: bs2 :: bs1.extract 0 24 :: rest, altStack := alt1, ip := 5 } 24 bs2 (bs1.extract 0 24 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 24 (by decide)) rfl h2sz
  have h6 := step1_toAltStack { s0 with stack := bs2.extract 24 bs2.size :: bs2.extract 0 24 :: bs1.extract 0 24 :: rest, altStack := alt1, ip := 6 } (bs2.extract 24 bs2.size) (bs2.extract 0 24 :: bs1.extract 0 24 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h7 := step1_smallInt { s0 with stack := bs2.extract 0 24 :: bs1.extract 0 24 :: rest, altStack := alt2, ip := 7 } 12 rfl hact (by dsimp [s0]; decide) rfl
  have h8 := invoke_spec_fn cert_v2_fn12_UNPF_FAST { s0 with stack := encodeScriptNum 12 :: bs2.extract 0 24 :: bs1.extract 0 24 :: rest, altStack := alt2, ip := 8 }
    (encodeScriptNum 12) v2FnBody_12 (bs2.extract 0 24 :: bs1.extract 0 24 :: rest)
    (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: bs1.extract 0 24 :: rest) alt2 fnOut 22
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_12) decode_v2FnBody_12 ⟨hcfg, htbl, rfl, rfl, rfl, bs2.extract 0 24, bs1.extract 0 24 :: rest, hp2Sz, rfl, rfl⟩
  have h9 := step1_smallInt { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: bs1.extract 0 24 :: rest, altStack := alt2, ip := 9 } 3 rfl hact (by dsimp [s0]; decide) rfl
  have h10 := step1_roll { s0 with stack := encodeScriptNum 3 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: bs1.extract 0 24 :: rest, altStack := alt2, ip := 10 }
    3 (bs1.extract 0 24) (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: bs1.extract 0 24 :: rest)
    (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h11 := step1_smallInt { s0 with stack := bs1.extract 0 24 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := alt2, ip := 11 } 12 rfl hact (by dsimp [s0]; decide) rfl
  let abS := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest
  have h12 := invoke_spec_fn cert_v2_fn12_UNPF_FAST { s0 with stack := encodeScriptNum 12 :: bs1.extract 0 24 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := alt2, ip := 12 }
    (encodeScriptNum 12) v2FnBody_12 (bs1.extract 0 24 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) abS alt2 fnOut 22
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_12) decode_v2FnBody_12 ⟨hcfg, htbl, rfl, rfl, rfl, bs1.extract 0 24, encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, hp1Sz, rfl, rfl⟩
  have h13 := step1_push { s0 with stack := abS, altStack := alt2, ip := 13 } (.direct 1) (ByteArray.mk #[0x6b]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h14 := invoke_spec_fn cert_v2_fn107_EQ_STEP { s0 with stack := ByteArray.mk #[0x6b] :: abS, altStack := alt2, ip := 14 }
    (ByteArray.mk #[0x6b]) v2FnBody_107 abS
    (encodeScriptNum (EF3.eqFactor a b).c2 :: encodeScriptNum (EF3.eqFactor a b).c1 :: encodeScriptNum (EF3.eqFactor a b).c0 :: rest) alt2 fnOut 98
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_107) decode_v2FnBody_107 ⟨hcfg, htbl, rfl, rfl, rfl, a, b, rest, ha, hb, rfl, rfl⟩
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h8 h9) h10) h11) h12) h13) h14
  exact runsTo_trans hA hB

def v2FnOps_78 : Array Opcode :=
  #[.opSplit, .opNip, .opSmallInt 5, .opInvoke, .push .op0 ByteArray.empty, .opInvoke,
    .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opSmallInt 2, .opInvoke, .opEqualVerify]
theorem decode_v2FnBody_78 : decodeBytecode v2FnBody_78 = some v2FnOps_78 := decode_of_list_eq v2FnBody_78 v2FnOps_78 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_78 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x4e]) = some v2FnBody_78 := rfl

/-- **Certified `v2FnBody_78` (`FINAL_CHECK_BIND`, 16 B):** splits `bs` at `off`, canonically unpacks tail `c`,
    checks `encodeEF3_24 (a + b * c) = encodeEF3_24 claim` via `EQUALVERIFY`! -/
theorem cert_v2_fn78_FINAL_CHECK_BIND :
    FnSpec v2FnOps_78 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 147 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (off : Nat) (bs : ByteArray) (b a : EF3) (x0 x1 x2 x3 : ByteArray) (claim : EF3) (rest : List ByteArray),
        FitsNum (Int.ofNat off) ∧ off + 24 = bs.size ∧
        let c := decodeEF3_24 (bs.extract off bs.size)
        b.canonical ∧ a.canonical ∧ c.canonical ∧ claim.canonical ∧
        encodeEF3_24 (EF3.add a (EF3.mul b c)) = encodeEF3_24 claim ∧
        sin = encodeScriptNum (Int.ofNat off) :: bs ::
              encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 ::
              x0 :: x1 :: x2 :: x3 ::
              encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: rest ∧
        sout = x0 :: x1 :: x2 :: x3 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, off, bs, b, a, x0, x1, x2, x3, claim, rest, hfit, hsz, hb, ha, hc, hcl, heq, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let tail24 := bs.extract off bs.size
  have ht24Sz : tail24.size = 24 := by rw [ba_size_extract bs off bs.size (by omega)]; omega
  let c := decodeEF3_24 tail24
  let bc := EF3.mul b c; let sum := EF3.add a bc
  have hsum : sum.canonical := ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  let clS := x0 :: x1 :: x2 :: x3 :: encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: rest
  let aS := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: clS
  let bS := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: aS
  let s0 : VmState := { ops := v2FnOps_78, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat off) :: bs :: bS, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_split s0 off bs bS rfl hcfg hact (by dsimp [s0]; decide) rfl hfit rfl (by omega)
  have h1 := step1_nip { s0 with stack := tail24 :: bs.extract 0 off :: bS, ip := 1 } tail24 (bs.extract 0 off) bS rfl hact (by dsimp [s0]; decide) rfl rfl
  have h2 := step1_smallInt { s0 with stack := tail24 :: bS, ip := 2 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := invoke_spec_fn cert_v2_fn5_UNP_EF { s0 with stack := encodeScriptNum 5 :: tail24 :: bS, ip := 3 }
    (encodeScriptNum 5) v2FnBody_5 (tail24 :: bS) (encodeScriptNum c.c2 :: encodeScriptNum c.c1 :: encodeScriptNum c.c0 :: bS) altOut fnOut 24
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_5) decode_v2FnBody_5 ⟨hcfg, rfl, rfl, rfl, tail24, bS, ht24Sz, hc, rfl, rfl⟩
  have h4 := step1_push { s0 with stack := encodeScriptNum c.c2 :: encodeScriptNum c.c1 :: encodeScriptNum c.c0 :: bS, ip := 4 } .op0 ByteArray.empty rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h5 := invoke_spec_fn cert_v2_fn0_MULE { s0 with stack := ByteArray.empty :: encodeScriptNum c.c2 :: encodeScriptNum c.c1 :: encodeScriptNum c.c0 :: bS, ip := 5 }
    ByteArray.empty v2FnBody_0 (encodeScriptNum c.c2 :: encodeScriptNum c.c1 :: encodeScriptNum c.c0 :: bS)
    (encodeScriptNum bc.c2 :: encodeScriptNum bc.c1 :: encodeScriptNum bc.c0 :: aS) altOut fnOut 46
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_0) decode_v2FnBody_0 ⟨hcfg, htbl, rfl, rfl, rfl, b, c, aS, hb, hc, rfl, rfl⟩
  have h6 := step1_smallInt { s0 with stack := encodeScriptNum bc.c2 :: encodeScriptNum bc.c1 :: encodeScriptNum bc.c0 :: aS, ip := 6 } 1 rfl hact (by dsimp [s0]; decide) rfl
  have h7 := invoke_spec_fn cert_v2_fn1_ADDE { s0 with stack := encodeScriptNum 1 :: encodeScriptNum bc.c2 :: encodeScriptNum bc.c1 :: encodeScriptNum bc.c0 :: aS, ip := 7 }
    (encodeScriptNum 1) v2FnBody_1 (encodeScriptNum bc.c2 :: encodeScriptNum bc.c1 :: encodeScriptNum bc.c0 :: aS)
    (encodeScriptNum sum.c2 :: encodeScriptNum sum.c1 :: encodeScriptNum sum.c0 :: clS) altOut fnOut 16
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_1) decode_v2FnBody_1 ⟨hcfg, rfl, rfl, rfl, a, bc, clS, ha, v2_ef3_mul_canonical b c, rfl, rfl⟩
  have h8 := step1_smallInt { s0 with stack := encodeScriptNum sum.c2 :: encodeScriptNum sum.c1 :: encodeScriptNum sum.c0 :: clS, ip := 8 } 2 rfl hact (by dsimp [s0]; decide) rfl
  have h9 := invoke_spec_fn cert_v2_fn2_PK_EF { s0 with stack := encodeScriptNum 2 :: encodeScriptNum sum.c2 :: encodeScriptNum sum.c1 :: encodeScriptNum sum.c0 :: clS, ip := 9 }
    (encodeScriptNum 2) v2FnBody_2 (encodeScriptNum sum.c2 :: encodeScriptNum sum.c1 :: encodeScriptNum sum.c0 :: clS)
    (encodeEF3_24 sum :: clS) altOut fnOut 20
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_2) decode_v2FnBody_2 ⟨hcfg, rfl, rfl, rfl, sum, clS, hsum, rfl, rfl⟩
  have h10 := step1_push { s0 with stack := encodeEF3_24 sum :: clS, ip := 10 } (.direct 1) (ByteArray.mk #[0x1a]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h11 := invoke_spec_fn cert_v2_fn26_ROLL7_3
    { s0 with stack := ByteArray.mk #[0x1a] :: encodeEF3_24 sum :: clS, ip := 11 }
    (ByteArray.mk #[0x1a]) v2FnBody_26 (encodeEF3_24 sum :: clS)
    (encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: encodeEF3_24 sum :: x0 :: x1 :: x2 :: x3 :: rest) altOut fnOut 6
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_26) decode_v2FnBody_26
    ⟨hcfg, rfl, rfl, rfl, encodeEF3_24 sum, x0, x1, x2, x3, encodeScriptNum claim.c2, encodeScriptNum claim.c1, encodeScriptNum claim.c0, rest, rfl, rfl⟩
  have h12 := step1_smallInt { s0 with stack := encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: encodeEF3_24 sum :: x0 :: x1 :: x2 :: x3 :: rest, ip := 12 } 2 rfl hact (by dsimp [s0]; decide) rfl
  have h13 := invoke_spec_fn cert_v2_fn2_PK_EF
    { s0 with stack := encodeScriptNum 2 :: encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: encodeEF3_24 sum :: x0 :: x1 :: x2 :: x3 :: rest, ip := 13 }
    (encodeScriptNum 2) v2FnBody_2
    (encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: encodeEF3_24 sum :: x0 :: x1 :: x2 :: x3 :: rest)
    (encodeEF3_24 claim :: encodeEF3_24 sum :: x0 :: x1 :: x2 :: x3 :: rest) altOut fnOut 20
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_2) decode_v2FnBody_2
    ⟨hcfg, rfl, rfl, rfl, claim, encodeEF3_24 sum :: x0 :: x1 :: x2 :: x3 :: rest, hcl, rfl, rfl⟩
  have h14 := step1_equalVerify { s0 with stack := encodeEF3_24 claim :: encodeEF3_24 sum :: x0 :: x1 :: x2 :: x3 :: rest, ip := 14 }
    (encodeEF3_24 sum) (encodeEF3_24 claim) (x0 :: x1 :: x2 :: x3 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl heq
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h8 h9) h10) h11) h12) h13) h14
  exact runsTo_trans hA hB

def v2FnOps_29 : Array Opcode :=
  #[.opRoll, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opSmallInt 4, .opRoll, .opAdd,
    .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3]
theorem decode_v2FnBody_29 : decodeBytecode v2FnBody_29 = some v2FnOps_29 := decode_of_list_eq v2FnBody_29 v2FnOps_29 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_29 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x1d]) = some v2FnBody_29 := rfl

private theorem fitsNum_mulCol17Pk_colsk (a : EF3) (ha : a.canonical) (x0 x1 x2 : Nat) :
    FitsNum (mulCol17Pk (colsk a) ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩) := by
  have hpk : ∀ u : EF3, u.canonical → 0 ≤ pack17 u ∧ pack17 u < Int.ofNat (256 ^ 45) := fun u hu => by
    unfold pack17
    have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 34) := by decide
    have hlim : P + P * Int.ofNat (256 ^ 17) + P * Int.ofNat (256 ^ 34) < Int.ofNat (256 ^ 45) := by decide
    have h1 := hu.1.1; have h2 := hu.2.1.1; have h3 := hu.2.2.1
    have m1 : 0 ≤ u.c1 * Int.ofNat (256 ^ 17) := Int.mul_nonneg h2 (by decide)
    have m2 : 0 ≤ u.c2 * Int.ofNat (256 ^ 34) := Int.mul_nonneg h3 (by decide)
    have u1 : u.c1 * Int.ofNat (256 ^ 17) < P * Int.ofNat (256 ^ 17) := Int.mul_lt_mul_of_pos_right hu.2.1.2 (by decide)
    have u2 : u.c2 * Int.ofNat (256 ^ 34) < P * Int.ofNat (256 ^ 34) := Int.mul_lt_mul_of_pos_right hu.2.2.2 (by decide)
    have h0 := hu.1.2
    rw [hB1, hB2]; exact ⟨by omega, by omega⟩
  have hw2 : FpCanon ((7 * a.c2) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw1 : FpCanon ((7 * a.c1) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hR0 := hpk a ha
  have hR1 := hpk ⟨(7 * a.c2) % P, a.c0, a.c1⟩ ⟨hw2, ha.1, ha.2.1⟩
  have hR2 := hpk ⟨(7 * a.c1) % P, (7 * a.c2) % P, a.c0⟩ ⟨hw1, hw2, ha.1⟩
  have h0 : 0 ≤ Int.ofNat x0 % P := Int.emod_nonneg _ pGoldilocks_ne_zero
  have h1 : 0 ≤ Int.ofNat x1 % P := Int.emod_nonneg _ pGoldilocks_ne_zero
  have h2 : 0 ≤ Int.ofNat x2 % P := Int.emod_nonneg _ pGoldilocks_ne_zero
  have u0 : Int.ofNat x0 % P < P := Int.emod_lt_of_pos _ pGoldilocks_pos
  have u1 : Int.ofNat x1 % P < P := Int.emod_lt_of_pos _ pGoldilocks_pos
  have u2 : Int.ofNat x2 % P < P := Int.emod_lt_of_pos _ pGoldilocks_pos
  refine fitsNum_of_nonneg_lt (bound := 3 * P * Int.ofNat (256 ^ 45)) ?_ ?_ (by decide)
  · unfold mulCol17Pk colsk; dsimp only [pack17] at hR0 hR1 hR2 ⊢
    have := Int.mul_nonneg h0 hR0.1; have := Int.mul_nonneg h1 hR1.1; have := Int.mul_nonneg h2 hR2.1; omega
  · unfold mulCol17Pk colsk; dsimp only [pack17] at hR0 hR1 hR2 ⊢
    have m0 : (Int.ofNat x0 % P) * (a.c0 + a.c1 * B136 + a.c2 * B272) < P * Int.ofNat (256 ^ 45) :=
      Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt u0) hR0.1) (Int.mul_lt_mul_of_pos_left hR0.2 pGoldilocks_pos)
    have m1 : (Int.ofNat x1 % P) * ((7 * a.c2) % P + a.c0 * B136 + a.c1 * B272) < P * Int.ofNat (256 ^ 45) :=
      Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt u1) hR1.1) (Int.mul_lt_mul_of_pos_left hR1.2 pGoldilocks_pos)
    have m2 : (Int.ofNat x2 % P) * ((7 * a.c1) % P + (7 * a.c2) % P * B136 + a.c0 * B272) < P * Int.ofNat (256 ^ 45) :=
      Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt u2) hR2.1) (Int.mul_lt_mul_of_pos_left hR2.2 pGoldilocks_pos)
    have hmul3 : 3 * P * Int.ofNat (256 ^ 45) = P * Int.ofNat (256 ^ 45) + P * Int.ofNat (256 ^ 45) + P * Int.ofNat (256 ^ 45) := by
      have : (3 * P : Int) = P + P + P := by omega
      rw [this, Int.add_mul, Int.add_mul]
    omega

/-- **Certified `v2FnBody_29` (`COL17_ACCUM_DUP3`, 14 B):** rolls element at depth `k`, multiplies by
    precomputed column triple `colsk a` via `19` (`MUL_COL17_PK`), adds into `acc` (below saved
    `(r2, r1, r0)`), duplicates `(r2, r1, r0)` to top, and pushes `3`. -/
theorem cert_v2_fn29_COL17_ACCUM_DUP3 :
    FnSpec v2FnOps_29 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 40 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (a : EF3) (x0 x1 x2 : Nat) (acc : Int) (rem : List ByteArray),
        FitsNum (Int.ofNat k) ∧ a.canonical ∧
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        FitsNum acc ∧
        let b := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
        let prod := mulCol17Pk (colsk a) ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
        FitsNum (prod + acc) ∧
        ∃ (r0 r1 r2 : ByteArray) (tail : List ByteArray),
          removeAt k (encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: rem) =
            some (encodeScriptNum b, encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: r2 :: r1 :: r0 :: encodeScriptNum acc :: tail) ∧
          sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: rem ∧
          sout = encodeScriptNum 3 :: r2 :: r1 :: r0 :: encodeScriptNum (prod + acc) :: r2 :: r1 :: r0 :: tail) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, k, a, x0, x1, x2, acc, rem, hfk, ha, hx0, hx1, hx2, hfacc, hfa, r0, r1, r2, tail, hroll, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let R0 := (colsk a).1; let R1 := (colsk a).2.1; let R2 := (colsk a).2.2
  let b := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
  let prod := mulCol17Pk (colsk a) ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
  have hfprod : FitsNum prod := fitsNum_mulCol17Pk_colsk a ha x0 x1 x2
  let tail4 := r2 :: r1 :: r0 :: encodeScriptNum acc :: tail
  let tail3 := r2 :: r1 :: r0 :: tail
  let s0 : VmState := { ops := v2FnOps_29, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat k) :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rem, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hf4 := fitsNum_small 4 (by decide); have hf3 := fitsNum_small 3 (by decide)
  have h0 := step1_roll s0 k (encodeScriptNum b) _ _ rfl hcfg hact (by dsimp [s0]; decide) rfl hfk rfl hroll
  have h1 := step1_push { s0 with stack := encodeScriptNum b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: tail4, ip := 1 } (.direct 1) (ByteArray.mk #[0x13]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h2 := invoke_spec_fn cert_v2_fn19_MUL_COL17_PK
    { s0 with stack := ByteArray.mk #[0x13] :: encodeScriptNum b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: tail4, ip := 2 }
    (ByteArray.mk #[0x13]) v2FnBody_19 (encodeScriptNum b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: tail4)
    (encodeScriptNum prod :: tail4) altOut fnOut 27
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_19) decode_v2FnBody_19
    ⟨hcfg, rfl, rfl, rfl, a, x0, x1, x2, tail4, ha, hx0, hx1, hx2, rfl, rfl⟩
  have h3 := step1_smallInt { s0 with stack := encodeScriptNum prod :: tail4, ip := 3 } 4 rfl hact (by dsimp [s0]; decide) rfl
  have h4 := step1_roll { s0 with stack := encodeScriptNum 4 :: encodeScriptNum prod :: tail4, ip := 4 }
    4 (encodeScriptNum acc) (encodeScriptNum prod :: tail4) (encodeScriptNum prod :: tail3) rfl hcfg hact (by dsimp [s0]; decide) rfl hf4 rfl rfl
  have h5 := step1_add { s0 with stack := encodeScriptNum acc :: encodeScriptNum prod :: tail3, ip := 5 }
    prod acc tail3 rfl hcfg hact (by dsimp [s0]; decide) rfl hfprod hfacc hfa rfl
  have h6 := step1_smallInt { s0 with stack := encodeScriptNum (prod + acc) :: tail3, ip := 6 } 3 rfl hact (by dsimp [s0]; decide) rfl
  have h7 := step1_pick { s0 with stack := encodeScriptNum 3 :: encodeScriptNum (prod + acc) :: tail3, ip := 7 }
    3 r0 (encodeScriptNum (prod + acc) :: tail3) rfl hcfg hact (by dsimp [s0]; decide) rfl hf3 rfl rfl
  have h8 := step1_smallInt { s0 with stack := r0 :: encodeScriptNum (prod + acc) :: tail3, ip := 8 } 3 rfl hact (by dsimp [s0]; decide) rfl
  have h9 := step1_pick { s0 with stack := encodeScriptNum 3 :: r0 :: encodeScriptNum (prod + acc) :: tail3, ip := 9 }
    3 r1 (r0 :: encodeScriptNum (prod + acc) :: tail3) rfl hcfg hact (by dsimp [s0]; decide) rfl hf3 rfl rfl
  have h10 := step1_smallInt { s0 with stack := r1 :: r0 :: encodeScriptNum (prod + acc) :: tail3, ip := 10 } 3 rfl hact (by dsimp [s0]; decide) rfl
  have h11 := step1_pick { s0 with stack := encodeScriptNum 3 :: r1 :: r0 :: encodeScriptNum (prod + acc) :: tail3, ip := 11 }
    3 r2 (r1 :: r0 :: encodeScriptNum (prod + acc) :: tail3) rfl hcfg hact (by dsimp [s0]; decide) rfl hf3 rfl rfl
  have h12 := step1_smallInt { s0 with stack := r2 :: r1 :: r0 :: encodeScriptNum (prod + acc) :: tail3, ip := 12 } 3 rfl hact (by dsimp [s0]; decide) rfl
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h7 h8) h9) h10) h11) h12
  exact runsTo_trans hA hB

def v2FnOps_71 : Array Opcode :=
  #[.opRoll, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opSmallInt 4, .opRoll, .opAdd,
    .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opFromAltStack, .opAdd,
    .opFromAltStack, .opSize, .opNot]
theorem decode_v2FnBody_71 : decodeBytecode v2FnBody_71 = some v2FnOps_71 := decode_of_list_eq v2FnBody_71 v2FnOps_71 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_71 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x47]) = some v2FnBody_71 := rfl

/-- **Certified `v2FnBody_71` (`COL17_ACCUM_2X_ALT`, 15 B):** two chained `MUL_COL17_PK` steps with
    altstack accumulation and loop-sentinel emptiness test (`FROMALT SIZE NOT`). -/
theorem cert_v2_fn71_COL17_ACCUM_2X_ALT :
    FnSpec v2FnOps_71 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 67 ∧ fnOut = fn ∧
      ∃ (k : Nat) (a c : EF3) (x0 x1 x2 y0 y1 y2 : Nat) (acc altAcc : Int)
        (altRem : ByteArray) (rem tail altTail : List ByteArray),
        FitsNum (Int.ofNat k) ∧ a.canonical ∧ c.canonical ∧
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        y0 < 128 * 256 ^ 16 ∧ y1 < 128 * 256 ^ 16 ∧ y2 < 128 * 256 ^ 16 ∧
        FitsNum acc ∧ FitsNum altAcc ∧ altRem.size ≤ 10000 ∧
        let b := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
        let prod1 := mulCol17Pk (colsk a) ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
        let mid := Int.ofNat (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2))
        prod1 + acc = mid ∧ FitsNum mid ∧
        let prod2 := mulCol17Pk (colsk c) ⟨Int.ofNat y0 % P, Int.ofNat y1 % P, Int.ofNat y2 % P⟩
        FitsNum (prod2 + altAcc) ∧
        removeAt k (encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: rem) =
          some (encodeScriptNum b, encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 ::
                encodeScriptNum (colsk c).2.2 :: encodeScriptNum (colsk c).2.1 :: encodeScriptNum (colsk c).1 :: encodeScriptNum acc :: tail) ∧
        sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: rem ∧
        alt = encodeScriptNum altAcc :: altRem :: altTail ∧
        sout = encodeBool (altRem.size == 0) :: altRem :: encodeScriptNum (prod2 + altAcc) :: tail ∧
        altOut = altTail) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, hfn, k, a, c, x0, x1, x2, y0, y1, y2, acc, altAcc, altRem, rem, tail, altTail,
     hfk, ha, hc, hx0, hx1, hx2, hy0, hy1, hy2,
     hfacc, hfaltAcc, hremSz, hmidEq, hfmid, hfp2a, hroll, hsin, haltIn, hsout, haltOut⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst haltIn; subst hsout; subst haltOut
  let R0 := (colsk a).1; let R1 := (colsk a).2.1; let R2 := (colsk a).2.2
  let S0 := (colsk c).1; let S1 := (colsk c).2.1; let S2 := (colsk c).2.2
  let b := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
  let prod1 := mulCol17Pk (colsk a) ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
  let mid := Int.ofNat (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2))
  let prod2 := mulCol17Pk (colsk c) ⟨Int.ofNat y0 % P, Int.ofNat y1 % P, Int.ofNat y2 % P⟩
  have hfp1 : FitsNum prod1 := fitsNum_mulCol17Pk_colsk a ha x0 x1 x2
  have hfp2 : FitsNum prod2 := fitsNum_mulCol17Pk_colsk c hc y0 y1 y2
  have hlk19 := v2FnLookup_of_hasTable htbl v2FnLookup_19
  let sTail := encodeScriptNum S2 :: encodeScriptNum S1 :: encodeScriptNum S0 :: tail
  let sTailA := encodeScriptNum S2 :: encodeScriptNum S1 :: encodeScriptNum S0 :: encodeScriptNum acc :: tail
  let s0 : VmState := { ops := v2FnOps_71, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat k) :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rem, altStack := encodeScriptNum altAcc :: altRem :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_roll s0 k (encodeScriptNum b) _ _ rfl hcfg hact (by dsimp [s0]; decide) rfl hfk rfl hroll
  have h1 := step1_push { s0 with stack := encodeScriptNum b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: sTailA, ip := 1 } (.direct 1) (ByteArray.mk #[0x13]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h2 := invoke_spec_fn cert_v2_fn19_MUL_COL17_PK
    { s0 with stack := ByteArray.mk #[0x13] :: encodeScriptNum b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: sTailA, ip := 2 }
    (ByteArray.mk #[0x13]) v2FnBody_19 (encodeScriptNum b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: sTailA)
    (encodeScriptNum prod1 :: sTailA) (encodeScriptNum altAcc :: altRem :: altOut) fnOut 27
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk19 decode_v2FnBody_19
    ⟨hcfg, rfl, rfl, rfl, a, x0, x1, x2, sTailA, ha, hx0, hx1, hx2, rfl, rfl⟩
  have h3 := step1_smallInt { s0 with stack := encodeScriptNum prod1 :: sTailA, ip := 3 } 4 rfl hact (by dsimp [s0]; decide) rfl
  have h4 := step1_roll { s0 with stack := encodeScriptNum 4 :: encodeScriptNum prod1 :: sTailA, ip := 4 }
    4 (encodeScriptNum acc) (encodeScriptNum prod1 :: sTailA) (encodeScriptNum prod1 :: sTail) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h5 := step1_add { s0 with stack := encodeScriptNum acc :: encodeScriptNum prod1 :: sTail, ip := 5 }
    prod1 acc sTail rfl hcfg hact (by dsimp [s0]; decide) rfl hfp1 hfacc (by rw [hmidEq]; exact hfmid) rfl
  rw [hmidEq] at h5
  have h6 := step1_push { s0 with stack := encodeScriptNum mid :: sTail, ip := 6 } (.direct 1) (ByteArray.mk #[0x13]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h7 := invoke_spec_fn cert_v2_fn19_MUL_COL17_PK
    { s0 with stack := ByteArray.mk #[0x13] :: encodeScriptNum mid :: sTail, ip := 7 }
    (ByteArray.mk #[0x13]) v2FnBody_19 (encodeScriptNum mid :: sTail)
    (encodeScriptNum prod2 :: tail) (encodeScriptNum altAcc :: altRem :: altOut) fnOut 27
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk19 decode_v2FnBody_19
    ⟨hcfg, rfl, rfl, rfl, c, y0, y1, y2, tail, hc, hy0, hy1, hy2, rfl, rfl⟩
  have h8 := step1_fromAltStack { s0 with stack := encodeScriptNum prod2 :: tail, ip := 8 } (encodeScriptNum altAcc) (altRem :: altOut) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h9 := step1_add { s0 with stack := encodeScriptNum altAcc :: encodeScriptNum prod2 :: tail, altStack := altRem :: altOut, ip := 9 }
    prod2 altAcc tail rfl hcfg hact (by dsimp [s0]; decide) rfl hfp2 hfaltAcc hfp2a rfl
  have h10 := step1_fromAltStack { s0 with stack := encodeScriptNum (prod2 + altAcc) :: tail, altStack := altRem :: altOut, ip := 10 } altRem altOut rfl hact (by dsimp [s0]; decide) rfl rfl
  have h11 := step1_size { s0 with stack := altRem :: encodeScriptNum (prod2 + altAcc) :: tail, altStack := altOut, ip := 11 } altRem (encodeScriptNum (prod2 + altAcc) :: tail) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h12 := step1_not { s0 with stack := encodeScriptNum (Int.ofNat altRem.size) :: altRem :: encodeScriptNum (prod2 + altAcc) :: tail, altStack := altOut, ip := 12 }
    (Int.ofNat altRem.size) (altRem :: encodeScriptNum (prod2 + altAcc) :: tail) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small altRem.size (by omega)) rfl
  have hbool : encodeScriptNum (if (Int.ofNat altRem.size == 0) = true then 1 else 0) = encodeBool (altRem.size == 0) := by
    cases altRem.size with
    | zero =>
      change encodeScriptNum 1 = ByteArray.mk #[1]
      exact encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)
    | succ n =>
      have hne : (Int.ofNat (n + 1) == 0) = false := by
        simp [BEq.beq]; omega
      have hne2 : (n + 1 == 0) = false := by
        simp [BEq.beq]
      rw [hne, hne2]
      change encodeScriptNum 0 = ByteArray.empty
      rfl
  rw [hbool] at h12
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h7 h8) h9) h10) h11) h12
  exact runsTo_trans hA hB

def v2FnOps_80 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x2c]), .opInvoke, .opToAltStack, .opSwap, .opToAltStack,
    .opSmallInt 12, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 6]
theorem decode_v2FnBody_80 : decodeBytecode v2FnBody_80 = some v2FnOps_80 := decode_of_list_eq v2FnBody_80 v2FnOps_80 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_80 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x50]) = some v2FnBody_80 := rfl

/-- **Certified `v2FnBody_80` (`POP24_UNP_COLSK_DUP3`, 15 B):** pops 24B tail, saves prefix & `x` to alt,
    unpacks tail via `12`, computes `colsk` via `23`, duplicates via `18`, and pushes `6`. -/
theorem cert_v2_fn80_POP24_UNP_COLSK_DUP3 :
    FnSpec v2FnOps_80 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 110 ∧ fnOut = fn ∧
      ∃ (bs x : ByteArray) (rest : List ByteArray),
        24 ≤ bs.size ∧ bs.size ≤ 10000 ∧
        let a := decodeEF3_24 (bs.extract (bs.size - 24) bs.size)
        a.canonical ∧
        let R := colsk a
        sin = bs :: x :: rest ∧
        sout = encodeScriptNum 6 ::
               encodeScriptNum R.2.2 :: encodeScriptNum R.2.1 :: encodeScriptNum R.1 ::
               encodeScriptNum R.2.2 :: encodeScriptNum R.2.1 :: encodeScriptNum R.1 :: rest ∧
        altOut = x :: bs.extract 0 (bs.size - 24) :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, hfn, bs, x, rest, hge24, hle10k, ha, hsin, hsout, halt⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst hsout; subst halt
  let pre := bs.extract 0 (bs.size - 24); let t24 := bs.extract (bs.size - 24) bs.size
  have ht24Sz : t24.size = 24 := by rw [ba_size_extract bs (bs.size - 24) bs.size (by omega)]; omega
  let a := decodeEF3_24 t24; let R := colsk a
  let alt1 := pre :: alt; let alt2 := x :: alt1
  let rS := encodeScriptNum R.2.2 :: encodeScriptNum R.2.1 :: encodeScriptNum R.1 :: rest
  let s0 : VmState := { ops := v2FnOps_80, ip := 0, codeSep := cs, stack := bs :: x :: rest, altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push s0 (.direct 1) (ByteArray.mk #[0x2c]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h1 := invoke_spec_fn cert_v2_fn44_POP_TAIL_24 { s0 with stack := ByteArray.mk #[0x2c] :: bs :: x :: rest, ip := 1 }
    (ByteArray.mk #[0x2c]) v2FnBody_44 (bs :: x :: rest) (pre :: t24 :: x :: rest) alt fnOut 5
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_44) decode_v2FnBody_44 ⟨hcfg, rfl, rfl, rfl, bs, x :: rest, hge24, hle10k, rfl, rfl⟩
  have h2 := step1_toAltStack { s0 with stack := pre :: t24 :: x :: rest, ip := 2 } pre (t24 :: x :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h3 := step1_swap { s0 with stack := t24 :: x :: rest, altStack := alt1, ip := 3 } t24 x rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h4 := step1_toAltStack { s0 with stack := x :: t24 :: rest, altStack := alt1, ip := 4 } x (t24 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h5 := step1_smallInt { s0 with stack := t24 :: rest, altStack := alt2, ip := 5 } 12 rfl hact (by dsimp [s0]; decide) rfl
  have h6 := invoke_spec_fn cert_v2_fn12_UNPF_FAST { s0 with stack := encodeScriptNum 12 :: t24 :: rest, altStack := alt2, ip := 6 }
    (encodeScriptNum 12) v2FnBody_12 (t24 :: rest) (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) alt2 fnOut 22
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_12) decode_v2FnBody_12 ⟨hcfg, htbl, rfl, rfl, rfl, t24, rest, ht24Sz, rfl, rfl⟩
  have h7 := step1_push { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := alt2, ip := 7 } (.direct 1) (ByteArray.mk #[0x17]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h8 := invoke_spec_fn cert_v2_fn23_COLSK { s0 with stack := ByteArray.mk #[0x17] :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := alt2, ip := 8 }
    (ByteArray.mk #[0x17]) v2FnBody_23 (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rS alt2 fnOut 65
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_23) decode_v2FnBody_23 ⟨hcfg, htbl, rfl, rfl, rfl, a, rest, ha, rfl, rfl⟩
  have h9 := step1_push { s0 with stack := rS, altStack := alt2, ip := 9 } (.direct 1) (ByteArray.mk #[0x12]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h10 := invoke_spec_fn cert_v2_fn18_DUP3_TOP { s0 with stack := ByteArray.mk #[0x12] :: rS, altStack := alt2, ip := 10 }
    (ByteArray.mk #[0x12]) v2FnBody_18 rS (encodeScriptNum R.2.2 :: encodeScriptNum R.2.1 :: encodeScriptNum R.1 :: rS) alt2 fnOut 6
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_18) decode_v2FnBody_18
    ⟨hcfg, rfl, rfl, rfl, encodeScriptNum R.2.2, encodeScriptNum R.2.1, encodeScriptNum R.1, rest, rfl, rfl⟩
  have h11 := step1_smallInt { s0 with stack := encodeScriptNum R.2.2 :: encodeScriptNum R.2.1 :: encodeScriptNum R.1 :: rS, altStack := alt2, ip := 11 } 6 rfl hact (by dsimp [s0]; decide) rfl
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h6 h7) h8) h9) h10) h11
  exact runsTo_trans hA hB

def v2FnOps_87 : Array Opcode :=
  #[.opAdd, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick,
    .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick,
    .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick,
    .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke,
    .opAdd, .opToAltStack, .opDrop, .opFromAltStack, .opFromAltStack, .opFromAltStack,
    .opRot, .opToAltStack, .opSwap, .opToAltStack]
theorem decode_v2FnBody_87 : decodeBytecode v2FnBody_87 = some v2FnOps_87 := decode_of_list_eq v2FnBody_87 v2FnOps_87 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_87 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x57]) = some v2FnBody_87 := rfl

/-- **Certified `v2FnBody_87` (`ADD_PICK30_COL17_ALT`, 25 B):** adds top pair `s = u + v`,
    picks column triple at depth 30, rolls `b` from depth 4, multiplies via `19` (`MUL_COL17_PK`),
    adds into `s`, and shuffles altstack. -/
theorem cert_v2_fn87_ADD_PICK30_COL17_ALT :
    FnSpec v2FnOps_87 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 48 ∧ fnOut = fn ∧
      ∃ (u v : Int) (a : EF3) (x0 x1 x2 : Nat) (d a1 a2 : ByteArray) (rest altTail : List ByteArray),
        FitsNum u ∧ FitsNum v ∧ FitsNum (u + v) ∧ a.canonical ∧
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        let b := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
        let prod := mulCol17Pk (colsk a) ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
        FitsNum (u + v + prod) ∧
        let st1 := encodeScriptNum (u + v) :: encodeScriptNum b :: d :: rest
        st1[30]? = some (encodeScriptNum (colsk a).1) ∧
        (encodeScriptNum (colsk a).1 :: st1)[30]? = some (encodeScriptNum (colsk a).2.1) ∧
        (encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: st1)[30]? = some (encodeScriptNum (colsk a).2.2) ∧
        sin = encodeScriptNum v :: encodeScriptNum u :: encodeScriptNum b :: d :: rest ∧
        alt = a1 :: a2 :: altTail ∧
        sout = a2 :: rest ∧
        altOut = a1 :: encodeScriptNum (u + v + prod) :: altTail) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, hfn, u, v, a, x0, x1, x2, d, a1, a2, rest, altTail,
     hfu, hfv, hfuv, ha, hx0, hx1, hx2, hfacp,
     hp0, hp1, hp2, hsin, haltIn, hsout, haltOut⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst haltIn; subst hsout; subst haltOut
  let R0 := (colsk a).1; let R1 := (colsk a).2.1; let R2 := (colsk a).2.2
  let b := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
  let prod := mulCol17Pk (colsk a) ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
  have hfp : FitsNum prod := fitsNum_mulCol17Pk_colsk a ha x0 x1 x2
  have h30 : encodeScriptNum (Int.ofNat 30) = ByteArray.mk #[0x1e] := encodeScriptNum_of_pos_bytes 30 [0x1e] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hf30 := fitsNum_small 30 (by decide)
  let st1 := encodeScriptNum (u + v) :: encodeScriptNum b :: d :: rest
  let s0 : VmState := { ops := v2FnOps_87, ip := 0, codeSep := cs, stack := encodeScriptNum v :: encodeScriptNum u :: encodeScriptNum b :: d :: rest, altStack := a1 :: a2 :: altTail, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_add s0 u v (encodeScriptNum b :: d :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hfu hfv hfuv rfl
  have h1 := step1_push { s0 with stack := st1, ip := 1 } (.direct 1) (ByteArray.mk #[0x1e]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide); rw [← h30] at h1
  have h2 := step1_pick { s0 with stack := encodeScriptNum (Int.ofNat 30) :: st1, ip := 2 } 30 (encodeScriptNum R0) st1 rfl hcfg hact (by dsimp [s0]; decide) rfl hf30 rfl hp0
  have h3 := step1_push { s0 with stack := encodeScriptNum R0 :: st1, ip := 3 } (.direct 1) (ByteArray.mk #[0x1e]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide); rw [← h30] at h3
  have h4 := step1_pick { s0 with stack := encodeScriptNum (Int.ofNat 30) :: encodeScriptNum R0 :: st1, ip := 4 } 30 (encodeScriptNum R1) (encodeScriptNum R0 :: st1) rfl hcfg hact (by dsimp [s0]; decide) rfl hf30 rfl hp1
  have h5 := step1_push { s0 with stack := encodeScriptNum R1 :: encodeScriptNum R0 :: st1, ip := 5 } (.direct 1) (ByteArray.mk #[0x1e]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide); rw [← h30] at h5
  have h6 := step1_pick { s0 with stack := encodeScriptNum (Int.ofNat 30) :: encodeScriptNum R1 :: encodeScriptNum R0 :: st1, ip := 6 } 30 (encodeScriptNum R2) (encodeScriptNum R1 :: encodeScriptNum R0 :: st1) rfl hcfg hact (by dsimp [s0]; decide) rfl hf30 rfl hp2
  have h7 := step1_smallInt { s0 with stack := encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: st1, ip := 7 } 4 rfl hact (by dsimp [s0]; decide) rfl
  have h8 := step1_roll { s0 with stack := encodeScriptNum 4 :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: st1, ip := 8 }
    4 (encodeScriptNum b) (encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: st1)
    (encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: encodeScriptNum (u + v) :: d :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h9 := step1_push { s0 with stack := encodeScriptNum b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: encodeScriptNum (u + v) :: d :: rest, ip := 9 } (.direct 1) (ByteArray.mk #[0x13]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h10 := invoke_spec_fn cert_v2_fn19_MUL_COL17_PK
    { s0 with stack := ByteArray.mk #[0x13] :: encodeScriptNum b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: encodeScriptNum (u + v) :: d :: rest, ip := 10 }
    (ByteArray.mk #[0x13]) v2FnBody_19 (encodeScriptNum b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: encodeScriptNum (u + v) :: d :: rest)
    (encodeScriptNum prod :: encodeScriptNum (u + v) :: d :: rest) (a1 :: a2 :: altTail) fnOut 27
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_19) decode_v2FnBody_19
    ⟨hcfg, rfl, rfl, rfl, a, x0, x1, x2, encodeScriptNum (u + v) :: d :: rest, ha, hx0, hx1, hx2, rfl, rfl⟩
  have h11 := step1_add { s0 with stack := encodeScriptNum prod :: encodeScriptNum (u + v) :: d :: rest, ip := 11 } (u + v) prod (d :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hfuv hfp hfacp rfl
  have h12 := step1_toAltStack { s0 with stack := encodeScriptNum (u + v + prod) :: d :: rest, ip := 12 } (encodeScriptNum (u + v + prod)) (d :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  let alt1 := encodeScriptNum (u + v + prod) :: a1 :: a2 :: altTail
  have h13 := step1_drop { s0 with stack := d :: rest, altStack := alt1, ip := 13 } d rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h14 := step1_fromAltStack { s0 with stack := rest, altStack := alt1, ip := 14 } (encodeScriptNum (u + v + prod)) (a1 :: a2 :: altTail) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h15 := step1_fromAltStack { s0 with stack := encodeScriptNum (u + v + prod) :: rest, altStack := a1 :: a2 :: altTail, ip := 15 } a1 (a2 :: altTail) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h16 := step1_fromAltStack { s0 with stack := a1 :: encodeScriptNum (u + v + prod) :: rest, altStack := a2 :: altTail, ip := 16 } a2 altTail rfl hact (by dsimp [s0]; decide) rfl rfl
  have h17 := step1_rot { s0 with stack := a2 :: a1 :: encodeScriptNum (u + v + prod) :: rest, altStack := altTail, ip := 17 } a2 a1 (encodeScriptNum (u + v + prod)) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h18 := step1_toAltStack { s0 with stack := encodeScriptNum (u + v + prod) :: a2 :: a1 :: rest, altStack := altTail, ip := 18 } (encodeScriptNum (u + v + prod)) (a2 :: a1 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h19 := step1_swap { s0 with stack := a2 :: a1 :: rest, altStack := encodeScriptNum (u + v + prod) :: altTail, ip := 19 } a2 a1 rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h20 := step1_toAltStack { s0 with stack := a1 :: a2 :: rest, altStack := encodeScriptNum (u + v + prod) :: altTail, ip := 20 } a1 (a2 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h11 h12) h13) h14) h15) h16) h17) h18) h19) h20
  exact runsTo_trans hA hB

/-! ## Section 3: Poseidon2 MDS (`57, 93, 46, 67`) & Linear Layers (`56, 52`) -/

def v2FnOps_57 : Array Opcode := #[.opAdd, .opToAltStack, .opSmallInt 3, .opPick, .opDup, .opAdd, .opFromAltStack, .opAdd]
theorem decode_v2FnBody_57 : decodeBytecode v2FnBody_57 = some v2FnOps_57 := decode_of_list_eq v2FnBody_57 v2FnOps_57 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_57 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x39]) = some v2FnBody_57 := rfl

/-- **Certified `v2FnBody_57` (`M4_LIN_PAIR`, 8 B):** computes `2*w + (b + a)` reading `w` at depth 3 below `(b, a)`. -/
theorem cert_v2_fn57_M4_LIN_PAIR :
    FnSpec v2FnOps_57 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 8 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b w : Int) (x0 x1 x2 : ByteArray) (rest : List ByteArray),
        FitsNum a ∧ FitsNum b ∧ FitsNum w ∧ FitsNum (b + a) ∧ FitsNum (w + w) ∧ FitsNum (w + w + (b + a)) ∧
        sin = encodeScriptNum a :: encodeScriptNum b :: x0 :: x1 :: x2 :: encodeScriptNum w :: rest ∧
        sout = encodeScriptNum (w + w + (b + a)) :: x0 :: x1 :: x2 :: encodeScriptNum w :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, a, b, w, x0, x1, x2, rest, hfa, hfb, hfw, hfba, hf2w, hftot, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let tail := x0 :: x1 :: x2 :: encodeScriptNum w :: rest
  let s0 : VmState := { ops := v2FnOps_57, ip := 0, codeSep := cs, stack := encodeScriptNum a :: encodeScriptNum b :: tail, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_add s0 b a tail rfl hcfg hact (by dsimp [s0]; decide) rfl hfb hfa hfba rfl
  have h1 := step1_toAltStack { s0 with stack := encodeScriptNum (b + a) :: tail, ip := 1 } (encodeScriptNum (b + a)) tail rfl hact (by dsimp [s0]; decide) rfl rfl
  let alt1 := encodeScriptNum (b + a) :: altOut
  have h2 := step1_smallInt { s0 with stack := tail, altStack := alt1, ip := 2 } 3 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := step1_pick { s0 with stack := encodeScriptNum 3 :: tail, altStack := alt1, ip := 3 } 3 (encodeScriptNum w) tail rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h4 := step1_dup { s0 with stack := encodeScriptNum w :: tail, altStack := alt1, ip := 4 } (encodeScriptNum w) tail rfl hact (by dsimp [s0]; decide) rfl rfl
  have h5 := step1_add { s0 with stack := encodeScriptNum w :: encodeScriptNum w :: tail, altStack := alt1, ip := 5 } w w tail rfl hcfg hact (by dsimp [s0]; decide) rfl hfw hfw hf2w rfl
  have h6 := step1_fromAltStack { s0 with stack := encodeScriptNum (w + w) :: tail, altStack := alt1, ip := 6 } (encodeScriptNum (b + a)) altOut rfl hact (by dsimp [s0]; decide) rfl rfl
  have h7 := step1_add { s0 with stack := encodeScriptNum (b + a) :: encodeScriptNum (w + w) :: tail, ip := 7 } (w + w) (b + a) tail rfl hcfg hact (by dsimp [s0]; decide) rfl hf2w hfba hftot rfl
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7

def v2FnOps_93 : Array Opcode :=
  #[.opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opAdd, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opAdd, .opAdd,
    .opDup, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke,
    .opOver, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke,
    .opSmallInt 2, .opPick, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke,
    .opSmallInt 3, .opRoll, .opSmallInt 4, .opRoll, .opAdd, .opToAltStack,
    .opSmallInt 3, .opRoll, .opDup, .opAdd, .opFromAltStack, .opAdd]

theorem decode_v2FnBody_93 : decodeBytecode v2FnBody_93 = some v2FnOps_93 :=
  decode_of_list_eq v2FnBody_93 v2FnOps_93 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_93 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x5d]) = some v2FnBody_93 := rfl

/-- **Certified `v2FnBody_93` (`M4_PK`, 42 B):** exact Poseidon2 4×4 circulant MDS `m4Packed`
    composing 3 calls to `v2FnBody_57` (`M4_LIN_PAIR`)! -/
theorem cert_v2_fn93_M4_PK :
    FnSpec v2FnOps_93 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 63 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x0 x1 x2 x3 : Int) (rest : List ByteArray),
        PackedLaneBound (Int.ofNat (256 ^ 85)) x0 ∧ PackedLaneBound (Int.ofNat (256 ^ 85)) x1 ∧
        PackedLaneBound (Int.ofNat (256 ^ 85)) x2 ∧ PackedLaneBound (Int.ofNat (256 ^ 85)) x3 ∧
        let (y0, y1, y2, y3) := m4Packed x0 x1 x2 x3
        sin = encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: rest ∧
        sout = encodeScriptNum y3 :: encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, x0, x1, x2, x3, rest, hx0, hx1, hx2, hx3, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let B : Int := Int.ofNat (256 ^ 85)
  have hBpos : 0 < B := by decide
  have hfit : ∀ z : Int, 0 ≤ z → z < 16 * B → FitsNum z := fun z hz1 hz2 => fitsNum_of_nonneg_lt (bound := 16 * B) hz1 hz2 (by decide)
  have hf0 : FitsNum x0 := hfit x0 hx0.1 (by have := hx0.2; omega)
  have hf1 : FitsNum x1 := hfit x1 hx1.1 (by have := hx1.2; omega)
  have hf2 : FitsNum x2 := hfit x2 hx2.1 (by have := hx2.2; omega)
  have hf3 : FitsNum x3 := hfit x3 hx3.1 (by have := hx3.2; omega)
  let s01 := x0 + x1; let s23 := x2 + x3; let S := s01 + s23
  let y0 := 2 * x0 + 3 * x1 + x2 + x3
  let y1 := x0 + 2 * x1 + 3 * x2 + x3
  let y2 := x0 + x1 + 2 * x2 + 3 * x3
  let y3 := 3 * x0 + x1 + x2 + 2 * x3
  have ey0 : x1 + x1 + (S + x0) = y0 := by dsimp [S, s01, s23, y0]; omega
  have ey1 : x2 + x2 + (S + x1) = y1 := by dsimp [S, s01, s23, y1]; omega
  have ey2 : x3 + x3 + (S + x2) = y2 := by dsimp [S, s01, s23, y2]; omega
  have ey3 : x0 + x0 + (S + x3) = y3 := by dsimp [S, s01, s23, y3]; omega
  have hlk57 := v2FnLookup_of_hasTable htbl v2FnLookup_57
  let base := encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: rest
  let s0 : VmState := { ops := v2FnOps_93, ip := 0, codeSep := cs, stack := base, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_smallInt s0 3 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := step1_pick { s0 with stack := encodeScriptNum 3 :: base, ip := 1 } 3 (encodeScriptNum x0) base rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h2 := step1_smallInt { s0 with stack := encodeScriptNum x0 :: base, ip := 2 } 3 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := step1_pick { s0 with stack := encodeScriptNum 3 :: encodeScriptNum x0 :: base, ip := 3 } 3 (encodeScriptNum x1) (encodeScriptNum x0 :: base) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h4 := step1_add { s0 with stack := encodeScriptNum x1 :: encodeScriptNum x0 :: base, ip := 4 } x0 x1 base rfl hcfg hact (by dsimp [s0]; decide) rfl hf0 hf1 (hfit _ (by have := hx0.1; have := hx1.1; omega) (by have := hx0.2; have := hx1.2; omega)) rfl
  have h5 := step1_smallInt { s0 with stack := encodeScriptNum s01 :: base, ip := 5 } 2 rfl hact (by dsimp [s0]; decide) rfl
  have h6 := step1_pick { s0 with stack := encodeScriptNum 2 :: encodeScriptNum s01 :: base, ip := 6 } 2 (encodeScriptNum x2) (encodeScriptNum s01 :: base) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 2 (by decide)) rfl rfl
  have h7 := step1_smallInt { s0 with stack := encodeScriptNum x2 :: encodeScriptNum s01 :: base, ip := 7 } 2 rfl hact (by dsimp [s0]; decide) rfl
  have h8 := step1_pick { s0 with stack := encodeScriptNum 2 :: encodeScriptNum x2 :: encodeScriptNum s01 :: base, ip := 8 } 2 (encodeScriptNum x3) (encodeScriptNum x2 :: encodeScriptNum s01 :: base) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 2 (by decide)) rfl rfl
  have h9 := step1_add { s0 with stack := encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum s01 :: base, ip := 9 } x2 x3 (encodeScriptNum s01 :: base) rfl hcfg hact (by dsimp [s0]; decide) rfl hf2 hf3 (hfit _ (by have := hx2.1; have := hx3.1; omega) (by have := hx2.2; have := hx3.2; omega)) rfl
  have h10 := step1_add { s0 with stack := encodeScriptNum s23 :: encodeScriptNum s01 :: base, ip := 10 } s01 s23 base rfl hcfg hact (by dsimp [s0]; decide) rfl
    (hfit _ (by have := hx0.1; have := hx1.1; omega) (by have := hx0.2; have := hx1.2; omega))
    (hfit _ (by have := hx2.1; have := hx3.1; omega) (by have := hx2.2; have := hx3.2; omega))
    (hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega)) rfl
  -- y0 via fn57
  have h11 := step1_dup { s0 with stack := encodeScriptNum S :: base, ip := 11 } (encodeScriptNum S) base rfl hact (by dsimp [s0]; decide) rfl rfl
  have h12 := step1_smallInt { s0 with stack := encodeScriptNum S :: encodeScriptNum S :: base, ip := 12 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h13 := step1_pick { s0 with stack := encodeScriptNum 5 :: encodeScriptNum S :: encodeScriptNum S :: base, ip := 13 } 5 (encodeScriptNum x0) (encodeScriptNum S :: encodeScriptNum S :: base) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 5 (by decide)) rfl rfl
  have h14 := step1_push { s0 with stack := encodeScriptNum x0 :: encodeScriptNum S :: encodeScriptNum S :: base, ip := 14 } (.direct 1) (ByteArray.mk #[0x39]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h15 := invoke_spec_fn cert_v2_fn57_M4_LIN_PAIR
    { s0 with stack := ByteArray.mk #[0x39] :: encodeScriptNum x0 :: encodeScriptNum S :: encodeScriptNum S :: base, ip := 15 }
    (ByteArray.mk #[0x39]) v2FnBody_57
    (encodeScriptNum x0 :: encodeScriptNum S :: encodeScriptNum S :: base)
    (encodeScriptNum (x1 + x1 + (S + x0)) :: encodeScriptNum S :: base) altOut fnOut 8
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk57 decode_v2FnBody_57
    ⟨hcfg, rfl, rfl, rfl, x0, S, x1, encodeScriptNum S, encodeScriptNum x3, encodeScriptNum x2, encodeScriptNum x0 :: rest,
     hf0, hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega),
     hf1, hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega),
     hfit _ (by have := hx1.1; omega) (by have := hx1.2; omega),
     hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega), rfl, rfl⟩
  rw [ey0] at h15
  -- y1 via fn57
  let st1 := encodeScriptNum y0 :: encodeScriptNum S :: base
  have h16 := step1_over { s0 with stack := st1, ip := 16 } (encodeScriptNum y0) (encodeScriptNum S) base rfl hact (by dsimp [s0]; decide) rfl rfl
  have h17 := step1_smallInt { s0 with stack := encodeScriptNum S :: st1, ip := 17 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h18 := step1_roll { s0 with stack := encodeScriptNum 5 :: encodeScriptNum S :: st1, ip := 18 }
    5 (encodeScriptNum x1) (encodeScriptNum S :: st1)
    (encodeScriptNum S :: encodeScriptNum y0 :: encodeScriptNum S :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 5 (by decide)) rfl rfl
  let tail1 := encodeScriptNum y0 :: encodeScriptNum S :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x0 :: rest
  have h19 := step1_push { s0 with stack := encodeScriptNum x1 :: encodeScriptNum S :: tail1, ip := 19 } (.direct 1) (ByteArray.mk #[0x39]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h20 := invoke_spec_fn cert_v2_fn57_M4_LIN_PAIR
    { s0 with stack := ByteArray.mk #[0x39] :: encodeScriptNum x1 :: encodeScriptNum S :: tail1, ip := 20 }
    (ByteArray.mk #[0x39]) v2FnBody_57
    (encodeScriptNum x1 :: encodeScriptNum S :: tail1) (encodeScriptNum (x2 + x2 + (S + x1)) :: tail1) altOut fnOut 8
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk57 decode_v2FnBody_57
    ⟨hcfg, rfl, rfl, rfl, x1, S, x2, encodeScriptNum y0, encodeScriptNum S, encodeScriptNum x3, encodeScriptNum x0 :: rest,
     hf1, hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega),
     hf2, hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega),
     hfit _ (by have := hx2.1; omega) (by have := hx2.2; omega),
     hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega), rfl, rfl⟩
  rw [ey1] at h20
  -- y2 via fn57
  let st2 := encodeScriptNum y1 :: tail1
  have h21 := step1_smallInt { s0 with stack := st2, ip := 21 } 2 rfl hact (by dsimp [s0]; decide) rfl
  have h22 := step1_pick { s0 with stack := encodeScriptNum 2 :: st2, ip := 22 } 2 (encodeScriptNum S) st2 rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 2 (by decide)) rfl rfl
  have h23 := step1_smallInt { s0 with stack := encodeScriptNum S :: st2, ip := 23 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h24 := step1_roll { s0 with stack := encodeScriptNum 5 :: encodeScriptNum S :: st2, ip := 24 }
    5 (encodeScriptNum x2) (encodeScriptNum S :: st2)
    (encodeScriptNum S :: encodeScriptNum y1 :: encodeScriptNum y0 :: encodeScriptNum S :: encodeScriptNum x3 :: encodeScriptNum x0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 5 (by decide)) rfl rfl
  let tail2 := encodeScriptNum y1 :: encodeScriptNum y0 :: encodeScriptNum S :: encodeScriptNum x3 :: encodeScriptNum x0 :: rest
  have h25 := step1_push { s0 with stack := encodeScriptNum x2 :: encodeScriptNum S :: tail2, ip := 25 } (.direct 1) (ByteArray.mk #[0x39]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h26 := invoke_spec_fn cert_v2_fn57_M4_LIN_PAIR
    { s0 with stack := ByteArray.mk #[0x39] :: encodeScriptNum x2 :: encodeScriptNum S :: tail2, ip := 26 }
    (ByteArray.mk #[0x39]) v2FnBody_57
    (encodeScriptNum x2 :: encodeScriptNum S :: tail2) (encodeScriptNum (x3 + x3 + (S + x2)) :: tail2) altOut fnOut 8
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk57 decode_v2FnBody_57
    ⟨hcfg, rfl, rfl, rfl, x2, S, x3, encodeScriptNum y1, encodeScriptNum y0, encodeScriptNum S, encodeScriptNum x0 :: rest,
     hf2, hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega),
     hf3, hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega),
     hfit _ (by have := hx3.1; omega) (by have := hx3.2; omega),
     hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega), rfl, rfl⟩
  rw [ey2] at h26
  -- y3 direct
  let st3 := encodeScriptNum y2 :: tail2
  let y210 := encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: rest
  have h27 := step1_smallInt { s0 with stack := st3, ip := 27 } 3 rfl hact (by dsimp [s0]; decide) rfl
  have h28 := step1_roll { s0 with stack := encodeScriptNum 3 :: st3, ip := 28 }
    3 (encodeScriptNum S) st3
    (encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: encodeScriptNum x3 :: encodeScriptNum x0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h29 := step1_smallInt { s0 with stack := encodeScriptNum S :: encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: encodeScriptNum x3 :: encodeScriptNum x0 :: rest, ip := 29 } 4 rfl hact (by dsimp [s0]; decide) rfl
  have h30 := step1_roll { s0 with stack := encodeScriptNum 4 :: encodeScriptNum S :: encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: encodeScriptNum x3 :: encodeScriptNum x0 :: rest, ip := 30 }
    4 (encodeScriptNum x3) _
    (encodeScriptNum S :: encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: encodeScriptNum x0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h31 := step1_add { s0 with stack := encodeScriptNum x3 :: encodeScriptNum S :: encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: encodeScriptNum x0 :: rest, ip := 31 }
    S x3 (encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: encodeScriptNum x0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl
    (hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega)) hf3
    (hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega)) rfl
  have h32 := step1_toAltStack { s0 with stack := encodeScriptNum (S + x3) :: encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: encodeScriptNum x0 :: rest, ip := 32 }
    (encodeScriptNum (S + x3)) (encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: encodeScriptNum x0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  let altS3 := encodeScriptNum (S + x3) :: altOut
  have h33 := step1_smallInt { s0 with stack := encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: encodeScriptNum x0 :: rest, altStack := altS3, ip := 33 } 3 rfl hact (by dsimp [s0]; decide) rfl
  have h34 := step1_roll { s0 with stack := encodeScriptNum 3 :: encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: encodeScriptNum x0 :: rest, altStack := altS3, ip := 34 }
    3 (encodeScriptNum x0) _ y210 rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h35 := step1_dup { s0 with stack := encodeScriptNum x0 :: y210, altStack := altS3, ip := 35 } (encodeScriptNum x0) y210 rfl hact (by dsimp [s0]; decide) rfl rfl
  have h36 := step1_add { s0 with stack := encodeScriptNum x0 :: encodeScriptNum x0 :: y210, altStack := altS3, ip := 36 } x0 x0 y210 rfl hcfg hact (by dsimp [s0]; decide) rfl hf0 hf0 (hfit _ (by have := hx0.1; omega) (by have := hx0.2; omega)) rfl
  have h37 := step1_fromAltStack { s0 with stack := encodeScriptNum (x0 + x0) :: y210, altStack := altS3, ip := 37 } (encodeScriptNum (S + x3)) altOut rfl hact (by dsimp [s0]; decide) rfl rfl
  have h38 := step1_add { s0 with stack := encodeScriptNum (S + x3) :: encodeScriptNum (x0 + x0) :: y210, ip := 38 }
    (x0 + x0) (S + x3) y210 rfl hcfg hact (by dsimp [s0]; decide) rfl
    (hfit _ (by have := hx0.1; omega) (by have := hx0.2; omega))
    (hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega))
    (hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega)) rfl
  rw [ey3] at h38
  have pA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10
  have pB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h11 h12) h13) h14) h15) h16) h17) h18) h19) h20
  have pC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h21 h22) h23) h24) h25) h26) h27) h28) h29) h30
  have pD := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h31 h32) h33) h34) h35) h36) h37) h38
  exact runsTo_trans (runsTo_trans (runsTo_trans pA pB) pC) pD

def v2FnOps_46 : Array Opcode := #[.opSmallInt 7, .opPick, .opDup, .opAdd, .opSmallInt 4, .opPick, .opAdd]
theorem decode_v2FnBody_46 : decodeBytecode v2FnBody_46 = some v2FnOps_46 := decode_of_list_eq v2FnBody_46 v2FnOps_46 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_46 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x2e]) = some v2FnBody_46 := rfl

/-- **Certified `v2FnBody_46` (`ME_LIN_STEP`, 7 B):** pushes `2*u + v` from depths 7 and 3 (after push: 4). -/
theorem cert_v2_fn46_ME_LIN_STEP :
    FnSpec v2FnOps_46 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 7 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (u v : Int) (x0 x1 x2 x4 x5 x6 : ByteArray) (rest : List ByteArray),
        FitsNum u ∧ FitsNum v ∧ FitsNum (u + u) ∧ FitsNum (u + u + v) ∧
        sin = x0 :: x1 :: x2 :: encodeScriptNum v :: x4 :: x5 :: x6 :: encodeScriptNum u :: rest ∧
        sout = encodeScriptNum (2 * u + v) :: sin) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, u, v, x0, x1, x2, x4, x5, x6, rest, hfu, hfv, hf2u, hf2uv, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let base := x0 :: x1 :: x2 :: encodeScriptNum v :: x4 :: x5 :: x6 :: encodeScriptNum u :: rest
  let s0 : VmState := { ops := v2FnOps_46, ip := 0, codeSep := cs, stack := base, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_smallInt s0 7 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := step1_pick { s0 with stack := encodeScriptNum 7 :: base, ip := 1 } 7 (encodeScriptNum u) base rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 7 (by decide)) rfl rfl
  have h2 := step1_dup { s0 with stack := encodeScriptNum u :: base, ip := 2 } (encodeScriptNum u) base rfl hact (by dsimp [s0]; decide) rfl rfl
  have h3 := step1_add { s0 with stack := encodeScriptNum u :: encodeScriptNum u :: base, ip := 3 } u u base rfl hcfg hact (by dsimp [s0]; decide) rfl hfu hfu hf2u rfl
  have h4 := step1_smallInt { s0 with stack := encodeScriptNum (u + u) :: base, ip := 4 } 4 rfl hact (by dsimp [s0]; decide) rfl
  have h5 := step1_pick { s0 with stack := encodeScriptNum 4 :: encodeScriptNum (u + u) :: base, ip := 5 } 4 (encodeScriptNum v) (encodeScriptNum (u + u) :: base) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h6 := step1_add { s0 with stack := encodeScriptNum v :: encodeScriptNum (u + u) :: base, ip := 6 } (u + u) v base rfl hcfg hact (by dsimp [s0]; decide) rfl hf2u hfv hf2uv rfl
  rw [show u + u + v = 2 * u + v by omega] at h6
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6

def v2FnOps_67 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opSmallInt 7, .opRoll,
    .push (.direct 1) (ByteArray.mk #[0x5d]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opSmallInt 7, .opRoll,
    .push (.direct 1) (ByteArray.mk #[0x5d]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke,
    .opSmallInt 7, .opRoll, .opDup, .opAdd, .opSmallInt 11, .opRoll, .opAdd,
    .opSmallInt 7, .opRoll, .opDup, .opAdd, .opSmallInt 10, .opRoll, .opAdd,
    .opSmallInt 7, .opRoll, .opDup, .opAdd, .opSmallInt 9, .opRoll, .opAdd,
    .opSmallInt 7, .opRoll, .opDup, .opAdd, .opSmallInt 8, .opRoll, .opAdd,
    .opSwap, .opRot, .opSmallInt 3, .opRoll, .opSmallInt 4, .opRoll,
    .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 7, .opRoll]

theorem decode_v2FnBody_67 : decodeBytecode v2FnBody_67 = some v2FnOps_67 :=
  decode_of_list_eq v2FnBody_67 v2FnOps_67 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_67 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x43]) = some v2FnBody_67 := rfl

/-- **Certified `v2FnBody_67` (`ME_PK`, 68 B):** exact Poseidon2 width-8 external MDS `mePacked`
    (reversed output order `[z0..z7]` with `z0` on top for `ACCUM_COL17_LOOP`), composing
    `26` (`ROLL7_3`) ×2, `93` (`M4_PK`) ×2, and `46` (`ME_LIN_STEP`) ×4! -/
theorem cert_v2_fn67_ME_PK :
    FnSpec v2FnOps_67 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 226 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x0 x1 x2 x3 x4 x5 x6 x7 : Int) (rest : List ByteArray),
        PackedLaneBound (Int.ofNat (256 ^ 80)) x0 ∧ PackedLaneBound (Int.ofNat (256 ^ 80)) x1 ∧
        PackedLaneBound (Int.ofNat (256 ^ 80)) x2 ∧ PackedLaneBound (Int.ofNat (256 ^ 80)) x3 ∧
        PackedLaneBound (Int.ofNat (256 ^ 80)) x4 ∧ PackedLaneBound (Int.ofNat (256 ^ 80)) x5 ∧
        PackedLaneBound (Int.ofNat (256 ^ 80)) x6 ∧ PackedLaneBound (Int.ofNat (256 ^ 80)) x7 ∧
        let (z0, z1, z2, z3, z4, z5, z6, z7) := mePacked x0 x1 x2 x3 x4 x5 x6 x7
        sin = encodeScriptNum x7 :: encodeScriptNum x6 :: encodeScriptNum x5 :: encodeScriptNum x4 ::
              encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: rest ∧
        sout = encodeScriptNum z0 :: encodeScriptNum z1 :: encodeScriptNum z2 :: encodeScriptNum z3 ::
               encodeScriptNum z4 :: encodeScriptNum z5 :: encodeScriptNum z6 :: encodeScriptNum z7 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, x0, x1, x2, x3, x4, x5, x6, x7, rest, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let B0 : Int := Int.ofNat (256 ^ 80); let B1 : Int := Int.ofNat (256 ^ 85)
  have hB0pos : 0 < B0 := by decide
  have hB01 : B0 < B1 := by decide
  have hpb : ∀ x, PackedLaneBound B0 x → PackedLaneBound B1 x := fun x hx => ⟨hx.1, Int.lt_trans hx.2 hB01⟩
  have hfit : ∀ z : Int, 0 ≤ z → z < 32 * B0 → FitsNum z := fun z h1 h2 => fitsNum_of_nonneg_lt (bound := 32 * B0) h1 h2 (by decide)
  let a0 := 2 * x0 + 3 * x1 + x2 + x3; let a1 := x0 + 2 * x1 + 3 * x2 + x3
  let a2 := x0 + x1 + 2 * x2 + 3 * x3; let a3 := 3 * x0 + x1 + x2 + 2 * x3
  let b0 := 2 * x4 + 3 * x5 + x6 + x7; let b1 := x4 + 2 * x5 + 3 * x6 + x7
  let b2 := x4 + x5 + 2 * x6 + 3 * x7; let b3 := 3 * x4 + x5 + x6 + 2 * x7
  have ha0 : 0 ≤ a0 ∧ a0 < 8 * B0 := ⟨by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega, by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega⟩
  have ha1 : 0 ≤ a1 ∧ a1 < 8 * B0 := ⟨by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega, by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega⟩
  have ha2 : 0 ≤ a2 ∧ a2 < 8 * B0 := ⟨by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega, by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega⟩
  have ha3 : 0 ≤ a3 ∧ a3 < 8 * B0 := ⟨by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega, by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega⟩
  have hb0 : 0 ≤ b0 ∧ b0 < 8 * B0 := ⟨by have := hx4.1; have := hx5.1; have := hx6.1; have := hx7.1; omega, by have := hx4.2; have := hx5.2; have := hx6.2; have := hx7.2; omega⟩
  have hb1 : 0 ≤ b1 ∧ b1 < 8 * B0 := ⟨by have := hx4.1; have := hx5.1; have := hx6.1; have := hx7.1; omega, by have := hx4.2; have := hx5.2; have := hx6.2; have := hx7.2; omega⟩
  have hb2 : 0 ≤ b2 ∧ b2 < 8 * B0 := ⟨by have := hx4.1; have := hx5.1; have := hx6.1; have := hx7.1; omega, by have := hx4.2; have := hx5.2; have := hx6.2; have := hx7.2; omega⟩
  have hb3 : 0 ≤ b3 ∧ b3 < 8 * B0 := ⟨by have := hx4.1; have := hx5.1; have := hx6.1; have := hx7.1; omega, by have := hx4.2; have := hx5.2; have := hx6.2; have := hx7.2; omega⟩
  let z0 := 2 * a0 + b0; let z1 := 2 * a1 + b1; let z2 := 2 * a2 + b2; let z3 := 2 * a3 + b3
  let z4 := 2 * b0 + a0; let z5 := 2 * b1 + a1; let z6 := 2 * b2 + a2; let z7 := 2 * b3 + a3
  have hlk26 := v2FnLookup_of_hasTable htbl v2FnLookup_26
  have hlk93 := v2FnLookup_of_hasTable htbl v2FnLookup_93
  have hlk46 := v2FnLookup_of_hasTable htbl v2FnLookup_46
  let base := encodeScriptNum x7 :: encodeScriptNum x6 :: encodeScriptNum x5 :: encodeScriptNum x4 ::
              encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: rest
  let s0 : VmState := { ops := v2FnOps_67, ip := 0, codeSep := cs, stack := base, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  -- First M4 on [x0..x3]
  have h0 := step1_push s0 (.direct 1) (ByteArray.mk #[0x1a]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h1 := invoke_spec_fn cert_v2_fn26_ROLL7_3 { s0 with stack := ByteArray.mk #[0x1a] :: base, ip := 1 }
    (ByteArray.mk #[0x1a]) v2FnBody_26 base
    (encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: encodeScriptNum x7 :: encodeScriptNum x6 :: encodeScriptNum x5 :: encodeScriptNum x4 :: encodeScriptNum x3 :: rest) altOut fnOut 6
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk26 decode_v2FnBody_26 ⟨hcfg, rfl, rfl, rfl, _, _, _, _, _, _, _, _, rest, rfl, rfl⟩
  have h2 := step1_smallInt { s0 with stack := encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: encodeScriptNum x7 :: encodeScriptNum x6 :: encodeScriptNum x5 :: encodeScriptNum x4 :: encodeScriptNum x3 :: rest, ip := 2 } 7 rfl hact (by dsimp [s0]; decide) rfl
  let x30 := encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: encodeScriptNum x7 :: encodeScriptNum x6 :: encodeScriptNum x5 :: encodeScriptNum x4 :: rest
  have h3 := step1_roll { s0 with stack := encodeScriptNum 7 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: encodeScriptNum x7 :: encodeScriptNum x6 :: encodeScriptNum x5 :: encodeScriptNum x4 :: encodeScriptNum x3 :: rest, ip := 3 }
    7 (encodeScriptNum x3) _ (encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: encodeScriptNum x7 :: encodeScriptNum x6 :: encodeScriptNum x5 :: encodeScriptNum x4 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 7 (by decide)) rfl rfl
  have h4 := step1_push { s0 with stack := x30, ip := 4 } (.direct 1) (ByteArray.mk #[0x5d]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  let a30 := encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: encodeScriptNum x7 :: encodeScriptNum x6 :: encodeScriptNum x5 :: encodeScriptNum x4 :: rest
  have h5 := invoke_spec_fn cert_v2_fn93_M4_PK { s0 with stack := ByteArray.mk #[0x5d] :: x30, ip := 5 }
    (ByteArray.mk #[0x5d]) v2FnBody_93 x30 a30 altOut fnOut 63
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk93 decode_v2FnBody_93
    ⟨hcfg, htbl, rfl, rfl, rfl, x0, x1, x2, x3, encodeScriptNum x7 :: encodeScriptNum x6 :: encodeScriptNum x5 :: encodeScriptNum x4 :: rest, hpb _ hx0, hpb _ hx1, hpb _ hx2, hpb _ hx3, rfl, rfl⟩
  -- Second M4 on [x4..x7]
  have h6 := step1_push { s0 with stack := a30, ip := 6 } (.direct 1) (ByteArray.mk #[0x1a]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h7 := invoke_spec_fn cert_v2_fn26_ROLL7_3 { s0 with stack := ByteArray.mk #[0x1a] :: a30, ip := 7 }
    (ByteArray.mk #[0x1a]) v2FnBody_26 a30
    (encodeScriptNum x6 :: encodeScriptNum x5 :: encodeScriptNum x4 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: encodeScriptNum x7 :: rest) altOut fnOut 6
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk26 decode_v2FnBody_26 ⟨hcfg, rfl, rfl, rfl, _, _, _, _, _, _, _, _, rest, rfl, rfl⟩
  have h8 := step1_smallInt { s0 with stack := encodeScriptNum x6 :: encodeScriptNum x5 :: encodeScriptNum x4 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: encodeScriptNum x7 :: rest, ip := 8 } 7 rfl hact (by dsimp [s0]; decide) rfl
  let x74 := encodeScriptNum x7 :: encodeScriptNum x6 :: encodeScriptNum x5 :: encodeScriptNum x4 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: rest
  have h9 := step1_roll { s0 with stack := encodeScriptNum 7 :: encodeScriptNum x6 :: encodeScriptNum x5 :: encodeScriptNum x4 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: encodeScriptNum x7 :: rest, ip := 9 }
    7 (encodeScriptNum x7) _ (encodeScriptNum x6 :: encodeScriptNum x5 :: encodeScriptNum x4 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 7 (by decide)) rfl rfl
  have h10 := step1_push { s0 with stack := x74, ip := 10 } (.direct 1) (ByteArray.mk #[0x5d]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  let baStk := encodeScriptNum b3 :: encodeScriptNum b2 :: encodeScriptNum b1 :: encodeScriptNum b0 ::
               encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: rest
  have h11 := invoke_spec_fn cert_v2_fn93_M4_PK { s0 with stack := ByteArray.mk #[0x5d] :: x74, ip := 11 }
    (ByteArray.mk #[0x5d]) v2FnBody_93 x74 baStk altOut fnOut 63
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk93 decode_v2FnBody_93
    ⟨hcfg, htbl, rfl, rfl, rfl, x4, x5, x6, x7, encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: rest, hpb _ hx4, hpb _ hx5, hpb _ hx6, hpb _ hx7, rfl, rfl⟩
  -- 4x ME_LIN_STEP -> pushes z0, z1, z2, z3
  have h12 := step1_push { s0 with stack := baStk, ip := 12 } (.direct 1) (ByteArray.mk #[0x2e]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h13 := invoke_spec_fn cert_v2_fn46_ME_LIN_STEP { s0 with stack := ByteArray.mk #[0x2e] :: baStk, ip := 13 }
    (ByteArray.mk #[0x2e]) v2FnBody_46 baStk (encodeScriptNum z0 :: baStk) altOut fnOut 7
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk46 decode_v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, a0, b0, _, _, _, _, _, _, rest, hfit _ ha0.1 (by omega), hfit _ hb0.1 (by omega), hfit _ (by omega) (by omega), hfit _ (by omega) (by omega), rfl, rfl⟩
  have h14 := step1_push { s0 with stack := encodeScriptNum z0 :: baStk, ip := 14 } (.direct 1) (ByteArray.mk #[0x2e]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h15 := invoke_spec_fn cert_v2_fn46_ME_LIN_STEP { s0 with stack := ByteArray.mk #[0x2e] :: encodeScriptNum z0 :: baStk, ip := 15 }
    (ByteArray.mk #[0x2e]) v2FnBody_46 (encodeScriptNum z0 :: baStk) (encodeScriptNum z1 :: encodeScriptNum z0 :: baStk) altOut fnOut 7
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk46 decode_v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, a1, b1, _, _, _, _, _, _, encodeScriptNum a0 :: rest, hfit _ ha1.1 (by omega), hfit _ hb1.1 (by omega), hfit _ (by omega) (by omega), hfit _ (by omega) (by omega), rfl, rfl⟩
  have h16 := step1_push { s0 with stack := encodeScriptNum z1 :: encodeScriptNum z0 :: baStk, ip := 16 } (.direct 1) (ByteArray.mk #[0x2e]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h17 := invoke_spec_fn cert_v2_fn46_ME_LIN_STEP { s0 with stack := ByteArray.mk #[0x2e] :: encodeScriptNum z1 :: encodeScriptNum z0 :: baStk, ip := 17 }
    (ByteArray.mk #[0x2e]) v2FnBody_46 (encodeScriptNum z1 :: encodeScriptNum z0 :: baStk) (encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: baStk) altOut fnOut 7
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk46 decode_v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, a2, b2, _, _, _, _, _, _, encodeScriptNum a1 :: encodeScriptNum a0 :: rest, hfit _ ha2.1 (by omega), hfit _ hb2.1 (by omega), hfit _ (by omega) (by omega), hfit _ (by omega) (by omega), rfl, rfl⟩
  have h18 := step1_push { s0 with stack := encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: baStk, ip := 18 } (.direct 1) (ByteArray.mk #[0x2e]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  let z30 := encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: baStk
  have h19 := invoke_spec_fn cert_v2_fn46_ME_LIN_STEP { s0 with stack := ByteArray.mk #[0x2e] :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: baStk, ip := 19 }
    (ByteArray.mk #[0x2e]) v2FnBody_46 (encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: baStk) z30 altOut fnOut 7
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk46 decode_v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, a3, b3, _, _, _, _, _, _, encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: rest, hfit _ ha3.1 (by omega), hfit _ hb3.1 (by omega), hfit _ (by omega) (by omega), hfit _ (by omega) (by omega), rfl, rfl⟩
  -- Compute z4, z5, z6, z7 in-place by rolling b_i & a_i
  have h20 := step1_smallInt { s0 with stack := z30, ip := 20 } 7 rfl hact (by dsimp [s0]; decide) rfl
  have h21 := step1_roll { s0 with stack := encodeScriptNum 7 :: z30, ip := 21 } 7 (encodeScriptNum b0) z30
    (encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum b2 :: encodeScriptNum b1 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 7 (by decide)) rfl rfl
  have h22 := step1_dup { s0 with stack := encodeScriptNum b0 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum b2 :: encodeScriptNum b1 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: rest, ip := 22 } (encodeScriptNum b0) _ rfl hact (by dsimp [s0]; decide) rfl rfl
  have h23 := step1_add { s0 with stack := encodeScriptNum b0 :: encodeScriptNum b0 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum b2 :: encodeScriptNum b1 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: rest, ip := 23 } b0 b0 _ rfl hcfg hact (by dsimp [s0]; decide) rfl (hfit _ hb0.1 (by omega)) (hfit _ hb0.1 (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h24 := step1_smallInt { s0 with stack := encodeScriptNum (b0 + b0) :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum b2 :: encodeScriptNum b1 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: rest, ip := 24 } 11 rfl hact (by dsimp [s0]; decide) rfl
  have h25 := step1_roll { s0 with stack := encodeScriptNum 11 :: encodeScriptNum (b0 + b0) :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum b2 :: encodeScriptNum b1 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: rest, ip := 25 } 11 (encodeScriptNum a0) _
    (encodeScriptNum (b0 + b0) :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum b2 :: encodeScriptNum b1 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 11 (by decide)) rfl rfl
  have h26 := step1_add { s0 with stack := encodeScriptNum a0 :: encodeScriptNum (b0 + b0) :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum b2 :: encodeScriptNum b1 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: rest, ip := 26 } (b0 + b0) a0 _ rfl hcfg hact (by dsimp [s0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ ha0.1 (by omega)) (hfit _ (by omega) (by omega)) rfl
  rw [show b0 + b0 + a0 = z4 by omega] at h26
  let z40 := encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum b2 :: encodeScriptNum b1 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: rest
  have h27 := step1_smallInt { s0 with stack := z40, ip := 27 } 7 rfl hact (by dsimp [s0]; decide) rfl
  have h28 := step1_roll { s0 with stack := encodeScriptNum 7 :: z40, ip := 28 } 7 (encodeScriptNum b1) z40
    (encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum b2 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 7 (by decide)) rfl rfl
  have h29 := step1_dup { s0 with stack := encodeScriptNum b1 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum b2 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: rest, ip := 29 } (encodeScriptNum b1) _ rfl hact (by dsimp [s0]; decide) rfl rfl
  have h30 := step1_add { s0 with stack := encodeScriptNum b1 :: encodeScriptNum b1 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum b2 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: rest, ip := 30 } b1 b1 _ rfl hcfg hact (by dsimp [s0]; decide) rfl (hfit _ hb1.1 (by omega)) (hfit _ hb1.1 (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h31 := step1_smallInt { s0 with stack := encodeScriptNum (b1 + b1) :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum b2 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: rest, ip := 31 } 10 rfl hact (by dsimp [s0]; decide) rfl
  have h32 := step1_roll { s0 with stack := encodeScriptNum 10 :: encodeScriptNum (b1 + b1) :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum b2 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: rest, ip := 32 } 10 (encodeScriptNum a1) _
    (encodeScriptNum (b1 + b1) :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum b2 :: encodeScriptNum a3 :: encodeScriptNum a2 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 10 (by decide)) rfl rfl
  have h33 := step1_add { s0 with stack := encodeScriptNum a1 :: encodeScriptNum (b1 + b1) :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum b2 :: encodeScriptNum a3 :: encodeScriptNum a2 :: rest, ip := 33 } (b1 + b1) a1 _ rfl hcfg hact (by dsimp [s0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ ha1.1 (by omega)) (hfit _ (by omega) (by omega)) rfl
  rw [show b1 + b1 + a1 = z5 by omega] at h33
  let z50 := encodeScriptNum z5 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum b2 :: encodeScriptNum a3 :: encodeScriptNum a2 :: rest
  have h34 := step1_smallInt { s0 with stack := z50, ip := 34 } 7 rfl hact (by dsimp [s0]; decide) rfl
  have h35 := step1_roll { s0 with stack := encodeScriptNum 7 :: z50, ip := 35 } 7 (encodeScriptNum b2) z50
    (encodeScriptNum z5 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum a3 :: encodeScriptNum a2 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 7 (by decide)) rfl rfl
  have h36 := step1_dup { s0 with stack := encodeScriptNum b2 :: encodeScriptNum z5 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum a3 :: encodeScriptNum a2 :: rest, ip := 36 } (encodeScriptNum b2) _ rfl hact (by dsimp [s0]; decide) rfl rfl
  have h37 := step1_add { s0 with stack := encodeScriptNum b2 :: encodeScriptNum b2 :: encodeScriptNum z5 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum a3 :: encodeScriptNum a2 :: rest, ip := 37 } b2 b2 _ rfl hcfg hact (by dsimp [s0]; decide) rfl (hfit _ hb2.1 (by omega)) (hfit _ hb2.1 (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h38 := step1_smallInt { s0 with stack := encodeScriptNum (b2 + b2) :: encodeScriptNum z5 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum a3 :: encodeScriptNum a2 :: rest, ip := 38 } 9 rfl hact (by dsimp [s0]; decide) rfl
  have h39 := step1_roll { s0 with stack := encodeScriptNum 9 :: encodeScriptNum (b2 + b2) :: encodeScriptNum z5 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum a3 :: encodeScriptNum a2 :: rest, ip := 39 } 9 (encodeScriptNum a2) _
    (encodeScriptNum (b2 + b2) :: encodeScriptNum z5 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum a3 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 9 (by decide)) rfl rfl
  have h40 := step1_add { s0 with stack := encodeScriptNum a2 :: encodeScriptNum (b2 + b2) :: encodeScriptNum z5 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum a3 :: rest, ip := 40 } (b2 + b2) a2 _ rfl hcfg hact (by dsimp [s0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ ha2.1 (by omega)) (hfit _ (by omega) (by omega)) rfl
  rw [show b2 + b2 + a2 = z6 by omega] at h40
  let z60 := encodeScriptNum z6 :: encodeScriptNum z5 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum b3 :: encodeScriptNum a3 :: rest
  have h41 := step1_smallInt { s0 with stack := z60, ip := 41 } 7 rfl hact (by dsimp [s0]; decide) rfl
  have h42 := step1_roll { s0 with stack := encodeScriptNum 7 :: z60, ip := 42 } 7 (encodeScriptNum b3) z60
    (encodeScriptNum z6 :: encodeScriptNum z5 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum a3 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 7 (by decide)) rfl rfl
  have h43 := step1_dup { s0 with stack := encodeScriptNum b3 :: encodeScriptNum z6 :: encodeScriptNum z5 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum a3 :: rest, ip := 43 } (encodeScriptNum b3) _ rfl hact (by dsimp [s0]; decide) rfl rfl
  have h44 := step1_add { s0 with stack := encodeScriptNum b3 :: encodeScriptNum b3 :: encodeScriptNum z6 :: encodeScriptNum z5 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum a3 :: rest, ip := 44 } b3 b3 _ rfl hcfg hact (by dsimp [s0]; decide) rfl (hfit _ hb3.1 (by omega)) (hfit _ hb3.1 (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h45 := step1_smallInt { s0 with stack := encodeScriptNum (b3 + b3) :: encodeScriptNum z6 :: encodeScriptNum z5 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum a3 :: rest, ip := 45 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h46 := step1_roll { s0 with stack := encodeScriptNum 8 :: encodeScriptNum (b3 + b3) :: encodeScriptNum z6 :: encodeScriptNum z5 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: encodeScriptNum a3 :: rest, ip := 46 } 8 (encodeScriptNum a3) _
    (encodeScriptNum (b3 + b3) :: encodeScriptNum z6 :: encodeScriptNum z5 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 8 (by decide)) rfl rfl
  have h47 := step1_add { s0 with stack := encodeScriptNum a3 :: encodeScriptNum (b3 + b3) :: encodeScriptNum z6 :: encodeScriptNum z5 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: rest, ip := 47 } (b3 + b3) a3 _ rfl hcfg hact (by dsimp [s0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ ha3.1 (by omega)) (hfit _ (by omega) (by omega)) rfl
  rw [show b3 + b3 + a3 = z7 by omega] at h47
  -- Reverse 8 items [z7..z0] -> [z0..z7]
  have h48 := step1_swap { s0 with stack := encodeScriptNum z7 :: encodeScriptNum z6 :: encodeScriptNum z5 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: rest, ip := 48 } _ _ _ rfl hact (by dsimp [s0]; decide) rfl rfl
  have h49 := step1_rot { s0 with stack := encodeScriptNum z6 :: encodeScriptNum z7 :: encodeScriptNum z5 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: rest, ip := 49 } _ _ _ _ rfl hact (by dsimp [s0]; decide) rfl rfl
  have h50 := step1_smallInt { s0 with stack := encodeScriptNum z5 :: encodeScriptNum z6 :: encodeScriptNum z7 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: rest, ip := 50 } 3 rfl hact (by dsimp [s0]; decide) rfl
  have h51 := step1_roll { s0 with stack := encodeScriptNum 3 :: encodeScriptNum z5 :: encodeScriptNum z6 :: encodeScriptNum z7 :: encodeScriptNum z4 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: rest, ip := 51 } 3 (encodeScriptNum z4) _ (encodeScriptNum z5 :: encodeScriptNum z6 :: encodeScriptNum z7 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h52 := step1_smallInt { s0 with stack := encodeScriptNum z4 :: encodeScriptNum z5 :: encodeScriptNum z6 :: encodeScriptNum z7 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: rest, ip := 52 } 4 rfl hact (by dsimp [s0]; decide) rfl
  have h53 := step1_roll { s0 with stack := encodeScriptNum 4 :: encodeScriptNum z4 :: encodeScriptNum z5 :: encodeScriptNum z6 :: encodeScriptNum z7 :: encodeScriptNum z3 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: rest, ip := 53 } 4 (encodeScriptNum z3) _ (encodeScriptNum z4 :: encodeScriptNum z5 :: encodeScriptNum z6 :: encodeScriptNum z7 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h54 := step1_smallInt { s0 with stack := encodeScriptNum z3 :: encodeScriptNum z4 :: encodeScriptNum z5 :: encodeScriptNum z6 :: encodeScriptNum z7 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: rest, ip := 54 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h55 := step1_roll { s0 with stack := encodeScriptNum 5 :: encodeScriptNum z3 :: encodeScriptNum z4 :: encodeScriptNum z5 :: encodeScriptNum z6 :: encodeScriptNum z7 :: encodeScriptNum z2 :: encodeScriptNum z1 :: encodeScriptNum z0 :: rest, ip := 55 } 5 (encodeScriptNum z2) _ (encodeScriptNum z3 :: encodeScriptNum z4 :: encodeScriptNum z5 :: encodeScriptNum z6 :: encodeScriptNum z7 :: encodeScriptNum z1 :: encodeScriptNum z0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 5 (by decide)) rfl rfl
  have h56 := step1_smallInt { s0 with stack := encodeScriptNum z2 :: encodeScriptNum z3 :: encodeScriptNum z4 :: encodeScriptNum z5 :: encodeScriptNum z6 :: encodeScriptNum z7 :: encodeScriptNum z1 :: encodeScriptNum z0 :: rest, ip := 56 } 6 rfl hact (by dsimp [s0]; decide) rfl
  have h57 := step1_roll { s0 with stack := encodeScriptNum 6 :: encodeScriptNum z2 :: encodeScriptNum z3 :: encodeScriptNum z4 :: encodeScriptNum z5 :: encodeScriptNum z6 :: encodeScriptNum z7 :: encodeScriptNum z1 :: encodeScriptNum z0 :: rest, ip := 57 } 6 (encodeScriptNum z1) _ (encodeScriptNum z2 :: encodeScriptNum z3 :: encodeScriptNum z4 :: encodeScriptNum z5 :: encodeScriptNum z6 :: encodeScriptNum z7 :: encodeScriptNum z0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 6 (by decide)) rfl rfl
  have h58 := step1_smallInt { s0 with stack := encodeScriptNum z1 :: encodeScriptNum z2 :: encodeScriptNum z3 :: encodeScriptNum z4 :: encodeScriptNum z5 :: encodeScriptNum z6 :: encodeScriptNum z7 :: encodeScriptNum z0 :: rest, ip := 58 } 7 rfl hact (by dsimp [s0]; decide) rfl
  have h59 := step1_roll { s0 with stack := encodeScriptNum 7 :: encodeScriptNum z1 :: encodeScriptNum z2 :: encodeScriptNum z3 :: encodeScriptNum z4 :: encodeScriptNum z5 :: encodeScriptNum z6 :: encodeScriptNum z7 :: encodeScriptNum z0 :: rest, ip := 59 } 7 (encodeScriptNum z0) _ (encodeScriptNum z1 :: encodeScriptNum z2 :: encodeScriptNum z3 :: encodeScriptNum z4 :: encodeScriptNum z5 :: encodeScriptNum z6 :: encodeScriptNum z7 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 7 (by decide)) rfl rfl
  have pA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11
  have pB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h12 h13) h14) h15) h16) h17) h18) h19) h20) h21) h22) h23) h24) h25) h26
  have pC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h27 h28) h29) h30) h31) h32) h33) h34) h35) h36) h37) h38) h39) h40
  have pD := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h41 h42) h43) h44) h45) h46) h47) h48) h49) h50) h51) h52) h53) h54) h55) h56) h57) h58) h59
  exact runsTo_trans (runsTo_trans (runsTo_trans pA pB) pC) pD

def v2FnOps_56 : Array Opcode := #[.opAdd, .opSmallInt 5, .opPick, .opSub, .opSmallInt 8, .opPick, .opDup, .opAdd]
theorem decode_v2FnBody_56 : decodeBytecode v2FnBody_56 = some v2FnOps_56 := decode_of_list_eq v2FnBody_56 v2FnOps_56 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_56 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x38]) = some v2FnBody_56 := rfl

/-- **Certified `v2FnBody_56` (`LIN_SUB_2X`, 8 B):** computes `2*w :: (b + a - u) :: ...`. -/
theorem cert_v2_fn56_LIN_SUB_2X :
    FnSpec v2FnOps_56 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 8 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b u w : Int) (x0 x1 x2 x3 x5 x6 : ByteArray) (rest : List ByteArray),
        FitsNum a ∧ FitsNum b ∧ FitsNum u ∧ FitsNum w ∧
        FitsNum (b + a) ∧ FitsNum (b + a - u) ∧ FitsNum (w + w) ∧
        sin = encodeScriptNum a :: encodeScriptNum b :: x0 :: x1 :: x2 :: x3 :: encodeScriptNum u :: x5 :: x6 :: encodeScriptNum w :: rest ∧
        sout = encodeScriptNum (2 * w) :: encodeScriptNum (b + a - u) :: x0 :: x1 :: x2 :: x3 :: encodeScriptNum u :: x5 :: x6 :: encodeScriptNum w :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, a, b, u, w, x0, x1, x2, x3, x5, x6, rest, hfa, hfb, hfu, hfw, hfba, hfbau, hf2w, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let tail := x0 :: x1 :: x2 :: x3 :: encodeScriptNum u :: x5 :: x6 :: encodeScriptNum w :: rest
  let s0 : VmState := { ops := v2FnOps_56, ip := 0, codeSep := cs, stack := encodeScriptNum a :: encodeScriptNum b :: tail, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_add s0 b a tail rfl hcfg hact (by dsimp [s0]; decide) rfl hfb hfa hfba rfl
  have h1 := step1_smallInt { s0 with stack := encodeScriptNum (b + a) :: tail, ip := 1 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h2 := step1_pick { s0 with stack := encodeScriptNum 5 :: encodeScriptNum (b + a) :: tail, ip := 2 } 5 (encodeScriptNum u) (encodeScriptNum (b + a) :: tail) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 5 (by decide)) rfl rfl
  have h3 := step1_sub { s0 with stack := encodeScriptNum u :: encodeScriptNum (b + a) :: tail, ip := 3 } (b + a) u tail rfl hcfg hact (by dsimp [s0]; decide) rfl hfba hfu hfbau rfl
  have h4 := step1_smallInt { s0 with stack := encodeScriptNum (b + a - u) :: tail, ip := 4 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h5 := step1_pick { s0 with stack := encodeScriptNum 8 :: encodeScriptNum (b + a - u) :: tail, ip := 5 } 8 (encodeScriptNum w) (encodeScriptNum (b + a - u) :: tail) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 8 (by decide)) rfl rfl
  have h6 := step1_dup { s0 with stack := encodeScriptNum w :: encodeScriptNum (b + a - u) :: tail, ip := 6 } (encodeScriptNum w) (encodeScriptNum (b + a - u) :: tail) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h7 := step1_add { s0 with stack := encodeScriptNum w :: encodeScriptNum w :: encodeScriptNum (b + a - u) :: tail, ip := 7 } w w (encodeScriptNum (b + a - u) :: tail) rfl hcfg hact (by dsimp [s0]; decide) rfl hfw hfw hf2w rfl
  rw [show w + w = 2 * w by omega] at h7
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7

def v2FnOps_52 : Array Opcode :=
  #[.opSmallInt 3, .opRoll, .opSmallInt 3, .opMul, .opToAltStack,
    .opSwap, .push (.direct 1) (ByteArray.mk #[0x11]), .opMul, .opFromAltStack, .opAdd, .opAdd,
    .opRot, .opSmallInt 4, .opMul, .opSub, .opSwap, .opSmallInt 11, .opMul, .opSub]
theorem decode_v2FnBody_52 : decodeBytecode v2FnBody_52 = some v2FnOps_52 := decode_of_list_eq v2FnBody_52 v2FnOps_52 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_52 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x34]) = some v2FnBody_52 := rfl

/-- Exact degree-4 Lagrange interpolation linear combination `x4 + 17*x3 + 3*x1 - 4*x0 - 11*x2`. -/
def lagrangeLin (x0 x1 x2 x3 x4 : Int) : Int :=
  x4 + 17 * x3 + 3 * x1 - 4 * x0 - 11 * x2

/-- **Certified `v2FnBody_52` (`LAGRANGE_LIN`, 20 B):** computes `lagrangeLin x0 x1 x2 x3 x4`! -/
theorem cert_v2_fn52_LAGRANGE_LIN :
    FnSpec v2FnOps_52 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 19 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x0 x1 x2 x3 x4 : Int) (rest : List ByteArray),
        let B := Int.ofNat (256 ^ 80);
        -B < x0 ∧ x0 < B ∧ -B < x1 ∧ x1 < B ∧ -B < x2 ∧ x2 < B ∧ -B < x3 ∧ x3 < B ∧ -B < x4 ∧ x4 < B ∧
        sin = encodeScriptNum x4 :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: rest ∧
        sout = encodeScriptNum (lagrangeLin x0 x1 x2 x3 x4) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, x0, x1, x2, x3, x4, rest, h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let B : Int := Int.ofNat (256 ^ 80)
  have hBpos : 0 < B := by decide
  have hfit : ∀ z : Int, -64 * B < z → z < 64 * B → FitsNum z := fun z h1 h2 => by
    refine fitsNum_of_natAbs_lt z 85 (by decide) ?_
    have h85 : 64 * B < (256 ^ 85 : Nat) := by decide
    cases z with
    | ofNat n =>
      have hlt : (n : Int) < (256 ^ 85 : Nat) := by simp only [Int.ofNat_eq_natCast] at h2; omega
      exact Int.ofNat_lt.mp hlt
    | negSucc n =>
      have hlt : ((n + 1 : Nat) : Int) < (256 ^ 85 : Nat) := by omega
      exact Int.ofNat_lt.mp hlt
  have h17 : encodeScriptNum (Int.ofNat 17) = ByteArray.mk #[0x11] := encodeScriptNum_of_pos_bytes 17 [0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  let s0 : VmState := { ops := v2FnOps_52, ip := 0, codeSep := cs, stack := encodeScriptNum x4 :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: rest, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_smallInt s0 3 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := step1_roll { s0 with stack := encodeScriptNum 3 :: s0.stack, ip := 1 } 3 (encodeScriptNum x1) s0.stack (encodeScriptNum x4 :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h2 := step1_smallInt { s0 with stack := encodeScriptNum x1 :: encodeScriptNum x4 :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x0 :: rest, ip := 2 } 3 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := step1_mul { s0 with stack := encodeScriptNum 3 :: encodeScriptNum x1 :: encodeScriptNum x4 :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x0 :: rest, ip := 3 } x1 3 _ rfl hcfg hact (by dsimp [s0]; decide) rfl (hfit _ (by omega) (by omega)) (fitsNum_small 3 (by decide)) (hfit _ (by omega) (by omega)) rfl
  have h4 := step1_toAltStack { s0 with stack := encodeScriptNum (x1 * 3) :: encodeScriptNum x4 :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x0 :: rest, ip := 4 } (encodeScriptNum (x1 * 3)) _ rfl hact (by dsimp [s0]; decide) rfl rfl
  let alt1 := encodeScriptNum (x1 * 3) :: altOut
  have h5 := step1_swap { s0 with stack := encodeScriptNum x4 :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x0 :: rest, altStack := alt1, ip := 5 } (encodeScriptNum x4) (encodeScriptNum x3) _ rfl hact (by dsimp [s0]; decide) rfl rfl
  have h6 := step1_push { s0 with stack := encodeScriptNum x3 :: encodeScriptNum x4 :: encodeScriptNum x2 :: encodeScriptNum x0 :: rest, altStack := alt1, ip := 6 } (.direct 1) (ByteArray.mk #[0x11]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide); rw [← h17] at h6
  have h7 := step1_mul { s0 with stack := encodeScriptNum (Int.ofNat 17) :: encodeScriptNum x3 :: encodeScriptNum x4 :: encodeScriptNum x2 :: encodeScriptNum x0 :: rest, altStack := alt1, ip := 7 } x3 17 _ rfl hcfg hact (by dsimp [s0]; decide) rfl (hfit _ (by omega) (by omega)) (fitsNum_small 17 (by decide)) (hfit _ (by omega) (by omega)) rfl
  have h8 := step1_fromAltStack { s0 with stack := encodeScriptNum (x3 * 17) :: encodeScriptNum x4 :: encodeScriptNum x2 :: encodeScriptNum x0 :: rest, altStack := alt1, ip := 8 } (encodeScriptNum (x1 * 3)) altOut rfl hact (by dsimp [s0]; decide) rfl rfl
  have h9 := step1_add { s0 with stack := encodeScriptNum (x1 * 3) :: encodeScriptNum (x3 * 17) :: encodeScriptNum x4 :: encodeScriptNum x2 :: encodeScriptNum x0 :: rest, ip := 9 } (x3 * 17) (x1 * 3) _ rfl hcfg hact (by dsimp [s0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h10 := step1_add { s0 with stack := encodeScriptNum (x3 * 17 + x1 * 3) :: encodeScriptNum x4 :: encodeScriptNum x2 :: encodeScriptNum x0 :: rest, ip := 10 } x4 (x3 * 17 + x1 * 3) _ rfl hcfg hact (by dsimp [s0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  let t1 := x4 + (x3 * 17 + x1 * 3)
  have h11 := step1_rot { s0 with stack := encodeScriptNum t1 :: encodeScriptNum x2 :: encodeScriptNum x0 :: rest, ip := 11 } (encodeScriptNum t1) (encodeScriptNum x2) (encodeScriptNum x0) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h12 := step1_smallInt { s0 with stack := encodeScriptNum x0 :: encodeScriptNum t1 :: encodeScriptNum x2 :: rest, ip := 12 } 4 rfl hact (by dsimp [s0]; decide) rfl
  have h13 := step1_mul { s0 with stack := encodeScriptNum 4 :: encodeScriptNum x0 :: encodeScriptNum t1 :: encodeScriptNum x2 :: rest, ip := 13 } x0 4 _ rfl hcfg hact (by dsimp [s0]; decide) rfl (hfit _ (by omega) (by omega)) (fitsNum_small 4 (by decide)) (hfit _ (by omega) (by omega)) rfl
  have h14 := step1_sub { s0 with stack := encodeScriptNum (x0 * 4) :: encodeScriptNum t1 :: encodeScriptNum x2 :: rest, ip := 14 } t1 (x0 * 4) (encodeScriptNum x2 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h15 := step1_swap { s0 with stack := encodeScriptNum (t1 - x0 * 4) :: encodeScriptNum x2 :: rest, ip := 15 } (encodeScriptNum (t1 - x0 * 4)) (encodeScriptNum x2) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h16 := step1_smallInt { s0 with stack := encodeScriptNum x2 :: encodeScriptNum (t1 - x0 * 4) :: rest, ip := 16 } 11 rfl hact (by dsimp [s0]; decide) rfl
  have h17 := step1_mul { s0 with stack := encodeScriptNum 11 :: encodeScriptNum x2 :: encodeScriptNum (t1 - x0 * 4) :: rest, ip := 17 } x2 11 _ rfl hcfg hact (by dsimp [s0]; decide) rfl (hfit _ (by omega) (by omega)) (fitsNum_small 11 (by decide)) (hfit _ (by omega) (by omega)) rfl
  have h18 := step1_sub { s0 with stack := encodeScriptNum (x2 * 11) :: encodeScriptNum (t1 - x0 * 4) :: rest, ip := 18 } (t1 - x0 * 4) (x2 * 11) rest rfl hcfg hact (by dsimp [s0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  rw [show t1 - x0 * 4 - x2 * 11 = lagrangeLin x0 x1 x2 x3 x4 by dsimp [t1, lagrangeLin]; omega] at h18
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h10 h11) h12) h13) h14) h15) h16) h17) h18
  exact runsTo_trans hA hB

end CashVM.WhirD13V2Cert
