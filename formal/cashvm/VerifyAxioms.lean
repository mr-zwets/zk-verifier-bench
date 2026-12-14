import CashVM

open CashVM CashVM.WhirLayer2 CashVM.Groth16Calibration CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert

-- ============================================================
-- CashVM Layer 2 & Frontier 1 (`whir-m1-d13`) Axiom Audit
-- Every theorem below MUST depend ONLY on standard Lean axioms
-- (`propext`, `Classical.choice`, `Quot.sound` — or no axioms).
-- ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO custom axioms.
-- ============================================================

-- 1. Frontier 1: Exact Shipped Bytecode Pinning, Decoding & 5-Input Dispatch (`R.hex` + `blob1.hex`)
#print axioms whirD13_sha256_blob1
#print axioms whirD13_decode_R
#print axioms whirD13_decode_blob1
#print axioms whirD13_R_e2e_pinning
#print axioms whirD13_blob1_install_table
#print axioms whirD13_blob1_dispatch
#print axioms whirD13_R_e2e_dispatch
#print axioms whirD13_shipped_certification_summary

-- 2. Frontier 1: 41 Fully Certified `OP_DEFINE` Functions from Exact `whirD13_blob1`
-- 2a. Base & Witness-Binding Functions (7 functions)
#print axioms cert_fn17_P_CONST
#print axioms cert_fn15_P_PK
#print axioms cert_fn32_DUP3_TOP
#print axioms cert_fn23_SLICE_24
#print axioms cert_fn25_SLICE_168
#print axioms cert_fn44_OBS
#print axioms cert_fn68_CHK_POW
#print axioms cert_fn68_CHK_POW_iff

-- 2b. Goldilocks & Goldilocks^3 Arithmetic, Unpacking & Packing Functions (14 functions)
#print axioms cert_fn24_MUL7_MOD_P
#print axioms cert_fn71_UNP_F
#print axioms cert_fn71_UNP_F_iff
#print axioms cert_fn11_UNPF_FAST
#print axioms cert_fn6_UNP_EF
#print axioms cert_fn6_UNP_EF_iff
#print axioms cert_fn1_GET_EF
#print axioms cert_fn7_PICK_GET_EF0
#print axioms cert_fn3_PK_EF
#print axioms cert_fn4_UNPK_SK
#print axioms cert_fn8_CANON17
#print axioms cert_fn40_SWAP_UNP_EF_PACK17
#print axioms cert_fn2_ADDE
#print axioms cert_fn5_SUBE
#print axioms cert_fn29_MULF
#print axioms cert_fn16_ONE_M

-- 2c. Kronecker, Poseidon2 S-Box & Cross-Input Introspection Functions (11 functions)
#print axioms cert_fn28_MULE_PK
#print axioms cert_fn0_MULE
#print axioms cert_fn22_SQE
#print axioms cert_fn82_SBOX7_PK
#print axioms cert_fn18_COLSK
#print axioms cert_fn14_MUL_COL17_PK
#print axioms cert_fn75_MUL_COL17_CANON
#print axioms cert_fn26_MULE_DUP3
#print axioms cert_fn19_GET_ONE_M_MULE
#print axioms cert_fn63_READ_IN1_AUX48
#print axioms cert_fn66_READ_HEAD_SHARED

-- 2d. Poseidon2 MDS, Sumcheck Factors, 5-Nibble Pow5, Fiat-Shamir Loop & 24B->17B Pack (9 functions)
#print axioms cert_fn69_M4_PK
#print axioms cert_fn45_ME_PK
#print axioms cert_fn81_EQ_STEP
#print axioms cert_fn46_COLW_STEP
#print axioms cert_fn27_MK_POW_ENTRY
#print axioms cert_fn73_POW5
#print axioms pow5_nibbles_eq_pow5Spec
#print axioms cert_fn30_SQZ_EF
#print axioms sqzEfIter_canonical
#print axioms cert_fn33_SQZ_EF_PK_ALT
#print axioms cert_fn35_PK24_TO_17_ALT

-- 3. Frontier 1: 4 Extracted Shipped Loop & Round Sub-Kernels from `whirD13_blob1`
#print axioms cert_roleT0_checked_zero_pad_iff
#print axioms cert_roleHead_CTX_loop
#print axioms cert_merklePruned_climb_loop
#print axioms cert_scDeg2_round_kernel
#print axioms scDeg2_eval0_plus_eval1

-- 4. Core WHIR Layer 2: Goldilocks Base & Cubic-Extension Arithmetic & Unpack
#print axioms unp_f_iff
#print axioms unp_ef_iff
#print axioms goldilocks_add_correct
#print axioms goldilocks_sub_correct
#print axioms goldilocks_mul_correct
#print axioms goldilocks_adde_correct
#print axioms goldilocks_sube_correct
#print axioms goldilocks_mule_correct
#print axioms goldilocks_two_pow_96_neg_one
#print axioms goldilocks_signed_shift_rot_correct
#print axioms rot5_signed_shifts_exact

-- 5. Checked Constant-Size Zero-Pad (`0 B` Malleability Proof)
#print axioms byteArray_eq_zeros_iff
#print axioms checked_zero_pad_unique
#print axioms checked_zero_pad_zero_malleability

-- 6. N-Input `R` Covenant Pinning + `blob1` SHA-256 Code Authentication (`N = 6` & `N = 5`)
#print axioms whirR_loop_general
#print axioms whir_N_input_covenant_pin_and_code_auth
#print axioms whir_v2_6input_covenant_and_code_auth
#print axioms whir_d13_5input_covenant_and_code_auth

-- 7. Merkle Path Soundness & `SQZ_F` / `SQZ_EF` Canonicality
#print axioms merkle_step_sound
#print axioms merkle_chain_sound
#print axioms sqz_f_step_canonical
#print axioms sqz_ef_step_canonical

-- 8. Existing Groth16 / CashVM Calibration Theorems (Regression Check)
#print axioms rangeGuardWithin_iff
#print axioms rangeGuardGeLt_iff
#print axioms groth16_g1OnCurve_iff
#print axioms unguarded_mod_malleability_counterexample
#print axioms covenantPin_forces_all_inputs
#print axioms whir_R_loop_pinning
#print axioms unpinned_filler_forgery_counterexample
