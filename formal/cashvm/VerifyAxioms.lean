import CashVM.HoareSound
import CashVM.AbsCost
import CashVM.WhirLayer2
import CashVM.Groth16Calibration
import CashVM.WhirD13Cert

open CashVM CashVM.HoareSound CashVM.AbsCost CashVM.WhirLayer2 CashVM.Groth16Calibration CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert

-- ============================================================
-- Core CashVM Semantics, Hoare / HoareSound, AbsCost, Layer-2 & Shared WhirD13 Axiom Audit
-- (Per-leader `#print axioms` audits live in `formal/gate/Check{WhirD13V2,Plonky3D28,MiniVmV3,WhirM2Blake3V2}.lean`.)
-- Every theorem below MUST depend ONLY on standard Lean axioms
-- (`propext`, `Classical.choice`, `Quot.sound` — or no axioms).
-- ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO custom axioms.
-- ============================================================

-- 1. Shared `whir-m1-d13` Core Library (imported by all 4 board leaders)
#print axioms whirD13_sha256_blob1
#print axioms whirD13_decode_R
#print axioms whirD13_decode_blob1
#print axioms whirD13_R_e2e_pinning
#print axioms whirD13_blob1_install_table
#print axioms whirD13_blob1_dispatch
#print axioms whirD13_R_e2e_dispatch
#print axioms whirD13_shipped_certification_summary
#print axioms cert_fn17_P_CONST
#print axioms cert_fn15_P_PK
#print axioms cert_fn32_DUP3_TOP
#print axioms cert_fn23_SLICE_24
#print axioms cert_fn25_SLICE_168
#print axioms cert_fn44_OBS
#print axioms cert_fn68_CHK_POW
#print axioms cert_fn68_CHK_POW_iff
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
#print axioms cert_roleT0_checked_zero_pad_iff
#print axioms cert_roleHead_CTX_loop
#print axioms cert_merklePruned_climb_loop
#print axioms cert_scDeg2_round_kernel
#print axioms scDeg2_eval0_plus_eval1

-- 2. Core WHIR Layer 2: Goldilocks Base & Cubic-Extension Arithmetic, Zero-Pad, Covenant, Merkle, SQZ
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
#print axioms byteArray_eq_zeros_iff
#print axioms checked_zero_pad_unique
#print axioms checked_zero_pad_zero_malleability
#print axioms whirR_loop_general
#print axioms whir_N_input_covenant_pin_and_code_auth
#print axioms whir_v2_6input_covenant_and_code_auth
#print axioms whir_d13_5input_covenant_and_code_auth
#print axioms merkle_step_sound
#print axioms merkle_chain_sound
#print axioms sqz_f_step_canonical
#print axioms sqz_ef_step_canonical

-- 3. Groth16 / CashVM Calibration Theorems
#print axioms rangeGuardWithin_iff
#print axioms rangeGuardGeLt_iff
#print axioms groth16_g1OnCurve_iff
#print axioms unguarded_mod_malleability_counterexample
#print axioms covenantPin_forces_all_inputs
#print axioms whir_R_loop_pinning
#print axioms unpinned_filler_forgery_counterexample

-- 4. Reverse-Implication Soundness Framework (`HoareSound`)
#print axioms runLoop_terminates_stable
#print axioms runsTo_sound_fwd
#print axioms runsTo_sound_fwd_sub
#print axioms SafeRunsTo.toRunsTo
#print axioms SafeRunsTo.trans
#print axioms SafeRunsTo.sound_fwd
#print axioms step_sound_fwd
#print axioms step_sound_op
#print axioms unwind_sound_fwd
#print axioms check_equalVerify_sound
#print axioms check_verify_sound
#print axioms check_numEqualVerify_sound
#print axioms check_numEqualVerify_encode_sound
#print axioms check_split_sound
#print axioms check_split_nat_sound
#print axioms check_cat_sound
#print axioms check_inputBytecode_nat_sound
#print axioms check_invoke_sound
#print axioms check_if_sound
#print axioms check_until_sound

-- 5. Orthogonal BCH-2026 Op-Cost Sidecar (`Cost`) & Abstract Cost Interpreter (`AbsCost`)
#print axioms runLoopCost_fst
#print axioms runLoopCost_add
#print axioms evalOpsCost_fst
#print axioms evalScriptCost_fst
#print axioms evalInputCost_fst
#print axioms withinBch2026Budget_mono
#print axioms withinBch2026Cons_of_std
#print axioms absStepActive_sound
#print axioms absExecSlice_sound
#print axioms absRun_sound
#print axioms absRun_branch_sound
#print axioms absStateJoin_sound_left
#print axioms absStateJoin_sound_right
#print axioms joinRangePick_sound
#print axioms absRefines_refineLtP
#print axioms slots17Shift_sound
#print axioms slots17AddAux_sound
#print axioms evalPushOnly_cost_le
#print axioms runsToCost_trans
#print axioms runsToCost_extract_bound
#print axioms runsToCost_iter
#print axioms merklePruned_sibs_le_smax
#print axioms sMax_9_19
#print axioms sMax_8_19
#print axioms sMax_9_22
#print axioms sMax_8_22
#print axioms sMax_7_22
#print axioms sMax_mono
#print axioms shard_slack_mono
#print axioms shard_hash_mono
#print axioms ctxCumCatBytes_le
#print axioms ctxLoop_cost_le
#print axioms ctxLoopBound_mono
#print axioms sqzRejection_cost_le
#print axioms sqzQ_cost_le
