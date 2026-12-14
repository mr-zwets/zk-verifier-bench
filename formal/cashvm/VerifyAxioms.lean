import CashVM

open CashVM CashVM.WhirLayer2 CashVM.Groth16Calibration

-- ============================================================
-- CashVM Layer 2 Axiom Audit
-- Every theorem below MUST depend ONLY on standard Lean axioms
-- (`propext`, `Classical.choice`, `Quot.sound` — or no axioms).
-- ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO custom axioms.
-- ============================================================

-- Core WHIR Layer 2: Goldilocks Base & Cubic-Extension Arithmetic & Unpack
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

-- Checked Constant-Size Zero-Pad (`0 B` Malleability Proof)
#print axioms byteArray_eq_zeros_iff
#print axioms checked_zero_pad_unique
#print axioms checked_zero_pad_zero_malleability

-- N-Input `R` Covenant Pinning + `blob1` SHA-256 Code Authentication (`N = 6` & `N = 5`)
#print axioms whirR_loop_general
#print axioms whir_N_input_covenant_pin_and_code_auth
#print axioms whir_v2_6input_covenant_and_code_auth
#print axioms whir_d13_5input_covenant_and_code_auth

-- Merkle Path Soundness & `SQZ_F` / `SQZ_EF` Canonicality
#print axioms merkle_step_sound
#print axioms merkle_chain_sound
#print axioms sqz_f_step_canonical
#print axioms sqz_ef_step_canonical

-- Existing Groth16 / CashVM Calibration Theorems (Regression Check)
#print axioms rangeGuardWithin_iff
#print axioms rangeGuardGeLt_iff
#print axioms groth16_g1OnCurve_iff
#print axioms unguarded_mod_malleability_counterexample
#print axioms covenantPin_forces_all_inputs
#print axioms whir_R_loop_pinning
#print axioms unpinned_filler_forgery_counterexample
