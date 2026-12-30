import Air

/-!
# Strict Axiom Audit for `formal/air` (Layer 3 `AIR ⇒ Statement` Soundness & Completeness)

Prints the exact axiom dependencies of all 165 exported theorems across:
- `Air.Goldilocks` (65 theorems)
- `Air.MiniVmG1` (19 theorems)
- `Air.MiniVmG1V3` (13 theorems)
- `Air.PrivateSpendM1` (17 theorems)
- `Air.Blake3` (14 theorems)
- `Air.PrivateSpendM2V2` (37 theorems)

Every single theorem MUST depend strictly on a subset of
`{propext, Classical.choice, Quot.sound}` — zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `Lean.trustCompiler`, zero custom axioms.
-/

-- =============================================================================
-- Air.Goldilocks (65 exported theorems)
-- =============================================================================
#print axioms Air.egcd_bezout
#print axioms Air.dvd_of_gcd_one_mul_left
#print axioms Air.gcd_one_mul_left
#print axioms Air.P_eq
#print axioms Air.P_pos
#print axioms Air.P_gt_one
#print axioms Air.P_ne_zero
#print axioms Air.powModFuel_eq_pow_mod
#print axioms Air.powModFuel_seven_half_P
#print axioms Air.seven_pow_half_P_mod
#print axioms Air.P_prime_divisors
#print axioms Air.P_dvd_mul
#print axioms Air.egcd_inv_mod_P
#print axioms Air.Fp.ofNat_val_eq
#print axioms Air.Fp.ofNat_eq_of_lt
#print axioms Air.Fp.one_ne_zero
#print axioms Air.Fp.add_comm
#print axioms Air.Fp.add_assoc
#print axioms Air.Fp.zero_add
#print axioms Air.Fp.add_zero
#print axioms Air.Fp.mul_comm
#print axioms Air.Fp.mul_assoc
#print axioms Air.Fp.one_mul
#print axioms Air.Fp.mul_one
#print axioms Air.Fp.zero_mul
#print axioms Air.Fp.mul_zero
#print axioms Air.Fp.left_distrib
#print axioms Air.Fp.right_distrib
#print axioms Air.Fp.sub_self
#print axioms Air.Fp.sub_zero
#print axioms Air.Fp.add_sub_cancel
#print axioms Air.Fp.sub_add_cancel
#print axioms Air.Fp.sub_eq_zero
#print axioms Air.Fp.add_neg_cancel
#print axioms Air.Fp.sub_eq_add_neg
#print axioms Air.Fp.mul_sub
#print axioms Air.Fp.sub_mul
#print axioms Air.Fp.sub_add_eq_add_sub
#print axioms Air.Fp.sub_sub
#print axioms Air.Fp.neg_neg
#print axioms Air.Fp.mul_neg
#print axioms Air.Fp.neg_mul
#print axioms Air.Fp.ofNat_add
#print axioms Air.Fp.ofNat_mul
#print axioms Air.Fp.mul_eq_zero
#print axioms Air.Fp.mul_inv_cancel
#print axioms Air.Fp.inv_mul_cancel
#print axioms Air.Fp.bool_constraint_iff
#print axioms Air.Fp.shr2_rem_constraint_iff
#print axioms Air.Fp.sbox7_eq_pow7
#print axioms Air.Fp.cube_sq_mul_eq_sbox7
#print axioms Air.Fp.boolsToNat_lt
#print axioms Air.Fp.ofBool_bool
#print axioms Air.Fp.eq_ofBool_of_bool_chk
#print axioms Air.Fp.natToBools_length
#print axioms Air.Fp.boolsToNat_natToBools
#print axioms Air.Fp.expandEqBits_length
#print axioms Air.Fp.expandEqBits_ofBool_getD
#print axioms Air.Fp.sumRange_succ
#print axioms Air.Fp.sumRange_zero_all
#print axioms Air.Fp.sumRange_indicator
#print axioms Air.Fp.sumRange_congr
#print axioms Air.Fp.dot_eq_sumRange
#print axioms Air.Fp.dot_expandEqBits_ofBool
#print axioms Air.Fp.horner_all_zero

-- =============================================================================
-- Air.MiniVmG1 (19 exported theorems)
-- =============================================================================
#print axioms Air.MiniVmG1.decodeCtlWord_ctlWord
#print axioms Air.MiniVmG1.ctlWord_lt_1024
#print axioms Air.MiniVmG1.ctlWord_lt_P
#print axioms Air.MiniVmG1.evalMinivmShiftT_bools
#print axioms Air.MiniVmG1.minivmAirConstraints_length
#print axioms Air.MiniVmG1.evalMinivmAir_zero_of_satisfied
#print axioms Air.MiniVmG1.shr2_exact_of_no_wrap
#print axioms Air.MiniVmG1.air_satisfies_implies_g1_air_run
#print axioms Air.MiniVmG1.air_satisfies_implies_g1_valid_of_exact
#print axioms Air.MiniVmG1.air_satisfies_implies_g1_valid
#print axioms Air.MiniVmG1.air_satisfies_implies_g1_valid_of_no_shr2
#print axioms Air.MiniVmG1.four_mul_inv4
#print axioms Air.MiniVmG1.four_mul_shr2WrapQ
#print axioms Air.MiniVmG1.shr2_four_solutions
#print axioms Air.MiniVmG1.cexProg_valid
#print axioms Air.MiniVmG1.shr2_wraparound_counterexample
#print axioms Air.MiniVmG1.shr2_chain_to_zero_no_wraparound
#print axioms Air.MiniVmG1.g1_exec_satisfies_air_exact
#print axioms Air.MiniVmG1.g1_exec_satisfies_air

-- =============================================================================
-- Air.MiniVmG1V3 (13 exported theorems)
-- =============================================================================
#print axioms Air.MiniVmG1V3.shrQ_eq
#print axioms Air.MiniVmG1V3.shrWB_eq
#print axioms Air.MiniVmG1V3.minivmV3AirConstraints_length
#print axioms Air.MiniVmG1V3.digit_range
#print axioms Air.MiniVmG1V3.half7_22
#print axioms Air.MiniVmG1V3.digitHorner_range
#print axioms Air.MiniVmG1V3.digitsOf_length
#print axioms Air.MiniVmG1V3.digitsOf_chk
#print axioms Air.MiniVmG1V3.digitsOf_horner
#print axioms Air.MiniVmG1V3.shr2_v3_exact
#print axioms Air.MiniVmG1V3.shr2_v3_complete
#print axioms Air.MiniVmG1V3.v3_air_implies_g1_run
#print axioms Air.MiniVmG1V3.g1_run_satisfies_v3_air

-- =============================================================================
-- Air.PrivateSpendM1 (17 exported theorems)
-- =============================================================================
#print axioms Air.PrivateSpendM1.mul_105_inv105
#print axioms Air.PrivateSpendM1.m4_m4Inv35
#print axioms Air.PrivateSpendM1.m4Inv35_m4
#print axioms Air.PrivateSpendM1.me_meInv
#print axioms Air.PrivateSpendM1.meInv_me
#print axioms Air.PrivateSpendM1.poseidon2_plonky3_test_vector
#print axioms Air.PrivateSpendM1.evalWhirShiftT_bools
#print axioms Air.PrivateSpendM1.whirM1Phase0Constraints_length
#print axioms Air.PrivateSpendM1.whirM1Phase1Constraints_length
#print axioms Air.PrivateSpendM1.whirM1Phase2Constraints_length
#print axioms Air.PrivateSpendM1.whirM1AirConstraints_length
#print axioms Air.PrivateSpendM1.evalAirV2_zero_of_satisfied
#print axioms Air.PrivateSpendM1.slot_computes_poseidon2
#print axioms Air.PrivateSpendM1.air_satisfies_implies_m1_valid
#print axioms Air.PrivateSpendM1.air_satisfies_implies_m1_valid_t0
#print axioms Air.PrivateSpendM1.m1_witness_satisfies_air
#print axioms Air.PrivateSpendM1.whir_m1_trace_uniquely_determined

-- =============================================================================
-- Air.Blake3 (14 exported theorems)
-- =============================================================================
#print axioms Air.Blake3.U32_MOD_eq
#print axioms Air.Blake3.add32_lt
#print axioms Air.Blake3.xor32_lt
#print axioms Air.Blake3.xor32_eq_xor
#print axioms Air.Blake3.rotr32_lt
#print axioms Air.Blake3.BLAKE3_IV_lt
#print axioms Air.Blake3.msg_sched_eq_permIter
#print axioms Air.Blake3.blake3G_lt
#print axioms Air.Blake3.blake3Compress_lt
#print axioms Air.Blake3.blake3_test_vector_empty
#print axioms Air.Blake3.blake3_test_vector_64B
#print axioms Air.Blake3.blake3Compress_eq_epoch14
#print axioms Air.Blake3.blake3HalfRound_lane
#print axioms Air.Blake3.ROOT_T0_lt

-- =============================================================================
-- Air.PrivateSpendM2V2 (37 exported theorems)
-- =============================================================================
#print axioms Air.PrivateSpendM2V2.mul_2_32_inv
#print axioms Air.PrivateSpendM2V2.nat_xor_concat
#print axioms Air.PrivateSpendM2V2.reconA_val
#print axioms Air.PrivateSpendM2V2.reconB_val
#print axioms Air.PrivateSpendM2V2.reconA_xor
#print axioms Air.PrivateSpendM2V2.reconB_xor
#print axioms Air.PrivateSpendM2V2.lo4_lt_16_of_xor48
#print axioms Air.PrivateSpendM2V2.rotr16_exact
#print axioms Air.PrivateSpendM2V2.rotr12_exact
#print axioms Air.PrivateSpendM2V2.rotr8_exact
#print axioms Air.PrivateSpendM2V2.rotr7_exact
#print axioms Air.PrivateSpendM2V2.extractWord_lt
#print axioms Air.PrivateSpendM2V2.extractWord_of_lt
#print axioms Air.PrivateSpendM2V2.carry2_exact
#print axioms Air.PrivateSpendM2V2.carry3_extract
#print axioms Air.PrivateSpendM2V2.mkRow_comp
#print axioms Air.PrivateSpendM2V2.mkRow_local
#print axioms Air.PrivateSpendM2V2.mkRow_eta
#print axioms Air.PrivateSpendM2V2.evalRowCoordsV2_comp
#print axioms Air.PrivateSpendM2V2.evalRowCoordsV2_local
#print axioms Air.PrivateSpendM2V2.m2V2AirConstraints_length
#print axioms Air.PrivateSpendM2V2.evalM2V2Air_zero_of_satisfied
#print axioms Air.PrivateSpendM2V2.evalTableSlot_bools
#print axioms Air.PrivateSpendM2V2.m2V2Slot_mkRow
#print axioms Air.PrivateSpendM2V2.m2V2ActiveSlot_zero_on_table
#print axioms Air.PrivateSpendM2V2.logup_exists_nonunit_writer
#print axioms Air.PrivateSpendM2V2.logup_xor6_valid
#print axioms Air.PrivateSpendM2V2.logup_xor7_valid
#print axioms Air.PrivateSpendM2V2.logup_state_read_eq
#print axioms Air.PrivateSpendM2V2.logup_dir_const
#print axioms Air.PrivateSpendM2V2.logup_msg_read_eq
#print axioms Air.PrivateSpendM2V2.g_row_computes_blake3G
#print axioms Air.PrivateSpendM2V2.comp_computes_blake3Compress
#print axioms Air.PrivateSpendM2V2.m2_v2_air_sound
#print axioms Air.PrivateSpendM2V2.m2_v2_air_sound_t0
#print axioms Air.PrivateSpendM2V2.m2_v2_air_complete
#print axioms Air.PrivateSpendM2V2.m2_v2_air_complete_t0

-- =============================================================================
-- Air.PrivateSpendPlonky3D28 (exported theorems)
-- =============================================================================
#print axioms Air.PrivateSpendPlonky3D28.p3d28DomainGen_mul_inv
#print axioms Air.PrivateSpendPlonky3D28.p3d28DomainGen_pow32
#print axioms Air.PrivateSpendPlonky3D28.p3d28DomainGen_pow512
#print axioms Air.PrivateSpendPlonky3D28.p3d28DomainGen_pow1024
#print axioms Air.PrivateSpendPlonky3D28.p3d28DomainGen_pow1023
#print axioms Air.PrivateSpendPlonky3D28.p3d28_1024_ne_zero
#print axioms Air.PrivateSpendPlonky3D28.p3d28_1024g_ne_zero
#print axioms Air.PrivateSpendPlonky3D28.p3d28DomainSelTrans_ne_zero
#print axioms Air.PrivateSpendPlonky3D28.p3d28DomainSelTrans_last
#print axioms Air.PrivateSpendPlonky3D28.p3d28MeRow_eq_me
#print axioms Air.PrivateSpendPlonky3D28.p3d28MiRow_eq_mi
#print axioms Air.PrivateSpendPlonky3D28.p3d28Air1ConstraintsScaled_eq_map_mul
#print axioms Air.PrivateSpendPlonky3D28.p3d28Air1ConstraintsScaled_one
#print axioms Air.PrivateSpendPlonky3D28.p3d28Air0Constraints_length
#print axioms Air.PrivateSpendPlonky3D28.p3d28Air1Constraints_length
#print axioms Air.PrivateSpendPlonky3D28.p3d28Air1ConstraintsScaled_length
#print axioms Air.PrivateSpendPlonky3D28.p3d28AirConstraints_length
#print axioms Air.PrivateSpendPlonky3D28.p3d28AirSatisfied_iff_air0_air1
#print axioms Air.PrivateSpendPlonky3D28.p3d28Air1_domainSel_iff_boolSel
#print axioms Air.PrivateSpendPlonky3D28.p3d28_slot_poseidon2
#print axioms Air.PrivateSpendPlonky3D28.p3d28_z_eq
#print axioms Air.PrivateSpendPlonky3D28.p3d28_air_sound
#print axioms Air.PrivateSpendPlonky3D28.p3d28_air_sound_t0
#print axioms Air.PrivateSpendPlonky3D28.p3d28_air_complete
#print axioms Air.PrivateSpendPlonky3D28.p3d28_trace_uniquely_determined
