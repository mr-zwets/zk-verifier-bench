import CashVM

open CashVM CashVM.WhirLayer2 CashVM.Groth16Calibration CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert CashVM.WhirD13V2Bytes CashVM.WhirD13V2Cert CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec CashVM.MiniVmV2Cert CashVM.Plonky3D28Bytes CashVM.Plonky3D28Spec CashVM.Plonky3D28Decode CashVM.Plonky3D28Cert

-- ============================================================
-- CashVM Layer 2 & Frontier 1 (`whir-m1-d13` + `whir-m1-d13-v2`) Axiom Audit
-- Every theorem below MUST depend ONLY on standard Lean axioms
-- (`propext`, `Classical.choice`, `Quot.sound` — or no axioms).
-- ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO custom axioms.
-- ============================================================

-- 0. Shipped `whir-m1-d13-v2` (35,925 B, 4 inputs, 116 `OP_DEFINE`s): Pinning, Decode, Dispatch
#print axioms whirD13v2_sha256_blob1
#print axioms whirD13v2_decode_R
#print axioms whirD13v2_decode_blob1
#print axioms whirD13v2_R_e2e_pinning
#print axioms whirD13v2_blob1_install_table
#print axioms whirD13v2_blob1_dispatch
#print axioms whirD13v2_R_e2e_dispatch
#print axioms whirD13v2_shipped_certification_summary

-- 0a. `whir-m1-d13-v2` Base & Introspection (21 full `OP_DEFINE` functions + `UNP_F`/`CHK_POW` iff)
#print axioms cert_v2_fn22_P_CONST
#print axioms cert_v2_fn17_P_PK
#print axioms cert_v2_fn18_DUP3_TOP
#print axioms cert_v2_fn33_SLICE_24
#print axioms cert_v2_fn35_SLICE_168
#print axioms cert_v2_fn66_OBS
#print axioms cert_v2_fn7_UNP_U64_RAW
#print axioms cert_v2_fn96_UNP_F
#print axioms cert_v2_fn96_UNP_F_iff
#print axioms cert_v2_fn92_CHK_POW
#print axioms cert_v2_fn92_CHK_POW_iff
#print axioms cert_v2_fn28_SHL_136
#print axioms cert_v2_fn14_SPLIT_192
#print axioms cert_v2_fn43_ROLL5_3
#print axioms cert_v2_fn26_ROLL7_3
#print axioms cert_v2_fn44_POP_TAIL_24
#print axioms cert_v2_fn58_DROP_11
#print axioms cert_v2_fn72_ALT_SWAP_DROP8
#print axioms cert_v2_fn75_PAD9_CAT_SWAP
#print axioms cert_v2_fn63_UNP_3X_U64_ALT
#print axioms cert_v2_fn70_READ_HEAD_EVAL_SLICE
#print axioms cert_v2_fn85_READ_IN1_AUX48
#print axioms cert_v2_fn86_READ_HEAD_SHARED

-- 0b. `whir-m1-d13-v2` Arithmetic, Packing & Kronecker Core (30 full `OP_DEFINE` functions + `UNP_EF` iff)
#print axioms cert_v2_fn1_ADDE
#print axioms cert_v2_fn8_SUBE
#print axioms cert_v2_fn31_MULF
#print axioms cert_v2_fn6_CANON17
#print axioms cert_v2_fn40_MULE_PK
#print axioms cert_v2_fn19_MUL_COL17_PK
#print axioms cert_v2_fn100_MUL_COL17_CANON
#print axioms cert_v2_fn38_MK_POW_ENTRY
#print axioms cert_v2_fn4_UNPK_SK
#print axioms cert_v2_fn0_MULE
#print axioms cert_v2_fn30_SQE
#print axioms cert_v2_fn37_MULE_DUP3
#print axioms cert_v2_fn5_UNP_EF
#print axioms cert_v2_fn5_UNP_EF_iff
#print axioms cert_v2_fn2_PK_EF
#print axioms cert_v2_fn12_UNPF_FAST
#print axioms cert_v2_fn16_GET_EF
#print axioms cert_v2_fn3_PICK_GET_EF0
#print axioms cert_v2_fn34_MUL7_MOD_P
#print axioms cert_v2_fn24_ONE_M
#print axioms cert_v2_fn15_PICK0_MULE
#print axioms cert_v2_fn11_GET_EF_MULE
#print axioms cert_v2_fn20_PICK0_SUBE
#print axioms cert_v2_fn21_GET_ONE_M_MULE
#print axioms cert_v2_fn25_PICK_OFF72_MULE
#print axioms cert_v2_fn49_SWAP_PK24_TO_17
#print axioms cert_v2_fn50_PK24_TO_17_ALT
#print axioms cert_v2_fn39_MUL_MOD_P_STEP
#print axioms cert_v2_fn89_MUL2_MOD_P
#print axioms cert_v2_fn65_MUL_MOD_P_5X
#print axioms cert_v2_fn47_PACK17_HORNER_PART

-- 0c. `whir-m1-d13-v2` Kronecker, S-box, MDS & Lagrange (24 full `OP_DEFINE` functions)
#print axioms cert_v2_fn108_SBOX7_PK
#print axioms cert_v2_fn23_COLSK
#print axioms cert_v2_fn107_EQ_STEP
#print axioms cert_v2_fn69_COLW_STEP
#print axioms cert_v2_fn27_GET_EF_COLW_SQE
#print axioms cert_v2_fn36_DUP3_PK_ALT
#print axioms cert_v2_fn55_SQE_DUP3_PK_ALT
#print axioms cert_v2_fn54_SPLIT_ROLL6_OBS
#print axioms cert_v2_fn64_ADDE_PICK10_OFF48_MULE
#print axioms cert_v2_fn73_SUBE_COMBO
#print axioms cert_v2_fn77_COMBO_64_16_PICK
#print axioms cert_v2_fn82_SPLIT_PK24_DIFF_P
#print axioms cert_v2_fn83_SPLIT_PAIR_EQ_STEP
#print axioms cert_v2_fn78_FINAL_CHECK_BIND
#print axioms cert_v2_fn29_COL17_ACCUM_DUP3
#print axioms cert_v2_fn71_COL17_ACCUM_2X_ALT
#print axioms cert_v2_fn80_POP24_UNP_COLSK_DUP3
#print axioms cert_v2_fn87_ADD_PICK30_COL17_ALT
#print axioms cert_v2_fn57_M4_LIN_PAIR
#print axioms cert_v2_fn93_M4_PK
#print axioms cert_v2_fn46_ME_LIN_STEP
#print axioms cert_v2_fn67_ME_PK
#print axioms cert_v2_fn56_LIN_SUB_2X
#print axioms cert_v2_fn52_LAGRANGE_LIN

-- 0d. `whir-m1-d13-v2` High-Level Crypto, Loops & Poseidon2 `M_I`/`M8` (21 full `OP_DEFINE` functions)
#print axioms cert_v2_fn98_POW5
#print axioms cert_v2_fn41_SQZ_EF
#print axioms cert_v2_fn45_SQZ_EF_PK_ALT
#print axioms cert_v2_fn79_SWAP_SPLIT24_OBS_SQZ
#print axioms cert_v2_fn42_PK24_TAIL_LOOP
#print axioms cert_v2_fn48_SPLIT192_PK24_LOOP
#print axioms cert_v2_fn32_PK24_HEAD_LOOP
#print axioms cert_v2_fn13_ACCUM_COL17_LOOP
#print axioms cert_v2_fn59_PICK28_3_ACCUM4
#print axioms cert_v2_fn68_ME_AND_ACCUM
#print axioms cert_v2_fn81_EVAL_INV105_PACK
#print axioms cert_v2_fn84_ALT2_UNP_COLSK_ACCUM
#print axioms cert_v2_fn53_EQ_FOLD_LOOP
#print axioms cert_v2_fn74_ALT_DRAIN_SENTINEL
#print axioms cert_v2_fn91_P2_SUM8_DIAG0
#print axioms cert_v2_fn88_P2_DIAG_PART1
#print axioms cert_v2_fn90_P2_DIAG_PART2
#print axioms cert_v2_fn109_P2_INT_MAT_RAW
#print axioms cert_v2_fn110_P2_INT_MAT_CANON
#print axioms cert_v2_fn94_LAGRANGE_BLOCK
#print axioms cert_v2_fn106_P2_M8_DIFF

-- 0e. `whir-m1-d13-v2` All 20 Orchestrators & Top-Level 4-Input Roles (Completing 116 / 116 = 100.0%!)
#print axioms cert_v2_fn97_MK_POW
#print axioms cert_v2_fn103_PACK_FP
#print axioms cert_v2_fn95_SC_DEG2
#print axioms cert_v2_fn76_SC_DEG2_WRAP
#print axioms cert_v2_fn51_EXPAND_EQ
#print axioms cert_v2_fn104_FINAL_EVAL
#print axioms cert_v2_fn10_PAIRK
#print axioms cert_v2_fn9_QUAD_STEP
#print axioms cert_v2_fn101_T0_FOLD4
#print axioms cert_v2_fn102_FOLD_T0_BASE_K6
#print axioms cert_v2_fn115_EVAL_FINAL_MLE
#print axioms cert_v2_fn105_SQZ_Q_VERIFY
#print axioms cert_v2_fn114_EVAL_W0
#print axioms cert_v2_fn99_MERKLE_PRUNED
#print axioms cert_v2_fn111_SC_DEG8
#print axioms cert_v2_fn112_EVAL_SHIFT_T
#print axioms cert_v2_fn113_EVAL_AIR
#print axioms cert_v2_fn62_ROLE_T0
#print axioms cert_v2_fn61_ROLE_CODE
#print axioms cert_v2_fn60_ROLE_HEAD
#print axioms whirD13v2_full_116_certification

-- 0f. `whir-m1-d13-v2` 4 Extracted Shipped Sub-Kernels
#print axioms cert_v2_roleT0_checked_zero_pad_iff
#print axioms cert_v2_roleHead_CTX_loop
#print axioms cert_v2_merklePruned_climb_loop
#print axioms cert_v2_scDeg2_round_kernel

-- 0g. Shipped `minivm-v2` (8,904 B deployed, 4 inputs, 83 `OP_DEFINE`s = 100.0%): Pinning, Decode, Dispatch, All 83 Functions
#print axioms miniVmV2_R_size
#print axioms miniVmV2_blob1_size
#print axioms miniVmV2_sha256_blob1
#print axioms miniVmV2_decode_R
#print axioms miniVmV2_decode_blob1
#print axioms miniVmV2_R_e2e_pinning
#print axioms miniVmV2_blob1_install_table
#print axioms miniVmV2_blob1_dispatch
#print axioms miniVmV2_R_e2e_dispatch
#print axioms miniVmV2_shipped_certification_summary
#print axioms miniVmV2_full_83_certification
#print axioms cert_mv2_roleT0_checked_zero_pad_iff
#print axioms cert_mv2_roleHead_CTX_loop
#print axioms cert_mv2_fn0_GET_EF
#print axioms cert_mv2_fn1_MULE
#print axioms cert_mv2_fn2_ADDE
#print axioms cert_mv2_fn3_PK_EF
#print axioms cert_mv2_fn4_UNPF_FAST
#print axioms cert_mv2_fn5_SUBE
#print axioms cert_mv2_fn6_ONE_M
#print axioms cert_mv2_fn7_UNP_EF
#print axioms cert_mv2_fn7_UNP_EF_iff
#print axioms cert_mv2_fn8_ACC_STEP
#print axioms cert_mv2_fn9_UNPK_SK
#print axioms cert_mv2_fn10_QUAD_STEP
#print axioms cert_mv2_fn11_MUL_COL17_PK
#print axioms cert_mv2_fn12_PAIRK
#print axioms cert_mv2_fn13_SQE
#print axioms cert_mv2_fn14_UNP_U64_RAW
#print axioms cert_mv2_fn15_P_CONST
#print axioms cert_mv2_fn16_COLSK
#print axioms cert_mv2_fn17_CANON17
#print axioms cert_mv2_fn18_MULF
#print axioms cert_mv2_fn19_SQZ_EF
#print axioms cert_mv2_fn20_COLW_STEP
#print axioms cert_mv2_fn21_SHL_136
#print axioms cert_mv2_fn22_AIR_GET_RES_PICK
#print axioms cert_mv2_fn23_SLICE_24
#print axioms cert_mv2_fn24_MK_POW_ENTRY
#print axioms cert_mv2_fn25_MUL_MOD_P_STEP
#print axioms cert_mv2_fn26_PACK17_HORNER_PART
#print axioms cert_mv2_fn27_ADD_MOD_P_ROT2
#print axioms cert_mv2_fn28_AIR_ACC_ISZOP
#print axioms cert_mv2_fn29_SWAP_PK24_TO_17
#print axioms cert_mv2_fn30_SPLIT_ROLL6_OBS
#print axioms cert_mv2_fn31_UNP_ADD_DUP3_MUL
#print axioms cert_mv2_fn32_AIR_GET_RES_SUB_VALDST
#print axioms cert_mv2_fn33_MUL_MOD_P_5X
#print axioms cert_mv2_fn34_OBS
#print axioms cert_mv2_fn35_EXPAND_EQ
#print axioms cert_mv2_fn36_EQ_STEP
#print axioms cert_mv2_fn37_AIR_BOOL_CHK
#print axioms cert_mv2_fn38_EXPAND_EQ_BYTES
#print axioms cert_mv2_fn39_EQ_FOLD_LOOP
#print axioms cert_mv2_fn40_READ_HEAD_EVAL_SLICE
#print axioms cert_mv2_fn41_CHK_U64_LOOP
#print axioms cert_mv2_fn42_AIR_SUB_IMM_MUL_ADD
#print axioms cert_mv2_fn43_AIR_SUB_VALSRC_MUL_ADD
#print axioms cert_mv2_fn44_ALT_DRAIN_SENTINEL
#print axioms cert_mv2_fn45_SC_DEG2_WRAP
#print axioms cert_mv2_fn46_SWAP_SPLIT24_OBS_SQZ
#print axioms cert_mv2_fn47_UNP_3X_U64_ALT
#print axioms cert_mv2_fn48_SPLIT_PAIR_EQ_STEP
#print axioms cert_mv2_fn49_SPLIT_UNP_MUL_ADD_EQ
#print axioms cert_mv2_fn50_AIR_MUL_ACC_ISOP11_AUX
#print axioms cert_mv2_fn51_ALT2_UNP_COLSK_ACCUM
#print axioms cert_mv2_fn52_READ_IN1_AUX48
#print axioms cert_mv2_fn53_AIR_ACC_OP32
#print axioms cert_mv2_fn54_READ_HEAD_SHARED
#print axioms cert_mv2_fn55_MUL2_MOD_P
#print axioms cert_mv2_fn56_AIR_HORNER_BIT
#print axioms cert_mv2_fn57_AIR_STATE_LOOP
#print axioms cert_mv2_fn58_CHK_POW
#print axioms cert_mv2_fn58_CHK_POW_iff
#print axioms cert_mv2_fn59_P_PK
#print axioms cert_mv2_fn60_ROLE_HEAD
#print axioms cert_mv2_fn61_ROLE_CODE
#print axioms cert_mv2_fn62_ROLE_T0
#print axioms cert_mv2_fn63_PK24_HEAD_LOOP
#print axioms cert_mv2_fn64_DOT_EF_8
#print axioms cert_mv2_fn65_SC_DEG2
#print axioms cert_mv2_fn66_MULE_PK
#print axioms cert_mv2_fn67_UNP_F
#print axioms cert_mv2_fn67_UNP_F_iff
#print axioms cert_mv2_fn68_MK_POW
#print axioms cert_mv2_fn69_POW5
#print axioms cert_mv2_fn70_MERKLE_PRUNED
#print axioms cert_mv2_fn71_MUL_COL17_CANON
#print axioms cert_mv2_fn71_MUL_COL17_CANON_packed
#print axioms cert_mv2_fn72_T0_FOLD4
#print axioms cert_mv2_fn73_FOLD_T0_BASE_K6
#print axioms cert_mv2_fn74_PACK_FP
#print axioms cert_mv2_fn75_FINAL_EVAL
#print axioms cert_mv2_fn76_SQZ_Q_VERIFY
#print axioms cert_mv2_fn77_ACCUM_COL17_LOOP
#print axioms cert_mv2_fn78_SC_DEG8
#print axioms cert_mv2_fn79_EVAL_SHIFT_T
#print axioms cert_mv2_fn80_EVAL_AIR
#print axioms cert_mv2_fn81_EVAL_W0
#print axioms cert_mv2_fn82_EVAL_FINAL_MLE

-- 0c. Shipped `d28-p2-1tx-cap5` (75,297 B, 1 tx, 8 inputs, 8,172 B bytecode, 102/102 `OP_DEFINE`s):
--     Exact Bytecode Pinning, SHA-256 Commitments, Decode, 8-Input Dispatch & ALL 102/102 Functions
#print axioms plonky3D28_R_size
#print axioms plonky3D28_blob1_size
#print axioms plonky3D28_sha256_R
#print axioms plonky3D28_sha256_blob1
#print axioms plonky3D28_sha256_pref
#print axioms plonky3D28_decode_R
#print axioms plonky3D28_decode_blob1
#print axioms plonky3D28_R_run_to_blob1
#print axioms plonky3D28_blob1_install_table
#print axioms plonky3D28_blob1_dispatch
#print axioms plonky3D28_R_e2e_dispatch
#print axioms plonky3D28_R_auth_code
#print axioms plonky3D28_R_e2e_pinning
#print axioms plonky3D28_shipped_certification_summary
#print axioms plonky3D28_full_102_certification
#print axioms cert_p3_fn83_rejects_ge_P
#print axioms cert_p3_fn58_rejects_invalid
#print axioms cert_p3_fn0
#print axioms cert_p3_fn1
#print axioms cert_p3_fn2
#print axioms cert_p3_fn3
#print axioms cert_p3_fn4
#print axioms cert_p3_fn5
#print axioms cert_p3_fn6
#print axioms cert_p3_fn7
#print axioms cert_p3_fn8
#print axioms cert_p3_fn9
#print axioms cert_p3_fn10
#print axioms cert_p3_fn11
#print axioms cert_p3_fn12
#print axioms cert_p3_fn13
#print axioms cert_p3_fn14
#print axioms cert_p3_fn15
#print axioms cert_p3_fn16
#print axioms cert_p3_fn17
#print axioms cert_p3_fn18
#print axioms cert_p3_fn19
#print axioms cert_p3_fn20
#print axioms cert_p3_fn21
#print axioms cert_p3_fn22
#print axioms cert_p3_fn23
#print axioms cert_p3_fn24
#print axioms cert_p3_fn25
#print axioms cert_p3_fn26
#print axioms cert_p3_fn27
#print axioms cert_p3_fn28
#print axioms cert_p3_fn29
#print axioms cert_p3_fn30
#print axioms cert_p3_fn31
#print axioms cert_p3_fn32
#print axioms cert_p3_fn33
#print axioms cert_p3_fn34
#print axioms cert_p3_fn35
#print axioms cert_p3_fn36
#print axioms cert_p3_fn37
#print axioms cert_p3_fn38
#print axioms cert_p3_fn39
#print axioms cert_p3_fn40
#print axioms cert_p3_fn41
#print axioms cert_p3_fn42
#print axioms cert_p3_fn43
#print axioms cert_p3_fn44
#print axioms cert_p3_fn45
#print axioms cert_p3_fn46
#print axioms cert_p3_fn47
#print axioms cert_p3_fn48
#print axioms cert_p3_fn49
#print axioms cert_p3_fn50
#print axioms cert_p3_fn51
#print axioms cert_p3_fn52
#print axioms cert_p3_fn53
#print axioms cert_p3_fn54
#print axioms cert_p3_fn55
#print axioms cert_p3_fn56
#print axioms cert_p3_fn57
#print axioms cert_p3_fn58
#print axioms cert_p3_fn59
#print axioms cert_p3_fn60
#print axioms cert_p3_fn61
#print axioms cert_p3_fn62
#print axioms cert_p3_fn63
#print axioms cert_p3_fn64
#print axioms cert_p3_fn65
#print axioms cert_p3_fn66
#print axioms cert_p3_fn67
#print axioms cert_p3_fn68
#print axioms cert_p3_fn69
#print axioms cert_p3_fn70
#print axioms cert_p3_fn71
#print axioms cert_p3_fn72
#print axioms cert_p3_fn73
#print axioms cert_p3_fn74
#print axioms cert_p3_fn75
#print axioms cert_p3_fn76
#print axioms cert_p3_fn77
#print axioms cert_p3_fn78
#print axioms cert_p3_fn79
#print axioms cert_p3_fn80
#print axioms cert_p3_fn81
#print axioms cert_p3_fn82
#print axioms cert_p3_fn83
#print axioms cert_p3_fn84
#print axioms cert_p3_fn85
#print axioms cert_p3_fn86
#print axioms cert_p3_fn87
#print axioms cert_p3_fn88
#print axioms cert_p3_fn89
#print axioms cert_p3_fn90
#print axioms cert_p3_fn91
#print axioms cert_p3_fn92
#print axioms cert_p3_fn93
#print axioms cert_p3_fn94
#print axioms cert_p3_fn95
#print axioms cert_p3_fn96
#print axioms cert_p3_fn97
#print axioms cert_p3_fn98
#print axioms cert_p3_fn99
#print axioms cert_p3_fn100
#print axioms cert_p3_fn101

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
