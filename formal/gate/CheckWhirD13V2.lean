import LockedSpec
import WhirD13V2AirBridge
import CashVM.WhirD13V2Cert
import CashVM.WhirD13V2Sound
import CashVM.WhirD13V2CostBound
import VerifierSoundness.WhirM1D13

/-!
# CheckWhirD13V2 — Immutable Harness-Import Comparator for `whir-m1-d13-v2`

This file is the **`zk.golf` / `sig.golf` / `MathArena`-style immutable gate comparator**.
It hardcodes the exact cryptographic target parameters of shipped `whir-m1-d13-v2`
(`70 B` `R.hex`, `9,528 B` `blob1.hex`, literal SHA-256 `codeHash`, `4` inputs,
dual-shard pad targets `4800 B` / `4352 B`) and explicitly proves the `Prop`-valued
`LockedSpec.VerifierCertificate` + `LockedSpec.SoundnessCertificate` theorems against
`CashVM.WhirD13V2Cert` and `VerifierSoundness.WhirM1D13`.

The CI gate script (`verify-lean-gate.sh`) runs `lake env lean CheckWhirD13V2.lean`
and asserts that EVERY `#print axioms` line below contains ONLY standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound` — or no axioms).
-/

namespace GateCheck

open CashVM
open CashVM.HoareSound
open CashVM.WhirD13Bytes
open CashVM.WhirD13V2Bytes
open CashVM.WhirD13V2Cert
open CashVM.WhirD13V2Sound
open CashVM.AbsCost
open CashVM.WhirD13V2CostBound
open VerifierSoundness.WhirM1D13
open WhirD13V2AirBridge

/-- Hardcoded immutable SHA-256 of shipped `whir-m1-d13-v2/code/blob1.hex` (`9,528 B`):
    `157cdeae7401ce0dc93b9042dfa730b70b2dbeb06f2e19a780a847331f0e6f26`. -/
def lockedWhirD13v2CodeHash : ByteArray :=
  ByteArray.mk #[0x15, 0x7c, 0xde, 0xae, 0x74, 0x01, 0xce, 0x0d,
                 0xc9, 0x3b, 0x90, 0x42, 0xdf, 0xa7, 0x30, 0xb7,
                 0x0b, 0x2d, 0xbe, 0xb0, 0x6f, 0x2e, 0x19, 0xa7,
                 0x80, 0xa8, 0x47, 0x33, 0x1f, 0x0e, 0x6f, 0x26]

/-- Locked target sizes & SHA-256 digest match check. -/
theorem whirD13v2_locked_artifacts :
    whirD13v2_R.size = 70 ∧
    whirD13v2_blob1.size = 9528 ∧
    Sha256.sha256 whirD13v2_blob1 = lockedWhirD13v2CodeHash := by
  refine ⟨whirD13v2_R_size, whirD13v2_blob1_size, ?_⟩
  rw [whirD13v2_sha256_blob1]
  decide

/-- Concrete witness record for shipped `whir-m1-d13-v2`. -/
def whirD13v2_artifacts : LockedSpec.VerifierArtifacts where
  rBytes := whirD13v2_R
  rOps := whirD13v2_R_ops
  blob1Bytes := whirD13v2_blob1
  blob1Ops := whirD13v2_blob1_ops
  installedFnTable := whirD13v2_fnTable
  roleBodyOf := v2ExpectedRoleBody
  blob1PushPrefix := ByteArray.mk #[0x4d, 0x38, 0x25]
  dispatchSteps := 414
  blob1ReturnIp := 354
  rReturnIp := 33
  unpF_id := ByteArray.mk #[0x60]
  unpF_body := v2FnBody_96
  unpF_ops := v2FnOps_96
  unpF_minFuel := 11
  unpEF_id := ByteArray.mk #[0x05]
  unpEF_body := v2FnBody_5
  unpEF_ops := v2FnOps_5
  unpEF_minFuel := 24
  zeroPad_len := 23
  zeroPad_ops := v2RoleT0_zeroPad_ops
  zeroPad_minFuel := 19
  chkPow_id := ByteArray.mk #[0x5c]
  chkPow_body := v2FnBody_92
  chkPow_ops := v2FnOps_92
  chkPow_minFuel := 18
  ctxLoop_start := 29
  ctxLoop_end := 82
  ctxLoop_ops := CashVM.WhirD13Cert.roleHead_ctx_ops
  roleHead_ops := v2FnOps_60
  roleCode_ops := v2FnOps_61
  roleT0_ops := v2FnOps_62
  evalAir_id := ByteArray.mk #[0x71]
  evalAir_body := v2FnBody_113
  evalAir_ops := v2FnOps_113
  merklePruned_id := ByteArray.mk #[0x63]
  merklePruned_body := v2FnBody_99
  merklePruned_ops := v2FnOps_99
  foldT0BaseK6_id := ByteArray.mk #[0x66]
  foldT0BaseK6_body := v2FnBody_102
  foldT0BaseK6_ops := v2FnOps_102

/-- Explicit `LockedSpec.VerifierCertificate` theorem for shipped `whir-m1-d13-v2`! -/
theorem whirD13v2_verified_cert :
    LockedSpec.VerifierCertificate
      whirD13v2_R
      whirD13v2_blob1
      lockedWhirD13v2CodeHash
      4
      (fun idx => if idx = 2 then 4800 else 4352)
      (by omega)
      whirD13v2_artifacts := by
  refine
    { r_exact := rfl
      r_decodes := whirD13v2_decode_R
      blob1_exact := rfl
      codeHash_exact := whirD13v2_locked_artifacts.2.2
      blob1_decodes := whirD13v2_decode_blob1
      covenant_pinning := ?_
      n_input_dispatch := ?_
      unpF_registered := rfl
      unpF_decodes := decode_v2FnBody_96
      unpF_canonical_iff := ?_
      unpEF_registered := rfl
      unpEF_decodes := decode_v2FnBody_5
      unpEF_canonical_iff := ?_
      zeroPad_decodes := decode_v2RoleT0_zeroPad
      zeroPad_nonmalleable_iff := ?_
      chkPow_registered := rfl
      chkPow_decodes := decode_v2FnBody_92
      chkPow_iff := ?_
      ctxLoop_decodes := decode_v2RoleHead_ctx
      ctxLoop_spec := cert_v2_roleHead_CTX_loop
      roleHead_decodes := decode_v2FnBody_60
      roleHead_spec := cert_v2_fn60_ROLE_HEAD
      roleCode_decodes := decode_v2FnBody_61
      roleCode_spec := cert_v2_fn61_ROLE_CODE
      roleT0_in2_decodes := decode_v2FnBody_62
      roleT0_in3_decodes := decode_v2FnBody_62
      roleT0_spec := cert_v2_fn62_ROLE_T0
      evalAir_registered := v2FnLookup_113
      evalAir_decodes := decode_v2FnBody_113
      evalAir_spec := cert_v2_fn113_EVAL_AIR
      merklePruned_registered := v2FnLookup_99
      merklePruned_decodes := decode_v2FnBody_99
      merklePruned_spec := cert_v2_fn99_MERKLE_PRUNED
      foldT0BaseK6_registered := v2FnLookup_102
      foldT0BaseK6_decodes := decode_v2FnBody_102
      foldT0BaseK6_spec := cert_v2_fn102_FOLD_T0_BASE_K6 }
  · intro tx cfg fuel hcfg hpos hlock0 hacc
    have hb := whirD13v2_R_e2e_pinning tx cfg fuel hcfg hpos hlock0 hacc
    rcases hb with ⟨hN4, hSrc4, hAllR, inp1, codeBlob, hIn1, _, _, _, _, hHash⟩
    have hCodeEq : whirD13v2_codeHash = lockedWhirD13v2CodeHash := by decide
    exact ⟨hN4, hSrc4, hAllR, inp1, codeBlob, hIn1, by rw [← hCodeEq]; exact hHash⟩
  · intro tx inputIdx cfg hcfg sk roleOps u1Tail hN4 hSrc4 hidx hAllR hU1 hU1Sz hdecRole
    exact whirD13v2_R_e2e_dispatch tx inputIdx cfg hcfg sk roleOps hN4 hSrc4 hidx hAllR u1Tail hU1 hU1Sz hdecRole
  · intro tx idx cfg hcfg fnTail bs hbsSz rest fuel hfuel
    exact cert_v2_fn96_UNP_F_iff tx idx cfg hcfg (whirD13v2_fnTable ++ fnTail) ⟨fnTail, rfl⟩ bs hbsSz rest fuel hfuel
  · intro bs rest tx idx cfg hcfg hsz fuel hfuel
    exact cert_v2_fn5_UNP_EF_iff bs rest tx idx cfg hcfg hsz fuel hfuel
  · intro tx idx hidx cfg hcfg pad sibs x hsibsSz fuel hfuel
    exact cert_v2_roleT0_checked_zero_pad_iff tx idx hidx cfg hcfg pad sibs x hsibsSz fuel hfuel
  · intro tx idx cfg hcfg fnTail nonce state hstSz hnoSz bound hbdFit rest fuel hfuel
    exact cert_v2_fn92_CHK_POW_iff tx idx cfg hcfg (whirD13v2_fnTable ++ fnTail) ⟨fnTail, rfl⟩
      nonce state hstSz hnoSz bound hbdFit rest fuel hfuel

/-- Explicit `LockedSpec.SoundnessCertificate` theorem for shipped `whir-m1-d13-v2`! -/
theorem whirD13v2_soundness_cert : LockedSpec.SoundnessCertificate :=
  { std_per_round_ge_128 := whir_m1_d13_v2_soundness_and_zk.1
    std_union11_ge_128 := whir_m1_d13_v2_soundness_and_zk.2.2.1
    std_full_multistep_ge_128 := whir_m1_d13_v2_soundness_and_zk.2.2.2.2.2.1
    cons_per_round_ge_128 := whir_m1_d13_v2_soundness_and_zk.2.2.2.2.2.2.2.1
    zk_b1_rank := whir_m1_d13_v2_soundness_and_zk.2.2.2.2.2.2.2.2.2.2.1
    zk_b2_hiding := whir_m1_d13_v2_soundness_and_zk.2.2.2.2.2.2.2.2.2.2.2.1
    zk_b3_salt := whir_m1_d13_v2_soundness_and_zk.2.2.2.2.2.2.2.2.2.2.2.2 }

/-- **End-to-End Deployed-Bytecode AIR-to-Statement Bridge Theorem for Shipped `whir-m1-d13-v2`:**
    Combines locked `R.hex` + `blob1.hex` SHA-256 artifacts, `whirD13v2_deployed_blob1_installs_evalAir`,
    and `whirD13v2_deployed_bytecode_implies_m1_valid` to prove that deployed `v2FnOps_113` (`EVAL_AIR`)
    evaluating to `(0, 0, 0)` across all `32 × 3 = 96` active rows and `109` distinct base-field
    challenges implies `Air.PrivateSpendM1.M1Valid Air.PrivateSpendM1.ROOT_T0 (decodeNf4 nf)`! -/
theorem whirD13v2_e2e_air_bridge :
    (whirD13v2_R.size = 70 ∧ whirD13v2_blob1.size = 9528 ∧
     Sha256.sha256 whirD13v2_blob1 = lockedWhirD13v2CodeHash) ∧
    (∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : Hoare.OkCfg cfg)
       (fn : List (ByteArray × ByteArray)) (_htbl : HasWhirD13V2Table fn)
       (nf : ByteArray) (_hnfSz : nf.size = 32)
       (_hnfC : ∀ j < 4, CashVM.decodeNatLE (nf.extract (8 * j) (8 * (j + 1))).data.toList < PNat)
       (tr : Fin 3 → Fin 32 → Fin 32 → Air.Fp),
       (∀ (slot : Fin 32) (phase : Fin 3) (a : Air.Fp), a ∈ evalPoints109 →
         Hoare.RunsTo 31844
           { ops := v2FnOps_113, ip := 0, codeSep := 0,
             stack := encodeScriptNum (MiniVmV3AirBridge.liftFp a).c2 ::
                      encodeScriptNum (MiniVmV3AirBridge.liftFp a).c1 ::
                      encodeScriptNum (MiniVmV3AirBridge.liftFp a).c0 ::
                      nf :: MiniVmV3AirBridge.encodeFpVec (Air.PrivateSpendM1.m1NextRow tr phase slot) ::
                      MiniVmV3AirBridge.encodeFpVec (tr phase slot) :: encodeM1RowCoord slot phase :: [],
             altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
           { ops := v2FnOps_113, ip := v2FnOps_113.size, codeSep := 0,
             stack := encodeScriptNum 0 :: encodeScriptNum 0 :: encodeScriptNum 0 :: [],
             altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) →
       Air.PrivateSpendM1.M1Valid Air.PrivateSpendM1.ROOT_T0 (decodeNf4 nf)) :=
  ⟨whirD13v2_locked_artifacts, whirD13v2_deployed_bytecode_implies_m1_valid⟩

-- ============================================================
-- Immutable Gate Axiom Audits (parsed & enforced by verify-lean-gate.sh)
-- ============================================================
#print axioms whirD13v2_locked_artifacts
#print axioms whirD13v2_verified_cert
#print axioms whirD13v2_soundness_cert
#print axioms whirD13v2_e2e_air_bridge
#print axioms evalAirV2Spec_eq_ef3Horner_m1
#print axioms evalAirV2Spec_liftFp_eq_evalAirV2
#print axioms liftFp_evalShiftT
#print axioms whirD13v2_deployed_blob1_installs_evalAir
#print axioms whirD13v2_deployed_evalAir_ef3_eq_airV2
#print axioms evalPoints109_pairwiseNe
#print axioms whirD13v2_deployed_bytecode_implies_m1_satisfied
#print axioms whirD13v2_deployed_bytecode_implies_m1_valid
#print axioms m1_witness_implies_deployed_evalAir_zero
#print axioms Air.PrivateSpendM1.air_satisfies_implies_m1_valid
#print axioms Air.PrivateSpendM1.air_satisfies_implies_m1_valid_t0
#print axioms Air.PrivateSpendM1.m1_witness_satisfies_air
#print axioms Air.PrivateSpendM1.whir_m1_trace_uniquely_determined
#print axioms whirD13v2_full_116_certification
#print axioms cert_v2_fn60_ROLE_HEAD
#print axioms cert_v2_fn61_ROLE_CODE
#print axioms cert_v2_fn62_ROLE_T0
#print axioms cert_v2_fn113_EVAL_AIR
#print axioms cert_v2_fn99_MERKLE_PRUNED
#print axioms cert_v2_fn102_FOLD_T0_BASE_K6
#print axioms whir_m1_d13_v2_claims_exact
#print axioms whir_m1_d13_v2_published_rbr_full_multistep
-- HoareSound core & shipped `whir-m1-d13-v2` reverse-implication soundness audits
#print axioms runsTo_sound_fwd
#print axioms SafeRunsTo.sound_fwd
#print axioms check_equalVerify_sound
#print axioms check_verify_sound
#print axioms check_numEqualVerify_sound
#print axioms cert_v2_fn99_epilogue_sound
#print axioms cert_v2_fn99_MERKLE_PRUNED_sound
#print axioms cert_v2_fn78_FINAL_CHECK_BIND_sound
#print axioms cert_v2_fn61_header_sound
#print axioms cert_v2_fn61_air_check_sound
#print axioms cert_v2_fn61_w0_check_sound
#print axioms cert_v2_fn62_zeroPad_sound
#print axioms cert_v2_fn62_fold_eval_sound
#print axioms cert_v2_fn60_header_sound
#print axioms cert_v2_fn60_phead_size_sound
#print axioms cert_v2_fn60_whir_final_sound
-- BCH-2026 worst-case op-cost & hash-iteration budget audits for shipped `whir-m1-d13-v2`
#print axioms absStepActive_sound
#print axioms absExecSlice_sound
#print axioms absRun_sound
#print axioms merklePruned_sibs_le_smax
#print axioms shard_slack_mono
#print axioms ctxLoop_cost_le
#print axioms sqzRejection_cost_le
#print axioms v2Blob1InstallMetrics_eq
#print axioms v2Blob1_sha256Iters
#print axioms v2CtxMetricsBound_sound
#print axioms whirD13v2_unlocking_cost_bound
#print axioms whirD13v2_in0_p2pkh1_withinBch2026Budget
#print axioms whirD13v2_in0_head_withinBch2026Budget
#print axioms whirD13v2_in0_standard_corollaries
#print axioms whirD13v2_in1_code_withinBch2026Budget
#print axioms whirD13v2_in2_tree0p0_withinBch2026Budget
#print axioms whirD13v2_in3_tree0p1_withinBch2026Budget
#print axioms whirD13v2_all4_withinBch2026Budget

end GateCheck
