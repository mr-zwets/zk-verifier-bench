import LockedSpec
import CashVM.MiniVmV3Cert
import MiniVmV3AirBridge

/-!
# CheckMiniVmV3 — Immutable Harness-Import Comparator for `minivm-v3`

This file is the immutable gate comparator for shipped **`minivm-v3`**
(`stark/submission/general-program.open-system.bch-2026.128/minivm-v3`,
`36,256 B` total tx, `1` tx, `4` inputs, `9,037 B` deployed bytecode:
`70 B` `R.hex` + `8,967 B` `blob1.hex`, `90 / 90` `OP_DEFINE` functions = 100.0%).

It hardcodes the exact cryptographic target parameters of shipped `minivm-v3`
(exact byte sizes and literal SHA-256 digests of both `R.hex` and `blob1.hex`,
`4` inputs, dual-shard pad targets `4800 B` / `4352 B`), proves the locked
covenant-pinning (`LockedSpec.LockedCrossInputBinding 4`), 4-input dispatch
(`RunsTo 336`), all 5 bidirectional `iff` security theorems (`UNP_F`, `UNP_EF`,
`ROLE_T0` dual-shard zero-pad, `CHK_POW`, and 512-bit SWAR `progCtlCheck`
enforcing `w_k < 1024 ∧ w_k % 16 ≤ 12` for all 32 program control words),
`ROLE_HEAD` `CTX` loop, 90/90 certification theorems against `CashVM.MiniVmV3Cert`,
and the **end-to-end AIR-to-bytecode bridge** (`miniVmV3_e2e_air_bridge`, connecting
shipped `mv3FnBody_83` `EVAL_AIR` + `mv3DigitLoop_bytes` + `mv3ProgCtlCheck_bytes`
directly to all 84 `Air.MiniVmG1V3` constraints and `G1Run` with exact floor-division
`SHR2`), and runs `#print axioms` on EVERY exported theorem.

The CI gate script (`verify-lean-gate.sh`) runs `lake env lean CheckMiniVmV3.lean`
and asserts that EVERY `#print axioms` line below contains ONLY standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound` — or no axioms).
-/

namespace GateCheckMiniVmV3

open CashVM
open CashVM.Hoare
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes
open CashVM.WhirD13V2Spec
open CashVM.WhirD13V2Cert
open CashVM.WhirM2Blake3SlExec
open CashVM.WhirM2Blake3Spec
open CashVM.MiniVmV3Bytes
open CashVM.MiniVmV3Decode
open CashVM.MiniVmV3Cert
open MiniVmV3AirBridge

/-- Hardcoded immutable SHA-256 of shipped `minivm-v3/code/R.hex` (`70 B`):
    `a632af9f91af5990539ef94e062cccfeb0c1f2781ce2708ad695cb2fea21523d`. -/
def lockedMiniVmV3RHash : ByteArray :=
  ByteArray.mk #[0xa6, 0x32, 0xaf, 0x9f, 0x91, 0xaf, 0x59, 0x90,
                 0x53, 0x9e, 0xf9, 0x4e, 0x06, 0x2c, 0xcc, 0xfe,
                 0xb0, 0xc1, 0xf2, 0x78, 0x1c, 0xe2, 0x70, 0x8a,
                 0xd6, 0x95, 0xcb, 0x2f, 0xea, 0x21, 0x52, 0x3d]

/-- Hardcoded immutable SHA-256 of shipped `minivm-v3/code/blob1.hex` (`8,967 B`):
    `98c5ae714623fb3d7a316f041ee97471beb8ccfac8a5f95abcb2a49ef48bb444`. -/
def lockedMiniVmV3CodeHash : ByteArray :=
  ByteArray.mk #[0x98, 0xc5, 0xae, 0x71, 0x46, 0x23, 0xfb, 0x3d,
                 0x7a, 0x31, 0x6f, 0x04, 0x1e, 0xe9, 0x74, 0x71,
                 0xbe, 0xb8, 0xcc, 0xfa, 0xc8, 0xa5, 0xf9, 0x5a,
                 0xbc, 0xb2, 0xa4, 0x9e, 0xf4, 0x8b, 0xb4, 0x44]

/-- Locked target sizes & SHA-256 digests of BOTH shipped `R.hex` (70 B) and `blob1.hex` (8,967 B). -/
theorem miniVmV3_locked_artifacts :
    miniVmV3_R.size = 70 ∧
    miniVmV3_blob1.size = 8967 ∧
    Sha256.sha256 miniVmV3_R = lockedMiniVmV3RHash ∧
    Sha256.sha256 miniVmV3_blob1 = lockedMiniVmV3CodeHash := by
  refine ⟨miniVmV3_R_size, miniVmV3_blob1_size, ?_, ?_⟩
  · rw [miniVmV3_sha256_R]; decide
  · rw [miniVmV3_sha256_blob1]; decide

/-- Locked 4-input covenant pinning & SHA-256 code-blob authentication check for shipped `minivm-v3`,
    matching `LockedSpec.LockedCrossInputBinding 4`. -/
theorem miniVmV3_covenant_pinning :
    ∀ (tx : Tx) (cfg : VmConfig) (fuel : Nat),
      OkCfg cfg →
      0 < tx.inputs.size →
      (∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = miniVmV3_R) →
      AcceptsTx tx cfg fuel →
      LockedSpec.LockedCrossInputBinding 4 tx miniVmV3_R lockedMiniVmV3CodeHash := by
  intro tx cfg fuel hcfg hpos hlock0 hacc
  have hb := miniVmV3_R_e2e_pinning tx cfg fuel hcfg hpos hlock0 hacc
  rcases hb with ⟨hN4, hSrc4, hAllR, inp1, codeBlob, hIn1, _, _, _, _, hHash⟩
  have hCodeEq : miniVmV3_codeHash = lockedMiniVmV3CodeHash := by decide
  exact ⟨hN4, hSrc4, hAllR, inp1, codeBlob, hIn1, by rw [← hCodeEq]; exact hHash⟩

/-- Explicit end-to-end locked verifier certificate for shipped `minivm-v3` (90 / 90 functions, 9,037 / 9,037 B):
    locks exact artifact sizes & SHA-256 digests, `R.hex` & `blob1.hex` decoding, 4-input covenant
    pinning, 4-input role dispatch (`RunsTo 336`), all 5 bidirectional `iff`s (`UNP_F`, `UNP_EF`,
    `ROLE_T0` dual-shard zero-pad, `CHK_POW`, and 512-bit SWAR `progCtlCheck`), `ROLE_HEAD` `CTX` loop,
    and all top-level roles & orchestrators (`ROLE_HEAD`, `ROLE_CODE`, `ROLE_T0`, `EVAL_AIR`, `EVAL_W0`). -/
theorem miniVmV3_verified_cert :
    (miniVmV3_R.size = 70 ∧ miniVmV3_blob1.size = 8967 ∧
     Sha256.sha256 miniVmV3_R = lockedMiniVmV3RHash ∧
     Sha256.sha256 miniVmV3_blob1 = lockedMiniVmV3CodeHash) ∧
    (∀ (tx : Tx) (cfg : VmConfig) (fuel : Nat),
       OkCfg cfg → 0 < tx.inputs.size →
       (∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = miniVmV3_R) →
       AcceptsTx tx cfg fuel →
       LockedSpec.LockedCrossInputBinding 4 tx miniVmV3_R lockedMiniVmV3CodeHash) ∧
    (∀ (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (sk : List ByteArray) (roleOps : Array Opcode)
       (hN4 : tx.inputs.size = 4) (hSrc4 : tx.sourceOutputs.size = 4) (_hidx : inputIdx < 4)
       (_hAllR : ∀ k : Nat, (hk : k < 4) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = miniVmV3_R)
       (u1Tail : ByteArray),
       (tx.inputs[1]'(by omega)).unlockingBytecode = ByteArray.mk #[0x4d, 0x07, 0x23] ++ miniVmV3_blob1 ++ u1Tail →
       (tx.inputs[1]'(by omega)).unlockingBytecode.size ≤ 10000 →
       decodeBytecode (mv3ExpectedRoleBody inputIdx) = some roleOps →
       RunsTo 336
         { ops := miniVmV3_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
           controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
         { ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := [],
           controlStack := [
             .callFrame miniVmV3_blob1_ops 276 0,
             .callFrame miniVmV3_R_ops 33 0
           ],
           fnTable := miniVmV3_fnTable ++ [(ByteArray.mk #[0x81], miniVmV3_blob1)],
           tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }) ∧
    (∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (fn : List (ByteArray × ByteArray)) (_htbl : HasMiniVmV3Table fn)
       (bs : ByteArray) (_hbsSz : bs.size = 8) (rest : List ByteArray) (fuel : Nat) (_hfuel : fuel ≥ 11),
       let st0 : VmState := {
         ops := mv3FnOps_41, ip := 0, codeSep := 0, stack := bs :: rest, altStack := [],
         controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
       let fin := runLoop fuel st0
       (fin.error = none ∧ fin.stack = encodeScriptNum (Int.ofNat (decodeNatLE bs.data.toList)) :: rest) ↔
         FpCanon (Int.ofNat (decodeNatLE bs.data.toList))) ∧
    (∀ (bs : ByteArray) (rest : List ByteArray) (tx : Tx) (idx : Nat) (cfg : VmConfig)
       (_hcfg : OkCfg cfg) (_hsz : bs.size = 24) (fuel : Nat) (_hfuel : fuel ≥ 24),
       let e := decodeEF3_24 bs
       let fin := evalOps v2FnOps_5 (bs :: rest) tx idx cfg fuel
       (fin.error = none ∧
        fin.stack = encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: rest) ↔
         e.canonical) ∧
    (∀ (tx : Tx) (idx : Nat) (_hidx : idx ≤ 10000) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (pad sibs x : ByteArray) (_hsibsSz : sibs.size ≤ 10000) (fuel : Nat) (_hfuel : fuel ≥ 19),
       let fin := evalOps v2RoleT0_zeroPad_ops [pad, sibs, x] tx idx cfg fuel
       (fin.error = none ∧ fin.stack = [sibs, x]) ↔ checkedZeroPadSpec (v2RoleT0PadTarget idx) sibs pad) ∧
    (∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (fn : List (ByteArray × ByteArray)) (_htbl : HasMiniVmV3Table fn)
       (nonce state : ByteArray) (_hstSz : state.size ≤ 64) (_hnoSz : nonce.size ≤ 64)
       (bound : Int) (_hbdFit : FitsNum bound) (rest : List ByteArray) (fuel : Nat) (_hfuel : fuel ≥ 18),
       let h := chkPowNext state nonce
       let st0 : VmState := {
         ops := mv3FnOps_48, ip := 0, codeSep := 0,
         stack := encodeScriptNum bound :: nonce :: state :: rest,
         altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
       let fin := runLoop fuel st0
       (fin.error = none ∧ fin.stack = h :: rest) ↔ chkPowValid state nonce bound) ∧
    (∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (ctl : ByteArray) (_hctlSz : ctl.size = 64)
       (rest : List ByteArray) (fuel : Nat) (_hfuel : fuel ≥ 53),
       let fin := evalOps mv3ProgCtlCheck_ops (ctl :: rest) tx idx cfg fuel
       (fin.error = none ∧ fin.stack = rest) ↔ mv3ProgCtlValid ctl) ∧
    (miniVmV3_R.size = 70 ∧ miniVmV3_blob1.size = 8967 ∧
     Sha256.sha256 miniVmV3_R = miniVmV3_RHash ∧
     Sha256.sha256 miniVmV3_blob1 = miniVmV3_codeHash ∧
     decodeBytecode miniVmV3_R = some miniVmV3_R_ops ∧
     decodeBytecode miniVmV3_blob1 = some miniVmV3_blob1_ops ∧
     decodeBytecode mv3FnBody_83 = some mv3FnOps_83 ∧
     decodeBytecode mv3FnBody_85 = some mv3FnOps_85 ∧
     decodeBytecode mv3FnBody_87 = some mv3FnOps_87 ∧
     decodeBytecode mv3FnBody_88 = some mv3FnOps_88 ∧
     decodeBytecode mv3FnBody_89 = some mv3FnOps_89 ∧
     decodeBytecode mv3ProgCtlCheck_bytes = some mv3ProgCtlCheck_ops ∧
     (FnSpec mv3FnOps_83 (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasMiniVmV3Table fn ∧ fnOut = fn ∧
       ∃ fuel, m2ExecCF (mv3OracleL4 fuel) mv3FnOps_83 fuel tx idx sin alt = some (sout, altOut, cost))) ∧
     (FnSpec mv3FnOps_85 (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasMiniVmV3Table fn ∧ fnOut = fn ∧
       ∃ fuel, m2ExecCF (mv3OracleL2 fuel) mv3FnOps_85 fuel tx idx sin alt = some (sout, altOut, cost))) ∧
     (FnSpec mv3FnOps_87 (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasMiniVmV3Table fn ∧ fnOut = fn ∧
       ∃ fuel, m2ExecCF (mv3OracleL3 fuel) mv3FnOps_87 fuel tx idx sin alt = some (sout, altOut, cost))) ∧
     (FnSpec mv3FnOps_88 (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasMiniVmV3Table fn ∧ fnOut = fn ∧
       ∃ fuel, m2ExecCF (mv3OracleL5 fuel) mv3FnOps_88 fuel tx idx sin alt = some (sout, altOut, cost))) ∧
     (FnSpec mv3FnOps_89 (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasMiniVmV3Table fn ∧ fnOut = fn ∧
       ∃ fuel, m2ExecCF (mv3OracleL2 fuel) mv3FnOps_89 fuel tx idx sin alt = some (sout, altOut, cost)))) :=
  ⟨miniVmV3_locked_artifacts,
   miniVmV3_covenant_pinning,
   fun tx inputIdx cfg hcfg sk roleOps hN4 hSrc4 hidx hAllR u1Tail hU1 hU1Sz hdecRole =>
     miniVmV3_R_e2e_dispatch tx inputIdx cfg hcfg sk roleOps hN4 hSrc4 hidx hAllR u1Tail hU1 hU1Sz hdecRole,
   cert_mv3_fn41_UNP_F_iff,
   cert_v2_fn5_UNP_EF_iff,
   cert_mv3_roleT0_checked_zero_pad_iff,
   cert_mv3_fn48_CHK_POW_iff,
   cert_mv3_progCtlCheck_iff,
   miniVmV3_full_90_certification⟩

/-- **End-to-End Locked AIR-to-Bytecode Master Certificate for Shipped `minivm-v3`:**
    Locks the exact `70 B` `R.hex` + `8,967 B` `blob1.hex` SHA-256 digests, 4-input covenant
    pinning, exact EF3 Horner equivalence of deployed `mv3FnOps_83` (`EVAL_AIR`, constraints `0..61`)
    + deployed `mv3DigitLoop_ops` (`ROLE_HEAD` 22-digit loop, constraints `62..83`) against all 84
    `Air.MiniVmG1V3.minivmV3AirConstraints`, and full deployed-bytecode soundness into `G1Run` with
    exact floor-division `SHR2`. -/
theorem miniVmV3_e2e_air_bridge :
    (miniVmV3_R.size = 70 ∧ miniVmV3_blob1.size = 8967 ∧
     Sha256.sha256 miniVmV3_R = lockedMiniVmV3RHash ∧
     Sha256.sha256 miniVmV3_blob1 = lockedMiniVmV3CodeHash) ∧
    (∀ (tx : Tx) (cfg : VmConfig) (fuel : Nat),
       OkCfg cfg → 0 < tx.inputs.size →
       (∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = miniVmV3_R) →
       AcceptsTx tx cfg fuel →
       LockedSpec.LockedCrossInputBinding 4 tx miniVmV3_R lockedMiniVmV3CodeHash) ∧
    (∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (fn : List (ByteArray × ByteArray)) (_htbl : HasMiniVmV3Table fn)
       (prog320 stateIn stateOut : ByteArray)
       (_hsoSz : stateOut.size = 32) (_hsiSz : stateIn.size = 32) (_hprogSz : prog320.size = 320)
       (_hprogImmC : ∀ k < 32, FpCanon (CashVM.MiniVmV2Spec.readU64LEInt prog320 (64 + 8 * k)))
       (_hsiC : ∀ k < 4, FpCanon (CashVM.MiniVmV2Spec.readU64LEInt stateIn (8 * k)))
       (_hsoC : ∀ k < 4, FpCanon (CashVM.MiniVmV2Spec.readU64LEInt stateOut (8 * k)))
       (fuelCtl : Nat) (_hfuelCtl : fuelCtl ≥ 53)
       (_hCtlAccepts :
         let fin := evalOps mv3ProgCtlCheck_ops [prog320.extract 0 64] tx idx cfg fuelCtl
         fin.error = none ∧ fin.stack = [])
       (tr : Fin 64 → Fin 32 → Air.Fp) (dig : Fin 64 → Fin 22 → Air.Fp)
       (_hBytecodeAirZero :
         ∀ (t : Fin 64) (a : Air.Fp), a ∈ evalPoints84 →
           ∃ (air62 : EF3),
             RunsTo 30384
               { ops := mv3FnOps_83, ip := 0, codeSep := 0,
                 stack := encodeScriptNum (liftFp a).c2 :: encodeScriptNum (liftFp a).c1 :: encodeScriptNum (liftFp a).c0 ::
                          stateOut :: stateIn :: prog320 :: encodeFpVec (dig t) :: encodeFpVec (tr t) ::
                          encodeFpVec (Air.MiniVmG1.nextRow tr t) :: encodeRowCoord7 t :: [],
                 altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
               { ops := mv3FnOps_83, ip := mv3FnOps_83.size, codeSep := 0,
                 stack := encodeScriptNum air62.c2 :: encodeScriptNum air62.c1 :: encodeScriptNum air62.c0 :: [],
                 altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } ∧
             RunsTo 4704
               { ops := mv3DigitLoop_ops, ip := 0, codeSep := 0,
                 stack := encodeEF3_24 air62 :: encodeFpVec (dig t) ::
                          encodeScriptNum (colsk (liftFp a)).2.2 :: encodeScriptNum (colsk (liftFp a)).2.1 ::
                          encodeScriptNum (colsk (liftFp a)).1 :: [],
                 altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
               { ops := mv3DigitLoop_ops, ip := mv3DigitLoop_ops.size, codeSep := 0,
                 stack := encodeScriptNum 0 ::
                          encodeScriptNum (colsk (liftFp a)).2.2 :: encodeScriptNum (colsk (liftFp a)).2.1 ::
                          encodeScriptNum (colsk (liftFp a)).1 :: [],
                 altStack := ((((List.finRange 22).map (dig t)).map liftFp).reverse.map (fun x => encodeScriptNum (pack17 x))),
                 controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }),
       Air.MiniVmG1.G1ProgValid (decodeG1Prog prog320) ∧
       ∃ wits : List Air.Fp,
         Air.MiniVmG1.G1Run (decodeG1Prog prog320) (decodeState4 stateIn) (decodeState4 stateOut) wits) :=
  ⟨miniVmV3_locked_artifacts,
   miniVmV3_covenant_pinning,
   minivmV3_deployed_bytecode_implies_g1_run⟩

-- ============================================================
-- Immutable Gate Axiom Audits (parsed & enforced by verify-lean-gate.sh)
-- Every exported `minivm-v3` theorem (pinning, dispatch, all 5 bidirectional
-- iffs including 512-bit SWAR `progCtlCheck`, CTX loop, summary,
-- ALL 90/90 `OP_DEFINE` functions `fn0`..`fn89`, AND the end-to-end
-- deployed-bytecode → `Air.MiniVmG1V3` → `G1Run` AIR bridge).
-- ============================================================
#print axioms miniVmV3_locked_artifacts
#print axioms miniVmV3_covenant_pinning
#print axioms miniVmV3_verified_cert
#print axioms miniVmV3_e2e_air_bridge
#print axioms decode_mv3DigitLoop
#print axioms cert_mv3_digitLoop
#print axioms cert_mv3_fn83_EVAL_AIR
#print axioms cert_mv3_evalAir_and_digitLoop
#print axioms g1ProgValid_of_mv3ProgCtlValid
#print axioms liftFp_minivmV3Air62Constraints_eq
#print axioms liftFp_minivmV3AirConstraints_eq
#print axioms minivmV3_deployed_evalAir_digitLoop_ef3_eq_airV3
#print axioms hornerFp_all_zero_of_roots
#print axioms evalPoints84_pairwiseNe
#print axioms minivmV3_deployed_bytecode_implies_g1_run
#print axioms Air.MiniVmG1V3.shr2_v3_exact
#print axioms Air.MiniVmG1V3.v3_air_implies_g1_run
#print axioms Air.MiniVmG1V3.g1_run_satisfies_v3_air
#print axioms miniVmV3_shipped_certification_summary
#print axioms miniVmV3_full_90_certification
#print axioms miniVmV3_R_size
#print axioms miniVmV3_blob1_size
#print axioms miniVmV3_sha256_R
#print axioms miniVmV3_sha256_blob1
#print axioms miniVmV3_decode_R
#print axioms miniVmV3_decode_blob1
#print axioms miniVmV3_R_e2e_pinning
#print axioms miniVmV3_blob1_install_table
#print axioms miniVmV3_blob1_dispatch
#print axioms miniVmV3_R_e2e_dispatch
#print axioms decode_mv3ProgCtlCheck
#print axioms cert_mv3_progCtlCheck_iff
#print axioms decode_mv3RoleT0_zeroPad
#print axioms cert_mv3_roleT0_checked_zero_pad_iff
#print axioms decode_mv3RoleHead_ctx
#print axioms cert_mv3_fn87_CTX_loop
#print axioms cert_mv3_fn41_UNP_F_iff
#print axioms cert_mv3_fn48_CHK_POW_iff
#print axioms mv3OracleL0_sound
#print axioms mv3OracleL1_sound
#print axioms mv3OracleL2_sound
#print axioms mv3OracleL3_sound
#print axioms mv3OracleL4_sound
#print axioms mv3OracleL5_sound
#print axioms cert_mv3_fn0
#print axioms cert_mv3_fn1
#print axioms cert_mv3_fn2
#print axioms cert_mv3_fn3
#print axioms cert_mv3_fn4
#print axioms cert_mv3_fn5
#print axioms cert_mv3_fn6
#print axioms cert_mv3_fn7
#print axioms cert_mv3_fn8
#print axioms cert_mv3_fn9
#print axioms cert_mv3_fn10
#print axioms cert_mv3_fn11
#print axioms cert_mv3_fn12
#print axioms cert_mv3_fn13
#print axioms cert_mv3_fn14
#print axioms cert_mv3_fn15
#print axioms cert_mv3_fn16
#print axioms cert_mv3_fn17
#print axioms cert_mv3_fn18
#print axioms cert_mv3_fn19
#print axioms cert_mv3_fn20
#print axioms cert_mv3_fn21
#print axioms cert_mv3_fn22
#print axioms cert_mv3_fn23
#print axioms cert_mv3_fn24
#print axioms cert_mv3_fn25
#print axioms cert_mv3_fn26
#print axioms cert_mv3_fn27
#print axioms cert_mv3_fn28
#print axioms cert_mv3_fn29
#print axioms cert_mv3_fn30
#print axioms cert_mv3_fn31
#print axioms cert_mv3_fn32
#print axioms cert_mv3_fn33
#print axioms cert_mv3_fn34
#print axioms cert_mv3_fn35
#print axioms cert_mv3_fn36
#print axioms cert_mv3_fn37
#print axioms cert_mv3_fn38
#print axioms cert_mv3_fn39
#print axioms cert_mv3_fn40
#print axioms cert_mv3_fn41
#print axioms cert_mv3_fn42
#print axioms cert_mv3_fn43
#print axioms cert_mv3_fn44
#print axioms cert_mv3_fn45
#print axioms cert_mv3_fn46
#print axioms cert_mv3_fn47
#print axioms cert_mv3_fn48
#print axioms cert_mv3_fn49
#print axioms cert_mv3_fn50
#print axioms cert_mv3_fn51
#print axioms cert_mv3_fn52
#print axioms cert_mv3_fn53
#print axioms cert_mv3_fn54
#print axioms cert_mv3_fn55
#print axioms cert_mv3_fn56
#print axioms cert_mv3_fn57
#print axioms cert_mv3_fn58
#print axioms cert_mv3_fn59
#print axioms cert_mv3_fn60
#print axioms cert_mv3_fn61
#print axioms cert_mv3_fn62
#print axioms cert_mv3_fn63
#print axioms cert_mv3_fn64
#print axioms cert_mv3_fn65
#print axioms cert_mv3_fn66
#print axioms cert_mv3_fn67
#print axioms cert_mv3_fn68
#print axioms cert_mv3_fn69
#print axioms cert_mv3_fn70
#print axioms cert_mv3_fn71
#print axioms cert_mv3_fn72
#print axioms cert_mv3_fn73
#print axioms cert_mv3_fn74
#print axioms cert_mv3_fn75
#print axioms cert_mv3_fn76
#print axioms cert_mv3_fn77
#print axioms cert_mv3_fn78
#print axioms cert_mv3_fn79
#print axioms cert_mv3_fn80
#print axioms cert_mv3_fn81
#print axioms cert_mv3_fn82
#print axioms cert_mv3_fn83
#print axioms cert_mv3_fn84
#print axioms cert_mv3_fn85
#print axioms cert_mv3_fn86
#print axioms cert_mv3_fn87
#print axioms cert_mv3_fn88
#print axioms cert_mv3_fn89

end GateCheckMiniVmV3
