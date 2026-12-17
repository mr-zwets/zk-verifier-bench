import LockedSpec
import CashVM.WhirM2Blake3Cert

/-!
# CheckWhirM2Blake3 — Immutable Harness-Import Comparator for `whir-m2-blake3`

This file is the immutable gate comparator for shipped **`whir-m2-blake3`**
(`stark/submission/private-spend-blake3.open-system.bch-2026.128/whir-m2-blake3`,
`89,161 B` total tx, `1` tx, `11` inputs, `14,798 B` deployed bytecode:
`70 B` `R.hex` + `9,399 B` `blob1.hex` + `5,329 B` `blob2.hex`,
`132 / 132` `OP_DEFINE` functions + `100.0%` `blob2.hex` = 100.0%).

It hardcodes the exact cryptographic target parameters of shipped `whir-m2-blake3`
(exact byte sizes and literal SHA-256 digests of `R.hex`, `blob1.hex`, and `blob2.hex`,
`11` inputs), proves the locked 11-input covenant pinning
(`LockedSpec.LockedCrossInputBinding 11`), 11-input role dispatch (`RunsTo 544`),
all 7 bidirectional `iff` security theorems (`UNP_F`, `UNP_EF`, `UNP_EF_PK17`,
`CHK_POW`, Inputs 4..10 `fn62` checked zero-pad, Input 2 `fn127` 60 B zero-pad +
unconditional `SHA256(blob2)` authentication, Input 3 `fn128` 1,750 B zero-pad),
`blob2.hex` (`EVAL_M2_AIR_AND_LEAF`), and 132/132 role/kernel certification theorems
against `CashVM.WhirM2Blake3Cert`, and runs `#print axioms` on EVERY exported theorem.

The CI gate script (`verify-lean-gate.sh`) runs `lake env lean CheckWhirM2Blake3.lean`
and asserts that EVERY `#print axioms` line below contains ONLY standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound` — or no axioms).
-/

namespace GateCheckWhirM2Blake3

open CashVM
open CashVM.Hoare
open CashVM.WhirLayer2
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Cert
open CashVM.WhirM2Blake3Bytes
open CashVM.WhirM2Blake3Decode
open CashVM.WhirM2Blake3SlExec
open CashVM.WhirM2Blake3Spec
open CashVM.WhirM2Blake3Cert

/-- Hardcoded immutable SHA-256 of shipped `whir-m2-blake3/code/R.hex` (`70 B`):
    `0d5a9f8de9d7a76ca4b5cf59fd7c3794939ef21f1040e3c280db67aa39a18247`. -/
def lockedWhirM2Blake3RHash : ByteArray :=
  ByteArray.mk #[0x0d, 0x5a, 0x9f, 0x8d, 0xe9, 0xd7, 0xa7, 0x6c,
                 0xa4, 0xb5, 0xcf, 0x59, 0xfd, 0x7c, 0x37, 0x94,
                 0x93, 0x9e, 0xf2, 0x1f, 0x10, 0x40, 0xe3, 0xc2,
                 0x80, 0xdb, 0x67, 0xaa, 0x39, 0xa1, 0x82, 0x47]

/-- Hardcoded immutable SHA-256 of shipped `whir-m2-blake3/code/blob1.hex` (`9,399 B`):
    `6d62a4a5e0174d97a8b07fcf1c973e957f003f0996c62e3712d9f17c8caa200a`. -/
def lockedWhirM2Blake3CodeHash : ByteArray :=
  ByteArray.mk #[0x6d, 0x62, 0xa4, 0xa5, 0xe0, 0x17, 0x4d, 0x97,
                 0xa8, 0xb0, 0x7f, 0xcf, 0x1c, 0x97, 0x3e, 0x95,
                 0x7f, 0x00, 0x3f, 0x09, 0x96, 0xc6, 0x2e, 0x37,
                 0x12, 0xd9, 0xf1, 0x7c, 0x8c, 0xaa, 0x20, 0x0a]

/-- Hardcoded immutable SHA-256 of shipped `whir-m2-blake3/code/blob2.hex` (`5,329 B`):
    `4e32c8d5c0bfcc5143dd1de9e7b25077a281a663a635b2201033d226d4390003`. -/
def lockedWhirM2Blake3Blob2Hash : ByteArray :=
  ByteArray.mk #[0x4e, 0x32, 0xc8, 0xd5, 0xc0, 0xbf, 0xcc, 0x51,
                 0x43, 0xdd, 0x1d, 0xe9, 0xe7, 0xb2, 0x50, 0x77,
                 0xa2, 0x81, 0xa6, 0x63, 0xa6, 0x35, 0xb2, 0x20,
                 0x10, 0x33, 0xd2, 0x26, 0xd4, 0x39, 0x00, 0x03]

/-- Locked target sizes & pure-kernel SHA-256 digests of all three shipped artifacts:
    `R.hex` (`70 B`), `blob1.hex` (`9,399 B`), and `blob2.hex` (`5,329 B`). -/
theorem whirM2Blake3_locked_artifacts :
    whirM2Blake3_R.size = 70 ∧
    whirM2Blake3_blob1.size = 9399 ∧
    whirM2Blake3_blob2.size = 5329 ∧
    Sha256.sha256 whirM2Blake3_R = lockedWhirM2Blake3RHash ∧
    Sha256.sha256 whirM2Blake3_blob1 = lockedWhirM2Blake3CodeHash ∧
    Sha256.sha256 whirM2Blake3_blob2 = lockedWhirM2Blake3Blob2Hash := by
  refine ⟨whirM2Blake3_R_size, whirM2Blake3_blob1_size, whirM2Blake3_blob2_size, ?_, ?_, ?_⟩
  · rw [whirM2Blake3_sha256_R]; decide
  · rw [whirM2Blake3_sha256_blob1]; decide
  · rw [whirM2Blake3_sha256_blob2]; decide

/-- Locked 11-input covenant pinning & SHA-256 code-blob authentication check for shipped
    `whir-m2-blake3`, matching `LockedSpec.LockedCrossInputBinding 11`. -/
theorem whirM2Blake3_covenant_pinning :
    ∀ (tx : Tx) (cfg : VmConfig) (fuel : Nat),
      OkCfg cfg →
      0 < tx.inputs.size →
      (∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = whirM2Blake3_R) →
      AcceptsTx tx cfg fuel →
      LockedSpec.LockedCrossInputBinding 11 tx whirM2Blake3_R lockedWhirM2Blake3CodeHash := by
  intro tx cfg fuel hcfg hpos hlock0 hacc
  have hb := whirM2Blake3_R_e2e_pinning tx cfg fuel hcfg hpos hlock0 hacc
  rcases hb with ⟨hN11, hSrc11, hAllR, inp1, codeBlob, hIn1, _, _, _, _, hHash⟩
  have hCodeEq : whirM2Blake3_blob1Hash = lockedWhirM2Blake3CodeHash := by decide
  exact ⟨hN11, hSrc11, hAllR, inp1, codeBlob, hIn1, by rw [← hCodeEq]; exact hHash⟩

/-- Explicit end-to-end locked verifier certificate for shipped `whir-m2-blake3`
    (`132 / 132` `OP_DEFINE`s + `100%` `blob2.hex`, `14,798 / 14,798 B`):
    locks exact artifact sizes & SHA-256 digests (`R.hex`, `blob1.hex`, `blob2.hex`),
    11-input covenant pinning (`LockedSpec.LockedCrossInputBinding 11`),
    11-input role dispatch (`RunsTo 544`), all 7 bidirectional `iff` security theorems
    (`UNP_F`, `UNP_EF`, `UNP_EF_PK17`, `CHK_POW`, `fn62` sibling zero-pad across Inputs 4..10,
    `fn127` 60 B zero-pad + unconditional `SHA256(blob2)` auth on Input 2, `fn128` 1,750 B zero-pad
    on Input 3), 100% `blob2.hex` (`EVAL_M2_AIR_AND_LEAF`), and all 7 top-level input roles
    (`ROLE_HEAD`, `ROLE_CODE_W0`, `ROLE_CODE_AIR`, `ROLE_GKR0`, `ROLE_T0`, `ROLE_T1`, `ROLE_T2`). -/
theorem whirM2Blake3_verified_cert :
    (whirM2Blake3_R.size = 70 ∧ whirM2Blake3_blob1.size = 9399 ∧ whirM2Blake3_blob2.size = 5329 ∧
     Sha256.sha256 whirM2Blake3_R = lockedWhirM2Blake3RHash ∧
     Sha256.sha256 whirM2Blake3_blob1 = lockedWhirM2Blake3CodeHash ∧
     Sha256.sha256 whirM2Blake3_blob2 = lockedWhirM2Blake3Blob2Hash) ∧
    (∀ (tx : Tx) (cfg : VmConfig) (fuel : Nat),
       OkCfg cfg → 0 < tx.inputs.size →
       (∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = whirM2Blake3_R) →
       AcceptsTx tx cfg fuel →
       LockedSpec.LockedCrossInputBinding 11 tx whirM2Blake3_R lockedWhirM2Blake3CodeHash) ∧
    (∀ (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (sk : List ByteArray) (roleOps : Array Opcode)
       (hN11 : tx.inputs.size = 11) (hSrc11 : tx.sourceOutputs.size = 11) (_hidx : inputIdx < 11)
       (_hAllR : ∀ k : Nat, (hk : k < 11) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirM2Blake3_R)
       (u1Tail : ByteArray),
       (tx.inputs[1]'(by omega)).unlockingBytecode =
         ByteArray.mk #[0x4d, 0xb7, 0x24] ++ whirM2Blake3_blob1 ++ u1Tail →
       (tx.inputs[1]'(by omega)).unlockingBytecode.size ≤ 10000 →
       decodeBytecode (m2ExpectedRoleBody inputIdx) = some roleOps →
       RunsTo 544
         { ops := whirM2Blake3_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
           controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
         { ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := [],
           controlStack := [
             .callFrame whirM2Blake3_blob1_ops 421 0,
             .callFrame whirM2Blake3_R_ops 33 0
           ],
           fnTable := whirM2Blake3_fnTable ++ [(ByteArray.mk #[0x81], whirM2Blake3_blob1)],
           tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }) ∧
    (∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (fn : List (ByteArray × ByteArray))
       (bs : ByteArray) (_hbsSz : bs.size = 8) (rest : List ByteArray)
       (fuel : Nat) (_hfuel : fuel ≥ 7),
       let st0 : VmState := {
         ops := m2FnOps_79, ip := 0, codeSep := 0, stack := bs :: rest, altStack := [],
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
    (∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat)
       (bs : ByteArray) (rest : List ByteArray) (_hbs : bs.size = 24),
       let c0 := decodeScriptNum (bs.extract 0 8 ++ ByteArray.mk #[0x00])
       let c1 := decodeScriptNum (bs.extract 8 16 ++ ByteArray.mk #[0x00])
       let c2 := decodeScriptNum (bs.extract 16 24 ++ ByteArray.mk #[0x00])
       let st0 : VmState :=
         { ops := m2FnOps_110, ip := 0, codeSep := cs, stack := bs :: rest, altStack := alt,
           controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
       ((runLoop 30 st0).error = none ↔ (c0 < P ∧ c1 < P ∧ c2 < P)) ∧
       ((c0 < P ∧ c1 < P ∧ c2 < P) →
         RunsTo 30 st0
           { st0 with ip := 30, stack := encodeScriptNum (pack17 ⟨c0, c1, c2⟩) :: rest })) ∧
    (∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (fn : List (ByteArray × ByteArray)) (_htbl : HasWhirM2Blake3Table fn)
       (nonce state : ByteArray) (_hstSz : state.size ≤ 64) (_hnoSz : nonce.size ≤ 64)
       (bound : Int) (_hbdFit : FitsNum bound) (rest : List ByteArray) (fuel : Nat) (_hfuel : fuel ≥ 18),
       let h := chkPowNext state nonce
       let st0 : VmState := {
         ops := m2FnOps_86, ip := 0, codeSep := 0,
         stack := encodeScriptNum bound :: nonce :: state :: rest,
         altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
       let fin := runLoop fuel st0
       (fin.error = none ∧ fin.stack = h :: rest) ↔ chkPowValid state nonce bound) ∧
    (∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (fn : List (ByteArray × ByteArray)) (_htbl : HasWhirM2Blake3Table fn)
       (alt : List ByteArray) (cs : Nat)
       (targetLen : Nat) (_hTargetLe : targetLen ≤ 10000)
       (sibs cntBytes : ByteArray) (rest : List ByteArray)
       (_hsibsSz : sibs.size = targetLen) (_hcntSz : cntBytes.size = 2)
       (_hcntLe : decodeNatLE cntBytes.data.toList * 32 ≤ targetLen),
       let cnt := decodeNatLE cntBytes.data.toList
       let sibLen := cnt * 32
       let padLen := targetLen - sibLen
       let st0 : VmState :=
         { ops := m2FnOps_62, ip := 0, codeSep := cs,
           stack := encodeScriptNum (Int.ofNat targetLen) :: encodeScriptNum (Int.ofNat targetLen) ::
                    encodeScriptNum (Int.ofNat targetLen) :: sibs :: cntBytes :: rest,
           altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
       ((∃ st29, RunsTo 32 st0 st29 ∧ st29.error = none ∧ st29.ip = 29) ↔
         sibs.extract sibLen targetLen = m2ZeroPad padLen) ∧
       (sibs.extract sibLen targetLen = m2ZeroPad padLen →
         RunsTo 32 st0
           { st0 with ip := 29, stack := sibs.extract 0 sibLen :: rest })) ∧
    (∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (fn : List (ByteArray × ByteArray)) (_hfresh63 : fnLookup fn m2Blob2FnId = none)
       (alt : List ByteArray) (cs : Nat)
       (pad aux48 blob2 : ByteArray),
       let st0 : VmState :=
         { ops := m2FnOps_127, ip := 0, codeSep := cs, stack := [pad, aux48, blob2], altStack := alt,
           controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
       ((∃ st14, RunsTo 14 st0 st14 ∧ st14.error = none ∧ st14.ip = 14) ↔
         (pad = m2ZeroPad 60 ∧ Sha256.sha256 blob2 = whirM2Blake3_blob2Hash)) ∧
       ((pad = m2ZeroPad 60 ∧ Sha256.sha256 blob2 = whirM2Blake3_blob2Hash) →
         RunsTo 14 st0
           { st0 with ip := 14, stack := [aux48], fnTable := (m2Blob2FnId, blob2) :: fn })) ∧
    (∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat)
       (pad : ByteArray) (rest13 : List ByteArray) (_hlen : rest13.length = 13),
       let st0 : VmState :=
         { ops := m2FnOps_128, ip := 0, codeSep := cs, stack := pad :: rest13, altStack := alt,
           controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
       ((∃ st7, RunsTo 7 st0 st7 ∧ st7.error = none ∧ st7.ip = 7) ↔ pad = m2ZeroPad 1750) ∧
       (pad = m2ZeroPad 1750 → RunsTo 7 st0 { st0 with ip := 7, stack := rest13 })) ∧
    (whirM2Blake3_R.size = 70 ∧
     whirM2Blake3_blob1.size = 9399 ∧
     whirM2Blake3_blob2.size = 5329 ∧
     Sha256.sha256 whirM2Blake3_R = whirM2Blake3_RHash ∧
     Sha256.sha256 whirM2Blake3_blob1 = whirM2Blake3_blob1Hash ∧
     Sha256.sha256 whirM2Blake3_blob2 = whirM2Blake3_blob2Hash ∧
     decodeBytecode whirM2Blake3_R = some whirM2Blake3_R_ops ∧
     decodeBytecode whirM2Blake3_blob1 = some whirM2Blake3_blob1_ops ∧
     decodeBytecode whirM2Blake3_blob2 = some whirM2Blake3_blob2_ops ∧
     decodeBytecode m2FnBody_125 = some m2FnOps_125 ∧
     decodeBytecode m2FnBody_126 = some m2FnOps_126 ∧
     decodeBytecode m2FnBody_127 = some m2FnOps_127 ∧
     decodeBytecode m2FnBody_128 = some m2FnOps_128 ∧
     decodeBytecode m2FnBody_129 = some m2FnOps_129 ∧
     decodeBytecode m2FnBody_130 = some m2FnOps_130 ∧
     decodeBytecode m2FnBody_131 = some m2FnOps_131 ∧
     (FnSpec whirM2Blake3_blob2_ops (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasWhirM2Blake3TableWithBlob2 fn whirM2Blake3_blob2 ∧ fnOut = fn ∧
       ∃ fuel, m2ExecSl (m2OracleL3 fuel) whirM2Blake3_blob2_ops tx idx sin alt = some (sout, altOut, cost))) ∧
     (FnSpec m2FnOps_125 (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ fnOut = fn ∧
       ∃ fuel, m2ExecCF (m2OracleL5 fuel) m2FnOps_125 fuel tx idx sin alt = some (sout, altOut, cost))) ∧
     (∀ fuel : Nat, FnSpec m2FnOps_126 (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ fnOut = fn ∧
       m2ExecSl (m2OracleL5 fuel) m2FnOps_126 tx idx sin alt = some (sout, altOut, cost))) ∧
     (FnSpec m2FnOps_127 (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ fnLookup fn m2Blob2FnId = none ∧
       fnOut = (m2Blob2FnId, whirM2Blake3_blob2) :: fn ∧
       ∃ (aux48 : ByteArray) (fuel cBlob2 : Nat),
         sin = [m2ZeroPad 60, aux48, whirM2Blake3_blob2] ∧
         cost = 16 + cBlob2 ∧
         m2ExecSl (m2OracleL3 fuel) whirM2Blake3_blob2_ops tx idx [aux48] alt = some (sout, altOut, cBlob2))) ∧
     (FnSpec m2FnOps_128 (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ fnOut = fn ∧
       ∃ fuel, m2ExecCF (m2OracleL3 fuel) m2FnOps_128 fuel tx idx sin alt = some (sout, altOut, cost))) ∧
     (FnSpec m2FnOps_129 (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ fnOut = fn ∧
       ∃ fuel, m2ExecCF (m2OracleL3 fuel) m2FnOps_129 fuel tx idx sin alt = some (sout, altOut, cost))) ∧
     (FnSpec m2FnOps_130 (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ fnOut = fn ∧
       ∃ fuel, m2ExecCF (m2OracleL3 fuel) m2FnOps_130 fuel tx idx sin alt = some (sout, altOut, cost))) ∧
     (FnSpec m2FnOps_131 (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ fnOut = fn ∧
       ∃ fuel, m2ExecCF (m2OracleL3 fuel) m2FnOps_131 fuel tx idx sin alt = some (sout, altOut, cost)))) :=
  ⟨whirM2Blake3_locked_artifacts,
   whirM2Blake3_covenant_pinning,
   fun tx inputIdx cfg hcfg sk roleOps hN11 hSrc11 hidx hAllR u1Tail hU1 hU1Sz hdecRole =>
     whirM2Blake3_R_e2e_dispatch tx inputIdx cfg hcfg sk roleOps hN11 hSrc11 hidx hAllR u1Tail hU1 hU1Sz hdecRole,
   cert_m2_fn79_UNP_F_iff,
   cert_m2_fn80_UNP_EF_iff,
   cert_m2_fn110_UNP_EF_PK17_iff,
   cert_m2_fn86_CHK_POW_iff,
   cert_m2_fn62_checked_zero_pad_iff,
   cert_m2_fn127_auth_blob2_and_pad_iff,
   cert_m2_fn128_pad1750_iff,
   whirM2Blake3_full_132_certification⟩

-- ============================================================
-- Immutable Gate Axiom Audits (parsed & enforced by verify-lean-gate.sh)
-- Every exported `whir-m2-blake3` theorem (artifacts, 11-input pinning,
-- dispatch, all 7 bidirectional `iff`s, `blob2.hex`, summaries, and
-- ALL 132/132 `OP_DEFINE` functions `fn0`..`fn131`).
-- ============================================================
#print axioms whirM2Blake3_locked_artifacts
#print axioms whirM2Blake3_covenant_pinning
#print axioms whirM2Blake3_verified_cert
#print axioms whirM2Blake3_shipped_certification_summary
#print axioms whirM2Blake3_full_132_certification
#print axioms whirM2Blake3_R_size
#print axioms whirM2Blake3_blob1_size
#print axioms whirM2Blake3_blob2_size
#print axioms whirM2Blake3_sha256_R
#print axioms whirM2Blake3_sha256_blob1
#print axioms whirM2Blake3_sha256_blob2
#print axioms whirM2Blake3_decode_R
#print axioms whirM2Blake3_decode_blob1
#print axioms whirM2Blake3_decode_blob2
#print axioms whirM2Blake3_R_e2e_pinning
#print axioms whirM2Blake3_blob1_install_table
#print axioms whirM2Blake3_blob1_dispatch
#print axioms whirM2Blake3_R_e2e_dispatch
#print axioms cert_m2_blob2_EVAL_M2_AIR_AND_LEAF
#print axioms cert_m2_fn0_READ_IN0_FP
#print axioms cert_m2_fn1_EQV_SPLIT32
#print axioms cert_m2_fn2_ROT4_3X
#print axioms cert_m2_fn3_UNPF_COLSK
#print axioms cert_m2_fn4_SLICE_EQ_MULE_PK
#print axioms cert_m2_fn5_MULE_ADD_PK
#print axioms cert_m2_fn6_SPLIT24_PK17
#print axioms cert_m2_fn7_GET_ONE_M_PK
#print axioms cert_m2_fn8_PICK_MULE_ADD_PK
#print axioms cert_m2_fn9_ALT_RESET_READ_SHARED
#print axioms cert_m2_fn10_EQV_SQZ_PK
#print axioms cert_m2_fn11_VERIFY_HANDOFF_EQ
#print axioms cert_m2_fn12_ALT_SHUFFLE
#print axioms cert_m2_fn13_MK_POW_POW6_INIT
#print axioms cert_m2_fn14_CHECK_DEPTH4_HDR48
#print axioms cert_m2_fn15_ALT_DRAIN_SENTINEL
#print axioms cert_m2_fn16_PAD9_CAT_SWAP
#print axioms cert_m2_fn17_HASH_STEP
#print axioms cert_m2_fn18_VERIFY_NONEMPTY
#print axioms cert_m2_fn19_COL17_ACCUM2
#print axioms cert_m2_fn20_ALT_ACCUM
#print axioms cert_m2_fn21_SPLIT_TAIL24_ALT
#print axioms cert_m2_fn22_COMBINE_PAIR_PK
#print axioms cert_m2_fn23_UNP_3X_U64_24
#print axioms cert_m2_fn24_SELECT_T_PAD_TARGET
#print axioms cert_m2_fn25_ACCUM_COSET_CLAIM
#print axioms cert_m2_fn26_SLICE32
#print axioms cert_m2_fn27_FOLD_ACCUM_STEP
#print axioms cert_m2_fn28_SQZ_Q_4M
#print axioms cert_m2_fn29_UNP_ADDE_MULE
#print axioms cert_m2_fn30_OBS_SQZ_PK
#print axioms cert_m2_fn31_DROP14
#print axioms cert_m2_fn32_INTERP_BIT_DUP_MULE
#print axioms cert_m2_fn33_FINALIZE_T_ROLE
#print axioms cert_m2_fn34_COLSK_LOOP
#print axioms cert_m2_fn35_READ_IN_TAIL24_ADD
#print axioms cert_m2_fn36_READ_IN_HEAD24_ADD
#print axioms cert_m2_fn37_SLICE_312
#print axioms cert_m2_fn38_SPLIT3_EQ3_PK
#print axioms cert_m2_fn39_READ_U8_LSH2
#print axioms cert_m2_fn40_MUL2_MOD_P
#print axioms cert_m2_fn41_EQ_POW_ACCUM
#print axioms cert_m2_fn42_MERKLE_VERIFY_WRAP
#print axioms cert_m2_fn43_ROLL6_SC_DEG2
#print axioms cert_m2_fn44_ONE_M_MULE_PICK
#print axioms cert_m2_fn45_OVER_MULE_PK_ALT
#print axioms cert_m2_fn46_MUL_MOD_P_5X
#print axioms cert_m2_fn47_EQ_FACTOR_PK
#print axioms cert_m2_fn48_SPLIT24_ALT
#print axioms cert_m2_fn49_POW6_SQUARES
#print axioms cert_m2_fn50_POW6_LOOP
#print axioms cert_m2_fn51_GAMMA_POWERS_LOOP
#print axioms cert_m2_fn52_UNP4_PK17_STEP
#print axioms cert_m2_fn53_OBS_POW_SLICE
#print axioms cert_m2_fn54_UNP_ADDE
#print axioms cert_m2_fn55_COL17_ACCUM_DUP3
#print axioms cert_m2_fn56_MULE_PK_TOALT
#print axioms cert_m2_fn57_SQZ_PK_KEEP
#print axioms cert_m2_fn58_UNP_U64_RAW
#print axioms cert_m2_fn59_PICK_MULE_PK
#print axioms cert_m2_fn60_MULE_PK_ADD_CANON
#print axioms cert_m2_fn61_MK_POW_ENTRY
#print axioms cert_m2_fn62_checked_zero_pad_iff
#print axioms cert_m2_fn62_CHECKED_ZERO_PAD_AND_HDR
#print axioms cert_m2_fn63_SLICE_24
#print axioms cert_m2_fn64_INTERP_BIT_PK
#print axioms cert_m2_fn65_GET_ONE_M_MULE_PK
#print axioms cert_m2_fn66_SWAP_PK24_TO_17
#print axioms cert_m2_fn67_PACK17_3
#print axioms cert_m2_fn68_READ_48B_SPLIT24
#print axioms cert_m2_fn69_MUL_MOD_P
#print axioms cert_m2_fn70_READ_HEAD_SHARED
#print axioms cert_m2_fn71_MUL_MOD_P_STEP
#print axioms cert_m2_fn72_PK24_TO_17
#print axioms cert_m2_fn73_MULE
#print axioms cert_m2_fn74_MULE_PK
#print axioms cert_m2_fn75_SQE
#print axioms cert_m2_fn76_ADDE
#print axioms cert_m2_fn77_SUBE
#print axioms cert_m2_fn78_MULF
#print axioms cert_m2_fn79_UNP_F
#print axioms cert_m2_fn79_UNP_F_iff
#print axioms cert_m2_fn80_UNP_EF
#print axioms cert_m2_fn80_UNP_EF_iff
#print axioms cert_m2_fn81_PK_EF
#print axioms cert_m2_fn82_MK_POW
#print axioms cert_m2_fn83_POW6
#print axioms cert_m2_fn84_OBS
#print axioms cert_m2_fn85_SQZ_EF
#print axioms cert_m2_fn86_CHK_POW
#print axioms cert_m2_fn86_CHK_POW_iff
#print axioms cert_m2_fn87_MERKLE_PRUNED
#print axioms cert_m2_fn88_COLSK
#print axioms cert_m2_fn89_PAIRK
#print axioms cert_m2_fn90_QUAD_STEP
#print axioms cert_m2_fn91_MUL_COL17_PK
#print axioms cert_m2_fn92_CANON17
#print axioms cert_m2_fn93_MUL_COL17_CANON
#print axioms cert_m2_fn93_MUL_COL17_CANON_packed
#print axioms cert_m2_fn94_P_PK
#print axioms cert_m2_fn95_EXPAND_EQ
#print axioms cert_m2_fn96_UNPK_SK
#print axioms cert_m2_fn97_FOLD_T0_BASE_K5
#print axioms cert_m2_fn98_FOLD_EXT_K4
#print axioms cert_m2_fn99_FOLD_EXT_K3
#print axioms cert_m2_fn100_EVAL_EQ_POW_BASE
#print axioms cert_m2_fn101_PACK_FP
#print axioms cert_m2_fn102_FINAL_EVAL
#print axioms cert_m2_fn103_SQZ_Q_VERIFY
#print axioms cert_m2_fn104_UNPF_FAST
#print axioms cert_m2_fn105_GET_PK17
#print axioms cert_m2_fn106_PK17_TO_24
#print axioms cert_m2_fn107_SUB_PK
#print axioms cert_m2_fn108_ADD_PK
#print axioms cert_m2_fn109_ONE_M_PK
#print axioms cert_m2_fn110_UNP_EF_PK17_iff
#print axioms cert_m2_fn110_UNP_EF_PK17
#print axioms cert_m2_fn111_SPLIT24_PK17_LOOP
#print axioms cert_m2_fn112_ACCUM_COL17_LOOP
#print axioms cert_m2_fn113_RECON_NIB8
#print axioms cert_m2_fn114_COMBINE4_PK
#print axioms cert_m2_fn115_EQ3_PK
#print axioms cert_m2_fn116_EVAL_EQ_COSET_LOOP
#print axioms cert_m2_fn117_SC_DEG2
#print axioms cert_m2_fn118_SC_DEG3_STEP
#print axioms cert_m2_fn119_GKR_LAYER_FULL
#print axioms cert_m2_fn120_SC_DEG6
#print axioms cert_m2_fn121_EVAL_EQ_24B_LOOP
#print axioms cert_m2_fn122_EVAL_SHIFT_T_M2
#print axioms cert_m2_fn123_EVAL_W0_M2
#print axioms cert_m2_fn124_EVAL_FINAL_MLE
#print axioms cert_m2_fn125_CTX_loop
#print axioms cert_m2_fn125_ROLE_HEAD
#print axioms cert_m2_fn126_ROLE_CODE_W0
#print axioms cert_m2_fn127_auth_blob2_and_pad_iff
#print axioms cert_m2_fn127_ROLE_CODE_AIR
#print axioms cert_m2_fn128_pad1750_iff
#print axioms cert_m2_fn128_ROLE_GKR0
#print axioms cert_m2_fn129_ROLE_T0
#print axioms cert_m2_fn130_ROLE_T1
#print axioms cert_m2_fn131_ROLE_T2

end GateCheckWhirM2Blake3
