import LockedSpec
import CashVM.Plonky3D28Cert
import CashVM.Plonky3D28Sound
import CashVM.Plonky3D28CostBound
import Plonky3D28AirBridge

/-!
# CheckPlonky3D28 — Immutable Harness-Import Comparator for `d28-p2-1tx-cap5`

This file is the immutable gate comparator for shipped **`d28-p2-1tx-cap5`**
(`stark/submission/private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5`,
`75,297 B` total tx, `1` tx, `8` inputs, `8,172 B` deployed bytecode:
`50 B` `R.hex` + `8,122 B` `blob1.hex`, `102 / 102` `OP_DEFINE` functions = 100.0%).

It hardcodes the exact cryptographic target parameters of shipped `d28-p2-1tx-cap5`
(exact byte sizes and literal SHA-256 digests of `R.hex`, `blob1.hex`, and the
3-byte-prefixed push `0x4d 0xba 0x1f ++ blob1.hex` hashed inside `R.hex`, `8` inputs),
proves the locked code-blob authentication, 8-input covenant pinning
(`LockedSpec.LockedCrossInputBinding 8`), 8-input dispatch, rejection/soundness theorems
(`FS_FP` non-canonical rejection & `FS_POW28` invalid-nonce rejection), and 102/102
certification theorems against `CashVM.Plonky3D28Cert`, and runs `#print axioms` on
EVERY exported theorem.

The CI gate script (`verify-lean-gate.sh`) runs `lake env lean CheckPlonky3D28.lean`
and asserts that EVERY `#print axioms` line below contains ONLY standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound` — or no axioms).
-/

namespace GateCheckPlonky3D28

open CashVM
open CashVM.Hoare
open CashVM.Plonky3D28Bytes
open CashVM.Plonky3D28Spec
open CashVM.Plonky3D28Decode
open CashVM.Plonky3D28Cert
open CashVM.Plonky3D28Sound
open CashVM.Plonky3D28CostBound
open Plonky3D28AirBridge

/-- Hardcoded immutable SHA-256 of shipped `d28-p2-1tx-cap5/code/R.hex` (`50 B`):
    `d03fa09034acd2c7bc0e15d594de619910e2e021c6afd3a1c6e7b4c8369d7168`. -/
def lockedPlonky3D28RHash : ByteArray :=
  ByteArray.mk #[0xd0, 0x3f, 0xa0, 0x90, 0x34, 0xac, 0xd2, 0xc7,
                 0xbc, 0x0e, 0x15, 0xd5, 0x94, 0xde, 0x61, 0x99,
                 0x10, 0xe2, 0xe0, 0x21, 0xc6, 0xaf, 0xd3, 0xa1,
                 0xc6, 0xe7, 0xb4, 0xc8, 0x36, 0x9d, 0x71, 0x68]

/-- Hardcoded immutable SHA-256 of shipped `d28-p2-1tx-cap5/code/blob1.hex` (`8,122 B`):
    `ac1e42d3e1ddf76e532823ae5100a702f0a16988124cd1ac9d002400d624bb0d`. -/
def lockedPlonky3D28CodeHash : ByteArray :=
  ByteArray.mk #[0xac, 0x1e, 0x42, 0xd3, 0xe1, 0xdd, 0xf7, 0x6e,
                 0x53, 0x28, 0x23, 0xae, 0x51, 0x00, 0xa7, 0x02,
                 0xf0, 0xa1, 0x69, 0x88, 0x12, 0x4c, 0xd1, 0xac,
                 0x9d, 0x00, 0x24, 0x00, 0xd6, 0x24, 0xbb, 0x0d]

/-- Hardcoded immutable SHA-256 of prefixed push `0x4d 0xba 0x1f ++ blob1.hex` (`8,125 B`),
    exact 32-byte digest committed inside `R.hex`:
    `df991079a7dcb67652d3a3039a9e322414a610a72f4d8c5b43f36358ce8546f8`. -/
def lockedPlonky3D28PrefHash : ByteArray :=
  ByteArray.mk #[0xdf, 0x99, 0x10, 0x79, 0xa7, 0xdc, 0xb6, 0x76,
                 0x52, 0xd3, 0xa3, 0x03, 0x9a, 0x9e, 0x32, 0x24,
                 0x14, 0xa6, 0x10, 0xa7, 0x2f, 0x4d, 0x8c, 0x5b,
                 0x43, 0xf3, 0x63, 0x58, 0xce, 0x85, 0x46, 0xf8]

/-- Locked target sizes & pure-kernel SHA-256 digests of shipped `R.hex` (50 B),
    `blob1.hex` (8,122 B), and `0x4d 0xba 0x1f ++ blob1.hex` (8,125 B). -/
theorem plonky3D28_locked_artifacts :
    plonky3D28_R.size = 50 ∧
    plonky3D28_blob1.size = 8122 ∧
    Sha256.sha256 plonky3D28_R = lockedPlonky3D28RHash ∧
    Sha256.sha256 plonky3D28_blob1 = lockedPlonky3D28CodeHash ∧
    Sha256.sha256 (ByteArray.mk #[0x4d, 0xba, 0x1f] ++ plonky3D28_blob1) = lockedPlonky3D28PrefHash := by
  refine ⟨plonky3D28_R_size, plonky3D28_blob1_size, ?_, ?_, ?_⟩
  · rw [plonky3D28_sha256_R]; decide
  · rw [plonky3D28_sha256_blob1]; decide
  · rw [plonky3D28_sha256_pref]; decide

/-- Unconditional code-blob authentication from `R.hex` (`50 B`): any accepted transaction
    whose Input 0 is locked by `plonky3D28_R` must supply Input 1 with ≥ 8,125 B unlocking
    bytecode whose 8,125-byte prefix hashes to `lockedPlonky3D28PrefHash`. -/
theorem plonky3D28_code_auth :
    ∀ (tx : Tx) (cfg : VmConfig) (fuel : Nat),
      OkCfg cfg →
      0 < tx.inputs.size →
      (∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = plonky3D28_R) →
      AcceptsTx tx cfg fuel →
      ∃ (inp1 : TxInput) (pref : ByteArray),
        tx.inputs[1]? = some inp1 ∧
        8125 ≤ inp1.unlockingBytecode.size ∧
        inp1.unlockingBytecode.extract 0 8125 = pref ∧
        Sha256.sha256 pref = lockedPlonky3D28PrefHash := by
  intro tx cfg fuel hcfg hpos hlock0 hacc
  obtain ⟨inp1, pref, _, _, hIn1, hGe, _, hExt, hHash, _⟩ :=
    plonky3D28_R_auth_code tx cfg fuel hcfg hpos hlock0 hacc
  have hPrefEq : plonky3D28_prefHash = lockedPlonky3D28PrefHash := by decide
  exact ⟨inp1, pref, hIn1, hGe, hExt, by rw [← hPrefEq]; exact hHash⟩

/-- Locked 8-input covenant pinning & SHA-256 code-blob authentication check for shipped
    `d28-p2-1tx-cap5`, matching `LockedSpec.LockedCrossInputBinding 8` (under SHA-256
    second-preimage resistance on the 8,125-byte prefixed push hashed by `R.hex`). -/
theorem plonky3D28_covenant_pinning :
    ∀ (tx : Tx) (cfg : VmConfig) (fuel : Nat),
      OkCfg cfg →
      0 < tx.inputs.size →
      (∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = plonky3D28_R) →
      (∀ x : ByteArray, Sha256.sha256 x = lockedPlonky3D28PrefHash →
        x = ByteArray.mk #[0x4d, 0xba, 0x1f] ++ plonky3D28_blob1) →
      AcceptsTx tx cfg fuel →
      LockedSpec.LockedCrossInputBinding 8 tx plonky3D28_R lockedPlonky3D28CodeHash := by
  intro tx cfg fuel hcfg hpos hlock0 hPreimg hacc
  have hPrefEq : plonky3D28_prefHash = lockedPlonky3D28PrefHash := by decide
  have hPreimg' : ∀ x : ByteArray, Sha256.sha256 x = plonky3D28_prefHash →
      x = ByteArray.mk #[0x4d, 0xba, 0x1f] ++ plonky3D28_blob1 := by
    intro x hx; exact hPreimg x (by rw [← hPrefEq]; exact hx)
  have hb := plonky3D28_R_e2e_pinning tx cfg fuel hcfg hpos hlock0 hPreimg' hacc
  rcases hb with ⟨hN8, hSrc8, hAllR, inp1, codeBlob, hIn1, _, _, _, _, _, hHash⟩
  have hCodeEq : plonky3D28_codeHash = lockedPlonky3D28CodeHash := by decide
  exact ⟨hN8, hSrc8, hAllR, inp1, codeBlob, hIn1, by rw [← hCodeEq]; exact hHash⟩

/-- Explicit end-to-end locked verifier certificate for shipped `d28-p2-1tx-cap5`
    (`102 / 102` functions, `8,172 / 8,172 B`):
    locks exact artifact sizes & SHA-256 digests (`R.hex`, `blob1.hex`, prefixed push),
    unconditional `R.hex` code-blob authentication, 8-input covenant pinning
    (`LockedSpec.LockedCrossInputBinding 8`), 8-input role dispatch (`RunsTo 414`),
    non-canonical `FS_FP` rejection (`fn[83]`), invalid `FS_POW28` rejection (`fn[58]`),
    full `VERIFY_SINGLE_QUERY` (`fn[2]`), and all 8 transaction input roles
    (`ROLE_HEAD` `fn[1]`, `ROLE_CODE` `fn[0]`, `ROLE_QRY_CORE` `fn[4]`, `ROLE_QRY_0..5`
    `fn[91..95]` & `fn[90]`). -/
theorem plonky3D28_verified_cert :
    (plonky3D28_R.size = 50 ∧ plonky3D28_blob1.size = 8122 ∧
     Sha256.sha256 plonky3D28_R = lockedPlonky3D28RHash ∧
     Sha256.sha256 plonky3D28_blob1 = lockedPlonky3D28CodeHash ∧
     Sha256.sha256 (ByteArray.mk #[0x4d, 0xba, 0x1f] ++ plonky3D28_blob1) = lockedPlonky3D28PrefHash) ∧
    (∀ (tx : Tx) (cfg : VmConfig) (fuel : Nat),
       OkCfg cfg → 0 < tx.inputs.size →
       (∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = plonky3D28_R) →
       AcceptsTx tx cfg fuel →
       ∃ (inp1 : TxInput) (pref : ByteArray),
         tx.inputs[1]? = some inp1 ∧
         8125 ≤ inp1.unlockingBytecode.size ∧
         inp1.unlockingBytecode.extract 0 8125 = pref ∧
         Sha256.sha256 pref = lockedPlonky3D28PrefHash) ∧
    (∀ (tx : Tx) (cfg : VmConfig) (fuel : Nat),
       OkCfg cfg → 0 < tx.inputs.size →
       (∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = plonky3D28_R) →
       (∀ x : ByteArray, Sha256.sha256 x = lockedPlonky3D28PrefHash →
         x = ByteArray.mk #[0x4d, 0xba, 0x1f] ++ plonky3D28_blob1) →
       AcceptsTx tx cfg fuel →
       LockedSpec.LockedCrossInputBinding 8 tx plonky3D28_R lockedPlonky3D28CodeHash) ∧
    (∀ (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (sk : List ByteArray) (roleOps : Array Opcode)
       (hN8 : tx.inputs.size = 8) (hSrc8 : tx.sourceOutputs.size = 8) (_hidx : inputIdx < 8)
       (_hAllR : ∀ k : Nat, (hk : k < 8) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = plonky3D28_R)
       (u1Tail : ByteArray),
       (tx.inputs[1]'(by omega)).unlockingBytecode =
         ByteArray.mk #[0x4d, 0xba, 0x1f] ++ plonky3D28_blob1 ++ u1Tail →
       (tx.inputs[1]'(by omega)).unlockingBytecode.size ≤ 10000 →
       decodeBytecode (p3ExpectedRoleBody inputIdx) = some roleOps →
       RunsTo 414
         { ops := plonky3D28_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
           controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
         { ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := [],
           controlStack := [
             .callFrame plonky3D28_blob1_ops 328 0,
             .callFrame plonky3D28_R_ops 16 0
           ],
           fnTable := plonky3D28_fnTable ++ [(ByteArray.mk #[0x81], plonky3D28_blob1)],
           tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }) ∧
    (∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (fn : List (ByteArray × ByteArray)) (_htbl : HasPlonky3D28Table fn)
       (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (_hact : executionIsActive ctrl = true)
       (dig buf : ByteArray) (r : List ByteArray),
       (buf.size = 0 ∨ (8 ≤ buf.size ∧ buf.size ≤ 10000)) →
       ¬ p3FsFpValid dig buf →
       ∃ stErr,
         RunsTo 23
           { ops := p3FnOps_83, ip := 0, codeSep := cs,
             stack := buf :: dig :: r, altStack := alt,
             controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
           stErr ∧ stErr.error = some .failedVerify) ∧
    (∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (fn : List (ByteArray × ByteArray)) (_htbl : HasPlonky3D28Table fn)
       (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (_hact : executionIsActive ctrl = true)
       (k : Nat) (dig nonce : ByteArray) (r r' : List ByteArray),
       k < 256 ^ 9 → dig.size + nonce.size ≤ 10000 →
       removeAt k (dig :: r) = some (nonce, dig :: r') →
       ¬ p3Pow28Valid dig nonce →
       ∃ stErr,
         RunsTo 25
           { ops := p3FnOps_58, ip := 0, codeSep := cs,
             stack := encodeScriptNum (Int.ofNat k) :: dig :: r, altStack := alt,
             controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
           stErr ∧ stErr.error = some .failedVerify) ∧
    (plonky3D28_R.size = 50 ∧
     plonky3D28_blob1.size = 8122 ∧
     Sha256.sha256 plonky3D28_R = plonky3D28_RHash ∧
     Sha256.sha256 plonky3D28_blob1 = plonky3D28_codeHash ∧
     Sha256.sha256 (ByteArray.mk #[0x4d, 0xba, 0x1f] ++ plonky3D28_blob1) = plonky3D28_prefHash ∧
     decodeBytecode plonky3D28_R = some plonky3D28_R_ops ∧
     decodeBytecode plonky3D28_blob1 = some plonky3D28_blob1_ops ∧
     decodeBytecode p3FnBody_0 = some p3FnOps_0 ∧
     decodeBytecode p3FnBody_1 = some p3FnOps_1 ∧
     decodeBytecode p3FnBody_2 = some p3FnOps_2 ∧
     decodeBytecode p3FnBody_3 = some p3FnOps_3 ∧
     decodeBytecode p3FnBody_4 = some p3FnOps_4 ∧
     decodeBytecode p3FnBody_91 = some p3FnOps_91 ∧
     decodeBytecode p3FnBody_92 = some p3FnOps_92 ∧
     decodeBytecode p3FnBody_93 = some p3FnOps_93 ∧
     decodeBytecode p3FnBody_94 = some p3FnOps_94 ∧
     decodeBytecode p3FnBody_95 = some p3FnOps_95 ∧
     decodeBytecode p3FnBody_90 = some p3FnOps_90 ∧
     (FnSpec p3FnOps_1 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
       cost = 45865 + 43 * tx.outputs.size ∧
       ∃ (h : ByteArray),
         P3RoleHeadValid tx h ∧
         sin = [h] ∧
         sout = [encodeScriptNum 1])) ∧
     (FnSpec p3FnOps_0 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
       cost = 45762 ∧
       ∃ (aux24 codeBlob : ByteArray),
         sin = [aux24, codeBlob] ∧
         P3RoleCodeValid tx aux24 codeBlob ∧
         sout = [encodeScriptNum 1])) ∧
     (FnSpec p3FnOps_4 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
       ∃ (startQ endQ : Nat) (qBlobs : List ByteArray),
         cost = 18164 + 7361 * (endQ - startQ) ∧
         P3RoleQueryValid tx startQ endQ qBlobs ∧
         sin = encodeScriptNum (Int.ofNat endQ) :: encodeScriptNum (Int.ofNat startQ) :: qBlobs ∧
         sout = [encodeScriptNum 1])) ∧
     (FnSpec p3FnOps_91 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
       cost = 40251 ∧ P3RoleQueryValid tx 0 3 sin ∧ sout = [encodeScriptNum 1])) ∧
     (FnSpec p3FnOps_92 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
       cost = 40251 ∧ P3RoleQueryValid tx 3 6 sin ∧ sout = [encodeScriptNum 1])) ∧
     (FnSpec p3FnOps_93 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
       cost = 40251 ∧ P3RoleQueryValid tx 6 9 sin ∧ sout = [encodeScriptNum 1])) ∧
     (FnSpec p3FnOps_94 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
       cost = 40251 ∧ P3RoleQueryValid tx 9 12 sin ∧ sout = [encodeScriptNum 1])) ∧
     (FnSpec p3FnOps_95 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
       cost = 40251 ∧ P3RoleQueryValid tx 12 15 sin ∧ sout = [encodeScriptNum 1])) ∧
     (FnSpec p3FnOps_90 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
       cost = 32890 ∧ P3RoleQueryValid tx 15 17 sin ∧ sout = [encodeScriptNum 1]))) :=
  ⟨plonky3D28_locked_artifacts,
   plonky3D28_code_auth,
   plonky3D28_covenant_pinning,
   fun tx inputIdx cfg hcfg sk roleOps hN8 hSrc8 hidx hAllR u1Tail hU1 hU1Sz hdecRole =>
     plonky3D28_R_e2e_dispatch tx inputIdx cfg hcfg sk roleOps hN8 hSrc8 hidx hAllR u1Tail hU1 hU1Sz hdecRole,
   cert_p3_fn83_rejects_ge_P,
   cert_p3_fn58_rejects_invalid,
   plonky3D28_full_102_certification⟩

-- ============================================================
-- Immutable Gate Axiom Audits (parsed & enforced by verify-lean-gate.sh)
-- Every exported `d28-p2-1tx-cap5` theorem (artifacts, code auth,
-- 8-input pinning, dispatch, rejections, summary, and ALL 102/102
-- `OP_DEFINE` functions `fn0`..`fn101`).
-- ============================================================
#print axioms plonky3D28_locked_artifacts
#print axioms plonky3D28_code_auth
#print axioms plonky3D28_covenant_pinning
#print axioms plonky3D28_verified_cert
#print axioms plonky3D28_shipped_certification_summary
#print axioms plonky3D28_full_102_certification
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
#print axioms cert_p3_fn83_rejects_ge_P
#print axioms cert_p3_fn58_rejects_invalid
#print axioms p3DagStep_sound
#print axioms p3DagStreamRun_of_staticCheck
#print axioms p3DagChainRun_of_staticCheckChunks
#print axioms p3Fn0Dag_staticCheck
#print axioms p3Fn0Dag_certified_run
#print axioms p3Fn1Dag_certified_run
#print axioms p3_split187_eleven_slots
#print axioms p3Fn0Kron_staticCheck
#print axioms p3Fn0Kron_certified_run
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
-- Reverse-implication soundness audits for shipped `d28-p2-1tx-cap5`
#print axioms cert_p3_fn83_sound
#print axioms cert_p3_fn58_sound
#print axioms cert_p3_fn15_cap_sound
#print axioms cert_p3_fn0_aux24_sound
#print axioms cert_p3_fn1_header_sound
#print axioms cert_p3_fn1_ctx_sound
#print axioms cert_p3_fn1_z1024_nondeg_sound
#print axioms cert_p3_fn1_terminal_air_sound
#print axioms cert_p3_fn2_fri_final_sound
-- BCH-2026 worst-case op-cost & hash-iteration budget audits for shipped `d28-p2-1tx-cap5`
#print axioms runLoopCost_fst
#print axioms evalInputCost_fst
#print axioms p3Blob1InstallMetrics_eq
#print axioms plonky3D28_R_cost_bound
#print axioms p3CtxMetricsBound_sound
#print axioms plonky3D28_in0_p2pkh1_withinBch2026Budget
#print axioms plonky3D28_in0_head_withinBch2026Budget
#print axioms plonky3D28_in0_up_to_98_p2pkh
#print axioms plonky3D28_in1_code_withinBch2026Budget
#print axioms plonky3D28_in2_to_6_qry_withinBch2026Budget
#print axioms plonky3D28_in7_qry5_withinBch2026Budget
#print axioms plonky3D28_unlocking_cost_bound
#print axioms plonky3D28_all8_withinBch2026Budget
-- End-to-end deployed-bytecode -> Layer-3 AIR -> M1Valid bridge audits for shipped `d28-p2-1tx-cap5`
#print axioms p3Fn0Rc11_at_domain_row
#print axioms p3Fn1Prod5_at_domain_row
#print axioms p3Fn0Air0Eval_eq_air0
#print axioms p3Fn1Air1Eval_eq_air1_scaled
#print axioms p3Fn1Air1Eval_eq_air1
#print axioms p3Fn0_fn1_combined_eq_air53
#print axioms plonky3D28_deployed_fn0_dag_eq_air0
#print axioms plonky3D28_deployed_fn1_dag_eq_air1
#print axioms plonky3D28_deployed_bytecode_implies_m1_valid
#print axioms plonky3D28_combined_53_implies_m1_valid
#print axioms Air.PrivateSpendPlonky3D28.p3d28_air_sound
#print axioms Air.PrivateSpendPlonky3D28.p3d28_air_sound_t0
#print axioms Air.PrivateSpendPlonky3D28.p3d28_air_complete
#print axioms Air.PrivateSpendPlonky3D28.p3d28_trace_uniquely_determined

end GateCheckPlonky3D28
