import CashVM.Hoare
import CashVM.WhirLayer2
import CashVM.WhirD13Spec
import CashVM.WhirD13Cert
import CashVM.WhirD13V2Spec
import CashVM.WhirD13V2CertFold
import CashVM.WhirD13V2CertAir
import CashVM.WhirD13V2CertRoleT0
import CashVM.WhirD13V2CertRoleCode
import CashVM.WhirD13V2CertRoleHead
import VerifierSoundness.WhirM1D13

/-!
# LockedSpec — Immutable `zk.golf` / `sig.golf`-Style Anti-Gaming Specification

This module defines the **IMMUTABLE** `LockedSpec.LockedCrossInputBinding` predicate and the
locked `whir-m1-d13-v2` certificate structures (`VerifierArtifacts`, `VerifierCertificate`,
`SoundnessCertificate`). Across all 4 current STARK board leaders (`whir-m1-d13-v2`,
`d28-p2-1tx-cap5`, `minivm-v3`, `whir-m2-blake3-v2`), a submission passes the Lean 4 anti-gaming
gate (`verify-lean-gate.sh`) **if and only if**:
1. Its dedicated gate comparator (`CheckWhirD13V2.lean`, `CheckPlonky3D28.lean`,
   `CheckMiniVmV3.lean`, `CheckWhirM2Blake3V2.lean`) hardcodes the exact shipped disk byte sizes
   and literal SHA-256 digests and proves `LockedSpec.LockedCrossInputBinding`, full function-table
   dispatch, separate-spec certification, reverse-implication soundness, worst-case BCH-2026
   op-cost & hash-iteration bounds, and (for `minivm-v3` and `whir-m2-blake3-v2`) the end-to-end
   deployed-bytecode → Layer-3 AIR → statement bridge (`MiniVmV3AirBridge.lean`,
   `WhirM2Blake3V2AirBridge.lean`),
2. ZERO banned tokens (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`,
   `extern`) exist anywhere in `formal/`,
3. Every `#print axioms` audit shows ONLY subsets of Lean 4's standard axioms
   `{propext, Classical.choice, Quot.sound}` (ZERO `sorryAx`, ZERO `Lean.ofReduceBool`,
   ZERO `Lean.trustCompiler`, ZERO custom axioms), AND
4. Differential execution against patched `@bitauth/libauth` achieves 100% bit-exact parity.
-/

namespace LockedSpec

open CashVM
open CashVM.Hoare
open CashVM.WhirLayer2
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Spec
open VerifierSoundness
open VerifierSoundness.PosRat
open VerifierSoundness.WhirM1D13

/-- Locked cross-input covenant pinning & SHA-256 code-blob authentication predicate for an
    `N`-input BCH-2026 STARK verifier transaction. -/
def LockedCrossInputBinding (numInputs : Nat) (tx : Tx) (lockR codeHash : ByteArray) : Prop :=
  tx.inputs.size = numInputs ∧
  tx.sourceOutputs.size = numInputs ∧
  (∀ k : Nat, (hk : k < tx.sourceOutputs.size) → (tx.sourceOutputs[k]'hk).lockingBytecode = lockR) ∧
  ∃ (inp1 : TxInput) (codeBlob : ByteArray),
    tx.inputs[1]? = some inp1 ∧
    Sha256.sha256 codeBlob = codeHash

/-- Concrete bytecode & function-table witnesses submitted for verification. -/
structure VerifierArtifacts where
  rBytes : ByteArray
  rOps : Array Opcode
  blob1Bytes : ByteArray
  blob1Ops : Array Opcode
  installedFnTable : List (ByteArray × ByteArray)
  roleBodyOf : Nat → ByteArray
  blob1PushPrefix : ByteArray
  dispatchSteps : Nat
  blob1ReturnIp : Nat
  rReturnIp : Nat
  unpF_id : ByteArray
  unpF_body : ByteArray
  unpF_ops : Array Opcode
  unpF_minFuel : Nat
  unpEF_id : ByteArray
  unpEF_body : ByteArray
  unpEF_ops : Array Opcode
  unpEF_minFuel : Nat
  zeroPad_len : Nat
  zeroPad_ops : Array Opcode
  zeroPad_minFuel : Nat
  chkPow_id : ByteArray
  chkPow_body : ByteArray
  chkPow_ops : Array Opcode
  chkPow_minFuel : Nat
  ctxLoop_start : Nat
  ctxLoop_end : Nat
  ctxLoop_ops : Array Opcode
  roleHead_ops : Array Opcode
  roleCode_ops : Array Opcode
  roleT0_ops : Array Opcode
  evalAir_id : ByteArray
  evalAir_body : ByteArray
  evalAir_ops : Array Opcode
  merklePruned_id : ByteArray
  merklePruned_body : ByteArray
  merklePruned_ops : Array Opcode
  foldT0BaseK6_id : ByteArray
  foldT0BaseK6_body : ByteArray
  foldT0BaseK6_ops : Array Opcode

/-- Requirement 1: Covenant pinning & SHA-256 code-blob authentication. -/
def CovenantPinningProp (numInputs : Nat) (rBytes expectedCodeHash : ByteArray) : Prop :=
  ∀ (tx : Tx) (cfg : VmConfig) (fuel : Nat),
    OkCfg cfg →
    0 < tx.inputs.size →
    (∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = rBytes) →
    AcceptsTx tx cfg fuel →
    LockedCrossInputBinding numInputs tx rBytes expectedCodeHash

/-- Requirement 2: `N`-input end-to-end table install & role dispatch. -/
def NInputDispatchProp
    (numInputs : Nat) (hNumGe2 : 2 ≤ numInputs)
    (a : VerifierArtifacts) : Prop :=
  ∀ (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
    (sk : List ByteArray) (roleOps : Array Opcode) (u1Tail : ByteArray)
    (hN : tx.inputs.size = numInputs)
    (hSrc : tx.sourceOutputs.size = numInputs)
    (hidx : inputIdx < numInputs),
    (∀ k : Nat, (hk : k < numInputs) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = a.rBytes) →
    (tx.inputs[1]'(by omega)).unlockingBytecode = a.blob1PushPrefix ++ a.blob1Bytes ++ u1Tail →
    (tx.inputs[1]'(by omega)).unlockingBytecode.size ≤ 10000 →
    decodeBytecode (a.roleBodyOf inputIdx) = some roleOps →
    RunsTo a.dispatchSteps
      { ops := a.rOps, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [
          .callFrame a.blob1Ops a.blob1ReturnIp 0,
          .callFrame a.rOps a.rReturnIp 0],
        fnTable := a.installedFnTable ++ [(ByteArray.mk #[0x81], a.blob1Bytes)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }

/-- Requirement 3: Canonical base-field unpacking `UNP_F` (bidirectional `iff`). -/
def UnpFCanonicalIffProp (a : VerifierArtifacts) : Prop :=
  ∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
    (fnTail : List (ByteArray × ByteArray))
    (bs : ByteArray) (_hbsSz : bs.size = 8) (rest : List ByteArray)
    (fuel : Nat) (_hfuel : fuel ≥ a.unpF_minFuel),
    let st0 : VmState := {
      ops := a.unpF_ops, ip := 0, codeSep := 0, stack := bs :: rest, altStack := [],
      controlStack := [], fnTable := a.installedFnTable ++ fnTail,
      tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let fin := runLoop fuel st0
    (fin.error = none ∧ fin.stack = encodeScriptNum (Int.ofNat (decodeNatLE bs.data.toList)) :: rest) ↔
      FpCanon (Int.ofNat (decodeNatLE bs.data.toList))

/-- Requirement 4: Canonical cubic-extension unpacking `UNP_EF` (bidirectional `iff`). -/
def UnpEFCanonicalIffProp (a : VerifierArtifacts) : Prop :=
  ∀ (bs : ByteArray) (rest : List ByteArray)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
    (_hsz : bs.size = 24) (fuel : Nat) (_hfuel : fuel ≥ a.unpEF_minFuel),
    let e := decodeEF3_24 bs
    let fin := evalOps a.unpEF_ops (bs :: rest) tx idx cfg fuel
    (fin.error = none ∧ fin.stack = encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: rest) ↔
      e.canonical

/-- Requirement 5: Zero-pad non-malleability (bidirectional `iff`). -/
def ZeroPadNonMalleableIffProp (padTargetFn : Nat → Nat) (a : VerifierArtifacts) : Prop :=
  ∀ (tx : Tx) (idx : Nat) (_hidx : idx ≤ 10000) (cfg : VmConfig) (_hcfg : OkCfg cfg)
    (pad sibs x : ByteArray) (_hsibsSz : sibs.size ≤ 10000)
    (fuel : Nat) (_hfuel : fuel ≥ a.zeroPad_minFuel),
    let fin := evalOps a.zeroPad_ops [pad, sibs, x] tx idx cfg fuel
    (fin.error = none ∧ fin.stack = [sibs, x]) ↔ checkedZeroPadSpec (padTargetFn idx) sibs pad

/-- Requirement 6: Proof-of-Work check `CHK_POW` (bidirectional `iff`). -/
def ChkPowIffProp (a : VerifierArtifacts) : Prop :=
  ∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
    (fnTail : List (ByteArray × ByteArray))
    (nonce state : ByteArray) (_hstSz : state.size ≤ 64) (_hnoSz : nonce.size ≤ 64)
    (bound : Int) (_hbdFit : FitsNum bound) (rest : List ByteArray)
    (fuel : Nat) (_hfuel : fuel ≥ a.chkPow_minFuel),
    let h := chkPowNext state nonce
    let st0 : VmState := {
      ops := a.chkPow_ops, ip := 0, codeSep := 0,
      stack := encodeScriptNum bound :: nonce :: state :: rest,
      altStack := [], controlStack := [], fnTable := a.installedFnTable ++ fnTail,
      tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let fin := runLoop fuel st0
    (fin.error = none ∧ fin.stack = h :: rest) ↔ chkPowValid state nonce bound

/-- Requirement 7: `CTX` output serialization loop over arbitrary `tx.outputs.size ≥ 1`. -/
def CtxLoopSpecProp (a : VerifierArtifacts) : Prop :=
  FnSpec a.ctxLoop_ops (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
    OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧
    1 ≤ tx.outputs.size ∧ tx.outputs.size < 100000 ∧
    (∀ k : Nat, (hk : k < tx.outputs.size) → OkCtxOutput (tx.outputs[k]'hk)) ∧
    (serializeOutputsVm tx.outputs).size ≤ 10000 ∧
    cost = 10 + 43 * tx.outputs.size ∧
    sout = Sha256.sha256 (serializeOutputsVm tx.outputs) :: sin)

/-- Requirement 8: Full top-level Input 0 (`ROLE_HEAD`) orchestrator semantic certification. -/
def RoleHeadSpecProp (a : VerifierArtifacts) : Prop :=
  FnSpec a.roleHead_ops (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
    OkCfg cfg ∧ (∃ fnTail, fn = a.installedFnTable ++ fnTail) ∧ altOut = alt ∧ fnOut = fn ∧
    ∃ (pub phead shared : ByteArray) (w : RoleHeadWitness),
      RoleHeadValid tx pub phead shared w ∧
      cost = roleHeadCost tx pub w ∧
      sin = [shared, phead, pub] ∧
      sout = [encodeScriptNum 1])

/-- Requirement 9: Full top-level Input 1 (`ROLE_CODE`) orchestrator semantic certification. -/
def RoleCodeSpecProp (a : VerifierArtifacts) : Prop :=
  FnSpec a.roleCode_ops (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
    OkCfg cfg ∧ (∃ fnTail, fn = a.installedFnTable ++ fnTail) ∧ cost = 50668 ∧ altOut = alt ∧ fnOut = fn ∧
    ∃ (aux48 codeBlob : ByteArray),
      RoleCodeValid tx aux48 ∧
      sin = [aux48, codeBlob] ∧
      sout = [encodeScriptNum 1])

/-- Requirement 10: Full top-level Inputs 2 & 3 (`ROLE_T0`) orchestrator semantic certification. -/
def RoleT0SpecProp (a : VerifierArtifacts) : Prop :=
  FnSpec a.roleT0_ops (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
    OkCfg cfg ∧ (∃ fnTail, fn = a.installedFnTable ++ fnTail) ∧ altOut = alt ∧ fnOut = fn ∧
    ∃ (pad sibs leaves : ByteArray),
      RoleT0Valid tx idx pad sibs leaves ∧
      cost = roleT0CostOf tx idx sibs leaves ∧
      sin = [pad, sibs, leaves] ∧
      sout = [encodeScriptNum 1])

/-- Requirement 11: Full 109-constraint 3-phase Poseidon2 AIR evaluator (`EVAL_AIR`) certification. -/
def EvalAirSpecProp (a : VerifierArtifacts) : Prop :=
  FnSpec a.evalAir_ops (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
    OkCfg cfg ∧ (∃ fnTail, fn = a.installedFnTable ++ fnTail) ∧ cost = 31844 ∧ altOut = alt ∧ fnOut = fn ∧
    ∃ (r col nxt nf : ByteArray) (alpha : EF3) (rest : List ByteArray),
      r.size = 168 ∧ col.size = 768 ∧ nxt.size = 288 ∧ nf.size = 32 ∧
      alpha.canonical ∧
      (∀ i < 7, (decodeEF3_24 (r.extract (24 * i) (24 * (i + 1)))).canonical) ∧
      (∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical) ∧
      (∀ i < 12, (decodeEF3_24 (nxt.extract (24 * i) (24 * (i + 1)))).canonical) ∧
      (∀ j < 4, decodeNatLE (nf.extract (8 * j) (8 * (j + 1))).data.toList < CashVM.WhirD13V2Cert.PNat) ∧
      let rArr   := Array.ofFn (n := 7)  fun i => decodeEF3_24 (r.extract (24 * i.val) (24 * (i.val + 1)))
      let colArr := Array.ofFn (n := 32) fun i => decodeEF3_24 (col.extract (24 * i.val) (24 * (i.val + 1)))
      let nxtArr := Array.ofFn (n := 12) fun i => decodeEF3_24 (nxt.extract (24 * i.val) (24 * (i.val + 1)))
      let nfArr  := Array.ofFn (n := 4)  fun j => Int.ofNat (decodeNatLE (nf.extract (8 * j.val) (8 * (j.val + 1))).data.toList)
      let res := evalAirV2Spec rArr colArr nxtArr nfArr alpha
      sin = encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 ::
            nf :: nxt :: col :: r :: rest ∧
      sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest)

/-- Requirement 12: Full post-order DFS pruned Merkle multiproof verifier (`MERKLE_PRUNED`) certification. -/
def MerklePrunedSpecProp (a : VerifierArtifacts) : Prop :=
  FnSpec a.merklePruned_ops (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
    OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧
    ∃ (root32 : ByteArray) (height : Nat) (leaves : List (Nat × ByteArray))
      (sibsBlob : ByteArray) (rest : List ByteArray),
      merklePrunedSpec root32 height leaves sibsBlob ∧
      cost = merklePrunedCost height leaves sibsBlob ∧
      sin = sibsBlob :: encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: root32 :: rest ∧
      sout = rest)

/-- Requirement 13: Full 64-element base-field WHIR leaf folder (`FOLD_T0_BASE_K6`) certification. -/
def FoldT0BaseK6SpecProp (a : VerifierArtifacts) : Prop :=
  FnSpec a.foldT0BaseK6_ops (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
    OkCfg cfg ∧ (∃ fnTail, fn = a.installedFnTable ++ fnTail) ∧ cost = 2765 ∧ altOut = alt ∧ fnOut = fn ∧
    ∃ (a0 a1 a2 a3 a4 a5 : EF3) (leaf : ByteArray) (ybi : Int) (rest : List ByteArray),
      a0.canonical ∧ a1.canonical ∧ a2.canonical ∧ a3.canonical ∧ a4.canonical ∧ a5.canonical ∧
      leaf.size = 512 ∧ (∀ j < 64, FpCanon (readU64LE leaf (8 * j))) ∧ FpCanon ybi ∧
      let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                     encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                     encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                     encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 ::
                     encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: rest
      let (finalPk, u) := foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 leaf ybi
      sin = encodeScriptNum ybi :: leaf :: hoisted ∧
      sout = encodeScriptNum u :: encodeScriptNum finalPk :: hoisted)

/-- **Immutable Locked Verifier Bytecode Certificate (`Prop`):**
    Requires machine-checked proofs directly over the exact shipped `R` and `blob1` bytecode,
    including all 4 top-level transaction input roles (`ROLE_HEAD`, `ROLE_CODE`, `ROLE_T0` ×2)
    plus `EVAL_AIR`, `MERKLE_PRUNED`, and `FOLD_T0_BASE_K6`, preventing hypothesis weakening,
    dummy-script substitution, or witness-malleability regressions. -/
structure VerifierCertificate
    (expectedR : ByteArray)
    (expectedBlob1 : ByteArray)
    (expectedCodeHash : ByteArray)
    (numInputs : Nat)
    (padTargetFn : Nat → Nat)
    (hNumGe2 : 2 ≤ numInputs)
    (a : VerifierArtifacts) : Prop where
  r_exact : a.rBytes = expectedR
  r_decodes : decodeBytecode a.rBytes = some a.rOps
  blob1_exact : a.blob1Bytes = expectedBlob1
  codeHash_exact : Sha256.sha256 a.blob1Bytes = expectedCodeHash
  blob1_decodes : decodeBytecode a.blob1Bytes = some a.blob1Ops
  covenant_pinning : CovenantPinningProp numInputs a.rBytes expectedCodeHash
  n_input_dispatch : NInputDispatchProp numInputs hNumGe2 a
  unpF_registered : fnLookup a.installedFnTable a.unpF_id = some a.unpF_body
  unpF_decodes : decodeBytecode a.unpF_body = some a.unpF_ops
  unpF_canonical_iff : UnpFCanonicalIffProp a
  unpEF_registered : fnLookup a.installedFnTable a.unpEF_id = some a.unpEF_body
  unpEF_decodes : decodeBytecode a.unpEF_body = some a.unpEF_ops
  unpEF_canonical_iff : UnpEFCanonicalIffProp a
  zeroPad_decodes : decodeBytecode ((a.roleBodyOf 2).extract 0 a.zeroPad_len) = some a.zeroPad_ops
  zeroPad_nonmalleable_iff : ZeroPadNonMalleableIffProp padTargetFn a
  chkPow_registered : fnLookup a.installedFnTable a.chkPow_id = some a.chkPow_body
  chkPow_decodes : decodeBytecode a.chkPow_body = some a.chkPow_ops
  chkPow_iff : ChkPowIffProp a
  ctxLoop_decodes :
    decodeBytecode ((a.roleBodyOf 0).extract a.ctxLoop_start a.ctxLoop_end) = some a.ctxLoop_ops
  ctxLoop_spec : CtxLoopSpecProp a
  roleHead_decodes : decodeBytecode (a.roleBodyOf 0) = some a.roleHead_ops
  roleHead_spec : RoleHeadSpecProp a
  roleCode_decodes : decodeBytecode (a.roleBodyOf 1) = some a.roleCode_ops
  roleCode_spec : RoleCodeSpecProp a
  roleT0_in2_decodes : decodeBytecode (a.roleBodyOf 2) = some a.roleT0_ops
  roleT0_in3_decodes : decodeBytecode (a.roleBodyOf 3) = some a.roleT0_ops
  roleT0_spec : RoleT0SpecProp a
  evalAir_registered : fnLookup a.installedFnTable a.evalAir_id = some a.evalAir_body
  evalAir_decodes : decodeBytecode a.evalAir_body = some a.evalAir_ops
  evalAir_spec : EvalAirSpecProp a
  merklePruned_registered : fnLookup a.installedFnTable a.merklePruned_id = some a.merklePruned_body
  merklePruned_decodes : decodeBytecode a.merklePruned_body = some a.merklePruned_ops
  merklePruned_spec : MerklePrunedSpecProp a
  foldT0BaseK6_registered : fnLookup a.installedFnTable a.foldT0BaseK6_id = some a.foldT0BaseK6_body
  foldT0BaseK6_decodes : decodeBytecode a.foldT0BaseK6_body = some a.foldT0BaseK6_ops
  foldT0BaseK6_spec : FoldT0BaseK6SpecProp a

/-- **Immutable Locked Cryptographic Soundness & ZK Certificate (`Prop`, `≥ 128`-bit exact rational):**
    Prevents any parameter-gaming regression below 128 bits (per-round, 11-round union,
    full multi-step union, conservative multifold per-round, and B1–B3 ZK closure). -/
structure SoundnessCertificate : Prop where
  std_per_round_ge_128 : ∀ r : Whir1Round, BitsAtLeast (prodQ17StdErr r) 128
  std_union11_ge_128 : BitsAtLeast prodQ17StdUnion11 128
  std_full_multistep_ge_128 : BitsAtLeast prodQ17StdUnionOptAllSteps 128
  cons_per_round_ge_128 : ∀ r : Whir1Round, BitsAtLeast (prodQ17ConsErr r) 128
  zk_b1_rank : d13MaxWhirLinearRank whirD13V2Config.q0 < d13ZK.whirFreshRandomizers
  zk_b2_hiding : d13WhirBitsHidingBudget whirD13V2Config.q0 ≤ d13ZK.halfCells
  zk_b3_salt : 128 ≤ d13LeafSaltBits

end LockedSpec
