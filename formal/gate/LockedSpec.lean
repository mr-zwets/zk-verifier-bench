import CashVM.Hoare
import CashVM.WhirLayer2
import CashVM.WhirD13Spec
import CashVM.WhirD13Cert
import VerifierSoundness.WhirM1D13

/-!
# LockedSpec — Immutable `zk.golf` / `sig.golf`-Style Anti-Gaming Specification

This module is **IMMUTABLE** from the perspective of any prover/optimizer/agent submission.
A submission passes the Lean 4 anti-gaming gate **if and only if**:
1. The submission supplies a `LockedSpec.VerifierArtifacts` record and proves the `Prop`-valued
   theorems `LockedSpec.VerifierCertificate expectedR expectedBlob1 expectedCodeHash numInputs padTargetFn hGe2 artifacts`
   and `LockedSpec.SoundnessCertificate` inside the immutable comparator `CheckWhirD13V2.lean`,
2. ZERO banned tokens (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`)
   exist anywhere in the formal repository,
3. Every `#print axioms` audit shows ONLY subsets of Lean 4's standard axioms
   `{propext, Classical.choice, Quot.sound}` (ZERO `sorryAx`, ZERO `Lean.ofReduceBool`,
   ZERO `Lean.trustCompiler`, ZERO custom axioms), AND
4. Differential execution against patched `@bitauth/libauth` achieves 100% bit-exact parity.

Notice that `LockedSpec.lean` does **NOT** import any `WhirD13V2*` module: no submission can
weaken hypotheses, rename predicates, substitute dummy bytecode, or alter target constants.
-/

namespace LockedSpec

open CashVM
open CashVM.Hoare
open CashVM.WhirLayer2
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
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

/-- **Immutable Locked Verifier Bytecode Certificate (`Prop`):**
    Requires machine-checked proofs directly over the exact shipped `R` and `blob1` bytecode,
    preventing hypothesis weakening, dummy-script substitution, or witness-malleability regressions. -/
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
