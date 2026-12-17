import CashVM.MiniVmV2CertFlexBisim
import CashVM.MiniVmV2CertEqShift

/-!
# CashVM.MiniVmV2CertRoleHead

Direct zero-`sorry` Lean 4 bytecode certification of the top-level `ROLE_HEAD`
orchestrator (`mv2FnBody_60`, 597 B, 487 ops, 5 loops, 0 ifs) extracted directly
from shipped `8,834`-byte `minivm-v2/code/blob1.hex` (Input 0):

1. Input validation (`DEPTH = 4`, `pub96.size = 96`, `prog320.size = 320`,
   `sha256(prog320) = pub96[0..32)`, `CHK_U64_LOOP` on 32 program immediates + 8 state limbs,
   `phead.size = 6616`, drop `prog320`)
2. Exact BCH-2026 transaction output commitment (`CTX` loop + `ctxHashToLanes32`) &
   domain-separated SHA-256 Fiat-Shamir transcript initialization (`mv2InitStBytes || 0x00 || pub96 || ctxLanes`)
3. Degree-8 universal AIR zero-check sumcheck (`SC_DEG8`, 7 rounds), 6-variable `zcR6` (`144 B`),
   44-element `outerEvals` (`1,056 B`) canonical check, `EQ_FOLD_LOOP` × cross-input `AUX48[0..24]` (`AIR_V`) binding
4. 6-bit cyclic shift sumcheck (`SC_DEG2`, 7 rounds), 11-element next-row Horner combination (`264 B`),
   `EVAL_SHIFT_T` (`fn 79`) final binding
5. 32-element trace Horner + `eta`-combination (`fn 31` `UNP_ADD_DUP3_MUL`), WHIR Round 0 `SC_DEG2`
   (6 rounds, 27-bit fold PoW), `a_final` observation (`3,072 B`), WHIR Final `SC_DEG2` (7 rounds),
   28-bit query PoW (`CHK_POW`), and exact `phead` exhaustion check
6. Exact `776 B` `shared` transcript concatenation check & `SQZ_Q_VERIFY(17, 2^19)` deduplicated
   query index verification
7. Cross-input `a_final` read (`READ_HEAD_EVAL_SLICE`, `inp0[3624..6696)`), `EVAL_FINAL_MLE` ×
   cross-input `AUX48[24..48]` (`W0_V`, `inp1[8838..8886)`) final claim verification,
   full stack drain, and acceptance (`push 1`).

Completes **83 / 83 (100.0%)** full `OP_DEFINE` function certification of shipped `minivm-v2`!
**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**, **ZERO warnings**.
-/

namespace CashVM.MiniVmV2Spec

open CashVM CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert CashVM.WhirD13V2Spec

/-- Exact 32-byte domain-separated SHA-256 initial state (`sha256(domainHeader(cfg))`)
    embedded in `mv2FnBody_60`. -/
def mv2InitStBytes : ByteArray := ByteArray.mk #[
  0x09, 0x55, 0xdc, 0x78, 0x90, 0x4b, 0x9e, 0x9d, 0x23, 0xef, 0xe6, 0x20, 0xc9, 0xca, 0xa2, 0x7f,
  0xe9, 0xd4, 0x39, 0x46, 0x56, 0xcb, 0x56, 0xcb, 0xf1, 0xc2, 0xa1, 0x92, 0x11, 0x89, 0x83, 0xc2
]

/-- Witness bundle for a valid `minivm-v2` `ROLE_HEAD` (`fn 60`) verification transcript. -/
structure MiniVmRoleHeadWitness where
  rt0 : ByteArray
  g0 : ByteArray
  kAlpha : Nat
  ksZc : List Nat
  kEtaZc : Nat
  wsDeg8 : List ScDeg8RoundWitness
  outerEvals : ByteArray
  gSh : ByteArray
  kBetaSh : Nat
  kEtaSh : Nat
  wsShift : List ScDeg2RoundWitness
  shEvals : ByteArray
  kGamma : Nat
  kEta : Nat
  wsWhir0 : List ScDeg2RoundWitness
  aFinal : ByteArray
  wsWhirFin : List ScDeg2RoundWitness
  qNonce8 : ByteArray
  m : Nat
  qBlob : ByteArray
  posBlob : ByteArray
  inp0 : TxInput
  inp1 : TxInput
  aux48 : ByteArray
  mleVal : EF3

/-- Reconstructed `6,616`-byte `phead` proof payload consumed sequentially by `mv2FnBody_60`. -/
def miniVmRoleHeadPhead (w : MiniVmRoleHeadWitness) : ByteArray :=
  w.rt0 ++ w.g0 ++ scDeg8Stream w.wsDeg8 ++ w.outerEvals ++ w.gSh ++
  scDeg2Stream 0 w.wsShift ++ w.shEvals ++ scDeg2Stream 32 w.wsWhir0 ++
  w.aFinal ++ scDeg2Stream 0 w.wsWhirFin ++ w.qNonce8

/-- Initial Fiat-Shamir transcript state `st0` bound to `mv2InitStBytes`, `pub96`, and `tx.outputs`. -/
def miniVmRoleHeadInitSt (tx : Tx) (pub96 : ByteArray) : ByteArray :=
  let ctxLanes := ctxHashToLanes32 (Sha256.sha256 (serializeOutputsVm tx.outputs))
  Sha256.sha256 (((mv2InitStBytes ++ ByteArray.mk #[0x00]) ++ pub96) ++ ctxLanes)

/-- Complete mathematical validity predicate `MiniVmRoleHeadValid tx pub96 prog320 phead shared w`
    capturing every cryptographic check enforced by `mv2FnBody_60` (`ROLE_HEAD`, Input 0). -/
def MiniVmRoleHeadValid (tx : Tx) (pub96 prog320 phead shared : ByteArray) (w : MiniVmRoleHeadWitness) : Prop :=
  -- 1. Universal program & public state validation + proof container sizes
  pub96.size = 96 ∧
  prog320.size = 320 ∧
  Sha256.sha256 prog320 = pub96.extract 0 32 ∧
  (∀ i < 32, FpCanon (Int.ofNat (decodeNatLE ((prog320.extract 64 320).extract (8 * i) (8 * (i + 1))).data.toList))) ∧
  (∀ i < 8, FpCanon (Int.ofNat (decodeNatLE ((pub96.extract 32 96).extract (8 * i) (8 * (i + 1))).data.toList))) ∧
  phead = miniVmRoleHeadPhead w ∧
  w.rt0.size = 32 ∧ w.g0.size = 24 ∧ w.outerEvals.size = 1056 ∧
  w.gSh.size = 24 ∧ w.shEvals.size = 48 ∧ w.aFinal.size = 3072 ∧ w.qNonce8.size = 8 ∧
  w.ksZc.length = 6 ∧ w.wsDeg8.length = 7 ∧ w.wsShift.length = 7 ∧
  w.wsWhir0.length = 6 ∧ w.wsWhirFin.length = 7 ∧
  -- 2. Transaction outputs & cross-input commitments
  1 ≤ tx.outputs.size ∧ tx.outputs.size < 100000 ∧
  (∀ k : Nat, (hk : k < tx.outputs.size) → OkCtxOutput (tx.outputs[k]'hk)) ∧
  (serializeOutputsVm tx.outputs).size ≤ 10000 ∧
  tx.inputs[0]? = some w.inp0 ∧
  6696 ≤ w.inp0.unlockingBytecode.size ∧ w.inp0.unlockingBytecode.size ≤ 10000 ∧
  tx.inputs[1]? = some w.inp1 ∧
  8886 ≤ w.inp1.unlockingBytecode.size ∧ w.inp1.unlockingBytecode.size ≤ 10000 ∧
  w.inp1.unlockingBytecode.extract 8837 8838 = ByteArray.mk #[0x30] ∧
  w.inp1.unlockingBytecode.extract 8838 8886 = w.aux48 ∧
  -- 3. Transcript progression & degree-8 universal AIR zero-check sumcheck
  let st0 := miniVmRoleHeadInitSt tx pub96
  let st1 := obsSpec st0 w.rt0
  let st1' := obsSpec st1 w.g0
  let (st2, alpha) := sqzEfIter w.kAlpha st1'
  let (okZc, (st3, zcR6), _) := sqzEfVec w.ksZc st2 ByteArray.empty
  let (st4, etaZc) := sqzEfIter w.kEtaZc st3
  let g0Val := decodeEF3_24 w.g0
  let clZc0 := EF3.mul etaZc g0Val
  let (okDeg8, (st5, clZc1, rx1), _) := scDeg8Spec w.wsDeg8 st4 clZc0 ByteArray.empty
  let st6 := obsSpec st5 w.outerEvals
  let eqVal := CashVM.WhirD13V2Cert.eqFoldSpec
    (EF3.eqFactor (decodeEF3_24 (zcR6.extract 0 24)) (decodeEF3_24 (rx1.extract 0 24)))
    [(zcR6.extract 24 48, rx1.extract 24 48), (zcR6.extract 48 72, rx1.extract 48 72),
     (zcR6.extract 72 96, rx1.extract 72 96), (zcR6.extract 96 120, rx1.extract 96 120),
     (zcR6.extract 120 144, rx1.extract 120 144)]
  let airV := decodeEF3_24 (w.aux48.extract 0 24)
  let outer43 := decodeEF3_24 (w.outerEvals.extract 1032 1056)
  -- 4. 6-bit cyclic shift sumcheck
  let st6' := obsSpec st6 w.gSh
  let (st7, betaSh) := sqzEfIter w.kBetaSh st6'
  let (st8, etaSh) := sqzEfIter w.kEtaSh st7
  let nextEvals := ((List.range 11).map (fun i =>
    decodeEF3_24 (w.outerEvals.extract (768 + 24 * i) (768 + 24 * (i + 1))))).reverse
  let gShVal := decodeEF3_24 w.gSh
  let clSh0 := EF3.add (EF3.horner betaSh nextEvals) (EF3.mul etaSh gShVal)
  let (okShift, (st9, clSh1, ry1), _) := scDeg2Run 0 w.wsShift st8 clSh0 ByteArray.empty
  let st10 := obsSpec st9 w.shEvals
  let shiftT := evalMinivmShiftTSpec (decodeEF3List rx1 7) (decodeEF3List ry1 7)
  let sh0 := decodeEF3_24 (w.shEvals.extract 0 24)
  let sh1 := decodeEF3_24 (w.shEvals.extract 24 48)
  -- 5. WHIR Round 0 + Final sumcheck + Query PoW
  let (st11, gamma) := sqzEfIter w.kGamma st10
  let (st12, eta) := sqzEfIter w.kEta st11
  let traceEvals := ((List.range 32).map (fun i =>
    decodeEF3_24 (w.outerEvals.extract (24 * i) (24 * (i + 1))))).reverse
  let clW0 := roleHeadWhirClaim (EF3.horner gamma traceEvals) sh0 g0Val outer43 gShVal sh1 eta
  let (okWhir0, (st13, clW1, alphas0), _) := scDeg2Run 32 w.wsWhir0 st12 clW0 ByteArray.empty
  let st14 := obsSpec st13 w.aFinal
  let (okWhirFin, (st15, clFin, alphaFin), _) := scDeg2Run 0 w.wsWhirFin st14 clW1 ByteArray.empty
  let st16 := chkPowNext st15 w.qNonce8
  -- 6. Canonical `shared` transcript prefix (776 B) & query payload
  let sharedPref :=
    (((((((w.rt0 ++ alphas0) ++ alphaFin) ++ rx1) ++ ry1) ++ encodeEF3_24 alpha) ++
      encodeEF3_24 gamma) ++ encodeEF3_24 betaSh) ++ encodeEF3_24 eta
  let aFinalIn0 := w.inp0.unlockingBytecode.extract 3624 6696
  let w0V := decodeEF3_24 (w.aux48.extract 24 48)
  -- Conjunction of all cryptographic checks
  SqzAcceptsAt w.kAlpha st1' ∧
  okZc ∧
  SqzAcceptsAt w.kEtaZc st3 ∧
  g0Val.canonical ∧
  okDeg8 ∧
  (∀ i < 44, (decodeEF3_24 (w.outerEvals.extract (24 * i) (24 * (i + 1)))).canonical) ∧
  airV.canonical ∧
  EF3.add (EF3.mul eqVal airV) (EF3.mul etaZc outer43) = clZc1 ∧
  SqzAcceptsAt w.kBetaSh st6' ∧
  SqzAcceptsAt w.kEtaSh st7 ∧
  gShVal.canonical ∧
  okShift ∧
  sh0.canonical ∧ sh1.canonical ∧
  EF3.add (EF3.mul shiftT sh0) (EF3.mul etaSh sh1) = clSh1 ∧
  SqzAcceptsAt w.kGamma st10 ∧
  SqzAcceptsAt w.kEta st11 ∧
  okWhir0 ∧
  okWhirFin ∧
  chkPowValid st15 w.qNonce8 16 ∧
  shared = ((sharedPref ++ ByteArray.mk #[UInt8.ofNat w.m]) ++ w.qBlob) ++ w.posBlob ∧
  w.m < 256 ∧ w.qBlob.size = 4 * w.m ∧ w.posBlob.size = 17 ∧
  sqzQVerifySpec st16 17 524288 w.qBlob w.posBlob ∧
  (∀ i < 128, (decodeEF3_24 (aFinalIn0.extract (24 * i) (24 * (i + 1)))).canonical) ∧
  evalMleEF3 (decodeEF3List alphaFin 7) (decodeEF3List aFinalIn0 128) = [w.mleVal] ∧
  w0V.canonical ∧
  EF3.mul w.mleVal w0V = clFin

end CashVM.MiniVmV2Spec

namespace CashVM.MiniVmV2Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec

/-! ## Section 1: Exact Shipped Bytecode Decoding (`mv2FnBody_60`, 597 B, 487 ops) -/

private def mv2Fn60_c0 : Array Opcode := #[
  .opDepth, .opSmallInt 4, .opNumEqualVerify, .opSmallInt 3, .opPick, .opSize, .push (.direct 1) (ByteArray.mk #[0x60]), .opNumEqualVerify, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 4, .opPick, .opSize, .push (.direct 2) (ByteArray.mk #[0x40, 0x01]), .opNumEqualVerify, .opDup, .opSha256, .opSmallInt 3, .opRoll, .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x40]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opSmallInt 1, .opPick, .opSize, .opNip, .push (.direct 2) (ByteArray.mk #[0xd8, 0x19]), .opNumEqualVerify, .opSmallInt 2, .opRoll, .opDrop, .opTxOutputCount, .opDup, .opSmallInt 4, .opNum2Bin, .opSwap, .push .op0 ByteArray.empty, .opBegin, .opDup, .opOutputValue, .opSmallInt 8, .opNum2Bin, .opOver, .opOutputTokenCategory, .opSize]
private def mv2Fn60_b0 : List UInt8 := [0x74, 0x54, 0x9d, 0x53, 0x79, 0x82, 0x01, 0x60, 0x9d, 0x01, 0x20, 0x7f, 0x54, 0x79, 0x82, 0x02, 0x40, 0x01, 0x9d, 0x76, 0xa8, 0x53, 0x7a, 0x88, 0x01, 0x40, 0x7f, 0x77, 0x01, 0x29, 0x8a, 0x01, 0x29, 0x8a, 0x51, 0x79, 0x82, 0x77, 0x02, 0xd8, 0x19, 0x9d, 0x52, 0x7a, 0x75, 0xc4, 0x76, 0x54, 0x80, 0x7c, 0x00, 0x65, 0x76, 0xcc, 0x58, 0x80, 0x78, 0xd1, 0x82]
private def mv2Fn60_c1 : Array Opcode := #[
  .opSmallInt 1, .opNum2Bin, .opSwap, .opCat, .opCat, .opOver, .opOutputTokenCommitment, .opSize, .opSmallInt 2, .opNum2Bin, .opSwap, .opCat, .opCat, .opOver, .opOutputTokenAmount, .opSmallInt 8, .opNum2Bin, .opCat, .opOver, .opOutputBytecode, .opSize, .opSmallInt 4, .opNum2Bin, .opSwap, .opCat, .opCat, .opSmallInt 3, .opRoll, .opSwap, .opCat, .opRot, .opRot, .op1Add, .op2Dup, .opNumEqual, .opUntil, .opDrop, .opDrop, .opSha256, .opSmallInt 7, .opSplit, .opSmallInt 7, .opSplit, .opSmallInt 7, .opSplit, .opSmallInt 7, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat]
private def mv2Fn60_b1 : List UInt8 := [0x51, 0x80, 0x7c, 0x7e, 0x7e, 0x78, 0xd2, 0x82, 0x52, 0x80, 0x7c, 0x7e, 0x7e, 0x78, 0xd3, 0x58, 0x80, 0x7e, 0x78, 0xcd, 0x82, 0x54, 0x80, 0x7c, 0x7e, 0x7e, 0x53, 0x7a, 0x7c, 0x7e, 0x7b, 0x7b, 0x8b, 0x6e, 0x9c, 0x66, 0x75, 0x75, 0xa8, 0x57, 0x7f, 0x57, 0x7f, 0x57, 0x7f, 0x57, 0x7f, 0x75, 0x01, 0x00, 0x7e]
private def mv2Fn60_c2 : Array Opcode := #[
  .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .opCat, .push (.direct 32) (ByteArray.mk #[0x09, 0x55, 0xdc, 0x78, 0x90, 0x4b, 0x9e, 0x9d, 0x23, 0xef, 0xe6, 0x20, 0xc9, 0xca, 0xa2, 0x7f, 0xe9, 0xd4, 0x39, 0x46, 0x56, 0xcb, 0x56, 0xcb, 0xf1, 0xc2, 0xa1, 0x92, 0x11, 0x89, 0x83, 0xc2]), .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSmallInt 4, .opPick, .opCat, .opSwap, .opCat, .opSha256, .opSmallInt 2, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opRot, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push .op0 ByteArray.empty, .opSmallInt 6, .opBegin, .opRot, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 3, .opRoll, .opSwap, .opCat, .opRot, .op1Sub, .opDup]
private def mv2Fn60_b2 : List UInt8 := [0x7c, 0x01, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x01, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x01, 0x00, 0x7e, 0x7c, 0x7e, 0x20, 0x09, 0x55, 0xdc, 0x78, 0x90, 0x4b, 0x9e, 0x9d, 0x23, 0xef, 0xe6, 0x20, 0xc9, 0xca, 0xa2, 0x7f, 0xe9, 0xd4, 0x39, 0x46, 0x56, 0xcb, 0x56, 0xcb, 0xf1, 0xc2, 0xa1, 0x92, 0x11, 0x89, 0x83, 0xc2, 0x01, 0x00, 0x7e, 0x54, 0x79, 0x7e, 0x7c, 0x7e, 0xa8, 0x52, 0x7a, 0x01, 0x20, 0x7f, 0x7b, 0x52, 0x79, 0x01, 0x22, 0x8a, 0x01, 0x2e, 0x8a, 0x00, 0x56, 0x65, 0x7b, 0x01, 0x13, 0x8a, 0x53, 0x8a, 0x53, 0x7a, 0x7c, 0x7e, 0x7b, 0x8c, 0x76]
private def mv2Fn60_c3 : Array Opcode := #[
  .opNot, .opUntil, .opDrop, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 3, .opInvoke, .opToAltStack, .opSmallInt 5, .opPick, .opSmallInt 7, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 7, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x4e]), .opInvoke, .opSmallInt 5, .opRoll, .push (.direct 2) (ByteArray.mk #[0x20, 0x04]), .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .opSmallInt 2, .opPick, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 7, .opInvoke, .op2Drop, .opDrop, .opSize]
private def mv2Fn60_b3 : List UInt8 := [0x91, 0x66, 0x75, 0x6b, 0x01, 0x13, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x53, 0x8a, 0x6b, 0x55, 0x79, 0x57, 0x8a, 0x51, 0x8a, 0x57, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x01, 0x4e, 0x8a, 0x55, 0x7a, 0x02, 0x20, 0x04, 0x01, 0x1e, 0x8a, 0x52, 0x79, 0x65, 0x01, 0x18, 0x7f, 0x7c, 0x57, 0x8a, 0x6d, 0x75, 0x82]
private def mv2Fn60_c4 : Array Opcode := #[
  .opNot, .opUntil, .opDrop, .opFromAltStack, .opFromAltStack, .opSmallInt 5, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x27]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x34]), .opInvoke, .opDrop, .opSmallInt 7, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 7, .opInvoke, .opSmallInt 8, .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x04]), .push (.direct 1) (ByteArray.mk #[0x31]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opSmallInt 3, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x3f]), .opInvoke, .opSmallInt 11, .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opSmallInt 7, .opInvoke]
private def mv2Fn60_b4 : List UInt8 := [0x91, 0x66, 0x75, 0x6c, 0x6c, 0x55, 0x79, 0x02, 0x90, 0x00, 0x7f, 0x75, 0x01, 0x27, 0x8a, 0x01, 0x34, 0x8a, 0x75, 0x57, 0x8a, 0x51, 0x8a, 0x53, 0x7a, 0x57, 0x8a, 0x58, 0x79, 0x02, 0x08, 0x04, 0x01, 0x31, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x13, 0x8a, 0x53, 0x8a, 0x6b, 0x53, 0x79, 0x02, 0x00, 0x03, 0x7f, 0x77, 0x02, 0x08, 0x01, 0x7f, 0x75, 0x01, 0x3f, 0x8a, 0x5b, 0x01, 0x33, 0x8a, 0x57, 0x8a]
private def mv2Fn60_c5 : Array Opcode := #[
  .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .push .op0 ByteArray.empty, .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .opSmallInt 9, .opPick, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x4f]), .opInvoke, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opSmallInt 7, .opInvoke, .opSmallInt 1, .opInvoke, .opFromAltStack, .opSmallInt 7, .opInvoke, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x31]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opSmallInt 3, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opSmallInt 3, .opInvoke, .opToAltStack, .opSmallInt 5, .opPick, .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x3f])]
private def mv2Fn60_b5 : List UInt8 := [0x51, 0x8a, 0x52, 0x8a, 0x00, 0x57, 0x01, 0x2d, 0x8a, 0x01, 0x30, 0x01, 0x1e, 0x8a, 0x59, 0x79, 0x54, 0x79, 0x01, 0x4f, 0x8a, 0x55, 0x79, 0x01, 0x18, 0x7f, 0x75, 0x57, 0x8a, 0x51, 0x8a, 0x6c, 0x57, 0x8a, 0x58, 0x79, 0x01, 0x18, 0x01, 0x31, 0x8a, 0x01, 0x13, 0x8a, 0x53, 0x8a, 0x6b, 0x01, 0x13, 0x8a, 0x53, 0x8a, 0x6b, 0x55, 0x79, 0x02, 0x00, 0x03, 0x7f, 0x75, 0x01, 0x3f]
private def mv2Fn60_c6 : Array Opcode := #[
  .opInvoke, .push (.direct 1) (ByteArray.mk #[0x20]), .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .opSmallInt 7, .opInvoke, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 1, .opInvoke, .opSmallInt 13, .opPick, .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke, .opSmallInt 14, .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x04]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke, .opSmallInt 16, .opPick, .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke, .opSmallInt 11, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opSmallInt 7, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 5, .opRoll, .opDrop, .opSmallInt 6, .opRoll]
private def mv2Fn60_b6 : List UInt8 := [0x8a, 0x01, 0x20, 0x01, 0x33, 0x8a, 0x01, 0x18, 0x7f, 0x77, 0x57, 0x8a, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x51, 0x8a, 0x5d, 0x79, 0x01, 0x1f, 0x8a, 0x5e, 0x79, 0x02, 0x08, 0x04, 0x7f, 0x77, 0x01, 0x1f, 0x8a, 0x60, 0x79, 0x01, 0x1f, 0x8a, 0x5b, 0x79, 0x01, 0x18, 0x7f, 0x75, 0x57, 0x8a, 0x52, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x55, 0x7a, 0x75, 0x56, 0x7a]
private def mv2Fn60_c7 : Array Opcode := #[
  .opDrop, .opSmallInt 6, .opRoll, .opDrop, .opSmallInt 7, .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x20]), .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x00, 0x0c]), .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .opRot, .opDrop, .push .op0 ByteArray.empty, .opSmallInt 7, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 7, .opRoll, .opSmallInt 7, .opRoll, .opSmallInt 7, .opRoll, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .opSmallInt 5, .opRoll, .opSmallInt 8, .opSplit, .opSwap, .opSmallInt 6, .opRoll, .opSwap, .opSmallInt 16, .push (.direct 1) (ByteArray.mk #[0x3a]), .opInvoke, .opSwap, .opSize, .opNip, .opNot, .opVerify, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack]
private def mv2Fn60_b7 : List UInt8 := [0x75, 0x56, 0x7a, 0x75, 0x57, 0x7a, 0x75, 0x01, 0x20, 0x56, 0x01, 0x2d, 0x8a, 0x02, 0x00, 0x0c, 0x01, 0x1e, 0x8a, 0x7b, 0x75, 0x00, 0x57, 0x53, 0x7a, 0x53, 0x7a, 0x57, 0x7a, 0x57, 0x7a, 0x57, 0x7a, 0x01, 0x41, 0x8a, 0x55, 0x7a, 0x58, 0x7f, 0x7c, 0x56, 0x7a, 0x7c, 0x60, 0x01, 0x3a, 0x8a, 0x7c, 0x82, 0x77, 0x91, 0x69, 0x6c, 0x6c, 0x6c, 0x6c]
private def mv2Fn60_c8 : Array Opcode := #[
  .opSmallInt 12, .opPick, .opSmallInt 10, .opPick, .opCat, .opSmallInt 6, .opPick, .opCat, .opSmallInt 12, .opPick, .opCat, .opSmallInt 11, .opPick, .opCat, .opSmallInt 1, .opPick, .opCat, .opSmallInt 3, .opPick, .opCat, .opSmallInt 2, .opPick, .opCat, .opSmallInt 4, .opPick, .opCat, .opSmallInt 14, .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x03]), .opSplit, .opToAltStack, .opEqualVerify, .opFromAltStack, .opSmallInt 1, .opSplit, .opSwap, .opSmallInt 14, .opInvoke, .opSmallInt 2, .opLShiftNum, .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opSize, .opNip, .opNot, .opVerify, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x11])]
private def mv2Fn60_b8 : List UInt8 := [0x5c, 0x79, 0x5a, 0x79, 0x7e, 0x56, 0x79, 0x7e, 0x5c, 0x79, 0x7e, 0x5b, 0x79, 0x7e, 0x51, 0x79, 0x7e, 0x53, 0x79, 0x7e, 0x52, 0x79, 0x7e, 0x54, 0x79, 0x7e, 0x5e, 0x79, 0x02, 0x08, 0x03, 0x7f, 0x6b, 0x88, 0x6c, 0x51, 0x7f, 0x7c, 0x5e, 0x8a, 0x52, 0x8d, 0x7f, 0x01, 0x11, 0x7f, 0x82, 0x77, 0x91, 0x69, 0x56, 0x79, 0x01, 0x11]
private def mv2Fn60_c9 : Array Opcode := #[
  .push (.direct 3) (ByteArray.mk #[0x00, 0x00, 0x08]), .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x4c]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x28]), .opInvoke, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x52]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x34]), .opInvoke, .opNip, .opSmallInt 7, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 9, .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 3, .opInvoke, .opEqualVerify, .opBegin, .opDrop, .opDepth, .opNot, .opUntil, .opSmallInt 1]
private def mv2Fn60_b9 : List UInt8 := [0x03, 0x00, 0x00, 0x08, 0x54, 0x7a, 0x54, 0x7a, 0x01, 0x4c, 0x8a, 0x01, 0x28, 0x8a, 0x56, 0x79, 0x01, 0x52, 0x8a, 0x01, 0x34, 0x8a, 0x77, 0x57, 0x8a, 0x51, 0x8a, 0x53, 0x8a, 0x59, 0x7a, 0x59, 0x7a, 0x59, 0x7a, 0x53, 0x8a, 0x88, 0x65, 0x75, 0x74, 0x91, 0x66, 0x51]
private def mv2Fn60_t0 : Array Opcode := mv2Fn60_c0 ++ mv2Fn60_c1
private def mv2Fn60_t1 : Array Opcode := mv2Fn60_c2 ++ mv2Fn60_c3
private def mv2Fn60_t2 : Array Opcode := mv2Fn60_c4 ++ mv2Fn60_c5
private def mv2Fn60_t3 : Array Opcode := mv2Fn60_c6 ++ mv2Fn60_c7
private def mv2Fn60_t4 : Array Opcode := mv2Fn60_c8 ++ mv2Fn60_c9
private def mv2Fn60_u0 : Array Opcode := mv2Fn60_t0 ++ mv2Fn60_t1
private def mv2Fn60_u1 : Array Opcode := mv2Fn60_t2 ++ mv2Fn60_t3
private def mv2Fn60_v0 : Array Opcode := mv2Fn60_u0 ++ mv2Fn60_u1
def mv2FnOps_60 : Array Opcode := mv2Fn60_v0 ++ mv2Fn60_t4

private def mv2Fn60_bChunks : List (List UInt8) :=
  [mv2Fn60_b0, mv2Fn60_b1, mv2Fn60_b2, mv2Fn60_b3, mv2Fn60_b4,
   mv2Fn60_b5, mv2Fn60_b6, mv2Fn60_b7, mv2Fn60_b8, mv2Fn60_b9]
private def mv2Fn60_oChunks : List (Array Opcode) :=
  [mv2Fn60_c0, mv2Fn60_c1, mv2Fn60_c2, mv2Fn60_c3, mv2Fn60_c4,
   mv2Fn60_c5, mv2Fn60_c6, mv2Fn60_c7, mv2Fn60_c8, mv2Fn60_c9]

set_option maxRecDepth 120000 in
theorem decode_mv2FnBody_60 : decodeBytecode mv2FnBody_60 = some mv2FnOps_60 := by
  apply decode_of_chunks_eq mv2FnBody_60 mv2FnOps_60 mv2Fn60_bChunks mv2Fn60_oChunks
  · decide
  · simp only [mv2FnOps_60, mv2Fn60_v0, mv2Fn60_u0, mv2Fn60_u1, mv2Fn60_t0, mv2Fn60_t1, mv2Fn60_t2, mv2Fn60_t3, mv2Fn60_t4,
               mv2Fn60_oChunks, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by dsimp [mv2Fn60_bChunks] at h1; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [mv2Fn60_bChunks, mv2Fn60_oChunks, List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  · intro o ho; simp only [mv2Fn60_oChunks, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem mv2Fn60_sz_c0 : mv2Fn60_c0.size = 50 := rfl
private theorem mv2Fn60_sz_c1 : mv2Fn60_c1.size = 50 := rfl
private theorem mv2Fn60_sz_c2 : mv2Fn60_c2.size = 50 := rfl
private theorem mv2Fn60_sz_c3 : mv2Fn60_c3.size = 50 := rfl
private theorem mv2Fn60_sz_c4 : mv2Fn60_c4.size = 50 := rfl
private theorem mv2Fn60_sz_c5 : mv2Fn60_c5.size = 50 := rfl
private theorem mv2Fn60_sz_c6 : mv2Fn60_c6.size = 50 := rfl
private theorem mv2Fn60_sz_c7 : mv2Fn60_c7.size = 50 := rfl
private theorem mv2Fn60_sz_c8 : mv2Fn60_c8.size = 50 := rfl
private theorem mv2Fn60_sz_c9 : mv2Fn60_c9.size = 37 := rfl
private theorem mv2Fn60_sz_t0 : mv2Fn60_t0.size = 100 := by simp [mv2Fn60_t0, Array.size_append, mv2Fn60_sz_c0, mv2Fn60_sz_c1]
private theorem mv2Fn60_sz_t1 : mv2Fn60_t1.size = 100 := by simp [mv2Fn60_t1, Array.size_append, mv2Fn60_sz_c2, mv2Fn60_sz_c3]
private theorem mv2Fn60_sz_t2 : mv2Fn60_t2.size = 100 := by simp [mv2Fn60_t2, Array.size_append, mv2Fn60_sz_c4, mv2Fn60_sz_c5]
private theorem mv2Fn60_sz_t3 : mv2Fn60_t3.size = 100 := by simp [mv2Fn60_t3, Array.size_append, mv2Fn60_sz_c6, mv2Fn60_sz_c7]
private theorem mv2Fn60_sz_t4 : mv2Fn60_t4.size = 87 := by simp [mv2Fn60_t4, Array.size_append, mv2Fn60_sz_c8, mv2Fn60_sz_c9]
private theorem mv2Fn60_sz_u0 : mv2Fn60_u0.size = 200 := by simp [mv2Fn60_u0, Array.size_append, mv2Fn60_sz_t0, mv2Fn60_sz_t1]
private theorem mv2Fn60_sz_u1 : mv2Fn60_u1.size = 200 := by simp [mv2Fn60_u1, Array.size_append, mv2Fn60_sz_t2, mv2Fn60_sz_t3]
private theorem mv2Fn60_sz_v0 : mv2Fn60_v0.size = 400 := by simp [mv2Fn60_v0, Array.size_append, mv2Fn60_sz_u0, mv2Fn60_sz_u1]
theorem mv2FnOps_60_size : mv2FnOps_60.size = 487 := by simp [mv2FnOps_60, Array.size_append, mv2Fn60_sz_v0, mv2Fn60_sz_t4]

private theorem ip60 (k : Nat) (h : k < 487) : k < mv2FnOps_60.size := by rw [mv2FnOps_60_size]; exact h

private theorem mrhGetL {a b : Array Opcode} {i : Nat} (hi : i < a.size) :
    (a ++ b)[i]'(by rw [Array.size_append]; omega) = a[i]'hi :=
  Array.getElem_append_left hi

private theorem mrhGetR {a b : Array Opcode} {i : Nat} (hi : i < b.size) :
    (a ++ b)[a.size + i]'(by rw [Array.size_append]; omega) = b[i]'hi := by
  rw [Array.getElem_append_right (Nat.le_add_right a.size i)]; simp

private theorem mrhArrIdxEq {α : Type} (a : Array α) {i j : Nat} (hij : i = j) (hi : i < a.size) (hj : j < a.size) :
    a[i]'hi = a[j]'hj := by subst hij; rfl

private theorem mv2Fn60_op_u0 {i : Nat} (hi : i < 200) :
    mv2FnOps_60[i]'(by rw [mv2FnOps_60_size]; omega) = mv2Fn60_u0[i]'(by rw [mv2Fn60_sz_u0]; exact hi) := by
  simp only [mv2FnOps_60]
  rw [mrhGetL (by rw [mv2Fn60_sz_v0]; omega)]
  simp only [mv2Fn60_v0]
  exact mrhGetL (by rw [mv2Fn60_sz_u0]; exact hi)

private theorem mv2Fn60_op_u1 {i : Nat} (hi : i < 200) :
    mv2FnOps_60[200 + i]'(by rw [mv2FnOps_60_size]; omega) = mv2Fn60_u1[i]'(by rw [mv2Fn60_sz_u1]; exact hi) := by
  simp only [mv2FnOps_60]
  rw [mrhGetL (by rw [mv2Fn60_sz_v0]; omega)]
  simp only [mv2Fn60_v0]
  have h := mrhGetR (a := mv2Fn60_u0) (b := mv2Fn60_u1) (by rw [mv2Fn60_sz_u1]; exact hi : i < mv2Fn60_u1.size)
  simpa only [mv2Fn60_sz_u0] using h

private theorem mv2Fn60_op_t4 {i : Nat} (hi : i < 87) :
    mv2FnOps_60[400 + i]'(by rw [mv2FnOps_60_size]; omega) = mv2Fn60_t4[i]'(by rw [mv2Fn60_sz_t4]; exact hi) := by
  simp only [mv2FnOps_60]
  have h := mrhGetR (a := mv2Fn60_v0) (b := mv2Fn60_t4) (by rw [mv2Fn60_sz_t4]; exact hi : i < mv2Fn60_t4.size)
  simpa only [mv2Fn60_sz_v0] using h

private theorem mv2Fn60_op_c0 (i : Nat) (hi : i < 50) :
    mv2FnOps_60[i]'(by rw [mv2FnOps_60_size]; omega) = mv2Fn60_c0[i]'hi := by
  rw [mv2Fn60_op_u0 (by omega)]
  simp only [mv2Fn60_u0]
  rw [mrhGetL (by rw [mv2Fn60_sz_t0]; omega)]
  simp only [mv2Fn60_t0]
  exact mrhGetL hi

private theorem mv2Fn60_op_c1 (i : Nat) (hi : i < 50) :
    mv2FnOps_60[50 + i]'(by rw [mv2FnOps_60_size]; omega) = mv2Fn60_c1[i]'hi := by
  rw [mv2Fn60_op_u0 (by omega)]
  simp only [mv2Fn60_u0]
  rw [mrhGetL (by rw [mv2Fn60_sz_t0]; omega)]
  simp only [mv2Fn60_t0]
  have h := mrhGetR (a := mv2Fn60_c0) (b := mv2Fn60_c1) (hi : i < mv2Fn60_c1.size)
  simpa only [mv2Fn60_sz_c0] using h

private theorem mv2Fn60_op_c2 (i : Nat) (hi : i < 50) :
    mv2FnOps_60[100 + i]'(by rw [mv2FnOps_60_size]; omega) = mv2Fn60_c2[i]'hi := by
  rw [mv2Fn60_op_u0 (by omega)]
  simp only [mv2Fn60_u0]
  have h := mrhGetR (a := mv2Fn60_t0) (b := mv2Fn60_t1) (by rw [mv2Fn60_sz_t1]; omega : i < mv2Fn60_t1.size)
  simp only [mv2Fn60_sz_t0] at h
  rw [h]; simp only [mv2Fn60_t1]
  exact mrhGetL hi

private theorem mv2Fn60_op_c3 (i : Nat) (hi : i < 50) :
    mv2FnOps_60[150 + i]'(by rw [mv2FnOps_60_size]; omega) = mv2Fn60_c3[i]'hi := by
  rw [mv2Fn60_op_u0 (by omega)]
  simp only [mv2Fn60_u0]
  have h := mrhGetR (a := mv2Fn60_t0) (b := mv2Fn60_t1) (i := 50 + i) (by rw [mv2Fn60_sz_t1]; omega)
  simp only [mv2Fn60_sz_t0] at h
  rw [mrhArrIdxEq (mv2Fn60_t0 ++ mv2Fn60_t1) (show 150 + i = 100 + (50 + i) by omega)
        (by rw [Array.size_append, mv2Fn60_sz_t0, mv2Fn60_sz_t1]; omega)
        (by rw [Array.size_append, mv2Fn60_sz_t0, mv2Fn60_sz_t1]; omega), h]
  simp only [mv2Fn60_t1]
  have h2 := mrhGetR (a := mv2Fn60_c2) (b := mv2Fn60_c3) (hi : i < mv2Fn60_c3.size)
  simpa only [mv2Fn60_sz_c2] using h2

private theorem mv2Fn60_op_c4 (i : Nat) (hi : i < 50) :
    mv2FnOps_60[200 + i]'(by rw [mv2FnOps_60_size]; omega) = mv2Fn60_c4[i]'hi := by
  rw [mv2Fn60_op_u1 (by omega)]
  simp only [mv2Fn60_u1]
  rw [mrhGetL (by rw [mv2Fn60_sz_t2]; omega)]
  simp only [mv2Fn60_t2]
  exact mrhGetL hi

private theorem mv2Fn60_op_c5 (i : Nat) (hi : i < 50) :
    mv2FnOps_60[250 + i]'(by rw [mv2FnOps_60_size]; omega) = mv2Fn60_c5[i]'hi := by
  rw [mrhArrIdxEq mv2FnOps_60 (show 250 + i = 200 + (50 + i) by omega) (by rw [mv2FnOps_60_size]; omega) (by rw [mv2FnOps_60_size]; omega)]
  rw [mv2Fn60_op_u1 (by omega)]
  simp only [mv2Fn60_u1]
  rw [mrhGetL (by rw [mv2Fn60_sz_t2]; omega)]
  simp only [mv2Fn60_t2]
  have h := mrhGetR (a := mv2Fn60_c4) (b := mv2Fn60_c5) (hi : i < mv2Fn60_c5.size)
  simpa only [mv2Fn60_sz_c4] using h

private theorem mv2Fn60_op_c6 (i : Nat) (hi : i < 50) :
    mv2FnOps_60[300 + i]'(by rw [mv2FnOps_60_size]; omega) = mv2Fn60_c6[i]'hi := by
  rw [mrhArrIdxEq mv2FnOps_60 (show 300 + i = 200 + (100 + i) by omega) (by rw [mv2FnOps_60_size]; omega) (by rw [mv2FnOps_60_size]; omega)]
  rw [mv2Fn60_op_u1 (by omega)]
  simp only [mv2Fn60_u1]
  have h := mrhGetR (a := mv2Fn60_t2) (b := mv2Fn60_t3) (by rw [mv2Fn60_sz_t3]; omega : i < mv2Fn60_t3.size)
  simp only [mv2Fn60_sz_t2] at h
  rw [h]; simp only [mv2Fn60_t3]
  exact mrhGetL hi

private theorem mv2Fn60_op_c7 (i : Nat) (hi : i < 50) :
    mv2FnOps_60[350 + i]'(by rw [mv2FnOps_60_size]; omega) = mv2Fn60_c7[i]'hi := by
  rw [mrhArrIdxEq mv2FnOps_60 (show 350 + i = 200 + (150 + i) by omega) (by rw [mv2FnOps_60_size]; omega) (by rw [mv2FnOps_60_size]; omega)]
  rw [mv2Fn60_op_u1 (by omega)]
  simp only [mv2Fn60_u1]
  have h := mrhGetR (a := mv2Fn60_t2) (b := mv2Fn60_t3) (i := 50 + i) (by rw [mv2Fn60_sz_t3]; omega)
  simp only [mv2Fn60_sz_t2] at h
  rw [mrhArrIdxEq (mv2Fn60_t2 ++ mv2Fn60_t3) (show 150 + i = 100 + (50 + i) by omega)
        (by rw [Array.size_append, mv2Fn60_sz_t2, mv2Fn60_sz_t3]; omega)
        (by rw [Array.size_append, mv2Fn60_sz_t2, mv2Fn60_sz_t3]; omega), h]
  simp only [mv2Fn60_t3]
  have h2 := mrhGetR (a := mv2Fn60_c6) (b := mv2Fn60_c7) (hi : i < mv2Fn60_c7.size)
  simpa only [mv2Fn60_sz_c6] using h2

private theorem mv2Fn60_op_c8 (i : Nat) (hi : i < 50) :
    mv2FnOps_60[400 + i]'(by rw [mv2FnOps_60_size]; omega) = mv2Fn60_c8[i]'hi := by
  rw [mv2Fn60_op_t4 (by omega)]
  simp only [mv2Fn60_t4]
  exact mrhGetL hi

private theorem mv2Fn60_op_c9 (i : Nat) (hi : i < 37) :
    mv2FnOps_60[450 + i]'(by rw [mv2FnOps_60_size]; omega) = mv2Fn60_c9[i]'hi := by
  rw [mrhArrIdxEq mv2FnOps_60 (show 450 + i = 400 + (50 + i) by omega) (by rw [mv2FnOps_60_size]; omega) (by rw [mv2FnOps_60_size]; omega)]
  rw [mv2Fn60_op_t4 (by omega)]
  simp only [mv2Fn60_t4]
  have h := mrhGetR (a := mv2Fn60_c8) (b := mv2Fn60_c9) (hi : i < mv2Fn60_c9.size)
  simpa only [mv2Fn60_sz_c8] using h

/-! ## Section 2: Constant Encodings & Structural Helpers -/

private theorem mrh_enc_1 : encodeScriptNum (Int.ofNat 1) = ByteArray.mk #[0x01] :=
  encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mrh_enc_2 : encodeScriptNum (Int.ofNat 2) = ByteArray.mk #[0x02] :=
  encodeScriptNum_of_pos_bytes 2 [0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mrh_enc_3 : encodeScriptNum (Int.ofNat 3) = ByteArray.mk #[0x03] :=
  encodeScriptNum_of_pos_bytes 3 [0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mrh_enc_7 : encodeScriptNum (Int.ofNat 7) = ByteArray.mk #[0x07] :=
  encodeScriptNum_of_pos_bytes 7 [0x07] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mrh_enc_14 : encodeScriptNum (Int.ofNat 14) = ByteArray.mk #[0x0e] :=
  encodeScriptNum_of_pos_bytes 14 [0x0e] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mrh_enc_17 : encodeScriptNum (Int.ofNat 17) = ByteArray.mk #[0x11] :=
  encodeScriptNum_of_pos_bytes 17 [0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mrh_enc_24 : encodeScriptNum (Int.ofNat 24) = ByteArray.mk #[0x18] :=
  encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mrh_enc_32 : encodeScriptNum (Int.ofNat 32) = ByteArray.mk #[0x20] :=
  encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mrh_enc_48 : encodeScriptNum (Int.ofNat 48) = ByteArray.mk #[0x30] :=
  encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mrh_enc_64 : encodeScriptNum (Int.ofNat 64) = ByteArray.mk #[0x40] :=
  encodeScriptNum_of_pos_bytes 64 [0x40] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mrh_enc_96 : encodeScriptNum (Int.ofNat 96) = ByteArray.mk #[0x60] :=
  encodeScriptNum_of_pos_bytes 96 [0x60] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mrh_enc_144 : encodeScriptNum (Int.ofNat 144) = ByteArray.mk #[0x90, 0x00] :=
  encodeScriptNum_of_pos_bytes 144 [0x90] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mrh_enc_264 : encodeScriptNum (Int.ofNat 264) = ByteArray.mk #[0x08, 0x01] :=
  encodeScriptNum_of_pos_bytes 264 [0x08, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mrh_enc_320 : encodeScriptNum (Int.ofNat 320) = ByteArray.mk #[0x40, 0x01] :=
  encodeScriptNum_of_pos_bytes 320 [0x40, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mrh_enc_768 : encodeScriptNum (Int.ofNat 768) = ByteArray.mk #[0x00, 0x03] :=
  encodeScriptNum_of_pos_bytes 768 [0x00, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mrh_enc_776 : encodeScriptNum (Int.ofNat 776) = ByteArray.mk #[0x08, 0x03] :=
  encodeScriptNum_of_pos_bytes 776 [0x08, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mrh_enc_1032 : encodeScriptNum (Int.ofNat 1032) = ByteArray.mk #[0x08, 0x04] :=
  encodeScriptNum_of_pos_bytes 1032 [0x08, 0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mrh_enc_1056 : encodeScriptNum (Int.ofNat 1056) = ByteArray.mk #[0x20, 0x04] :=
  encodeScriptNum_of_pos_bytes 1056 [0x20, 0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mrh_enc_3072 : encodeScriptNum (Int.ofNat 3072) = ByteArray.mk #[0x00, 0x0c] :=
  encodeScriptNum_of_pos_bytes 3072 [0x00, 0x0c] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mrh_enc_6616 : encodeScriptNum (Int.ofNat 6616) = ByteArray.mk #[0xd8, 0x19] :=
  encodeScriptNum_of_pos_bytes 6616 [0xd8, 0x19] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mrh_enc_524288 : encodeScriptNum (Int.ofNat 524288) = ByteArray.mk #[0x00, 0x00, 0x08] :=
  encodeScriptNum_of_pos_bytes 524288 [0x00, 0x00, 0x08] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem mrh_lk_small {fn : List (ByteArray × ByteArray)} (htbl : HasMiniVmV2Table fn)
    (n : Nat) (b : UInt8) (body : ByteArray)
    (henc : encodeScriptNum (Int.ofNat n) = ByteArray.mk #[b])
    (hlk : fnLookup miniVmV2_fnTable (ByteArray.mk #[b]) = some body) :
    fnLookup fn (encodeScriptNum (Int.ofNat n)) = some body := by
  rw [henc]; exact mv2FnLookup_of_hasTable htbl hlk

private theorem mrh_ba_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  change (a ++ b).data.size = a.data.size + b.data.size
  rw [ba_data_append, Array.size_append]

private theorem mrh_ba_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ba_ext; simp only [ba_data_append, Array.append_assoc]

private theorem mrh_ba_extract_full (a : ByteArray) : a.extract 0 a.size = a := by
  apply ba_ext; rw [ba_data_extract a 0 a.size (Nat.zero_le _)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_drop_take, List.drop_zero, Nat.sub_zero]
  exact List.take_of_length_le (Nat.le_refl _)

private theorem mrh_ba_extract_left {a b : ByteArray} {n : Nat} (ha : a.size = n) :
    (a ++ b).extract 0 n = a := by
  rw [← ha]; apply ba_ext
  rw [ba_data_extract (a ++ b) 0 a.size (Nat.zero_le _)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_drop_take, ba_data_append, Array.toList_append,
             List.drop_zero, Nat.sub_zero]
  exact List.take_left' rfl

private theorem mrh_ba_extract_right {a b : ByteArray} {n : Nat} (ha : a.size = n) :
    (a ++ b).extract n (a ++ b).size = b := by
  rw [← ha]; apply ba_ext
  have hle : a.size ≤ (a ++ b).size := by rw [mrh_ba_size_append]; omega
  rw [ba_data_extract (a ++ b) a.size (a ++ b).size hle]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_drop_take, ba_data_append, Array.toList_append]
  have hdrop : List.drop a.size (a.data.toList ++ b.data.toList) = b.data.toList := List.drop_left' rfl
  rw [hdrop, mrh_ba_size_append, Nat.add_sub_cancel_left]
  exact List.take_of_length_le (Nat.le_refl _)

private theorem mrh_encodeNotInt_nat (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum 1 = ByteArray.mk #[1]
    exact encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by simp [BEq.beq]; omega
    have h2 : (m + 1 == 0) = false := by simp [BEq.beq]
    rw [h1, h2]; rfl

private theorem mrh_ofNat_succ_sub_one (n : Nat) : Int.ofNat (n + 1) - 1 = Int.ofNat n := by
  simp only [Int.ofNat_eq_coe]; omega

private theorem mrh_padScriptNum_some_of_isSome (bs : ByteArray) (len : Nat)
    (h : (padScriptNum bs len).isSome = true) :
    padScriptNum bs len = some (match padScriptNum bs len with | some b => b | none => ByteArray.empty) := by
  cases hp : padScriptNum bs len with
  | none => rw [hp] at h; exact Bool.noConfusion h
  | some b => rfl

private theorem mrh_padScriptNum_nat_u32 (n : Nat) (h : n < 256 ^ 3) :
    (padScriptNum (encodeScriptNum (Int.ofNat n)) 4).isSome = true := by
  have hlen : (encodeScriptNum (Int.ofNat n)).data.toList.length ≤ 4 := by
    have hnat : (encodeNatLE n).length ≤ 3 := encodeNatLE_length_le 3 n h
    change (encodeScriptNumBytes (Int.ofNat n)).length ≤ 4
    cases n with
    | zero => simp [encodeScriptNumBytes]
    | succ m =>
      unfold encodeScriptNumBytes; dsimp only
      have ha := attachSign_length_le false (encodeNatLE (m + 1))
      omega
  unfold padScriptNum padScriptNumBytes
  have hng : ¬ ((encodeScriptNum (Int.ofNat n)).data.toList.length > 4) := by omega
  simp only [hng, ↓reduceIte]
  split <;> rfl

private theorem mrh_sqzEfIter_st_size (k : Nat) (st : ByteArray) : (sqzEfIter k st).1.size = 32 := by
  induction k generalizing st with
  | zero => exact sha256_size _
  | succ _ ih => exact ih _

private theorem mrh_encodeEF3_24_size (a : EF3) : (encodeEF3_24 a).size = 24 := by
  unfold encodeEF3_24
  rw [mrh_ba_size_append, mrh_ba_size_append]
  change (encodeNatFixed 8 a.c0.toNat).length + (encodeNatFixed 8 a.c1.toNat).length + (encodeNatFixed 8 a.c2.toNat).length = 24
  simp [encodeNatFixed_length]

private theorem mrh_decodeEF3_24_encode (a : EF3) (ha : a.canonical) :
    decodeEF3_24 (encodeEF3_24 a) = a := by
  have h0 := fpCanon_toNat_lt ha.1; have h1 := fpCanon_toNat_lt ha.2.1; have h2 := fpCanon_toNat_lt ha.2.2
  have hPlt : PNat < 256 ^ 8 := by decide
  have hsz : ∀ n : Nat, (ByteArray.mk (encodeNatFixed 8 n).toArray).size = 8 := fun n => by
    change (encodeNatFixed 8 n).length = 8; exact encodeNatFixed_length 8 n
  let b0 := ByteArray.mk (encodeNatFixed 8 a.c0.toNat).toArray
  let b1 := ByteArray.mk (encodeNatFixed 8 a.c1.toNat).toArray
  let b2 := ByteArray.mk (encodeNatFixed 8 a.c2.toNat).toArray
  have heq : encodeEF3_24 a = b0 ++ (b1 ++ b2) := by
    unfold encodeEF3_24; exact mrh_ba_append_assoc b0 b1 b2
  have he0 : (encodeEF3_24 a).extract 0 8 = b0 := by rw [heq]; exact mrh_ba_extract_left (hsz _)
  have he1 : (encodeEF3_24 a).extract 8 16 = b1 := by
    have hr := mrh_ba_extract_right (a := b0) (b := b1 ++ b2) (hsz _)
    have h1' : ((b0 ++ (b1 ++ b2)).extract 8 (b0 ++ (b1 ++ b2)).size).extract 0 8 = b1 := by
      rw [hr]; exact mrh_ba_extract_left (hsz _)
    have htot : (b0 ++ (b1 ++ b2)).size = 24 := by rw [mrh_ba_size_append, mrh_ba_size_append, hsz, hsz, hsz]
    have hex := ba_extract_extract (b0 ++ (b1 ++ b2)) 8 (b0 ++ (b1 ++ b2)).size 0 8 (by omega) (by rw [htot]; omega)
    rw [Nat.add_zero] at hex; rw [heq, ← hex, h1']
  have he2 : (encodeEF3_24 a).extract 16 24 = b2 := by
    have htot : (encodeEF3_24 a).size = 24 := mrh_encodeEF3_24_size a
    have hr := mrh_ba_extract_right (a := b0 ++ b1) (b := b2) (by rw [mrh_ba_size_append, hsz, hsz])
    change ((b0 ++ b1) ++ b2).extract 16 24 = b2
    have htot2 : ((b0 ++ b1) ++ b2).size = 24 := htot
    rw [← htot2]; exact hr
  unfold decodeEF3_24; rw [he0, he1, he2]
  have hd : ∀ (x : Int), FpCanon x →
      decodeScriptNum (ByteArray.mk (encodeNatFixed 8 x.toNat).toArray ++ ByteArray.mk #[0x00]) = x := by
    intro x hx
    have hlt := fpCanon_toNat_lt hx
    have h9 : encodeNatFixed 8 x.toNat ++ [0x00] = encodeNatFixed 9 x.toNat := by
      have hgen : ∀ (k n : Nat), n < 256 ^ k → encodeNatFixed k n ++ [0x00] = encodeNatFixed (k + 1) n := by
        intro k; induction k with
        | zero => intro n hn; have hn0 : n = 0 := Nat.lt_one_iff.mp hn; rw [hn0]; rfl
        | succ k' ih =>
          intro n hn; unfold encodeNatFixed; rw [List.cons_append]; congr 1
          exact ih (n / 256) (by have hp : 256 ^ (k' + 1) = 256 ^ k' * 256 := Nat.pow_succ _ _; omega)
      exact hgen 8 x.toNat (by omega)
    have hba : ByteArray.mk (encodeNatFixed 8 x.toNat).toArray ++ ByteArray.mk #[0x00] =
        ByteArray.mk (encodeNatFixed 9 x.toNat).toArray := by
      apply ba_ext; apply Array.toList_inj.mp
      simp only [ba_data_append, Array.toList_append, List.toList_toArray]; exact h9
    rw [hba]; unfold decodeScriptNum; simp only [List.toList_toArray]
    rw [decodeScriptNumBytes_encodeNatFixed 8 x.toNat (Nat.lt_trans hlt (by decide)), ofNat_toNat_eq hx.1]
  rw [hd a.c0 ha.1, hd a.c1 ha.2.1, hd a.c2 ha.2.2]

private theorem mrh_extract_append_lt {a b : ByteArray} {s e : Nat} (hle : s ≤ e) (he : e ≤ a.size) :
    (a ++ b).extract s e = a.extract s e := by
  have h1 := ba_extract_extract (a ++ b) 0 a.size s (e - s) (by omega) (by omega)
  rw [mrh_ba_extract_left rfl, Nat.zero_add, Nat.add_sub_of_le hle] at h1; exact h1.symm

private theorem mrh_extract_append_ge {a b : ByteArray} {s e : Nat} (hge : a.size ≤ s) (hle : s ≤ e) (he : e ≤ (a ++ b).size) :
    (a ++ b).extract s e = b.extract (s - a.size) (e - a.size) := by
  have h1 := ba_extract_extract (a ++ b) a.size (a ++ b).size (s - a.size) (e - s) (by omega) (by omega)
  rw [mrh_ba_extract_right rfl] at h1
  simpa only [Nat.add_sub_cancel' hge, show s - a.size + (e - s) = e - a.size by omega,
              show s + (e - s) = e by omega] using h1.symm

private theorem mrh_sqzEfVec_props (ks : List Nat) (st acc : ByteArray)
    (hok : (sqzEfVec ks st acc).1)
    (haccCan : ∀ i, 24 * (i + 1) ≤ acc.size → (decodeEF3_24 (acc.extract (24 * i) (24 * (i + 1)))).canonical)
    (haccMod : acc.size % 24 = 0) :
    let (_, (st', acc'), _) := sqzEfVec ks st acc
    (ks ≠ [] → st'.size = 32) ∧
    acc'.size = acc.size + 24 * ks.length ∧
    (∀ i, 24 * (i + 1) ≤ acc'.size → (decodeEF3_24 (acc'.extract (24 * i) (24 * (i + 1)))).canonical) := by
  induction ks generalizing st acc with
  | nil => refine ⟨fun h => absurd rfl h, by simp [sqzEfVec], haccCan⟩
  | cons k rest ih =>
    rcases hok with ⟨haccK, _, hokRest⟩
    let st1 := (sqzEfIter k st).1
    let r := (sqzEfIter k st).2
    let acc1 := acc ++ encodeEF3_24 r
    have hrC : r.canonical := sqzEfIter_canonical k st haccK
    have hacc1Sz : acc1.size = acc.size + 24 := by dsimp only [acc1]; rw [mrh_ba_size_append, mrh_encodeEF3_24_size]
    have hacc1Can : ∀ i, 24 * (i + 1) ≤ acc1.size → (decodeEF3_24 (acc1.extract (24 * i) (24 * (i + 1)))).canonical := by
      intro i hi
      by_cases hlt : 24 * (i + 1) ≤ acc.size
      · rw [show acc1.extract (24 * i) (24 * (i + 1)) = acc.extract (24 * i) (24 * (i + 1)) from mrh_extract_append_lt (by omega) hlt]
        exact haccCan i hlt
      · rw [show acc1.extract (24 * i) (24 * (i + 1)) = (encodeEF3_24 r).extract (24 * i - acc.size) (24 * (i + 1) - acc.size) from mrh_extract_append_ge (by omega) (by omega) hi]
        rw [show 24 * i - acc.size = 0 by omega, show 24 * (i + 1) - acc.size = 24 by omega, ← mrh_encodeEF3_24_size r, mrh_ba_extract_full, mrh_decodeEF3_24_encode r hrC]
        exact hrC
    have ⟨hstR, hszR, hcanR⟩ := ih st1 acc1 hokRest hacc1Can (by omega)
    refine ⟨?_, ?_, hcanR⟩
    · intro _; cases rest with | nil => exact mrh_sqzEfIter_st_size k st | cons _ _ => exact hstR (List.cons_ne_nil _ _)
    · simp only [sqzEfVec, List.length_cons]; rw [hszR, hacc1Sz]; omega

private theorem mrh_scDeg8Spec_props (ws : List ScDeg8RoundWitness) (st : ByteArray) (cl : EF3) (ch : ByteArray)
    (hok : (scDeg8Spec ws st cl ch).1)
    (hchCan : ∀ i, 24 * (i + 1) ≤ ch.size → (decodeEF3_24 (ch.extract (24 * i) (24 * (i + 1)))).canonical)
    (hchMod : ch.size % 24 = 0) :
    let (_, (st', cl', ch'), _) := scDeg8Spec ws st cl ch
    (ws ≠ [] → st'.size = 32 ∧ cl'.canonical) ∧
    (scDeg8Stream ws).size = 192 * ws.length ∧
    ch'.size = ch.size + 24 * ws.length ∧
    (∀ i, 24 * (i + 1) ≤ ch'.size → (decodeEF3_24 (ch'.extract (24 * i) (24 * (i + 1)))).canonical) := by
  induction ws generalizing st cl ch with
  | nil => refine ⟨fun h => absurd rfl h, rfl, by simp [scDeg8Spec], hchCan⟩
  | cons w rem ih =>
    rcases hok with ⟨⟨hm192, _, _, hsqz, _⟩, hokRem⟩
    let stObs := obsSpec st w.msg192
    let st1 := (sqzEfIter w.sqzK stObs).1
    let r := (sqzEfIter w.sqzK stObs).2
    let cl1 := scDeg8RoundSpec cl (decodeEF3_24 (w.msg192.extract 0 24)) (decodeEF3List (w.msg192.extract 24 192) 7) r
    let ch1 := ch ++ encodeEF3_24 r
    have hrC : r.canonical := sqzEfIter_canonical w.sqzK stObs hsqz
    have hch1Sz : ch1.size = ch.size + 24 := by dsimp only [ch1]; rw [mrh_ba_size_append, mrh_encodeEF3_24_size]
    have hch1Can : ∀ i, 24 * (i + 1) ≤ ch1.size → (decodeEF3_24 (ch1.extract (24 * i) (24 * (i + 1)))).canonical := by
      intro i hi
      by_cases hlt : 24 * (i + 1) ≤ ch.size
      · rw [show ch1.extract (24 * i) (24 * (i + 1)) = ch.extract (24 * i) (24 * (i + 1)) from mrh_extract_append_lt (by omega) hlt]
        exact hchCan i hlt
      · rw [show ch1.extract (24 * i) (24 * (i + 1)) = (encodeEF3_24 r).extract (24 * i - ch.size) (24 * (i + 1) - ch.size) from mrh_extract_append_ge (by omega) (by omega) hi]
        rw [show 24 * i - ch.size = 0 by omega, show 24 * (i + 1) - ch.size = 24 by omega, ← mrh_encodeEF3_24_size r, mrh_ba_extract_full, mrh_decodeEF3_24_encode r hrC]
        exact hrC
    have ⟨hstR, hstrR, hszR, hcanR⟩ := ih st1 cl1 ch1 hokRem hch1Can (by omega)
    refine ⟨?_, ?_, ?_, hcanR⟩
    · intro _; cases rem with | nil => exact ⟨mrh_sqzEfIter_st_size _ _, EF3.add_canonical _ _⟩ | cons _ _ => exact hstR (List.cons_ne_nil _ _)
    · dsimp only [scDeg8Stream]; rw [mrh_ba_size_append, hm192, hstrR, List.length_cons]; omega
    · simp only [scDeg8Spec, scDeg8Step, List.length_cons]; rw [hszR, hch1Sz]; omega

private theorem mrh_scDeg2Run_props (thresh : Int) (ws : List ScDeg2RoundWitness) (st : ByteArray) (cl : EF3) (ch : ByteArray)
    (hok : (scDeg2Run thresh ws st cl ch).1)
    (hchCan : ∀ i, 24 * (i + 1) ≤ ch.size → (decodeEF3_24 (ch.extract (24 * i) (24 * (i + 1)))).canonical)
    (hchMod : ch.size % 24 = 0) :
    let (_, (st', cl', ch'), _) := scDeg2Run thresh ws st cl ch
    (ws ≠ [] → st'.size = 32 ∧ cl'.canonical) ∧
    (scDeg2Stream thresh ws).size = (if thresh = 0 then 48 else 56) * ws.length ∧
    ch'.size = ch.size + 24 * ws.length ∧
    (∀ i, 24 * (i + 1) ≤ ch'.size → (decodeEF3_24 (ch'.extract (24 * i) (24 * (i + 1)))).canonical) := by
  induction ws generalizing st cl ch with
  | nil => refine ⟨fun h => absurd rfl h, by simp [scDeg2Stream, ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity], by simp [scDeg2Run], hchCan⟩
  | cons w rem ih =>
    rcases hok with ⟨⟨hm48, _, _, hpow, hsqz, _⟩, hokRem⟩
    let stObs := obsSpec st w.msg48
    let stPow := if thresh = 0 then stObs else chkPowNext stObs w.nonce8
    let st1 := (sqzEfIter w.sqzK stPow).1
    let r := (sqzEfIter w.sqzK stPow).2
    let cl1 := scDeg2RoundSpec cl (decodeEF3_24 (w.msg48.extract 0 24)) (decodeEF3_24 (w.msg48.extract 24 48)) r
    let ch1 := ch ++ encodeEF3_24 r
    have hrC : r.canonical := sqzEfIter_canonical w.sqzK stPow hsqz
    have hch1Sz : ch1.size = ch.size + 24 := by dsimp only [ch1]; rw [mrh_ba_size_append, mrh_encodeEF3_24_size]
    have hch1Can : ∀ i, 24 * (i + 1) ≤ ch1.size → (decodeEF3_24 (ch1.extract (24 * i) (24 * (i + 1)))).canonical := by
      intro i hi
      by_cases hlt : 24 * (i + 1) ≤ ch.size
      · rw [show ch1.extract (24 * i) (24 * (i + 1)) = ch.extract (24 * i) (24 * (i + 1)) from mrh_extract_append_lt (by omega) hlt]
        exact hchCan i hlt
      · rw [show ch1.extract (24 * i) (24 * (i + 1)) = (encodeEF3_24 r).extract (24 * i - ch.size) (24 * (i + 1) - ch.size) from mrh_extract_append_ge (by omega) (by omega) hi]
        rw [show 24 * i - ch.size = 0 by omega, show 24 * (i + 1) - ch.size = 24 by omega, ← mrh_encodeEF3_24_size r, mrh_ba_extract_full, mrh_decodeEF3_24_encode r hrC]
        exact hrC
    have ⟨hstR, hstrR, hszR, hcanR⟩ := ih st1 cl1 ch1 hokRem hch1Can (by omega)
    refine ⟨?_, ?_, ?_, hcanR⟩
    · intro _; cases rem with | nil => exact ⟨mrh_sqzEfIter_st_size _ _, EF3.add_canonical _ _⟩ | cons _ _ => exact hstR (List.cons_ne_nil _ _)
    · dsimp only [scDeg2Stream]; rw [mrh_ba_size_append, hstrR, List.length_cons]
      by_cases hth : thresh = 0
      · simp only [hth, ↓reduceIte]; rw [hm48]; omega
      · simp only [hth, ↓reduceIte]; rw [mrh_ba_size_append, hm48, (hpow hth).1]; omega
    · simp only [scDeg2Run, scDeg2Step, List.length_cons]; rw [hszR, hch1Sz]; omega

private theorem mrh_ef3_add_canon (a b : EF3) : (EF3.add a b).canonical := EF3.add_canonical a b
private theorem mrh_ef3_mul_canon (a b : EF3) : (EF3.mul a b).canonical := EF3.mul_canonical a b

private theorem mrh_ef3_horner_canon (alpha : EF3) (xs : List EF3) :
    (EF3.horner alpha xs).canonical := by
  have hgo : ∀ (l : List EF3) (acc : EF3), acc.canonical →
      (l.foldl (fun a c => EF3.add (EF3.mul a alpha) c) acc).canonical := by
    intro l; induction l with
    | nil => intro acc ha; exact ha
    | cons c cs ih => intro acc _; exact ih _ (mrh_ef3_add_canon _ _)
  exact hgo xs EF3.zero ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

private theorem mrh_packedBound_isPack17 {M : Nat} {v : Int} (hM : M ≤ 128 * 256 ^ 16) (h : PackedBound M v) :
    IsPack17 v := by
  rcases h with ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  have hlt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  exact ⟨x0, x1, x2, by omega, by omega, by omega, rfl⟩

private theorem mrh_unpack17EF3_of_packed {x0 x1 x2 : Nat}
    (hx0 : x0 < 128 * 256 ^ 16) (hx1 : x1 < 128 * 256 ^ 16) (hx2 : x2 < 128 * 256 ^ 16) :
    unpack17EF3 (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) =
      ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ :=
  unpack17EF3_of_slots x0 x1 x2 hx0 hx1 hx2

private theorem mrh_unpack17EF3_canonical (v : Int) : (unpack17EF3 v).canonical := by
  unfold unpack17EF3 EF3.canonical FpCanon
  exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem mrh_unpack17EF3_pack17 (a : EF3) (ha : a.canonical) : unpack17EF3 (pack17 a) = a := by
  have hpk := pack17_packedBound a ha
  rcases hpk with ⟨x0, x1, x2, hx0, hx1, hx2, heq⟩
  have hPlt : PNat < 128 * 256 ^ 16 := by decide
  have hPlt17 : PNat < 256 ^ 17 := by decide
  rw [heq, mrh_unpack17EF3_of_packed (by omega) (by omega) (by omega),
      ← unpack17_of_packed (by omega) (by omega) (by omega), ← heq]
  have ha0 := fpCanon_toNat_lt ha.1; have ha1 := fpCanon_toNat_lt ha.2.1; have ha2 := fpCanon_toNat_lt ha.2.2
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  have hpeq : pack17 a = Int.ofNat (a.c0.toNat + 256 ^ 17 * (a.c1.toNat + 256 ^ 17 * a.c2.toNat)) := by
    unfold pack17; rw [hB1, hB2, ← ofNat_toNat_eq ha.1.1, ← ofNat_toNat_eq ha.2.1.1, ← ofNat_toNat_eq ha.2.2.1]
    have hn : a.c0.toNat + a.c1.toNat * 256 ^ 17 + a.c2.toNat * (256 ^ 17 * 256 ^ 17) =
        a.c0.toNat + 256 ^ 17 * (a.c1.toNat + 256 ^ 17 * a.c2.toNat) := by
      rw [Nat.mul_add, Nat.mul_comm (256 ^ 17) a.c1.toNat, Nat.mul_comm a.c2.toNat (256 ^ 17 * 256 ^ 17), Nat.mul_assoc]; omega
    simpa only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul] using congrArg Int.ofNat hn
  rw [hpeq, unpack17_of_packed (by omega) (by omega) (by omega),
      ofNat_toNat_eq ha.1.1, ofNat_toNat_eq ha.2.1.1, ofNat_toNat_eq ha.2.2.1,
      Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2]

private theorem mrh_packedBound_add {M1 M2 : Nat} {u v : Int}
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) : PackedBound (M1 + M2) (u + v) := by
  rcases hu with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  rcases hv with ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩
  refine ⟨x0 + y0, x1 + y1, x2 + y2, by omega, by omega, by omega, ?_⟩
  have hnat : (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) + (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2)) =
      (x0 + y0) + 256 ^ 17 * ((x1 + y1) + 256 ^ 17 * (x2 + y2)) := by simp only [Nat.mul_add]; omega
  simpa only [Int.ofNat_eq_coe, Int.natCast_add] using congrArg Int.ofNat hnat

private theorem mrh_packedBound_add_unpack {M1 M2 : Nat} {u v : Int} (hM : M1 + M2 ≤ 128 * 256 ^ 16)
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) :
    unpack17EF3 (u + v) = EF3.add (unpack17EF3 u) (unpack17EF3 v) := by
  rcases hu with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  rcases hv with ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩
  have hadd : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) + Int.ofNat (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2)) =
      Int.ofNat ((x0 + y0) + 256 ^ 17 * ((x1 + y1) + 256 ^ 17 * (x2 + y2))) := by
    have hnat : (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) + (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2)) =
        (x0 + y0) + 256 ^ 17 * ((x1 + y1) + 256 ^ 17 * (x2 + y2)) := by simp only [Nat.mul_add]; omega
    simpa only [Int.ofNat_eq_coe, Int.natCast_add] using congrArg Int.ofNat hnat
  rw [hadd, mrh_unpack17EF3_of_packed (by omega) (by omega) (by omega),
      mrh_unpack17EF3_of_packed (by omega) (by omega) (by omega),
      mrh_unpack17EF3_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.add fAdd; dsimp only
  have hm : ∀ a b : Nat, Int.ofNat (a + b) % P = (Int.ofNat a % P + Int.ofNat b % P) % P := fun a b => by
    change (Int.ofNat a + Int.ofNat b) % P = _; rw [Int.add_emod]
  rw [hm x0 y0, hm x1 y1, hm x2 y2]

private theorem mrh_mulCol17Pk_packedBound (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    PackedBound (3 * PNat * PNat) (mulCol17Pk (colsk a) b) := by
  let w1n := ((7 * a.c1) % P).toNat
  let w2n := ((7 * a.c2) % P).toNat
  have hw1 : FpCanon ((7 * a.c1) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw2 : FpCanon ((7 * a.c2) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hml : ∀ u v : Nat, u < PNat → v < PNat → u * v < PNat * PNat := fun u v hu hv => by
    have h1 : u * v ≤ (PNat - 1) * v := Nat.mul_le_mul_right v (by omega)
    have h2 : (PNat - 1) * v ≤ (PNat - 1) * (PNat - 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (PNat - 1) * (PNat - 1) < PNat * PNat := by decide
    omega
  let t0 := b.c0.toNat * a.c0.toNat + b.c1.toNat * w2n + b.c2.toNat * w1n
  let t1 := b.c0.toNat * a.c1.toNat + b.c1.toNat * a.c0.toNat + b.c2.toNat * w2n
  let t2 := b.c0.toNat * a.c2.toNat + b.c1.toNat * a.c1.toNat + b.c2.toNat * a.c0.toNat
  have h3pp : 3 * PNat * PNat = PNat * PNat + PNat * PNat + PNat * PNat := by decide
  refine ⟨t0, t1, t2, ?_, ?_, ?_, ?_⟩
  · have := hml _ _ (fpCanon_toNat_lt hb.1) (fpCanon_toNat_lt ha.1)
    have := hml _ _ (fpCanon_toNat_lt hb.2.1) (fpCanon_toNat_lt hw2)
    have := hml _ _ (fpCanon_toNat_lt hb.2.2) (fpCanon_toNat_lt hw1)
    dsimp only [t0, w1n, w2n]; rw [h3pp]; omega
  · have := hml _ _ (fpCanon_toNat_lt hb.1) (fpCanon_toNat_lt ha.2.1)
    have := hml _ _ (fpCanon_toNat_lt hb.2.1) (fpCanon_toNat_lt ha.1)
    have := hml _ _ (fpCanon_toNat_lt hb.2.2) (fpCanon_toNat_lt hw2)
    dsimp only [t1, w2n]; rw [h3pp]; omega
  · have := hml _ _ (fpCanon_toNat_lt hb.1) (fpCanon_toNat_lt ha.2.2)
    have := hml _ _ (fpCanon_toNat_lt hb.2.1) (fpCanon_toNat_lt ha.2.1)
    have := hml _ _ (fpCanon_toNat_lt hb.2.2) (fpCanon_toNat_lt ha.1)
    dsimp only [t2]; rw [h3pp]; omega
  · have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
    simp only [mulCol17Pk, colsk, pack17, t0, t1, t2, w1n, w2n, hB1, hB2]
    rw [← ofNat_toNat_eq ha.1.1, ← ofNat_toNat_eq ha.2.1.1, ← ofNat_toNat_eq ha.2.2.1,
        ← ofNat_toNat_eq hb.1.1, ← ofNat_toNat_eq hb.2.1.1, ← ofNat_toNat_eq hb.2.2.1]
    have h71 : (7 * Int.ofNat a.c1.toNat) % P = Int.ofNat ((7 * a.c1) % P).toNat := by
      rw [ofNat_toNat_eq ha.2.1.1, ofNat_toNat_eq hw1.1]
    have h72 : (7 * Int.ofNat a.c2.toNat) % P = Int.ofNat ((7 * a.c2) % P).toNat := by
      rw [ofNat_toNat_eq ha.2.2.1, ofNat_toNat_eq hw2.1]
    rw [h71, h72]
    generalize (256 ^ 17 : Nat) = B
    generalize a.c0.toNat = a0; generalize a.c1.toNat = a1; generalize a.c2.toNat = a2
    generalize ((7 * a.c1) % P).toNat = u1; generalize ((7 * a.c2) % P).toNat = u2
    generalize b.c0.toNat = y0; generalize b.c1.toNat = y1; generalize b.c2.toNat = y2
    have hnat :
        y0 * (a0 + a1 * B + a2 * (B * B)) + y1 * (u2 + a0 * B + a1 * (B * B)) + y2 * (u1 + u2 * B + a0 * (B * B)) =
        (y0 * a0 + y1 * u2 + y2 * u1) + B * ((y0 * a1 + y1 * a0 + y2 * u2) + B * (y0 * a2 + y1 * a1 + y2 * a0)) := by
      have c1 : ∀ p q r : Nat, p * (q * r) = r * (p * q) := fun p q r => by rw [← Nat.mul_assoc, Nat.mul_comm]
      have c2 : ∀ p q r : Nat, p * (q * (r * r)) = r * (r * (p * q)) := fun p q r => by
        rw [← Nat.mul_assoc, Nat.mul_comm _ (r * r), Nat.mul_assoc]
      simp only [Nat.mul_add]
      rw [c1 y0 a1 B, c2 y0 a2 B, c1 y1 a0 B, c2 y1 a1 B, c1 y2 u2 B, c2 y2 a0 B]; omega
    simpa only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul] using congrArg Int.ofNat hnat

private theorem mrh_unpack17EF3_mulCol17Pk (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    unpack17EF3 (mulCol17Pk (colsk a) b) = EF3.mul a b := by
  have hbd := mrh_mulCol17Pk_packedBound a b ha hb
  rcases hbd with ⟨x0, x1, x2, h0, h1, h2, hv⟩
  have hlt : 3 * PNat * PNat < 128 * 256 ^ 16 := by decide
  have hlt17 : 3 * PNat * PNat < 256 ^ 17 := by decide
  rw [hv, mrh_unpack17EF3_of_packed (by omega) (by omega) (by omega),
      ← unpack17_of_packed (by omega) (by omega) (by omega), ← hv]
  exact unpack17_mulCol17Pk a b ha hb

private theorem mrh_hornerValid_of_packedBound (a : EF3) (ha : a.canonical) (M0 Mc : Nat)
    (hM0 : M0 ≤ 128 * 256 ^ 16) (hStep : 3 * PNat * PNat + Mc ≤ 128 * 256 ^ 16)
    (c0 : Int) (cs : List Int) (hc0 : PackedBound M0 c0) (hcs : ∀ c ∈ cs, PackedBound Mc c) :
    HornerValid a c0 cs ∧
    unpack17EF3 (hornerPack17 a c0 cs) =
      (cs.map unpack17EF3).foldl (fun acc x => EF3.add (EF3.mul acc a) x) (unpack17EF3 c0) := by
  induction cs generalizing c0 M0 with
  | nil => exact ⟨mrh_packedBound_isPack17 hM0 hc0, rfl⟩
  | cons c rest ih =>
    have hc : PackedBound Mc c := hcs c (by simp)
    have hrest : ∀ x ∈ rest, PackedBound Mc x := fun x hx => hcs x (by simp [hx])
    have hprod := mrh_mulCol17Pk_packedBound a (unpack17EF3 c0) ha (mrh_unpack17EF3_canonical c0)
    have hnext := mrh_packedBound_add hprod hc
    have ⟨hV, hU⟩ := ih (3 * PNat * PNat + Mc) hStep (mulCol17Pk (colsk a) (unpack17EF3 c0) + c) hnext hrest
    refine ⟨⟨mrh_packedBound_isPack17 hM0 hc0, packedBound_fitsNum (by omega) hc, hV⟩, ?_⟩
    simp only [hornerPack17, List.map_cons, List.foldl_cons]
    rw [hU, mrh_packedBound_add_unpack hStep hprod hc,
        mrh_unpack17EF3_mulCol17Pk a _ ha (mrh_unpack17EF3_canonical c0), EF3.mul_comm]

private theorem mrh_horner_pack17_canon (alpha : EF3) (ha : alpha.canonical) (x0 : EF3) (xs : List EF3)
    (hx0 : x0.canonical) (hxs : ∀ x ∈ xs, x.canonical) (_hlen : xs.length ≤ 32) :
    HornerValid alpha (pack17 x0) (xs.map pack17) ∧
    unpack17EF3 (hornerPack17 alpha (pack17 x0) (xs.map pack17)) = EF3.horner alpha (x0 :: xs) := by
  have hcs : ∀ c ∈ xs.map pack17, PackedBound PNat c := by
    intro c hc; rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩; exact pack17_packedBound x (hxs x hx)
  have ⟨hV, hU⟩ := mrh_hornerValid_of_packedBound alpha ha PNat PNat (by decide) (by decide)
    (pack17 x0) (xs.map pack17) (pack17_packedBound x0 hx0) hcs
  refine ⟨hV, ?_⟩
  rw [hU, mrh_unpack17EF3_pack17 x0 hx0]
  have hmapGen : ∀ l : List EF3, (∀ x ∈ l, x.canonical) → (l.map pack17).map unpack17EF3 = l := by
    intro l hl; induction l with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons]
      rw [mrh_unpack17EF3_pack17 y (hl y (by simp)), ih (fun z hz => hl z (by simp [hz]))]
  rw [hmapGen xs hxs]
  unfold EF3.horner; simp only [List.foldl_cons]
  have hz : EF3.add (EF3.mul EF3.zero alpha) x0 = x0 := by
    have hzm : EF3.mul EF3.zero alpha = EF3.zero := by unfold EF3.mul EF3.zero; simp
    rw [hzm]; cases x0 with | mk c0 c1 c2 =>
    unfold EF3.add EF3.zero fAdd; simp only [Int.zero_add]
    congr 1
    · exact Int.emod_eq_of_lt hx0.1.1 hx0.1.2
    · exact Int.emod_eq_of_lt hx0.2.1.1 hx0.2.1.2
    · exact Int.emod_eq_of_lt hx0.2.2.1 hx0.2.2.2
  rw [hz]

private theorem mrh_concatBytes_chunks24 (bs : ByteArray) (off k : Nat) (hsz : off + 24 * k ≤ bs.size) :
    concatBytes ((List.range k).map (fun i => bs.extract (off + 24 * i) (off + 24 * (i + 1)))) =
      bs.extract off (off + 24 * k) := by
  induction k generalizing off with
  | zero =>
    simp only [List.range_zero, List.map_nil, concatBytes, Nat.mul_zero, Nat.add_zero]
    apply ba_ext; rw [ba_data_extract bs off off (Nat.le_refl _)]
    apply Array.toList_inj.mp; simp [ByteArray.empty, ByteArray.emptyWithCapacity]
  | succ k ih =>
    have hrange : ∀ n, List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
      intro n; induction n with
      | zero => rfl
      | succ m ihm =>
        calc List.range (m + 2)
            = List.range (m + 1) ++ [m + 1] := List.range_succ
          _ = (0 :: (List.range m).map (· + 1)) ++ [m + 1] := by rw [ihm]
          _ = 0 :: ((List.range m).map (· + 1) ++ [m + 1]) := rfl
          _ = 0 :: (List.range m ++ [m]).map (· + 1) := by simp
          _ = 0 :: (List.range (m + 1)).map (· + 1) := by rw [← List.range_succ]
    rw [hrange k, List.map_cons, List.map_map, concatBytes]
    have htail : (List.range k).map ((fun i => bs.extract (off + 24 * i) (off + 24 * (i + 1))) ∘ (· + 1)) =
        (List.range k).map (fun i => bs.extract ((off + 24) + 24 * i) ((off + 24) + 24 * (i + 1))) := by
      apply List.map_congr_left; intro i _; simp only [Function.comp]
      congr 1 <;> omega
    rw [htail, ih (off + 24) (by omega)]
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one]
    apply ba_ext
    have h1 := ba_data_extract bs off (off + 24) (by omega)
    have h2 := ba_data_extract bs (off + 24) (off + 24 + 24 * k) (by omega)
    have h3 := ba_data_extract bs off (off + 24 * (k + 1)) (by omega)
    rw [ba_data_append, h1, h2, h3]
    apply Array.toList_inj.mp; rw [Array.toList_append]
    simp only [Array.toList_extract, List.extract_eq_drop_take]
    have hlen : off + 24 ≤ bs.data.toList.length := by rw [Array.length_toList]; change off + 24 ≤ bs.size; omega
    have hdrop : bs.data.toList.drop (off + 24) = (bs.data.toList.drop off).drop 24 := by
      rw [List.drop_drop, Nat.add_comm]
    rw [hdrop, show off + 24 - off = 24 by omega, show off + 24 + 24 * k - (off + 24) = 24 * k by omega,
        show off + 24 * (k + 1) - off = 24 + 24 * k by omega]
    exact (List.take_add (l := bs.data.toList.drop off) (i := 24) (j := 24 * k)).symm

private theorem mrh_list_eq_cons_of_nonempty {α : Type} {l : List α} (h : 0 < l.length) :
    ∃ x xs, l = x :: xs := by
  cases l with | nil => simp at h | cons x xs => exact ⟨x, xs, rfl⟩

private theorem mrh_rt_begin {ops ip cs sk alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true) (hip : ip < ops.size) (hop : ops[ip]'hip = .opBegin)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := sk, altStack := alt,
                        controlStack := .loop ip false :: ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := sk, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (runsTo_begin _ rfl hact hip hop) hnext

private theorem mrh_until_true {ops ip loopIp cs sk alt ctrl fn tx idx cfg}
    (hact : executionIsActive (.loop loopIp false :: ctrl) = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opUntil) :
    RunsTo 1 { ops, ip, codeSep := cs, stack := encodeBool true :: sk, altStack := alt,
               controlStack := .loop loopIp false :: ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
             { ops, ip := ip + 1, codeSep := cs, stack := sk, altStack := alt,
               controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  apply runsTo_step_eq _ _ .opUntil rfl hip hop
  unfold stepOne; have htb : toBool (encodeBool true) = true := rfl; simp [hact, htb]

private theorem mrh_until_false {ops ip loopIp cs sk alt ctrl fn tx idx cfg}
    (hact : executionIsActive (.loop loopIp false :: ctrl) = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opUntil) :
    RunsTo 1 { ops, ip, codeSep := cs, stack := encodeBool false :: sk, altStack := alt,
               controlStack := .loop loopIp false :: ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
             { ops, ip := loopIp + 1, codeSep := cs, stack := sk, altStack := alt,
               controlStack := .loop loopIp false :: ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  apply runsTo_step_eq _ _ .opUntil rfl hip hop
  unfold stepOne; have htb : toBool (encodeBool false) = false := rfl; simp [hact, htb]

/-! ## Section 3: Phases 1 & 2 (Universal Input Validation, CTX Output Commitment, `st0`) -/

private theorem mv2_fn60_phase1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (shared phead prog320 pub96 : ByteArray) (alt : List ByteArray)
    (hpubSz : pub96.size = 96) (hprogSz : prog320.size = 320)
    (hprogHash : Sha256.sha256 prog320 = pub96.extract 0 32)
    (hprogCan : ∀ i < 32, FpCanon (Int.ofNat (decodeNatLE ((prog320.extract 64 320).extract (8 * i) (8 * (i + 1))).data.toList)))
    (hstCan : ∀ i < 8, FpCanon (Int.ofNat (decodeNatLE ((pub96.extract 32 96).extract (8 * i) (8 * (i + 1))).data.toList)))
    (hpheadSz : phead.size = 6616) :
    RunsTo 840
      { ops := mv2FnOps_60, ip := 0, codeSep := cs,
        stack := [shared, phead, prog320, pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_60, ip := 36, codeSep := cs,
        stack := [shared, phead, pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk41 := mv2FnLookup_of_hasTable htbl mv2FnLookup_41
  have hf1 := fitsNum_small 1 (by decide); have hf2 := fitsNum_small 2 (by decide)
  have hf3 := fitsNum_small 3 (by decide); have hf4 := fitsNum_small 4 (by decide)
  have hf32 := fitsNum_small 32 (by decide); have hf64 := fitsNum_small 64 (by decide)
  have hf96 := fitsNum_small 96 (by decide); have hf320 := fitsNum_small 320 (by decide)
  have hf6616 := fitsNum_small 6616 (by decide)
  have hstSz : (pub96.extract 32 96).size = 64 := by rw [ba_size_extract pub96 32 96 (by decide), hpubSz]; decide
  have himmSz : (prog320.extract 64 320).size = 256 := by rw [ba_size_extract prog320 64 320 (by decide), hprogSz]; decide
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + 20 * 32) + (1 + (1 + (2 + 20 * 8) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))) (by decide)
  apply rt_depth hact (ip60 0 (by decide)) (mv2Fn60_op_c0 0 (by decide))
  apply rt_smallInt 4 hact (ip60 1 (by decide)) (mv2Fn60_op_c0 1 (by decide))
  apply rt_numEqVerify hcfg hact (ip60 2 (by decide)) (mv2Fn60_op_c0 2 (by decide)) hf4 hf4 rfl
  apply rt_smallInt 3 hact (ip60 3 (by decide)) (mv2Fn60_op_c0 3 (by decide))
  apply rt_pick hcfg hact (ip60 4 (by decide)) (mv2Fn60_op_c0 4 (by decide)) hf3 rfl
  apply rt_size hact (ip60 5 (by decide)) (mv2Fn60_op_c0 5 (by decide))
  change RunsTo _ { ops := mv2FnOps_60, ip := 6, codeSep := cs, stack := encodeScriptNum (Int.ofNat pub96.size) :: pub96 :: [shared, phead, prog320, pub96], altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
  rw [hpubSz]
  apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hact (ip60 6 (by decide)) (mv2Fn60_op_c0 6 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_96]
  apply rt_numEqVerify hcfg hact (ip60 7 (by decide)) (mv2Fn60_op_c0 7 (by decide)) hf96 hf96 rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip60 8 (by decide)) (mv2Fn60_op_c0 8 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_32]
  apply rt_split hcfg hact (ip60 9 (by decide)) (mv2Fn60_op_c0 9 (by decide)) hf32 (by omega)
  rw [hpubSz]
  apply rt_smallInt 4 hact (ip60 10 (by decide)) (mv2Fn60_op_c0 10 (by decide))
  apply rt_pick hcfg hact (ip60 11 (by decide)) (mv2Fn60_op_c0 11 (by decide)) hf4 rfl
  apply rt_size hact (ip60 12 (by decide)) (mv2Fn60_op_c0 12 (by decide))
  change RunsTo _ { ops := mv2FnOps_60, ip := 13, codeSep := cs, stack := encodeScriptNum (Int.ofNat prog320.size) :: prog320 :: pub96.extract 32 96 :: pub96.extract 0 32 :: [shared, phead, prog320, pub96], altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
  rw [hprogSz]
  apply rt_push (.direct 2) (ByteArray.mk #[0x40, 0x01]) hcfg hact (ip60 13 (by decide)) (mv2Fn60_op_c0 13 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_320]
  apply rt_numEqVerify hcfg hact (ip60 14 (by decide)) (mv2Fn60_op_c0 14 (by decide)) hf320 hf320 rfl
  apply rt_dup hact (ip60 15 (by decide)) (mv2Fn60_op_c0 15 (by decide))
  apply rt_sha256 hact (ip60 16 (by decide)) (mv2Fn60_op_c0 16 (by decide))
  apply rt_smallInt 3 hact (ip60 17 (by decide)) (mv2Fn60_op_c0 17 (by decide))
  apply rt_roll hcfg hact (ip60 18 (by decide)) (mv2Fn60_op_c0 18 (by decide)) hf3 rfl
  apply rt_eqVerify hact (ip60 19 (by decide)) (mv2Fn60_op_c0 19 (by decide)) hprogHash
  apply rt_push (.direct 1) (ByteArray.mk #[0x40]) hcfg hact (ip60 20 (by decide)) (mv2Fn60_op_c0 20 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_64]
  apply rt_split hcfg hact (ip60 21 (by decide)) (mv2Fn60_op_c0 21 (by decide)) hf64 (by omega)
  rw [hprogSz]
  apply rt_nip hact (ip60 22 (by decide)) (mv2Fn60_op_c0 22 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x29]) hcfg hact (ip60 23 (by decide)) (mv2Fn60_op_c0 23 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn41_CHK_U64_LOOP hact (ip60 24 (by decide)) (mv2Fn60_op_c0 24 (by decide)) hlk41 decode_mv2FnBody_41
    ⟨hcfg, htbl, rfl, rfl, prog320.extract 64 320, 32, pub96.extract 32 96 :: [shared, phead, prog320, pub96],
     by decide, himmSz, by omega, hprogCan, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x29]) hcfg hact (ip60 25 (by decide)) (mv2Fn60_op_c0 25 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn41_CHK_U64_LOOP hact (ip60 26 (by decide)) (mv2Fn60_op_c0 26 (by decide)) hlk41 decode_mv2FnBody_41
    ⟨hcfg, htbl, rfl, rfl, pub96.extract 32 96, 8, [shared, phead, prog320, pub96],
     by decide, hstSz, by omega, hstCan, rfl, rfl, rfl⟩
  apply rt_smallInt 1 hact (ip60 27 (by decide)) (mv2Fn60_op_c0 27 (by decide))
  apply rt_pick hcfg hact (ip60 28 (by decide)) (mv2Fn60_op_c0 28 (by decide)) hf1 rfl
  apply rt_size hact (ip60 29 (by decide)) (mv2Fn60_op_c0 29 (by decide))
  change RunsTo _ { ops := mv2FnOps_60, ip := 30, codeSep := cs, stack := encodeScriptNum (Int.ofNat phead.size) :: phead :: [shared, phead, prog320, pub96], altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
  rw [hpheadSz]
  apply rt_nip hact (ip60 30 (by decide)) (mv2Fn60_op_c0 30 (by decide))
  apply rt_push (.direct 2) (ByteArray.mk #[0xd8, 0x19]) hcfg hact (ip60 31 (by decide)) (mv2Fn60_op_c0 31 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_6616]
  apply rt_numEqVerify hcfg hact (ip60 32 (by decide)) (mv2Fn60_op_c0 32 (by decide)) hf6616 hf6616 rfl
  apply rt_smallInt 2 hact (ip60 33 (by decide)) (mv2Fn60_op_c0 33 (by decide))
  apply rt_roll hcfg hact (ip60 34 (by decide)) (mv2Fn60_op_c0 34 (by decide)) hf2 rfl
  apply rt_drop hact (ip60 35 (by decide)) (mv2Fn60_op_c0 35 (by decide))
  exact runsTo_refl _

private theorem mv2_fn60_ctx_body (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (k : Nat) (hk : k < tx.outputs.size) (hltN : tx.outputs.size < 100000)
    (hok : OkCtxOutput (tx.outputs[k]'hk))
    (acc : ByteArray) (haccSz : (acc ++ serializeOutputVm (tx.outputs[k]'hk)).size ≤ 10000)
    (rest alt : List ByteArray) :
    let n := tx.outputs.size
    let acc' := acc ++ serializeOutputVm (tx.outputs[k]'hk)
    RunsTo 43
      { ops := mv2FnOps_60, ip := 43, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat n) :: acc :: rest,
        altStack := alt, controlStack := .loop 42 false :: ctrl, fnTable := fn,
        tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (if k + 1 = n then
        { ops := mv2FnOps_60, ip := 86, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) :: acc' :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none }
       else
        { ops := mv2FnOps_60, ip := 43, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) :: acc' :: rest,
          altStack := alt, controlStack := .loop 42 false :: ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none }) := by
  intro n acc'
  have hactL : executionIsActive (.loop 42 false :: ctrl) = true := by simp [executionIsActive, hact]
  let o := tx.outputs[k]'hk
  have hget : tx.outputs[k]? = some o := Array.getElem?_eq_getElem hk
  let cat := encodeTokenCategory o.token
  let com := encodeTokenCommitment o.token
  let lb  := o.lockingBytecode
  let v8  := uLeBytes o.valueSatoshis 8
  let c1  := uLeBytes (Int.ofNat cat.size) 1
  let m2  := uLeBytes (Int.ofNat com.size) 2
  let a8  := uLeBytes (outputTokenAmount o) 8
  let l4  := uLeBytes (Int.ofNat lb.size) 4
  have ⟨hfVal, hpVal, hcatLt, hpCat, hcomLt, hpCom, hfAmt, hpAmt, hlbLe, hpLb⟩ := hok
  have hcatLt' : cat.data.size < 128 := hcatLt
  have hcomLt' : com.data.size < 10000 := hcomLt
  have hlbLe' : lb.data.size ≤ 10000 := hlbLe
  have hpadVal : padScriptNum (encodeScriptNum o.valueSatoshis) 8 = some v8 := by
    dsimp only [v8, uLeBytes]; exact mrh_padScriptNum_some_of_isSome _ 8 hpVal
  have hpadCat : padScriptNum (encodeScriptNum (Int.ofNat cat.size)) 1 = some c1 := by
    dsimp only [c1, uLeBytes]; exact mrh_padScriptNum_some_of_isSome _ 1 hpCat
  have hpadCom : padScriptNum (encodeScriptNum (Int.ofNat com.size)) 2 = some m2 := by
    dsimp only [m2, uLeBytes]; exact mrh_padScriptNum_some_of_isSome _ 2 hpCom
  have hpadAmt : padScriptNum (encodeScriptNum (outputTokenAmount o)) 8 = some a8 := by
    dsimp only [a8, uLeBytes]; exact mrh_padScriptNum_some_of_isSome _ 8 hpAmt
  have hpadLb  : padScriptNum (encodeScriptNum (Int.ofNat lb.size)) 4 = some l4 := by
    dsimp only [l4, uLeBytes]; exact mrh_padScriptNum_some_of_isSome _ 4 hpLb
  have hserDef : serializeOutputVm o = ((((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) ++ a8) ++ (l4 ++ lb)) := by
    unfold serializeOutputVm; dsimp only [v8, c1, m2, a8, l4, cat, com, lb]
    simp only [mrh_ba_append_assoc, Int.ofNat_eq_coe]
  have hserSz : ((((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) ++ a8) ++ (l4 ++ lb)).size ≤ 10000 := by
    rw [← hserDef]
    have hle : (serializeOutputVm o).size ≤ (acc ++ serializeOutputVm o).size := by rw [mrh_ba_size_append]; omega
    have hacc' : (acc ++ serializeOutputVm o).size ≤ 10000 := haccSz; omega
  have hserSum : v8.size + c1.size + cat.size + m2.size + com.size + a8.size + l4.size + lb.size ≤ 10000 := by
    simp only [mrh_ba_size_append] at hserSz; omega
  have hfk : FitsNum (Int.ofNat k) := fitsNum_small k (by omega)
  have hfn : FitsNum (Int.ofNat n) := fitsNum_small n (by omega)
  have hfk1 : FitsNum (Int.ofNat k + 1) := by
    have : Int.ofNat k + 1 = Int.ofNat (k + 1) := rfl; rw [this]; exact fitsNum_small (k + 1) (by omega)
  have hAmtEnc : encodeTokenAmount o.token = encodeScriptNum (outputTokenAmount o) := by
    cases h : o.token with
    | none => simp [encodeTokenAmount, outputTokenAmount, h]; rfl
    | some t => simp [encodeTokenAmount, outputTokenAmount, h]
  have hf1 := fitsNum_small 1 (by decide); have hf2 := fitsNum_small 2 (by decide)
  have hf3 := fitsNum_small 3 (by decide); have hf4 := fitsNum_small 4 (by decide)
  have hf8 := fitsNum_small 8 (by decide)
  let tail := encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat n) :: acc :: rest
  let s0 : VmState := {
    ops := mv2FnOps_60, ip := 43, codeSep := cs, stack := tail, altStack := alt,
    controlStack := .loop 42 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hBody : RunsTo 42 s0
      { s0 with stack := encodeBool (decide (Int.ofNat n = Int.ofNat (k + 1))) ::
                         encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) :: acc' :: rest, ip := 85 } := by
    dsimp only [s0]
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_dup hactL (ip60 43 (by decide)) (mv2Fn60_op_c0 43 (by decide))
    refine runsTo_trans (step1_outputValue _ k o tail rfl hcfg hactL (ip60 44 (by decide)) (mv2Fn60_op_c0 44 (by decide)) hfk rfl hget) ?_
    apply rt_smallInt 8 hactL (ip60 45 (by decide)) (mv2Fn60_op_c0 45 (by decide))
    apply rt_num2bin hcfg hactL (ip60 46 (by decide)) (mv2Fn60_op_c0 46 (by decide)) hf8 (by decide) hfVal hpadVal
    apply rt_over hactL (ip60 47 (by decide)) (mv2Fn60_op_c0 47 (by decide))
    refine runsTo_trans (step1_outputTokenCategory _ k o (v8 :: tail) rfl hcfg hactL (ip60 48 (by decide)) (mv2Fn60_op_c0 48 (by decide)) hfk rfl hget) ?_
    apply rt_size hactL (ip60 49 (by decide)) (mv2Fn60_op_c0 49 (by decide))
    apply rt_smallInt 1 hactL (ip60 50 (by decide)) (mv2Fn60_op_c1 0 (by decide))
    apply rt_num2bin hcfg hactL (ip60 51 (by decide)) (mv2Fn60_op_c1 1 (by decide)) hf1 (by decide) (fitsNum_small cat.data.size (by omega)) (by exact hpadCat)
    apply rt_swap hactL (ip60 52 (by decide)) (mv2Fn60_op_c1 2 (by decide))
    apply rt_cat hcfg hactL (ip60 53 (by decide)) (mv2Fn60_op_c1 3 (by decide)) (by change (c1 ++ cat).size ≤ 10000; rw [mrh_ba_size_append]; omega)
    apply rt_cat hcfg hactL (ip60 54 (by decide)) (mv2Fn60_op_c1 4 (by decide)) (by change (v8 ++ (c1 ++ cat)).size ≤ 10000; simp only [mrh_ba_size_append]; omega)
    apply rt_over hactL (ip60 55 (by decide)) (mv2Fn60_op_c1 5 (by decide))
    refine runsTo_trans (step1_outputTokenCommitment _ k o ((v8 ++ (c1 ++ cat)) :: tail) rfl hcfg hactL (ip60 56 (by decide)) (mv2Fn60_op_c1 6 (by decide)) hfk rfl hget (by change com.size ≤ 10000; omega)) ?_
    apply rt_size hactL (ip60 57 (by decide)) (mv2Fn60_op_c1 7 (by decide))
    apply rt_smallInt 2 hactL (ip60 58 (by decide)) (mv2Fn60_op_c1 8 (by decide))
    apply rt_num2bin hcfg hactL (ip60 59 (by decide)) (mv2Fn60_op_c1 9 (by decide)) hf2 (by decide) (fitsNum_small com.data.size (by omega)) (by exact hpadCom)
    apply rt_swap hactL (ip60 60 (by decide)) (mv2Fn60_op_c1 10 (by decide))
    apply rt_cat hcfg hactL (ip60 61 (by decide)) (mv2Fn60_op_c1 11 (by decide)) (by change (m2 ++ com).size ≤ 10000; rw [mrh_ba_size_append]; omega)
    apply rt_cat hcfg hactL (ip60 62 (by decide)) (mv2Fn60_op_c1 12 (by decide)) (by change ((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)).size ≤ 10000; simp only [mrh_ba_size_append]; omega)
    apply rt_over hactL (ip60 63 (by decide)) (mv2Fn60_op_c1 13 (by decide))
    refine runsTo_trans (step1_outputTokenAmount _ k o (((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) :: tail) rfl hcfg hactL (ip60 64 (by decide)) (mv2Fn60_op_c1 14 (by decide)) hfk rfl hget) ?_
    rw [hAmtEnc]
    apply rt_smallInt 8 hactL (ip60 65 (by decide)) (mv2Fn60_op_c1 15 (by decide))
    apply rt_num2bin hcfg hactL (ip60 66 (by decide)) (mv2Fn60_op_c1 16 (by decide)) hf8 (by decide) hfAmt hpadAmt
    apply rt_cat hcfg hactL (ip60 67 (by decide)) (mv2Fn60_op_c1 17 (by decide)) (by change ((((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) ++ a8)).size ≤ 10000; simp only [mrh_ba_size_append]; omega)
    apply rt_over hactL (ip60 68 (by decide)) (mv2Fn60_op_c1 18 (by decide))
    refine runsTo_trans (step1_outputBytecode _ k o ((((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) ++ a8) :: tail) rfl hcfg hactL (ip60 69 (by decide)) (mv2Fn60_op_c1 19 (by decide)) hfk rfl hget (by change lb.size ≤ 10000; omega)) ?_
    apply rt_size hactL (ip60 70 (by decide)) (mv2Fn60_op_c1 20 (by decide))
    apply rt_smallInt 4 hactL (ip60 71 (by decide)) (mv2Fn60_op_c1 21 (by decide))
    apply rt_num2bin hcfg hactL (ip60 72 (by decide)) (mv2Fn60_op_c1 22 (by decide)) hf4 (by decide) (fitsNum_small lb.data.size (by omega)) (by exact hpadLb)
    apply rt_swap hactL (ip60 73 (by decide)) (mv2Fn60_op_c1 23 (by decide))
    apply rt_cat hcfg hactL (ip60 74 (by decide)) (mv2Fn60_op_c1 24 (by decide)) (by change (l4 ++ lb).size ≤ 10000; rw [mrh_ba_size_append]; omega)
    apply rt_cat hcfg hactL (ip60 75 (by decide)) (mv2Fn60_op_c1 25 (by decide)) (by exact hserSz)
    rw [← hserDef]
    apply rt_smallInt 3 hactL (ip60 76 (by decide)) (mv2Fn60_op_c1 26 (by decide))
    apply rt_roll hcfg hactL (ip60 77 (by decide)) (mv2Fn60_op_c1 27 (by decide)) hf3 rfl
    apply rt_swap hactL (ip60 78 (by decide)) (mv2Fn60_op_c1 28 (by decide))
    apply rt_cat hcfg hactL (ip60 79 (by decide)) (mv2Fn60_op_c1 29 (by decide)) (by exact haccSz)
    apply rt_rot hactL (ip60 80 (by decide)) (mv2Fn60_op_c1 30 (by decide))
    apply rt_rot hactL (ip60 81 (by decide)) (mv2Fn60_op_c1 31 (by decide))
    apply rt_1add hcfg hactL (ip60 82 (by decide)) (mv2Fn60_op_c1 32 (by decide)) hfk hfk1
    apply rt_2dup hactL (ip60 83 (by decide)) (mv2Fn60_op_c1 33 (by decide))
    apply rt_numEq hcfg hactL (ip60 84 (by decide)) (mv2Fn60_op_c1 34 (by decide)) hfn hfk1
    exact runsTo_refl _
  by_cases heq : k + 1 = n
  · rw [if_pos heq]
    have hbT : decide (Int.ofNat n = Int.ofNat (k + 1)) = true := decide_eq_true (by simp only [Int.ofNat_eq_coe]; omega)
    rw [hbT] at hBody
    exact runsTo_trans hBody (mrh_until_true hactL (ip60 85 (by decide)) (mv2Fn60_op_c1 35 (by decide)))
  · rw [if_neg heq]
    have hbF : decide (Int.ofNat n = Int.ofNat (k + 1)) = false := decide_eq_false (by simp only [Int.ofNat_eq_coe]; omega)
    rw [hbF] at hBody
    exact runsTo_trans hBody (mrh_until_false hactL (ip60 85 (by decide)) (mv2Fn60_op_c1 35 (by decide)))

private theorem mv2_fn60_phase2_lanes (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (h shared phead pub96 : ByteArray) (alt : List ByteArray)
    (hhSz : h.size = 32) (hpubSz : pub96.size = 96) :
    RunsTo 35
      { ops := mv2FnOps_60, ip := 89, codeSep := cs,
        stack := [h, shared, phead, pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_60, ip := 124, codeSep := cs,
        stack := [Sha256.sha256 (((mv2InitStBytes ++ ByteArray.mk #[0x00]) ++ pub96) ++ ctxHashToLanes32 h),
                  shared, phead, pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hf4 := fitsNum_small 4 (by decide); have hf7 := fitsNum_small 7 (by decide)
  have hs1 : (h.extract 7 h.size).size = 25 := by rw [ba_size_extract h 7 h.size (by omega), hhSz]; decide
  have he1 : (h.extract 7 h.size).extract 0 7 = h.extract 7 14 := ba_extract_extract h 7 h.size 0 7 (by omega) (by omega)
  have hr1 : (h.extract 7 h.size).extract 7 (h.extract 7 h.size).size = h.extract 14 32 := by
    rw [hs1]; have := ba_extract_extract h 7 h.size 7 18 (by omega) (by omega); simpa only [hhSz] using this
  have he2 : (h.extract 14 32).extract 0 7 = h.extract 14 21 := ba_extract_extract h 14 32 0 7 (by omega) (by omega)
  have hr2 : (h.extract 14 32).extract 7 (h.extract 14 32).size = h.extract 21 32 := by
    have hsz14 : (h.extract 14 32).size = 18 := by rw [ba_size_extract h 14 32 (by decide), hhSz]; decide
    rw [hsz14]; exact ba_extract_extract h 14 32 7 11 (by omega) (by omega)
  have he3 : (h.extract 21 32).extract 0 7 = h.extract 21 28 := ba_extract_extract h 21 32 0 7 (by omega) (by omega)
  have hl0Sz : (h.extract 0 7).size = 7 := by rw [ba_size_extract h 0 7 (by decide), hhSz]; decide
  have hl1Sz : (h.extract 7 14).size = 7 := by rw [ba_size_extract h 7 14 (by decide), hhSz]; decide
  have hl2Sz : (h.extract 14 21).size = 7 := by rw [ba_size_extract h 14 21 (by decide), hhSz]; decide
  have hl3Sz : (h.extract 21 28).size = 7 := by rw [ba_size_extract h 21 28 (by decide), hhSz]; decide
  have hctSz : (ctxHashToLanes32 h).size = 32 := by
    unfold ctxHashToLanes32; simp only [mrh_ba_size_append, hl0Sz, hl1Sz, hl2Sz, hl3Sz]; decide
  have hinitSz : mv2InitStBytes.size = 32 := rfl
  have hzeroSz : (ByteArray.mk #[0x00]).size = 1 := rfl
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))))))))))))) (by decide)
  apply rt_smallInt 7 hact (ip60 89 (by decide)) (mv2Fn60_op_c1 39 (by decide))
  apply rt_split hcfg hact (ip60 90 (by decide)) (mv2Fn60_op_c1 40 (by decide)) hf7 (by rw [hhSz]; decide)
  apply rt_smallInt 7 hact (ip60 91 (by decide)) (mv2Fn60_op_c1 41 (by decide))
  apply rt_split hcfg hact (ip60 92 (by decide)) (mv2Fn60_op_c1 42 (by decide)) hf7 (by rw [hs1]; decide)
  rw [he1, hr1]
  apply rt_smallInt 7 hact (ip60 93 (by decide)) (mv2Fn60_op_c1 43 (by decide))
  apply rt_split hcfg hact (ip60 94 (by decide)) (mv2Fn60_op_c1 44 (by decide)) hf7 (by rw [ba_size_extract h 14 32 (by decide), hhSz]; decide)
  rw [he2, hr2]
  apply rt_smallInt 7 hact (ip60 95 (by decide)) (mv2Fn60_op_c1 45 (by decide))
  apply rt_split hcfg hact (ip60 96 (by decide)) (mv2Fn60_op_c1 46 (by decide)) hf7 (by rw [ba_size_extract h 21 32 (by decide), hhSz]; decide)
  rw [he3]
  apply rt_drop hact (ip60 97 (by decide)) (mv2Fn60_op_c1 47 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip60 98 (by decide)) (mv2Fn60_op_c1 48 (by decide)) (by decide) (by decide)
  apply rt_cat hcfg hact (ip60 99 (by decide)) (mv2Fn60_op_c1 49 (by decide)) (by change (h.extract 21 28 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [mrh_ba_size_append, hl3Sz, hzeroSz]; decide)
  apply rt_swap hact (ip60 100 (by decide)) (mv2Fn60_op_c2 0 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip60 101 (by decide)) (mv2Fn60_op_c2 1 (by decide)) (by decide) (by decide)
  apply rt_cat hcfg hact (ip60 102 (by decide)) (mv2Fn60_op_c2 2 (by decide)) (by change (h.extract 14 21 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [mrh_ba_size_append, hl2Sz, hzeroSz]; decide)
  apply rt_swap hact (ip60 103 (by decide)) (mv2Fn60_op_c2 3 (by decide))
  apply rt_cat hcfg hact (ip60 104 (by decide)) (mv2Fn60_op_c2 4 (by decide)) (by change ((h.extract 14 21 ++ ByteArray.mk #[0x00]) ++ (h.extract 21 28 ++ ByteArray.mk #[0x00])).size ≤ 10000; simp only [mrh_ba_size_append, hl2Sz, hl3Sz, hzeroSz]; decide)
  apply rt_swap hact (ip60 105 (by decide)) (mv2Fn60_op_c2 5 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip60 106 (by decide)) (mv2Fn60_op_c2 6 (by decide)) (by decide) (by decide)
  apply rt_cat hcfg hact (ip60 107 (by decide)) (mv2Fn60_op_c2 7 (by decide)) (by change (h.extract 7 14 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [mrh_ba_size_append, hl1Sz, hzeroSz]; decide)
  apply rt_swap hact (ip60 108 (by decide)) (mv2Fn60_op_c2 8 (by decide))
  apply rt_cat hcfg hact (ip60 109 (by decide)) (mv2Fn60_op_c2 9 (by decide)) (by change ((h.extract 7 14 ++ ByteArray.mk #[0x00]) ++ ((h.extract 14 21 ++ ByteArray.mk #[0x00]) ++ (h.extract 21 28 ++ ByteArray.mk #[0x00]))).size ≤ 10000; simp only [mrh_ba_size_append, hl1Sz, hl2Sz, hl3Sz, hzeroSz]; decide)
  apply rt_swap hact (ip60 110 (by decide)) (mv2Fn60_op_c2 10 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip60 111 (by decide)) (mv2Fn60_op_c2 11 (by decide)) (by decide) (by decide)
  apply rt_cat hcfg hact (ip60 112 (by decide)) (mv2Fn60_op_c2 12 (by decide)) (by change (h.extract 0 7 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [mrh_ba_size_append, hl0Sz, hzeroSz]; decide)
  apply rt_swap hact (ip60 113 (by decide)) (mv2Fn60_op_c2 13 (by decide))
  apply rt_cat hcfg hact (ip60 114 (by decide)) (mv2Fn60_op_c2 14 (by decide)) (by change (ctxHashToLanes32 h).size ≤ 10000; rw [hctSz]; decide)
  apply rt_push (.direct 32) mv2InitStBytes hcfg hact (ip60 115 (by decide)) (mv2Fn60_op_c2 15 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip60 116 (by decide)) (mv2Fn60_op_c2 16 (by decide)) (by decide) (by decide)
  apply rt_cat hcfg hact (ip60 117 (by decide)) (mv2Fn60_op_c2 17 (by decide)) (by change (mv2InitStBytes ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [mrh_ba_size_append, hinitSz, hzeroSz]; decide)
  apply rt_smallInt 4 hact (ip60 118 (by decide)) (mv2Fn60_op_c2 18 (by decide))
  apply rt_pick hcfg hact (ip60 119 (by decide)) (mv2Fn60_op_c2 19 (by decide)) hf4 rfl
  apply rt_cat hcfg hact (ip60 120 (by decide)) (mv2Fn60_op_c2 20 (by decide)) (by change ((mv2InitStBytes ++ ByteArray.mk #[0x00]) ++ pub96).size ≤ 10000; simp only [mrh_ba_size_append, hinitSz, hpubSz, hzeroSz]; decide)
  apply rt_swap hact (ip60 121 (by decide)) (mv2Fn60_op_c2 21 (by decide))
  apply rt_cat hcfg hact (ip60 122 (by decide)) (mv2Fn60_op_c2 22 (by decide)) (by change (((mv2InitStBytes ++ ByteArray.mk #[0x00]) ++ pub96) ++ ctxHashToLanes32 h).size ≤ 10000; simp only [mrh_ba_size_append, hinitSz, hpubSz, hctSz, hzeroSz]; decide)
  apply rt_sha256 hact (ip60 123 (by decide)) (mv2Fn60_op_c2 23 (by decide))
  exact runsTo_refl _

private theorem mv2_fn60_phase2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (shared phead pub96 : ByteArray) (alt : List ByteArray)
    (hpubSz : pub96.size = 96)
    (hpos : 1 ≤ tx.outputs.size) (hltN : tx.outputs.size < 100000)
    (hokAll : ∀ k : Nat, (hk : k < tx.outputs.size) → OkCtxOutput (tx.outputs[k]'hk))
    (htotSz : (serializeOutputsVm tx.outputs).size ≤ 10000) :
    RunsTo (45 + 43 * tx.outputs.size)
      { ops := mv2FnOps_60, ip := 36, codeSep := cs,
        stack := [shared, phead, pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_60, ip := 124, codeSep := cs,
        stack := [miniVmRoleHeadInitSt tx pub96, shared, phead, pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let n := tx.outputs.size
  let rest := [shared, phead, pub96]
  have hpadN : padScriptNum (encodeScriptNum (Int.ofNat n)) 4 = some (uLeBytes (Int.ofNat n) 4) :=
    mrh_padScriptNum_some_of_isSome _ 4 (mrh_padScriptNum_nat_u32 n (by omega))
  have hf4 := fitsNum_small 4 (by decide); have hfn := fitsNum_small n (by omega)
  have hPre : RunsTo 7
      { ops := mv2FnOps_60, ip := 36, codeSep := cs, stack := rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_60, ip := 43, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (Int.ofNat n) :: uLeBytes (Int.ofNat n) 4 :: rest,
        altStack := alt, controlStack := .loop 42 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) (by decide)
    refine runsTo_trans (step1_txOutputCount _ rfl hact (ip60 36 (by decide)) (mv2Fn60_op_c0 36 (by decide))) ?_
    apply rt_dup hact (ip60 37 (by decide)) (mv2Fn60_op_c0 37 (by decide))
    apply rt_smallInt 4 hact (ip60 38 (by decide)) (mv2Fn60_op_c0 38 (by decide))
    apply rt_num2bin hcfg hact (ip60 39 (by decide)) (mv2Fn60_op_c0 39 (by decide)) hf4 (by decide) hfn hpadN
    apply rt_swap hact (ip60 40 (by decide)) (mv2Fn60_op_c0 40 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (ip60 41 (by decide)) (mv2Fn60_op_c0 41 (by decide)) (by decide) (by decide)
    apply mrh_rt_begin hact (ip60 42 (by decide)) (mv2Fn60_op_c0 42 (by decide))
    exact runsTo_refl _
  have hprefLe : ∀ m : Nat, m ≤ n → (serializeOutputsVmPrefix tx.outputs m).size ≤ (serializeOutputsVm tx.outputs).size := by
    intro m hm
    have hstepLe : ∀ j : Nat, (serializeOutputsVmPrefix tx.outputs j).size ≤ (serializeOutputsVmPrefix tx.outputs (j + 1)).size := by
      intro j
      show (serializeOutputsVmPrefix tx.outputs j).size ≤
        (match tx.outputs[j]? with
         | some o => serializeOutputsVmPrefix tx.outputs j ++ serializeOutputVm o
         | none => serializeOutputsVmPrefix tx.outputs j).size
      cases tx.outputs[j]? with
      | none => exact Nat.le_refl _
      | some o => rw [mrh_ba_size_append]; omega
    have hdiff : ∀ d : Nat, (serializeOutputsVmPrefix tx.outputs m).size ≤ (serializeOutputsVmPrefix tx.outputs (m + d)).size := by
      intro d; induction d with | zero => exact Nat.le_refl _ | succ d' ih => exact Nat.le_trans ih (hstepLe (m + d'))
    have h := hdiff (n - m); rw [Nat.add_sub_of_le hm] at h; exact h
  have hLoop : ∀ rem : Nat, rem ≤ n → 1 ≤ rem →
      let k := n - rem
      RunsTo (43 * rem)
        { ops := mv2FnOps_60, ip := 43, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat n) :: serializeOutputsVmPrefix tx.outputs k :: rest,
          altStack := alt, controlStack := .loop 42 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_60, ip := 86, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat n) :: serializeOutputsVm tx.outputs :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro rem; induction rem with
    | zero => intro _ h1; omega
    | succ r ih =>
      intro hle _
      let k := n - (r + 1)
      have hk : k < n := by omega
      have hpreEq : serializeOutputsVmPrefix tx.outputs k ++ serializeOutputVm (tx.outputs[k]'hk) =
          serializeOutputsVmPrefix tx.outputs (k + 1) := by
        show serializeOutputsVmPrefix tx.outputs k ++ serializeOutputVm (tx.outputs[k]'hk) =
          match tx.outputs[k]? with
          | some o => serializeOutputsVmPrefix tx.outputs k ++ serializeOutputVm o
          | none => serializeOutputsVmPrefix tx.outputs k
        rw [Array.getElem?_eq_getElem hk]
      have haccSz : (serializeOutputsVmPrefix tx.outputs k ++ serializeOutputVm (tx.outputs[k]'hk)).size ≤ 10000 := by
        rw [hpreEq]; exact Nat.le_trans (hprefLe (k + 1) (by omega)) htotSz
      have h1 := mv2_fn60_ctx_body tx idx cfg fn hcfg cs ctrl hact k hk hltN (hokAll k hk)
        (serializeOutputsVmPrefix tx.outputs k) haccSz rest alt
      dsimp only at h1
      cases r with
      | zero =>
        have hkn : k + 1 = tx.outputs.size := by omega
        rw [if_pos hkn, hpreEq, hkn] at h1; simpa only [Nat.mul_one, serializeOutputsVm] using h1
      | succ r' =>
        have hkn : k + 1 ≠ tx.outputs.size := by omega
        rw [if_neg hkn, hpreEq] at h1
        have hnext := ih (by omega) (by omega)
        have hkeq : k + 1 = n - (r' + 1) := by omega
        rw [hkeq] at h1; exact rt_cast_cost (by omega) (runsTo_trans h1 hnext)
  have hLoop0 := hLoop n (Nat.le_refl n) hpos
  simp only [Nat.sub_self, serializeOutputsVmPrefix] at hLoop0
  have hMid : RunsTo 3
      { ops := mv2FnOps_60, ip := 86, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat n) :: serializeOutputsVm tx.outputs :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_60, ip := 89, codeSep := cs,
        stack := Sha256.sha256 (serializeOutputsVm tx.outputs) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_drop hact (ip60 86 (by decide)) (mv2Fn60_op_c1 36 (by decide))
    apply rt_drop hact (ip60 87 (by decide)) (mv2Fn60_op_c1 37 (by decide))
    apply rt_sha256 hact (ip60 88 (by decide)) (mv2Fn60_op_c1 38 (by decide))
    exact runsTo_refl _
  have hLanes := mv2_fn60_phase2_lanes tx idx cfg fn hcfg cs ctrl hact (Sha256.sha256 (serializeOutputsVm tx.outputs)) shared phead pub96 alt (sha256_size _) hpubSz
  exact rt_cast_cost (by dsimp only [n]; omega) (runsTo_trans (runsTo_trans (runsTo_trans hPre hLoop0) hMid) hLanes)

set_option maxRecDepth 20000 in
/-- Exact 53-byte `CTX` output serialization loop inside shipped `mv2FnBody_60[45..98)` is
    byte-identical to `v2FnBody_60[29..82)` (`roleHead_ctx_bytes`). -/
theorem mv2RoleHead_ctx_eq : mv2FnBody_60.extract 45 98 = v2FnBody_60.extract 29 82 := by decide

theorem decode_mv2RoleHead_ctx : decodeBytecode (mv2FnBody_60.extract 45 98) = some roleHead_ctx_ops := by
  rw [mv2RoleHead_ctx_eq]; exact decode_v2RoleHead_ctx

/-- **Certified Shipped `minivm-v2` `ROLE_HEAD` `CTX` Loop (`mv2FnBody_60[45..98)`):**
    Exact BCH-2026 transaction output commitment over arbitrary `tx.outputs.size ≥ 1`. -/
abbrev cert_mv2_roleHead_CTX_loop := @cert_v2_roleHead_CTX_loop

/-! ## Section 4: Phases 3–6 (Zero-Check Sumcheck & Shift Sumcheck) -/

private theorem mv2_fn60_sqz6_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (rest alt : List ByteArray) :
    ∀ (ks : List Nat) (st acc : ByteArray),
      ks ≠ [] → ks.length ≤ 16 → st.size = 32 → (sqzEfVec ks st acc).1 →
      RunsTo (sqzEfVec ks st acc).2.2
        { ops := mv2FnOps_60, ip := 138, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat ks.length) :: acc :: st :: rest,
          altStack := alt, controlStack := .loop 137 false :: ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_60, ip := 152, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 0) :: (sqzEfVec ks st acc).2.1.2 :: (sqzEfVec ks st acc).2.1.1 :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 137 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk19 := mv2FnLookup_of_hasTable htbl mv2FnLookup_19
  have hlk3 := mrh_lk_small htbl 3 0x03 mv2FnBody_3 mrh_enc_3 mv2FnLookup_3
  have hf3 := fitsNum_small 3 (by decide)
  intro ks
  induction ks with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons k rem ih =>
    intro st acc _ hksLe hstSz hok
    simp only [sqzEfVec] at hok ⊢
    rcases hok with ⟨hacc, hacc1Sz, hokRem⟩
    let st1 := (sqzEfIter k st).1
    let r := (sqzEfIter k st).2
    let acc1 := acc ++ encodeEF3_24 r
    have hst1Sz : st1.size = 32 := mrh_sqzEfIter_st_size k st
    have hrC : r.canonical := sqzEfIter_canonical k st hacc
    have hfLen := fitsNum_small (rem.length + 1) (by simp only [List.length_cons] at hksLe; omega)
    have hfRem := fitsNum_small rem.length (by simp only [List.length_cons] at hksLe; omega)
    have hStepPre : RunsTo (34 + 39 * (k + 1))
        { ops := mv2FnOps_60, ip := 138, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (rem.length + 1)) :: acc :: st :: rest,
          altStack := alt, controlStack := .loop 137 false :: ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_60, ip := 151, codeSep := cs,
          stack := encodeBool (rem.length == 0) :: encodeScriptNum (Int.ofNat rem.length) :: acc1 :: st1 :: rest,
          altStack := alt, controlStack := .loop 137 false :: ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 39 * (k + 1)) + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by omega)
      apply rt_rot hactL (ip60 138 (by decide)) (mv2Fn60_op_c2 38 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hactL (ip60 139 (by decide)) (mv2Fn60_op_c2 39 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_mv2_fn19_SQZ_EF hactL (ip60 140 (by decide)) (mv2Fn60_op_c2 40 (by decide)) hlk19 decode_mv2FnBody_19
        ⟨hcfg, rfl, rfl, k, st, encodeScriptNum (Int.ofNat (rem.length + 1)) :: acc :: rest, by omega, hacc, rfl, rfl, rfl⟩
      apply rt_smallInt 3 hactL (ip60 141 (by decide)) (mv2Fn60_op_c2 41 (by decide))
      apply rt_invoke cert_mv2_fn3_PK_EF hactL (ip60 142 (by decide)) (mv2Fn60_op_c2 42 (by decide)) hlk3 decode_mv2FnBody_3
        ⟨hcfg, rfl, rfl, rfl, r, st1 :: encodeScriptNum (Int.ofNat (rem.length + 1)) :: acc :: rest, hrC, rfl, rfl⟩
      apply rt_smallInt 3 hactL (ip60 143 (by decide)) (mv2Fn60_op_c2 43 (by decide))
      apply rt_roll hcfg hactL (ip60 144 (by decide)) (mv2Fn60_op_c2 44 (by decide)) hf3 rfl
      apply rt_swap hactL (ip60 145 (by decide)) (mv2Fn60_op_c2 45 (by decide))
      apply rt_cat hcfg hactL (ip60 146 (by decide)) (mv2Fn60_op_c2 46 (by decide)) (by exact hacc1Sz)
      apply rt_rot hactL (ip60 147 (by decide)) (mv2Fn60_op_c2 47 (by decide))
      apply rt_1sub hcfg hactL (ip60 148 (by decide)) (mv2Fn60_op_c2 48 (by decide)) hfLen (by rw [mrh_ofNat_succ_sub_one]; exact hfRem)
      rw [mrh_ofNat_succ_sub_one]
      apply rt_dup hactL (ip60 149 (by decide)) (mv2Fn60_op_c2 49 (by decide))
      apply rt_not hcfg hactL (ip60 150 (by decide)) (mv2Fn60_op_c3 0 (by decide)) hfRem
      rw [mrh_encodeNotInt_nat rem.length]
      exact runsTo_refl _
    cases rem with
    | nil =>
      simp only [List.length_nil, sqzEfVec] at hStepPre ⊢
      exact rt_cast_cost (by omega) (runsTo_trans hStepPre (mrh_until_true hactL (ip60 151 (by decide)) (mv2Fn60_op_c3 1 (by decide))))
    | cons k2 rem2 =>
      have hF : ((k2 :: rem2).length == 0) = false := rfl
      rw [hF] at hStepPre
      have hRest := ih st1 acc1 (List.cons_ne_nil _ _) (by simp only [List.length_cons] at hksLe ⊢; omega) hst1Sz hokRem
      exact rt_cast_cost (by change (34 + 39 * (k + 1) + 1) + (sqzEfVec (k2 :: rem2) st1 acc1).2.2 = (35 + 39 * (k + 1)) + (sqzEfVec (k2 :: rem2) st1 acc1).2.2; omega)
        (runsTo_trans (runsTo_trans hStepPre (mrh_until_false hactL (ip60 151 (by decide)) (mv2Fn60_op_c3 1 (by decide)))) hRest)

private theorem mv2_fn60_phase3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (st0 rt0 g0 pRem2 shared pub96 : ByteArray) (alt : List ByteArray)
    (kAlpha : Nat) (ksZc : List Nat)
    (hst0Sz : st0.size = 32) (hrt0Sz : rt0.size = 32) (hg0Sz : g0.size = 24)
    (hp2Le : (g0 ++ pRem2).size ≤ 10000)
    (hksLen : ksZc.length = 6)
    (haccAlpha : SqzAcceptsAt kAlpha (obsSpec (obsSpec st0 rt0) g0))
    (hokZc : (sqzEfVec ksZc (sqzEfIter kAlpha (obsSpec (obsSpec st0 rt0) g0)).1 ByteArray.empty).1) :
    let st1 := obsSpec st0 rt0
    let st1' := obsSpec st1 g0
    let r2 := sqzEfIter kAlpha st1'
    let r3 := sqzEfVec ksZc r2.1 ByteArray.empty
    RunsTo (62 + 39 * (kAlpha + 1) + r3.2.2)
      { ops := mv2FnOps_60, ip := 124, codeSep := cs,
        stack := [st0, shared, (rt0 ++ g0 ++ pRem2), pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_60, ip := 154, codeSep := cs,
        stack := [r3.2.1.1, pRem2, g0, rt0, shared, pub96],
        altStack := r3.2.1.2 :: encodeEF3_24 r2.2 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro st1 st1'
  let st2 := (sqzEfIter kAlpha st1').1
  let alpha := (sqzEfIter kAlpha st1').2
  let cZc := (sqzEfVec ksZc st2 ByteArray.empty).2.2
  have hst1Sz : st1.size = 32 := sha256_size _
  have hst2Sz : st2.size = 32 := mrh_sqzEfIter_st_size kAlpha st1'
  have hlk34 := mv2FnLookup_of_hasTable htbl mv2FnLookup_34
  have hlk46 := mv2FnLookup_of_hasTable htbl mv2FnLookup_46
  have hf2 := fitsNum_small 2 (by decide); have hf32 := fitsNum_small 32 (by decide)
  have hp1Eq : (rt0 ++ g0 ++ pRem2) = rt0 ++ (g0 ++ pRem2) := mrh_ba_append_assoc rt0 g0 pRem2
  have hp1Sz : 32 ≤ (rt0 ++ g0 ++ pRem2).size := by rw [hp1Eq, mrh_ba_size_append, hrt0Sz]; omega
  have hksNe : ksZc ≠ [] := by intro h; rw [h] at hksLen; simp at hksLen
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 6 + (1 + (1 + (40 + 39 * (kAlpha + 1)) + (1 + (1 + (1 + (cZc + (1 + (1 + 0))))))))))))))))) (by change _ = 62 + 39 * (kAlpha + 1) + cZc; omega)
  apply rt_smallInt 2 hact (ip60 124 (by decide)) (mv2Fn60_op_c2 24 (by decide))
  apply rt_roll hcfg hact (ip60 125 (by decide)) (mv2Fn60_op_c2 25 (by decide)) hf2 rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip60 126 (by decide)) (mv2Fn60_op_c2 26 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_32]
  apply rt_split hcfg hact (ip60 127 (by decide)) (mv2Fn60_op_c2 27 (by decide)) hf32 hp1Sz
  rw [hp1Eq, mrh_ba_extract_left hrt0Sz, mrh_ba_extract_right hrt0Sz]
  apply rt_rot hact (ip60 128 (by decide)) (mv2Fn60_op_c2 28 (by decide))
  apply rt_smallInt 2 hact (ip60 129 (by decide)) (mv2Fn60_op_c2 29 (by decide))
  apply rt_pick hcfg hact (ip60 130 (by decide)) (mv2Fn60_op_c2 30 (by decide)) hf2 rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x22]) hcfg hact (ip60 131 (by decide)) (mv2Fn60_op_c2 31 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn34_OBS hact (ip60 132 (by decide)) (mv2Fn60_op_c2 32 (by decide)) hlk34 decode_mv2FnBody_34
    ⟨hcfg, rfl, rfl, rfl, rt0, st0, [g0 ++ pRem2, rt0, shared, pub96], by rw [hst0Sz, hrt0Sz]; decide, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x2e]) hcfg hact (ip60 133 (by decide)) (mv2Fn60_op_c2 33 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn46_SWAP_SPLIT24_OBS_SQZ hact (ip60 134 (by decide)) (mv2Fn60_op_c2 34 (by decide)) hlk46 decode_mv2FnBody_46
    ⟨hcfg, htbl, rfl, st1, g0, pRem2, kAlpha, [rt0, shared, pub96], by rw [hst1Sz]; decide, hg0Sz, hp2Le, haccAlpha, rfl, rfl, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (ip60 135 (by decide)) (mv2Fn60_op_c2 35 (by decide)) (by decide) (by decide)
  apply rt_smallInt 6 hact (ip60 136 (by decide)) (mv2Fn60_op_c2 36 (by decide))
  apply mrh_rt_begin hact (ip60 137 (by decide)) (mv2Fn60_op_c2 37 (by decide))
  rw [← hksLen]
  refine runsTo_trans (mv2_fn60_sqz6_loop tx idx cfg fn hcfg htbl cs ctrl hact [pRem2, g0, rt0, shared, pub96] (encodeEF3_24 alpha :: alt) ksZc st2 ByteArray.empty hksNe (by omega) hst2Sz hokZc) ?_
  apply rt_drop hact (ip60 152 (by decide)) (mv2Fn60_op_c3 2 (by decide))
  apply rt_toAlt hact (ip60 153 (by decide)) (mv2Fn60_op_c3 3 (by decide))
  exact runsTo_refl _

private theorem mv2_fn60_phase4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (st3 outerEvals pRem4 g0 rt0 shared pub96 : ByteArray) (alt : List ByteArray)
    (kEtaZc : Nat) (wsDeg8 : List ScDeg8RoundWitness)
    (hst3Sz : st3.size = 32) (hg0Sz : g0.size = 24) (hg0Can : (decodeEF3_24 g0).canonical)
    (houterSz : outerEvals.size = 1056) (hwsLen : wsDeg8.length = 7)
    (haccEta : SqzAcceptsAt kEtaZc st3)
    (hokDeg8 : (scDeg8Spec wsDeg8 (sqzEfIter kEtaZc st3).1 (EF3.mul (sqzEfIter kEtaZc st3).2 (decodeEF3_24 g0)) ByteArray.empty).1) :
    let r4 := sqzEfIter kEtaZc st3
    let clZc0 := EF3.mul r4.2 (decodeEF3_24 g0)
    let r5 := scDeg8Spec wsDeg8 r4.1 clZc0 ByteArray.empty
    let st6 := obsSpec r5.2.1.1 outerEvals
    ∃ c4, RunsTo c4
      { ops := mv2FnOps_60, ip := 154, codeSep := cs,
        stack := [st3, (scDeg8Stream wsDeg8 ++ (outerEvals ++ pRem4)), g0, rt0, shared, pub96],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_60, ip := 189, codeSep := cs,
        stack := [st6, pRem4, outerEvals, r5.2.1.2.2,
                  encodeScriptNum r5.2.1.2.1.c2, encodeScriptNum r5.2.1.2.1.c1, encodeScriptNum r5.2.1.2.1.c0,
                  g0, rt0, shared, pub96],
        altStack := encodeEF3_24 r4.2 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let st4 := (sqzEfIter kEtaZc st3).1
  let etaZc := (sqzEfIter kEtaZc st3).2
  let g0Val := decodeEF3_24 g0
  let clZc0 := EF3.mul etaZc g0Val
  let st5 := (scDeg8Spec wsDeg8 st4 clZc0 ByteArray.empty).2.1.1
  let clZc1 := (scDeg8Spec wsDeg8 st4 clZc0 ByteArray.empty).2.1.2.1
  let rx1 := (scDeg8Spec wsDeg8 st4 clZc0 ByteArray.empty).2.1.2.2
  have hetaC : etaZc.canonical := sqzEfIter_canonical kEtaZc st3 haccEta
  have hst4Sz : st4.size = 32 := mrh_sqzEfIter_st_size kEtaZc st3
  have hcl0C : clZc0.canonical := mrh_ef3_mul_canon etaZc g0Val
  have hDegProps := mrh_scDeg8Spec_props wsDeg8 st4 clZc0 ByteArray.empty hokDeg8
    (fun _ hi => by simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity] at hi; omega)
    (by simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity])
  have hwsNe : wsDeg8 ≠ [] := by intro h; rw [h] at hwsLen; simp at hwsLen
  have hst5Sz : st5.size = 32 := (hDegProps.1 hwsNe).1
  have hlk19 := mv2FnLookup_of_hasTable htbl mv2FnLookup_19
  have hlk3 := mrh_lk_small htbl 3 0x03 mv2FnBody_3 mrh_enc_3 mv2FnLookup_3
  have hlk7 := mrh_lk_small htbl 7 0x07 mv2FnBody_7 mrh_enc_7 mv2FnLookup_7
  have hlk1 := mrh_lk_small htbl 1 0x01 mv2FnBody_1 mrh_enc_1 mv2FnLookup_1
  have hlk78 := mv2FnLookup_of_hasTable htbl mv2FnLookup_78
  have hlk30 := mv2FnLookup_of_hasTable htbl mv2FnLookup_30
  have hf2 := fitsNum_small 2 (by decide); have hf5 := fitsNum_small 5 (by decide)
  have hf1056 := fitsNum_small 1056 (by decide)
  have ⟨cDeg8, hDeg8⟩ := cert_mv2_fn78_SC_DEG8 tx idx cfg hcfg fn htbl cs
    (.callFrame mv2FnOps_60 184 cs :: ctrl) (by simpa [executionIsActive] using hact)
    wsDeg8 st4 (outerEvals ++ pRem4) clZc0 [g0, rt0, shared, pub96] (encodeEF3_24 etaZc :: alt)
    (by omega) (by omega) (by omega) hcl0C hokDeg8
  rw [hwsLen] at hDeg8
  have hInv78 := invoke_spec
    { ops := mv2FnOps_60, ip := 183, codeSep := cs,
      stack := ByteArray.mk #[0x4e] :: encodeScriptNum clZc0.c2 :: encodeScriptNum clZc0.c1 :: encodeScriptNum clZc0.c0 ::
               st4 :: (scDeg8Stream wsDeg8 ++ (outerEvals ++ pRem4)) :: encodeScriptNum (Int.ofNat 7) :: g0 :: rt0 :: shared :: pub96 :: [],
      altStack := encodeEF3_24 etaZc :: alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    (ByteArray.mk #[0x4e]) mv2FnBody_78 mv2FnOps_78
    _ _ _ fn cDeg8 rfl hact (ip60 183 (by decide)) (mv2Fn60_op_c3 33 (by decide)) rfl hlk78 decode_mv2FnBody_78 hDeg8
  dsimp only at hInv78
  refine ⟨1 + (1 + (1 + 39 * (kEtaZc + 1)) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + cDeg8) + (1 + (1 + (1 + (1 + (1 + 13 + 0)))))))))))))))))))))))))))))))))), ?_⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (ip60 154 (by decide)) (mv2Fn60_op_c3 4 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn19_SQZ_EF hact (ip60 155 (by decide)) (mv2Fn60_op_c3 5 (by decide)) hlk19 decode_mv2FnBody_19
    ⟨hcfg, rfl, rfl, kEtaZc, st3, [scDeg8Stream wsDeg8 ++ (outerEvals ++ pRem4), g0, rt0, shared, pub96], by omega, haccEta, rfl, rfl, rfl⟩
  apply rt_smallInt 2 hact (ip60 156 (by decide)) (mv2Fn60_op_c3 6 (by decide))
  apply rt_pick hcfg hact (ip60 157 (by decide)) (mv2Fn60_op_c3 7 (by decide)) hf2 rfl
  apply rt_smallInt 2 hact (ip60 158 (by decide)) (mv2Fn60_op_c3 8 (by decide))
  apply rt_pick hcfg hact (ip60 159 (by decide)) (mv2Fn60_op_c3 9 (by decide)) hf2 rfl
  apply rt_smallInt 2 hact (ip60 160 (by decide)) (mv2Fn60_op_c3 10 (by decide))
  apply rt_pick hcfg hact (ip60 161 (by decide)) (mv2Fn60_op_c3 11 (by decide)) hf2 rfl
  apply rt_smallInt 3 hact (ip60 162 (by decide)) (mv2Fn60_op_c3 12 (by decide))
  apply rt_invoke cert_mv2_fn3_PK_EF hact (ip60 163 (by decide)) (mv2Fn60_op_c3 13 (by decide)) hlk3 decode_mv2FnBody_3
    ⟨hcfg, rfl, rfl, rfl, etaZc, _, hetaC, rfl, rfl⟩
  apply rt_toAlt hact (ip60 164 (by decide)) (mv2Fn60_op_c3 14 (by decide))
  apply rt_smallInt 5 hact (ip60 165 (by decide)) (mv2Fn60_op_c3 15 (by decide))
  apply rt_pick hcfg hact (ip60 166 (by decide)) (mv2Fn60_op_c3 16 (by decide)) hf5 rfl
  apply rt_smallInt 7 hact (ip60 167 (by decide)) (mv2Fn60_op_c3 17 (by decide))
  apply rt_invoke cert_mv2_fn7_UNP_EF hact (ip60 168 (by decide)) (mv2Fn60_op_c3 18 (by decide)) hlk7 decode_mv2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, g0, _, hg0Sz, hg0Can, rfl, rfl⟩
  apply rt_smallInt 1 hact (ip60 169 (by decide)) (mv2Fn60_op_c3 19 (by decide))
  apply rt_invoke cert_mv2_fn1_MULE hact (ip60 170 (by decide)) (mv2Fn60_op_c3 20 (by decide)) hlk1 decode_mv2FnBody_1
    ⟨hcfg, htbl, rfl, rfl, rfl, etaZc, g0Val, _, hetaC, hg0Can, rfl, rfl⟩
  apply rt_smallInt 7 hact (ip60 171 (by decide)) (mv2Fn60_op_c3 21 (by decide))
  apply rt_smallInt 5 hact (ip60 172 (by decide)) (mv2Fn60_op_c3 22 (by decide))
  apply rt_roll hcfg hact (ip60 173 (by decide)) (mv2Fn60_op_c3 23 (by decide)) hf5 rfl
  apply rt_smallInt 5 hact (ip60 174 (by decide)) (mv2Fn60_op_c3 24 (by decide))
  apply rt_roll hcfg hact (ip60 175 (by decide)) (mv2Fn60_op_c3 25 (by decide)) hf5 rfl
  apply rt_smallInt 5 hact (ip60 176 (by decide)) (mv2Fn60_op_c3 26 (by decide))
  apply rt_roll hcfg hact (ip60 177 (by decide)) (mv2Fn60_op_c3 27 (by decide)) hf5 rfl
  apply rt_smallInt 5 hact (ip60 178 (by decide)) (mv2Fn60_op_c3 28 (by decide))
  apply rt_roll hcfg hact (ip60 179 (by decide)) (mv2Fn60_op_c3 29 (by decide)) hf5 rfl
  apply rt_smallInt 5 hact (ip60 180 (by decide)) (mv2Fn60_op_c3 30 (by decide))
  apply rt_roll hcfg hact (ip60 181 (by decide)) (mv2Fn60_op_c3 31 (by decide)) hf5 rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x4e]) hcfg hact (ip60 182 (by decide)) (mv2Fn60_op_c3 32 (by decide)) (by decide) (by decide)
  refine runsTo_trans hInv78 ?_
  apply rt_smallInt 5 hact (ip60 184 (by decide)) (mv2Fn60_op_c3 34 (by decide))
  apply rt_roll hcfg hact (ip60 185 (by decide)) (mv2Fn60_op_c3 35 (by decide)) hf5 rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x04]) hcfg hact (ip60 186 (by decide)) (mv2Fn60_op_c3 36 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_1056]
  apply rt_push (.direct 1) (ByteArray.mk #[0x1e]) hcfg hact (ip60 187 (by decide)) (mv2Fn60_op_c3 37 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn30_SPLIT_ROLL6_OBS hact (ip60 188 (by decide)) (mv2Fn60_op_c3 38 (by decide)) hlk30 decode_mv2FnBody_30
    ⟨hcfg, htbl, rfl, rfl, rfl, 1056, outerEvals ++ pRem4, rx1,
     encodeScriptNum clZc1.c2, encodeScriptNum clZc1.c1, encodeScriptNum clZc1.c0, st5, [g0, rt0, shared, pub96],
     by rw [mrh_ba_size_append, houterSz]; omega, hf1056, by rw [hst5Sz]; decide, rfl,
     by rw [mrh_ba_extract_left houterSz, mrh_ba_extract_right houterSz]⟩
  exact runsTo_refl _

private theorem mv2_fn60_outer44_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (outerEvals : ByteArray) (houterSz : outerEvals.size = 1056)
    (houterCan : ∀ i < 44, (decodeEF3_24 (outerEvals.extract (24 * i) (24 * (i + 1)))).canonical)
    (rest alt : List ByteArray) :
    ∀ rem : Nat, rem ≤ 44 → 1 ≤ rem →
      let k := 44 - rem
      RunsTo (34 * rem)
        { ops := mv2FnOps_60, ip := 192, codeSep := cs,
          stack := outerEvals.extract (24 * k) 1056 :: rest,
          altStack := alt, controlStack := .loop 191 false :: ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_60, ip := 202, codeSep := cs,
          stack := ByteArray.empty :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 191 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk7 := mrh_lk_small htbl 7 0x07 mv2FnBody_7 mrh_enc_7 mv2FnLookup_7
  have hf24 := fitsNum_small 24 (by decide)
  intro rem; induction rem with
  | zero => intro _ h1; omega
  | succ r ih =>
    intro hle _
    let k := 44 - (r + 1)
    let cur := outerEvals.extract (24 * k) 1056
    let chunk := outerEvals.extract (24 * k) (24 * (k + 1))
    let nxt := outerEvals.extract (24 * (k + 1)) 1056
    have hcurSz : cur.size = 24 * (r + 1) := by
      dsimp only [cur]; rw [ba_size_extract outerEvals (24 * k) 1056 (by omega), houterSz]; omega
    have hchunkSz : chunk.size = 24 := by
      dsimp only [chunk]; rw [ba_size_extract outerEvals (24 * k) (24 * (k + 1)) (by omega), houterSz]; omega
    have hnxtSz : nxt.size = 24 * r := by
      dsimp only [nxt]; rw [ba_size_extract outerEvals (24 * (k + 1)) 1056 (by omega), houterSz]; omega
    have hspL : cur.extract 0 24 = chunk := by
      have h := ba_extract_extract outerEvals (24 * k) 1056 0 24 (by omega) (by omega)
      simpa only [Nat.add_zero, show 24 * k + 24 = 24 * (k + 1) by omega] using h
    have hspR : cur.extract 24 cur.size = nxt := by
      rw [hcurSz]; have h := ba_extract_extract outerEvals (24 * k) 1056 24 (24 * r) (by omega) (by omega)
      simpa only [show 24 + 24 * r = 24 * (r + 1) by omega, show 24 * k + 24 = 24 * (k + 1) by omega,
                  show 24 * (k + 1) + 24 * r = 1056 by omega] using h
    have hPre : RunsTo 33
        { ops := mv2FnOps_60, ip := 192, codeSep := cs, stack := cur :: rest,
          altStack := alt, controlStack := .loop 191 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_60, ip := 201, codeSep := cs, stack := encodeBool (24 * r == 0) :: nxt :: rest,
          altStack := alt, controlStack := .loop 191 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + (1 + (1 + 0))))))))) (by decide)
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hactL (ip60 192 (by decide)) (mv2Fn60_op_c3 42 (by decide)) (by decide) (by decide)
      rw [← mrh_enc_24]
      apply rt_split hcfg hactL (ip60 193 (by decide)) (mv2Fn60_op_c3 43 (by decide)) hf24 (by omega)
      rw [hspL, hspR]
      apply rt_swap hactL (ip60 194 (by decide)) (mv2Fn60_op_c3 44 (by decide))
      apply rt_smallInt 7 hactL (ip60 195 (by decide)) (mv2Fn60_op_c3 45 (by decide))
      apply rt_invoke cert_mv2_fn7_UNP_EF hactL (ip60 196 (by decide)) (mv2Fn60_op_c3 46 (by decide)) hlk7 decode_mv2FnBody_7
        ⟨hcfg, rfl, rfl, rfl, chunk, nxt :: rest, hchunkSz, houterCan k (by omega), rfl, rfl⟩
      apply rt_2drop hactL (ip60 197 (by decide)) (mv2Fn60_op_c3 47 (by decide))
      apply rt_drop hactL (ip60 198 (by decide)) (mv2Fn60_op_c3 48 (by decide))
      apply rt_size hactL (ip60 199 (by decide)) (mv2Fn60_op_c3 49 (by decide))
      change RunsTo _ { ops := mv2FnOps_60, ip := 200, codeSep := cs, stack := encodeScriptNum (Int.ofNat nxt.size) :: nxt :: rest, altStack := alt, controlStack := .loop 191 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
      rw [hnxtSz]
      apply rt_not hcfg hactL (ip60 200 (by decide)) (mv2Fn60_op_c4 0 (by decide)) (fitsNum_small (24 * r) (by omega))
      rw [mrh_encodeNotInt_nat (24 * r)]
      exact runsTo_refl _
    cases r with
    | zero =>
      have hne : nxt = ByteArray.empty := by
        apply ba_ext; dsimp only [nxt]; rw [show 24 * (k + 1) = 1056 by omega, ba_data_extract outerEvals 1056 1056 (Nat.le_refl _)]
        apply Array.toList_inj.mp; simp [ByteArray.empty, ByteArray.emptyWithCapacity]
      rw [hne] at hPre
      exact rt_cast_cost (by decide) (runsTo_trans hPre (mrh_until_true hactL (ip60 201 (by decide)) (mv2Fn60_op_c4 1 (by decide))))
    | succ r' =>
      have hF : (24 * (r' + 1) == 0) = false := beq_false_of_ne (by omega)
      rw [hF] at hPre
      have hnext := ih (by omega) (by omega)
      have hkeq : 24 * (k + 1) = 24 * (44 - (r' + 1)) := by omega
      have hStep := runsTo_trans hPre (mrh_until_false hactL (ip60 201 (by decide)) (mv2Fn60_op_c4 1 (by decide)))
      dsimp only [nxt] at hStep; rw [hkeq] at hStep
      exact rt_cast_cost (by omega) (runsTo_trans hStep hnext)

private theorem mv2_fn60_phase5 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (st6 pRem4 outerEvals rx1 g0 rt0 shared pub96 zcR6 : ByteArray)
    (etaZc clZc1 : EF3) (inp1 : TxInput) (aux48 : ByteArray) (alt : List ByteArray)
    (houterSz : outerEvals.size = 1056)
    (houterCan : ∀ i < 44, (decodeEF3_24 (outerEvals.extract (24 * i) (24 * (i + 1)))).canonical)
    (hzcSz : zcR6.size = 144)
    (hzcCan : ∀ i < 6, (decodeEF3_24 (zcR6.extract (24 * i) (24 * (i + 1)))).canonical)
    (hrxSz : rx1.size = 168)
    (hrxCan : ∀ i < 7, (decodeEF3_24 (rx1.extract (24 * i) (24 * (i + 1)))).canonical)
    (hetaC : etaZc.canonical) (hcl1C : clZc1.canonical)
    (hin1 : tx.inputs[1]? = some inp1)
    (hin1Ge : 8886 ≤ inp1.unlockingBytecode.size) (hin1Le : inp1.unlockingBytecode.size ≤ 10000)
    (hin1Tag : inp1.unlockingBytecode.extract 8837 8838 = ByteArray.mk #[0x30])
    (hin1Aux : inp1.unlockingBytecode.extract 8838 8886 = aux48)
    (hairC : (decodeEF3_24 (aux48.extract 0 24)).canonical)
    (hbind :
      let eqVal := eqFoldSpec
        (EF3.eqFactor (decodeEF3_24 (zcR6.extract 0 24)) (decodeEF3_24 (rx1.extract 0 24)))
        [(zcR6.extract 24 48, rx1.extract 24 48), (zcR6.extract 48 72, rx1.extract 48 72),
         (zcR6.extract 72 96, rx1.extract 72 96), (zcR6.extract 96 120, rx1.extract 96 120),
         (zcR6.extract 120 144, rx1.extract 120 144)]
      EF3.add (EF3.mul eqVal (decodeEF3_24 (aux48.extract 0 24)))
              (EF3.mul etaZc (decodeEF3_24 (outerEvals.extract 1032 1056))) = clZc1) :
    RunsTo 3002
      { ops := mv2FnOps_60, ip := 189, codeSep := cs,
        stack := [st6, pRem4, outerEvals, rx1,
                  encodeScriptNum clZc1.c2, encodeScriptNum clZc1.c1, encodeScriptNum clZc1.c0,
                  g0, rt0, shared, pub96],
        altStack := encodeEF3_24 etaZc :: zcR6 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_60, ip := 228, codeSep := cs,
        stack := [st6, pRem4, outerEvals, rx1, g0, rt0, shared, pub96],
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let p0 : ByteArray × ByteArray := (zcR6.extract 0 24, rx1.extract 0 24)
  let ps : List (ByteArray × ByteArray) :=
    [(zcR6.extract 24 48, rx1.extract 24 48), (zcR6.extract 48 72, rx1.extract 48 72),
     (zcR6.extract 72 96, rx1.extract 72 96), (zcR6.extract 96 120, rx1.extract 96 120),
     (zcR6.extract 120 144, rx1.extract 120 144)]
  let eqVal := eqFoldSpec (EF3.eqFactor (decodeEF3_24 p0.1) (decodeEF3_24 p0.2)) ps
  let airV := decodeEF3_24 (aux48.extract 0 24)
  let prod := EF3.mul eqVal airV
  have heqC : eqVal.canonical := by dsimp only [eqVal, eqFoldSpec]; exact mrh_ef3_mul_canon _ _
  have hprodC : prod.canonical := mrh_ef3_mul_canon eqVal airV
  have hauxSz : aux48.size = 48 := by rw [← hin1Aux, ba_size_extract inp1.unlockingBytecode 8838 8886 (by decide)]; omega
  have haux0Sz : (aux48.extract 0 24).size = 24 := by rw [ba_size_extract aux48 0 24 (by decide), hauxSz]; decide
  have hzcCat : concatBytes (p0.1 :: ps.map Prod.fst) = zcR6 := by
    have h := mrh_concatBytes_chunks24 zcR6 0 6 (by rw [hzcSz]; decide)
    rw [show zcR6.extract 0 (0 + 24 * 6) = zcR6 by rw [show 0 + 24 * 6 = zcR6.size by omega]; exact mrh_ba_extract_full zcR6] at h
    simpa only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
                List.nil_append, List.cons_append, p0, ps, Nat.zero_add] using h
  have hrxCat : concatBytes (p0.2 :: ps.map Prod.snd) = rx1.extract 0 144 := by
    have h := mrh_concatBytes_chunks24 rx1 0 6 (by rw [hrxSz]; decide)
    simpa only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
                List.nil_append, List.cons_append, p0, ps, Nat.zero_add] using h
  have hzcChunkSz : ∀ i < 6, (zcR6.extract (24 * i) (24 * (i + 1))).size = 24 := fun i hi => by
    rw [ba_size_extract zcR6 (24 * i) (24 * (i + 1)) (by omega), hzcSz]; omega
  have hrxChunkSz : ∀ i < 6, (rx1.extract (24 * i) (24 * (i + 1))).size = 24 := fun i hi => by
    rw [ba_size_extract rx1 (24 * i) (24 * (i + 1)) (by omega), hrxSz]; omega
  have hpsOk : ∀ p ∈ ps, p.1.size = 24 ∧ p.2.size = 24 ∧ (decodeEF3_24 p.1).canonical ∧ (decodeEF3_24 p.2).canonical := by
    intro p hp; simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hzcChunkSz 1 (by decide), hrxChunkSz 1 (by decide), hzcCan 1 (by decide), hrxCan 1 (by decide)⟩
    · exact ⟨hzcChunkSz 2 (by decide), hrxChunkSz 2 (by decide), hzcCan 2 (by decide), hrxCan 2 (by decide)⟩
    · exact ⟨hzcChunkSz 3 (by decide), hrxChunkSz 3 (by decide), hzcCan 3 (by decide), hrxCan 3 (by decide)⟩
    · exact ⟨hzcChunkSz 4 (by decide), hrxChunkSz 4 (by decide), hzcCan 4 (by decide), hrxCan 4 (by decide)⟩
    · exact ⟨hzcChunkSz 5 (by decide), hrxChunkSz 5 (by decide), hzcCan 5 (by decide), hrxCan 5 (by decide)⟩
  have hlk39 := mv2FnLookup_of_hasTable htbl mv2FnLookup_39
  have hlk52 := mv2FnLookup_of_hasTable htbl mv2FnLookup_52
  have hlk7 := mrh_lk_small htbl 7 0x07 mv2FnBody_7 mrh_enc_7 mv2FnLookup_7
  have hlk1 := mrh_lk_small htbl 1 0x01 mv2FnBody_1 mrh_enc_1 mv2FnLookup_1
  have hlk49 := mv2FnLookup_of_hasTable htbl mv2FnLookup_49
  have hf2 := fitsNum_small 2 (by decide); have hf3 := fitsNum_small 3 (by decide)
  have hf5 := fitsNum_small 5 (by decide); have hf8 := fitsNum_small 8 (by decide)
  have hf144 := fitsNum_small 144 (by decide); have hf1032 := fitsNum_small 1032 (by decide)
  have houter0 : outerEvals = outerEvals.extract (24 * (44 - 44)) 1056 := by
    rw [Nat.sub_self, Nat.mul_zero, ← houterSz, mrh_ba_extract_full]
  have hout43Can : (decodeEF3_24 (outerEvals.extract 1032 (1032 + 24))).canonical := houterCan 43 (by decide)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (34 * 44 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (163 + 212 * 5) + (1 + (1 + 15 + (1 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + (1 + (1 + (1 + 145 + 0)))))))))))))))))))))))))))))) (by decide)
  apply rt_smallInt 2 hact (ip60 189 (by decide)) (mv2Fn60_op_c3 39 (by decide))
  apply rt_pick hcfg hact (ip60 190 (by decide)) (mv2Fn60_op_c3 40 (by decide)) hf2 rfl
  apply mrh_rt_begin hact (ip60 191 (by decide)) (mv2Fn60_op_c3 41 (by decide))
  have houterLoop := mv2_fn60_outer44_loop tx idx cfg fn hcfg htbl cs ctrl hact outerEvals houterSz houterCan
    [st6, pRem4, outerEvals, rx1, encodeScriptNum clZc1.c2, encodeScriptNum clZc1.c1, encodeScriptNum clZc1.c0, g0, rt0, shared, pub96]
    (encodeEF3_24 etaZc :: zcR6 :: alt) 44 (Nat.le_refl _) (by decide)
  dsimp only at houterLoop; rw [← houter0] at houterLoop
  refine runsTo_trans houterLoop ?_
  apply rt_drop hact (ip60 202 (by decide)) (mv2Fn60_op_c4 2 (by decide))
  apply rt_fromAlt hact (ip60 203 (by decide)) (mv2Fn60_op_c4 3 (by decide))
  apply rt_fromAlt hact (ip60 204 (by decide)) (mv2Fn60_op_c4 4 (by decide))
  apply rt_smallInt 5 hact (ip60 205 (by decide)) (mv2Fn60_op_c4 5 (by decide))
  apply rt_pick hcfg hact (ip60 206 (by decide)) (mv2Fn60_op_c4 6 (by decide)) hf5 rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x90, 0x00]) hcfg hact (ip60 207 (by decide)) (mv2Fn60_op_c4 7 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_144]
  apply rt_split hcfg hact (ip60 208 (by decide)) (mv2Fn60_op_c4 8 (by decide)) hf144 (by omega)
  apply rt_drop hact (ip60 209 (by decide)) (mv2Fn60_op_c4 9 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x27]) hcfg hact (ip60 210 (by decide)) (mv2Fn60_op_c4 10 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn39_EQ_FOLD_LOOP hact (ip60 211 (by decide)) (mv2Fn60_op_c4 11 (by decide)) hlk39 decode_mv2FnBody_39
    ⟨hcfg, htbl, rfl, rfl, p0, ps,
     [encodeEF3_24 etaZc, st6, pRem4, outerEvals, rx1, encodeScriptNum clZc1.c2, encodeScriptNum clZc1.c1, encodeScriptNum clZc1.c0, g0, rt0, shared, pub96],
     List.cons_ne_nil _ _, by simp [ps], hzcChunkSz 0 (by decide), hrxChunkSz 0 (by decide), hzcCan 0 (by decide), hrxCan 0 (by decide),
     hpsOk, rfl, by rw [hzcCat, hrxCat], rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x34]) hcfg hact (ip60 212 (by decide)) (mv2Fn60_op_c4 12 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn52_READ_IN1_AUX48 hact (ip60 213 (by decide)) (mv2Fn60_op_c4 13 (by decide)) hlk52 decode_mv2FnBody_52
    ⟨hcfg, rfl, rfl, rfl, inp1, aux48, hin1, hin1Le, hin1Ge, hin1Tag, hin1Aux, rfl⟩
  apply rt_drop hact (ip60 214 (by decide)) (mv2Fn60_op_c4 14 (by decide))
  apply rt_smallInt 7 hact (ip60 215 (by decide)) (mv2Fn60_op_c4 15 (by decide))
  apply rt_invoke cert_mv2_fn7_UNP_EF hact (ip60 216 (by decide)) (mv2Fn60_op_c4 16 (by decide)) hlk7 decode_mv2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, aux48.extract 0 24, _, haux0Sz, hairC, rfl, rfl⟩
  apply rt_smallInt 1 hact (ip60 217 (by decide)) (mv2Fn60_op_c4 17 (by decide))
  apply rt_invoke cert_mv2_fn1_MULE hact (ip60 218 (by decide)) (mv2Fn60_op_c4 18 (by decide)) hlk1 decode_mv2FnBody_1
    ⟨hcfg, htbl, rfl, rfl, rfl, eqVal, airV, _, heqC, hairC, rfl, rfl⟩
  apply rt_smallInt 3 hact (ip60 219 (by decide)) (mv2Fn60_op_c4 19 (by decide))
  apply rt_roll hcfg hact (ip60 220 (by decide)) (mv2Fn60_op_c4 20 (by decide)) hf3 rfl
  apply rt_smallInt 7 hact (ip60 221 (by decide)) (mv2Fn60_op_c4 21 (by decide))
  apply rt_invoke cert_mv2_fn7_UNP_EF hact (ip60 222 (by decide)) (mv2Fn60_op_c4 22 (by decide)) hlk7 decode_mv2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, encodeEF3_24 etaZc, _, mrh_encodeEF3_24_size etaZc,
     by rw [mrh_decodeEF3_24_encode etaZc hetaC]; exact hetaC, rfl,
     by rw [mrh_decodeEF3_24_encode etaZc hetaC]⟩
  apply rt_smallInt 8 hact (ip60 223 (by decide)) (mv2Fn60_op_c4 23 (by decide))
  apply rt_pick hcfg hact (ip60 224 (by decide)) (mv2Fn60_op_c4 24 (by decide)) hf8 rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x04]) hcfg hact (ip60 225 (by decide)) (mv2Fn60_op_c4 25 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_1032]
  apply rt_push (.direct 1) (ByteArray.mk #[0x31]) hcfg hact (ip60 226 (by decide)) (mv2Fn60_op_c4 26 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn49_SPLIT_UNP_MUL_ADD_EQ hact (ip60 227 (by decide)) (mv2Fn60_op_c4 27 (by decide)) hlk49 decode_mv2FnBody_49
    ⟨hcfg, htbl, rfl, rfl, rfl, outerEvals, st6, pRem4, outerEvals, rx1, 1032, etaZc, prod, clZc1, [g0, rt0, shared, pub96],
     hf1032, houterSz, hout43Can, hetaC, hprodC, hcl1C, hbind, rfl, rfl⟩
  exact runsTo_refl _

private theorem mv2_fn60_phase6 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (st6 gSh shEvals pRem7 outerEvals rx1 g0 rt0 shared pub96 : ByteArray) (alt : List ByteArray)
    (kBetaSh kEtaSh : Nat) (wsShift : List ScDeg2RoundWitness)
    (hst6Sz : st6.size = 32) (hgShSz : gSh.size = 24) (hgShCan : (decodeEF3_24 gSh).canonical)
    (hshSz : shEvals.size = 48) (houterSz : outerEvals.size = 1056)
    (hp4Le : (gSh ++ (scDeg2Stream 0 wsShift ++ (shEvals ++ pRem7))).size ≤ 10000)
    (houterCan : ∀ i < 44, (decodeEF3_24 (outerEvals.extract (24 * i) (24 * (i + 1)))).canonical)
    (hwsLen : wsShift.length = 7)
    (haccBeta : SqzAcceptsAt kBetaSh (obsSpec st6 gSh))
    (haccEta : SqzAcceptsAt kEtaSh (sqzEfIter kBetaSh (obsSpec st6 gSh)).1)
    (hokShift :
      let r7 := sqzEfIter kBetaSh (obsSpec st6 gSh)
      let r8 := sqzEfIter kEtaSh r7.1
      let nextEvals := ((List.range 11).map (fun i =>
        decodeEF3_24 (outerEvals.extract (768 + 24 * i) (768 + 24 * (i + 1))))).reverse
      let clSh0 := EF3.add (EF3.horner r7.2 nextEvals) (EF3.mul r8.2 (decodeEF3_24 gSh))
      (scDeg2Run 0 wsShift r8.1 clSh0 ByteArray.empty).1) :
    let r7 := sqzEfIter kBetaSh (obsSpec st6 gSh)
    let r8 := sqzEfIter kEtaSh r7.1
    let nextEvals := ((List.range 11).map (fun i =>
      decodeEF3_24 (outerEvals.extract (768 + 24 * i) (768 + 24 * (i + 1))))).reverse
    let clSh0 := EF3.add (EF3.horner r7.2 nextEvals) (EF3.mul r8.2 (decodeEF3_24 gSh))
    let r9 := scDeg2Run 0 wsShift r8.1 clSh0 ByteArray.empty
    let st10 := obsSpec r9.2.1.1 shEvals
    RunsTo (1109 + 39 * (kBetaSh + 1) + 39 * (kEtaSh + 1) + r9.2.2)
      { ops := mv2FnOps_60, ip := 228, codeSep := cs,
        stack := [st6, (gSh ++ (scDeg2Stream 0 wsShift ++ (shEvals ++ pRem7))), outerEvals, rx1, g0, rt0, shared, pub96],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_60, ip := 261, codeSep := cs,
        stack := [st10, pRem7, shEvals, r9.2.1.2.2,
                  encodeScriptNum r9.2.1.2.1.c2, encodeScriptNum r9.2.1.2.1.c1, encodeScriptNum r9.2.1.2.1.c0,
                  gSh, outerEvals, rx1, g0, rt0, shared, pub96],
        altStack := encodeEF3_24 r8.2 :: encodeEF3_24 r7.2 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let st6' := obsSpec st6 gSh
  let st7 := (sqzEfIter kBetaSh st6').1
  let betaSh := (sqzEfIter kBetaSh st6').2
  let st8 := (sqzEfIter kEtaSh st7).1
  let etaSh := (sqzEfIter kEtaSh st7).2
  let gShVal := decodeEF3_24 gSh
  let chunks11 : List ByteArray := (List.range 11).map (fun i => outerEvals.extract (768 + 24 * i) (768 + 24 * (i + 1)))
  let nextEvalsRev : List EF3 := (chunks11.map decodeEF3_24).reverse
  have hnextEq : nextEvalsRev = ((List.range 11).map (fun i => decodeEF3_24 (outerEvals.extract (768 + 24 * i) (768 + 24 * (i + 1))))).reverse := by
    simp only [nextEvalsRev, chunks11, List.map_map]; rfl
  have hchunks11Len : chunks11.length = 11 := by simp [chunks11]
  have hchunks11Ne : chunks11 ≠ [] := by intro h; rw [h] at hchunks11Len; simp at hchunks11Len
  have hchunks11Sz : ∀ c ∈ chunks11, c.size = 24 := by
    intro c hc; rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; rw [ba_size_extract outerEvals (768 + 24 * i) (768 + 24 * (i + 1)) (by omega), houterSz]; omega
  have hchunks11Cat : concatBytes chunks11 = outerEvals.extract 768 1032 := mrh_concatBytes_chunks24 outerEvals 768 11 (by rw [houterSz]; decide)
  have hnextCan : ∀ e ∈ nextEvalsRev, e.canonical := by
    intro e he; rw [List.mem_reverse] at he
    rcases List.mem_map.mp he with ⟨c, hc, rfl⟩
    rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    have hidx : outerEvals.extract (768 + 24 * i) (768 + 24 * (i + 1)) = outerEvals.extract (24 * (32 + i)) (24 * (32 + i + 1)) := by
      congr 1 <;> omega
    rw [hidx]; exact houterCan (32 + i) (by omega)
  have hnextLen : nextEvalsRev.length = 11 := by simp [nextEvalsRev, chunks11]
  obtain ⟨e0, es, hesEq⟩ := mrh_list_eq_cons_of_nonempty (show 0 < nextEvalsRev.length by rw [hnextLen]; decide)
  have hesLen : es.length = 10 := by have := congrArg List.length hesEq; rw [hnextLen, List.length_cons] at this; omega
  have hesNe : es ≠ [] := by intro h; rw [h] at hesLen; simp at hesLen
  have he0Can : e0.canonical := hnextCan e0 (by rw [hesEq]; exact List.Mem.head _)
  have hesCan : ∀ e ∈ es, e.canonical := fun e he => hnextCan e (by rw [hesEq]; exact List.Mem.tail _ he)
  have hbetaC : betaSh.canonical := sqzEfIter_canonical kBetaSh st6' haccBeta
  have hetaC : etaSh.canonical := sqzEfIter_canonical kEtaSh st7 haccEta
  have hst7Sz : st7.size = 32 := mrh_sqzEfIter_st_size kBetaSh st6'
  have hst8Sz : st8.size = 32 := mrh_sqzEfIter_st_size kEtaSh st7
  have ⟨hHV, hHU⟩ := mrh_horner_pack17_canon betaSh hbetaC e0 es he0Can hesCan (by omega)
  have hHU' : unpack17EF3 (hornerPack17 betaSh (pack17 e0) (es.map pack17)) = EF3.horner betaSh nextEvalsRev := by rw [hHU, ← hesEq]
  have hpkMap : chunks11.reverse.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) =
      encodeScriptNum (pack17 e0) :: (es.map pack17).map encodeScriptNum := by
    have h1 : chunks11.reverse.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) =
        nextEvalsRev.map (fun e => encodeScriptNum (pack17 e)) := by
      dsimp only [nextEvalsRev]; rw [← List.map_reverse, List.map_map]; rfl
    rw [h1, hesEq, List.map_cons, List.map_map]; rfl
  let hornerNext := EF3.horner betaSh nextEvalsRev
  let clSh0 := EF3.add hornerNext (EF3.mul etaSh gShVal)
  have hhornerC : hornerNext.canonical := mrh_ef3_horner_canon betaSh nextEvalsRev
  have hclSh0C : clSh0.canonical := mrh_ef3_add_canon hornerNext (EF3.mul etaSh gShVal)
  let st9 := (scDeg2Run 0 wsShift st8 clSh0 ByteArray.empty).2.1.1
  let clSh1 := (scDeg2Run 0 wsShift st8 clSh0 ByteArray.empty).2.1.2.1
  let ry1 := (scDeg2Run 0 wsShift st8 clSh0 ByteArray.empty).2.1.2.2
  let cShift := (scDeg2Run 0 wsShift st8 clSh0 ByteArray.empty).2.2
  have hwsNe : wsShift ≠ [] := by intro h; rw [h] at hwsLen; simp at hwsLen
  have hShProps := mrh_scDeg2Run_props 0 wsShift st8 clSh0 ByteArray.empty (by rw [← hnextEq] at hokShift; exact hokShift)
    (fun _ hi => by simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity] at hi; omega)
    (by simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity])
  have hst9Sz : st9.size = 32 := (hShProps.1 hwsNe).1
  have hrem768Sz : (outerEvals.extract 768 outerEvals.size).size = 288 := by
    rw [ba_size_extract outerEvals 768 outerEvals.size (by omega), houterSz]; decide
  have hex264 : (outerEvals.extract 768 outerEvals.size).extract 0 264 = outerEvals.extract 768 1032 :=
    ba_extract_extract outerEvals 768 outerEvals.size 0 264 (by omega) (by omega)
  have hlk46 := mv2FnLookup_of_hasTable htbl mv2FnLookup_46
  have hlk19 := mv2FnLookup_of_hasTable htbl mv2FnLookup_19
  have hlk3 := mrh_lk_small htbl 3 0x03 mv2FnBody_3 mrh_enc_3 mv2FnLookup_3
  have hlk63 := mv2FnLookup_of_hasTable htbl mv2FnLookup_63
  have hlk51 := mv2FnLookup_of_hasTable htbl mv2FnLookup_51
  have hlk7 := mrh_lk_small htbl 7 0x07 mv2FnBody_7 mrh_enc_7 mv2FnLookup_7
  have hlk1 := mrh_lk_small htbl 1 0x01 mv2FnBody_1 mrh_enc_1 mv2FnLookup_1
  have hlk2 := mrh_lk_small htbl 2 0x02 mv2FnBody_2 mrh_enc_2 mv2FnLookup_2
  have hlk45 := mv2FnLookup_of_hasTable htbl mv2FnLookup_45
  have hlk30 := mv2FnLookup_of_hasTable htbl mv2FnLookup_30
  have hf0 := fitsNum_small 0 (by decide); have hf3 := fitsNum_small 3 (by decide)
  have hf48 := fitsNum_small 48 (by decide); have hf264 := fitsNum_small 264 (by decide)
  have hf768 := fitsNum_small 768 (by decide)
  rw [← hnextEq]
  apply rt_cast_cost (c1 := 1 + (1 + (40 + 39 * (kBetaSh + 1)) + (1 + (1 + (1 + 39 * (kEtaSh + 1)) + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + 24 * 11) + (1 + (1 + (1 + (156 + 47 * 10) + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (24 + cShift) + (1 + (1 + (1 + 13 + 0))))))))))))))))))))))))))))))))) (by change _ = 1109 + 39 * (kBetaSh + 1) + 39 * (kEtaSh + 1) + cShift; omega)
  apply rt_push (.direct 1) (ByteArray.mk #[0x2e]) hcfg hact (ip60 228 (by decide)) (mv2Fn60_op_c4 28 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn46_SWAP_SPLIT24_OBS_SQZ hact (ip60 229 (by decide)) (mv2Fn60_op_c4 29 (by decide)) hlk46 decode_mv2FnBody_46
    ⟨hcfg, htbl, rfl, st6, gSh, scDeg2Stream 0 wsShift ++ (shEvals ++ pRem7), kBetaSh, [outerEvals, rx1, g0, rt0, shared, pub96],
     by rw [hst6Sz]; decide, hgShSz, hp4Le, haccBeta, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (ip60 230 (by decide)) (mv2Fn60_op_c4 30 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn19_SQZ_EF hact (ip60 231 (by decide)) (mv2Fn60_op_c4 31 (by decide)) hlk19 decode_mv2FnBody_19
    ⟨hcfg, rfl, rfl, kEtaSh, st7, [scDeg2Stream 0 wsShift ++ (shEvals ++ pRem7), gSh, outerEvals, rx1, g0, rt0, shared, pub96],
     by omega, haccEta, rfl, rfl, rfl⟩
  apply rt_smallInt 3 hact (ip60 232 (by decide)) (mv2Fn60_op_c4 32 (by decide))
  apply rt_invoke cert_mv2_fn3_PK_EF hact (ip60 233 (by decide)) (mv2Fn60_op_c4 33 (by decide)) hlk3 decode_mv2FnBody_3
    ⟨hcfg, rfl, rfl, rfl, etaSh, _, hetaC, rfl, rfl⟩
  apply rt_toAlt hact (ip60 234 (by decide)) (mv2Fn60_op_c4 34 (by decide))
  apply rt_smallInt 3 hact (ip60 235 (by decide)) (mv2Fn60_op_c4 35 (by decide))
  apply rt_pick hcfg hact (ip60 236 (by decide)) (mv2Fn60_op_c4 36 (by decide)) hf3 rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x03]) hcfg hact (ip60 237 (by decide)) (mv2Fn60_op_c4 37 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_768]
  apply rt_split hcfg hact (ip60 238 (by decide)) (mv2Fn60_op_c4 38 (by decide)) hf768 (by omega)
  apply rt_nip hact (ip60 239 (by decide)) (mv2Fn60_op_c4 39 (by decide))
  apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x01]) hcfg hact (ip60 240 (by decide)) (mv2Fn60_op_c4 40 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_264]
  apply rt_split hcfg hact (ip60 241 (by decide)) (mv2Fn60_op_c4 41 (by decide)) hf264 (by rw [hrem768Sz]; decide)
  rw [hex264]
  apply rt_drop hact (ip60 242 (by decide)) (mv2Fn60_op_c4 42 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x3f]) hcfg hact (ip60 243 (by decide)) (mv2Fn60_op_c4 43 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn63_PK24_HEAD_LOOP hact (ip60 244 (by decide)) (mv2Fn60_op_c4 44 (by decide)) hlk63 decode_mv2FnBody_63
    ⟨hcfg, rfl, rfl, chunks11, [st8, scDeg2Stream 0 wsShift ++ (shEvals ++ pRem7), gSh, outerEvals, rx1, g0, rt0, shared, pub96],
     hchunks11Ne, hchunks11Sz, by rw [hchunks11Len]; decide, by rw [hchunks11Len], by rw [hchunks11Cat], rfl⟩
  rw [hpkMap]
  apply rt_smallInt 11 hact (ip60 245 (by decide)) (mv2Fn60_op_c4 45 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x33]) hcfg hact (ip60 246 (by decide)) (mv2Fn60_op_c4 46 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn51_ALT2_UNP_COLSK_ACCUM hact (ip60 247 (by decide)) (mv2Fn60_op_c4 47 (by decide)) hlk51 decode_mv2FnBody_51
    ⟨hcfg, htbl, rfl, rfl, encodeEF3_24 etaSh, encodeEF3_24 betaSh,
     st8, scDeg2Stream 0 wsShift ++ (shEvals ++ pRem7), gSh,
     pack17 e0, es.map pack17, [outerEvals, rx1, g0, rt0, shared, pub96], alt,
     mrh_encodeEF3_24_size etaSh, mrh_encodeEF3_24_size betaSh,
     by rw [mrh_decodeEF3_24_encode etaSh hetaC]; exact hetaC,
     by rw [mrh_decodeEF3_24_encode betaSh hbetaC]; exact hbetaC,
     by intro h; exact hesNe (List.map_eq_nil_iff.mp h),
     by simp [hesLen],
     by rw [mrh_decodeEF3_24_encode betaSh hbetaC]; exact hHV,
     by simp [hesLen], rfl,
     by simp [hesLen],
     by rw [mrh_decodeEF3_24_encode etaSh hetaC, mrh_decodeEF3_24_encode betaSh hbetaC, hHU']⟩
  apply rt_smallInt 7 hact (ip60 248 (by decide)) (mv2Fn60_op_c4 48 (by decide))
  apply rt_invoke cert_mv2_fn7_UNP_EF hact (ip60 249 (by decide)) (mv2Fn60_op_c4 49 (by decide)) hlk7 decode_mv2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, gSh, _, hgShSz, hgShCan, rfl, rfl⟩
  apply rt_smallInt 1 hact (ip60 250 (by decide)) (mv2Fn60_op_c5 0 (by decide))
  apply rt_invoke cert_mv2_fn1_MULE hact (ip60 251 (by decide)) (mv2Fn60_op_c5 1 (by decide)) hlk1 decode_mv2FnBody_1
    ⟨hcfg, htbl, rfl, rfl, rfl, etaSh, gShVal, _, hetaC, hgShCan, rfl, rfl⟩
  apply rt_smallInt 2 hact (ip60 252 (by decide)) (mv2Fn60_op_c5 2 (by decide))
  apply rt_invoke cert_mv2_fn2_ADDE hact (ip60 253 (by decide)) (mv2Fn60_op_c5 3 (by decide)) hlk2 decode_mv2FnBody_2
    ⟨hcfg, rfl, rfl, rfl, hornerNext, EF3.mul etaSh gShVal, _, hhornerC, mrh_ef3_mul_canon _ _, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (ip60 254 (by decide)) (mv2Fn60_op_c5 4 (by decide)) (by decide) (by decide)
  apply rt_smallInt 7 hact (ip60 255 (by decide)) (mv2Fn60_op_c5 5 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x2d]) hcfg hact (ip60 256 (by decide)) (mv2Fn60_op_c5 6 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn45_SC_DEG2_WRAP hact (ip60 257 (by decide)) (mv2Fn60_op_c5 7 (by decide)) hlk45 decode_mv2FnBody_45
    ⟨hcfg, htbl, rfl, rfl, 0, wsShift, st8, shEvals ++ pRem7, clSh0, [gSh, outerEvals, rx1, g0, rt0, shared, pub96],
     by omega, by omega, hf0, by omega, hclSh0C, by rw [← hnextEq] at hokShift; exact hokShift, rfl,
     by rw [hwsLen]; rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (ip60 258 (by decide)) (mv2Fn60_op_c5 8 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_48]
  apply rt_push (.direct 1) (ByteArray.mk #[0x1e]) hcfg hact (ip60 259 (by decide)) (mv2Fn60_op_c5 9 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn30_SPLIT_ROLL6_OBS hact (ip60 260 (by decide)) (mv2Fn60_op_c5 10 (by decide)) hlk30 decode_mv2FnBody_30
    ⟨hcfg, htbl, rfl, rfl, rfl, 48, shEvals ++ pRem7, ry1,
     encodeScriptNum clSh1.c2, encodeScriptNum clSh1.c1, encodeScriptNum clSh1.c0, st9, [gSh, outerEvals, rx1, g0, rt0, shared, pub96],
     by rw [mrh_ba_size_append, hshSz]; omega, hf48, by rw [hst9Sz]; decide, rfl,
     by rw [mrh_ba_extract_left hshSz, mrh_ba_extract_right hshSz]⟩
  exact runsTo_refl _

/-! ## Section 5: Phases 7–9 (Shift Bind, WHIR `eta`-Claim, Round 0 + Final Sumcheck + PoW) -/

private theorem mv2_fn60_phase7 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (st10 pRem7 shEvals ry1 gSh outerEvals rx1 g0 rt0 shared pub96 : ByteArray)
    (etaSh clSh1 : EF3) (alt : List ByteArray) (kGamma kEta : Nat)
    (hst10Sz : st10.size = 32) (hshSz : shEvals.size = 48)
    (hrxSz : rx1.size = 168) (hrySz : ry1.size = 168)
    (hrxCan : ∀ i < 7, (decodeEF3_24 (rx1.extract (24 * i) (24 * (i + 1)))).canonical)
    (hryCan : ∀ i < 7, (decodeEF3_24 (ry1.extract (24 * i) (24 * (i + 1)))).canonical)
    (hsh0C : (decodeEF3_24 (shEvals.extract 0 24)).canonical)
    (hsh1C : (decodeEF3_24 (shEvals.extract 24 48)).canonical)
    (hetaShC : etaSh.canonical) (hclSh1C : clSh1.canonical)
    (hbindSh : EF3.add (EF3.mul (evalMinivmShiftTSpec (decodeEF3List rx1 7) (decodeEF3List ry1 7))
                                (decodeEF3_24 (shEvals.extract 0 24)))
                       (EF3.mul etaSh (decodeEF3_24 (shEvals.extract 24 48))) = clSh1)
    (haccGamma : SqzAcceptsAt kGamma st10)
    (haccEta : SqzAcceptsAt kEta (sqzEfIter kGamma st10).1) :
    let (st11, gamma) := sqzEfIter kGamma st10
    let (st12, eta) := sqzEfIter kEta st11
    RunsTo (4968 + 39 * (kGamma + 1) + 39 * (kEta + 1))
      { ops := mv2FnOps_60, ip := 261, codeSep := cs,
        stack := [st10, pRem7, shEvals, ry1,
                  encodeScriptNum clSh1.c2, encodeScriptNum clSh1.c1, encodeScriptNum clSh1.c0,
                  gSh, outerEvals, rx1, g0, rt0, shared, pub96],
        altStack := encodeEF3_24 etaSh :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_60, ip := 294, codeSep := cs,
        stack := [st12, pRem7, shEvals, ry1, gSh, outerEvals, rx1, g0, rt0, shared, pub96],
        altStack := encodeEF3_24 eta :: encodeEF3_24 gamma :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let shiftT := evalMinivmShiftTSpec (decodeEF3List rx1 7) (decodeEF3List ry1 7)
  let sh0 := decodeEF3_24 (shEvals.extract 0 24)
  let prodSh := EF3.mul shiftT sh0
  let st11 := (sqzEfIter kGamma st10).1
  let gamma := (sqzEfIter kGamma st10).2
  let eta := (sqzEfIter kEta st11).2
  have hshiftC : shiftT.canonical := by
    unfold shiftT evalMinivmShiftTSpec; exact mrh_ef3_mul_canon _ _
  have hprodC : prodSh.canonical := mrh_ef3_mul_canon shiftT sh0
  have hsh0Sz : (shEvals.extract 0 24).size = 24 := by rw [ba_size_extract shEvals 0 24 (by decide), hshSz]; decide
  have hst11Sz : st11.size = 32 := mrh_sqzEfIter_st_size kGamma st10
  have hgammaC : gamma.canonical := sqzEfIter_canonical kGamma st10 haccGamma
  have hetaC : eta.canonical := sqzEfIter_canonical kEta st11 haccEta
  have hlk79 := mv2FnLookup_of_hasTable htbl mv2FnLookup_79
  have hlk7 := mrh_lk_small htbl 7 0x07 mv2FnBody_7 mrh_enc_7 mv2FnLookup_7
  have hlk1 := mrh_lk_small htbl 1 0x01 mv2FnBody_1 mrh_enc_1 mv2FnLookup_1
  have hlk49 := mv2FnLookup_of_hasTable htbl mv2FnLookup_49
  have hlk19 := mv2FnLookup_of_hasTable htbl mv2FnLookup_19
  have hlk3 := mrh_lk_small htbl 3 0x03 mv2FnBody_3 mrh_enc_3 mv2FnLookup_3
  have hf4 := fitsNum_small 4 (by decide); have hf5 := fitsNum_small 5 (by decide)
  have hf8 := fitsNum_small 8 (by decide); have hf9 := fitsNum_small 9 (by decide)
  have hf24 := fitsNum_small 24 (by decide)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 4654 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + 24 + (1 + (1 + (1 + (1 + (1 + 145 + (1 + (1 + (1 + 39 * (kGamma + 1)) + (1 + (1 + 20 + (1 + (1 + (1 + (1 + 39 * (kEta + 1)) + (1 + (1 + 20 + (1 + 0))))))))))))))))))))))))))))))))) (by omega)
  apply rt_smallInt 9 hact (ip60 261 (by decide)) (mv2Fn60_op_c5 11 (by decide))
  apply rt_pick hcfg hact (ip60 262 (by decide)) (mv2Fn60_op_c5 12 (by decide)) hf9 rfl
  apply rt_smallInt 4 hact (ip60 263 (by decide)) (mv2Fn60_op_c5 13 (by decide))
  apply rt_pick hcfg hact (ip60 264 (by decide)) (mv2Fn60_op_c5 14 (by decide)) hf4 rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x4f]) hcfg hact (ip60 265 (by decide)) (mv2Fn60_op_c5 15 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn79_EVAL_SHIFT_T hact (ip60 266 (by decide)) (mv2Fn60_op_c5 16 (by decide)) hlk79 decode_mv2FnBody_79
    ⟨hcfg, htbl, rfl, rfl, rfl, rx1, ry1, _, hrxSz, hrySz, hrxCan, hryCan, rfl, rfl⟩
  apply rt_smallInt 5 hact (ip60 267 (by decide)) (mv2Fn60_op_c5 17 (by decide))
  apply rt_pick hcfg hact (ip60 268 (by decide)) (mv2Fn60_op_c5 18 (by decide)) hf5 rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip60 269 (by decide)) (mv2Fn60_op_c5 19 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_24]
  apply rt_split hcfg hact (ip60 270 (by decide)) (mv2Fn60_op_c5 20 (by decide)) hf24 (by omega)
  apply rt_drop hact (ip60 271 (by decide)) (mv2Fn60_op_c5 21 (by decide))
  apply rt_smallInt 7 hact (ip60 272 (by decide)) (mv2Fn60_op_c5 22 (by decide))
  apply rt_invoke cert_mv2_fn7_UNP_EF hact (ip60 273 (by decide)) (mv2Fn60_op_c5 23 (by decide)) hlk7 decode_mv2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, shEvals.extract 0 24, _, hsh0Sz, hsh0C, rfl, rfl⟩
  apply rt_smallInt 1 hact (ip60 274 (by decide)) (mv2Fn60_op_c5 24 (by decide))
  apply rt_invoke cert_mv2_fn1_MULE hact (ip60 275 (by decide)) (mv2Fn60_op_c5 25 (by decide)) hlk1 decode_mv2FnBody_1
    ⟨hcfg, htbl, rfl, rfl, rfl, shiftT, sh0, _, hshiftC, hsh0C, rfl, rfl⟩
  apply rt_fromAlt hact (ip60 276 (by decide)) (mv2Fn60_op_c5 26 (by decide))
  apply rt_smallInt 7 hact (ip60 277 (by decide)) (mv2Fn60_op_c5 27 (by decide))
  apply rt_invoke cert_mv2_fn7_UNP_EF hact (ip60 278 (by decide)) (mv2Fn60_op_c5 28 (by decide)) hlk7 decode_mv2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, encodeEF3_24 etaSh, _, mrh_encodeEF3_24_size etaSh,
     by rw [mrh_decodeEF3_24_encode etaSh hetaShC]; exact hetaShC, rfl,
     by rw [mrh_decodeEF3_24_encode etaSh hetaShC]⟩
  apply rt_smallInt 8 hact (ip60 279 (by decide)) (mv2Fn60_op_c5 29 (by decide))
  apply rt_pick hcfg hact (ip60 280 (by decide)) (mv2Fn60_op_c5 30 (by decide)) hf8 rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip60 281 (by decide)) (mv2Fn60_op_c5 31 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_24]
  apply rt_push (.direct 1) (ByteArray.mk #[0x31]) hcfg hact (ip60 282 (by decide)) (mv2Fn60_op_c5 32 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn49_SPLIT_UNP_MUL_ADD_EQ hact (ip60 283 (by decide)) (mv2Fn60_op_c5 33 (by decide)) hlk49 decode_mv2FnBody_49
    ⟨hcfg, htbl, rfl, rfl, rfl, shEvals, st10, pRem7, shEvals, ry1, 24, etaSh, prodSh, clSh1,
     [gSh, outerEvals, rx1, g0, rt0, shared, pub96], hf24, hshSz, hsh1C, hetaShC, hprodC, hclSh1C, hbindSh, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (ip60 284 (by decide)) (mv2Fn60_op_c5 34 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn19_SQZ_EF hact (ip60 285 (by decide)) (mv2Fn60_op_c5 35 (by decide)) hlk19 decode_mv2FnBody_19
    ⟨hcfg, rfl, rfl, kGamma, st10, [pRem7, shEvals, ry1, gSh, outerEvals, rx1, g0, rt0, shared, pub96], by omega, haccGamma, rfl, rfl, rfl⟩
  apply rt_smallInt 3 hact (ip60 286 (by decide)) (mv2Fn60_op_c5 36 (by decide))
  apply rt_invoke cert_mv2_fn3_PK_EF hact (ip60 287 (by decide)) (mv2Fn60_op_c5 37 (by decide)) hlk3 decode_mv2FnBody_3
    ⟨hcfg, rfl, rfl, rfl, gamma, _, hgammaC, rfl, rfl⟩
  apply rt_toAlt hact (ip60 288 (by decide)) (mv2Fn60_op_c5 38 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (ip60 289 (by decide)) (mv2Fn60_op_c5 39 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn19_SQZ_EF hact (ip60 290 (by decide)) (mv2Fn60_op_c5 40 (by decide)) hlk19 decode_mv2FnBody_19
    ⟨hcfg, rfl, rfl, kEta, st11, [pRem7, shEvals, ry1, gSh, outerEvals, rx1, g0, rt0, shared, pub96], by omega, haccEta, rfl, rfl, rfl⟩
  apply rt_smallInt 3 hact (ip60 291 (by decide)) (mv2Fn60_op_c5 41 (by decide))
  apply rt_invoke cert_mv2_fn3_PK_EF hact (ip60 292 (by decide)) (mv2Fn60_op_c5 42 (by decide)) hlk3 decode_mv2FnBody_3
    ⟨hcfg, rfl, rfl, rfl, eta, _, hetaC, rfl, rfl⟩
  apply rt_toAlt hact (ip60 293 (by decide)) (mv2Fn60_op_c5 43 (by decide))
  exact runsTo_refl _

private theorem mv2_fn60_phase8 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (st12 pRem7 shEvals ry1 gSh outerEvals rx1 g0 rt0 shared pub96 : ByteArray)
    (gamma eta : EF3) (alt : List ByteArray)
    (hshSz : shEvals.size = 48) (hgShSz : gSh.size = 24) (hg0Sz : g0.size = 24) (houterSz : outerEvals.size = 1056)
    (houterCan : ∀ i < 44, (decodeEF3_24 (outerEvals.extract (24 * i) (24 * (i + 1)))).canonical)
    (hsh0C : (decodeEF3_24 (shEvals.extract 0 24)).canonical)
    (hsh1C : (decodeEF3_24 (shEvals.extract 24 48)).canonical)
    (hgShC : (decodeEF3_24 gSh).canonical) (hg0C : (decodeEF3_24 g0).canonical)
    (hgammaC : gamma.canonical) (hetaC : eta.canonical) :
    let traceEvals := ((List.range 32).map (fun i =>
      decodeEF3_24 (outerEvals.extract (24 * i) (24 * (i + 1))))).reverse
    let hornerTr := EF3.horner gamma traceEvals
    let sh0 := decodeEF3_24 (shEvals.extract 0 24)
    let sh1 := decodeEF3_24 (shEvals.extract 24 48)
    let outer43 := decodeEF3_24 (outerEvals.extract 1032 1056)
    let clW0 := roleHeadWhirClaim hornerTr sh0 (decodeEF3_24 g0) outer43 (decodeEF3_24 gSh) sh1 eta
    RunsTo 2912
      { ops := mv2FnOps_60, ip := 294, codeSep := cs,
        stack := [st12, pRem7, shEvals, ry1, gSh, outerEvals, rx1, g0, rt0, shared, pub96],
        altStack := encodeEF3_24 eta :: encodeEF3_24 gamma :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_60, ip := 357, codeSep := cs,
        stack := [encodeScriptNum clW0.c2, encodeScriptNum clW0.c1, encodeScriptNum clW0.c0,
                  st12, pRem7, ry1, rx1, rt0, shared, pub96],
        altStack := encodeEF3_24 eta :: encodeEF3_24 gamma :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let chunks32 : List ByteArray := (List.range 32).map (fun i => outerEvals.extract (24 * i) (24 * (i + 1)))
  let traceEvalsRev : List EF3 := (chunks32.map decodeEF3_24).reverse
  have htrEq : traceEvalsRev = ((List.range 32).map (fun i => decodeEF3_24 (outerEvals.extract (24 * i) (24 * (i + 1))))).reverse := by
    simp only [traceEvalsRev, chunks32, List.map_map]; rfl
  have hchunks32Len : chunks32.length = 32 := by simp [chunks32]
  have hchunks32Ne : chunks32 ≠ [] := by intro h; rw [h] at hchunks32Len; simp at hchunks32Len
  have hchunks32Sz : ∀ c ∈ chunks32, c.size = 24 := by
    intro c hc; rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; rw [ba_size_extract outerEvals (24 * i) (24 * (i + 1)) (by omega), houterSz]; omega
  have hchunks32Cat : concatBytes chunks32 = outerEvals.extract 0 768 := by
    have h := mrh_concatBytes_chunks24 outerEvals 0 32 (by rw [houterSz]; decide)
    simpa only [Nat.zero_add] using h
  have htrCan : ∀ e ∈ traceEvalsRev, e.canonical := by
    intro e he; rw [List.mem_reverse] at he
    rcases List.mem_map.mp he with ⟨c, hc, rfl⟩
    rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; exact houterCan i (by omega)
  have htrLen : traceEvalsRev.length = 32 := by simp [traceEvalsRev, chunks32]
  obtain ⟨e0, es, hesEq⟩ := mrh_list_eq_cons_of_nonempty (show 0 < traceEvalsRev.length by rw [htrLen]; decide)
  have hesLen : es.length = 31 := by have := congrArg List.length hesEq; rw [htrLen, List.length_cons] at this; omega
  have hesNe : es ≠ [] := by intro h; rw [h] at hesLen; simp at hesLen
  have he0Can : e0.canonical := htrCan e0 (by rw [hesEq]; exact List.Mem.head _)
  have hesCan : ∀ e ∈ es, e.canonical := fun e he => htrCan e (by rw [hesEq]; exact List.Mem.tail _ he)
  have ⟨hHV, hHU⟩ := mrh_horner_pack17_canon gamma hgammaC e0 es he0Can hesCan (by omega)
  have hHU' : unpack17EF3 (hornerPack17 gamma (pack17 e0) (es.map pack17)) = EF3.horner gamma traceEvalsRev := by rw [hHU, ← hesEq]
  have hpkMap : chunks32.reverse.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) =
      encodeScriptNum (pack17 e0) :: (es.map pack17).map encodeScriptNum := by
    have h1 : chunks32.reverse.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) =
        traceEvalsRev.map (fun e => encodeScriptNum (pack17 e)) := by
      dsimp only [traceEvalsRev]; rw [← List.map_reverse, List.map_map]; rfl
    rw [h1, hesEq, List.map_cons, List.map_map]; rfl
  let hornerTr := EF3.horner gamma traceEvalsRev
  let sh0 := decodeEF3_24 (shEvals.extract 0 24)
  let sh1 := decodeEF3_24 (shEvals.extract 24 48)
  let gShVal := decodeEF3_24 gSh
  let g0Val := decodeEF3_24 g0
  let outer43 := decodeEF3_24 (outerEvals.extract 1032 1056)
  have hsh0Sz : (shEvals.extract 0 24).size = 24 := by rw [ba_size_extract shEvals 0 24 (by decide), hshSz]; decide
  have hsh1Sz : (shEvals.extract 24 shEvals.size).size = 24 := by rw [ba_size_extract shEvals 24 shEvals.size (by omega), hshSz]; decide
  have hout43Sz : (outerEvals.extract 1032 outerEvals.size).size = 24 := by rw [ba_size_extract outerEvals 1032 outerEvals.size (by omega), houterSz]; decide
  have hout43C : outer43.canonical := houterCan 43 (by decide)
  have hhornerC : hornerTr.canonical := mrh_ef3_horner_canon gamma traceEvalsRev
  have hlk63 := mv2FnLookup_of_hasTable htbl mv2FnLookup_63
  have hlk51 := mv2FnLookup_of_hasTable htbl mv2FnLookup_51
  have hlk7 := mrh_lk_small htbl 7 0x07 mv2FnBody_7 mrh_enc_7 mv2FnLookup_7
  have hlk1 := mrh_lk_small htbl 1 0x01 mv2FnBody_1 mrh_enc_1 mv2FnLookup_1
  have hlk2 := mrh_lk_small htbl 2 0x02 mv2FnBody_2 mrh_enc_2 mv2FnLookup_2
  have hlk31 := mv2FnLookup_of_hasTable htbl mv2FnLookup_31
  have hf5 := fitsNum_small 5 (by decide); have hf6 := fitsNum_small 6 (by decide)
  have hf7 := fitsNum_small 7 (by decide); have hf11 := fitsNum_small 11 (by decide)
  have hf13 := fitsNum_small 13 (by decide); have hf14 := fitsNum_small 14 (by decide)
  have hf16 := fitsNum_small 16 (by decide); have hf24 := fitsNum_small 24 (by decide)
  have hf32 := fitsNum_small 32 (by decide); have hf768 := fitsNum_small 768 (by decide)
  have hf1032 := fitsNum_small 1032 (by decide)
  rw [← htrEq]
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + 24 * 32) + (1 + (1 + (1 + (156 + 47 * 31) + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + 98 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 98 + (1 + (1 + (1 + (1 + 98 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 16 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  apply rt_smallInt 5 hact (ip60 294 (by decide)) (mv2Fn60_op_c5 44 (by decide))
  apply rt_pick hcfg hact (ip60 295 (by decide)) (mv2Fn60_op_c5 45 (by decide)) hf5 rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x03]) hcfg hact (ip60 296 (by decide)) (mv2Fn60_op_c5 46 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_768]
  apply rt_split hcfg hact (ip60 297 (by decide)) (mv2Fn60_op_c5 47 (by decide)) hf768 (by omega)
  apply rt_drop hact (ip60 298 (by decide)) (mv2Fn60_op_c5 48 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x3f]) hcfg hact (ip60 299 (by decide)) (mv2Fn60_op_c5 49 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn63_PK24_HEAD_LOOP hact (ip60 300 (by decide)) (mv2Fn60_op_c6 0 (by decide)) hlk63 decode_mv2FnBody_63
    ⟨hcfg, rfl, rfl, chunks32, [st12, pRem7, shEvals, ry1, gSh, outerEvals, rx1, g0, rt0, shared, pub96],
     hchunks32Ne, hchunks32Sz, by rw [hchunks32Len]; decide, by rw [hchunks32Len], by rw [hchunks32Cat], rfl⟩
  rw [hpkMap]
  apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip60 301 (by decide)) (mv2Fn60_op_c6 1 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_32]
  apply rt_push (.direct 1) (ByteArray.mk #[0x33]) hcfg hact (ip60 302 (by decide)) (mv2Fn60_op_c6 2 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn51_ALT2_UNP_COLSK_ACCUM hact (ip60 303 (by decide)) (mv2Fn60_op_c6 3 (by decide)) hlk51 decode_mv2FnBody_51
    ⟨hcfg, htbl, rfl, rfl, encodeEF3_24 eta, encodeEF3_24 gamma,
     st12, pRem7, shEvals, pack17 e0, es.map pack17,
     [ry1, gSh, outerEvals, rx1, g0, rt0, shared, pub96], alt,
     mrh_encodeEF3_24_size eta, mrh_encodeEF3_24_size gamma,
     by rw [mrh_decodeEF3_24_encode eta hetaC]; exact hetaC,
     by rw [mrh_decodeEF3_24_encode gamma hgammaC]; exact hgammaC,
     by intro h; exact hesNe (List.map_eq_nil_iff.mp h),
     by simp [hesLen],
     by rw [mrh_decodeEF3_24_encode gamma hgammaC]; exact hHV,
     by simp [hesLen], rfl,
     by simp [hesLen],
     by rw [mrh_decodeEF3_24_encode eta hetaC, mrh_decodeEF3_24_encode gamma hgammaC, hHU']⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip60 304 (by decide)) (mv2Fn60_op_c6 4 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_24]
  apply rt_split hcfg hact (ip60 305 (by decide)) (mv2Fn60_op_c6 5 (by decide)) hf24 (by omega)
  apply rt_nip hact (ip60 306 (by decide)) (mv2Fn60_op_c6 6 (by decide))
  apply rt_smallInt 7 hact (ip60 307 (by decide)) (mv2Fn60_op_c6 7 (by decide))
  apply rt_invoke cert_mv2_fn7_UNP_EF hact (ip60 308 (by decide)) (mv2Fn60_op_c6 8 (by decide)) hlk7 decode_mv2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, shEvals.extract 24 shEvals.size, _, hsh1Sz, by rw [hshSz]; exact hsh1C, rfl, by rw [hshSz]⟩
  apply rt_smallInt 5 hact (ip60 309 (by decide)) (mv2Fn60_op_c6 9 (by decide))
  apply rt_pick hcfg hact (ip60 310 (by decide)) (mv2Fn60_op_c6 10 (by decide)) hf5 rfl
  apply rt_smallInt 5 hact (ip60 311 (by decide)) (mv2Fn60_op_c6 11 (by decide))
  apply rt_pick hcfg hact (ip60 312 (by decide)) (mv2Fn60_op_c6 12 (by decide)) hf5 rfl
  apply rt_smallInt 5 hact (ip60 313 (by decide)) (mv2Fn60_op_c6 13 (by decide))
  apply rt_pick hcfg hact (ip60 314 (by decide)) (mv2Fn60_op_c6 14 (by decide)) hf5 rfl
  apply rt_smallInt 1 hact (ip60 315 (by decide)) (mv2Fn60_op_c6 15 (by decide))
  apply rt_invoke cert_mv2_fn1_MULE hact (ip60 316 (by decide)) (mv2Fn60_op_c6 16 (by decide)) hlk1 decode_mv2FnBody_1
    ⟨hcfg, htbl, rfl, rfl, rfl, sh1, eta, _, hsh1C, hetaC, rfl, rfl⟩
  apply rt_smallInt 13 hact (ip60 317 (by decide)) (mv2Fn60_op_c6 17 (by decide))
  apply rt_pick hcfg hact (ip60 318 (by decide)) (mv2Fn60_op_c6 18 (by decide)) hf13 rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (ip60 319 (by decide)) (mv2Fn60_op_c6 19 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn31_UNP_ADD_DUP3_MUL hact (ip60 320 (by decide)) (mv2Fn60_op_c6 20 (by decide)) hlk31 decode_mv2FnBody_31
    ⟨hcfg, htbl, rfl, rfl, rfl, gSh, EF3.mul sh1 eta, eta, _, hgShSz, hgShC, mrh_ef3_mul_canon _ _, hetaC, rfl, rfl⟩
  apply rt_smallInt 14 hact (ip60 321 (by decide)) (mv2Fn60_op_c6 21 (by decide))
  apply rt_pick hcfg hact (ip60 322 (by decide)) (mv2Fn60_op_c6 22 (by decide)) hf14 rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x04]) hcfg hact (ip60 323 (by decide)) (mv2Fn60_op_c6 23 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_1032]
  apply rt_split hcfg hact (ip60 324 (by decide)) (mv2Fn60_op_c6 24 (by decide)) hf1032 (by omega)
  apply rt_nip hact (ip60 325 (by decide)) (mv2Fn60_op_c6 25 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (ip60 326 (by decide)) (mv2Fn60_op_c6 26 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn31_UNP_ADD_DUP3_MUL hact (ip60 327 (by decide)) (mv2Fn60_op_c6 27 (by decide)) hlk31 decode_mv2FnBody_31
    ⟨hcfg, htbl, rfl, rfl, rfl, outerEvals.extract 1032 outerEvals.size, EF3.mul (EF3.add (EF3.mul sh1 eta) gShVal) eta, eta, _,
     hout43Sz, by rw [houterSz]; exact hout43C, mrh_ef3_mul_canon _ _, hetaC, rfl, by rw [houterSz]⟩
  apply rt_smallInt 16 hact (ip60 328 (by decide)) (mv2Fn60_op_c6 28 (by decide))
  apply rt_pick hcfg hact (ip60 329 (by decide)) (mv2Fn60_op_c6 29 (by decide)) hf16 rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (ip60 330 (by decide)) (mv2Fn60_op_c6 30 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn31_UNP_ADD_DUP3_MUL hact (ip60 331 (by decide)) (mv2Fn60_op_c6 31 (by decide)) hlk31 decode_mv2FnBody_31
    ⟨hcfg, htbl, rfl, rfl, rfl, g0, EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul sh1 eta) gShVal) eta) outer43) eta, eta, _,
     hg0Sz, hg0C, mrh_ef3_mul_canon _ _, hetaC, rfl, rfl⟩
  apply rt_smallInt 11 hact (ip60 332 (by decide)) (mv2Fn60_op_c6 32 (by decide))
  apply rt_pick hcfg hact (ip60 333 (by decide)) (mv2Fn60_op_c6 33 (by decide)) hf11 rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip60 334 (by decide)) (mv2Fn60_op_c6 34 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_24]
  apply rt_split hcfg hact (ip60 335 (by decide)) (mv2Fn60_op_c6 35 (by decide)) hf24 (by omega)
  apply rt_drop hact (ip60 336 (by decide)) (mv2Fn60_op_c6 36 (by decide))
  apply rt_smallInt 7 hact (ip60 337 (by decide)) (mv2Fn60_op_c6 37 (by decide))
  apply rt_invoke cert_mv2_fn7_UNP_EF hact (ip60 338 (by decide)) (mv2Fn60_op_c6 38 (by decide)) hlk7 decode_mv2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, shEvals.extract 0 24, _, hsh0Sz, hsh0C, rfl, rfl⟩
  apply rt_smallInt 2 hact (ip60 339 (by decide)) (mv2Fn60_op_c6 39 (by decide))
  apply rt_invoke cert_mv2_fn2_ADDE hact (ip60 340 (by decide)) (mv2Fn60_op_c6 40 (by decide)) hlk2 decode_mv2FnBody_2
    ⟨hcfg, rfl, rfl, rfl, _, sh0, _, mrh_ef3_mul_canon _ _, hsh0C, rfl, rfl⟩
  apply rt_smallInt 1 hact (ip60 341 (by decide)) (mv2Fn60_op_c6 41 (by decide))
  apply rt_invoke cert_mv2_fn1_MULE hact (ip60 342 (by decide)) (mv2Fn60_op_c6 42 (by decide)) hlk1 decode_mv2FnBody_1
    ⟨hcfg, htbl, rfl, rfl, rfl, eta, _, _, hetaC, mrh_ef3_add_canon _ _, rfl, rfl⟩
  apply rt_smallInt 2 hact (ip60 343 (by decide)) (mv2Fn60_op_c6 43 (by decide))
  apply rt_invoke cert_mv2_fn2_ADDE hact (ip60 344 (by decide)) (mv2Fn60_op_c6 44 (by decide)) hlk2 decode_mv2FnBody_2
    ⟨hcfg, rfl, rfl, rfl, hornerTr, _, _, hhornerC, mrh_ef3_mul_canon _ _, rfl, rfl⟩
  apply rt_smallInt 5 hact (ip60 345 (by decide)) (mv2Fn60_op_c6 45 (by decide))
  apply rt_roll hcfg hact (ip60 346 (by decide)) (mv2Fn60_op_c6 46 (by decide)) hf5 rfl
  apply rt_drop hact (ip60 347 (by decide)) (mv2Fn60_op_c6 47 (by decide))
  apply rt_smallInt 6 hact (ip60 348 (by decide)) (mv2Fn60_op_c6 48 (by decide))
  apply rt_roll hcfg hact (ip60 349 (by decide)) (mv2Fn60_op_c6 49 (by decide)) hf6 rfl
  apply rt_drop hact (ip60 350 (by decide)) (mv2Fn60_op_c7 0 (by decide))
  apply rt_smallInt 6 hact (ip60 351 (by decide)) (mv2Fn60_op_c7 1 (by decide))
  apply rt_roll hcfg hact (ip60 352 (by decide)) (mv2Fn60_op_c7 2 (by decide)) hf6 rfl
  apply rt_drop hact (ip60 353 (by decide)) (mv2Fn60_op_c7 3 (by decide))
  apply rt_smallInt 7 hact (ip60 354 (by decide)) (mv2Fn60_op_c7 4 (by decide))
  apply rt_roll hcfg hact (ip60 355 (by decide)) (mv2Fn60_op_c7 5 (by decide)) hf7 rfl
  apply rt_drop hact (ip60 356 (by decide)) (mv2Fn60_op_c7 6 (by decide))
  exact runsTo_refl _

private theorem mv2_fn60_phase9 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (clW0 : EF3) (st12 aFinal qNonce8 ry1 rx1 rt0 shared pub96 : ByteArray) (alt : List ByteArray)
    (wsWhir0 wsWhirFin : List ScDeg2RoundWitness)
    (hclW0C : clW0.canonical) (hst12Sz : st12.size = 32) (haFinSz : aFinal.size = 3072) (hqNoSz : qNonce8.size = 8)
    (hw0Len : wsWhir0.length = 6) (hwFinLen : wsWhirFin.length = 7)
    (hokW0 : (scDeg2Run 32 wsWhir0 st12 clW0 ByteArray.empty).1)
    (hokWFin :
      let (_, (st13, clW1, _), _) := scDeg2Run 32 wsWhir0 st12 clW0 ByteArray.empty
      (scDeg2Run 0 wsWhirFin (obsSpec st13 aFinal) clW1 ByteArray.empty).1)
    (hpow :
      let (_, (st13, clW1, _), _) := scDeg2Run 32 wsWhir0 st12 clW0 ByteArray.empty
      let (_, (st15, _, _), _) := scDeg2Run 0 wsWhirFin (obsSpec st13 aFinal) clW1 ByteArray.empty
      chkPowValid st15 qNonce8 16) :
    let r13 := scDeg2Run 32 wsWhir0 st12 clW0 ByteArray.empty
    let st14 := obsSpec r13.2.1.1 aFinal
    let r15 := scDeg2Run 0 wsWhirFin st14 r13.2.1.2.1 ByteArray.empty
    let st16 := chkPowNext r15.2.1.1 qNonce8
    RunsTo (104 + r13.2.2 + r15.2.2)
      { ops := mv2FnOps_60, ip := 357, codeSep := cs,
        stack := [encodeScriptNum clW0.c2, encodeScriptNum clW0.c1, encodeScriptNum clW0.c0,
                  st12, (scDeg2Stream 32 wsWhir0 ++ (aFinal ++ (scDeg2Stream 0 wsWhirFin ++ qNonce8))),
                  ry1, rx1, rt0, shared, pub96],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_60, ip := 396, codeSep := cs,
        stack := [st16, r15.2.1.2.2,
                  encodeScriptNum r15.2.1.2.1.c2, encodeScriptNum r15.2.1.2.1.c1, encodeScriptNum r15.2.1.2.1.c0,
                  r13.2.1.2.2, ry1, rx1, rt0, shared, pub96],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let st13 := (scDeg2Run 32 wsWhir0 st12 clW0 ByteArray.empty).2.1.1
  let clW1 := (scDeg2Run 32 wsWhir0 st12 clW0 ByteArray.empty).2.1.2.1
  let alphas0 := (scDeg2Run 32 wsWhir0 st12 clW0 ByteArray.empty).2.1.2.2
  let cWhir0 := (scDeg2Run 32 wsWhir0 st12 clW0 ByteArray.empty).2.2
  let st14 := obsSpec st13 aFinal
  let st15 := (scDeg2Run 0 wsWhirFin st14 clW1 ByteArray.empty).2.1.1
  let clFin := (scDeg2Run 0 wsWhirFin st14 clW1 ByteArray.empty).2.1.2.1
  let alphaFin := (scDeg2Run 0 wsWhirFin st14 clW1 ByteArray.empty).2.1.2.2
  let cWhirFin := (scDeg2Run 0 wsWhirFin st14 clW1 ByteArray.empty).2.2
  have hw0Ne : wsWhir0 ≠ [] := by intro h; rw [h] at hw0Len; simp at hw0Len
  have hwFinNe : wsWhirFin ≠ [] := by intro h; rw [h] at hwFinLen; simp at hwFinLen
  have hpW0 := mrh_scDeg2Run_props 32 wsWhir0 st12 clW0 ByteArray.empty hokW0
    (fun _ hi => by simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity] at hi; omega)
    (by simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity])
  have hst13Sz : st13.size = 32 := (hpW0.1 hw0Ne).1
  have hclW1C : clW1.canonical := (hpW0.1 hw0Ne).2
  have hst14Sz : st14.size = 32 := sha256_size _
  have hpWFin := mrh_scDeg2Run_props 0 wsWhirFin st14 clW1 ByteArray.empty hokWFin
    (fun _ hi => by simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity] at hi; omega)
    (by simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity])
  have hst15Sz : st15.size = 32 := (hpWFin.1 hwFinNe).1
  have hqExt0 : qNonce8.extract 0 8 = qNonce8 := by rw [← hqNoSz, mrh_ba_extract_full]
  have hqExt8 : qNonce8.extract 8 qNonce8.size = ByteArray.empty := by
    apply ba_ext; rw [hqNoSz, ba_data_extract qNonce8 8 8 (Nat.le_refl _)]
    apply Array.toList_inj.mp; simp [ByteArray.empty, ByteArray.emptyWithCapacity]
  have hlk45 := mv2FnLookup_of_hasTable htbl mv2FnLookup_45
  have hlk30 := mv2FnLookup_of_hasTable htbl mv2FnLookup_30
  have hlk65 := mv2FnLookup_of_hasTable htbl mv2FnLookup_65
  have hlk58 := mv2FnLookup_of_hasTable htbl mv2FnLookup_58
  have hf0 := fitsNum_small 0 (by decide); have hf3 := fitsNum_small 3 (by decide)
  have hf5 := fitsNum_small 5 (by decide); have hf6 := fitsNum_small 6 (by decide)
  have hf7 := fitsNum_small 7 (by decide); have hf8 := fitsNum_small 8 (by decide)
  have hf16 := fitsNum_small 16 (by decide); have hf32 := fitsNum_small 32 (by decide)
  have hf3072 := fitsNum_small 3072 (by decide)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (24 + cWhir0) + (1 + (1 + (1 + 13 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (10 + cWhirFin) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 18 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))))))))))))))))) (by change _ = 104 + cWhir0 + cWhirFin; omega)
  apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip60 357 (by decide)) (mv2Fn60_op_c7 7 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_32]
  apply rt_smallInt 6 hact (ip60 358 (by decide)) (mv2Fn60_op_c7 8 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x2d]) hcfg hact (ip60 359 (by decide)) (mv2Fn60_op_c7 9 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn45_SC_DEG2_WRAP hact (ip60 360 (by decide)) (mv2Fn60_op_c7 10 (by decide)) hlk45 decode_mv2FnBody_45
    ⟨hcfg, htbl, rfl, rfl, 32, wsWhir0, st12, aFinal ++ (scDeg2Stream 0 wsWhirFin ++ qNonce8), clW0, [ry1, rx1, rt0, shared, pub96],
     by omega, by omega, hf32, by omega, hclW0C, hokW0, rfl, by rw [hw0Len]; rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x0c]) hcfg hact (ip60 361 (by decide)) (mv2Fn60_op_c7 11 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_3072]
  apply rt_push (.direct 1) (ByteArray.mk #[0x1e]) hcfg hact (ip60 362 (by decide)) (mv2Fn60_op_c7 12 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn30_SPLIT_ROLL6_OBS hact (ip60 363 (by decide)) (mv2Fn60_op_c7 13 (by decide)) hlk30 decode_mv2FnBody_30
    ⟨hcfg, htbl, rfl, rfl, rfl, 3072, aFinal ++ (scDeg2Stream 0 wsWhirFin ++ qNonce8), alphas0,
     encodeScriptNum clW1.c2, encodeScriptNum clW1.c1, encodeScriptNum clW1.c0, st13, [ry1, rx1, rt0, shared, pub96],
     by rw [mrh_ba_size_append, haFinSz]; omega, hf3072, by rw [hst13Sz]; decide, rfl,
     by rw [mrh_ba_extract_left haFinSz, mrh_ba_extract_right haFinSz]⟩
  apply rt_rot hact (ip60 364 (by decide)) (mv2Fn60_op_c7 14 (by decide))
  apply rt_drop hact (ip60 365 (by decide)) (mv2Fn60_op_c7 15 (by decide))
  apply rt_push .op0 ByteArray.empty hcfg hact (ip60 366 (by decide)) (mv2Fn60_op_c7 16 (by decide)) (by decide) (by decide)
  apply rt_smallInt 7 hact (ip60 367 (by decide)) (mv2Fn60_op_c7 17 (by decide))
  apply rt_smallInt 3 hact (ip60 368 (by decide)) (mv2Fn60_op_c7 18 (by decide))
  apply rt_roll hcfg hact (ip60 369 (by decide)) (mv2Fn60_op_c7 19 (by decide)) hf3 rfl
  apply rt_smallInt 3 hact (ip60 370 (by decide)) (mv2Fn60_op_c7 20 (by decide))
  apply rt_roll hcfg hact (ip60 371 (by decide)) (mv2Fn60_op_c7 21 (by decide)) hf3 rfl
  apply rt_smallInt 7 hact (ip60 372 (by decide)) (mv2Fn60_op_c7 22 (by decide))
  apply rt_roll hcfg hact (ip60 373 (by decide)) (mv2Fn60_op_c7 23 (by decide)) hf7 rfl
  apply rt_smallInt 7 hact (ip60 374 (by decide)) (mv2Fn60_op_c7 24 (by decide))
  apply rt_roll hcfg hact (ip60 375 (by decide)) (mv2Fn60_op_c7 25 (by decide)) hf7 rfl
  apply rt_smallInt 7 hact (ip60 376 (by decide)) (mv2Fn60_op_c7 26 (by decide))
  apply rt_roll hcfg hact (ip60 377 (by decide)) (mv2Fn60_op_c7 27 (by decide)) hf7 rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x41]) hcfg hact (ip60 378 (by decide)) (mv2Fn60_op_c7 28 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn65_SC_DEG2 hact (ip60 379 (by decide)) (mv2Fn60_op_c7 29 (by decide)) hlk65 decode_mv2FnBody_65
    ⟨hcfg, htbl, rfl, rfl, 0, wsWhirFin, st14, qNonce8, clW1, [alphas0, ry1, rx1, rt0, shared, pub96],
     by omega, by omega, hf0, by omega, hclW1C, hokWFin, rfl, by rw [hwFinLen]; rfl, rfl⟩
  apply rt_smallInt 5 hact (ip60 380 (by decide)) (mv2Fn60_op_c7 30 (by decide))
  apply rt_roll hcfg hact (ip60 381 (by decide)) (mv2Fn60_op_c7 31 (by decide)) hf5 rfl
  apply rt_smallInt 8 hact (ip60 382 (by decide)) (mv2Fn60_op_c7 32 (by decide))
  apply rt_split hcfg hact (ip60 383 (by decide)) (mv2Fn60_op_c7 33 (by decide)) hf8 (by omega)
  rw [hqExt0, hqExt8]
  apply rt_swap hact (ip60 384 (by decide)) (mv2Fn60_op_c7 34 (by decide))
  apply rt_smallInt 6 hact (ip60 385 (by decide)) (mv2Fn60_op_c7 35 (by decide))
  apply rt_roll hcfg hact (ip60 386 (by decide)) (mv2Fn60_op_c7 36 (by decide)) hf6 rfl
  apply rt_swap hact (ip60 387 (by decide)) (mv2Fn60_op_c7 37 (by decide))
  apply rt_smallInt 16 hact (ip60 388 (by decide)) (mv2Fn60_op_c7 38 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x3a]) hcfg hact (ip60 389 (by decide)) (mv2Fn60_op_c7 39 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn58_CHK_POW hact (ip60 390 (by decide)) (mv2Fn60_op_c7 40 (by decide)) hlk58 decode_mv2FnBody_58
    ⟨hcfg, htbl, rfl, rfl, rfl, qNonce8, st15, 16,
     [ByteArray.empty, alphaFin, encodeScriptNum clFin.c2, encodeScriptNum clFin.c1, encodeScriptNum clFin.c0, alphas0, ry1, rx1, rt0, shared, pub96],
     by omega, by omega, hf16, hpow, rfl, rfl⟩
  apply rt_swap hact (ip60 391 (by decide)) (mv2Fn60_op_c7 41 (by decide))
  apply rt_size hact (ip60 392 (by decide)) (mv2Fn60_op_c7 42 (by decide))
  apply rt_nip hact (ip60 393 (by decide)) (mv2Fn60_op_c7 43 (by decide))
  apply rt_not hcfg hact (ip60 394 (by decide)) (mv2Fn60_op_c7 44 (by decide)) (by change FitsNum (Int.ofNat 0); exact hf0)
  rw [show encodeScriptNum (if (Int.ofNat ByteArray.empty.data.size == 0) = true then 1 else 0) = encodeBool true from mrh_encodeNotInt_nat 0]
  apply rt_verify hact (ip60 395 (by decide)) (mv2Fn60_op_c7 45 (by decide)) rfl
  exact runsTo_refl _

/-! ## Section 6: Phases 10–12 (`shared` Check, `SQZ_Q_VERIFY`, `EVAL_FINAL_MLE`, Drain & `cert_mv2_fn60_ROLE_HEAD`) -/

private theorem mv2_fn60_phase10 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alpha24 betaSh24 gamma24 eta24 st16 alphaFin c2 c1 c0 alphas0 ry1 rx1 rt0 shared sharedTail pub96 : ByteArray)
    (alt : List ByteArray)
    (ha24 : alpha24.size = 24) (hb24 : betaSh24.size = 24) (hg24 : gamma24.size = 24) (he24 : eta24.size = 24)
    (hrt0 : rt0.size = 32) (hal0 : alphas0.size = 144) (halF : alphaFin.size = 168)
    (hrx : rx1.size = 168) (hry : ry1.size = 168)
    (hshared : shared =
      ((((((((rt0 ++ alphas0) ++ alphaFin) ++ rx1) ++ ry1) ++ alpha24) ++ gamma24) ++ betaSh24) ++ eta24) ++ sharedTail) :
    RunsTo 36
      { ops := mv2FnOps_60, ip := 396, codeSep := cs,
        stack := [st16, alphaFin, c2, c1, c0, alphas0, ry1, rx1, rt0, shared, pub96],
        altStack := eta24 :: gamma24 :: betaSh24 :: alpha24 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_60, ip := 432, codeSep := cs,
        stack := [alpha24, betaSh24, gamma24, eta24, st16, alphaFin, c2, c1, c0, alphas0, ry1, rx1, rt0, shared, pub96],
        altStack := sharedTail :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let pref := (((((((rt0 ++ alphas0) ++ alphaFin) ++ rx1) ++ ry1) ++ alpha24) ++ gamma24) ++ betaSh24) ++ eta24
  have hprefSz : pref.size = 776 := by
    dsimp only [pref]; simp only [mrh_ba_size_append, hrt0, hal0, halF, hrx, hry, ha24, hg24, hb24, he24]
  have hf1 := fitsNum_small 1 (by decide); have hf2 := fitsNum_small 2 (by decide)
  have hf3 := fitsNum_small 3 (by decide); have hf4 := fitsNum_small 4 (by decide)
  have hf6 := fitsNum_small 6 (by decide); have hf10 := fitsNum_small 10 (by decide)
  have hf11 := fitsNum_small 11 (by decide); have hf12 := fitsNum_small 12 (by decide)
  have hf14 := fitsNum_small 14 (by decide); have hf776 := fitsNum_small 776 (by decide)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))) (by decide)
  apply rt_fromAlt hact (ip60 396 (by decide)) (mv2Fn60_op_c7 46 (by decide))
  apply rt_fromAlt hact (ip60 397 (by decide)) (mv2Fn60_op_c7 47 (by decide))
  apply rt_fromAlt hact (ip60 398 (by decide)) (mv2Fn60_op_c7 48 (by decide))
  apply rt_fromAlt hact (ip60 399 (by decide)) (mv2Fn60_op_c7 49 (by decide))
  apply rt_smallInt 12 hact (ip60 400 (by decide)) (mv2Fn60_op_c8 0 (by decide))
  apply rt_pick hcfg hact (ip60 401 (by decide)) (mv2Fn60_op_c8 1 (by decide)) hf12 rfl
  apply rt_smallInt 10 hact (ip60 402 (by decide)) (mv2Fn60_op_c8 2 (by decide))
  apply rt_pick hcfg hact (ip60 403 (by decide)) (mv2Fn60_op_c8 3 (by decide)) hf10 rfl
  apply rt_cat hcfg hact (ip60 404 (by decide)) (mv2Fn60_op_c8 4 (by decide)) (by change ((_ : ByteArray) ++ _).size ≤ 10000; rw [mrh_ba_size_append, hrt0, hal0]; decide)
  apply rt_smallInt 6 hact (ip60 405 (by decide)) (mv2Fn60_op_c8 5 (by decide))
  apply rt_pick hcfg hact (ip60 406 (by decide)) (mv2Fn60_op_c8 6 (by decide)) hf6 rfl
  apply rt_cat hcfg hact (ip60 407 (by decide)) (mv2Fn60_op_c8 7 (by decide)) (by change ((_ : ByteArray) ++ _).size ≤ 10000; simp only [mrh_ba_size_append, hrt0, hal0, halF]; decide)
  apply rt_smallInt 12 hact (ip60 408 (by decide)) (mv2Fn60_op_c8 8 (by decide))
  apply rt_pick hcfg hact (ip60 409 (by decide)) (mv2Fn60_op_c8 9 (by decide)) hf12 rfl
  apply rt_cat hcfg hact (ip60 410 (by decide)) (mv2Fn60_op_c8 10 (by decide)) (by change ((_ : ByteArray) ++ _).size ≤ 10000; simp only [mrh_ba_size_append, hrt0, hal0, halF, hrx]; decide)
  apply rt_smallInt 11 hact (ip60 411 (by decide)) (mv2Fn60_op_c8 11 (by decide))
  apply rt_pick hcfg hact (ip60 412 (by decide)) (mv2Fn60_op_c8 12 (by decide)) hf11 rfl
  apply rt_cat hcfg hact (ip60 413 (by decide)) (mv2Fn60_op_c8 13 (by decide)) (by change ((_ : ByteArray) ++ _).size ≤ 10000; simp only [mrh_ba_size_append, hrt0, hal0, halF, hrx, hry]; decide)
  apply rt_smallInt 1 hact (ip60 414 (by decide)) (mv2Fn60_op_c8 14 (by decide))
  apply rt_pick hcfg hact (ip60 415 (by decide)) (mv2Fn60_op_c8 15 (by decide)) hf1 rfl
  apply rt_cat hcfg hact (ip60 416 (by decide)) (mv2Fn60_op_c8 16 (by decide)) (by change ((_ : ByteArray) ++ _).size ≤ 10000; simp only [mrh_ba_size_append, hrt0, hal0, halF, hrx, hry, ha24]; decide)
  apply rt_smallInt 3 hact (ip60 417 (by decide)) (mv2Fn60_op_c8 17 (by decide))
  apply rt_pick hcfg hact (ip60 418 (by decide)) (mv2Fn60_op_c8 18 (by decide)) hf3 rfl
  apply rt_cat hcfg hact (ip60 419 (by decide)) (mv2Fn60_op_c8 19 (by decide)) (by change ((_ : ByteArray) ++ _).size ≤ 10000; simp only [mrh_ba_size_append, hrt0, hal0, halF, hrx, hry, ha24, hg24]; decide)
  apply rt_smallInt 2 hact (ip60 420 (by decide)) (mv2Fn60_op_c8 20 (by decide))
  apply rt_pick hcfg hact (ip60 421 (by decide)) (mv2Fn60_op_c8 21 (by decide)) hf2 rfl
  apply rt_cat hcfg hact (ip60 422 (by decide)) (mv2Fn60_op_c8 22 (by decide)) (by change ((_ : ByteArray) ++ _).size ≤ 10000; simp only [mrh_ba_size_append, hrt0, hal0, halF, hrx, hry, ha24, hg24, hb24]; decide)
  apply rt_smallInt 4 hact (ip60 423 (by decide)) (mv2Fn60_op_c8 23 (by decide))
  apply rt_pick hcfg hact (ip60 424 (by decide)) (mv2Fn60_op_c8 24 (by decide)) hf4 rfl
  apply rt_cat hcfg hact (ip60 425 (by decide)) (mv2Fn60_op_c8 25 (by decide)) (by change pref.size ≤ 10000; omega)
  apply rt_smallInt 14 hact (ip60 426 (by decide)) (mv2Fn60_op_c8 26 (by decide))
  apply rt_pick hcfg hact (ip60 427 (by decide)) (mv2Fn60_op_c8 27 (by decide)) hf14 rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x03]) hcfg hact (ip60 428 (by decide)) (mv2Fn60_op_c8 28 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_776]
  apply rt_split hcfg hact (ip60 429 (by decide)) (mv2Fn60_op_c8 29 (by decide)) hf776 (by rw [hshared, mrh_ba_size_append, hprefSz]; omega)
  have hshL : shared.extract 0 776 = pref := by rw [hshared]; exact mrh_ba_extract_left hprefSz
  have hshR : shared.extract 776 shared.size = sharedTail := by rw [hshared]; exact mrh_ba_extract_right hprefSz
  rw [hshL, hshR]
  apply rt_toAlt hact (ip60 430 (by decide)) (mv2Fn60_op_c8 30 (by decide))
  apply rt_eqVerify hact (ip60 431 (by decide)) (mv2Fn60_op_c8 31 (by decide)) rfl
  exact runsTo_refl _

private theorem mv2_fn60_phase11 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha24 betaSh24 gamma24 eta24 st16 : ByteArray) (sTail : List ByteArray)
    (m : Nat) (qBlob posBlob : ByteArray) (alt : List ByteArray)
    (hmLt : m < 256) (hqSz : qBlob.size = 4 * m) (hposSz : posBlob.size = 17)
    (hsqzQ : sqzQVerifySpec st16 17 524288 qBlob posBlob) :
    RunsTo (1176 + 15 * m)
      { ops := mv2FnOps_60, ip := 432, codeSep := cs,
        stack := alpha24 :: betaSh24 :: gamma24 :: eta24 :: st16 :: sTail,
        altStack := ((ByteArray.mk #[UInt8.ofNat m] ++ qBlob) ++ posBlob) :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_60, ip := 457, codeSep := cs,
        stack := alpha24 :: betaSh24 :: gamma24 :: eta24 :: st16 :: sTail,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let mb := ByteArray.mk #[UInt8.ofNat m]
  let tailB := (mb ++ qBlob) ++ posBlob
  have htailEq : tailB = mb ++ (qBlob ++ posBlob) := mrh_ba_append_assoc mb qBlob posBlob
  have hmbSz : mb.size = 1 := rfl
  have hdecM : decodeNatLE mb.data.toList = m := by
    change (UInt8.ofNat m).toNat + 256 * 0 = m
    have hu : (UInt8.ofNat m).toNat = m % 256 := rfl
    rw [hu, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hmLt]
  have hmul4 : Int.ofNat m * Int.ofNat (2 ^ 2) = Int.ofNat (4 * m) := by simp only [Int.ofNat_eq_coe]; omega
  have hposExt0 : posBlob.extract 0 17 = posBlob := by rw [← hposSz, mrh_ba_extract_full]
  have hposExt17 : posBlob.extract 17 posBlob.size = ByteArray.empty := by
    apply ba_ext; rw [hposSz, ba_data_extract posBlob 17 17 (Nat.le_refl _)]
    apply Array.toList_inj.mp; simp [ByteArray.empty, ByteArray.emptyWithCapacity]
  have hlk14 := mrh_lk_small htbl 14 0x0e mv2FnBody_14 mrh_enc_14 mv2FnLookup_14
  have hlk76 := mv2FnLookup_of_hasTable htbl mv2FnLookup_76
  have hf0 := fitsNum_small 0 (by decide); have hf1 := fitsNum_small 1 (by decide)
  have hf2 := fitsNum_small 2 (by decide); have hf4 := fitsNum_small 4 (by decide)
  have hf6 := fitsNum_small 6 (by decide); have hf17 := fitsNum_small 17 (by decide)
  have hfm := fitsNum_small m (by omega); have hf4m := fitsNum_small (4 * m) (by omega)
  let c76 := 50 + 15 * (qBlob.size / 4) + 18 * ((17 + 7) / 8) + 58 * (17 + if 17 % 8 = 0 then 0 else 1)
  have hcost11 :
      1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 +
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
      (1 + c76 + 0)))))))))))))))))))))))) = 1176 + 15 * m := by
    dsimp only [c76]
    have hdiv : qBlob.size / 4 = m := by rw [hqSz]; omega
    have h1 : (17 + 7) / 8 = 3 := rfl
    have h2 : (if 17 % 8 = 0 then 0 else 1) = 1 := by decide
    rw [hdiv, h1, h2]; omega
  apply rt_cast_cost hcost11
  apply rt_fromAlt hact (ip60 432 (by decide)) (mv2Fn60_op_c8 32 (by decide))
  apply rt_smallInt 1 hact (ip60 433 (by decide)) (mv2Fn60_op_c8 33 (by decide))
  apply rt_split hcfg hact (ip60 434 (by decide)) (mv2Fn60_op_c8 34 (by decide)) hf1 (by rw [show (mb ++ qBlob) ++ posBlob = tailB from rfl, htailEq, mrh_ba_size_append, hmbSz]; omega)
  have htL : ((ByteArray.mk #[UInt8.ofNat m] ++ qBlob) ++ posBlob).extract 0 1 = mb := by rw [mrh_ba_append_assoc]; exact mrh_ba_extract_left hmbSz
  have htR : ((ByteArray.mk #[UInt8.ofNat m] ++ qBlob) ++ posBlob).extract 1 ((ByteArray.mk #[UInt8.ofNat m] ++ qBlob) ++ posBlob).size = qBlob ++ posBlob := by rw [mrh_ba_append_assoc]; exact mrh_ba_extract_right hmbSz
  rw [htL, htR]
  apply rt_swap hact (ip60 435 (by decide)) (mv2Fn60_op_c8 35 (by decide))
  apply rt_smallInt 14 hact (ip60 436 (by decide)) (mv2Fn60_op_c8 36 (by decide))
  apply rt_invoke cert_mv2_fn14_UNP_U64_RAW hact (ip60 437 (by decide)) (mv2Fn60_op_c8 37 (by decide)) hlk14 decode_mv2FnBody_14
    ⟨hcfg, rfl, rfl, rfl, mb, _, by rw [hmbSz]; decide, rfl, rfl⟩
  rw [hdecM]
  apply rt_smallInt 2 hact (ip60 438 (by decide)) (mv2Fn60_op_c8 38 (by decide))
  apply rt_lshift hcfg hact (ip60 439 (by decide)) (mv2Fn60_op_c8 39 (by decide)) hfm hf2 (by decide) (by rw [hmul4]; exact hf4m)
  rw [hmul4]
  apply rt_split hcfg hact (ip60 440 (by decide)) (mv2Fn60_op_c8 40 (by decide)) hf4m (by rw [mrh_ba_size_append, hqSz]; omega)
  rw [mrh_ba_extract_left hqSz, mrh_ba_extract_right hqSz]
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (ip60 441 (by decide)) (mv2Fn60_op_c8 41 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_17]
  apply rt_split hcfg hact (ip60 442 (by decide)) (mv2Fn60_op_c8 42 (by decide)) hf17 (by omega)
  rw [hposExt0, hposExt17]
  apply rt_size hact (ip60 443 (by decide)) (mv2Fn60_op_c8 43 (by decide))
  apply rt_nip hact (ip60 444 (by decide)) (mv2Fn60_op_c8 44 (by decide))
  apply rt_not hcfg hact (ip60 445 (by decide)) (mv2Fn60_op_c8 45 (by decide)) (by change FitsNum (Int.ofNat 0); exact hf0)
  rw [show encodeScriptNum (if (Int.ofNat ByteArray.empty.data.size == 0) = true then 1 else 0) = encodeBool true from mrh_encodeNotInt_nat 0]
  apply rt_verify hact (ip60 446 (by decide)) (mv2Fn60_op_c8 46 (by decide)) rfl
  apply rt_smallInt 6 hact (ip60 447 (by decide)) (mv2Fn60_op_c8 47 (by decide))
  apply rt_pick hcfg hact (ip60 448 (by decide)) (mv2Fn60_op_c8 48 (by decide)) hf6 rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (ip60 449 (by decide)) (mv2Fn60_op_c8 49 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_17]
  apply rt_push (.direct 3) (ByteArray.mk #[0x00, 0x00, 0x08]) hcfg hact (ip60 450 (by decide)) (mv2Fn60_op_c9 0 (by decide)) (by decide) (by decide)
  rw [← mrh_enc_524288]
  apply rt_smallInt 4 hact (ip60 451 (by decide)) (mv2Fn60_op_c9 1 (by decide))
  apply rt_roll hcfg hact (ip60 452 (by decide)) (mv2Fn60_op_c9 2 (by decide)) hf4 rfl
  apply rt_smallInt 4 hact (ip60 453 (by decide)) (mv2Fn60_op_c9 3 (by decide))
  apply rt_roll hcfg hact (ip60 454 (by decide)) (mv2Fn60_op_c9 4 (by decide)) hf4 rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x4c]) hcfg hact (ip60 455 (by decide)) (mv2Fn60_op_c9 5 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn76_SQZ_Q_VERIFY hact (ip60 456 (by decide)) (mv2Fn60_op_c9 6 (by decide)) hlk76 decode_mv2FnBody_76
    ⟨hcfg, rfl, rfl, st16, qBlob, posBlob, 17, 524288, alpha24 :: betaSh24 :: gamma24 :: eta24 :: st16 :: sTail, hsqzQ, rfl, rfl, rfl⟩
  exact runsTo_refl _

private theorem mv2_fn60_drain_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt : List ByteArray) :
    ∀ sk : List ByteArray, sk ≠ [] → sk.length ≤ 32 →
      RunsTo (4 * sk.length)
        { ops := mv2FnOps_60, ip := 482, codeSep := cs, stack := sk, altStack := alt,
          controlStack := .loop 481 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_60, ip := 486, codeSep := cs, stack := [], altStack := alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 481 false :: ctrl) = true := by simp [executionIsActive, hact]
  intro sk; induction sk with
  | nil => intro hne; exact absurd rfl hne
  | cons x xs ih =>
    intro _ hle
    have hPre : RunsTo 3
        { ops := mv2FnOps_60, ip := 482, codeSep := cs, stack := x :: xs, altStack := alt,
          controlStack := .loop 481 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_60, ip := 485, codeSep := cs, stack := encodeBool (xs.length == 0) :: xs, altStack := alt,
          controlStack := .loop 481 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
      apply rt_drop hactL (ip60 482 (by decide)) (mv2Fn60_op_c9 32 (by decide))
      apply rt_depth hactL (ip60 483 (by decide)) (mv2Fn60_op_c9 33 (by decide))
      apply rt_not hcfg hactL (ip60 484 (by decide)) (mv2Fn60_op_c9 34 (by decide)) (fitsNum_small xs.length (by simp only [List.length_cons] at hle; omega))
      rw [mrh_encodeNotInt_nat xs.length]
      exact runsTo_refl _
    cases xs with
    | nil =>
      exact rt_cast_cost (by simp) (runsTo_trans hPre (mrh_until_true hactL (ip60 485 (by decide)) (mv2Fn60_op_c9 35 (by decide))))
    | cons y ys =>
      have hF : ((y :: ys).length == 0) = false := rfl
      rw [hF] at hPre
      have hRest := ih (List.cons_ne_nil _ _) (by simp only [List.length_cons] at hle ⊢; omega)
      exact rt_cast_cost (by simp only [List.length_cons]; omega)
        (runsTo_trans (runsTo_trans hPre (mrh_until_false hactL (ip60 485 (by decide)) (mv2Fn60_op_c9 35 (by decide)))) hRest)

private theorem mv2_fn60_phase12 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha24 betaSh24 gamma24 eta24 st16 alphaFin alphas0 ry1 rx1 rt0 shared pub96 : ByteArray)
    (clFin mleVal : EF3) (inp0 inp1 : TxInput) (aux48 : ByteArray) (alt : List ByteArray)
    (halFinSz : alphaFin.size = 168)
    (halFinCan : ∀ i < 7, (decodeEF3_24 (alphaFin.extract (24 * i) (24 * (i + 1)))).canonical)
    (hclFinC : clFin.canonical)
    (hin0 : tx.inputs[0]? = some inp0)
    (hin0Ge : 6696 ≤ inp0.unlockingBytecode.size) (hin0Le : inp0.unlockingBytecode.size ≤ 10000)
    (hin1 : tx.inputs[1]? = some inp1)
    (hin1Ge : 8886 ≤ inp1.unlockingBytecode.size) (hin1Le : inp1.unlockingBytecode.size ≤ 10000)
    (hin1Tag : inp1.unlockingBytecode.extract 8837 8838 = ByteArray.mk #[0x30])
    (hin1Aux : inp1.unlockingBytecode.extract 8838 8886 = aux48)
    (haFinIn0Can : ∀ i < 128, (decodeEF3_24 ((inp0.unlockingBytecode.extract 3624 6696).extract (24 * i) (24 * (i + 1)))).canonical)
    (hmleEq : evalMleEF3 (decodeEF3List alphaFin 7) (decodeEF3List (inp0.unlockingBytecode.extract 3624 6696) 128) = [mleVal])
    (hw0C : (decodeEF3_24 (aux48.extract 24 48)).canonical)
    (hfinBind : EF3.mul mleVal (decodeEF3_24 (aux48.extract 24 48)) = clFin) :
    ∃ c12, RunsTo c12
      { ops := mv2FnOps_60, ip := 457, codeSep := cs,
        stack := [alpha24, betaSh24, gamma24, eta24, st16, alphaFin,
                  encodeScriptNum clFin.c2, encodeScriptNum clFin.c1, encodeScriptNum clFin.c0,
                  alphas0, ry1, rx1, rt0, shared, pub96],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_60, ip := 487, codeSep := cs,
        stack := [encodeScriptNum 1], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let aFinalIn0 := inp0.unlockingBytecode.extract 3624 6696
  let w0V := decodeEF3_24 (aux48.extract 24 48)
  have haFinIn0Sz : aFinalIn0.size = 3072 := by dsimp only [aFinalIn0]; rw [ba_size_extract inp0.unlockingBytecode 3624 6696 (by decide)]; omega
  have hauxSz : aux48.size = 48 := by rw [← hin1Aux, ba_size_extract inp1.unlockingBytecode 8838 8886 (by decide)]; omega
  have haux24Sz : (aux48.extract 24 48).size = 24 := by rw [ba_size_extract aux48 24 48 (by decide), hauxSz]; decide
  have hmleC : mleVal.canonical := by
    have hstepCan : ∀ (r : EF3) (l : List EF3), ∀ x ∈ evalMleEF3Step r l, x.canonical := by
      intro r l; induction l using evalMleEF3Step.induct with
      | case1 f0 f1 rest ih2 =>
        intro x hx; simp only [evalMleEF3Step, List.mem_cons] at hx
        rcases hx with rfl | hrest
        · exact mrh_ef3_add_canon _ _
        · exact ih2 x hrest
      | case2 _ _ => intro x hx; simp [evalMleEF3Step] at hx
    have hcan : ∀ (rs : List EF3) (vs : List EF3), rs ≠ [] → ∀ v ∈ evalMleEF3 rs vs, v.canonical := by
      intro rs; induction rs with
      | nil => intro _ hne; exact absurd rfl hne
      | cons r rrest ih =>
        intro vs _ v hv
        cases rrest with
        | nil => exact hstepCan r vs v hv
        | cons _ _ => exact ih (evalMleEF3Step r vs) (List.cons_ne_nil _ _) v hv
    have hne : (decodeEF3List alphaFin 7) ≠ [] := by intro h; have hlen := congrArg List.length h; simp [decodeEF3List] at hlen
    exact hcan (decodeEF3List alphaFin 7) (decodeEF3List aFinalIn0 128) hne mleVal (by rw [hmleEq]; simp)
  have hlk40 := mv2FnLookup_of_hasTable htbl mv2FnLookup_40
  have hlk82 := mv2FnLookup_of_hasTable htbl mv2FnLookup_82
  have hlk52 := mv2FnLookup_of_hasTable htbl mv2FnLookup_52
  have hlk7 := mrh_lk_small htbl 7 0x07 mv2FnBody_7 mrh_enc_7 mv2FnLookup_7
  have hlk1 := mrh_lk_small htbl 1 0x01 mv2FnBody_1 mrh_enc_1 mv2FnLookup_1
  have hlk3 := mrh_lk_small htbl 3 0x03 mv2FnBody_3 mrh_enc_3 mv2FnLookup_3
  have hf6 := fitsNum_small 6 (by decide); have hf9 := fitsNum_small 9 (by decide)
  have ⟨cMle, hMle⟩ := cert_mv2_fn82_EVAL_FINAL_MLE tx idx cfg hcfg fn htbl cs
    (.callFrame mv2FnOps_60 463 cs :: ctrl) (by simpa [executionIsActive] using hact)
    7 aFinalIn0 alphaFin mleVal
    [alpha24, betaSh24, gamma24, eta24, st16, alphaFin,
     encodeScriptNum clFin.c2, encodeScriptNum clFin.c1, encodeScriptNum clFin.c0,
     alphas0, ry1, rx1, rt0, shared, pub96] alt
    (by decide) (by decide) haFinIn0Sz halFinSz haFinIn0Can halFinCan hmleEq
  have hInv82 := invoke_spec
    { ops := mv2FnOps_60, ip := 462, codeSep := cs,
      stack := ByteArray.mk #[0x52] :: alphaFin :: aFinalIn0 ::
               alpha24 :: betaSh24 :: gamma24 :: eta24 :: st16 :: alphaFin ::
               encodeScriptNum clFin.c2 :: encodeScriptNum clFin.c1 :: encodeScriptNum clFin.c0 ::
               alphas0 :: ry1 :: rx1 :: rt0 :: shared :: pub96 :: [],
      altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    (ByteArray.mk #[0x52]) mv2FnBody_82 mv2FnOps_82
    _ _ _ fn cMle rfl hact (ip60 462 (by decide)) (mv2Fn60_op_c9 12 (by decide)) rfl hlk82 decode_mv2FnBody_82 hMle
  dsimp only at hInv82
  refine ⟨1 + (1 + 8 + (1 + (1 + (1 + ((1 + cMle) + (1 + (1 + 15 + (1 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 20 + (1 + (1 + (4 * 12 + (1 + 0)))))))))))))))))))))))))), ?_⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x28]) hcfg hact (ip60 457 (by decide)) (mv2Fn60_op_c9 7 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn40_READ_HEAD_EVAL_SLICE hact (ip60 458 (by decide)) (mv2Fn60_op_c9 8 (by decide)) hlk40 decode_mv2FnBody_40
    ⟨hcfg, rfl, rfl, rfl, inp0, hin0, hin0Ge, hin0Le, rfl⟩
  apply rt_smallInt 6 hact (ip60 459 (by decide)) (mv2Fn60_op_c9 9 (by decide))
  apply rt_pick hcfg hact (ip60 460 (by decide)) (mv2Fn60_op_c9 10 (by decide)) hf6 rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x52]) hcfg hact (ip60 461 (by decide)) (mv2Fn60_op_c9 11 (by decide)) (by decide) (by decide)
  refine runsTo_trans hInv82 ?_
  apply rt_push (.direct 1) (ByteArray.mk #[0x34]) hcfg hact (ip60 463 (by decide)) (mv2Fn60_op_c9 13 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn52_READ_IN1_AUX48 hact (ip60 464 (by decide)) (mv2Fn60_op_c9 14 (by decide)) hlk52 decode_mv2FnBody_52
    ⟨hcfg, rfl, rfl, rfl, inp1, aux48, hin1, hin1Le, hin1Ge, hin1Tag, hin1Aux, rfl⟩
  apply rt_nip hact (ip60 465 (by decide)) (mv2Fn60_op_c9 15 (by decide))
  apply rt_smallInt 7 hact (ip60 466 (by decide)) (mv2Fn60_op_c9 16 (by decide))
  apply rt_invoke cert_mv2_fn7_UNP_EF hact (ip60 467 (by decide)) (mv2Fn60_op_c9 17 (by decide)) hlk7 decode_mv2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, aux48.extract 24 48, _, haux24Sz, hw0C, rfl, rfl⟩
  apply rt_smallInt 1 hact (ip60 468 (by decide)) (mv2Fn60_op_c9 18 (by decide))
  apply rt_invoke cert_mv2_fn1_MULE hact (ip60 469 (by decide)) (mv2Fn60_op_c9 19 (by decide)) hlk1 decode_mv2FnBody_1
    ⟨hcfg, htbl, rfl, rfl, rfl, mleVal, w0V, _, hmleC, hw0C, rfl, rfl⟩
  apply rt_smallInt 3 hact (ip60 470 (by decide)) (mv2Fn60_op_c9 20 (by decide))
  apply rt_invoke cert_mv2_fn3_PK_EF hact (ip60 471 (by decide)) (mv2Fn60_op_c9 21 (by decide)) hlk3 decode_mv2FnBody_3
    ⟨hcfg, rfl, rfl, rfl, EF3.mul mleVal w0V, _, mrh_ef3_mul_canon _ _, rfl, rfl⟩
  apply rt_smallInt 9 hact (ip60 472 (by decide)) (mv2Fn60_op_c9 22 (by decide))
  apply rt_roll hcfg hact (ip60 473 (by decide)) (mv2Fn60_op_c9 23 (by decide)) hf9 rfl
  apply rt_smallInt 9 hact (ip60 474 (by decide)) (mv2Fn60_op_c9 24 (by decide))
  apply rt_roll hcfg hact (ip60 475 (by decide)) (mv2Fn60_op_c9 25 (by decide)) hf9 rfl
  apply rt_smallInt 9 hact (ip60 476 (by decide)) (mv2Fn60_op_c9 26 (by decide))
  apply rt_roll hcfg hact (ip60 477 (by decide)) (mv2Fn60_op_c9 27 (by decide)) hf9 rfl
  apply rt_smallInt 3 hact (ip60 478 (by decide)) (mv2Fn60_op_c9 28 (by decide))
  apply rt_invoke cert_mv2_fn3_PK_EF hact (ip60 479 (by decide)) (mv2Fn60_op_c9 29 (by decide)) hlk3 decode_mv2FnBody_3
    ⟨hcfg, rfl, rfl, rfl, clFin, _, hclFinC, rfl, rfl⟩
  apply rt_eqVerify hact (ip60 480 (by decide)) (mv2Fn60_op_c9 30 (by decide)) (congrArg encodeEF3_24 hfinBind)
  apply mrh_rt_begin hact (ip60 481 (by decide)) (mv2Fn60_op_c9 31 (by decide))
  refine runsTo_trans (mv2_fn60_drain_loop tx idx cfg fn hcfg cs ctrl hact alt
    [alpha24, betaSh24, gamma24, eta24, st16, alphaFin, alphas0, ry1, rx1, rt0, shared, pub96]
    (List.cons_ne_nil _ _) (by simp)) ?_
  apply rt_smallInt 1 hact (ip60 486 (by decide)) (mv2Fn60_op_c9 36 (by decide))
  exact runsTo_refl _

/-- **Certified Shipped `mv2FnBody_60` (`ROLE_HEAD`, 597 B, 487 ops, 5 loops, 0 ifs, Input 0):**
    Direct zero-`sorry` CashVM bytecode certification of the top-level Input 0 verifier
    orchestrator in shipped `minivm-v2/code/blob1.hex`. Whenever `MiniVmRoleHeadValid tx pub96 prog320 phead shared w`
    holds, `mv2FnBody_60` runs to completion in finite CashVM steps with output stack
    `[encodeScriptNum 1]`, unmodified `altStack`, and unmodified `fnTable`! -/
theorem cert_mv2_fn60_ROLE_HEAD
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasMiniVmV2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (pub96 prog320 phead shared : ByteArray) (w : MiniVmRoleHeadWitness) (alt : List ByteArray)
    (hvalid : MiniVmRoleHeadValid tx pub96 prog320 phead shared w) :
    ∃ cost, RunsTo cost
      { ops := mv2FnOps_60, ip := 0, codeSep := cs,
        stack := [shared, phead, prog320, pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_60, ip := mv2FnOps_60.size, codeSep := cs,
        stack := [encodeScriptNum 1], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  rcases hvalid with
    ⟨hpubSz, hprogSz, hprogHash, hprogCan, hstCan, hpheadEq,
     hrt0Sz, hg0Sz, houterSz, hgShSz, hshSz, haFinSz, hqNoSz,
     hksLen, hdeg8Len, hshLen, hw0Len, hwFinLen,
     houtPos, houtLt, houtOk, houtTotSz,
     hin0, hin0Ge, hin0Le, hin1, hin1Ge, hin1Le, hin1Tag, hin1Aux,
     haccAlpha, hokZc, haccEtaZc, hg0Can, hokDeg8, houterCan, hairC, hbindZc,
     haccBetaSh, haccEtaSh, hgShCan, hokShift, hsh0C, hsh1C, hbindSh,
     haccGamma, haccEta, hokW0, hokWFin, hpow,
     hsharedEq, hmLt, hqBlobSz, hposBlobSz, hsqzQ, haFinIn0Can, hmleEq, hw0C, hfinBind⟩
  let st0 := miniVmRoleHeadInitSt tx pub96
  let st1 := obsSpec st0 w.rt0
  let st1' := obsSpec st1 w.g0
  let st2 := (sqzEfIter w.kAlpha st1').1
  let alpha := (sqzEfIter w.kAlpha st1').2
  let st3 := (sqzEfVec w.ksZc st2 ByteArray.empty).2.1.1
  let zcR6 := (sqzEfVec w.ksZc st2 ByteArray.empty).2.1.2
  let st4 := (sqzEfIter w.kEtaZc st3).1
  let etaZc := (sqzEfIter w.kEtaZc st3).2
  let clZc0 := EF3.mul etaZc (decodeEF3_24 w.g0)
  let st5 := (scDeg8Spec w.wsDeg8 st4 clZc0 ByteArray.empty).2.1.1
  let clZc1 := (scDeg8Spec w.wsDeg8 st4 clZc0 ByteArray.empty).2.1.2.1
  let rx1 := (scDeg8Spec w.wsDeg8 st4 clZc0 ByteArray.empty).2.1.2.2
  let st6 := obsSpec st5 w.outerEvals
  let st6' := obsSpec st6 w.gSh
  let st7 := (sqzEfIter w.kBetaSh st6').1
  let betaSh := (sqzEfIter w.kBetaSh st6').2
  let st8 := (sqzEfIter w.kEtaSh st7).1
  let etaSh := (sqzEfIter w.kEtaSh st7).2
  let nextEvals := ((List.range 11).map (fun i =>
    decodeEF3_24 (w.outerEvals.extract (768 + 24 * i) (768 + 24 * (i + 1))))).reverse
  let clSh0 := EF3.add (EF3.horner betaSh nextEvals) (EF3.mul etaSh (decodeEF3_24 w.gSh))
  let st9 := (scDeg2Run 0 w.wsShift st8 clSh0 ByteArray.empty).2.1.1
  let clSh1 := (scDeg2Run 0 w.wsShift st8 clSh0 ByteArray.empty).2.1.2.1
  let ry1 := (scDeg2Run 0 w.wsShift st8 clSh0 ByteArray.empty).2.1.2.2
  let st10 := obsSpec st9 w.shEvals
  let st11 := (sqzEfIter w.kGamma st10).1
  let gamma := (sqzEfIter w.kGamma st10).2
  let st12 := (sqzEfIter w.kEta st11).1
  let eta := (sqzEfIter w.kEta st11).2
  let traceEvals := ((List.range 32).map (fun i =>
    decodeEF3_24 (w.outerEvals.extract (24 * i) (24 * (i + 1))))).reverse
  let hornerTr := EF3.horner gamma traceEvals
  let sh0 := decodeEF3_24 (w.shEvals.extract 0 24)
  let sh1 := decodeEF3_24 (w.shEvals.extract 24 48)
  let outer43 := decodeEF3_24 (w.outerEvals.extract 1032 1056)
  let clW0 := roleHeadWhirClaim hornerTr sh0 (decodeEF3_24 w.g0) outer43 (decodeEF3_24 w.gSh) sh1 eta
  let st13 := (scDeg2Run 32 w.wsWhir0 st12 clW0 ByteArray.empty).2.1.1
  let clW1 := (scDeg2Run 32 w.wsWhir0 st12 clW0 ByteArray.empty).2.1.2.1
  let alphas0 := (scDeg2Run 32 w.wsWhir0 st12 clW0 ByteArray.empty).2.1.2.2
  let st14 := obsSpec st13 w.aFinal
  let st15 := (scDeg2Run 0 w.wsWhirFin st14 clW1 ByteArray.empty).2.1.1
  let clFin := (scDeg2Run 0 w.wsWhirFin st14 clW1 ByteArray.empty).2.1.2.1
  let alphaFin := (scDeg2Run 0 w.wsWhirFin st14 clW1 ByteArray.empty).2.1.2.2
  let st16 := chkPowNext st15 w.qNonce8
  have hst0Sz : st0.size = 32 := sha256_size _
  have hst6Sz : st6.size = 32 := sha256_size _
  have hst10Sz : st10.size = 32 := sha256_size _
  have hst12Sz : st12.size = 32 := mrh_sqzEfIter_st_size w.kEta st11
  have hetaZcC : etaZc.canonical := sqzEfIter_canonical w.kEtaZc st3 haccEtaZc
  have hetaShC : etaSh.canonical := sqzEfIter_canonical w.kEtaSh st7 haccEtaSh
  have hgammaC : gamma.canonical := sqzEfIter_canonical w.kGamma st10 haccGamma
  have hetaC : eta.canonical := sqzEfIter_canonical w.kEta st11 haccEta
  have hksNe : w.ksZc ≠ [] := by intro h; rw [h] at hksLen; simp at hksLen
  have hdeg8Ne : w.wsDeg8 ≠ [] := by intro h; rw [h] at hdeg8Len; simp at hdeg8Len
  have hshNe : w.wsShift ≠ [] := by intro h; rw [h] at hshLen; simp at hshLen
  have hw0Ne : w.wsWhir0 ≠ [] := by intro h; rw [h] at hw0Len; simp at hw0Len
  have hwFinNe : w.wsWhirFin ≠ [] := by intro h; rw [h] at hwFinLen; simp at hwFinLen
  have hEmptyCan : ∀ i, 24 * (i + 1) ≤ ByteArray.empty.size → (decodeEF3_24 (ByteArray.empty.extract (24 * i) (24 * (i + 1)))).canonical :=
    fun _ hi => by simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity] at hi; omega
  have hEmptyMod : ByteArray.empty.size % 24 = 0 := by simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity]
  have hZcP := mrh_sqzEfVec_props w.ksZc st2 ByteArray.empty hokZc hEmptyCan hEmptyMod
  have hst3Sz : st3.size = 32 := hZcP.1 hksNe
  have hzcSz : zcR6.size = 144 := by have h := hZcP.2.1; simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity, hksLen] at h; exact h
  have hzcCan : ∀ i < 6, (decodeEF3_24 (zcR6.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => hZcP.2.2 i (by rw [hzcSz]; omega)
  have hDeg8P := mrh_scDeg8Spec_props w.wsDeg8 st4 clZc0 ByteArray.empty hokDeg8 hEmptyCan hEmptyMod
  have hclZc1C : clZc1.canonical := (hDeg8P.1 hdeg8Ne).2
  have hdeg8StrSz : (scDeg8Stream w.wsDeg8).size = 1344 := by rw [hDeg8P.2.1, hdeg8Len]
  have hrxSz : rx1.size = 168 := by have h := hDeg8P.2.2.1; simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity, hdeg8Len] at h; exact h
  have hrxCan : ∀ i < 7, (decodeEF3_24 (rx1.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => hDeg8P.2.2.2 i (by rw [hrxSz]; omega)
  have hShP := mrh_scDeg2Run_props 0 w.wsShift st8 clSh0 ByteArray.empty hokShift hEmptyCan hEmptyMod
  have hclSh1C : clSh1.canonical := (hShP.1 hshNe).2
  have hshStrSz : (scDeg2Stream 0 w.wsShift).size = 336 := by rw [hShP.2.1, hshLen]; decide
  have hrySz : ry1.size = 168 := by have h := hShP.2.2.1; simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity, hshLen] at h; exact h
  have hryCan : ∀ i < 7, (decodeEF3_24 (ry1.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => hShP.2.2.2 i (by rw [hrySz]; omega)
  have hW0P := mrh_scDeg2Run_props 32 w.wsWhir0 st12 clW0 ByteArray.empty hokW0 hEmptyCan hEmptyMod
  have hw0StrSz : (scDeg2Stream 32 w.wsWhir0).size = 336 := by rw [hW0P.2.1, hw0Len]; decide
  have hal0Sz : alphas0.size = 144 := by have h := hW0P.2.2.1; simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity, hw0Len] at h; exact h
  have hWFinP := mrh_scDeg2Run_props 0 w.wsWhirFin st14 clW1 ByteArray.empty hokWFin hEmptyCan hEmptyMod
  have hclFinC : clFin.canonical := (hWFinP.1 hwFinNe).2
  have hwFinStrSz : (scDeg2Stream 0 w.wsWhirFin).size = 336 := by rw [hWFinP.2.1, hwFinLen]; decide
  have halFinSz : alphaFin.size = 168 := by have h := hWFinP.2.2.1; simp [ByteArray.size, ByteArray.empty, ByteArray.emptyWithCapacity, hwFinLen] at h; exact h
  have halFinCan : ∀ i < 7, (decodeEF3_24 (alphaFin.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => hWFinP.2.2.2 i (by rw [halFinSz]; omega)
  let pRem7 := scDeg2Stream 32 w.wsWhir0 ++ (w.aFinal ++ (scDeg2Stream 0 w.wsWhirFin ++ w.qNonce8))
  let pRem4 := w.gSh ++ (scDeg2Stream 0 w.wsShift ++ (w.shEvals ++ pRem7))
  let pRem2 := scDeg8Stream w.wsDeg8 ++ (w.outerEvals ++ pRem4)
  have hpheadReassoc : phead = w.rt0 ++ w.g0 ++ pRem2 := by
    rw [hpheadEq]; unfold miniVmRoleHeadPhead; dsimp only [pRem2, pRem4, pRem7]; simp only [mrh_ba_append_assoc]
  have hp4Le : pRem4.size ≤ 10000 := by
    dsimp only [pRem4, pRem7]; repeat rw [mrh_ba_size_append]
    rw [hgShSz, hshStrSz, hshSz, hw0StrSz, haFinSz, hwFinStrSz, hqNoSz]; decide
  have hp2Le : (w.g0 ++ pRem2).size ≤ 10000 := by
    dsimp only [pRem2, pRem4, pRem7]; repeat rw [mrh_ba_size_append]
    rw [hg0Sz, hdeg8StrSz, houterSz, hgShSz, hshStrSz, hshSz, hw0StrSz, haFinSz, hwFinStrSz, hqNoSz]; decide
  have hpheadSz : phead.size = 6616 := by
    rw [hpheadReassoc]; dsimp only [pRem2, pRem4, pRem7]; repeat rw [mrh_ba_size_append]
    rw [hrt0Sz, hg0Sz, hdeg8StrSz, houterSz, hgShSz, hshStrSz, hshSz, hw0StrSz, haFinSz, hwFinStrSz, hqNoSz]
  have hsharedReassoc : shared =
      ((((((((w.rt0 ++ alphas0) ++ alphaFin) ++ rx1) ++ ry1) ++ encodeEF3_24 alpha) ++
        encodeEF3_24 gamma) ++ encodeEF3_24 betaSh) ++ encodeEF3_24 eta) ++
      ((ByteArray.mk #[UInt8.ofNat w.m] ++ w.qBlob) ++ w.posBlob) := by
    have hre : ∀ a b c d : ByteArray, ((a ++ b) ++ c) ++ d = a ++ ((b ++ c) ++ d) := fun a b c d => by
      rw [mrh_ba_append_assoc, mrh_ba_append_assoc, mrh_ba_append_assoc]
    exact hsharedEq.trans (hre _ _ _ _)
  have hP1 := mv2_fn60_phase1 tx idx cfg fn hcfg htbl cs ctrl hact shared phead prog320 pub96 alt
    hpubSz hprogSz hprogHash hprogCan hstCan hpheadSz
  have hP2 := mv2_fn60_phase2 tx idx cfg fn hcfg cs ctrl hact shared phead pub96 alt hpubSz houtPos houtLt houtOk houtTotSz
  have hP3 := mv2_fn60_phase3 tx idx cfg fn hcfg htbl cs ctrl hact st0 w.rt0 w.g0 pRem2 shared pub96 alt w.kAlpha w.ksZc
    hst0Sz hrt0Sz hg0Sz hp2Le hksLen haccAlpha hokZc
  have ⟨_, hP4⟩ := mv2_fn60_phase4 tx idx cfg fn hcfg htbl cs ctrl hact st3 w.outerEvals pRem4 w.g0 w.rt0 shared pub96
    (zcR6 :: encodeEF3_24 alpha :: alt) w.kEtaZc w.wsDeg8 hst3Sz hg0Sz hg0Can houterSz hdeg8Len haccEtaZc hokDeg8
  have hP5 := mv2_fn60_phase5 tx idx cfg fn hcfg htbl cs ctrl hact st6 pRem4 w.outerEvals rx1 w.g0 w.rt0 shared pub96 zcR6
    etaZc clZc1 w.inp1 w.aux48 (encodeEF3_24 alpha :: alt)
    houterSz houterCan hzcSz hzcCan hrxSz hrxCan hetaZcC hclZc1C hin1 hin1Ge hin1Le hin1Tag hin1Aux hairC hbindZc
  have hP6 := mv2_fn60_phase6 tx idx cfg fn hcfg htbl cs ctrl hact st6 w.gSh w.shEvals pRem7 w.outerEvals rx1 w.g0 w.rt0 shared pub96
    (encodeEF3_24 alpha :: alt) w.kBetaSh w.kEtaSh w.wsShift
    hst6Sz hgShSz hgShCan hshSz houterSz hp4Le houterCan hshLen haccBetaSh haccEtaSh hokShift
  have hP7 := mv2_fn60_phase7 tx idx cfg fn hcfg htbl cs ctrl hact st10 pRem7 w.shEvals ry1 w.gSh w.outerEvals rx1 w.g0 w.rt0 shared pub96
    etaSh clSh1 (encodeEF3_24 betaSh :: encodeEF3_24 alpha :: alt) w.kGamma w.kEta
    hst10Sz hshSz hrxSz hrySz hrxCan hryCan hsh0C hsh1C hetaShC hclSh1C hbindSh haccGamma haccEta
  have hP8 := mv2_fn60_phase8 tx idx cfg fn hcfg htbl cs ctrl hact st12 pRem7 w.shEvals ry1 w.gSh w.outerEvals rx1 w.g0 w.rt0 shared pub96
    gamma eta (encodeEF3_24 betaSh :: encodeEF3_24 alpha :: alt)
    hshSz hgShSz hg0Sz houterSz houterCan hsh0C hsh1C hgShCan hg0Can hgammaC hetaC
  have hP9 := mv2_fn60_phase9 tx idx cfg fn hcfg htbl cs ctrl hact clW0 st12 w.aFinal w.qNonce8 ry1 rx1 w.rt0 shared pub96
    (encodeEF3_24 eta :: encodeEF3_24 gamma :: encodeEF3_24 betaSh :: encodeEF3_24 alpha :: alt)
    w.wsWhir0 w.wsWhirFin (mrh_ef3_add_canon _ _) hst12Sz haFinSz hqNoSz hw0Len hwFinLen hokW0 hokWFin hpow
  have hP10 := mv2_fn60_phase10 tx idx cfg fn hcfg cs ctrl hact
    (encodeEF3_24 alpha) (encodeEF3_24 betaSh) (encodeEF3_24 gamma) (encodeEF3_24 eta)
    st16 alphaFin (encodeScriptNum clFin.c2) (encodeScriptNum clFin.c1) (encodeScriptNum clFin.c0)
    alphas0 ry1 rx1 w.rt0 shared ((ByteArray.mk #[UInt8.ofNat w.m] ++ w.qBlob) ++ w.posBlob) pub96 alt
    (mrh_encodeEF3_24_size alpha) (mrh_encodeEF3_24_size betaSh) (mrh_encodeEF3_24_size gamma) (mrh_encodeEF3_24_size eta)
    hrt0Sz hal0Sz halFinSz hrxSz hrySz hsharedReassoc
  have hP11 := mv2_fn60_phase11 tx idx cfg fn hcfg htbl cs ctrl hact
    (encodeEF3_24 alpha) (encodeEF3_24 betaSh) (encodeEF3_24 gamma) (encodeEF3_24 eta) st16
    [alphaFin, encodeScriptNum clFin.c2, encodeScriptNum clFin.c1, encodeScriptNum clFin.c0, alphas0, ry1, rx1, w.rt0, shared, pub96]
    w.m w.qBlob w.posBlob alt hmLt hqBlobSz hposBlobSz hsqzQ
  have ⟨_, hP12⟩ := mv2_fn60_phase12 tx idx cfg fn hcfg htbl cs ctrl hact
    (encodeEF3_24 alpha) (encodeEF3_24 betaSh) (encodeEF3_24 gamma) (encodeEF3_24 eta)
    st16 alphaFin alphas0 ry1 rx1 w.rt0 shared pub96 clFin w.mleVal w.inp0 w.inp1 w.aux48 alt
    halFinSz halFinCan hclFinC hin0 hin0Ge hin0Le hin1 hin1Ge hin1Le hin1Tag hin1Aux haFinIn0Can hmleEq hw0C hfinBind
  rw [← hpheadReassoc] at hP3
  rw [mv2FnOps_60_size]
  exact ⟨_, runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hP1 hP2) hP3) hP4) hP5) hP6) hP7) hP8) hP9) hP10) hP11) hP12⟩

end CashVM.MiniVmV2Cert
