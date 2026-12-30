import CashVM.HoareStep
import CashVM.WhirD13Cert
import CashVM.WhirD13V2Spec
import CashVM.WhirD13V2CertSmall
import CashVM.WhirD13V2CertEqMle
import CashVM.WhirD13V2CertMleSqz
import CashVM.WhirD13V2CertWhirCore

/-!
# CashVM.WhirD13V2CertRoleHead

Direct zero-`sorry` Lean 4 bytecode certification of the top-level `ROLE_HEAD`
orchestrator (`v2FnBody_60`, 600 B, 460 ops, 5 loops, 0 ifs) extracted directly
from the shipped `9,528`-byte `whir-m1-d13-v2/code/blob1.hex`:

1. Input validation (`DEPTH = 3`, `pub.size = 32` with 4 canonical `< P` limbs, `phead.size = 6640`)
2. Exact BCH-2026 transaction output commitment (`CTX` loop + `ctxHashToLanes32`) &
   domain-separated SHA-256 Fiat-Shamir transcript initialization (`INIT_ST || 0x00 || ROOT_BYTES || pub || ctxLanes`)
3. Degree-8 AIR zero-check sumcheck (`SC_DEG8`, 7 rounds), 45-element `outerEvals` canonical check,
   `EVAL_EQ` × cross-input `AUX48[0..24]` (`AIR_V`) final binding
4. Cyclic shift sumcheck (`SC_DEG2`, 7 rounds), 12-element next-row Horner combination,
   `EVAL_SHIFT_T` final binding
5. 32-element trace Horner + `eta`-combination, WHIR Round 0 `SC_DEG2` (6 rounds, 27-bit fold PoW),
   `a_final` observation (`3,072 B`), WHIR Final `SC_DEG2` (7 rounds), 28-bit query PoW (`CHK_POW`),
   and exact `phead` exhaustion check
6. Exact `776 B` `shared` transcript concatenation check & `SQZ_Q_VERIFY(17, 2^19)` deduplicated
   query index verification
7. Cross-input `a_final` read (`READ_HEAD_EVAL_SLICE`), `EVAL_FINAL_MLE` × cross-input `AUX48[24..48]` (`W0_V`)
   final claim verification, full stack drain, and acceptance (`push 1`)!

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**, **ZERO warnings**.
-/

namespace CashVM.WhirD13V2Spec

open CashVM
open CashVM.WhirLayer2
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert

/-! ## 10. `ROLE_HEAD` (`fn 60`) Mathematical Specification -/

/-- Exact 32-byte domain-separated SHA-256 initial state (`sha256(domainHeader(cfg))`) embedded in `v2FnBody_60`. -/
def v2InitStBytes : ByteArray := ByteArray.mk #[
  0xc8, 0xee, 0xbe, 0xbf, 0x4c, 0x10, 0x4f, 0x96, 0x39, 0x62, 0x5e, 0xcb, 0x40, 0x5e, 0x85, 0xdd,
  0xbb, 0x4d, 0x1b, 0xde, 0x6f, 0xbb, 0x93, 0x24, 0x6a, 0x97, 0x7c, 0xe9, 0xa5, 0xe3, 0x93, 0xef
]

/-- Exact 32-byte committed Poseidon2 Merkle root (`ROOT_BYTES`) embedded in `v2FnBody_60`. -/
def v2RootBytes : ByteArray := ByteArray.mk #[
  0x24, 0x97, 0x55, 0x08, 0x83, 0x3b, 0x89, 0x32, 0x0f, 0x7b, 0x8a, 0x2a, 0x70, 0x86, 0xbb, 0xca,
  0x90, 0xba, 0x9e, 0xfe, 0x3f, 0xd0, 0x71, 0xd9, 0x56, 0x12, 0x64, 0x23, 0xf7, 0xa9, 0x2e, 0xb7
]

/-- Pack 32-byte `ctxHash` into 4 canonical 56-bit Goldilocks field limbs (`7 B || 0x00` × 4). -/
def ctxHashToLanes32 (h : ByteArray) : ByteArray :=
  (h.extract 0 7 ++ ByteArray.mk #[0x00]) ++
  ((h.extract 7 14 ++ ByteArray.mk #[0x00]) ++
   ((h.extract 14 21 ++ ByteArray.mk #[0x00]) ++
    (h.extract 21 28 ++ ByteArray.mk #[0x00])))

/-- Squeeze a vector of `EF3` challenges from Fiat-Shamir state `st`, accumulating packed 24B encodings. -/
def sqzEfVec : List Nat → ByteArray → ByteArray → Prop × (ByteArray × ByteArray) × Nat
  | [], st, acc => (True, (st, acc), 0)
  | k :: ks, st, acc =>
    let (st1, r) := sqzEfIter k st
    let acc1 := acc ++ encodeEF3_24 r
    let (okRest, res, cRest) := sqzEfVec ks st1 acc1
    (SqzAcceptsAt k st ∧ acc1.size ≤ 10000 ∧ okRest, res, (35 + 39 * (k + 1)) + cRest)

/-- Witness bundle for a valid `ROLE_HEAD` (`fn 60`) verification transcript. -/
structure RoleHeadWitness where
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

/-- Reconstructed `6,640`-byte `phead` proof payload consumed sequentially by `ROLE_HEAD`. -/
def roleHeadPhead (w : RoleHeadWitness) : ByteArray :=
  w.rt0 ++ w.g0 ++ scDeg8Stream w.wsDeg8 ++ w.outerEvals ++ w.gSh ++
  scDeg2Stream 0 w.wsShift ++ w.shEvals ++ scDeg2Stream 32 w.wsWhir0 ++
  w.aFinal ++ scDeg2Stream 0 w.wsWhirFin ++ w.qNonce8

/-- Initial Fiat-Shamir transcript state `st0` bound to `INIT_ST`, `ROOT_BYTES`, `pub`, and `tx.outputs`. -/
def roleHeadInitSt (tx : Tx) (pub : ByteArray) : ByteArray :=
  let ctxLanes := ctxHashToLanes32 (Sha256.sha256 (serializeOutputsVm tx.outputs))
  Sha256.sha256 ((((v2InitStBytes ++ ByteArray.mk #[0x00]) ++ v2RootBytes) ++ pub) ++ ctxLanes)

/-- Exact algebraic WHIR `eta`-combination of trace Horner eval and auxiliary evaluations. -/
def roleHeadWhirClaim (hornerTr sh0 g0 outer44 gSh sh1 eta : EF3) : EF3 :=
  let c1 := EF3.add (EF3.mul sh1 eta) gSh
  let c2 := EF3.add (EF3.mul c1 eta) outer44
  let c3 := EF3.add (EF3.mul c2 eta) g0
  let c4 := EF3.add (EF3.mul c3 eta) sh0
  EF3.add hornerTr (EF3.mul eta c4)

/-- Complete mathematical validity predicate `RoleHeadValid tx pub phead shared w` capturing
    every cryptographic check enforced by `v2FnBody_60` (`ROLE_HEAD`). -/
def RoleHeadValid (tx : Tx) (pub phead shared : ByteArray) (w : RoleHeadWitness) : Prop :=
  -- 1. Input public limbs & proof container sizes
  pub.size = 32 ∧
  (∀ i < 4, FpCanon (Int.ofNat (decodeNatLE (pub.extract (8 * i) (8 * (i + 1))).data.toList))) ∧
  phead = roleHeadPhead w ∧
  w.rt0.size = 32 ∧ w.g0.size = 24 ∧ w.outerEvals.size = 1080 ∧
  w.gSh.size = 24 ∧ w.shEvals.size = 48 ∧ w.aFinal.size = 3072 ∧ w.qNonce8.size = 8 ∧
  w.ksZc.length = 5 ∧ w.wsDeg8.length = 7 ∧ w.wsShift.length = 7 ∧
  w.wsWhir0.length = 6 ∧ w.wsWhirFin.length = 7 ∧
  -- 2. Transaction outputs & cross-input commitments
  1 ≤ tx.outputs.size ∧ tx.outputs.size < 100000 ∧
  (∀ k : Nat, (hk : k < tx.outputs.size) → OkCtxOutput (tx.outputs[k]'hk)) ∧
  (serializeOutputsVm tx.outputs).size ≤ 10000 ∧
  tx.inputs[0]? = some w.inp0 ∧
  6332 ≤ w.inp0.unlockingBytecode.size ∧ w.inp0.unlockingBytecode.size ≤ 10000 ∧
  tx.inputs[1]? = some w.inp1 ∧
  9580 ≤ w.inp1.unlockingBytecode.size ∧ w.inp1.unlockingBytecode.size ≤ 10000 ∧
  w.inp1.unlockingBytecode.extract 9531 9532 = ByteArray.mk #[0x30] ∧
  w.inp1.unlockingBytecode.extract 9532 9580 = w.aux48 ∧
  -- 3. Transcript progression & degree-8 AIR zero-check sumcheck
  let st0 := roleHeadInitSt tx pub
  let st1 := obsSpec st0 w.rt0
  let st1' := obsSpec st1 w.g0
  let (st2, alpha) := sqzEfIter w.kAlpha st1'
  let (okZc, (st3, zcR5), _) := sqzEfVec w.ksZc st2 ByteArray.empty
  let (st4, etaZc) := sqzEfIter w.kEtaZc st3
  let g0Val := decodeEF3_24 w.g0
  let clZc0 := EF3.mul etaZc g0Val
  let (okDeg8, (st5, clZc1, rx1), _) := scDeg8Spec w.wsDeg8 st4 clZc0 ByteArray.empty
  let st6 := obsSpec st5 w.outerEvals
  let eqVal := CashVM.WhirD13V2Cert.eqFoldSpec
    (EF3.eqFactor (decodeEF3_24 (zcR5.extract 0 24)) (decodeEF3_24 (rx1.extract 0 24)))
    [(zcR5.extract 24 48, rx1.extract 24 48), (zcR5.extract 48 72, rx1.extract 48 72),
     (zcR5.extract 72 96, rx1.extract 72 96), (zcR5.extract 96 120, rx1.extract 96 120)]
  let airV := decodeEF3_24 (w.aux48.extract 0 24)
  let outer44 := decodeEF3_24 (w.outerEvals.extract 1056 1080)
  -- 4. Shift sumcheck
  let st6' := obsSpec st6 w.gSh
  let (st7, betaSh) := sqzEfIter w.kBetaSh st6'
  let (st8, etaSh) := sqzEfIter w.kEtaSh st7
  let nextEvals := ((List.range 12).map (fun i =>
    decodeEF3_24 (w.outerEvals.extract (768 + 24 * i) (768 + 24 * (i + 1))))).reverse
  let gShVal := decodeEF3_24 w.gSh
  let clSh0 := EF3.add (EF3.horner betaSh nextEvals) (EF3.mul etaSh gShVal)
  let (okShift, (st9, clSh1, ry1), _) := scDeg2Run 0 w.wsShift st8 clSh0 ByteArray.empty
  let st10 := obsSpec st9 w.shEvals
  let shiftT := evalShiftTSpec rx1 ry1
  let sh0 := decodeEF3_24 (w.shEvals.extract 0 24)
  let sh1 := decodeEF3_24 (w.shEvals.extract 24 48)
  -- 5. WHIR Round 0 + Final sumcheck + Query PoW
  let (st11, gamma) := sqzEfIter w.kGamma st10
  let (st12, eta) := sqzEfIter w.kEta st11
  let traceEvals := ((List.range 32).map (fun i =>
    decodeEF3_24 (w.outerEvals.extract (24 * i) (24 * (i + 1))))).reverse
  let clW0 := roleHeadWhirClaim (EF3.horner gamma traceEvals) sh0 g0Val outer44 gShVal sh1 eta
  let (okWhir0, (st13, clW1, alphas0), _) := scDeg2Run 32 w.wsWhir0 st12 clW0 ByteArray.empty
  let st14 := obsSpec st13 w.aFinal
  let (okWhirFin, (st15, clFin, alphaFin), _) := scDeg2Run 0 w.wsWhirFin st14 clW1 ByteArray.empty
  let st16 := chkPowNext st15 w.qNonce8
  -- 6. Canonical `shared` transcript prefix (776 B) & query payload
  let sharedPref :=
    (((((((w.rt0 ++ alphas0) ++ alphaFin) ++ rx1) ++ ry1) ++ encodeEF3_24 alpha) ++
      encodeEF3_24 gamma) ++ encodeEF3_24 betaSh) ++ encodeEF3_24 eta
  let aFinalIn0 := w.inp0.unlockingBytecode.extract 3260 6332
  let w0V := decodeEF3_24 (w.aux48.extract 24 48)
  -- Conjunction of all cryptographic checks
  SqzAcceptsAt w.kAlpha st1' ∧
  okZc ∧
  SqzAcceptsAt w.kEtaZc st3 ∧
  g0Val.canonical ∧
  okDeg8 ∧
  (∀ i < 45, (decodeEF3_24 (w.outerEvals.extract (24 * i) (24 * (i + 1)))).canonical) ∧
  airV.canonical ∧
  EF3.add (EF3.mul eqVal airV) (EF3.mul etaZc outer44) = clZc1 ∧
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

/-- Exact CashVM step cost of `v2FnBody_60` (`ROLE_HEAD`) as a closed-form function of
    `tx.outputs.size`, Fiat-Shamir squeeze counts, sumcheck costs, and deduplicated query count `m`. -/
def roleHeadCost (tx : Tx) (pub : ByteArray) (w : RoleHeadWitness) : Nat :=
  let st0 := roleHeadInitSt tx pub
  let st1 := obsSpec st0 w.rt0
  let st1' := obsSpec st1 w.g0
  let r2 := sqzEfIter w.kAlpha st1'
  let r3 := sqzEfVec w.ksZc r2.1 ByteArray.empty
  let r4 := sqzEfIter w.kEtaZc r3.2.1.1
  let clZc0 := EF3.mul r4.2 (decodeEF3_24 w.g0)
  let r5 := scDeg8Spec w.wsDeg8 r4.1 clZc0 ByteArray.empty
  let st6 := obsSpec r5.2.1.1 w.outerEvals
  let st6' := obsSpec st6 w.gSh
  let r7 := sqzEfIter w.kBetaSh st6'
  let r8 := sqzEfIter w.kEtaSh r7.1
  let nextEvals := ((List.range 12).map (fun i =>
    decodeEF3_24 (w.outerEvals.extract (768 + 24 * i) (768 + 24 * (i + 1))))).reverse
  let clSh0 := EF3.add (EF3.horner r7.2 nextEvals) (EF3.mul r8.2 (decodeEF3_24 w.gSh))
  let r9 := scDeg2Run 0 w.wsShift r8.1 clSh0 ByteArray.empty
  let st10 := obsSpec r9.2.1.1 w.shEvals
  let r11 := sqzEfIter w.kGamma st10
  let r12 := sqzEfIter w.kEta r11.1
  let traceEvals := ((List.range 32).map (fun i =>
    decodeEF3_24 (w.outerEvals.extract (24 * i) (24 * (i + 1))))).reverse
  let sh0 := decodeEF3_24 (w.shEvals.extract 0 24)
  let sh1 := decodeEF3_24 (w.shEvals.extract 24 48)
  let clW0 := roleHeadWhirClaim (EF3.horner r11.2 traceEvals) sh0 (decodeEF3_24 w.g0)
    (decodeEF3_24 (w.outerEvals.extract 1056 1080)) (decodeEF3_24 w.gSh) sh1 r12.2
  let r13 := scDeg2Run 32 w.wsWhir0 r12.1 clW0 ByteArray.empty
  let st14 := obsSpec r13.2.1.1 w.aFinal
  let r15 := scDeg2Run 0 w.wsWhirFin st14 r13.2.1.2.1 ByteArray.empty
  96 + (47 + 43 * tx.outputs.size) +
  (64 + 39 * (w.kAlpha + 1) + r3.2.2) +
  (152 + 39 * (w.kEtaZc + 1) + r5.2.2) +
  2826 +
  (1188 + 39 * (w.kBetaSh + 1) + 39 * (w.kEtaSh + 1) + r9.2.2) +
  (5134 + 39 * (w.kGamma + 1) + 39 * (w.kEta + 1)) +
  2918 +
  (106 + r13.2.2 + r15.2.2) +
  36 +
  (1176 + 15 * w.m) +
  10020

end CashVM.WhirD13V2Spec

namespace CashVM.WhirD13V2Cert

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes
open CashVM.WhirD13V2Spec

/-! ## Section 1: Chunked `v2FnOps_60` & Pure-Kernel `decode_v2FnBody_60` -/

-- Chunk 0: ops 0..24 (25 ops), bytes 0..28 (29 B)
def v2FnOps_60_c0 : Array Opcode := #[
  .opDepth, .opSmallInt 3, .opNumEqualVerify, .opSmallInt 2,
  .opPick, .opSize, .push (.direct 1) (ByteArray.mk #[0x20]), .opNumEqualVerify,
  .opBegin, .opSmallInt 8, .opSplit, .opSwap,
  .push (.direct 1) (ByteArray.mk #[0x60]), .opInvoke, .opDrop, .opSize,
  .opNot, .opUntil, .opDrop, .opSmallInt 1,
  .opPick, .opSize, .opNip, .push (.direct 2) (ByteArray.mk #[0xf0, 0x19]),
  .opNumEqualVerify
]
private def v2FnBytes_60_c0 : List UInt8 := [0x74, 0x53, 0x9d, 0x52, 0x79, 0x82, 0x01, 0x20, 0x9d, 0x65, 0x58, 0x7f, 0x7c, 0x01, 0x60, 0x8a, 0x75, 0x82, 0x91, 0x66, 0x75, 0x51, 0x79, 0x82, 0x77, 0x02, 0xf0, 0x19, 0x9d]

-- Chunk 1: ops 25..56 (32 ops), bytes 29..60 (32 B)
private def v2FnOps_60_c1 : Array Opcode := #[
  .opTxOutputCount, .opDup, .opSmallInt 4, .opNum2Bin,
  .opSwap, .push .op0 ByteArray.empty, .opBegin, .opDup,
  .opOutputValue, .opSmallInt 8, .opNum2Bin, .opOver,
  .opOutputTokenCategory, .opSize, .opSmallInt 1, .opNum2Bin,
  .opSwap, .opCat, .opCat, .opOver,
  .opOutputTokenCommitment, .opSize, .opSmallInt 2, .opNum2Bin,
  .opSwap, .opCat, .opCat, .opOver,
  .opOutputTokenAmount, .opSmallInt 8, .opNum2Bin, .opCat
]
private def v2FnBytes_60_c1 : List UInt8 := [0xc4, 0x76, 0x54, 0x80, 0x7c, 0x00, 0x65, 0x76, 0xcc, 0x58, 0x80, 0x78, 0xd1, 0x82, 0x51, 0x80, 0x7c, 0x7e, 0x7e, 0x78, 0xd2, 0x82, 0x52, 0x80, 0x7c, 0x7e, 0x7e, 0x78, 0xd3, 0x58, 0x80, 0x7e]

-- Chunk 2: ops 57..77 (21 ops), bytes 61..81 (21 B)
private def v2FnOps_60_c2 : Array Opcode := #[
  .opOver, .opOutputBytecode, .opSize, .opSmallInt 4,
  .opNum2Bin, .opSwap, .opCat, .opCat,
  .opSmallInt 3, .opRoll, .opSwap, .opCat,
  .opRot, .opRot, .op1Add, .op2Dup,
  .opNumEqual, .opUntil, .opDrop, .opDrop,
  .opSha256
]
private def v2FnBytes_60_c2 : List UInt8 := [0x78, 0xcd, 0x82, 0x54, 0x80, 0x7c, 0x7e, 0x7e, 0x53, 0x7a, 0x7c, 0x7e, 0x7b, 0x7b, 0x8b, 0x6e, 0x9c, 0x66, 0x75, 0x75, 0xa8]

-- Chunk 3: ops 78..114 (37 ops), bytes 82..187 (106 B)
private def v2FnOps_60_c3 : Array Opcode := #[
  .opSmallInt 7, .opSplit, .opSmallInt 7, .opSplit,
  .opSmallInt 7, .opSplit, .opSmallInt 7, .opSplit,
  .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap,
  .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .opCat,
  .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap,
  .opCat, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat,
  .opSwap, .opCat, .push (.direct 32) v2InitStBytes, .push (.direct 1) (ByteArray.mk #[0x00]),
  .opCat, .push (.direct 32) v2RootBytes, .opCat, .opSmallInt 4,
  .opPick, .opCat, .opSwap, .opCat,
  .opSha256
]
private def v2FnBytes_60_c3 : List UInt8 := [0x57, 0x7f, 0x57, 0x7f, 0x57, 0x7f, 0x57, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x7c, 0x01, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x01, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x01, 0x00, 0x7e, 0x7c, 0x7e, 0x20, 0xc8, 0xee, 0xbe, 0xbf, 0x4c, 0x10, 0x4f, 0x96, 0x39, 0x62, 0x5e, 0xcb, 0x40, 0x5e, 0x85, 0xdd, 0xbb, 0x4d, 0x1b, 0xde, 0x6f, 0xbb, 0x93, 0x24, 0x6a, 0x97, 0x7c, 0xe9, 0xa5, 0xe3, 0x93, 0xef, 0x01, 0x00, 0x7e, 0x20, 0x24, 0x97, 0x55, 0x08, 0x83, 0x3b, 0x89, 0x32, 0x0f, 0x7b, 0x8a, 0x2a, 0x70, 0x86, 0xbb, 0xca, 0x90, 0xba, 0x9e, 0xfe, 0x3f, 0xd0, 0x71, 0xd9, 0x56, 0x12, 0x64, 0x23, 0xf7, 0xa9, 0x2e, 0xb7, 0x7e, 0x54, 0x79, 0x7e, 0x7c, 0x7e, 0xa8]

-- Chunk 4: ops 115..144 (30 ops), bytes 188..221 (34 B)
private def v2FnOps_60_c4 : Array Opcode := #[
  .opSmallInt 2, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit,
  .opRot, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x42]),
  .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4f]), .opInvoke, .push .op0 ByteArray.empty,
  .opSmallInt 5, .opBegin, .opRot, .push (.direct 1) (ByteArray.mk #[0x29]),
  .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 3,
  .opRoll, .opSwap, .opCat, .opRot,
  .op1Sub, .opDup, .opNot, .opUntil,
  .opDrop, .opToAltStack
]
private def v2FnBytes_60_c4 : List UInt8 := [0x52, 0x7a, 0x01, 0x20, 0x7f, 0x7b, 0x52, 0x79, 0x01, 0x42, 0x8a, 0x01, 0x4f, 0x8a, 0x00, 0x55, 0x65, 0x7b, 0x01, 0x29, 0x8a, 0x52, 0x8a, 0x53, 0x7a, 0x7c, 0x7e, 0x7b, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x6b]

-- Chunk 5: ops 145..168 (24 ops), bytes 222..252 (31 B)
private def v2FnOps_60_c5 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke,
  .opSmallInt 5, .opPick, .opSmallInt 5, .opInvoke,
  .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0x2b]),
  .opInvoke, .opSmallInt 5, .opRoll, .opSmallInt 5,
  .opRoll, .push (.direct 1) (ByteArray.mk #[0x6f]), .opInvoke, .opSmallInt 5,
  .opRoll, .push (.direct 2) (ByteArray.mk #[0x38, 0x04]), .push (.direct 1) (ByteArray.mk #[0x36]), .opInvoke
]
private def v2FnBytes_60_c5 : List UInt8 := [0x01, 0x29, 0x8a, 0x01, 0x24, 0x8a, 0x55, 0x79, 0x55, 0x8a, 0x00, 0x8a, 0x57, 0x01, 0x2b, 0x8a, 0x55, 0x7a, 0x55, 0x7a, 0x01, 0x6f, 0x8a, 0x55, 0x7a, 0x02, 0x38, 0x04, 0x01, 0x36, 0x8a]

-- Chunk 6: ops 169..207 (39 ops), bytes 253..298 (46 B)
private def v2FnOps_60_c6 : Array Opcode := #[
  .opSmallInt 2, .opPick, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]),
  .opSplit, .opSwap, .opSmallInt 5, .opInvoke,
  .op2Drop, .opDrop, .opSize, .opNot,
  .opUntil, .opDrop, .opFromAltStack, .opFromAltStack,
  .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x78]), .opSplit,
  .opDrop, .push (.direct 1) (ByteArray.mk #[0x35]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x55]),
  .opInvoke, .opDrop, .opSmallInt 5, .opInvoke,
  .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 3, .opRoll,
  .opSmallInt 5, .opInvoke, .opSmallInt 8, .opPick,
  .push (.direct 2) (ByteArray.mk #[0x20, 0x04]), .push (.direct 1) (ByteArray.mk #[0x4e]), .opInvoke
]
private def v2FnBytes_60_c6 : List UInt8 := [0x52, 0x79, 0x65, 0x01, 0x18, 0x7f, 0x7c, 0x55, 0x8a, 0x6d, 0x75, 0x82, 0x91, 0x66, 0x75, 0x6c, 0x6c, 0x55, 0x79, 0x01, 0x78, 0x7f, 0x75, 0x01, 0x35, 0x8a, 0x01, 0x55, 0x8a, 0x75, 0x55, 0x8a, 0x00, 0x8a, 0x53, 0x7a, 0x55, 0x8a, 0x58, 0x79, 0x02, 0x20, 0x04, 0x01, 0x4e, 0x8a]

-- Chunk 7: ops 208..237 (30 ops), bytes 299..339 (41 B)
private def v2FnOps_60_c7 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x4f]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke,
  .opSmallInt 3, .opPick, .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit,
  .opNip, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .opSplit, .opDrop,
  .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .opSmallInt 12, .push (.direct 1) (ByteArray.mk #[0x54]),
  .opInvoke, .opSmallInt 5, .opInvoke, .push .op0 ByteArray.empty,
  .opInvoke, .opSmallInt 1, .opInvoke, .push .op0 ByteArray.empty,
  .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0x4c]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x30]),
  .push (.direct 1) (ByteArray.mk #[0x36]), .opInvoke
]
private def v2FnBytes_60_c7 : List UInt8 := [0x01, 0x4f, 0x8a, 0x01, 0x2d, 0x8a, 0x53, 0x79, 0x02, 0x00, 0x03, 0x7f, 0x77, 0x02, 0x20, 0x01, 0x7f, 0x75, 0x01, 0x20, 0x8a, 0x5c, 0x01, 0x54, 0x8a, 0x55, 0x8a, 0x00, 0x8a, 0x51, 0x8a, 0x00, 0x57, 0x01, 0x4c, 0x8a, 0x01, 0x30, 0x01, 0x36, 0x8a]

-- Chunk 8: ops 238..264 (27 ops), bytes 340..372 (33 B)
private def v2FnOps_60_c8 : Array Opcode := #[
  .opSmallInt 9, .opPick, .opSmallInt 4, .opPick,
  .push (.direct 1) (ByteArray.mk #[0x70]), .opInvoke, .opSmallInt 5, .opPick,
  .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opSmallInt 5,
  .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opFromAltStack,
  .opSmallInt 5, .opInvoke, .opSmallInt 8, .opPick,
  .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x4e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]),
  .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke
]
private def v2FnBytes_60_c8 : List UInt8 := [0x59, 0x79, 0x54, 0x79, 0x01, 0x70, 0x8a, 0x55, 0x79, 0x01, 0x18, 0x7f, 0x75, 0x55, 0x8a, 0x00, 0x8a, 0x6c, 0x55, 0x8a, 0x58, 0x79, 0x01, 0x18, 0x01, 0x4e, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x2d, 0x8a]

-- Chunk 9: ops 265..298 (34 ops), bytes 373..416 (44 B)
private def v2FnOps_60_c9 : Array Opcode := #[
  .opSmallInt 5, .opPick, .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit,
  .opDrop, .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x20]),
  .push (.direct 1) (ByteArray.mk #[0x54]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit,
  .opNip, .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x25]),
  .opInvoke, .opSmallInt 13, .opPick, .opSmallInt 5,
  .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x25]),
  .opInvoke, .opSmallInt 14, .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x04]),
  .opSplit, .opNip, .opSmallInt 5, .opInvoke,
  .opSmallInt 1, .opInvoke
]
private def v2FnBytes_60_c9 : List UInt8 := [0x55, 0x79, 0x02, 0x00, 0x03, 0x7f, 0x75, 0x01, 0x20, 0x8a, 0x01, 0x20, 0x01, 0x54, 0x8a, 0x01, 0x18, 0x7f, 0x77, 0x55, 0x8a, 0x01, 0x25, 0x8a, 0x5d, 0x79, 0x55, 0x8a, 0x51, 0x8a, 0x01, 0x25, 0x8a, 0x5e, 0x79, 0x02, 0x20, 0x04, 0x7f, 0x77, 0x55, 0x8a, 0x51, 0x8a]

-- Chunk 10: ops 299..333 (35 ops), bytes 417..454 (38 B)
private def v2FnOps_60_c10 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x25]), .opInvoke, .opSmallInt 16, .opPick,
  .opSmallInt 5, .opInvoke, .opSmallInt 1, .opInvoke,
  .push (.direct 1) (ByteArray.mk #[0x25]), .opInvoke, .opSmallInt 11, .opPick,
  .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opSmallInt 5,
  .opInvoke, .opSmallInt 1, .opInvoke, .push .op0 ByteArray.empty,
  .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 5,
  .opRoll, .opDrop, .opSmallInt 6, .opRoll,
  .opDrop, .opSmallInt 6, .opRoll, .opDrop,
  .opSmallInt 7, .opRoll, .opDrop
]
private def v2FnBytes_60_c10 : List UInt8 := [0x01, 0x25, 0x8a, 0x60, 0x79, 0x55, 0x8a, 0x51, 0x8a, 0x01, 0x25, 0x8a, 0x5b, 0x79, 0x01, 0x18, 0x7f, 0x75, 0x55, 0x8a, 0x51, 0x8a, 0x00, 0x8a, 0x51, 0x8a, 0x55, 0x7a, 0x75, 0x56, 0x7a, 0x75, 0x56, 0x7a, 0x75, 0x57, 0x7a, 0x75]

-- Chunk 11: ops 334..368 (35 ops), bytes 455..497 (43 B)
private def v2FnOps_60_c11 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x20]), .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x4c]), .opInvoke,
  .push (.direct 2) (ByteArray.mk #[0x00, 0x0c]), .push (.direct 1) (ByteArray.mk #[0x36]), .opInvoke, .opRot,
  .opDrop, .push .op0 ByteArray.empty, .opSmallInt 7, .opSmallInt 3,
  .opRoll, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x1a]),
  .opInvoke, .push (.direct 1) (ByteArray.mk #[0x5f]), .opInvoke, .opSmallInt 5,
  .opRoll, .opSmallInt 8, .opSplit, .opSwap,
  .opSmallInt 6, .opRoll, .opSwap, .opSmallInt 16,
  .push (.direct 1) (ByteArray.mk #[0x5c]), .opInvoke, .opSwap, .opSize,
  .opNip, .opNot, .opVerify
]
private def v2FnBytes_60_c11 : List UInt8 := [0x01, 0x20, 0x56, 0x01, 0x4c, 0x8a, 0x02, 0x00, 0x0c, 0x01, 0x36, 0x8a, 0x7b, 0x75, 0x00, 0x57, 0x53, 0x7a, 0x53, 0x7a, 0x01, 0x1a, 0x8a, 0x01, 0x5f, 0x8a, 0x55, 0x7a, 0x58, 0x7f, 0x7c, 0x56, 0x7a, 0x7c, 0x60, 0x01, 0x5c, 0x8a, 0x7c, 0x82, 0x77, 0x91, 0x69]

-- Chunk 12: ops 369..404 (36 ops), bytes 498..535 (38 B)
private def v2FnOps_60_c12 : Array Opcode := #[
  .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack,
  .opSmallInt 12, .opPick, .opSmallInt 10, .opPick,
  .opCat, .opSmallInt 6, .opPick, .opCat,
  .opSmallInt 12, .opPick, .opCat, .opSmallInt 11,
  .opPick, .opCat, .opSmallInt 1, .opPick,
  .opCat, .opSmallInt 3, .opPick, .opCat,
  .opSmallInt 2, .opPick, .opCat, .opSmallInt 4,
  .opPick, .opCat, .opSmallInt 14, .opPick,
  .push (.direct 2) (ByteArray.mk #[0x08, 0x03]), .opSplit, .opToAltStack, .opEqualVerify
]
private def v2FnBytes_60_c12 : List UInt8 := [0x6c, 0x6c, 0x6c, 0x6c, 0x5c, 0x79, 0x5a, 0x79, 0x7e, 0x56, 0x79, 0x7e, 0x5c, 0x79, 0x7e, 0x5b, 0x79, 0x7e, 0x51, 0x79, 0x7e, 0x53, 0x79, 0x7e, 0x52, 0x79, 0x7e, 0x54, 0x79, 0x7e, 0x5e, 0x79, 0x02, 0x08, 0x03, 0x7f, 0x6b, 0x88]

-- Chunk 13: ops 405..429 (25 ops), bytes 536..566 (31 B)
private def v2FnOps_60_c13 : Array Opcode := #[
  .opFromAltStack, .opSmallInt 1, .opSplit, .opSwap,
  .opSmallInt 7, .opInvoke, .opSmallInt 2, .opLShiftNum,
  .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opSize,
  .opNip, .opNot, .opVerify, .opSmallInt 6,
  .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .push (.direct 3) (ByteArray.mk #[0x00, 0x00, 0x08]), .opSmallInt 4,
  .opRoll, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x69]),
  .opInvoke
]
private def v2FnBytes_60_c13 : List UInt8 := [0x6c, 0x51, 0x7f, 0x7c, 0x57, 0x8a, 0x52, 0x8d, 0x7f, 0x01, 0x11, 0x7f, 0x82, 0x77, 0x91, 0x69, 0x56, 0x79, 0x01, 0x11, 0x03, 0x00, 0x00, 0x08, 0x54, 0x7a, 0x54, 0x7a, 0x01, 0x69, 0x8a]

-- Chunk 14: ops 430..459 (30 ops), bytes 567..599 (33 B)
def v2FnOps_60_c14 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x46]), .opInvoke, .opSmallInt 6, .opPick,
  .push (.direct 1) (ByteArray.mk #[0x73]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x55]), .opInvoke,
  .opNip, .opSmallInt 5, .opInvoke, .push .op0 ByteArray.empty,
  .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 9,
  .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 9,
  .opRoll, .opSmallInt 2, .opInvoke, .opEqualVerify,
  .opBegin, .opDrop, .opDepth, .opNot,
  .opUntil, .opSmallInt 1
]
private def v2FnBytes_60_c14 : List UInt8 := [0x01, 0x46, 0x8a, 0x56, 0x79, 0x01, 0x73, 0x8a, 0x01, 0x55, 0x8a, 0x77, 0x55, 0x8a, 0x00, 0x8a, 0x52, 0x8a, 0x59, 0x7a, 0x59, 0x7a, 0x59, 0x7a, 0x52, 0x8a, 0x88, 0x65, 0x75, 0x74, 0x91, 0x66, 0x51]

private def v2FnOps_60_g0 : Array Opcode := v2FnOps_60_c0 ++ v2FnOps_60_c1
private def v2FnOps_60_g1 : Array Opcode := v2FnOps_60_c2 ++ v2FnOps_60_c3
private def v2FnOps_60_g2 : Array Opcode := v2FnOps_60_c4 ++ v2FnOps_60_c5
private def v2FnOps_60_g3 : Array Opcode := v2FnOps_60_c6 ++ v2FnOps_60_c7
private def v2FnOps_60_g4 : Array Opcode := v2FnOps_60_c8 ++ v2FnOps_60_c9
private def v2FnOps_60_g5 : Array Opcode := v2FnOps_60_c10 ++ v2FnOps_60_c11
private def v2FnOps_60_g6 : Array Opcode := v2FnOps_60_c12 ++ v2FnOps_60_c13
private def v2FnOps_60_h0 : Array Opcode := v2FnOps_60_g0 ++ v2FnOps_60_g1
private def v2FnOps_60_h1 : Array Opcode := v2FnOps_60_g2 ++ v2FnOps_60_g3
private def v2FnOps_60_h2 : Array Opcode := v2FnOps_60_g4 ++ v2FnOps_60_g5
private def v2FnOps_60_h3 : Array Opcode := v2FnOps_60_g6 ++ v2FnOps_60_c14
private def v2FnOps_60_left : Array Opcode := v2FnOps_60_h0 ++ v2FnOps_60_h1
private def v2FnOps_60_right : Array Opcode := v2FnOps_60_h2 ++ v2FnOps_60_h3

def v2FnOps_60 : Array Opcode := v2FnOps_60_left ++ v2FnOps_60_right

private theorem v2FnOps_60_g0_size : v2FnOps_60_g0.size = 57 := by simp only [v2FnOps_60_g0, Array.size_append]; decide
private theorem v2FnOps_60_g1_size : v2FnOps_60_g1.size = 58 := by simp only [v2FnOps_60_g1, Array.size_append]; decide
private theorem v2FnOps_60_g2_size : v2FnOps_60_g2.size = 54 := by simp only [v2FnOps_60_g2, Array.size_append]; decide
private theorem v2FnOps_60_g3_size : v2FnOps_60_g3.size = 69 := by simp only [v2FnOps_60_g3, Array.size_append]; decide
private theorem v2FnOps_60_g4_size : v2FnOps_60_g4.size = 61 := by simp only [v2FnOps_60_g4, Array.size_append]; decide
private theorem v2FnOps_60_g5_size : v2FnOps_60_g5.size = 70 := by simp only [v2FnOps_60_g5, Array.size_append]; decide
private theorem v2FnOps_60_g6_size : v2FnOps_60_g6.size = 61 := by simp only [v2FnOps_60_g6, Array.size_append]; decide
private theorem v2FnOps_60_h0_size : v2FnOps_60_h0.size = 115 := by rw [v2FnOps_60_h0, Array.size_append, v2FnOps_60_g0_size, v2FnOps_60_g1_size]
private theorem v2FnOps_60_h1_size : v2FnOps_60_h1.size = 123 := by rw [v2FnOps_60_h1, Array.size_append, v2FnOps_60_g2_size, v2FnOps_60_g3_size]
private theorem v2FnOps_60_h2_size : v2FnOps_60_h2.size = 131 := by rw [v2FnOps_60_h2, Array.size_append, v2FnOps_60_g4_size, v2FnOps_60_g5_size]
private theorem v2FnOps_60_h3_size : v2FnOps_60_h3.size = 91 := by rw [v2FnOps_60_h3, Array.size_append, v2FnOps_60_g6_size]; decide
private theorem v2FnOps_60_left_size : v2FnOps_60_left.size = 238 := by rw [v2FnOps_60_left, Array.size_append, v2FnOps_60_h0_size, v2FnOps_60_h1_size]
private theorem v2FnOps_60_right_size : v2FnOps_60_right.size = 222 := by rw [v2FnOps_60_right, Array.size_append, v2FnOps_60_h2_size, v2FnOps_60_h3_size]

theorem v2FnOps_60_size : v2FnOps_60.size = 460 := by
  rw [v2FnOps_60, Array.size_append, v2FnOps_60_left_size, v2FnOps_60_right_size]

private def v2Fn60_bChunks : List (List UInt8) := [
  v2FnBytes_60_c0, v2FnBytes_60_c1, v2FnBytes_60_c2, v2FnBytes_60_c3, v2FnBytes_60_c4,
  v2FnBytes_60_c5, v2FnBytes_60_c6, v2FnBytes_60_c7, v2FnBytes_60_c8, v2FnBytes_60_c9,
  v2FnBytes_60_c10, v2FnBytes_60_c11, v2FnBytes_60_c12, v2FnBytes_60_c13, v2FnBytes_60_c14
]

private def v2Fn60_oChunks : List (Array Opcode) := [
  v2FnOps_60_c0, v2FnOps_60_c1, v2FnOps_60_c2, v2FnOps_60_c3, v2FnOps_60_c4,
  v2FnOps_60_c5, v2FnOps_60_c6, v2FnOps_60_c7, v2FnOps_60_c8, v2FnOps_60_c9,
  v2FnOps_60_c10, v2FnOps_60_c11, v2FnOps_60_c12, v2FnOps_60_c13, v2FnOps_60_c14
]

private def rhEq8 : List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | a0::a1::a2::a3::a4::a5::a6::a7::as, b0::b1::b2::b3::b4::b5::b6::b7::bs =>
    if a0==b0 && a1==b1 && a2==b2 && a3==b3 && a4==b4 && a5==b5 && a6==b6 && a7==b7 then some (as, bs) else none
  | _, _ => none

private theorem rhEq8_sound {xs ys xs' ys' : List UInt8} (h : rhEq8 xs ys = some (xs', ys')) (ht : xs' = ys') :
    xs = ys := by
  unfold rhEq8 at h
  split at h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
      injection h with hp; injection hp with hx hy
      rw [eq_of_beq h0, eq_of_beq h1, eq_of_beq h2, eq_of_beq h3,
          eq_of_beq h4, eq_of_beq h5, eq_of_beq h6, eq_of_beq h7, hx, hy, ht]
    · cases h
  · cases h

private def rhBeqU8Fast (fuel : Nat) (xs ys : List UInt8) : Bool :=
  match fuel with
  | 0 => false
  | k + 1 =>
    match rhEq8 xs ys with
    | some (xs', ys') => rhBeqU8Fast k xs' ys'
    | none =>
      match xs, ys with
      | [], [] => true
      | a :: as, b :: bs => if a == b then rhBeqU8Fast k as bs else false
      | _, _ => false

private theorem rhBeqU8Fast_succ (k : Nat) (xs ys : List UInt8) :
    rhBeqU8Fast (k + 1) xs ys =
      match rhEq8 xs ys with
      | some (xs', ys') => rhBeqU8Fast k xs' ys'
      | none =>
        match xs, ys with
        | [], [] => true
        | a :: as, b :: bs => if a == b then rhBeqU8Fast k as bs else false
        | _, _ => false := rfl

private theorem rhBeqU8Fast_eq : ∀ fuel xs ys, rhBeqU8Fast fuel xs ys = true → xs = ys
  | 0, _, _, h => Bool.noConfusion h
  | k + 1, xs, ys, h => by
    rw [rhBeqU8Fast_succ] at h
    cases he : rhEq8 xs ys with
    | some p =>
      rw [he] at h; exact rhEq8_sound he (rhBeqU8Fast_eq k p.1 p.2 h)
    | none =>
      rw [he] at h
      cases xs with
      | nil => cases ys with | nil => rfl | cons _ _ => exact Bool.noConfusion h
      | cons a as => cases ys with
        | nil => exact Bool.noConfusion h
        | cons b bs =>
          dsimp only at h
          split at h
          · rename_i hab; rw [eq_of_beq hab, rhBeqU8Fast_eq k as bs h]
          · exact Bool.noConfusion h

private theorem v2FnBody_60_eq_bChunks : v2FnBody_60.data.toList = v2Fn60_bChunks.flatten :=
  rhBeqU8Fast_eq 90 _ _ (by decide)

theorem decode_v2FnBody_60 : decodeBytecode v2FnBody_60 = some v2FnOps_60 := by
  apply decode_of_chunks_eq v2FnBody_60 v2FnOps_60 v2Fn60_bChunks v2Fn60_oChunks
  · exact v2FnBody_60_eq_bChunks
  · simp only [v2FnOps_60, v2FnOps_60_left, v2FnOps_60_right,
               v2FnOps_60_h0, v2FnOps_60_h1, v2FnOps_60_h2, v2FnOps_60_h3,
               v2FnOps_60_g0, v2FnOps_60_g1, v2FnOps_60_g2, v2FnOps_60_g3,
               v2FnOps_60_g4, v2FnOps_60_g5, v2FnOps_60_g6,
               v2Fn60_oChunks, Array.toList_append, List.map_cons, List.map_nil,
               List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 _ => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
              i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by
      simp only [v2Fn60_bChunks, List.length_cons, List.length_nil] at h1; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : v2FnBytes_60_c0 = ((v2FnOps_60_c0.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_60_c1 = ((v2FnOps_60_c1.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_60_c2 = ((v2FnOps_60_c2.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_60_c3 = ((v2FnOps_60_c3.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_60_c4 = ((v2FnOps_60_c4.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_60_c5 = ((v2FnOps_60_c5.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_60_c6 = ((v2FnOps_60_c6.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_60_c7 = ((v2FnOps_60_c7.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_60_c8 = ((v2FnOps_60_c8.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_60_c9 = ((v2FnOps_60_c9.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_60_c10 = ((v2FnOps_60_c10.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_60_c11 = ((v2FnOps_60_c11.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_60_c12 = ((v2FnOps_60_c12.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_60_c13 = ((v2FnOps_60_c13.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_60_c14 = ((v2FnOps_60_c14.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
  · intro o ho
    simp only [v2Fn60_oChunks, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)

theorem v2FnLookup_60 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x3c]) = some v2FnBody_60 := rfl

private theorem ip60 (k : Nat) (h : k < 460) : k < v2FnOps_60.size := by
  rw [v2FnOps_60_size]; exact h

private theorem rhGetL {a b : Array Opcode} {i : Nat} (hi : i < a.size) :
    (a ++ b)[i]'(by rw [Array.size_append]; omega) = a[i]'hi :=
  Array.getElem_append_left hi

private theorem rhGetR {a b : Array Opcode} {i : Nat} (hi : i < b.size) :
    (a ++ b)[a.size + i]'(by rw [Array.size_append]; omega) = b[i]'hi := by
  rw [Array.getElem_append_right (by omega)]; simp only [Nat.add_sub_cancel_left]

private theorem rhArrIdxEq {α : Type} (a : Array α) {i j : Nat} (hij : i = j) (hi : i < a.size) (hj : j < a.size) :
    a[i]'hi = a[j]'hj := by subst hij; rfl

private theorem ops60_h0 {i : Nat} (hi : i < 115) :
    v2FnOps_60[i]'(by rw [v2FnOps_60_size]; omega) = v2FnOps_60_h0[i]'(by rw [v2FnOps_60_h0_size]; omega) := by
  simp only [v2FnOps_60]
  rw [rhGetL (by rw [v2FnOps_60_left_size]; omega)]
  simp only [v2FnOps_60_left]
  exact rhGetL (by rw [v2FnOps_60_h0_size]; omega)

private theorem ops60_h1 {i : Nat} (hi : i < 123) :
    v2FnOps_60[115 + i]'(by rw [v2FnOps_60_size]; omega) = v2FnOps_60_h1[i]'(by rw [v2FnOps_60_h1_size]; omega) := by
  simp only [v2FnOps_60]
  rw [rhGetL (by rw [v2FnOps_60_left_size]; omega)]
  simp only [v2FnOps_60_left]
  have h := rhGetR (a := v2FnOps_60_h0) (b := v2FnOps_60_h1) (by rw [v2FnOps_60_h1_size]; omega : i < v2FnOps_60_h1.size)
  simpa only [v2FnOps_60_h0_size] using h

private theorem ops60_h2 {i : Nat} (hi : i < 131) :
    v2FnOps_60[238 + i]'(by rw [v2FnOps_60_size]; omega) = v2FnOps_60_h2[i]'(by rw [v2FnOps_60_h2_size]; omega) := by
  simp only [v2FnOps_60]
  have h := rhGetR (a := v2FnOps_60_left) (b := v2FnOps_60_right) (by rw [v2FnOps_60_right_size]; omega : i < v2FnOps_60_right.size)
  simp only [v2FnOps_60_left_size] at h
  rw [h]; simp only [v2FnOps_60_right]
  exact rhGetL (by rw [v2FnOps_60_h2_size]; omega)

private theorem ops60_h3 {i : Nat} (hi : i < 91) :
    v2FnOps_60[369 + i]'(by rw [v2FnOps_60_size]; omega) = v2FnOps_60_h3[i]'(by rw [v2FnOps_60_h3_size]; omega) := by
  simp only [v2FnOps_60]
  have h := rhGetR (a := v2FnOps_60_left) (b := v2FnOps_60_right) (i := 131 + i) (by rw [v2FnOps_60_right_size]; omega)
  simp only [v2FnOps_60_left_size] at h
  rw [rhArrIdxEq (v2FnOps_60_left ++ v2FnOps_60_right) (show 369 + i = 238 + (131 + i) by omega)
        (by rw [Array.size_append, v2FnOps_60_left_size, v2FnOps_60_right_size]; omega)
        (by rw [Array.size_append, v2FnOps_60_left_size, v2FnOps_60_right_size]; omega), h]
  simp only [v2FnOps_60_right]
  have h2 := rhGetR (a := v2FnOps_60_h2) (b := v2FnOps_60_h3) (by rw [v2FnOps_60_h3_size]; omega : i < v2FnOps_60_h3.size)
  simpa only [v2FnOps_60_h2_size] using h2

theorem ops60_c0 (i : Nat) (hi : i < 25) :
    v2FnOps_60[i]'(by rw [v2FnOps_60_size]; omega) = v2FnOps_60_c0[i]'hi := by
  rw [ops60_h0 (by omega)]; simp only [v2FnOps_60_h0]
  rw [rhGetL (by rw [v2FnOps_60_g0_size]; omega)]; simp only [v2FnOps_60_g0]
  exact rhGetL hi

private theorem ops60_c1 (i : Nat) (hi : i < 32) :
    v2FnOps_60[25 + i]'(by rw [v2FnOps_60_size]; omega) = v2FnOps_60_c1[i]'hi := by
  rw [ops60_h0 (by omega)]; simp only [v2FnOps_60_h0]
  rw [rhGetL (by rw [v2FnOps_60_g0_size]; omega)]; simp only [v2FnOps_60_g0]
  exact rhGetR (a := v2FnOps_60_c0) (b := v2FnOps_60_c1) hi

private theorem ops60_c2 (i : Nat) (hi : i < 21) :
    v2FnOps_60[57 + i]'(by rw [v2FnOps_60_size]; omega) = v2FnOps_60_c2[i]'hi := by
  rw [ops60_h0 (by omega)]; simp only [v2FnOps_60_h0]
  have h := rhGetR (a := v2FnOps_60_g0) (b := v2FnOps_60_g1) (by rw [v2FnOps_60_g1_size]; omega : i < v2FnOps_60_g1.size)
  simp only [v2FnOps_60_g0_size] at h; rw [h]; simp only [v2FnOps_60_g1]
  exact rhGetL hi

private theorem ops60_c3 (i : Nat) (hi : i < 37) :
    v2FnOps_60[78 + i]'(by rw [v2FnOps_60_size]; omega) = v2FnOps_60_c3[i]'hi := by
  rw [ops60_h0 (by omega)]; simp only [v2FnOps_60_h0]
  rw [rhArrIdxEq (v2FnOps_60_g0 ++ v2FnOps_60_g1) (show 78 + i = 57 + (21 + i) by omega)
        (by rw [Array.size_append, v2FnOps_60_g0_size, v2FnOps_60_g1_size]; omega)
        (by rw [Array.size_append, v2FnOps_60_g0_size, v2FnOps_60_g1_size]; omega)]
  have h := rhGetR (a := v2FnOps_60_g0) (b := v2FnOps_60_g1) (i := 21 + i) (by rw [v2FnOps_60_g1_size]; omega)
  simp only [v2FnOps_60_g0_size] at h; rw [h]; simp only [v2FnOps_60_g1]
  exact rhGetR (a := v2FnOps_60_c2) (b := v2FnOps_60_c3) hi

private theorem ops60_c4 (i : Nat) (hi : i < 30) :
    v2FnOps_60[115 + i]'(by rw [v2FnOps_60_size]; omega) = v2FnOps_60_c4[i]'hi := by
  rw [ops60_h1 (by omega)]; simp only [v2FnOps_60_h1]
  rw [rhGetL (by rw [v2FnOps_60_g2_size]; omega)]; simp only [v2FnOps_60_g2]
  exact rhGetL hi

private theorem ops60_c5 (i : Nat) (hi : i < 24) :
    v2FnOps_60[145 + i]'(by rw [v2FnOps_60_size]; omega) = v2FnOps_60_c5[i]'hi := by
  rw [rhArrIdxEq v2FnOps_60 (show 145 + i = 115 + (30 + i) by omega) (by rw [v2FnOps_60_size]; omega) (by rw [v2FnOps_60_size]; omega)]
  rw [ops60_h1 (by omega)]; simp only [v2FnOps_60_h1]
  rw [rhGetL (by rw [v2FnOps_60_g2_size]; omega)]; simp only [v2FnOps_60_g2]
  exact rhGetR (a := v2FnOps_60_c4) (b := v2FnOps_60_c5) hi

private theorem ops60_c6 (i : Nat) (hi : i < 39) :
    v2FnOps_60[169 + i]'(by rw [v2FnOps_60_size]; omega) = v2FnOps_60_c6[i]'hi := by
  rw [rhArrIdxEq v2FnOps_60 (show 169 + i = 115 + (54 + i) by omega) (by rw [v2FnOps_60_size]; omega) (by rw [v2FnOps_60_size]; omega)]
  rw [ops60_h1 (by omega)]; simp only [v2FnOps_60_h1]
  have h := rhGetR (a := v2FnOps_60_g2) (b := v2FnOps_60_g3) (by rw [v2FnOps_60_g3_size]; omega : i < v2FnOps_60_g3.size)
  simp only [v2FnOps_60_g2_size] at h; rw [h]; simp only [v2FnOps_60_g3]
  exact rhGetL hi

private theorem ops60_c7 (i : Nat) (hi : i < 30) :
    v2FnOps_60[208 + i]'(by rw [v2FnOps_60_size]; omega) = v2FnOps_60_c7[i]'hi := by
  rw [rhArrIdxEq v2FnOps_60 (show 208 + i = 115 + (54 + (39 + i)) by omega) (by rw [v2FnOps_60_size]; omega) (by rw [v2FnOps_60_size]; omega)]
  rw [ops60_h1 (by omega)]; simp only [v2FnOps_60_h1]
  have h := rhGetR (a := v2FnOps_60_g2) (b := v2FnOps_60_g3) (i := 39 + i) (by rw [v2FnOps_60_g3_size]; omega)
  simp only [v2FnOps_60_g2_size] at h; rw [h]; simp only [v2FnOps_60_g3]
  exact rhGetR (a := v2FnOps_60_c6) (b := v2FnOps_60_c7) hi

private theorem ops60_c8 (i : Nat) (hi : i < 27) :
    v2FnOps_60[238 + i]'(by rw [v2FnOps_60_size]; omega) = v2FnOps_60_c8[i]'hi := by
  rw [ops60_h2 (by omega)]; simp only [v2FnOps_60_h2]
  rw [rhGetL (by rw [v2FnOps_60_g4_size]; omega)]; simp only [v2FnOps_60_g4]
  exact rhGetL hi

private theorem ops60_c9 (i : Nat) (hi : i < 34) :
    v2FnOps_60[265 + i]'(by rw [v2FnOps_60_size]; omega) = v2FnOps_60_c9[i]'hi := by
  rw [rhArrIdxEq v2FnOps_60 (show 265 + i = 238 + (27 + i) by omega) (by rw [v2FnOps_60_size]; omega) (by rw [v2FnOps_60_size]; omega)]
  rw [ops60_h2 (by omega)]; simp only [v2FnOps_60_h2]
  rw [rhGetL (by rw [v2FnOps_60_g4_size]; omega)]; simp only [v2FnOps_60_g4]
  exact rhGetR (a := v2FnOps_60_c8) (b := v2FnOps_60_c9) hi

private theorem ops60_c10 (i : Nat) (hi : i < 35) :
    v2FnOps_60[299 + i]'(by rw [v2FnOps_60_size]; omega) = v2FnOps_60_c10[i]'hi := by
  rw [rhArrIdxEq v2FnOps_60 (show 299 + i = 238 + (61 + i) by omega) (by rw [v2FnOps_60_size]; omega) (by rw [v2FnOps_60_size]; omega)]
  rw [ops60_h2 (by omega)]; simp only [v2FnOps_60_h2]
  have h := rhGetR (a := v2FnOps_60_g4) (b := v2FnOps_60_g5) (by rw [v2FnOps_60_g5_size]; omega : i < v2FnOps_60_g5.size)
  simp only [v2FnOps_60_g4_size] at h; rw [h]; simp only [v2FnOps_60_g5]
  exact rhGetL hi

private theorem ops60_c11 (i : Nat) (hi : i < 35) :
    v2FnOps_60[334 + i]'(by rw [v2FnOps_60_size]; omega) = v2FnOps_60_c11[i]'hi := by
  rw [rhArrIdxEq v2FnOps_60 (show 334 + i = 238 + (61 + (35 + i)) by omega) (by rw [v2FnOps_60_size]; omega) (by rw [v2FnOps_60_size]; omega)]
  rw [ops60_h2 (by omega)]; simp only [v2FnOps_60_h2]
  have h := rhGetR (a := v2FnOps_60_g4) (b := v2FnOps_60_g5) (i := 35 + i) (by rw [v2FnOps_60_g5_size]; omega)
  simp only [v2FnOps_60_g4_size] at h; rw [h]; simp only [v2FnOps_60_g5]
  exact rhGetR (a := v2FnOps_60_c10) (b := v2FnOps_60_c11) hi

private theorem ops60_c12 (i : Nat) (hi : i < 36) :
    v2FnOps_60[369 + i]'(by rw [v2FnOps_60_size]; omega) = v2FnOps_60_c12[i]'hi := by
  rw [ops60_h3 (by omega)]; simp only [v2FnOps_60_h3]
  rw [rhGetL (by rw [v2FnOps_60_g6_size]; omega)]; simp only [v2FnOps_60_g6]
  exact rhGetL hi

private theorem ops60_c13 (i : Nat) (hi : i < 25) :
    v2FnOps_60[405 + i]'(by rw [v2FnOps_60_size]; omega) = v2FnOps_60_c13[i]'hi := by
  rw [rhArrIdxEq v2FnOps_60 (show 405 + i = 369 + (36 + i) by omega) (by rw [v2FnOps_60_size]; omega) (by rw [v2FnOps_60_size]; omega)]
  rw [ops60_h3 (by omega)]; simp only [v2FnOps_60_h3]
  rw [rhGetL (by rw [v2FnOps_60_g6_size]; omega)]; simp only [v2FnOps_60_g6]
  exact rhGetR (a := v2FnOps_60_c12) (b := v2FnOps_60_c13) hi

theorem ops60_c14 (i : Nat) (hi : i < 30) :
    v2FnOps_60[430 + i]'(by rw [v2FnOps_60_size]; omega) = v2FnOps_60_c14[i]'hi := by
  rw [rhArrIdxEq v2FnOps_60 (show 430 + i = 369 + (61 + i) by omega) (by rw [v2FnOps_60_size]; omega) (by rw [v2FnOps_60_size]; omega)]
  rw [ops60_h3 (by omega)]; simp only [v2FnOps_60_h3]
  have h := rhGetR (a := v2FnOps_60_g6) (b := v2FnOps_60_c14) hi
  simpa only [v2FnOps_60_g6_size] using h

/-! ## Section 2: Shared Numeric, ByteArray, Transcript & Packed Horner Helpers -/

private theorem rh_enc_17 : encodeScriptNum (Int.ofNat 17) = ByteArray.mk #[0x11] :=
  encodeScriptNum_of_pos_bytes 17 [0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rh_enc_24 : encodeScriptNum (Int.ofNat 24) = ByteArray.mk #[0x18] :=
  encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rh_enc_32 : encodeScriptNum (Int.ofNat 32) = ByteArray.mk #[0x20] :=
  encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rh_enc_48 : encodeScriptNum (Int.ofNat 48) = ByteArray.mk #[0x30] :=
  encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rh_enc_120 : encodeScriptNum (Int.ofNat 120) = ByteArray.mk #[0x78] :=
  encodeScriptNum_of_pos_bytes 120 [0x78] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rh_enc_288 : encodeScriptNum (Int.ofNat 288) = ByteArray.mk #[0x20, 0x01] :=
  encodeScriptNum_of_pos_bytes 288 [0x20, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rh_enc_768 : encodeScriptNum (Int.ofNat 768) = ByteArray.mk #[0x00, 0x03] :=
  encodeScriptNum_of_pos_bytes 768 [0x00, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rh_enc_776 : encodeScriptNum (Int.ofNat 776) = ByteArray.mk #[0x08, 0x03] :=
  encodeScriptNum_of_pos_bytes 776 [0x08, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rh_enc_1056 : encodeScriptNum (Int.ofNat 1056) = ByteArray.mk #[0x20, 0x04] :=
  encodeScriptNum_of_pos_bytes 1056 [0x20, 0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rh_enc_1080 : encodeScriptNum (Int.ofNat 1080) = ByteArray.mk #[0x38, 0x04] :=
  encodeScriptNum_of_pos_bytes 1080 [0x38, 0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rh_enc_3072 : encodeScriptNum (Int.ofNat 3072) = ByteArray.mk #[0x00, 0x0c] :=
  encodeScriptNum_of_pos_bytes 3072 [0x00, 0x0c] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rh_enc_6640 : encodeScriptNum (Int.ofNat 6640) = ByteArray.mk #[0xf0, 0x19] :=
  encodeScriptNum_of_pos_bytes 6640 [0xf0, 0x19] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rh_enc_524288 : encodeScriptNum (Int.ofNat 524288) = ByteArray.mk #[0x00, 0x00, 0x08] :=
  encodeScriptNum_of_pos_bytes 524288 [0x00, 0x00, 0x08] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rh_ba_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  change (a ++ b).data.size = a.data.size + b.data.size
  rw [ba_data_append, Array.size_append]

private theorem rh_ba_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ba_ext; simp only [ba_data_append, Array.append_assoc]

private theorem rh_ba_empty_append (a : ByteArray) : ByteArray.empty ++ a = a := by
  apply ba_ext; simp [ba_data_append, ByteArray.empty, ByteArray.emptyWithCapacity]; rfl

private theorem rh_ba_append_empty (a : ByteArray) : a ++ ByteArray.empty = a := by
  apply ba_ext; simp [ba_data_append, ByteArray.empty, ByteArray.emptyWithCapacity]; rfl

private theorem rh_ba_extract_append_left (a b : ByteArray) : (a ++ b).extract 0 a.size = a := by
  apply ba_ext
  rw [ba_data_extract (a ++ b) 0 a.size (Nat.zero_le _)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append,
             List.drop_zero, Nat.sub_zero]
  exact List.take_left' rfl

private theorem rh_ba_extract_append_right (a b : ByteArray) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  apply ba_ext
  have hle : a.size ≤ (a ++ b).size := by rw [rh_ba_size_append]; omega
  rw [ba_data_extract (a ++ b) a.size (a ++ b).size hle]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append]
  have hdrop : List.drop a.size (a.data.toList ++ b.data.toList) = b.data.toList :=
    List.drop_left' rfl
  rw [hdrop, rh_ba_size_append, Nat.add_sub_cancel_left]
  exact List.take_of_length_le (Nat.le_refl _)

private theorem rh_ba_extract_left {a b : ByteArray} {n : Nat} (ha : a.size = n) :
    (a ++ b).extract 0 n = a := by
  rw [← ha]; exact rh_ba_extract_append_left a b

private theorem rh_ba_extract_right {a b : ByteArray} {n : Nat} (ha : a.size = n) :
    (a ++ b).extract n (a ++ b).size = b := by
  rw [← ha]; exact rh_ba_extract_append_right a b

private theorem rh_ba_extract_full (a : ByteArray) : a.extract 0 a.size = a := by
  apply ba_ext; rw [ba_data_extract a 0 a.size (Nat.zero_le _)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  exact List.take_of_length_le (Nat.le_refl _)

private theorem rh_encodeNotInt_nat (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum 1 = ByteArray.mk #[1]
    exact encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by simp [BEq.beq]; omega
    have h2 : (m + 1 == 0) = false := by simp [BEq.beq]
    rw [h1, h2]; rfl

private theorem rh_ofNat_succ_sub_one (n : Nat) : Int.ofNat (n + 1) - 1 = Int.ofNat n := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem rh_padScriptNum_some_of_isSome (bs : ByteArray) (len : Nat)
    (h : (padScriptNum bs len).isSome = true) :
    padScriptNum bs len = some (match padScriptNum bs len with | some b => b | none => ByteArray.empty) := by
  cases hp : padScriptNum bs len with
  | none => rw [hp] at h; exact Bool.noConfusion h
  | some b => rfl

private theorem rh_padScriptNum_nat_u32 (n : Nat) (h : n < 256 ^ 3) :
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

private theorem rh_sqzEfIter_st_size (k : Nat) (st : ByteArray) : (sqzEfIter k st).1.size = 32 := by
  induction k generalizing st with
  | zero => exact sha256_size _
  | succ m ih => exact ih _

private theorem rh_encodeEF3_24_size (a : EF3) : (encodeEF3_24 a).size = 24 := by
  unfold encodeEF3_24
  rw [rh_ba_size_append, rh_ba_size_append]
  change (encodeNatFixed 8 a.c0.toNat).length + (encodeNatFixed 8 a.c1.toNat).length + (encodeNatFixed 8 a.c2.toNat).length = 24
  simp [encodeNatFixed_length]

private theorem rh_decodeEF3_24_encode (a : EF3) (ha : a.canonical) :
    decodeEF3_24 (encodeEF3_24 a) = a := by
  have h0 := fpCanon_toNat_lt ha.1; have h1 := fpCanon_toNat_lt ha.2.1; have h2 := fpCanon_toNat_lt ha.2.2
  have hPlt : PNat < 256 ^ 8 := by decide
  have hsz : ∀ n : Nat, (ByteArray.mk (encodeNatFixed 8 n).toArray).size = 8 := fun n => by
    change (encodeNatFixed 8 n).length = 8; exact encodeNatFixed_length 8 n
  let b0 := ByteArray.mk (encodeNatFixed 8 a.c0.toNat).toArray
  let b1 := ByteArray.mk (encodeNatFixed 8 a.c1.toNat).toArray
  let b2 := ByteArray.mk (encodeNatFixed 8 a.c2.toNat).toArray
  have heq : encodeEF3_24 a = b0 ++ (b1 ++ b2) := by
    unfold encodeEF3_24; exact rh_ba_append_assoc b0 b1 b2
  have he0 : (encodeEF3_24 a).extract 0 8 = b0 := by rw [heq]; exact rh_ba_extract_left (hsz _)
  have he1 : (encodeEF3_24 a).extract 8 16 = b1 := by
    have hr := rh_ba_extract_right (a := b0) (b := b1 ++ b2) (hsz _)
    have h1' : ((b0 ++ (b1 ++ b2)).extract 8 (b0 ++ (b1 ++ b2)).size).extract 0 8 = b1 := by
      rw [hr]; exact rh_ba_extract_left (hsz _)
    have htot : (b0 ++ (b1 ++ b2)).size = 24 := by rw [rh_ba_size_append, rh_ba_size_append, hsz, hsz, hsz]
    have hex := ba_extract_extract (b0 ++ (b1 ++ b2)) 8 (b0 ++ (b1 ++ b2)).size 0 8 (by omega) (by rw [htot]; omega)
    rw [Nat.add_zero] at hex
    rw [heq, ← hex, h1']
  have he2 : (encodeEF3_24 a).extract 16 24 = b2 := by
    have htot : (encodeEF3_24 a).size = 24 := rh_encodeEF3_24_size a
    have hr := rh_ba_extract_right (a := b0 ++ b1) (b := b2) (by rw [rh_ba_size_append, hsz, hsz])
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
        intro k
        induction k with
        | zero => intro n hn; have hn0 : n = 0 := Nat.lt_one_iff.mp hn; rw [hn0]; rfl
        | succ k' ih =>
          intro n hn
          unfold encodeNatFixed
          rw [List.cons_append]
          congr 1
          exact ih (n / 256) (by have hp : 256 ^ (k' + 1) = 256 ^ k' * 256 := Nat.pow_succ _ _; omega)
      exact hgen 8 x.toNat (by omega)
    have hba : ByteArray.mk (encodeNatFixed 8 x.toNat).toArray ++ ByteArray.mk #[0x00] =
        ByteArray.mk (encodeNatFixed 9 x.toNat).toArray := by
      apply ba_ext; apply Array.toList_inj.mp
      simp only [ba_data_append, Array.toList_append, List.toList_toArray]; exact h9
    rw [hba]
    unfold decodeScriptNum
    simp only [List.toList_toArray]
    rw [decodeScriptNumBytes_encodeNatFixed 8 x.toNat (Nat.lt_trans hlt (by decide)),
        ofNat_toNat_eq hx.1]
  rw [hd a.c0 ha.1, hd a.c1 ha.2.1, hd a.c2 ha.2.2]

private theorem rh_extract_append_lt {a b : ByteArray} {s e : Nat} (hle : s ≤ e) (he : e ≤ a.size) :
    (a ++ b).extract s e = a.extract s e := by
  have h1 := ba_extract_extract (a ++ b) 0 a.size s (e - s) (by omega) (by omega)
  rw [rh_ba_extract_append_left a b] at h1
  simpa only [Nat.zero_add, Nat.add_sub_cancel' hle] using h1.symm

private theorem rh_extract_append_ge {a b : ByteArray} {s e : Nat} (hge : a.size ≤ s) (hle : s ≤ e) (he : e ≤ (a ++ b).size) :
    (a ++ b).extract s e = b.extract (s - a.size) (e - a.size) := by
  have h1 := ba_extract_extract (a ++ b) a.size (a ++ b).size (s - a.size) (e - s) (by omega) (by omega)
  rw [rh_ba_extract_append_right a b] at h1
  simpa only [Nat.add_sub_cancel' hge, show s - a.size + (e - s) = e - a.size by omega,
              show s + (e - s) = e by omega] using h1.symm

private theorem rh_sqzEfVec_props (ks : List Nat) (st acc : ByteArray)
    (hok : (sqzEfVec ks st acc).1)
    (haccCan : ∀ i, 24 * (i + 1) ≤ acc.size → (decodeEF3_24 (acc.extract (24 * i) (24 * (i + 1)))).canonical)
    (haccMod : acc.size % 24 = 0) :
    let (_, (st', acc'), _) := sqzEfVec ks st acc
    (ks ≠ [] → st'.size = 32) ∧
    acc'.size = acc.size + 24 * ks.length ∧
    (∀ i, 24 * (i + 1) ≤ acc'.size → (decodeEF3_24 (acc'.extract (24 * i) (24 * (i + 1)))).canonical) := by
  induction ks generalizing st acc with
  | nil =>
    refine ⟨fun h => absurd rfl h, by simp [sqzEfVec], haccCan⟩
  | cons k rest ih =>
    rcases hok with ⟨haccK, _, hokRest⟩
    let st1 := (sqzEfIter k st).1
    let r := (sqzEfIter k st).2
    let acc1 := acc ++ encodeEF3_24 r
    have hrC : r.canonical := sqzEfIter_canonical k st haccK
    have hacc1Sz : acc1.size = acc.size + 24 := by
      dsimp only [acc1]; rw [rh_ba_size_append, rh_encodeEF3_24_size]
    have hacc1Can : ∀ i, 24 * (i + 1) ≤ acc1.size → (decodeEF3_24 (acc1.extract (24 * i) (24 * (i + 1)))).canonical := by
      intro i hi
      by_cases hlt : 24 * (i + 1) ≤ acc.size
      · rw [show acc1.extract (24 * i) (24 * (i + 1)) = acc.extract (24 * i) (24 * (i + 1)) from
            rh_extract_append_lt (by omega) hlt]
        exact haccCan i hlt
      · have heq : 24 * i = acc.size := by omega
        have hge : acc.size ≤ 24 * i := by omega
        rw [show acc1.extract (24 * i) (24 * (i + 1)) = (encodeEF3_24 r).extract (24 * i - acc.size) (24 * (i + 1) - acc.size) from
            rh_extract_append_ge hge (by omega) hi]
        rw [show 24 * i - acc.size = 0 by omega, show 24 * (i + 1) - acc.size = 24 by omega,
            ← rh_encodeEF3_24_size r, rh_ba_extract_full, rh_decodeEF3_24_encode r hrC]
        exact hrC
    have ⟨hstR, hszR, hcanR⟩ := ih st1 acc1 hokRest hacc1Can (by omega)
    refine ⟨?_, ?_, hcanR⟩
    · intro _
      cases rest with
      | nil => exact rh_sqzEfIter_st_size k st
      | cons _ _ => exact hstR (List.cons_ne_nil _ _)
    · simp only [sqzEfVec, List.length_cons]; rw [hszR, hacc1Sz]; omega

private theorem rh_scDeg8Spec_props (ws : List ScDeg8RoundWitness) (st : ByteArray) (cl : EF3) (ch : ByteArray)
    (hok : (scDeg8Spec ws st cl ch).1)
    (hchCan : ∀ i, 24 * (i + 1) ≤ ch.size → (decodeEF3_24 (ch.extract (24 * i) (24 * (i + 1)))).canonical)
    (hchMod : ch.size % 24 = 0) :
    let (_, (st', cl', ch'), _) := scDeg8Spec ws st cl ch
    (ws ≠ [] → st'.size = 32 ∧ cl'.canonical) ∧
    (scDeg8Stream ws).size = 192 * ws.length ∧
    ch'.size = ch.size + 24 * ws.length ∧
    (∀ i, 24 * (i + 1) ≤ ch'.size → (decodeEF3_24 (ch'.extract (24 * i) (24 * (i + 1)))).canonical) := by
  induction ws generalizing st cl ch with
  | nil =>
    refine ⟨fun h => absurd rfl h, rfl, by simp [scDeg8Spec], hchCan⟩
  | cons w rem ih =>
    rcases hok with ⟨⟨hm192, _, _, hsqz, _⟩, hokRem⟩
    let stObs := obsSpec st w.msg192
    let st1 := (sqzEfIter w.sqzK stObs).1
    let r := (sqzEfIter w.sqzK stObs).2
    let cl1 := scDeg8RoundSpec cl (decodeEF3_24 (w.msg192.extract 0 24)) (decodeEF3List (w.msg192.extract 24 192) 7) r
    let ch1 := ch ++ encodeEF3_24 r
    have hrC : r.canonical := sqzEfIter_canonical w.sqzK stObs hsqz
    have hch1Sz : ch1.size = ch.size + 24 := by dsimp only [ch1]; rw [rh_ba_size_append, rh_encodeEF3_24_size]
    have hch1Can : ∀ i, 24 * (i + 1) ≤ ch1.size → (decodeEF3_24 (ch1.extract (24 * i) (24 * (i + 1)))).canonical := by
      intro i hi
      by_cases hlt : 24 * (i + 1) ≤ ch.size
      · rw [show ch1.extract (24 * i) (24 * (i + 1)) = ch.extract (24 * i) (24 * (i + 1)) from
            rh_extract_append_lt (by omega) hlt]
        exact hchCan i hlt
      · rw [show ch1.extract (24 * i) (24 * (i + 1)) = (encodeEF3_24 r).extract (24 * i - ch.size) (24 * (i + 1) - ch.size) from
            rh_extract_append_ge (by omega) (by omega) hi]
        rw [show 24 * i - ch.size = 0 by omega, show 24 * (i + 1) - ch.size = 24 by omega,
            ← rh_encodeEF3_24_size r, rh_ba_extract_full, rh_decodeEF3_24_encode r hrC]
        exact hrC
    have ⟨hstR, hstrR, hszR, hcanR⟩ := ih st1 cl1 ch1 hokRem hch1Can (by omega)
    refine ⟨?_, ?_, ?_, hcanR⟩
    · intro _
      cases rem with
      | nil => exact ⟨rh_sqzEfIter_st_size _ _, EF3.add_canonical _ _⟩
      | cons _ _ => exact hstR (List.cons_ne_nil _ _)
    · dsimp only [scDeg8Stream]; rw [rh_ba_size_append, hm192, hstrR, List.length_cons]; omega
    · simp only [scDeg8Spec, scDeg8Step, List.length_cons]; rw [hszR, hch1Sz]; omega

private theorem rh_scDeg2Run_props (thresh : Int) (ws : List ScDeg2RoundWitness) (st : ByteArray) (cl : EF3) (ch : ByteArray)
    (hok : (scDeg2Run thresh ws st cl ch).1)
    (hchCan : ∀ i, 24 * (i + 1) ≤ ch.size → (decodeEF3_24 (ch.extract (24 * i) (24 * (i + 1)))).canonical)
    (hchMod : ch.size % 24 = 0) :
    let (_, (st', cl', ch'), _) := scDeg2Run thresh ws st cl ch
    (ws ≠ [] → st'.size = 32 ∧ cl'.canonical) ∧
    (scDeg2Stream thresh ws).size = (if thresh = 0 then 48 else 56) * ws.length ∧
    ch'.size = ch.size + 24 * ws.length ∧
    (∀ i, 24 * (i + 1) ≤ ch'.size → (decodeEF3_24 (ch'.extract (24 * i) (24 * (i + 1)))).canonical) := by
  induction ws generalizing st cl ch with
  | nil =>
    refine ⟨fun h => absurd rfl h, by simp [scDeg2Stream, show ByteArray.empty.size = 0 from rfl], by simp [scDeg2Run], hchCan⟩
  | cons w rem ih =>
    rcases hok with ⟨⟨hm48, _, _, hpow, hsqz, _⟩, hokRem⟩
    let stObs := obsSpec st w.msg48
    let stPow := if thresh = 0 then stObs else chkPowNext stObs w.nonce8
    let st1 := (sqzEfIter w.sqzK stPow).1
    let r := (sqzEfIter w.sqzK stPow).2
    let cl1 := scDeg2RoundSpec cl (decodeEF3_24 (w.msg48.extract 0 24)) (decodeEF3_24 (w.msg48.extract 24 48)) r
    let ch1 := ch ++ encodeEF3_24 r
    have hrC : r.canonical := sqzEfIter_canonical w.sqzK stPow hsqz
    have hch1Sz : ch1.size = ch.size + 24 := by dsimp only [ch1]; rw [rh_ba_size_append, rh_encodeEF3_24_size]
    have hch1Can : ∀ i, 24 * (i + 1) ≤ ch1.size → (decodeEF3_24 (ch1.extract (24 * i) (24 * (i + 1)))).canonical := by
      intro i hi
      by_cases hlt : 24 * (i + 1) ≤ ch.size
      · rw [show ch1.extract (24 * i) (24 * (i + 1)) = ch.extract (24 * i) (24 * (i + 1)) from
            rh_extract_append_lt (by omega) hlt]
        exact hchCan i hlt
      · rw [show ch1.extract (24 * i) (24 * (i + 1)) = (encodeEF3_24 r).extract (24 * i - ch.size) (24 * (i + 1) - ch.size) from
            rh_extract_append_ge (by omega) (by omega) hi]
        rw [show 24 * i - ch.size = 0 by omega, show 24 * (i + 1) - ch.size = 24 by omega,
            ← rh_encodeEF3_24_size r, rh_ba_extract_full, rh_decodeEF3_24_encode r hrC]
        exact hrC
    have ⟨hstR, hstrR, hszR, hcanR⟩ := ih st1 cl1 ch1 hokRem hch1Can (by omega)
    refine ⟨?_, ?_, ?_, hcanR⟩
    · intro _
      cases rem with
      | nil => exact ⟨rh_sqzEfIter_st_size _ _, EF3.add_canonical _ _⟩
      | cons _ _ => exact hstR (List.cons_ne_nil _ _)
    · dsimp only [scDeg2Stream]; rw [rh_ba_size_append, hstrR, List.length_cons]
      by_cases hth : thresh = 0
      · simp only [hth, ↓reduceIte]; rw [hm48]; omega
      · simp only [hth, ↓reduceIte]; rw [rh_ba_size_append, hm48, (hpow hth).1]; omega
    · simp only [scDeg2Run, scDeg2Step, List.length_cons]; rw [hszR, hch1Sz]; omega

private theorem rh_packedBound_isPack17 {M : Nat} {v : Int} (hM : M ≤ 128 * 256 ^ 16) (h : PackedBound M v) :
    IsPack17 v := by
  rcases h with ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  have hlt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  exact ⟨x0, x1, x2, by omega, by omega, by omega, rfl⟩

private theorem rh_unpack17EF3_of_packed {x0 x1 x2 : Nat}
    (hx0 : x0 < 128 * 256 ^ 16) (hx1 : x1 < 128 * 256 ^ 16) (hx2 : x2 < 128 * 256 ^ 16) :
    unpack17EF3 (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) =
      ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ :=
  unpack17EF3_of_slots x0 x1 x2 hx0 hx1 hx2

private theorem rh_unpack17EF3_canonical (v : Int) : (unpack17EF3 v).canonical := by
  unfold unpack17EF3 EF3.canonical FpCanon
  exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem rh_unpack17EF3_pack17 (a : EF3) (ha : a.canonical) : unpack17EF3 (pack17 a) = a := by
  have hpk := pack17_packedBound a ha
  rcases hpk with ⟨x0, x1, x2, hx0, hx1, hx2, heq⟩
  have hPlt : PNat < 128 * 256 ^ 16 := by decide
  have hPlt17 : PNat < 256 ^ 17 := by decide
  rw [heq, rh_unpack17EF3_of_packed (by omega) (by omega) (by omega),
      ← unpack17_of_packed (by omega) (by omega) (by omega), ← heq]
  have ha0 := fpCanon_toNat_lt ha.1; have ha1 := fpCanon_toNat_lt ha.2.1; have ha2 := fpCanon_toNat_lt ha.2.2
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  have hpeq : pack17 a = Int.ofNat (a.c0.toNat + 256 ^ 17 * (a.c1.toNat + 256 ^ 17 * a.c2.toNat)) := by
    unfold pack17; rw [hB1, hB2, ← ofNat_toNat_eq ha.1.1, ← ofNat_toNat_eq ha.2.1.1, ← ofNat_toNat_eq ha.2.2.1]
    have hn : a.c0.toNat + a.c1.toNat * 256 ^ 17 + a.c2.toNat * (256 ^ 17 * 256 ^ 17) =
        a.c0.toNat + 256 ^ 17 * (a.c1.toNat + 256 ^ 17 * a.c2.toNat) := by
      rw [Nat.mul_add, Nat.mul_comm (256 ^ 17) a.c1.toNat, Nat.mul_comm a.c2.toNat (256 ^ 17 * 256 ^ 17), Nat.mul_assoc]; omega
    simpa only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.toNat_natCast] using congrArg Int.ofNat hn
  rw [hpeq, unpack17_of_packed (by omega) (by omega) (by omega),
      ofNat_toNat_eq ha.1.1, ofNat_toNat_eq ha.2.1.1, ofNat_toNat_eq ha.2.2.1,
      Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2]

private theorem rh_packedBound_add {M1 M2 : Nat} {u v : Int}
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) : PackedBound (M1 + M2) (u + v) := by
  rcases hu with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  rcases hv with ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩
  refine ⟨x0 + y0, x1 + y1, x2 + y2, by omega, by omega, by omega, ?_⟩
  have hnat : (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) + (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2)) =
      (x0 + y0) + 256 ^ 17 * ((x1 + y1) + 256 ^ 17 * (x2 + y2)) := by
    simp only [Nat.mul_add]; omega
  simpa only [Int.ofNat_eq_natCast, Int.natCast_add] using congrArg Int.ofNat hnat

private theorem rh_packedBound_add_unpack {M1 M2 : Nat} {u v : Int} (hM : M1 + M2 ≤ 128 * 256 ^ 16)
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) :
    unpack17EF3 (u + v) = EF3.add (unpack17EF3 u) (unpack17EF3 v) := by
  rcases hu with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  rcases hv with ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩
  have hadd : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) + Int.ofNat (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2)) =
      Int.ofNat ((x0 + y0) + 256 ^ 17 * ((x1 + y1) + 256 ^ 17 * (x2 + y2))) := by
    have hnat : (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) + (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2)) =
        (x0 + y0) + 256 ^ 17 * ((x1 + y1) + 256 ^ 17 * (x2 + y2)) := by simp only [Nat.mul_add]; omega
    simpa only [Int.ofNat_eq_natCast, Int.natCast_add] using congrArg Int.ofNat hnat
  rw [hadd, rh_unpack17EF3_of_packed (by omega) (by omega) (by omega),
      rh_unpack17EF3_of_packed (by omega) (by omega) (by omega),
      rh_unpack17EF3_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.add fAdd; dsimp only
  have hm : ∀ a b : Nat, Int.ofNat (a + b) % P = (Int.ofNat a % P + Int.ofNat b % P) % P := fun a b => by
    change (Int.ofNat a + Int.ofNat b) % P = _; rw [Int.add_emod]
  rw [hm x0 y0, hm x1 y1, hm x2 y2]

private theorem rh_mulCol17Pk_packedBound (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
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
      rw [c1 y0 a1 B, c2 y0 a2 B, c1 y1 a0 B, c2 y1 a1 B, c1 y2 u2 B, c2 y2 a0 B]
      omega
    simpa only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.toNat_natCast] using congrArg Int.ofNat hnat

private theorem rh_unpack17EF3_mulCol17Pk (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    unpack17EF3 (mulCol17Pk (colsk a) b) = EF3.mul a b := by
  have hbd := rh_mulCol17Pk_packedBound a b ha hb
  rcases hbd with ⟨x0, x1, x2, h0, h1, h2, hv⟩
  have hlt : 3 * PNat * PNat < 128 * 256 ^ 16 := by decide
  have hlt17 : 3 * PNat * PNat < 256 ^ 17 := by decide
  rw [hv, rh_unpack17EF3_of_packed (by omega) (by omega) (by omega),
      ← unpack17_of_packed (by omega) (by omega) (by omega), ← hv]
  exact unpack17_mulCol17Pk a b ha hb

private theorem rh_hornerValid_of_packedBound (a : EF3) (ha : a.canonical) (M0 Mc : Nat)
    (hM0 : M0 ≤ 128 * 256 ^ 16) (hStep : 3 * PNat * PNat + Mc ≤ 128 * 256 ^ 16)
    (c0 : Int) (cs : List Int) (hc0 : PackedBound M0 c0) (hcs : ∀ c ∈ cs, PackedBound Mc c) :
    HornerValid a c0 cs ∧
    unpack17EF3 (hornerPack17 a c0 cs) =
      (cs.map unpack17EF3).foldl (fun acc x => EF3.add (EF3.mul acc a) x) (unpack17EF3 c0) := by
  induction cs generalizing c0 M0 with
  | nil => exact ⟨rh_packedBound_isPack17 hM0 hc0, rfl⟩
  | cons c rest ih =>
    have hc : PackedBound Mc c := hcs c (by simp)
    have hrest : ∀ x ∈ rest, PackedBound Mc x := fun x hx => hcs x (by simp [hx])
    have hprod := rh_mulCol17Pk_packedBound a (unpack17EF3 c0) ha (rh_unpack17EF3_canonical c0)
    have hnext := rh_packedBound_add hprod hc
    have ⟨hV, hU⟩ := ih (3 * PNat * PNat + Mc) hStep (mulCol17Pk (colsk a) (unpack17EF3 c0) + c) hnext hrest
    refine ⟨⟨rh_packedBound_isPack17 hM0 hc0, packedBound_fitsNum (by omega) hc, hV⟩, ?_⟩
    simp only [hornerPack17, List.map_cons, List.foldl_cons]
    rw [hU, rh_packedBound_add_unpack hStep hprod hc,
        rh_unpack17EF3_mulCol17Pk a _ ha (rh_unpack17EF3_canonical c0), EF3.mul_comm]

private theorem rh_horner_pack17_canon (alpha : EF3) (ha : alpha.canonical) (x0 : EF3) (xs : List EF3)
    (hx0 : x0.canonical) (hxs : ∀ x ∈ xs, x.canonical) :
    HornerValid alpha (pack17 x0) (xs.map pack17) ∧
    unpack17EF3 (hornerPack17 alpha (pack17 x0) (xs.map pack17)) = EF3.horner alpha (x0 :: xs) := by
  have hcs : ∀ c ∈ xs.map pack17, PackedBound PNat c := by
    intro c hc; rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩; exact pack17_packedBound x (hxs x hx)
  have ⟨hV, hU⟩ := rh_hornerValid_of_packedBound alpha ha PNat PNat (by decide) (by decide)
    (pack17 x0) (xs.map pack17) (pack17_packedBound x0 hx0) hcs
  refine ⟨hV, ?_⟩
  rw [hU, rh_unpack17EF3_pack17 x0 hx0]
  have hmapGen : ∀ l : List EF3, (∀ x ∈ l, x.canonical) → (l.map pack17).map unpack17EF3 = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons]
      rw [rh_unpack17EF3_pack17 y (hl y (by simp)), ih (fun z hz => hl z (by simp [hz]))]
  rw [hmapGen xs hxs]
  unfold EF3.horner; simp only [List.foldl_cons]
  have hz : EF3.add (EF3.mul EF3.zero alpha) x0 = x0 := by
    have hzm : EF3.mul EF3.zero alpha = EF3.zero := by unfold EF3.mul EF3.zero; simp
    rw [hzm]
    cases x0 with | mk c0 c1 c2 =>
    unfold EF3.add EF3.zero fAdd; simp only [Int.zero_add]
    congr 1
    · exact Int.emod_eq_of_lt hx0.1.1 hx0.1.2
    · exact Int.emod_eq_of_lt hx0.2.1.1 hx0.2.1.2
    · exact Int.emod_eq_of_lt hx0.2.2.1 hx0.2.2.2
  rw [hz]

private theorem rh_concatBytes_chunks24 (bs : ByteArray) (off k : Nat) (hsz : off + 24 * k ≤ bs.size) :
    concatBytes ((List.range k).map (fun i => bs.extract (off + 24 * i) (off + 24 * (i + 1)))) =
      bs.extract off (off + 24 * k) := by
  induction k generalizing off with
  | zero =>
    simp only [List.range_zero, List.map_nil, concatBytes, Nat.mul_zero, Nat.add_zero]
    apply ba_ext; rw [ba_data_extract bs off off (Nat.le_refl _)]
    apply Array.toList_inj.mp; simp [ByteArray.empty, ByteArray.emptyWithCapacity]; rfl
  | succ m ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [concatBytes, Nat.mul_zero, Nat.add_zero]
    have hmap : (List.range m).map ((fun i => bs.extract (off + 24 * i) (off + 24 * (i + 1))) ∘ Nat.succ) =
        (List.range m).map (fun i => bs.extract ((off + 24) + 24 * i) ((off + 24) + 24 * (i + 1))) := by
      apply List.map_congr_left
      intro i _; simp only [Function.comp_apply]
      have h1 : off + 24 * (i + 1) = (off + 24) + 24 * i := by omega
      have h2 : off + 24 * (i + 1 + 1) = (off + 24) + 24 * (i + 1) := by omega
      rw [h1, h2]
    rw [hmap, ih (off + 24) (by omega)]
    have ha : off + 24 + 24 * m = off + 24 * (m + 1) := by omega
    rw [ha]
    apply ba_ext
    rw [ba_data_append, ba_data_extract bs off (off + 24) (by omega),
        ba_data_extract bs (off + 24) (off + 24 * (m + 1)) (by omega),
        ba_data_extract bs off (off + 24 * (m + 1)) (by omega)]
    apply Array.toList_inj.mp
    simp only [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop]
    have hdrop : (bs.data.toList.drop off).take 24 ++ (bs.data.toList.drop (off + 24)).take (24 * m) =
        (bs.data.toList.drop off).take (24 + 24 * m) := by
      rw [← List.drop_drop]
      exact (List.take_add (l := bs.data.toList.drop off) (i := 24) (j := 24 * m)).symm
    simpa only [show off + 24 - off = 24 by omega, show off + 24 * (m + 1) - (off + 24) = 24 * m by omega,
                show off + 24 * (m + 1) - off = 24 + 24 * m by omega] using hdrop

private theorem rh_list_eq_cons_of_nonempty {α : Type} {l : List α} (h : 0 < l.length) :
    ∃ x xs, l = x :: xs := by
  cases l with
  | nil => simp at h
  | cons x xs => exact ⟨x, xs, rfl⟩

private theorem rh_ef3_add_canon (a b : EF3) : (EF3.add a b).canonical :=
  EF3.add_canonical a b

private theorem rh_ef3_mul_canon (a b : EF3) : (EF3.mul a b).canonical :=
  v2_ef3_mul_canonical a b

private theorem rh_ef3_horner_canon (alpha : EF3) (xs : List EF3) :
    (EF3.horner alpha xs).canonical := by
  unfold EF3.horner
  have hgen : ∀ (l : List EF3) (acc : EF3), acc.canonical →
      (l.foldl (fun a x => EF3.add (EF3.mul a alpha) x) acc).canonical := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons y ys ih => intro acc _; exact ih _ (EF3.add_canonical _ _)
  exact hgen xs EF3.zero ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

private theorem rh_rt_begin {ops ip cs sk alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opBegin)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := sk, altStack := alt,
                        controlStack := .loop ip false :: ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := sk, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (runsTo_begin _ rfl hact hip hop) hnext

private theorem rh_until_true {ops ip loopIp cs sk alt ctrl fn tx idx cfg}
    (hactL : executionIsActive (.loop loopIp false :: ctrl) = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opUntil) :
    RunsTo 1
      { ops, ip, codeSep := cs, stack := encodeBool true :: sk, altStack := alt,
        controlStack := .loop loopIp false :: ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := ip + 1, codeSep := cs, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  apply runsTo_step_eq _ _ .opUntil rfl hip hop
  unfold stepOne
  have htb : toBool (encodeBool true) = true := rfl
  simp only [hactL, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem rh_until_false {ops ip loopIp cs sk alt ctrl fn tx idx cfg}
    (hactL : executionIsActive (.loop loopIp false :: ctrl) = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opUntil) :
    RunsTo 1
      { ops, ip, codeSep := cs, stack := encodeBool false :: sk, altStack := alt,
        controlStack := .loop loopIp false :: ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := loopIp + 1, codeSep := cs, stack := sk, altStack := alt,
        controlStack := .loop loopIp false :: ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  apply runsTo_step_eq _ _ .opUntil rfl hip hop
  unfold stepOne
  have htb : toBool (encodeBool false) = false := rfl
  simp only [hactL, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-! ## Section 3: Phase 1 (Input Validation) & Phase 2 (`CTX` Output Hash + Transcript Init) -/

private theorem fn60_pub_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (pub : ByteArray) (hpubSz : pub.size = 32)
    (hpubCan : ∀ i < 4, FpCanon (Int.ofNat (decodeNatLE (pub.extract (8 * i) (8 * (i + 1))).data.toList)))
    (rest alt : List ByteArray) :
    ∀ k : Nat, k < 4 →
    RunsTo (20 * (4 - k))
      { ops := v2FnOps_60, ip := 9, codeSep := cs,
        stack := pub.extract (8 * k) 32 :: rest, altStack := alt,
        controlStack := .loop 8 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 18, codeSep := cs,
        stack := ByteArray.empty :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 8 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk96 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x60]) = some v2FnBody_96 from rfl)
  have hf8 := fitsNum_small 8 (by decide)
  have step : ∀ (k : Nat) (hk : k < 4),
      let rem := pub.extract (8 * k) 32
      let next := pub.extract (8 * (k + 1)) 32
      RunsTo 20
        { ops := v2FnOps_60, ip := 9, codeSep := cs,
          stack := rem :: rest, altStack := alt,
          controlStack := .loop 8 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (if k + 1 = 4 then
          { ops := v2FnOps_60, ip := 18, codeSep := cs,
            stack := ByteArray.empty :: rest, altStack := alt,
            controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
         else
          { ops := v2FnOps_60, ip := 9, codeSep := cs,
            stack := next :: rest, altStack := alt,
            controlStack := .loop 8 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) := by
    intro k hk rem next
    have hremSz : rem.size = 32 - 8 * k := by dsimp only [rem]; rw [ba_size_extract pub (8 * k) 32 (by omega), hpubSz]; omega
    have hhdEq : rem.extract 0 8 = pub.extract (8 * k) (8 * (k + 1)) := by
      have h := ba_extract_extract pub (8 * k) 32 0 8 (by omega) (by omega)
      simpa only [Nat.add_zero, show 8 * k + 8 = 8 * (k + 1) by omega] using h
    have hhdSz : (pub.extract (8 * k) (8 * (k + 1))).size = 8 := by
      rw [ba_size_extract pub (8 * k) (8 * (k + 1)) (by omega), hpubSz]; omega
    have htlEq : rem.extract 8 rem.size = next := by
      rw [hremSz]
      have h := ba_extract_extract pub (8 * k) 32 8 (32 - 8 * (k + 1)) (by omega) (by omega)
      simpa only [show 8 * k + 8 = 8 * (k + 1) by omega,
                  show 8 + (32 - 8 * (k + 1)) = 32 - 8 * k by omega,
                  show 8 * (k + 1) + (32 - 8 * (k + 1)) = 32 by omega] using h
    have hnextSz : next.size = 32 - 8 * (k + 1) := by dsimp only [next]; rw [ba_size_extract pub (8 * (k + 1)) 32 (by omega), hpubSz]; omega
    have hPre : RunsTo 19
        { ops := v2FnOps_60, ip := 9, codeSep := cs,
          stack := rem :: rest, altStack := alt,
          controlStack := .loop 8 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_60, ip := 17, codeSep := cs,
          stack := encodeBool (next.size == 0) :: next :: rest, altStack := alt,
          controlStack := .loop 8 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 11 + (1 + (1 + (1 + 0)))))))) (by decide)
      apply rt_smallInt 8 hactL (ip60 9 (by decide)) (by rw [ops60_c0 9 (by decide)]; rfl)
      apply rt_split hcfg hactL (ip60 10 (by decide)) (by rw [ops60_c0 10 (by decide)]; rfl) hf8 (by omega)
      rw [hhdEq, htlEq]
      apply rt_swap hactL (ip60 11 (by decide)) (by rw [ops60_c0 11 (by decide)]; rfl)
      apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hactL (ip60 12 (by decide)) (by rw [ops60_c0 12 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn96_UNP_F hactL (ip60 13 (by decide)) (by rw [ops60_c0 13 (by decide)]; rfl) hlk96 decode_v2FnBody_96
        ⟨hcfg, htbl, rfl, rfl, rfl, pub.extract (8 * k) (8 * (k + 1)), next :: rest, hhdSz, hpubCan k hk, rfl, rfl⟩
      apply rt_drop hactL (ip60 14 (by decide)) (by rw [ops60_c0 14 (by decide)]; rfl)
      apply rt_size hactL (ip60 15 (by decide)) (by rw [ops60_c0 15 (by decide)]; rfl)
      apply rt_not hcfg hactL (ip60 16 (by decide)) (by rw [ops60_c0 16 (by decide)]; rfl) (fitsNum_small next.data.size (by change next.size < 256 ^ 10; omega))
      rw [rh_encodeNotInt_nat]
      exact runsTo_refl _
    by_cases hlast : k + 1 = 4
    · rw [ite_eq_left hlast]
      have hnextEmpty : next = ByteArray.empty := by
        apply ba_ext; dsimp only [next]
        rw [show 8 * (k + 1) = 32 by omega, ba_data_extract pub 32 32 (Nat.le_refl _)]
        apply Array.toList_inj.mp; simp [ByteArray.empty, ByteArray.emptyWithCapacity]; rfl
      have hsz0 : (next.size == 0) = true := by rw [hnextSz, hlast]; rfl
      rw [hsz0, hnextEmpty] at hPre
      exact runsTo_trans hPre (rh_until_true hactL (ip60 17 (by decide)) (by rw [ops60_c0 17 (by decide)]; rfl))
    · rw [ite_eq_right hlast]
      have hszNe : (next.size == 0) = false := by rw [hnextSz]; simp [BEq.beq]; omega
      rw [hszNe] at hPre
      exact runsTo_trans hPre (rh_until_false hactL (ip60 17 (by decide)) (by rw [ops60_c0 17 (by decide)]; rfl))
  intro k hk
  have hc : k = 3 ∨ k = 2 ∨ k = 1 ∨ k = 0 := by omega
  have h3 : RunsTo 20
      { ops := v2FnOps_60, ip := 9, codeSep := cs, stack := pub.extract 24 32 :: rest, altStack := alt,
        controlStack := .loop 8 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 18, codeSep := cs, stack := ByteArray.empty :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    simpa only [show 8 * 3 = 24 by rfl, ↓reduceIte] using (step 3 (by decide))
  have h2 : RunsTo 40
      { ops := v2FnOps_60, ip := 9, codeSep := cs, stack := pub.extract 16 32 :: rest, altStack := alt,
        controlStack := .loop 8 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 18, codeSep := cs, stack := ByteArray.empty :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
    runsTo_trans (by simpa only [show 8 * 2 = 16 by rfl, show 8 * (2 + 1) = 24 by rfl, show (2 + 1 = 4) ↔ False by decide, ↓reduceIte] using (step 2 (by decide))) h3
  have h1 : RunsTo 60
      { ops := v2FnOps_60, ip := 9, codeSep := cs, stack := pub.extract 8 32 :: rest, altStack := alt,
        controlStack := .loop 8 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 18, codeSep := cs, stack := ByteArray.empty :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
    runsTo_trans (by simpa only [show 8 * 1 = 8 by rfl, show 8 * (1 + 1) = 16 by rfl, show (1 + 1 = 4) ↔ False by decide, ↓reduceIte] using (step 1 (by decide))) h2
  have h0 : RunsTo 80
      { ops := v2FnOps_60, ip := 9, codeSep := cs, stack := pub.extract 0 32 :: rest, altStack := alt,
        controlStack := .loop 8 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 18, codeSep := cs, stack := ByteArray.empty :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
    runsTo_trans (by simpa only [show 8 * 0 = 0 by rfl, show 8 * (0 + 1) = 8 by rfl, show (0 + 1 = 4) ↔ False by decide, ↓reduceIte] using (step 0 (by decide))) h1
  rcases hc with rfl | rfl | rfl | rfl
  · exact h3
  · exact h2
  · exact h1
  · exact h0

private theorem fn60_phase1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (shared phead pub : ByteArray) (alt : List ByteArray)
    (hpubSz : pub.size = 32)
    (hpubCan : ∀ i < 4, FpCanon (Int.ofNat (decodeNatLE (pub.extract (8 * i) (8 * (i + 1))).data.toList)))
    (hpheadSz : phead.size = 6640) :
    RunsTo 96
      { ops := v2FnOps_60, ip := 0, codeSep := cs,
        stack := [shared, phead, pub], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 25, codeSep := cs,
        stack := [shared, phead, pub], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hf1 := fitsNum_small 1 (by decide)
  have hf2 := fitsNum_small 2 (by decide)
  have hf3 := fitsNum_small 3 (by decide)
  have hf32 := fitsNum_small 32 (by decide)
  have hf6640 := fitsNum_small 6640 (by decide)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (80 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))) (by decide)
  apply rt_depth hact (ip60 0 (by decide)) (by rw [ops60_c0 0 (by decide)]; rfl)
  apply rt_smallInt 3 hact (ip60 1 (by decide)) (by rw [ops60_c0 1 (by decide)]; rfl)
  apply rt_numEqVerify hcfg hact (ip60 2 (by decide)) (by rw [ops60_c0 2 (by decide)]; rfl) hf3 hf3 rfl
  apply rt_smallInt 2 hact (ip60 3 (by decide)) (by rw [ops60_c0 3 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 4 (by decide)) (by rw [ops60_c0 4 (by decide)]; rfl) hf2 (by rfl)
  apply rt_size hact (ip60 5 (by decide)) (by rw [ops60_c0 5 (by decide)]; rfl)
  change RunsTo _ { ops := v2FnOps_60, ip := 6, codeSep := cs, stack := encodeScriptNum (Int.ofNat pub.size) :: pub :: [shared, phead, pub], altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
  rw [hpubSz]
  apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip60 6 (by decide)) (by rw [ops60_c0 6 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_32]
  apply rt_numEqVerify hcfg hact (ip60 7 (by decide)) (by rw [ops60_c0 7 (by decide)]; rfl) hf32 hf32 rfl
  apply rh_rt_begin hact (ip60 8 (by decide)) (by rw [ops60_c0 8 (by decide)]; rfl)
  have hpub0 : pub = pub.extract (8 * 0) 32 := by
    rw [Nat.mul_zero, ← hpubSz, rh_ba_extract_full]
  have hpubLoop := fn60_pub_loop tx idx cfg fn hcfg htbl cs ctrl hact pub hpubSz hpubCan [shared, phead, pub] alt 0 (by decide)
  rw [← hpub0] at hpubLoop
  refine runsTo_trans hpubLoop ?_
  apply rt_drop hact (ip60 18 (by decide)) (by rw [ops60_c0 18 (by decide)]; rfl)
  apply rt_smallInt 1 hact (ip60 19 (by decide)) (by rw [ops60_c0 19 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 20 (by decide)) (by rw [ops60_c0 20 (by decide)]; rfl) hf1 (by rfl)
  apply rt_size hact (ip60 21 (by decide)) (by rw [ops60_c0 21 (by decide)]; rfl)
  change RunsTo _ { ops := v2FnOps_60, ip := 22, codeSep := cs, stack := encodeScriptNum (Int.ofNat phead.size) :: phead :: [shared, phead, pub], altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
  rw [hpheadSz]
  apply rt_nip hact (ip60 22 (by decide)) (by rw [ops60_c0 22 (by decide)]; rfl)
  apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x19]) hcfg hact (ip60 23 (by decide)) (by rw [ops60_c0 23 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_6640]
  apply rt_numEqVerify hcfg hact (ip60 24 (by decide)) (by rw [ops60_c0 24 (by decide)]; rfl) hf6640 hf6640 rfl
  exact runsTo_refl _

private theorem fn60_ctx_body (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (k : Nat) (hk : k < tx.outputs.size) (hltN : tx.outputs.size < 100000)
    (hok : OkCtxOutput (tx.outputs[k]'hk))
    (acc : ByteArray) (haccSz : (acc ++ serializeOutputVm (tx.outputs[k]'hk)).size ≤ 10000)
    (rest alt : List ByteArray) :
    let n := tx.outputs.size
    let acc' := acc ++ serializeOutputVm (tx.outputs[k]'hk)
    RunsTo 43
      { ops := v2FnOps_60, ip := 32, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat n) :: acc :: rest,
        altStack := alt, controlStack := .loop 31 false :: ctrl, fnTable := fn,
        tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (if k + 1 = n then
        { ops := v2FnOps_60, ip := 75, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) :: acc' :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none }
       else
        { ops := v2FnOps_60, ip := 32, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) :: acc' :: rest,
          altStack := alt, controlStack := .loop 31 false :: ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none }) := by
  intro n acc'
  have hactL : executionIsActive (.loop 31 false :: ctrl) = true := by simp [executionIsActive, hact]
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
    dsimp only [v8, uLeBytes]; exact rh_padScriptNum_some_of_isSome _ 8 hpVal
  have hpadCat : padScriptNum (encodeScriptNum (Int.ofNat cat.size)) 1 = some c1 := by
    dsimp only [c1, uLeBytes]; exact rh_padScriptNum_some_of_isSome _ 1 hpCat
  have hpadCom : padScriptNum (encodeScriptNum (Int.ofNat com.size)) 2 = some m2 := by
    dsimp only [m2, uLeBytes]; exact rh_padScriptNum_some_of_isSome _ 2 hpCom
  have hpadAmt : padScriptNum (encodeScriptNum (outputTokenAmount o)) 8 = some a8 := by
    dsimp only [a8, uLeBytes]; exact rh_padScriptNum_some_of_isSome _ 8 hpAmt
  have hpadLb  : padScriptNum (encodeScriptNum (Int.ofNat lb.size)) 4 = some l4 := by
    dsimp only [l4, uLeBytes]; exact rh_padScriptNum_some_of_isSome _ 4 hpLb
  have hserDef : serializeOutputVm o = ((((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) ++ a8) ++ (l4 ++ lb)) := by
    unfold serializeOutputVm
    dsimp only [v8, c1, m2, a8, l4, cat, com, lb]
    simp only [rh_ba_append_assoc, Int.ofNat_eq_natCast]
  have hserSz : ((((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) ++ a8) ++ (l4 ++ lb)).size ≤ 10000 := by
    rw [← hserDef]
    have hle : (serializeOutputVm o).size ≤ (acc ++ serializeOutputVm o).size := by rw [rh_ba_size_append]; omega
    have hacc' : (acc ++ serializeOutputVm o).size ≤ 10000 := haccSz
    omega
  have hserSum : v8.size + c1.size + cat.size + m2.size + com.size + a8.size + l4.size + lb.size ≤ 10000 := by
    simp only [rh_ba_size_append] at hserSz; omega
  have hfk : FitsNum (Int.ofNat k) := fitsNum_small k (by omega)
  have hfn : FitsNum (Int.ofNat n) := fitsNum_small n (by omega)
  have hfk1 : FitsNum (Int.ofNat k + 1) := by
    have : Int.ofNat k + 1 = Int.ofNat (k + 1) := rfl; rw [this]; exact fitsNum_small (k + 1) (by omega)
  have hAmtEnc : encodeTokenAmount o.token = encodeScriptNum (outputTokenAmount o) := by
    cases h : o.token with
    | none => simp [encodeTokenAmount, outputTokenAmount, h]; rfl
    | some t => simp [encodeTokenAmount, outputTokenAmount, h]
  have hf1 := fitsNum_small 1 (by decide)
  have hf2 := fitsNum_small 2 (by decide)
  have hf3 := fitsNum_small 3 (by decide)
  have hf4 := fitsNum_small 4 (by decide)
  have hf8 := fitsNum_small 8 (by decide)
  let tail := encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat n) :: acc :: rest
  let s0 : VmState := {
    ops := v2FnOps_60, ip := 32, codeSep := cs, stack := tail, altStack := alt,
    controlStack := .loop 31 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hBody : RunsTo 42 s0
      { s0 with stack := encodeBool (decide (Int.ofNat n = Int.ofNat (k + 1))) ::
                         encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) :: acc' :: rest, ip := 74 } := by
    dsimp only [s0]
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))))) (by decide)
    -- 32..43: DUP, OUTPUTVALUE, 8, NUM2BIN, OVER, OUTPUTTOKENCAT, SIZE, 1, NUM2BIN, SWAP, CAT, CAT
    apply rt_dup hactL (ip60 32 (by decide)) (by rw [ops60_c1 7 (by decide)]; rfl)
    refine runsTo_trans (step1_outputValue _ k o tail rfl hcfg hactL (ip60 33 (by decide)) (by rw [ops60_c1 8 (by decide)]; rfl) hfk rfl hget) ?_
    apply rt_smallInt 8 hactL (ip60 34 (by decide)) (by rw [ops60_c1 9 (by decide)]; rfl)
    apply rt_num2bin hcfg hactL (ip60 35 (by decide)) (by rw [ops60_c1 10 (by decide)]; rfl) hf8 (by decide) hfVal hpadVal
    apply rt_over hactL (ip60 36 (by decide)) (by rw [ops60_c1 11 (by decide)]; rfl)
    refine runsTo_trans (step1_outputTokenCategory _ k o (v8 :: tail) rfl hcfg hactL (ip60 37 (by decide)) (by rw [ops60_c1 12 (by decide)]; rfl) hfk rfl hget) ?_
    apply rt_size hactL (ip60 38 (by decide)) (by rw [ops60_c1 13 (by decide)]; rfl)
    apply rt_smallInt 1 hactL (ip60 39 (by decide)) (by rw [ops60_c1 14 (by decide)]; rfl)
    apply rt_num2bin hcfg hactL (ip60 40 (by decide)) (by rw [ops60_c1 15 (by decide)]; rfl) hf1 (by decide) (fitsNum_small cat.data.size (by omega)) (by exact hpadCat)
    apply rt_swap hactL (ip60 41 (by decide)) (by rw [ops60_c1 16 (by decide)]; rfl)
    apply rt_cat hcfg hactL (ip60 42 (by decide)) (by rw [ops60_c1 17 (by decide)]; rfl) (by change (c1 ++ cat).size ≤ 10000; rw [rh_ba_size_append]; omega)
    apply rt_cat hcfg hactL (ip60 43 (by decide)) (by rw [ops60_c1 18 (by decide)]; rfl) (by change (v8 ++ (c1 ++ cat)).size ≤ 10000; simp only [rh_ba_size_append]; omega)
    -- 44..56: OVER, OUTPUTTOKENCOM, SIZE, 2, NUM2BIN, SWAP, CAT, CAT, OVER, OUTPUTTOKENAMT, 8, NUM2BIN, CAT
    apply rt_over hactL (ip60 44 (by decide)) (by rw [ops60_c1 19 (by decide)]; rfl)
    refine runsTo_trans (step1_outputTokenCommitment _ k o ((v8 ++ (c1 ++ cat)) :: tail) rfl hcfg hactL (ip60 45 (by decide)) (by rw [ops60_c1 20 (by decide)]; rfl) hfk rfl hget (by change com.size ≤ 10000; omega)) ?_
    apply rt_size hactL (ip60 46 (by decide)) (by rw [ops60_c1 21 (by decide)]; rfl)
    apply rt_smallInt 2 hactL (ip60 47 (by decide)) (by rw [ops60_c1 22 (by decide)]; rfl)
    apply rt_num2bin hcfg hactL (ip60 48 (by decide)) (by rw [ops60_c1 23 (by decide)]; rfl) hf2 (by decide) (fitsNum_small com.data.size (by omega)) (by exact hpadCom)
    apply rt_swap hactL (ip60 49 (by decide)) (by rw [ops60_c1 24 (by decide)]; rfl)
    apply rt_cat hcfg hactL (ip60 50 (by decide)) (by rw [ops60_c1 25 (by decide)]; rfl) (by change (m2 ++ com).size ≤ 10000; rw [rh_ba_size_append]; omega)
    apply rt_cat hcfg hactL (ip60 51 (by decide)) (by rw [ops60_c1 26 (by decide)]; rfl) (by change ((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)).size ≤ 10000; simp only [rh_ba_size_append]; omega)
    apply rt_over hactL (ip60 52 (by decide)) (by rw [ops60_c1 27 (by decide)]; rfl)
    refine runsTo_trans (step1_outputTokenAmount _ k o (((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) :: tail) rfl hcfg hactL (ip60 53 (by decide)) (by rw [ops60_c1 28 (by decide)]; rfl) hfk rfl hget) ?_
    rw [hAmtEnc]
    apply rt_smallInt 8 hactL (ip60 54 (by decide)) (by rw [ops60_c1 29 (by decide)]; rfl)
    apply rt_num2bin hcfg hactL (ip60 55 (by decide)) (by rw [ops60_c1 30 (by decide)]; rfl) hf8 (by decide) hfAmt hpadAmt
    apply rt_cat hcfg hactL (ip60 56 (by decide)) (by rw [ops60_c1 31 (by decide)]; rfl) (by change ((((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) ++ a8)).size ≤ 10000; simp only [rh_ba_size_append]; omega)
    -- 57..64: OVER, OUTPUTBYTECODE, SIZE, 4, NUM2BIN, SWAP, CAT, CAT
    apply rt_over hactL (ip60 57 (by decide)) (by rw [ops60_c2 0 (by decide)]; rfl)
    refine runsTo_trans (step1_outputBytecode _ k o ((((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) ++ a8) :: tail) rfl hcfg hactL (ip60 58 (by decide)) (by rw [ops60_c2 1 (by decide)]; rfl) hfk rfl hget (by change lb.size ≤ 10000; omega)) ?_
    apply rt_size hactL (ip60 59 (by decide)) (by rw [ops60_c2 2 (by decide)]; rfl)
    apply rt_smallInt 4 hactL (ip60 60 (by decide)) (by rw [ops60_c2 3 (by decide)]; rfl)
    apply rt_num2bin hcfg hactL (ip60 61 (by decide)) (by rw [ops60_c2 4 (by decide)]; rfl) hf4 (by decide) (fitsNum_small lb.data.size (by omega)) (by exact hpadLb)
    apply rt_swap hactL (ip60 62 (by decide)) (by rw [ops60_c2 5 (by decide)]; rfl)
    apply rt_cat hcfg hactL (ip60 63 (by decide)) (by rw [ops60_c2 6 (by decide)]; rfl) (by change (l4 ++ lb).size ≤ 10000; rw [rh_ba_size_append]; omega)
    apply rt_cat hcfg hactL (ip60 64 (by decide)) (by rw [ops60_c2 7 (by decide)]; rfl) (by exact hserSz)
    rw [← hserDef]
    -- 65..73: 3 ROLL, SWAP, CAT, ROT, ROT, 1ADD, 2DUP, NUMEQUAL
    apply rt_smallInt 3 hactL (ip60 65 (by decide)) (by rw [ops60_c2 8 (by decide)]; rfl)
    apply rt_roll hcfg hactL (ip60 66 (by decide)) (by rw [ops60_c2 9 (by decide)]; rfl) hf3 (by rfl)
    apply rt_swap hactL (ip60 67 (by decide)) (by rw [ops60_c2 10 (by decide)]; rfl)
    apply rt_cat hcfg hactL (ip60 68 (by decide)) (by rw [ops60_c2 11 (by decide)]; rfl) (by exact haccSz)
    apply rt_rot hactL (ip60 69 (by decide)) (by rw [ops60_c2 12 (by decide)]; rfl)
    apply rt_rot hactL (ip60 70 (by decide)) (by rw [ops60_c2 13 (by decide)]; rfl)
    apply rt_1add hcfg hactL (ip60 71 (by decide)) (by rw [ops60_c2 14 (by decide)]; rfl) hfk hfk1
    apply rt_2dup hactL (ip60 72 (by decide)) (by rw [ops60_c2 15 (by decide)]; rfl)
    apply rt_numEq hcfg hactL (ip60 73 (by decide)) (by rw [ops60_c2 16 (by decide)]; rfl) hfn hfk1
    exact runsTo_refl _
  by_cases heq : k + 1 = n
  · rw [ite_eq_left heq]
    have hbT : decide (Int.ofNat n = Int.ofNat (k + 1)) = true := decide_eq_true (by simp only [Int.ofNat_eq_natCast]; omega)
    rw [hbT] at hBody
    exact runsTo_trans hBody (rh_until_true hactL (ip60 74 (by decide)) (by rw [ops60_c2 17 (by decide)]; rfl))
  · rw [ite_eq_right heq]
    have hbF : decide (Int.ofNat n = Int.ofNat (k + 1)) = false := decide_eq_false (by simp only [Int.ofNat_eq_natCast]; omega)
    rw [hbF] at hBody
    exact runsTo_trans hBody (rh_until_false hactL (ip60 74 (by decide)) (by rw [ops60_c2 17 (by decide)]; rfl))

private theorem rh_cost_ph2 (k c : Nat) :
    1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 6 + (1 + (1 + (42 + 39 * (k + 1)) + (1 + (1 + (1 + (c + (1 + (1 + 0)))))))))))))))) =
    64 + 39 * (k + 1) + c := by simp only [Nat.add_zero, Nat.add_assoc]; omega

private theorem rh_cost_ph3 (k c : Nat) :
    1 + (1 + (1 + 39 * (k + 1)) + (1 + (1 + 31 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + 6 + (1 + (1 + (1 + (1 + (1 + (1 + (7 + c) + (1 + (1 + (1 + (1 + (1 + 13 + 0))))))))))))))))))))))) =
    152 + 39 * (k + 1) + c := by simp only [Nat.add_zero, Nat.add_assoc]; omega

private theorem rh_cost_ph5 (k1 k2 c : Nat) :
    1 + (1 + (42 + 39 * (k1 + 1)) + (1 + (1 + (26 + 39 * (k2 + 1)) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + 24 * 12) + (1 + (1 + (1 + (160 + 47 * 11) + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (24 + c) + (1 + (1 + (1 + 13 + 0))))))))))))))))))))))))))))) =
    1188 + 39 * (k1 + 1) + 39 * (k2 + 1) + c := by simp only [Nat.add_zero, Nat.add_assoc]; omega

private theorem rh_cost_ph6 (k1 k2 : Nat) :
    1 + (1 + (1 + (1 + (1 + (1 + 4814 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + 24 + (1 + (1 + (1 + (1 + (1 + 147 + (1 + (1 + (26 + 39 * (k1 + 1)) + (1 + (1 + (26 + 39 * (k2 + 1)) + 0)))))))))))))))))))))))))) =
    5134 + 39 * (k1 + 1) + 39 * (k2 + 1) := by simp only [Nat.add_zero, Nat.add_assoc]; omega

private theorem rh_cost_ph9 (c1 c2 : Nat) :
    1 + (1 + (1 + (1 + (24 + c1) + (1 + (1 + (1 + 13 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 6 + (1 + (1 + (10 + c2) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 18 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))) =
    106 + c1 + c2 := by simp only [Nat.add_zero, Nat.add_assoc]; omega

private theorem rh_cost_ph11 (x : Nat) :
    1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 +
    (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
    (1 + (50 + 15 * x + 18 * 3 + 58 * (17 + 1)) + 0)))))))))))))))))))))))) =
    1176 + 15 * x := by simp only [Nat.add_zero, Nat.add_assoc]; omega

private theorem fn60_phase2_lanes (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (h shared phead pub : ByteArray) (alt : List ByteArray)
    (hhSz : h.size = 32) (hpubSz : pub.size = 32) :
    RunsTo 37
      { ops := v2FnOps_60, ip := 78, codeSep := cs,
        stack := [h, shared, phead, pub], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 115, codeSep := cs,
        stack := [Sha256.sha256 ((((v2InitStBytes ++ ByteArray.mk #[0x00]) ++ v2RootBytes) ++ pub) ++ ctxHashToLanes32 h),
                  shared, phead, pub], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hf4 := fitsNum_small 4 (by decide)
  have hf7 := fitsNum_small 7 (by decide)
  have hs1 : (h.extract 7 h.size).size = 25 := by rw [ba_size_extract h 7 h.size (by omega), hhSz]; decide
  have he1 : (h.extract 7 h.size).extract 0 7 = h.extract 7 14 :=
    ba_extract_extract h 7 h.size 0 7 (by omega) (by omega)
  have hr1 : (h.extract 7 h.size).extract 7 (h.extract 7 h.size).size = h.extract 14 32 := by
    rw [hs1]; have := ba_extract_extract h 7 h.size 7 18 (by omega) (by omega)
    simpa only [hhSz] using this
  have he2 : (h.extract 14 32).extract 0 7 = h.extract 14 21 :=
    ba_extract_extract h 14 32 0 7 (by omega) (by omega)
  have hr2 : (h.extract 14 32).extract 7 (h.extract 14 32).size = h.extract 21 32 := by
    have hsz14 : (h.extract 14 32).size = 18 := by rw [ba_size_extract h 14 32 (by decide), hhSz]; decide
    rw [hsz14]; exact ba_extract_extract h 14 32 7 11 (by omega) (by omega)
  have he3 : (h.extract 21 32).extract 0 7 = h.extract 21 28 :=
    ba_extract_extract h 21 32 0 7 (by omega) (by omega)
  have hl0Sz : (h.extract 0 7).size = 7 := by rw [ba_size_extract h 0 7 (by decide), hhSz]; decide
  have hl1Sz : (h.extract 7 14).size = 7 := by rw [ba_size_extract h 7 14 (by decide), hhSz]; decide
  have hl2Sz : (h.extract 14 21).size = 7 := by rw [ba_size_extract h 14 21 (by decide), hhSz]; decide
  have hl3Sz : (h.extract 21 28).size = 7 := by rw [ba_size_extract h 21 28 (by decide), hhSz]; decide
  have hctSz : (ctxHashToLanes32 h).size = 32 := by
    unfold ctxHashToLanes32; simp only [rh_ba_size_append, hl0Sz, hl1Sz, hl2Sz, hl3Sz]; decide
  have hinitSz : v2InitStBytes.size = 32 := rfl
  have hrootSz : v2RootBytes.size = 32 := rfl
  have hzeroSz : (ByteArray.mk #[0x00]).size = 1 := rfl
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))))))))))))))) (by decide)
  apply rt_smallInt 7 hact (ip60 78 (by decide)) (by rw [ops60_c3 0 (by decide)]; rfl)
  apply rt_split hcfg hact (ip60 79 (by decide)) (by rw [ops60_c3 1 (by decide)]; rfl) hf7 (by rw [hhSz]; decide)
  apply rt_smallInt 7 hact (ip60 80 (by decide)) (by rw [ops60_c3 2 (by decide)]; rfl)
  apply rt_split hcfg hact (ip60 81 (by decide)) (by rw [ops60_c3 3 (by decide)]; rfl) hf7 (by rw [hs1]; decide)
  rw [he1, hr1]
  apply rt_smallInt 7 hact (ip60 82 (by decide)) (by rw [ops60_c3 4 (by decide)]; rfl)
  apply rt_split hcfg hact (ip60 83 (by decide)) (by rw [ops60_c3 5 (by decide)]; rfl) hf7 (by rw [ba_size_extract h 14 32 (by decide), hhSz]; decide)
  rw [he2, hr2]
  apply rt_smallInt 7 hact (ip60 84 (by decide)) (by rw [ops60_c3 6 (by decide)]; rfl)
  apply rt_split hcfg hact (ip60 85 (by decide)) (by rw [ops60_c3 7 (by decide)]; rfl) hf7 (by rw [ba_size_extract h 21 32 (by decide), hhSz]; decide)
  rw [he3]
  apply rt_drop hact (ip60 86 (by decide)) (by rw [ops60_c3 8 (by decide)]; rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip60 87 (by decide)) (by rw [ops60_c3 9 (by decide)]; rfl) (by decide) (by decide)
  apply rt_cat hcfg hact (ip60 88 (by decide)) (by rw [ops60_c3 10 (by decide)]; rfl) (by change (h.extract 21 28 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [rh_ba_size_append, hl3Sz, hzeroSz]; decide)
  apply rt_swap hact (ip60 89 (by decide)) (by rw [ops60_c3 11 (by decide)]; rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip60 90 (by decide)) (by rw [ops60_c3 12 (by decide)]; rfl) (by decide) (by decide)
  apply rt_cat hcfg hact (ip60 91 (by decide)) (by rw [ops60_c3 13 (by decide)]; rfl) (by change (h.extract 14 21 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [rh_ba_size_append, hl2Sz, hzeroSz]; decide)
  apply rt_swap hact (ip60 92 (by decide)) (by rw [ops60_c3 14 (by decide)]; rfl)
  apply rt_cat hcfg hact (ip60 93 (by decide)) (by rw [ops60_c3 15 (by decide)]; rfl) (by change ((h.extract 14 21 ++ ByteArray.mk #[0x00]) ++ (h.extract 21 28 ++ ByteArray.mk #[0x00])).size ≤ 10000; simp only [rh_ba_size_append, hl2Sz, hl3Sz, hzeroSz]; decide)
  apply rt_swap hact (ip60 94 (by decide)) (by rw [ops60_c3 16 (by decide)]; rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip60 95 (by decide)) (by rw [ops60_c3 17 (by decide)]; rfl) (by decide) (by decide)
  apply rt_cat hcfg hact (ip60 96 (by decide)) (by rw [ops60_c3 18 (by decide)]; rfl) (by change (h.extract 7 14 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [rh_ba_size_append, hl1Sz, hzeroSz]; decide)
  apply rt_swap hact (ip60 97 (by decide)) (by rw [ops60_c3 19 (by decide)]; rfl)
  apply rt_cat hcfg hact (ip60 98 (by decide)) (by rw [ops60_c3 20 (by decide)]; rfl) (by change ((h.extract 7 14 ++ ByteArray.mk #[0x00]) ++ ((h.extract 14 21 ++ ByteArray.mk #[0x00]) ++ (h.extract 21 28 ++ ByteArray.mk #[0x00]))).size ≤ 10000; simp only [rh_ba_size_append, hl1Sz, hl2Sz, hl3Sz, hzeroSz]; decide)
  apply rt_swap hact (ip60 99 (by decide)) (by rw [ops60_c3 21 (by decide)]; rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip60 100 (by decide)) (by rw [ops60_c3 22 (by decide)]; rfl) (by decide) (by decide)
  apply rt_cat hcfg hact (ip60 101 (by decide)) (by rw [ops60_c3 23 (by decide)]; rfl) (by change (h.extract 0 7 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [rh_ba_size_append, hl0Sz, hzeroSz]; decide)
  apply rt_swap hact (ip60 102 (by decide)) (by rw [ops60_c3 24 (by decide)]; rfl)
  apply rt_cat hcfg hact (ip60 103 (by decide)) (by rw [ops60_c3 25 (by decide)]; rfl) (by change (ctxHashToLanes32 h).size ≤ 10000; rw [hctSz]; decide)
  apply rt_push (.direct 32) v2InitStBytes hcfg hact (ip60 104 (by decide)) (by rw [ops60_c3 26 (by decide)]; rfl) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip60 105 (by decide)) (by rw [ops60_c3 27 (by decide)]; rfl) (by decide) (by decide)
  apply rt_cat hcfg hact (ip60 106 (by decide)) (by rw [ops60_c3 28 (by decide)]; rfl) (by change (v2InitStBytes ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [rh_ba_size_append, hinitSz, hzeroSz]; decide)
  apply rt_push (.direct 32) v2RootBytes hcfg hact (ip60 107 (by decide)) (by rw [ops60_c3 29 (by decide)]; rfl) (by decide) (by decide)
  apply rt_cat hcfg hact (ip60 108 (by decide)) (by rw [ops60_c3 30 (by decide)]; rfl) (by change ((v2InitStBytes ++ ByteArray.mk #[0x00]) ++ v2RootBytes).size ≤ 10000; simp only [rh_ba_size_append, hinitSz, hrootSz, hzeroSz]; decide)
  apply rt_smallInt 4 hact (ip60 109 (by decide)) (by rw [ops60_c3 31 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 110 (by decide)) (by rw [ops60_c3 32 (by decide)]; rfl) hf4 (by rfl)
  apply rt_cat hcfg hact (ip60 111 (by decide)) (by rw [ops60_c3 33 (by decide)]; rfl) (by change (((v2InitStBytes ++ ByteArray.mk #[0x00]) ++ v2RootBytes) ++ pub).size ≤ 10000; simp only [rh_ba_size_append, hinitSz, hrootSz, hpubSz, hzeroSz]; decide)
  apply rt_swap hact (ip60 112 (by decide)) (by rw [ops60_c3 34 (by decide)]; rfl)
  apply rt_cat hcfg hact (ip60 113 (by decide)) (by rw [ops60_c3 35 (by decide)]; rfl) (by change ((((v2InitStBytes ++ ByteArray.mk #[0x00]) ++ v2RootBytes) ++ pub) ++ ctxHashToLanes32 h).size ≤ 10000; simp only [rh_ba_size_append, hinitSz, hrootSz, hpubSz, hctSz, hzeroSz]; decide)
  apply rt_sha256 hact (ip60 114 (by decide)) (by rw [ops60_c3 36 (by decide)]; rfl)
  exact runsTo_refl _

private theorem fn60_phase2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (shared phead pub : ByteArray) (alt : List ByteArray)
    (hpubSz : pub.size = 32)
    (hpos : 1 ≤ tx.outputs.size) (hltN : tx.outputs.size < 100000)
    (hokAll : ∀ k : Nat, (hk : k < tx.outputs.size) → OkCtxOutput (tx.outputs[k]'hk))
    (htotSz : (serializeOutputsVm tx.outputs).size ≤ 10000) :
    RunsTo (47 + 43 * tx.outputs.size)
      { ops := v2FnOps_60, ip := 25, codeSep := cs,
        stack := [shared, phead, pub], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 115, codeSep := cs,
        stack := [roleHeadInitSt tx pub, shared, phead, pub], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let n := tx.outputs.size
  let rest := [shared, phead, pub]
  have hpadN : padScriptNum (encodeScriptNum (Int.ofNat n)) 4 = some (uLeBytes (Int.ofNat n) 4) :=
    rh_padScriptNum_some_of_isSome _ 4 (rh_padScriptNum_nat_u32 n (by omega))
  have hf4 := fitsNum_small 4 (by decide)
  have hfn := fitsNum_small n (by omega)
  have hPre : RunsTo 7
      { ops := v2FnOps_60, ip := 25, codeSep := cs, stack := rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 32, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (Int.ofNat n) :: uLeBytes (Int.ofNat n) 4 :: rest,
        altStack := alt, controlStack := .loop 31 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) (by decide)
    refine runsTo_trans (step1_txOutputCount _ rfl hact (ip60 25 (by decide)) (by rw [ops60_c1 0 (by decide)]; rfl)) ?_
    apply rt_dup hact (ip60 26 (by decide)) (by rw [ops60_c1 1 (by decide)]; rfl)
    apply rt_smallInt 4 hact (ip60 27 (by decide)) (by rw [ops60_c1 2 (by decide)]; rfl)
    apply rt_num2bin hcfg hact (ip60 28 (by decide)) (by rw [ops60_c1 3 (by decide)]; rfl) hf4 (by decide) hfn hpadN
    apply rt_swap hact (ip60 29 (by decide)) (by rw [ops60_c1 4 (by decide)]; rfl)
    apply rt_push .op0 ByteArray.empty hcfg hact (ip60 30 (by decide)) (by rw [ops60_c1 5 (by decide)]; rfl) (by decide) (by decide)
    apply rh_rt_begin hact (ip60 31 (by decide)) (by rw [ops60_c1 6 (by decide)]; rfl)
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
      | some o => rw [rh_ba_size_append]; omega
    have hdiff : ∀ d : Nat, (serializeOutputsVmPrefix tx.outputs m).size ≤ (serializeOutputsVmPrefix tx.outputs (m + d)).size := by
      intro d; induction d with | zero => exact Nat.le_refl _ | succ d' ih => exact Nat.le_trans ih (hstepLe (m + d'))
    have h := hdiff (n - m); rw [Nat.add_sub_of_le hm] at h; exact h
  have hLoop : ∀ rem : Nat, rem ≤ n → 1 ≤ rem →
      let k := n - rem
      RunsTo (43 * rem)
        { ops := v2FnOps_60, ip := 32, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat n) :: serializeOutputsVmPrefix tx.outputs k :: rest,
          altStack := alt, controlStack := .loop 31 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_60, ip := 75, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat n) :: serializeOutputsVm tx.outputs :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro rem
    induction rem with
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
        rw [hpreEq]
        exact Nat.le_trans (hprefLe (k + 1) (by omega)) htotSz
      have h1 := fn60_ctx_body tx idx cfg fn hcfg cs ctrl hact k hk hltN (hokAll k hk)
        (serializeOutputsVmPrefix tx.outputs k) haccSz rest alt
      dsimp only at h1
      cases r with
      | zero =>
        have hkn : k + 1 = tx.outputs.size := by omega
        rw [ite_eq_left hkn, hpreEq, hkn] at h1
        simpa only [Nat.mul_one, serializeOutputsVm] using h1
      | succ r' =>
        have hkn : k + 1 ≠ tx.outputs.size := by omega
        rw [ite_eq_right hkn, hpreEq] at h1
        have hnext := ih (by omega) (by omega)
        have hkeq : k + 1 = n - (r' + 1) := by omega
        rw [hkeq] at h1
        exact rt_cast_cost (by omega) (runsTo_trans h1 hnext)
  have hLoop0 := hLoop n (Nat.le_refl n) hpos
  simp only [Nat.sub_self, serializeOutputsVmPrefix] at hLoop0
  have hMid : RunsTo 3
      { ops := v2FnOps_60, ip := 75, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat n) :: serializeOutputsVm tx.outputs :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 78, codeSep := cs,
        stack := Sha256.sha256 (serializeOutputsVm tx.outputs) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_drop hact (ip60 75 (by decide)) (by rw [ops60_c2 18 (by decide)]; rfl)
    apply rt_drop hact (ip60 76 (by decide)) (by rw [ops60_c2 19 (by decide)]; rfl)
    apply rt_sha256 hact (ip60 77 (by decide)) (by rw [ops60_c2 20 (by decide)]; rfl)
    exact runsTo_refl _
  have hLanes := fn60_phase2_lanes tx idx cfg fn hcfg cs ctrl hact (Sha256.sha256 (serializeOutputsVm tx.outputs)) shared phead pub alt (sha256_size _) hpubSz
  exact rt_cast_cost (by dsimp only [n]; omega) (runsTo_trans (runsTo_trans (runsTo_trans hPre hLoop0) hMid) hLanes)

/-! ## Section 4: Phases 3–6 (Zero-Check Sumcheck & Shift Sumcheck) -/

private theorem fn60_sqz5_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (rest alt : List ByteArray) :
    ∀ (ks : List Nat) (st acc : ByteArray),
      ks ≠ [] → ks.length ≤ 100 → st.size = 32 → (sqzEfVec ks st acc).1 →
      let (_, (st', acc'), c) := sqzEfVec ks st acc
      RunsTo c
        { ops := v2FnOps_60, ip := 129, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat ks.length) :: acc :: st :: rest,
          altStack := alt, controlStack := .loop 128 false :: ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_60, ip := 143, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 0) :: acc' :: st' :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 128 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk41 := v2FnLookup_of_hasTable htbl v2FnLookup_41
  have hlk2 := v2FnLookup_of_hasTable htbl v2FnLookup_2
  have hf3 := fitsNum_small 3 (by decide)
  intro ks
  induction ks with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons k rem ih =>
    intro st acc _ hksLe hstSz hok
    rcases hok with ⟨haccK, hacc1Sz, hokRem⟩
    let st1 := (sqzEfIter k st).1
    let r := (sqzEfIter k st).2
    let acc1 := acc ++ encodeEF3_24 r
    have hrC : r.canonical := sqzEfIter_canonical k st haccK
    have hst1Sz : st1.size = 32 := rh_sqzEfIter_st_size k st
    have hlen1 : (k :: rem).length = rem.length + 1 := rfl
    have hfLen : FitsNum (Int.ofNat (rem.length + 1)) := fitsNum_small _ (by simp at hksLe; omega)
    have hfRem : FitsNum (Int.ofNat rem.length) := fitsNum_small _ (by simp at hksLe; omega)
    have hStepPre : RunsTo (34 + 39 * (k + 1))
        { ops := v2FnOps_60, ip := 129, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (rem.length + 1)) :: acc :: st :: rest,
          altStack := alt, controlStack := .loop 128 false :: ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_60, ip := 142, codeSep := cs,
          stack := encodeBool (rem.length == 0) :: encodeScriptNum (Int.ofNat rem.length) :: acc1 :: st1 :: rest,
          altStack := alt, controlStack := .loop 128 false :: ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 39 * (k + 1)) + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by omega)
      apply rt_rot hactL (ip60 129 (by decide)) (by rw [ops60_c4 14 (by decide)]; rfl)
      apply rt_push (.direct 1) (ByteArray.mk #[0x29]) hcfg hactL (ip60 130 (by decide)) (by rw [ops60_c4 15 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn41_SQZ_EF hactL (ip60 131 (by decide)) (by rw [ops60_c4 16 (by decide)]; rfl) hlk41 decode_v2FnBody_41
        ⟨hcfg, rfl, rfl, k, st, encodeScriptNum (Int.ofNat (rem.length + 1)) :: acc :: rest, by omega, haccK, rfl, rfl, rfl⟩
      apply rt_smallInt 2 hactL (ip60 132 (by decide)) (by rw [ops60_c4 17 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn2_PK_EF hactL (ip60 133 (by decide)) (by rw [ops60_c4 18 (by decide)]; rfl) hlk2 decode_v2FnBody_2
        ⟨hcfg, rfl, rfl, rfl, r, st1 :: encodeScriptNum (Int.ofNat (rem.length + 1)) :: acc :: rest, hrC, rfl, rfl⟩
      apply rt_smallInt 3 hactL (ip60 134 (by decide)) (by rw [ops60_c4 19 (by decide)]; rfl)
      apply rt_roll hcfg hactL (ip60 135 (by decide)) (by rw [ops60_c4 20 (by decide)]; rfl) hf3 (by rfl)
      apply rt_swap hactL (ip60 136 (by decide)) (by rw [ops60_c4 21 (by decide)]; rfl)
      apply rt_cat hcfg hactL (ip60 137 (by decide)) (by rw [ops60_c4 22 (by decide)]; rfl) hacc1Sz
      apply rt_rot hactL (ip60 138 (by decide)) (by rw [ops60_c4 23 (by decide)]; rfl)
      apply rt_1sub hcfg hactL (ip60 139 (by decide)) (by rw [ops60_c4 24 (by decide)]; rfl) hfLen (by rw [rh_ofNat_succ_sub_one]; exact hfRem)
      rw [rh_ofNat_succ_sub_one]
      apply rt_dup hactL (ip60 140 (by decide)) (by rw [ops60_c4 25 (by decide)]; rfl)
      apply rt_not hcfg hactL (ip60 141 (by decide)) (by rw [ops60_c4 26 (by decide)]; rfl) hfRem
      rw [rh_encodeNotInt_nat]
      exact runsTo_refl _
    cases rem with
    | nil =>
      simp only [sqzEfVec, List.length_nil] at *
      have hU : RunsTo 1
          { ops := v2FnOps_60, ip := 142, codeSep := cs,
            stack := encodeBool true :: encodeScriptNum (Int.ofNat 0) :: acc1 :: st1 :: rest,
            altStack := alt, controlStack := .loop 128 false :: ctrl, fnTable := fn,
            tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_60, ip := 143, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat 0) :: acc1 :: st1 :: rest,
            altStack := alt, controlStack := ctrl, fnTable := fn,
            tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply runsTo_step_eq _ _ .opUntil rfl (ip60 142 (by decide)) (by rw [ops60_c4 27 (by decide)]; rfl)
        unfold stepOne; have htb : toBool (encodeBool true) = true := rfl
        simp [hactL, htb]
      exact rt_cast_cost (by omega) (runsTo_trans hStepPre hU)
    | cons k2 rem2 =>
      have hneF : ((k2 :: rem2).length == 0) = false := rfl
      rw [hneF] at hStepPre
      have hU : RunsTo 1
          { ops := v2FnOps_60, ip := 142, codeSep := cs,
            stack := encodeBool false :: encodeScriptNum (Int.ofNat (k2 :: rem2).length) :: acc1 :: st1 :: rest,
            altStack := alt, controlStack := .loop 128 false :: ctrl, fnTable := fn,
            tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_60, ip := 129, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat (k2 :: rem2).length) :: acc1 :: st1 :: rest,
            altStack := alt, controlStack := .loop 128 false :: ctrl, fnTable := fn,
            tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply runsTo_step_eq _ _ .opUntil rfl (ip60 142 (by decide)) (by rw [ops60_c4 27 (by decide)]; rfl)
        unfold stepOne; have htb : toBool (encodeBool false) = false := rfl
        simp [hactL, htb]
      have hRest := ih st1 acc1 (List.cons_ne_nil _ _) (by simp only [List.length_cons] at hksLe ⊢; omega) hst1Sz hokRem
      exact rt_cast_cost (by change (34 + 39 * (k + 1) + 1) + (sqzEfVec (k2 :: rem2) st1 acc1).2.2 = (35 + 39 * (k + 1)) + (sqzEfVec (k2 :: rem2) st1 acc1).2.2; omega) (runsTo_trans (runsTo_trans hStepPre hU) hRest)

private theorem fn60_phase3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (st0 rt0 g0 pRem2 shared pub : ByteArray) (alt : List ByteArray)
    (kAlpha : Nat) (ksZc : List Nat)
    (hst0Sz : st0.size = 32) (hrt0Sz : rt0.size = 32) (hg0Sz : g0.size = 24)
    (hksLen : ksZc.length = 5)
    (haccAlpha : SqzAcceptsAt kAlpha (obsSpec (obsSpec st0 rt0) g0))
    (hokZc : (sqzEfVec ksZc (sqzEfIter kAlpha (obsSpec (obsSpec st0 rt0) g0)).1 ByteArray.empty).1) :
    let st1 := obsSpec st0 rt0
    let st1' := obsSpec st1 g0
    let r2 := sqzEfIter kAlpha st1'
    let r3 := sqzEfVec ksZc r2.1 ByteArray.empty
    RunsTo (64 + 39 * (kAlpha + 1) + r3.2.2)
      { ops := v2FnOps_60, ip := 115, codeSep := cs,
        stack := [st0, shared, (rt0 ++ g0 ++ pRem2), pub], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 145, codeSep := cs,
        stack := [r3.2.1.1, pRem2, g0, rt0, shared, pub],
        altStack := r3.2.1.2 :: encodeEF3_24 r2.2 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro st1 st1'
  let st2 := (sqzEfIter kAlpha st1').1
  let alpha := (sqzEfIter kAlpha st1').2
  let st3 := (sqzEfVec ksZc st2 ByteArray.empty).2.1.1
  let zcR5 := (sqzEfVec ksZc st2 ByteArray.empty).2.1.2
  let cZc := (sqzEfVec ksZc st2 ByteArray.empty).2.2
  have hst1Sz : st1.size = 32 := sha256_size _
  have hst2Sz : st2.size = 32 := rh_sqzEfIter_st_size kAlpha st1'
  have hlk66 := v2FnLookup_of_hasTable htbl v2FnLookup_66
  have hlk79 := v2FnLookup_of_hasTable htbl v2FnLookup_79
  have hf2 := fitsNum_small 2 (by decide)
  have hf32 := fitsNum_small 32 (by decide)
  have hp1Eq : (rt0 ++ g0 ++ pRem2) = rt0 ++ (g0 ++ pRem2) := rh_ba_append_assoc rt0 g0 pRem2
  have hp1Sz : 32 ≤ (rt0 ++ g0 ++ pRem2).size := by rw [hp1Eq, rh_ba_size_append, hrt0Sz]; omega
  have hp2Sz : 24 ≤ (g0 ++ pRem2).size := by rw [rh_ba_size_append, hg0Sz]; omega
  have hksNe : ksZc ≠ [] := by intro h; rw [h] at hksLen; simp at hksLen
  apply rt_cast_cost (rh_cost_ph2 kAlpha cZc)
  apply rt_smallInt 2 hact (ip60 115 (by decide)) (by rw [ops60_c4 0 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip60 116 (by decide)) (by rw [ops60_c4 1 (by decide)]; rfl) hf2 (by rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip60 117 (by decide)) (by rw [ops60_c4 2 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_32]
  apply rt_split hcfg hact (ip60 118 (by decide)) (by rw [ops60_c4 3 (by decide)]; rfl) hf32 hp1Sz
  rw [hp1Eq, rh_ba_extract_left hrt0Sz, rh_ba_extract_right hrt0Sz]
  apply rt_rot hact (ip60 119 (by decide)) (by rw [ops60_c4 4 (by decide)]; rfl)
  apply rt_smallInt 2 hact (ip60 120 (by decide)) (by rw [ops60_c4 5 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 121 (by decide)) (by rw [ops60_c4 6 (by decide)]; rfl) hf2 (by rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x42]) hcfg hact (ip60 122 (by decide)) (by rw [ops60_c4 7 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn66_OBS hact (ip60 123 (by decide)) (by rw [ops60_c4 8 (by decide)]; rfl) hlk66 decode_v2FnBody_66
    ⟨hcfg, rfl, rfl, rfl, rt0, st0, [g0 ++ pRem2, rt0, shared, pub], by rw [hst0Sz, hrt0Sz]; decide, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x4f]) hcfg hact (ip60 124 (by decide)) (by rw [ops60_c4 9 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn79_SWAP_SPLIT24_OBS_SQZ hact (ip60 125 (by decide)) (by rw [ops60_c4 10 (by decide)]; rfl) hlk79 decode_v2FnBody_79
    ⟨hcfg, htbl, rfl, kAlpha, st1, g0 ++ pRem2, [rt0, shared, pub], hp2Sz, by rw [hst1Sz]; decide,
     by rw [rh_ba_extract_left hg0Sz]; exact haccAlpha, rfl, rfl,
     by rw [rh_ba_extract_left hg0Sz, rh_ba_extract_right hg0Sz],
     by rw [rh_ba_extract_left hg0Sz]⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (ip60 126 (by decide)) (by rw [ops60_c4 11 (by decide)]; rfl) (by decide) (by decide)
  apply rt_smallInt 5 hact (ip60 127 (by decide)) (by rw [ops60_c4 12 (by decide)]; rfl)
  apply rh_rt_begin hact (ip60 128 (by decide)) (by rw [ops60_c4 13 (by decide)]; rfl)
  rw [← hksLen]
  refine runsTo_trans (fn60_sqz5_loop tx idx cfg fn hcfg htbl cs ctrl hact [pRem2, g0, rt0, shared, pub] (encodeEF3_24 alpha :: alt) ksZc st2 ByteArray.empty hksNe (by omega) hst2Sz hokZc) ?_
  apply rt_drop hact (ip60 143 (by decide)) (by rw [ops60_c4 28 (by decide)]; rfl)
  apply rt_toAlt hact (ip60 144 (by decide)) (by rw [ops60_c4 29 (by decide)]; rfl)
  exact runsTo_refl _

private theorem fn60_phase4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (st3 outerEvals pRem4 g0 rt0 shared pub : ByteArray) (alt : List ByteArray)
    (kEtaZc : Nat) (wsDeg8 : List ScDeg8RoundWitness)
    (hst3Sz : st3.size = 32) (hg0Sz : g0.size = 24) (hg0Can : (decodeEF3_24 g0).canonical)
    (houterSz : outerEvals.size = 1080) (hwsLen : wsDeg8.length = 7)
    (haccEta : SqzAcceptsAt kEtaZc st3)
    (hokDeg8 : (scDeg8Spec wsDeg8 (sqzEfIter kEtaZc st3).1 (EF3.mul (sqzEfIter kEtaZc st3).2 (decodeEF3_24 g0)) ByteArray.empty).1) :
    let r4 := sqzEfIter kEtaZc st3
    let clZc0 := EF3.mul r4.2 (decodeEF3_24 g0)
    let r5 := scDeg8Spec wsDeg8 r4.1 clZc0 ByteArray.empty
    let st6 := obsSpec r5.2.1.1 outerEvals
    RunsTo (152 + 39 * (kEtaZc + 1) + r5.2.2)
      { ops := v2FnOps_60, ip := 145, codeSep := cs,
        stack := [st3, (scDeg8Stream wsDeg8 ++ (outerEvals ++ pRem4)), g0, rt0, shared, pub],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 169, codeSep := cs,
        stack := [st6, pRem4, outerEvals, r5.2.1.2.2,
                  encodeScriptNum r5.2.1.2.1.c2, encodeScriptNum r5.2.1.2.1.c1, encodeScriptNum r5.2.1.2.1.c0,
                  g0, rt0, shared, pub],
        altStack := encodeEF3_24 r4.2 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let st4 := (sqzEfIter kEtaZc st3).1
  let etaZc := (sqzEfIter kEtaZc st3).2
  let g0Val := decodeEF3_24 g0
  let clZc0 := EF3.mul etaZc g0Val
  let st5 := (scDeg8Spec wsDeg8 st4 clZc0 ByteArray.empty).2.1.1
  let clZc1 := (scDeg8Spec wsDeg8 st4 clZc0 ByteArray.empty).2.1.2.1
  let rx1 := (scDeg8Spec wsDeg8 st4 clZc0 ByteArray.empty).2.1.2.2
  let cDeg8 := (scDeg8Spec wsDeg8 st4 clZc0 ByteArray.empty).2.2
  have hetaC : etaZc.canonical := sqzEfIter_canonical kEtaZc st3 haccEta
  have hst4Sz : st4.size = 32 := rh_sqzEfIter_st_size kEtaZc st3
  have hcl0C : clZc0.canonical := rh_ef3_mul_canon etaZc g0Val
  have hDegProps := rh_scDeg8Spec_props wsDeg8 st4 clZc0 ByteArray.empty hokDeg8
    (fun _ hi => by simp [show ByteArray.empty.size = 0 from rfl] at hi)
    (by simp [show ByteArray.empty.size = 0 from rfl])
  have hwsNe : wsDeg8 ≠ [] := by intro h; rw [h] at hwsLen; simp at hwsLen
  have hst5Sz : st5.size = 32 := (hDegProps.1 hwsNe).1
  have hlk41 := v2FnLookup_of_hasTable htbl v2FnLookup_41
  have hlk36 := v2FnLookup_of_hasTable htbl v2FnLookup_36
  have hlk5 := v2FnLookup_of_hasTable htbl v2FnLookup_5
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hlk43 := v2FnLookup_of_hasTable htbl v2FnLookup_43
  have hlk111 := v2FnLookup_of_hasTable htbl v2FnLookup_111
  have hlk54 := v2FnLookup_of_hasTable htbl v2FnLookup_54
  have hf5 := fitsNum_small 5 (by decide)
  have hf1080 := fitsNum_small 1080 (by decide)
  apply rt_cast_cost (rh_cost_ph3 kEtaZc cDeg8)
  apply rt_push (.direct 1) (ByteArray.mk #[0x29]) hcfg hact (ip60 145 (by decide)) (by rw [ops60_c5 0 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn41_SQZ_EF hact (ip60 146 (by decide)) (by rw [ops60_c5 1 (by decide)]; rfl) hlk41 decode_v2FnBody_41
    ⟨hcfg, rfl, rfl, kEtaZc, st3, [scDeg8Stream wsDeg8 ++ (outerEvals ++ pRem4), g0, rt0, shared, pub], by omega, haccEta, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x24]) hcfg hact (ip60 147 (by decide)) (by rw [ops60_c5 2 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn36_DUP3_PK_ALT hact (ip60 148 (by decide)) (by rw [ops60_c5 3 (by decide)]; rfl) hlk36 decode_v2FnBody_36
    ⟨hcfg, htbl, rfl, rfl, etaZc, [st4, scDeg8Stream wsDeg8 ++ (outerEvals ++ pRem4), g0, rt0, shared, pub], hetaC, rfl, rfl, rfl⟩
  apply rt_smallInt 5 hact (ip60 149 (by decide)) (by rw [ops60_c5 4 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 150 (by decide)) (by rw [ops60_c5 5 (by decide)]; rfl) hf5 (by rfl)
  apply rt_smallInt 5 hact (ip60 151 (by decide)) (by rw [ops60_c5 6 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn5_UNP_EF hact (ip60 152 (by decide)) (by rw [ops60_c5 7 (by decide)]; rfl) hlk5 decode_v2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, g0, _, hg0Sz, hg0Can, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (ip60 153 (by decide)) (by rw [ops60_c5 8 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn0_MULE hact (ip60 154 (by decide)) (by rw [ops60_c5 9 (by decide)]; rfl) hlk0 decode_v2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, etaZc, g0Val, _, hetaC, hg0Can, rfl, rfl⟩
  apply rt_smallInt 7 hact (ip60 155 (by decide)) (by rw [ops60_c5 10 (by decide)]; rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x2b]) hcfg hact (ip60 156 (by decide)) (by rw [ops60_c5 11 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn43_ROLL5_3 hact (ip60 157 (by decide)) (by rw [ops60_c5 12 (by decide)]; rfl) hlk43 decode_v2FnBody_43
    ⟨hcfg, rfl, rfl, rfl, encodeScriptNum 7, encodeScriptNum clZc0.c2, encodeScriptNum clZc0.c1,
     encodeScriptNum clZc0.c0, st4, scDeg8Stream wsDeg8 ++ (outerEvals ++ pRem4), [g0, rt0, shared, pub], rfl, rfl⟩
  apply rt_smallInt 5 hact (ip60 158 (by decide)) (by rw [ops60_c5 13 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip60 159 (by decide)) (by rw [ops60_c5 14 (by decide)]; rfl) hf5 (by rfl)
  apply rt_smallInt 5 hact (ip60 160 (by decide)) (by rw [ops60_c5 15 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip60 161 (by decide)) (by rw [ops60_c5 16 (by decide)]; rfl) hf5 (by rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x6f]) hcfg hact (ip60 162 (by decide)) (by rw [ops60_c5 17 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn111_SC_DEG8 hact (ip60 163 (by decide)) (by rw [ops60_c5 18 (by decide)]; rfl) hlk111 decode_v2FnBody_111
    ⟨hcfg, htbl, rfl, rfl, wsDeg8, st4, outerEvals ++ pRem4, clZc0, [g0, rt0, shared, pub],
     by omega, by omega, by omega, hcl0C, hokDeg8, rfl, by rw [hwsLen]; rfl, rfl⟩
  apply rt_smallInt 5 hact (ip60 164 (by decide)) (by rw [ops60_c5 19 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip60 165 (by decide)) (by rw [ops60_c5 20 (by decide)]; rfl) hf5 (by rfl)
  apply rt_push (.direct 2) (ByteArray.mk #[0x38, 0x04]) hcfg hact (ip60 166 (by decide)) (by rw [ops60_c5 21 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_1080]
  apply rt_push (.direct 1) (ByteArray.mk #[0x36]) hcfg hact (ip60 167 (by decide)) (by rw [ops60_c5 22 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn54_SPLIT_ROLL6_OBS hact (ip60 168 (by decide)) (by rw [ops60_c5 23 (by decide)]; rfl) hlk54 decode_v2FnBody_54
    ⟨hcfg, htbl, rfl, rfl, rfl, 1080, outerEvals ++ pRem4, rx1,
     encodeScriptNum clZc1.c2, encodeScriptNum clZc1.c1, encodeScriptNum clZc1.c0, st5, [g0, rt0, shared, pub],
     hf1080, by rw [rh_ba_size_append, houterSz]; omega, by rw [hst5Sz]; decide, rfl,
     by rw [rh_ba_extract_left houterSz, rh_ba_extract_right houterSz]⟩
  exact runsTo_refl _

private theorem fn60_outer45_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (outerEvals : ByteArray) (houterSz : outerEvals.size = 1080)
    (houterCan : ∀ i < 45, (decodeEF3_24 (outerEvals.extract (24 * i) (24 * (i + 1)))).canonical)
    (rest alt : List ByteArray) :
    ∀ rem : Nat, rem ≤ 45 → 1 ≤ rem →
    let k := 45 - rem
    RunsTo (34 * rem)
      { ops := v2FnOps_60, ip := 172, codeSep := cs,
        stack := outerEvals.extract (24 * k) 1080 :: rest, altStack := alt,
        controlStack := .loop 171 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 182, codeSep := cs,
        stack := ByteArray.empty :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 171 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk5 := v2FnLookup_of_hasTable htbl v2FnLookup_5
  have hf24 := fitsNum_small 24 (by decide)
  intro rem
  induction rem with
  | zero => intro _ h1; omega
  | succ r ih =>
    intro hle _
    let k := 45 - (r + 1)
    have hk : k < 45 := by omega
    let cur := outerEvals.extract (24 * k) 1080
    let nxt := outerEvals.extract (24 * (k + 1)) 1080
    have hcurSz : cur.size = 1080 - 24 * k := by dsimp only [cur]; rw [ba_size_extract outerEvals (24 * k) 1080 (by omega), houterSz]; omega
    have hhdEq : cur.extract 0 24 = outerEvals.extract (24 * k) (24 * (k + 1)) := by
      have h := ba_extract_extract outerEvals (24 * k) 1080 0 24 (by omega) (by omega)
      simpa only [Nat.add_zero, show 24 * k + 24 = 24 * (k + 1) by omega] using h
    have hhdSz : (outerEvals.extract (24 * k) (24 * (k + 1))).size = 24 := by
      rw [ba_size_extract outerEvals (24 * k) (24 * (k + 1)) (by omega), houterSz]; omega
    have htlEq : cur.extract 24 cur.size = nxt := by
      rw [hcurSz]
      have h := ba_extract_extract outerEvals (24 * k) 1080 24 (1080 - 24 * (k + 1)) (by omega) (by omega)
      simpa only [show 24 * k + 24 = 24 * (k + 1) by omega,
                  show 24 + (1080 - 24 * (k + 1)) = 1080 - 24 * k by omega,
                  show 24 * (k + 1) + (1080 - 24 * (k + 1)) = 1080 by omega] using h
    have hnxtSz : nxt.size = 1080 - 24 * (k + 1) := by dsimp only [nxt]; rw [ba_size_extract outerEvals (24 * (k + 1)) 1080 (by omega), houterSz]; omega
    have hPre : RunsTo 33
        { ops := v2FnOps_60, ip := 172, codeSep := cs,
          stack := cur :: rest, altStack := alt,
          controlStack := .loop 171 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_60, ip := 181, codeSep := cs,
          stack := encodeBool (nxt.size == 0) :: nxt :: rest, altStack := alt,
          controlStack := .loop 171 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + (1 + (1 + 0))))))))) (by decide)
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hactL (ip60 172 (by decide)) (by rw [ops60_c6 3 (by decide)]; rfl) (by decide) (by decide)
      rw [← rh_enc_24]
      apply rt_split hcfg hactL (ip60 173 (by decide)) (by rw [ops60_c6 4 (by decide)]; rfl) hf24 (by omega)
      rw [hhdEq, htlEq]
      apply rt_swap hactL (ip60 174 (by decide)) (by rw [ops60_c6 5 (by decide)]; rfl)
      apply rt_smallInt 5 hactL (ip60 175 (by decide)) (by rw [ops60_c6 6 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn5_UNP_EF hactL (ip60 176 (by decide)) (by rw [ops60_c6 7 (by decide)]; rfl) hlk5 decode_v2FnBody_5
        ⟨hcfg, rfl, rfl, rfl, outerEvals.extract (24 * k) (24 * (k + 1)), nxt :: rest, hhdSz, houterCan k hk, rfl, rfl⟩
      apply rt_2drop hactL (ip60 177 (by decide)) (by rw [ops60_c6 8 (by decide)]; rfl)
      apply rt_drop hactL (ip60 178 (by decide)) (by rw [ops60_c6 9 (by decide)]; rfl)
      apply rt_size hactL (ip60 179 (by decide)) (by rw [ops60_c6 10 (by decide)]; rfl)
      apply rt_not hcfg hactL (ip60 180 (by decide)) (by rw [ops60_c6 11 (by decide)]; rfl) (fitsNum_small nxt.data.size (by change nxt.size < 256 ^ 10; omega))
      rw [rh_encodeNotInt_nat]
      exact runsTo_refl _
    cases r with
    | zero =>
      have hnxtEmpty : nxt = ByteArray.empty := by
        apply ba_ext; dsimp only [nxt]
        rw [show 24 * (k + 1) = 1080 by omega, ba_data_extract outerEvals 1080 1080 (Nat.le_refl _)]
        apply Array.toList_inj.mp; simp [ByteArray.empty, ByteArray.emptyWithCapacity]; rfl
      have hsz0 : (nxt.size == 0) = true := by rw [hnxtSz, show k + 1 = 45 by omega]; rfl
      rw [hsz0, hnxtEmpty] at hPre
      have hU : RunsTo 1
          { ops := v2FnOps_60, ip := 181, codeSep := cs,
            stack := encodeBool true :: ByteArray.empty :: rest, altStack := alt,
            controlStack := .loop 171 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_60, ip := 182, codeSep := cs,
            stack := ByteArray.empty :: rest, altStack := alt,
            controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply runsTo_step_eq _ _ .opUntil rfl (ip60 181 (by decide)) (by rw [ops60_c6 12 (by decide)]; rfl)
        unfold stepOne; have htb : toBool (encodeBool true) = true := rfl
        simp only [hactL, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact rt_cast_cost (by omega) (runsTo_trans hPre hU)
    | succ r' =>
      have hszNe : (nxt.size == 0) = false := by rw [hnxtSz]; simp [BEq.beq]; omega
      rw [hszNe] at hPre
      have hU : RunsTo 1
          { ops := v2FnOps_60, ip := 181, codeSep := cs,
            stack := encodeBool false :: nxt :: rest, altStack := alt,
            controlStack := .loop 171 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_60, ip := 172, codeSep := cs,
            stack := nxt :: rest, altStack := alt,
            controlStack := .loop 171 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply runsTo_step_eq _ _ .opUntil rfl (ip60 181 (by decide)) (by rw [ops60_c6 12 (by decide)]; rfl)
        unfold stepOne; have htb : toBool (encodeBool false) = false := rfl
        simp only [hactL, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hnext := ih (by omega) (by omega)
      have hkeq : 24 * (k + 1) = 24 * (45 - (r' + 1)) := by omega
      have hStep := runsTo_trans hPre hU
      dsimp only [nxt] at hStep; rw [hkeq] at hStep
      exact rt_cast_cost (by omega) (runsTo_trans hStep hnext)

private theorem fn60_phase5 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (st6 pRem4 outerEvals rx1 g0 rt0 shared pub zcR5 : ByteArray)
    (etaZc clZc1 : EF3) (inp1 : TxInput) (aux48 : ByteArray) (alt : List ByteArray)
    (houterSz : outerEvals.size = 1080)
    (houterCan : ∀ i < 45, (decodeEF3_24 (outerEvals.extract (24 * i) (24 * (i + 1)))).canonical)
    (hzcSz : zcR5.size = 120)
    (hzcCan : ∀ i < 5, (decodeEF3_24 (zcR5.extract (24 * i) (24 * (i + 1)))).canonical)
    (hrxSz : rx1.size = 168)
    (hrxCan : ∀ i < 7, (decodeEF3_24 (rx1.extract (24 * i) (24 * (i + 1)))).canonical)
    (hetaC : etaZc.canonical) (hcl1C : clZc1.canonical)
    (hin1 : tx.inputs[1]? = some inp1)
    (hin1Ge : 9580 ≤ inp1.unlockingBytecode.size) (hin1Le : inp1.unlockingBytecode.size ≤ 10000)
    (hin1Tag : inp1.unlockingBytecode.extract 9531 9532 = ByteArray.mk #[0x30])
    (hin1Aux : inp1.unlockingBytecode.extract 9532 9580 = aux48)
    (hairC : (decodeEF3_24 (aux48.extract 0 24)).canonical)
    (hbind :
      let eqVal := eqFoldSpec
        (EF3.eqFactor (decodeEF3_24 (zcR5.extract 0 24)) (decodeEF3_24 (rx1.extract 0 24)))
        [(zcR5.extract 24 48, rx1.extract 24 48), (zcR5.extract 48 72, rx1.extract 48 72),
         (zcR5.extract 72 96, rx1.extract 72 96), (zcR5.extract 96 120, rx1.extract 96 120)]
      EF3.add (EF3.mul eqVal (decodeEF3_24 (aux48.extract 0 24)))
              (EF3.mul etaZc (decodeEF3_24 (outerEvals.extract 1056 1080))) = clZc1) :
    RunsTo 2826
      { ops := v2FnOps_60, ip := 169, codeSep := cs,
        stack := [st6, pRem4, outerEvals, rx1,
                  encodeScriptNum clZc1.c2, encodeScriptNum clZc1.c1, encodeScriptNum clZc1.c0,
                  g0, rt0, shared, pub],
        altStack := encodeEF3_24 etaZc :: zcR5 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 208, codeSep := cs,
        stack := [st6, pRem4, outerEvals, rx1, g0, rt0, shared, pub],
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let p0 : ByteArray × ByteArray := (zcR5.extract 0 24, rx1.extract 0 24)
  let ps : List (ByteArray × ByteArray) :=
    [(zcR5.extract 24 48, rx1.extract 24 48), (zcR5.extract 48 72, rx1.extract 48 72),
     (zcR5.extract 72 96, rx1.extract 72 96), (zcR5.extract 96 120, rx1.extract 96 120)]
  let eqVal := eqFoldSpec (EF3.eqFactor (decodeEF3_24 p0.1) (decodeEF3_24 p0.2)) ps
  let airV := decodeEF3_24 (aux48.extract 0 24)
  let prod := EF3.mul eqVal airV
  have heqC : eqVal.canonical := by
    dsimp only [eqVal, eqFoldSpec]; exact rh_ef3_mul_canon _ _
  have hprodC : prod.canonical := rh_ef3_mul_canon eqVal airV
  have hauxSz : aux48.size = 48 := by
    rw [← hin1Aux, ba_size_extract inp1.unlockingBytecode 9532 9580 (by decide)]; omega
  have haux0Sz : (aux48.extract 0 24).size = 24 := by
    rw [ba_size_extract aux48 0 24 (by decide), hauxSz]; decide
  have hzcCat : concatBytes (p0.1 :: ps.map Prod.fst) = zcR5 := by
    have h := rh_concatBytes_chunks24 zcR5 0 5 (by rw [hzcSz]; decide)
    rw [show zcR5.extract 0 (0 + 24 * 5) = zcR5 by rw [show 0 + 24 * 5 = zcR5.size by omega]; exact rh_ba_extract_full zcR5] at h
    simpa only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
                List.nil_append, List.cons_append, p0, ps, Nat.zero_add] using h
  have hrxCat : concatBytes (p0.2 :: ps.map Prod.snd) = rx1.extract 0 120 := by
    have h := rh_concatBytes_chunks24 rx1 0 5 (by rw [hrxSz]; decide)
    simpa only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
                List.nil_append, List.cons_append, p0, ps, Nat.zero_add] using h
  have hzcChunkSz : ∀ i < 5, (zcR5.extract (24 * i) (24 * (i + 1))).size = 24 := fun i hi => by
    rw [ba_size_extract zcR5 (24 * i) (24 * (i + 1)) (by omega), hzcSz]; omega
  have hrxChunkSz : ∀ i < 5, (rx1.extract (24 * i) (24 * (i + 1))).size = 24 := fun i hi => by
    rw [ba_size_extract rx1 (24 * i) (24 * (i + 1)) (by omega), hrxSz]; omega
  have hpsOk : ∀ p ∈ ps, p.1.size = 24 ∧ p.2.size = 24 ∧ (decodeEF3_24 p.1).canonical ∧ (decodeEF3_24 p.2).canonical := by
    intro p hp
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨hzcChunkSz 1 (by decide), hrxChunkSz 1 (by decide), hzcCan 1 (by decide), hrxCan 1 (by decide)⟩
    · exact ⟨hzcChunkSz 2 (by decide), hrxChunkSz 2 (by decide), hzcCan 2 (by decide), hrxCan 2 (by decide)⟩
    · exact ⟨hzcChunkSz 3 (by decide), hrxChunkSz 3 (by decide), hzcCan 3 (by decide), hrxCan 3 (by decide)⟩
    · exact ⟨hzcChunkSz 4 (by decide), hrxChunkSz 4 (by decide), hzcCan 4 (by decide), hrxCan 4 (by decide)⟩
  have hlk53 := v2FnLookup_of_hasTable htbl v2FnLookup_53
  have hlk85 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x55]) = some v2FnBody_85 from rfl)
  have hlk5 := v2FnLookup_of_hasTable htbl v2FnLookup_5
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hlk78 := v2FnLookup_of_hasTable htbl v2FnLookup_78
  have hf2 := fitsNum_small 2 (by decide)
  have hf3 := fitsNum_small 3 (by decide)
  have hf5 := fitsNum_small 5 (by decide)
  have hf8 := fitsNum_small 8 (by decide)
  have hf120 := fitsNum_small 120 (by decide)
  have hf1056 := fitsNum_small 1056 (by decide)
  have houter0 : outerEvals = outerEvals.extract (24 * (45 - 45)) 1080 := by
    rw [Nat.sub_self, Nat.mul_zero, ← houterSz, rh_ba_extract_full]
  have hout44Can : (decodeEF3_24 (outerEvals.extract 1056 outerEvals.size)).canonical := by
    rw [houterSz]; exact houterCan 44 (by decide)
  have hbindEnc : encodeEF3_24 (EF3.add prod (EF3.mul etaZc (decodeEF3_24 (outerEvals.extract 1056 outerEvals.size)))) = encodeEF3_24 clZc1 := by
    rw [houterSz]; exact congrArg encodeEF3_24 hbind
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (34 * 45 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (163 + 212 * 4) + (1 + (1 + 15 + (1 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + (1 + (1 + (1 + 147 + 0)))))))))))))))))))))))))))))) (by decide)
  apply rt_smallInt 2 hact (ip60 169 (by decide)) (by rw [ops60_c6 0 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 170 (by decide)) (by rw [ops60_c6 1 (by decide)]; rfl) hf2 (by rfl)
  apply rh_rt_begin hact (ip60 171 (by decide)) (by rw [ops60_c6 2 (by decide)]; rfl)
  have houterLoop := fn60_outer45_loop tx idx cfg fn hcfg htbl cs ctrl hact outerEvals houterSz houterCan
    [st6, pRem4, outerEvals, rx1, encodeScriptNum clZc1.c2, encodeScriptNum clZc1.c1, encodeScriptNum clZc1.c0, g0, rt0, shared, pub]
    (encodeEF3_24 etaZc :: zcR5 :: alt) 45 (Nat.le_refl _) (by decide)
  dsimp only at houterLoop
  rw [← houter0] at houterLoop
  refine runsTo_trans houterLoop ?_
  apply rt_drop hact (ip60 182 (by decide)) (by rw [ops60_c6 13 (by decide)]; rfl)
  apply rt_fromAlt hact (ip60 183 (by decide)) (by rw [ops60_c6 14 (by decide)]; rfl)
  apply rt_fromAlt hact (ip60 184 (by decide)) (by rw [ops60_c6 15 (by decide)]; rfl)
  apply rt_smallInt 5 hact (ip60 185 (by decide)) (by rw [ops60_c6 16 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 186 (by decide)) (by rw [ops60_c6 17 (by decide)]; rfl) hf5 (by rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x78]) hcfg hact (ip60 187 (by decide)) (by rw [ops60_c6 18 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_120]
  apply rt_split hcfg hact (ip60 188 (by decide)) (by rw [ops60_c6 19 (by decide)]; rfl) hf120 (by omega)
  apply rt_drop hact (ip60 189 (by decide)) (by rw [ops60_c6 20 (by decide)]; rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x35]) hcfg hact (ip60 190 (by decide)) (by rw [ops60_c6 21 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn53_EQ_FOLD_LOOP hact (ip60 191 (by decide)) (by rw [ops60_c6 22 (by decide)]; rfl) hlk53 decode_v2FnBody_53
    ⟨hcfg, htbl, rfl, rfl, p0, ps,
     [encodeEF3_24 etaZc, st6, pRem4, outerEvals, rx1, encodeScriptNum clZc1.c2, encodeScriptNum clZc1.c1, encodeScriptNum clZc1.c0, g0, rt0, shared, pub],
     List.cons_ne_nil _ _, by simp [ps], hzcChunkSz 0 (by decide), hrxChunkSz 0 (by decide), hzcCan 0 (by decide), hrxCan 0 (by decide),
     hpsOk, rfl, by rw [hzcCat, hrxCat], rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x55]) hcfg hact (ip60 192 (by decide)) (by rw [ops60_c6 23 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn85_READ_IN1_AUX48 hact (ip60 193 (by decide)) (by rw [ops60_c6 24 (by decide)]; rfl) hlk85 decode_v2FnBody_85
    ⟨hcfg, rfl, rfl, rfl, inp1, aux48, hin1, hin1Le, hin1Ge, hin1Tag, hin1Aux, rfl⟩
  apply rt_drop hact (ip60 194 (by decide)) (by rw [ops60_c6 25 (by decide)]; rfl)
  apply rt_smallInt 5 hact (ip60 195 (by decide)) (by rw [ops60_c6 26 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn5_UNP_EF hact (ip60 196 (by decide)) (by rw [ops60_c6 27 (by decide)]; rfl) hlk5 decode_v2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, aux48.extract 0 24, _, haux0Sz, hairC, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (ip60 197 (by decide)) (by rw [ops60_c6 28 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn0_MULE hact (ip60 198 (by decide)) (by rw [ops60_c6 29 (by decide)]; rfl) hlk0 decode_v2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, eqVal, airV, _, heqC, hairC, rfl, rfl⟩
  apply rt_smallInt 3 hact (ip60 199 (by decide)) (by rw [ops60_c6 30 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip60 200 (by decide)) (by rw [ops60_c6 31 (by decide)]; rfl) hf3 (by rfl)
  apply rt_smallInt 5 hact (ip60 201 (by decide)) (by rw [ops60_c6 32 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn5_UNP_EF hact (ip60 202 (by decide)) (by rw [ops60_c6 33 (by decide)]; rfl) hlk5 decode_v2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, encodeEF3_24 etaZc, _, rh_encodeEF3_24_size etaZc,
     by rw [rh_decodeEF3_24_encode etaZc hetaC]; exact hetaC, rfl,
     by rw [rh_decodeEF3_24_encode etaZc hetaC]⟩
  apply rt_smallInt 8 hact (ip60 203 (by decide)) (by rw [ops60_c6 34 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 204 (by decide)) (by rw [ops60_c6 35 (by decide)]; rfl) hf8 (by rfl)
  apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x04]) hcfg hact (ip60 205 (by decide)) (by rw [ops60_c6 36 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_1056]
  apply rt_push (.direct 1) (ByteArray.mk #[0x4e]) hcfg hact (ip60 206 (by decide)) (by rw [ops60_c6 37 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn78_FINAL_CHECK_BIND hact (ip60 207 (by decide)) (by rw [ops60_c6 38 (by decide)]; rfl) hlk78 decode_v2FnBody_78
    ⟨hcfg, htbl, rfl, rfl, rfl, 1056, outerEvals, etaZc, prod, st6, pRem4, outerEvals, rx1, clZc1, [g0, rt0, shared, pub],
     hf1056, by omega, hetaC, hprodC, hout44Can, hcl1C, hbindEnc, rfl, rfl⟩
  exact runsTo_refl _

private theorem fn60_phase6 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (st6 gSh shEvals pRem7 outerEvals rx1 g0 rt0 shared pub : ByteArray) (alt : List ByteArray)
    (kBetaSh kEtaSh : Nat) (wsShift : List ScDeg2RoundWitness)
    (hst6Sz : st6.size = 32) (hgShSz : gSh.size = 24) (hgShCan : (decodeEF3_24 gSh).canonical)
    (hshSz : shEvals.size = 48) (houterSz : outerEvals.size = 1080)
    (houterCan : ∀ i < 45, (decodeEF3_24 (outerEvals.extract (24 * i) (24 * (i + 1)))).canonical)
    (hwsLen : wsShift.length = 7)
    (haccBeta : SqzAcceptsAt kBetaSh (obsSpec st6 gSh))
    (haccEta : SqzAcceptsAt kEtaSh (sqzEfIter kBetaSh (obsSpec st6 gSh)).1)
    (hokShift :
      let (st7, betaSh) := sqzEfIter kBetaSh (obsSpec st6 gSh)
      let (st8, etaSh) := sqzEfIter kEtaSh st7
      let nextEvals := ((List.range 12).map (fun i =>
        decodeEF3_24 (outerEvals.extract (768 + 24 * i) (768 + 24 * (i + 1))))).reverse
      let clSh0 := EF3.add (EF3.horner betaSh nextEvals) (EF3.mul etaSh (decodeEF3_24 gSh))
      (scDeg2Run 0 wsShift st8 clSh0 ByteArray.empty).1) :
    let st6' := obsSpec st6 gSh
    let r7 := sqzEfIter kBetaSh st6'
    let r8 := sqzEfIter kEtaSh r7.1
    let nextEvals := ((List.range 12).map (fun i =>
      decodeEF3_24 (outerEvals.extract (768 + 24 * i) (768 + 24 * (i + 1))))).reverse
    let clSh0 := EF3.add (EF3.horner r7.2 nextEvals) (EF3.mul r8.2 (decodeEF3_24 gSh))
    let r9 := scDeg2Run 0 wsShift r8.1 clSh0 ByteArray.empty
    let st10 := obsSpec r9.2.1.1 shEvals
    RunsTo (1188 + 39 * (kBetaSh + 1) + 39 * (kEtaSh + 1) + r9.2.2)
      { ops := v2FnOps_60, ip := 208, codeSep := cs,
        stack := [st6, (gSh ++ (scDeg2Stream 0 wsShift ++ (shEvals ++ pRem7))), outerEvals, rx1, g0, rt0, shared, pub],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 238, codeSep := cs,
        stack := [st10, pRem7, shEvals, r9.2.1.2.2,
                  encodeScriptNum r9.2.1.2.1.c2, encodeScriptNum r9.2.1.2.1.c1, encodeScriptNum r9.2.1.2.1.c0,
                  gSh, outerEvals, rx1, g0, rt0, shared, pub],
        altStack := encodeEF3_24 r8.2 :: encodeEF3_24 r7.2 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let st6' := obsSpec st6 gSh
  let st7 := (sqzEfIter kBetaSh st6').1
  let betaSh := (sqzEfIter kBetaSh st6').2
  let st8 := (sqzEfIter kEtaSh st7).1
  let etaSh := (sqzEfIter kEtaSh st7).2
  let chunks12 : List ByteArray := (List.range 12).map (fun i => outerEvals.extract (768 + 24 * i) (768 + 24 * (i + 1)))
  let nextEvals : List EF3 := chunks12.reverse.map decodeEF3_24
  have hnextEq : nextEvals = ((List.range 12).map (fun i =>
      decodeEF3_24 (outerEvals.extract (768 + 24 * i) (768 + 24 * (i + 1))))).reverse := by
    dsimp only [nextEvals, chunks12]; rw [← List.map_reverse, List.map_map]; rfl
  let gShVal := decodeEF3_24 gSh
  let hornerNext := EF3.horner betaSh nextEvals
  let clSh0 := EF3.add hornerNext (EF3.mul etaSh gShVal)
  let st9 := (scDeg2Run 0 wsShift st8 clSh0 ByteArray.empty).2.1.1
  let clSh1 := (scDeg2Run 0 wsShift st8 clSh0 ByteArray.empty).2.1.2.1
  let ry1 := (scDeg2Run 0 wsShift st8 clSh0 ByteArray.empty).2.1.2.2
  let cShift := (scDeg2Run 0 wsShift st8 clSh0 ByteArray.empty).2.2
  have hbetaC : betaSh.canonical := sqzEfIter_canonical kBetaSh st6' haccBeta
  have hetaC : etaSh.canonical := sqzEfIter_canonical kEtaSh st7 haccEta
  have hst7Sz : st7.size = 32 := rh_sqzEfIter_st_size kBetaSh st6'
  have hst8Sz : st8.size = 32 := rh_sqzEfIter_st_size kEtaSh st7
  have hclSh0C : clSh0.canonical := rh_ef3_add_canon _ _
  have hnextCan : ∀ x ∈ nextEvals, x.canonical := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
    rw [List.mem_reverse] at hb
    rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
    have hi12 : i < 12 := List.mem_range.mp hi
    have hidx : 768 + 24 * i = 24 * (32 + i) ∧ 768 + 24 * (i + 1) = 24 * (32 + i + 1) := by omega
    rw [hidx.1, hidx.2]; exact houterCan (32 + i) (by omega)
  have hhornerC : hornerNext.canonical := rh_ef3_horner_canon betaSh nextEvals
  have hchunks12Ne : chunks12 ≠ [] := by simp [chunks12]
  have hchunks12Len : chunks12.length = 12 := by simp [chunks12]
  have hchunks12Sz : ∀ b ∈ chunks12, b.size = 24 := by
    intro b hb; rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
    have hi12 : i < 12 := List.mem_range.mp hi
    rw [ba_size_extract outerEvals (768 + 24 * i) (768 + 24 * (i + 1)) (by omega), houterSz]; omega
  have hchunks12Cat : concatBytes chunks12 = outerEvals.extract 768 1056 := by
    have h := rh_concatBytes_chunks24 outerEvals 768 12 (by rw [houterSz]; decide)
    exact h
  have hnextLen : nextEvals.length = 12 := by simp [nextEvals, chunks12]
  obtain ⟨e0, es, hnextCons⟩ := rh_list_eq_cons_of_nonempty (show 0 < nextEvals.length by omega)
  have hesLen : es.length = 11 := by rw [hnextCons, List.length_cons] at hnextLen; omega
  have hesNe : es ≠ [] := by intro h; rw [h] at hesLen; simp at hesLen
  have he0C : e0.canonical := hnextCan e0 (by rw [hnextCons]; simp)
  have hesC : ∀ x ∈ es, x.canonical := fun x hx => hnextCan x (by rw [hnextCons]; simp [hx])
  have ⟨hHV, hHU⟩ := rh_horner_pack17_canon betaSh hbetaC e0 es he0C hesC
  have hHU' : unpack17EF3 (hornerPack17 betaSh (pack17 e0) (es.map pack17)) = hornerNext := by
    rw [hHU]; dsimp only [hornerNext]; rw [hnextCons]
  have hpkMap : chunks12.reverse.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) =
      encodeScriptNum (pack17 e0) :: (es.map pack17).map encodeScriptNum := by
    have h1 : chunks12.reverse.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) =
        (nextEvals.map pack17).map encodeScriptNum := by
      dsimp only [nextEvals]; rw [List.map_map, List.map_map]; rfl
    rw [h1, hnextCons, List.map_cons, List.map_cons]
  have hshProps := rh_scDeg2Run_props 0 wsShift st8 clSh0 ByteArray.empty (by dsimp only [clSh0, hornerNext, gShVal]; rw [hnextEq]; exact hokShift)
    (fun _ hi => by simp [show ByteArray.empty.size = 0 from rfl] at hi)
    (by simp [show ByteArray.empty.size = 0 from rfl])
  have hwsNe : wsShift ≠ [] := by intro h; rw [h] at hwsLen; simp at hwsLen
  have hst9Sz : st9.size = 32 := (hshProps.1 hwsNe).1
  have hrem768Sz : (outerEvals.extract 768 outerEvals.size).size = 312 := by
    rw [ba_size_extract outerEvals 768 outerEvals.size (by omega), houterSz]; decide
  have hex288 : (outerEvals.extract 768 outerEvals.size).extract 0 288 = outerEvals.extract 768 1056 := by
    have h := ba_extract_extract outerEvals 768 outerEvals.size 0 288 (by omega) (by omega)
    simpa only [Nat.add_zero] using h
  have hlk79 := v2FnLookup_of_hasTable htbl v2FnLookup_79
  have hlk45 := v2FnLookup_of_hasTable htbl v2FnLookup_45
  have hlk32 := v2FnLookup_of_hasTable htbl v2FnLookup_32
  have hlk84 := v2FnLookup_of_hasTable htbl v2FnLookup_84
  have hlk5 := v2FnLookup_of_hasTable htbl v2FnLookup_5
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hlk1 := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hlk76 := v2FnLookup_of_hasTable htbl v2FnLookup_76
  have hlk54 := v2FnLookup_of_hasTable htbl v2FnLookup_54
  have hf3 := fitsNum_small 3 (by decide)
  have hf48 := fitsNum_small 48 (by decide)
  have hf288 := fitsNum_small 288 (by decide)
  have hf768 := fitsNum_small 768 (by decide)
  have hf0 := fitsNum_small 0 (by decide)
  rw [← hnextEq]
  apply rt_cast_cost (rh_cost_ph5 kBetaSh kEtaSh cShift)
  apply rt_push (.direct 1) (ByteArray.mk #[0x4f]) hcfg hact (ip60 208 (by decide)) (by rw [ops60_c7 0 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn79_SWAP_SPLIT24_OBS_SQZ hact (ip60 209 (by decide)) (by rw [ops60_c7 1 (by decide)]; rfl) hlk79 decode_v2FnBody_79
    ⟨hcfg, htbl, rfl, kBetaSh, st6, gSh ++ (scDeg2Stream 0 wsShift ++ (shEvals ++ pRem7)), [outerEvals, rx1, g0, rt0, shared, pub],
     by rw [rh_ba_size_append, hgShSz]; omega, by rw [hst6Sz]; decide,
     by rw [rh_ba_extract_left hgShSz]; exact haccBeta, rfl, rfl,
     by rw [rh_ba_extract_left hgShSz, rh_ba_extract_right hgShSz],
     by rw [rh_ba_extract_left hgShSz]⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x2d]) hcfg hact (ip60 210 (by decide)) (by rw [ops60_c7 2 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn45_SQZ_EF_PK_ALT hact (ip60 211 (by decide)) (by rw [ops60_c7 3 (by decide)]; rfl) hlk45 decode_v2FnBody_45
    ⟨hcfg, htbl, rfl, kEtaSh, st7, [scDeg2Stream 0 wsShift ++ (shEvals ++ pRem7), gSh, outerEvals, rx1, g0, rt0, shared, pub],
     by omega, haccEta, rfl, rfl, rfl, rfl⟩
  apply rt_smallInt 3 hact (ip60 212 (by decide)) (by rw [ops60_c7 4 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 213 (by decide)) (by rw [ops60_c7 5 (by decide)]; rfl) hf3 (by rfl)
  apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x03]) hcfg hact (ip60 214 (by decide)) (by rw [ops60_c7 6 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_768]
  apply rt_split hcfg hact (ip60 215 (by decide)) (by rw [ops60_c7 7 (by decide)]; rfl) hf768 (by omega)
  apply rt_nip hact (ip60 216 (by decide)) (by rw [ops60_c7 8 (by decide)]; rfl)
  apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (ip60 217 (by decide)) (by rw [ops60_c7 9 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_288]
  apply rt_split hcfg hact (ip60 218 (by decide)) (by rw [ops60_c7 10 (by decide)]; rfl) hf288 (by rw [hrem768Sz]; decide)
  rw [hex288]
  apply rt_drop hact (ip60 219 (by decide)) (by rw [ops60_c7 11 (by decide)]; rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip60 220 (by decide)) (by rw [ops60_c7 12 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn32_PK24_HEAD_LOOP hact (ip60 221 (by decide)) (by rw [ops60_c7 13 (by decide)]; rfl) hlk32 decode_v2FnBody_32
    ⟨hcfg, rfl, rfl, chunks12, [st8, scDeg2Stream 0 wsShift ++ (shEvals ++ pRem7), gSh, outerEvals, rx1, g0, rt0, shared, pub],
     hchunks12Ne, hchunks12Sz, by rw [hchunks12Len]; decide, by rw [hchunks12Len], by rw [hchunks12Cat], rfl⟩
  rw [hpkMap]
  apply rt_smallInt 12 hact (ip60 222 (by decide)) (by rw [ops60_c7 14 (by decide)]; rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x54]) hcfg hact (ip60 223 (by decide)) (by rw [ops60_c7 15 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn84_ALT2_UNP_COLSK_ACCUM hact (ip60 224 (by decide)) (by rw [ops60_c7 16 (by decide)]; rfl) hlk84 decode_v2FnBody_84
    ⟨hcfg, htbl, rfl, rfl, encodeEF3_24 etaSh, encodeEF3_24 betaSh,
     st8, scDeg2Stream 0 wsShift ++ (shEvals ++ pRem7), gSh,
     pack17 e0, es.map pack17, [outerEvals, rx1, g0, rt0, shared, pub], alt,
     rh_encodeEF3_24_size etaSh, rh_encodeEF3_24_size betaSh,
     by rw [rh_decodeEF3_24_encode etaSh hetaC]; exact hetaC,
     by rw [rh_decodeEF3_24_encode betaSh hbetaC]; exact hbetaC,
     by intro h; exact hesNe (List.map_eq_nil_iff.mp h),
     by simp [hesLen],
     by rw [rh_decodeEF3_24_encode betaSh hbetaC]; exact hHV,
     by simp [hesLen], rfl,
     by simp [hesLen],
     by rw [rh_decodeEF3_24_encode etaSh hetaC, rh_decodeEF3_24_encode betaSh hbetaC, hHU']⟩
  apply rt_smallInt 5 hact (ip60 225 (by decide)) (by rw [ops60_c7 17 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn5_UNP_EF hact (ip60 226 (by decide)) (by rw [ops60_c7 18 (by decide)]; rfl) hlk5 decode_v2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, gSh, _, hgShSz, hgShCan, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (ip60 227 (by decide)) (by rw [ops60_c7 19 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn0_MULE hact (ip60 228 (by decide)) (by rw [ops60_c7 20 (by decide)]; rfl) hlk0 decode_v2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, etaSh, gShVal, _, hetaC, hgShCan, rfl, rfl⟩
  apply rt_smallInt 1 hact (ip60 229 (by decide)) (by rw [ops60_c7 21 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn1_ADDE hact (ip60 230 (by decide)) (by rw [ops60_c7 22 (by decide)]; rfl) hlk1 decode_v2FnBody_1
    ⟨hcfg, rfl, rfl, rfl, hornerNext, EF3.mul etaSh gShVal, _, hhornerC, rh_ef3_mul_canon _ _, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (ip60 231 (by decide)) (by rw [ops60_c7 23 (by decide)]; rfl) (by decide) (by decide)
  apply rt_smallInt 7 hact (ip60 232 (by decide)) (by rw [ops60_c7 24 (by decide)]; rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x4c]) hcfg hact (ip60 233 (by decide)) (by rw [ops60_c7 25 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn76_SC_DEG2_WRAP hact (ip60 234 (by decide)) (by rw [ops60_c7 26 (by decide)]; rfl) hlk76 decode_v2FnBody_76
    ⟨hcfg, htbl, rfl, rfl, 0, wsShift, st8, shEvals ++ pRem7, clSh0, [gSh, outerEvals, rx1, g0, rt0, shared, pub],
     by omega, by omega, hf0, by omega, hclSh0C, by rw [← hnextEq] at hokShift; exact hokShift, rfl,
     by rw [hwsLen]; rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (ip60 235 (by decide)) (by rw [ops60_c7 27 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_48]
  apply rt_push (.direct 1) (ByteArray.mk #[0x36]) hcfg hact (ip60 236 (by decide)) (by rw [ops60_c7 28 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn54_SPLIT_ROLL6_OBS hact (ip60 237 (by decide)) (by rw [ops60_c7 29 (by decide)]; rfl) hlk54 decode_v2FnBody_54
    ⟨hcfg, htbl, rfl, rfl, rfl, 48, shEvals ++ pRem7, ry1,
     encodeScriptNum clSh1.c2, encodeScriptNum clSh1.c1, encodeScriptNum clSh1.c0, st9, [gSh, outerEvals, rx1, g0, rt0, shared, pub],
     hf48, by rw [rh_ba_size_append, hshSz]; omega, by rw [hst9Sz]; decide, rfl,
     by rw [rh_ba_extract_left hshSz, rh_ba_extract_right hshSz]⟩
  exact runsTo_refl _

/-! ## Section 5: Phases 7–9 (Shift Bind, WHIR `eta`-Claim, Round 0 + Final Sumcheck + PoW) -/

private theorem fn60_phase7 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (st10 pRem7 shEvals ry1 gSh outerEvals rx1 g0 rt0 shared pub : ByteArray)
    (etaSh clSh1 : EF3) (alt : List ByteArray) (kGamma kEta : Nat)
    (hst10Sz : st10.size = 32) (hshSz : shEvals.size = 48)
    (hrxSz : rx1.size = 168) (hrySz : ry1.size = 168)
    (hrxCan : ∀ i < 7, (decodeEF3_24 (rx1.extract (24 * i) (24 * (i + 1)))).canonical)
    (hryCan : ∀ i < 7, (decodeEF3_24 (ry1.extract (24 * i) (24 * (i + 1)))).canonical)
    (hsh0C : (decodeEF3_24 (shEvals.extract 0 24)).canonical)
    (hsh1C : (decodeEF3_24 (shEvals.extract 24 48)).canonical)
    (hetaShC : etaSh.canonical) (hclSh1C : clSh1.canonical)
    (hbindSh : EF3.add (EF3.mul (WhirD13V2Spec.evalShiftTSpec rx1 ry1) (decodeEF3_24 (shEvals.extract 0 24)))
                       (EF3.mul etaSh (decodeEF3_24 (shEvals.extract 24 48))) = clSh1)
    (haccGamma : SqzAcceptsAt kGamma st10)
    (haccEta : SqzAcceptsAt kEta (sqzEfIter kGamma st10).1) :
    let (st11, gamma) := sqzEfIter kGamma st10
    let (st12, eta) := sqzEfIter kEta st11
    RunsTo (5134 + 39 * (kGamma + 1) + 39 * (kEta + 1))
      { ops := v2FnOps_60, ip := 238, codeSep := cs,
        stack := [st10, pRem7, shEvals, ry1,
                  encodeScriptNum clSh1.c2, encodeScriptNum clSh1.c1, encodeScriptNum clSh1.c0,
                  gSh, outerEvals, rx1, g0, rt0, shared, pub],
        altStack := encodeEF3_24 etaSh :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 265, codeSep := cs,
        stack := [st12, pRem7, shEvals, ry1, gSh, outerEvals, rx1, g0, rt0, shared, pub],
        altStack := encodeEF3_24 eta :: encodeEF3_24 gamma :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let shiftT := WhirD13V2Spec.evalShiftTSpec rx1 ry1
  let sh0 := decodeEF3_24 (shEvals.extract 0 24)
  let prodSh := EF3.mul shiftT sh0
  let st11 := (sqzEfIter kGamma st10).1
  have hshiftC : shiftT.canonical := by
    unfold shiftT WhirD13V2Spec.evalShiftTSpec; exact rh_ef3_add_canon _ _
  have hprodC : prodSh.canonical := rh_ef3_mul_canon shiftT sh0
  have hsh0Sz : (shEvals.extract 0 24).size = 24 := by rw [ba_size_extract shEvals 0 24 (by decide), hshSz]; decide
  have hsh1C' : (decodeEF3_24 (shEvals.extract 24 shEvals.size)).canonical := by rw [hshSz]; exact hsh1C
  have hbindEnc : encodeEF3_24 (EF3.add prodSh (EF3.mul etaSh (decodeEF3_24 (shEvals.extract 24 shEvals.size)))) = encodeEF3_24 clSh1 := by
    rw [hshSz]; exact congrArg encodeEF3_24 hbindSh
  have hst11Sz : st11.size = 32 := rh_sqzEfIter_st_size kGamma st10
  have hlk112 := v2FnLookup_of_hasTable htbl v2FnLookup_112
  have hlk5 := v2FnLookup_of_hasTable htbl v2FnLookup_5
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hlk78 := v2FnLookup_of_hasTable htbl v2FnLookup_78
  have hlk45 := v2FnLookup_of_hasTable htbl v2FnLookup_45
  have hf4 := fitsNum_small 4 (by decide)
  have hf5 := fitsNum_small 5 (by decide)
  have hf8 := fitsNum_small 8 (by decide)
  have hf9 := fitsNum_small 9 (by decide)
  have hf24 := fitsNum_small 24 (by decide)
  apply rt_cast_cost (rh_cost_ph6 kGamma kEta)
  apply rt_smallInt 9 hact (ip60 238 (by decide)) (by rw [ops60_c8 0 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 239 (by decide)) (by rw [ops60_c8 1 (by decide)]; rfl) hf9 (by rfl)
  apply rt_smallInt 4 hact (ip60 240 (by decide)) (by rw [ops60_c8 2 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 241 (by decide)) (by rw [ops60_c8 3 (by decide)]; rfl) hf4 (by rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x70]) hcfg hact (ip60 242 (by decide)) (by rw [ops60_c8 4 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn112_EVAL_SHIFT_T hact (ip60 243 (by decide)) (by rw [ops60_c8 5 (by decide)]; rfl) hlk112 decode_v2FnBody_112
    ⟨hcfg, htbl, rfl, rfl, rfl, rx1, ry1, _, hrxSz, hrySz, hrxCan, hryCan, rfl, rfl⟩
  apply rt_smallInt 5 hact (ip60 244 (by decide)) (by rw [ops60_c8 6 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 245 (by decide)) (by rw [ops60_c8 7 (by decide)]; rfl) hf5 (by rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip60 246 (by decide)) (by rw [ops60_c8 8 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_24]
  apply rt_split hcfg hact (ip60 247 (by decide)) (by rw [ops60_c8 9 (by decide)]; rfl) hf24 (by omega)
  apply rt_drop hact (ip60 248 (by decide)) (by rw [ops60_c8 10 (by decide)]; rfl)
  apply rt_smallInt 5 hact (ip60 249 (by decide)) (by rw [ops60_c8 11 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn5_UNP_EF hact (ip60 250 (by decide)) (by rw [ops60_c8 12 (by decide)]; rfl) hlk5 decode_v2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, shEvals.extract 0 24, _, hsh0Sz, hsh0C, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (ip60 251 (by decide)) (by rw [ops60_c8 13 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn0_MULE hact (ip60 252 (by decide)) (by rw [ops60_c8 14 (by decide)]; rfl) hlk0 decode_v2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, shiftT, sh0, _, hshiftC, hsh0C, rfl, rfl⟩
  apply rt_fromAlt hact (ip60 253 (by decide)) (by rw [ops60_c8 15 (by decide)]; rfl)
  apply rt_smallInt 5 hact (ip60 254 (by decide)) (by rw [ops60_c8 16 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn5_UNP_EF hact (ip60 255 (by decide)) (by rw [ops60_c8 17 (by decide)]; rfl) hlk5 decode_v2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, encodeEF3_24 etaSh, _, rh_encodeEF3_24_size etaSh,
     by rw [rh_decodeEF3_24_encode etaSh hetaShC]; exact hetaShC, rfl,
     by rw [rh_decodeEF3_24_encode etaSh hetaShC]⟩
  apply rt_smallInt 8 hact (ip60 256 (by decide)) (by rw [ops60_c8 18 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 257 (by decide)) (by rw [ops60_c8 19 (by decide)]; rfl) hf8 (by rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip60 258 (by decide)) (by rw [ops60_c8 20 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_24]
  apply rt_push (.direct 1) (ByteArray.mk #[0x4e]) hcfg hact (ip60 259 (by decide)) (by rw [ops60_c8 21 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn78_FINAL_CHECK_BIND hact (ip60 260 (by decide)) (by rw [ops60_c8 22 (by decide)]; rfl) hlk78 decode_v2FnBody_78
    ⟨hcfg, htbl, rfl, rfl, rfl, 24, shEvals, etaSh, prodSh, st10, pRem7, shEvals, ry1, clSh1,
     [gSh, outerEvals, rx1, g0, rt0, shared, pub], hf24, by omega, hetaShC, hprodC, hsh1C', hclSh1C, hbindEnc, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x2d]) hcfg hact (ip60 261 (by decide)) (by rw [ops60_c8 23 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn45_SQZ_EF_PK_ALT hact (ip60 262 (by decide)) (by rw [ops60_c8 24 (by decide)]; rfl) hlk45 decode_v2FnBody_45
    ⟨hcfg, htbl, rfl, kGamma, st10, [pRem7, shEvals, ry1, gSh, outerEvals, rx1, g0, rt0, shared, pub],
     by omega, haccGamma, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x2d]) hcfg hact (ip60 263 (by decide)) (by rw [ops60_c8 25 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn45_SQZ_EF_PK_ALT hact (ip60 264 (by decide)) (by rw [ops60_c8 26 (by decide)]; rfl) hlk45 decode_v2FnBody_45
    ⟨hcfg, htbl, rfl, kEta, st11, [pRem7, shEvals, ry1, gSh, outerEvals, rx1, g0, rt0, shared, pub],
     by omega, haccEta, rfl, rfl, rfl, rfl⟩
  exact runsTo_refl _

private theorem fn60_phase8a (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (st12 pRem7 shEvals ry1 gSh outerEvals rx1 g0 rt0 shared pub : ByteArray)
    (gamma eta : EF3) (alt : List ByteArray)
    (hshSz : shEvals.size = 48) (hgShSz : gSh.size = 24) (houterSz : outerEvals.size = 1080)
    (houterCan : ∀ i < 45, (decodeEF3_24 (outerEvals.extract (24 * i) (24 * (i + 1)))).canonical)
    (hsh1C : (decodeEF3_24 (shEvals.extract 24 48)).canonical)
    (hgShC : (decodeEF3_24 gSh).canonical)
    (hgammaC : gamma.canonical) (hetaC : eta.canonical) :
    let traceEvals := ((List.range 32).map (fun i =>
      decodeEF3_24 (outerEvals.extract (24 * i) (24 * (i + 1))))).reverse
    let hornerTr := EF3.horner gamma traceEvals
    let c1 := EF3.add (EF3.mul (decodeEF3_24 (shEvals.extract 24 48)) eta) (decodeEF3_24 gSh)
    let c2 := EF3.add (EF3.mul c1 eta) (decodeEF3_24 (outerEvals.extract 1056 1080))
    RunsTo 2633
      { ops := v2FnOps_60, ip := 265, codeSep := cs,
        stack := [st12, pRem7, shEvals, ry1, gSh, outerEvals, rx1, g0, rt0, shared, pub],
        altStack := encodeEF3_24 eta :: encodeEF3_24 gamma :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 299, codeSep := cs,
        stack := [encodeScriptNum c2.c2, encodeScriptNum c2.c1, encodeScriptNum c2.c0,
                  encodeScriptNum eta.c2, encodeScriptNum eta.c1, encodeScriptNum eta.c0,
                  encodeScriptNum hornerTr.c2, encodeScriptNum hornerTr.c1, encodeScriptNum hornerTr.c0,
                  st12, pRem7, shEvals, ry1, gSh, outerEvals, rx1, g0, rt0, shared, pub],
        altStack := encodeEF3_24 eta :: encodeEF3_24 gamma :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let chunks32 : List ByteArray := (List.range 32).map (fun i => outerEvals.extract (24 * i) (24 * (i + 1)))
  let traceEvals : List EF3 := chunks32.reverse.map decodeEF3_24
  have htrEq : traceEvals = ((List.range 32).map (fun i =>
      decodeEF3_24 (outerEvals.extract (24 * i) (24 * (i + 1))))).reverse := by
    dsimp only [traceEvals, chunks32]; rw [← List.map_reverse, List.map_map]; rfl
  let hornerTr := EF3.horner gamma traceEvals
  let sh1 := decodeEF3_24 (shEvals.extract 24 48)
  let gShVal := decodeEF3_24 gSh
  let outer44 := decodeEF3_24 (outerEvals.extract 1056 1080)
  let c1 := EF3.add (EF3.mul sh1 eta) gShVal
  have htrCan : ∀ x ∈ traceEvals, x.canonical := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
    rw [List.mem_reverse] at hb
    rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
    exact houterCan i (by have := List.mem_range.mp hi; omega)
  have hchunks32Ne : chunks32 ≠ [] := by simp [chunks32]
  have hchunks32Len : chunks32.length = 32 := by simp [chunks32]
  have hchunks32Sz : ∀ b ∈ chunks32, b.size = 24 := by
    intro b hb; rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
    have hi32 : i < 32 := List.mem_range.mp hi
    rw [ba_size_extract outerEvals (24 * i) (24 * (i + 1)) (by omega), houterSz]; omega
  have hchunks32Cat : concatBytes chunks32 = outerEvals.extract 0 768 := by
    have h := rh_concatBytes_chunks24 outerEvals 0 32 (by rw [houterSz]; decide)
    simpa only [Nat.zero_add] using h
  have htrLen : traceEvals.length = 32 := by simp [traceEvals, chunks32]
  obtain ⟨e0, es, htrCons⟩ := rh_list_eq_cons_of_nonempty (show 0 < traceEvals.length by omega)
  have hesLen : es.length = 31 := by rw [htrCons, List.length_cons] at htrLen; omega
  have hesNe : es ≠ [] := by intro h; rw [h] at hesLen; simp at hesLen
  have ⟨hHV, hHU⟩ := rh_horner_pack17_canon gamma hgammaC e0 es
    (htrCan e0 (by rw [htrCons]; simp)) (fun x hx => htrCan x (by rw [htrCons]; simp [hx]))
  have hHU' : unpack17EF3 (hornerPack17 gamma (pack17 e0) (es.map pack17)) = hornerTr := by
    rw [hHU]; dsimp only [hornerTr]; rw [htrCons]
  have hpkMap : chunks32.reverse.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) =
      encodeScriptNum (pack17 e0) :: (es.map pack17).map encodeScriptNum := by
    have h1 : chunks32.reverse.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) =
        (traceEvals.map pack17).map encodeScriptNum := by
      dsimp only [traceEvals]; rw [List.map_map, List.map_map]; rfl
    rw [h1, htrCons, List.map_cons, List.map_cons]
  have hsh1Sz : (shEvals.extract 24 shEvals.size).size = 24 := by rw [ba_size_extract shEvals 24 shEvals.size (by omega), hshSz]; decide
  have hout44Sz : (outerEvals.extract 1056 outerEvals.size).size = 24 := by rw [ba_size_extract outerEvals 1056 outerEvals.size (by omega), houterSz]; decide
  have hout44C : outer44.canonical := houterCan 44 (by decide)
  have hlk32 := v2FnLookup_of_hasTable htbl v2FnLookup_32
  have hlk84 := v2FnLookup_of_hasTable htbl v2FnLookup_84
  have hlk5 := v2FnLookup_of_hasTable htbl v2FnLookup_5
  have hlk37 := v2FnLookup_of_hasTable htbl v2FnLookup_37
  have hlk1 := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hf5 := fitsNum_small 5 (by decide)
  have hf13 := fitsNum_small 13 (by decide)
  have hf14 := fitsNum_small 14 (by decide)
  have hf24 := fitsNum_small 24 (by decide)
  have hf768 := fitsNum_small 768 (by decide)
  have hf1056 := fitsNum_small 1056 (by decide)
  rw [← htrEq]
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + 24 * 32) + (1 + (1 + (1 + (160 + 47 * 31) + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 54 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 16 + (1 + (1 + 54 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 16 + 0)))))))))))))))))))))))))))))))))) (by decide)
  apply rt_smallInt 5 hact (ip60 265 (by decide)) (by rw [ops60_c9 0 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 266 (by decide)) (by rw [ops60_c9 1 (by decide)]; rfl) hf5 (by rfl)
  apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x03]) hcfg hact (ip60 267 (by decide)) (by rw [ops60_c9 2 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_768]
  apply rt_split hcfg hact (ip60 268 (by decide)) (by rw [ops60_c9 3 (by decide)]; rfl) hf768 (by omega)
  apply rt_drop hact (ip60 269 (by decide)) (by rw [ops60_c9 4 (by decide)]; rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip60 270 (by decide)) (by rw [ops60_c9 5 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn32_PK24_HEAD_LOOP hact (ip60 271 (by decide)) (by rw [ops60_c9 6 (by decide)]; rfl) hlk32 decode_v2FnBody_32
    ⟨hcfg, rfl, rfl, chunks32, [st12, pRem7, shEvals, ry1, gSh, outerEvals, rx1, g0, rt0, shared, pub],
     hchunks32Ne, hchunks32Sz, by rw [hchunks32Len]; decide, by rw [hchunks32Len], by rw [hchunks32Cat], rfl⟩
  rw [hpkMap]
  apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip60 272 (by decide)) (by rw [ops60_c9 7 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_32]
  apply rt_push (.direct 1) (ByteArray.mk #[0x54]) hcfg hact (ip60 273 (by decide)) (by rw [ops60_c9 8 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn84_ALT2_UNP_COLSK_ACCUM hact (ip60 274 (by decide)) (by rw [ops60_c9 9 (by decide)]; rfl) hlk84 decode_v2FnBody_84
    ⟨hcfg, htbl, rfl, rfl, encodeEF3_24 eta, encodeEF3_24 gamma,
     st12, pRem7, shEvals, pack17 e0, es.map pack17,
     [ry1, gSh, outerEvals, rx1, g0, rt0, shared, pub], alt,
     rh_encodeEF3_24_size eta, rh_encodeEF3_24_size gamma,
     by rw [rh_decodeEF3_24_encode eta hetaC]; exact hetaC,
     by rw [rh_decodeEF3_24_encode gamma hgammaC]; exact hgammaC,
     by intro h; exact hesNe (List.map_eq_nil_iff.mp h),
     by simp [hesLen],
     by rw [rh_decodeEF3_24_encode gamma hgammaC]; exact hHV,
     by simp [hesLen], rfl,
     by simp [hesLen],
     by rw [rh_decodeEF3_24_encode eta hetaC, rh_decodeEF3_24_encode gamma hgammaC, hHU']⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip60 275 (by decide)) (by rw [ops60_c9 10 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_24]
  apply rt_split hcfg hact (ip60 276 (by decide)) (by rw [ops60_c9 11 (by decide)]; rfl) hf24 (by omega)
  apply rt_nip hact (ip60 277 (by decide)) (by rw [ops60_c9 12 (by decide)]; rfl)
  apply rt_smallInt 5 hact (ip60 278 (by decide)) (by rw [ops60_c9 13 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn5_UNP_EF hact (ip60 279 (by decide)) (by rw [ops60_c9 14 (by decide)]; rfl) hlk5 decode_v2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, shEvals.extract 24 shEvals.size, _, hsh1Sz, by rw [hshSz]; exact hsh1C, rfl, by rw [hshSz]⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x25]) hcfg hact (ip60 280 (by decide)) (by rw [ops60_c9 15 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn37_MULE_DUP3 hact (ip60 281 (by decide)) (by rw [ops60_c9 16 (by decide)]; rfl) hlk37 decode_v2FnBody_37
    ⟨hcfg, htbl, rfl, rfl, rfl, eta, sh1, _, hetaC, hsh1C, rfl, rfl⟩
  apply rt_smallInt 13 hact (ip60 282 (by decide)) (by rw [ops60_c9 17 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 283 (by decide)) (by rw [ops60_c9 18 (by decide)]; rfl) hf13 (by rfl)
  apply rt_smallInt 5 hact (ip60 284 (by decide)) (by rw [ops60_c9 19 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn5_UNP_EF hact (ip60 285 (by decide)) (by rw [ops60_c9 20 (by decide)]; rfl) hlk5 decode_v2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, gSh, _, hgShSz, hgShC, rfl, rfl⟩
  apply rt_smallInt 1 hact (ip60 286 (by decide)) (by rw [ops60_c9 21 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn1_ADDE hact (ip60 287 (by decide)) (by rw [ops60_c9 22 (by decide)]; rfl) hlk1 decode_v2FnBody_1
    ⟨hcfg, rfl, rfl, rfl, EF3.mul sh1 eta, gShVal, _, rh_ef3_mul_canon _ _, hgShC, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x25]) hcfg hact (ip60 288 (by decide)) (by rw [ops60_c9 23 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn37_MULE_DUP3 hact (ip60 289 (by decide)) (by rw [ops60_c9 24 (by decide)]; rfl) hlk37 decode_v2FnBody_37
    ⟨hcfg, htbl, rfl, rfl, rfl, eta, c1, _, hetaC, rh_ef3_add_canon _ _, rfl, rfl⟩
  apply rt_smallInt 14 hact (ip60 290 (by decide)) (by rw [ops60_c9 25 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 291 (by decide)) (by rw [ops60_c9 26 (by decide)]; rfl) hf14 (by rfl)
  apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x04]) hcfg hact (ip60 292 (by decide)) (by rw [ops60_c9 27 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_1056]
  apply rt_split hcfg hact (ip60 293 (by decide)) (by rw [ops60_c9 28 (by decide)]; rfl) hf1056 (by omega)
  apply rt_nip hact (ip60 294 (by decide)) (by rw [ops60_c9 29 (by decide)]; rfl)
  apply rt_smallInt 5 hact (ip60 295 (by decide)) (by rw [ops60_c9 30 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn5_UNP_EF hact (ip60 296 (by decide)) (by rw [ops60_c9 31 (by decide)]; rfl) hlk5 decode_v2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, outerEvals.extract 1056 outerEvals.size, _, hout44Sz, by rw [houterSz]; exact hout44C, rfl, by rw [houterSz]⟩
  apply rt_smallInt 1 hact (ip60 297 (by decide)) (by rw [ops60_c9 32 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn1_ADDE hact (ip60 298 (by decide)) (by rw [ops60_c9 33 (by decide)]; rfl) hlk1 decode_v2FnBody_1
    ⟨hcfg, rfl, rfl, rfl, EF3.mul c1 eta, outer44, _, rh_ef3_mul_canon _ _, hout44C, rfl, rfl⟩
  exact runsTo_refl _

private theorem fn60_phase8b (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (st12 pRem7 shEvals ry1 gSh outerEvals rx1 g0 rt0 shared pub : ByteArray)
    (c2 eta hornerTr : EF3) (alt : List ByteArray)
    (hshSz : shEvals.size = 48) (hg0Sz : g0.size = 24)
    (hc2C : c2.canonical) (hetaC : eta.canonical) (hhornerC : hornerTr.canonical)
    (hg0C : (decodeEF3_24 g0).canonical) (hsh0C : (decodeEF3_24 (shEvals.extract 0 24)).canonical) :
    let c3 := EF3.add (EF3.mul c2 eta) (decodeEF3_24 g0)
    let c4 := EF3.add (EF3.mul c3 eta) (decodeEF3_24 (shEvals.extract 0 24))
    let clW0 := EF3.add hornerTr (EF3.mul eta c4)
    RunsTo 285
      { ops := v2FnOps_60, ip := 299, codeSep := cs,
        stack := [encodeScriptNum c2.c2, encodeScriptNum c2.c1, encodeScriptNum c2.c0,
                  encodeScriptNum eta.c2, encodeScriptNum eta.c1, encodeScriptNum eta.c0,
                  encodeScriptNum hornerTr.c2, encodeScriptNum hornerTr.c1, encodeScriptNum hornerTr.c0,
                  st12, pRem7, shEvals, ry1, gSh, outerEvals, rx1, g0, rt0, shared, pub],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 334, codeSep := cs,
        stack := [encodeScriptNum clW0.c2, encodeScriptNum clW0.c1, encodeScriptNum clW0.c0,
                  st12, pRem7, ry1, rx1, rt0, shared, pub],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let g0Val := decodeEF3_24 g0
  let sh0 := decodeEF3_24 (shEvals.extract 0 24)
  let c3 := EF3.add (EF3.mul c2 eta) g0Val
  let c4 := EF3.add (EF3.mul c3 eta) sh0
  have hsh0Sz : (shEvals.extract 0 24).size = 24 := by rw [ba_size_extract shEvals 0 24 (by decide), hshSz]; decide
  have hlk37 := v2FnLookup_of_hasTable htbl v2FnLookup_37
  have hlk5 := v2FnLookup_of_hasTable htbl v2FnLookup_5
  have hlk1 := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hf5 := fitsNum_small 5 (by decide)
  have hf6 := fitsNum_small 6 (by decide)
  have hf7 := fitsNum_small 7 (by decide)
  have hf11 := fitsNum_small 11 (by decide)
  have hf16 := fitsNum_small 16 (by decide)
  have hf24 := fitsNum_small 24 (by decide)
  apply rt_cast_cost (c1 := 1 + (1 + 54 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 16 + (1 + (1 + 54 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 16 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))))))))))))) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x25]) hcfg hact (ip60 299 (by decide)) (by rw [ops60_c10 0 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn37_MULE_DUP3 hact (ip60 300 (by decide)) (by rw [ops60_c10 1 (by decide)]; rfl) hlk37 decode_v2FnBody_37
    ⟨hcfg, htbl, rfl, rfl, rfl, eta, c2, _, hetaC, hc2C, rfl, rfl⟩
  apply rt_smallInt 16 hact (ip60 301 (by decide)) (by rw [ops60_c10 2 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 302 (by decide)) (by rw [ops60_c10 3 (by decide)]; rfl) hf16 (by rfl)
  apply rt_smallInt 5 hact (ip60 303 (by decide)) (by rw [ops60_c10 4 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn5_UNP_EF hact (ip60 304 (by decide)) (by rw [ops60_c10 5 (by decide)]; rfl) hlk5 decode_v2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, g0, _, hg0Sz, hg0C, rfl, rfl⟩
  apply rt_smallInt 1 hact (ip60 305 (by decide)) (by rw [ops60_c10 6 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn1_ADDE hact (ip60 306 (by decide)) (by rw [ops60_c10 7 (by decide)]; rfl) hlk1 decode_v2FnBody_1
    ⟨hcfg, rfl, rfl, rfl, EF3.mul c2 eta, g0Val, _, rh_ef3_mul_canon _ _, hg0C, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x25]) hcfg hact (ip60 307 (by decide)) (by rw [ops60_c10 8 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn37_MULE_DUP3 hact (ip60 308 (by decide)) (by rw [ops60_c10 9 (by decide)]; rfl) hlk37 decode_v2FnBody_37
    ⟨hcfg, htbl, rfl, rfl, rfl, eta, c3, _, hetaC, rh_ef3_add_canon _ _, rfl, rfl⟩
  apply rt_smallInt 11 hact (ip60 309 (by decide)) (by rw [ops60_c10 10 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 310 (by decide)) (by rw [ops60_c10 11 (by decide)]; rfl) hf11 (by rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip60 311 (by decide)) (by rw [ops60_c10 12 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_24]
  apply rt_split hcfg hact (ip60 312 (by decide)) (by rw [ops60_c10 13 (by decide)]; rfl) hf24 (by omega)
  apply rt_drop hact (ip60 313 (by decide)) (by rw [ops60_c10 14 (by decide)]; rfl)
  apply rt_smallInt 5 hact (ip60 314 (by decide)) (by rw [ops60_c10 15 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn5_UNP_EF hact (ip60 315 (by decide)) (by rw [ops60_c10 16 (by decide)]; rfl) hlk5 decode_v2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, shEvals.extract 0 24, _, hsh0Sz, hsh0C, rfl, rfl⟩
  apply rt_smallInt 1 hact (ip60 316 (by decide)) (by rw [ops60_c10 17 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn1_ADDE hact (ip60 317 (by decide)) (by rw [ops60_c10 18 (by decide)]; rfl) hlk1 decode_v2FnBody_1
    ⟨hcfg, rfl, rfl, rfl, EF3.mul c3 eta, sh0, _, rh_ef3_mul_canon _ _, hsh0C, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (ip60 318 (by decide)) (by rw [ops60_c10 19 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn0_MULE hact (ip60 319 (by decide)) (by rw [ops60_c10 20 (by decide)]; rfl) hlk0 decode_v2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, eta, c4, _, hetaC, rh_ef3_add_canon _ _, rfl, rfl⟩
  apply rt_smallInt 1 hact (ip60 320 (by decide)) (by rw [ops60_c10 21 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn1_ADDE hact (ip60 321 (by decide)) (by rw [ops60_c10 22 (by decide)]; rfl) hlk1 decode_v2FnBody_1
    ⟨hcfg, rfl, rfl, rfl, hornerTr, EF3.mul eta c4, _, hhornerC, rh_ef3_mul_canon _ _, rfl, rfl⟩
  apply rt_smallInt 5 hact (ip60 322 (by decide)) (by rw [ops60_c10 23 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip60 323 (by decide)) (by rw [ops60_c10 24 (by decide)]; rfl) hf5 (by rfl)
  apply rt_drop hact (ip60 324 (by decide)) (by rw [ops60_c10 25 (by decide)]; rfl)
  apply rt_smallInt 6 hact (ip60 325 (by decide)) (by rw [ops60_c10 26 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip60 326 (by decide)) (by rw [ops60_c10 27 (by decide)]; rfl) hf6 (by rfl)
  apply rt_drop hact (ip60 327 (by decide)) (by rw [ops60_c10 28 (by decide)]; rfl)
  apply rt_smallInt 6 hact (ip60 328 (by decide)) (by rw [ops60_c10 29 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip60 329 (by decide)) (by rw [ops60_c10 30 (by decide)]; rfl) hf6 (by rfl)
  apply rt_drop hact (ip60 330 (by decide)) (by rw [ops60_c10 31 (by decide)]; rfl)
  apply rt_smallInt 7 hact (ip60 331 (by decide)) (by rw [ops60_c10 32 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip60 332 (by decide)) (by rw [ops60_c10 33 (by decide)]; rfl) hf7 (by rfl)
  apply rt_drop hact (ip60 333 (by decide)) (by rw [ops60_c10 34 (by decide)]; rfl)
  exact runsTo_refl _

private theorem fn60_phase9 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (clW0 : EF3) (st12 aFinal qNonce8 ry1 rx1 rt0 shared pub : ByteArray) (alt : List ByteArray)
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
    RunsTo (106 + r13.2.2 + r15.2.2)
      { ops := v2FnOps_60, ip := 334, codeSep := cs,
        stack := [encodeScriptNum clW0.c2, encodeScriptNum clW0.c1, encodeScriptNum clW0.c0,
                  st12, (scDeg2Stream 32 wsWhir0 ++ (aFinal ++ (scDeg2Stream 0 wsWhirFin ++ qNonce8))),
                  ry1, rx1, rt0, shared, pub],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 369, codeSep := cs,
        stack := [st16, r15.2.1.2.2,
                  encodeScriptNum r15.2.1.2.1.c2, encodeScriptNum r15.2.1.2.1.c1, encodeScriptNum r15.2.1.2.1.c0,
                  r13.2.1.2.2, ry1, rx1, rt0, shared, pub],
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
  have hpW0 := rh_scDeg2Run_props 32 wsWhir0 st12 clW0 ByteArray.empty hokW0
    (fun _ hi => by simp [show ByteArray.empty.size = 0 from rfl] at hi)
    (by simp [show ByteArray.empty.size = 0 from rfl])
  have hst13Sz : st13.size = 32 := (hpW0.1 hw0Ne).1
  have hclW1C : clW1.canonical := (hpW0.1 hw0Ne).2
  have hst14Sz : st14.size = 32 := sha256_size _
  have hpWFin := rh_scDeg2Run_props 0 wsWhirFin st14 clW1 ByteArray.empty hokWFin
    (fun _ hi => by simp [show ByteArray.empty.size = 0 from rfl] at hi)
    (by simp [show ByteArray.empty.size = 0 from rfl])
  have hst15Sz : st15.size = 32 := (hpWFin.1 hwFinNe).1
  have hqExt0 : qNonce8.extract 0 8 = qNonce8 := by rw [← hqNoSz, rh_ba_extract_full]
  have hqExt8 : qNonce8.extract 8 qNonce8.size = ByteArray.empty := by
    apply ba_ext; rw [hqNoSz, ba_data_extract qNonce8 8 8 (Nat.le_refl _)]
    apply Array.toList_inj.mp; simp [ByteArray.empty, ByteArray.emptyWithCapacity]; rfl
  have hlk76 := v2FnLookup_of_hasTable htbl v2FnLookup_76
  have hlk54 := v2FnLookup_of_hasTable htbl v2FnLookup_54
  have hlk26 := v2FnLookup_of_hasTable htbl v2FnLookup_26
  have hlk95 := v2FnLookup_of_hasTable htbl v2FnLookup_95
  have hlk92 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x5c]) = some v2FnBody_92 from rfl)
  have hf0 := fitsNum_small 0 (by decide)
  have hf3 := fitsNum_small 3 (by decide)
  have hf5 := fitsNum_small 5 (by decide)
  have hf6 := fitsNum_small 6 (by decide)
  have hf8 := fitsNum_small 8 (by decide)
  have hf16 := fitsNum_small 16 (by decide)
  have hf32 := fitsNum_small 32 (by decide)
  have hf3072 := fitsNum_small 3072 (by decide)
  apply rt_cast_cost (rh_cost_ph9 cWhir0 cWhirFin)
  apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip60 334 (by decide)) (by rw [ops60_c11 0 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_32]
  apply rt_smallInt 6 hact (ip60 335 (by decide)) (by rw [ops60_c11 1 (by decide)]; rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x4c]) hcfg hact (ip60 336 (by decide)) (by rw [ops60_c11 2 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn76_SC_DEG2_WRAP hact (ip60 337 (by decide)) (by rw [ops60_c11 3 (by decide)]; rfl) hlk76 decode_v2FnBody_76
    ⟨hcfg, htbl, rfl, rfl, 32, wsWhir0, st12, aFinal ++ (scDeg2Stream 0 wsWhirFin ++ qNonce8), clW0, [ry1, rx1, rt0, shared, pub],
     by omega, by omega, hf32, by omega, hclW0C, hokW0, rfl, by rw [hw0Len]; rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x0c]) hcfg hact (ip60 338 (by decide)) (by rw [ops60_c11 4 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_3072]
  apply rt_push (.direct 1) (ByteArray.mk #[0x36]) hcfg hact (ip60 339 (by decide)) (by rw [ops60_c11 5 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn54_SPLIT_ROLL6_OBS hact (ip60 340 (by decide)) (by rw [ops60_c11 6 (by decide)]; rfl) hlk54 decode_v2FnBody_54
    ⟨hcfg, htbl, rfl, rfl, rfl, 3072, aFinal ++ (scDeg2Stream 0 wsWhirFin ++ qNonce8), alphas0,
     encodeScriptNum clW1.c2, encodeScriptNum clW1.c1, encodeScriptNum clW1.c0, st13, [ry1, rx1, rt0, shared, pub],
     hf3072, by rw [rh_ba_size_append, haFinSz]; omega, by rw [hst13Sz]; decide, rfl,
     by rw [rh_ba_extract_left haFinSz, rh_ba_extract_right haFinSz]⟩
  apply rt_rot hact (ip60 341 (by decide)) (by rw [ops60_c11 7 (by decide)]; rfl)
  apply rt_drop hact (ip60 342 (by decide)) (by rw [ops60_c11 8 (by decide)]; rfl)
  apply rt_push .op0 ByteArray.empty hcfg hact (ip60 343 (by decide)) (by rw [ops60_c11 9 (by decide)]; rfl) (by decide) (by decide)
  apply rt_smallInt 7 hact (ip60 344 (by decide)) (by rw [ops60_c11 10 (by decide)]; rfl)
  apply rt_smallInt 3 hact (ip60 345 (by decide)) (by rw [ops60_c11 11 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip60 346 (by decide)) (by rw [ops60_c11 12 (by decide)]; rfl) hf3 (by rfl)
  apply rt_smallInt 3 hact (ip60 347 (by decide)) (by rw [ops60_c11 13 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip60 348 (by decide)) (by rw [ops60_c11 14 (by decide)]; rfl) hf3 (by rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x1a]) hcfg hact (ip60 349 (by decide)) (by rw [ops60_c11 15 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn26_ROLL7_3 hact (ip60 350 (by decide)) (by rw [ops60_c11 16 (by decide)]; rfl) hlk26 decode_v2FnBody_26
    ⟨hcfg, rfl, rfl, rfl, st14, scDeg2Stream 0 wsWhirFin ++ qNonce8, encodeScriptNum 7, ByteArray.empty,
     alphas0, encodeScriptNum clW1.c2, encodeScriptNum clW1.c1, encodeScriptNum clW1.c0,
     [ry1, rx1, rt0, shared, pub], rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x5f]) hcfg hact (ip60 351 (by decide)) (by rw [ops60_c11 17 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn95_SC_DEG2 hact (ip60 352 (by decide)) (by rw [ops60_c11 18 (by decide)]; rfl) hlk95 decode_v2FnBody_95
    ⟨hcfg, htbl, rfl, rfl, 0, wsWhirFin, st14, qNonce8, clW1, [alphas0, ry1, rx1, rt0, shared, pub],
     by omega, by omega, hf0, by omega, hclW1C, hokWFin, rfl, by rw [hwFinLen]; rfl, rfl⟩
  apply rt_smallInt 5 hact (ip60 353 (by decide)) (by rw [ops60_c11 19 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip60 354 (by decide)) (by rw [ops60_c11 20 (by decide)]; rfl) hf5 (by rfl)
  apply rt_smallInt 8 hact (ip60 355 (by decide)) (by rw [ops60_c11 21 (by decide)]; rfl)
  apply rt_split hcfg hact (ip60 356 (by decide)) (by rw [ops60_c11 22 (by decide)]; rfl) hf8 (by omega)
  rw [hqExt0, hqExt8]
  apply rt_swap hact (ip60 357 (by decide)) (by rw [ops60_c11 23 (by decide)]; rfl)
  apply rt_smallInt 6 hact (ip60 358 (by decide)) (by rw [ops60_c11 24 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip60 359 (by decide)) (by rw [ops60_c11 25 (by decide)]; rfl) hf6 (by rfl)
  apply rt_swap hact (ip60 360 (by decide)) (by rw [ops60_c11 26 (by decide)]; rfl)
  apply rt_smallInt 16 hact (ip60 361 (by decide)) (by rw [ops60_c11 27 (by decide)]; rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x5c]) hcfg hact (ip60 362 (by decide)) (by rw [ops60_c11 28 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn92_CHK_POW hact (ip60 363 (by decide)) (by rw [ops60_c11 29 (by decide)]; rfl) hlk92 decode_v2FnBody_92
    ⟨hcfg, htbl, rfl, rfl, rfl, qNonce8, st15, 16,
     [ByteArray.empty, alphaFin, encodeScriptNum clFin.c2, encodeScriptNum clFin.c1, encodeScriptNum clFin.c0, alphas0, ry1, rx1, rt0, shared, pub],
     by omega, by omega, hf16, hpow, rfl, rfl⟩
  apply rt_swap hact (ip60 364 (by decide)) (by rw [ops60_c11 30 (by decide)]; rfl)
  apply rt_size hact (ip60 365 (by decide)) (by rw [ops60_c11 31 (by decide)]; rfl)
  apply rt_nip hact (ip60 366 (by decide)) (by rw [ops60_c11 32 (by decide)]; rfl)
  apply rt_not hcfg hact (ip60 367 (by decide)) (by rw [ops60_c11 33 (by decide)]; rfl) (by change FitsNum (Int.ofNat 0); exact hf0)
  rw [show encodeScriptNum (if (Int.ofNat ByteArray.empty.data.size == 0) = true then 1 else 0) = encodeBool true from rh_encodeNotInt_nat 0]
  apply rt_verify hact (ip60 368 (by decide)) (by rw [ops60_c11 34 (by decide)]; rfl) rfl
  exact runsTo_refl _

/-! ## Section 6: Phases 10–12 (`shared` Transcript Check, `SQZ_Q_VERIFY`, `EVAL_FINAL_MLE`, Drain & `cert_v2_fn60_ROLE_HEAD`) -/

private theorem fn60_phase10 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alpha24 betaSh24 gamma24 eta24 st16 alphaFin c2 c1 c0 alphas0 ry1 rx1 rt0 shared sharedTail pub : ByteArray)
    (alt : List ByteArray)
    (ha24 : alpha24.size = 24) (hb24 : betaSh24.size = 24) (hg24 : gamma24.size = 24) (he24 : eta24.size = 24)
    (hrt0 : rt0.size = 32) (hal0 : alphas0.size = 144) (halF : alphaFin.size = 168)
    (hrx : rx1.size = 168) (hry : ry1.size = 168)
    (hshared : shared =
      ((((((((rt0 ++ alphas0) ++ alphaFin) ++ rx1) ++ ry1) ++ alpha24) ++ gamma24) ++ betaSh24) ++ eta24) ++ sharedTail) :
    RunsTo 36
      { ops := v2FnOps_60, ip := 369, codeSep := cs,
        stack := [st16, alphaFin, c2, c1, c0, alphas0, ry1, rx1, rt0, shared, pub],
        altStack := eta24 :: gamma24 :: betaSh24 :: alpha24 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 405, codeSep := cs,
        stack := [alpha24, betaSh24, gamma24, eta24, st16, alphaFin, c2, c1, c0, alphas0, ry1, rx1, rt0, shared, pub],
        altStack := sharedTail :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let pref := (((((((rt0 ++ alphas0) ++ alphaFin) ++ rx1) ++ ry1) ++ alpha24) ++ gamma24) ++ betaSh24) ++ eta24
  have hprefSz : pref.size = 776 := by
    dsimp only [pref]; simp only [rh_ba_size_append, hrt0, hal0, halF, hrx, hry, ha24, hg24, hb24, he24]
  have hf1 := fitsNum_small 1 (by decide); have hf2 := fitsNum_small 2 (by decide)
  have hf3 := fitsNum_small 3 (by decide); have hf4 := fitsNum_small 4 (by decide)
  have hf6 := fitsNum_small 6 (by decide); have hf10 := fitsNum_small 10 (by decide)
  have hf11 := fitsNum_small 11 (by decide); have hf12 := fitsNum_small 12 (by decide)
  have hf14 := fitsNum_small 14 (by decide); have hf776 := fitsNum_small 776 (by decide)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))) (by decide)
  apply rt_fromAlt hact (ip60 369 (by decide)) (by rw [ops60_c12 0 (by decide)]; rfl)
  apply rt_fromAlt hact (ip60 370 (by decide)) (by rw [ops60_c12 1 (by decide)]; rfl)
  apply rt_fromAlt hact (ip60 371 (by decide)) (by rw [ops60_c12 2 (by decide)]; rfl)
  apply rt_fromAlt hact (ip60 372 (by decide)) (by rw [ops60_c12 3 (by decide)]; rfl)
  apply rt_smallInt 12 hact (ip60 373 (by decide)) (by rw [ops60_c12 4 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 374 (by decide)) (by rw [ops60_c12 5 (by decide)]; rfl) hf12 (by rfl)
  apply rt_smallInt 10 hact (ip60 375 (by decide)) (by rw [ops60_c12 6 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 376 (by decide)) (by rw [ops60_c12 7 (by decide)]; rfl) hf10 (by rfl)
  apply rt_cat hcfg hact (ip60 377 (by decide)) (by rw [ops60_c12 8 (by decide)]; rfl) (by change ((_ : ByteArray) ++ _).size ≤ 10000; rw [rh_ba_size_append, hrt0, hal0]; decide)
  apply rt_smallInt 6 hact (ip60 378 (by decide)) (by rw [ops60_c12 9 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 379 (by decide)) (by rw [ops60_c12 10 (by decide)]; rfl) hf6 (by rfl)
  apply rt_cat hcfg hact (ip60 380 (by decide)) (by rw [ops60_c12 11 (by decide)]; rfl) (by change ((_ : ByteArray) ++ _).size ≤ 10000; simp only [rh_ba_size_append, hrt0, hal0, halF]; decide)
  apply rt_smallInt 12 hact (ip60 381 (by decide)) (by rw [ops60_c12 12 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 382 (by decide)) (by rw [ops60_c12 13 (by decide)]; rfl) hf12 (by rfl)
  apply rt_cat hcfg hact (ip60 383 (by decide)) (by rw [ops60_c12 14 (by decide)]; rfl) (by change ((_ : ByteArray) ++ _).size ≤ 10000; simp only [rh_ba_size_append, hrt0, hal0, halF, hrx]; decide)
  apply rt_smallInt 11 hact (ip60 384 (by decide)) (by rw [ops60_c12 15 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 385 (by decide)) (by rw [ops60_c12 16 (by decide)]; rfl) hf11 (by rfl)
  apply rt_cat hcfg hact (ip60 386 (by decide)) (by rw [ops60_c12 17 (by decide)]; rfl) (by change ((_ : ByteArray) ++ _).size ≤ 10000; simp only [rh_ba_size_append, hrt0, hal0, halF, hrx, hry]; decide)
  apply rt_smallInt 1 hact (ip60 387 (by decide)) (by rw [ops60_c12 18 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 388 (by decide)) (by rw [ops60_c12 19 (by decide)]; rfl) hf1 (by rfl)
  apply rt_cat hcfg hact (ip60 389 (by decide)) (by rw [ops60_c12 20 (by decide)]; rfl) (by change ((_ : ByteArray) ++ _).size ≤ 10000; simp only [rh_ba_size_append, hrt0, hal0, halF, hrx, hry, ha24]; decide)
  apply rt_smallInt 3 hact (ip60 390 (by decide)) (by rw [ops60_c12 21 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 391 (by decide)) (by rw [ops60_c12 22 (by decide)]; rfl) hf3 (by rfl)
  apply rt_cat hcfg hact (ip60 392 (by decide)) (by rw [ops60_c12 23 (by decide)]; rfl) (by change ((_ : ByteArray) ++ _).size ≤ 10000; simp only [rh_ba_size_append, hrt0, hal0, halF, hrx, hry, ha24, hg24]; decide)
  apply rt_smallInt 2 hact (ip60 393 (by decide)) (by rw [ops60_c12 24 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 394 (by decide)) (by rw [ops60_c12 25 (by decide)]; rfl) hf2 (by rfl)
  apply rt_cat hcfg hact (ip60 395 (by decide)) (by rw [ops60_c12 26 (by decide)]; rfl) (by change ((_ : ByteArray) ++ _).size ≤ 10000; simp only [rh_ba_size_append, hrt0, hal0, halF, hrx, hry, ha24, hg24, hb24]; decide)
  apply rt_smallInt 4 hact (ip60 396 (by decide)) (by rw [ops60_c12 27 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 397 (by decide)) (by rw [ops60_c12 28 (by decide)]; rfl) hf4 (by rfl)
  apply rt_cat hcfg hact (ip60 398 (by decide)) (by rw [ops60_c12 29 (by decide)]; rfl) (by change pref.size ≤ 10000; omega)
  apply rt_smallInt 14 hact (ip60 399 (by decide)) (by rw [ops60_c12 30 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 400 (by decide)) (by rw [ops60_c12 31 (by decide)]; rfl) hf14 (by rfl)
  apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x03]) hcfg hact (ip60 401 (by decide)) (by rw [ops60_c12 32 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_776]
  apply rt_split hcfg hact (ip60 402 (by decide)) (by rw [ops60_c12 33 (by decide)]; rfl) hf776 (by rw [hshared, rh_ba_size_append, hprefSz]; omega)
  have hshL : shared.extract 0 776 = pref := by rw [hshared]; exact rh_ba_extract_left hprefSz
  have hshR : shared.extract 776 shared.size = sharedTail := by rw [hshared]; exact rh_ba_extract_right hprefSz
  rw [hshL, hshR]
  apply rt_toAlt hact (ip60 403 (by decide)) (by rw [ops60_c12 34 (by decide)]; rfl)
  apply rt_eqVerify hact (ip60 404 (by decide)) (by rw [ops60_c12 35 (by decide)]; rfl) rfl
  exact runsTo_refl _

private theorem fn60_phase11 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha24 betaSh24 gamma24 eta24 st16 : ByteArray) (sTail : List ByteArray)
    (m : Nat) (qBlob posBlob : ByteArray) (alt : List ByteArray)
    (hmLt : m < 256) (hqSz : qBlob.size = 4 * m) (hposSz : posBlob.size = 17)
    (hsqzQ : sqzQVerifySpec st16 17 524288 qBlob posBlob) :
    RunsTo (1176 + 15 * m)
      { ops := v2FnOps_60, ip := 405, codeSep := cs,
        stack := alpha24 :: betaSh24 :: gamma24 :: eta24 :: st16 :: sTail,
        altStack := ((ByteArray.mk #[UInt8.ofNat m] ++ qBlob) ++ posBlob) :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 430, codeSep := cs,
        stack := alpha24 :: betaSh24 :: gamma24 :: eta24 :: st16 :: sTail,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let mb := ByteArray.mk #[UInt8.ofNat m]
  let tailB := (mb ++ qBlob) ++ posBlob
  have htailEq : tailB = mb ++ (qBlob ++ posBlob) := rh_ba_append_assoc mb qBlob posBlob
  have hmbSz : mb.size = 1 := rfl
  have hdecM : decodeNatLE mb.data.toList = m := by
    change (UInt8.ofNat m).toNat + 256 * 0 = m
    have hu : (UInt8.ofNat m).toNat = m % 256 := rfl
    rw [hu, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hmLt]
  have hmul4 : Int.ofNat m * Int.ofNat (2 ^ 2) = Int.ofNat (4 * m) := by
    simp only [Int.ofNat_eq_natCast]; omega
  have hposExt0 : posBlob.extract 0 17 = posBlob := by rw [← hposSz, rh_ba_extract_full]
  have hposExt17 : posBlob.extract 17 posBlob.size = ByteArray.empty := by
    apply ba_ext; rw [hposSz, ba_data_extract posBlob 17 17 (Nat.le_refl _)]
    apply Array.toList_inj.mp; simp [ByteArray.empty, ByteArray.emptyWithCapacity]; rfl
  have hlk7 := v2FnLookup_of_hasTable htbl v2FnLookup_7
  have hlk105 := v2FnLookup_of_hasTable htbl v2FnLookup_105
  have hf0 := fitsNum_small 0 (by decide); have hf1 := fitsNum_small 1 (by decide)
  have hf2 := fitsNum_small 2 (by decide); have hf4 := fitsNum_small 4 (by decide)
  have hf6 := fitsNum_small 6 (by decide); have hf17 := fitsNum_small 17 (by decide)
  have hfm := fitsNum_small m (by omega); have hf4m := fitsNum_small (4 * m) (by omega)
  let c105 := 50 + 15 * (qBlob.size / 4) + 18 * ((17 + 7) / 8) + 58 * (17 + if 17 % 8 = 0 then 0 else 1)
  have hcost11 :
      1 + (1 + (1 + (1 + (1 + (1 + 3 + (1 + (1 + (1 + (1 + (1 +
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
      (1 + c105 + 0)))))))))))))))))))))))) = 1176 + 15 * m := by
    dsimp only [c105]
    have hdiv : qBlob.size / 4 = m := by rw [hqSz]; omega
    have h1 : (17 + 7) / 8 = 3 := rfl
    have h2 : (if 17 % 8 = 0 then 0 else 1) = 1 := by decide
    rw [hdiv, h1, h2]
    exact rh_cost_ph11 m
  apply rt_cast_cost hcost11
  apply rt_fromAlt hact (ip60 405 (by decide)) (by rw [ops60_c13 0 (by decide)]; rfl)
  apply rt_smallInt 1 hact (ip60 406 (by decide)) (by rw [ops60_c13 1 (by decide)]; rfl)
  apply rt_split hcfg hact (ip60 407 (by decide)) (by rw [ops60_c13 2 (by decide)]; rfl) hf1 (by rw [show (mb ++ qBlob) ++ posBlob = tailB from rfl, htailEq, rh_ba_size_append, hmbSz]; omega)
  have htL : ((ByteArray.mk #[UInt8.ofNat m] ++ qBlob) ++ posBlob).extract 0 1 = mb := by
    rw [rh_ba_append_assoc]; exact rh_ba_extract_left hmbSz
  have htR : ((ByteArray.mk #[UInt8.ofNat m] ++ qBlob) ++ posBlob).extract 1 ((ByteArray.mk #[UInt8.ofNat m] ++ qBlob) ++ posBlob).size = qBlob ++ posBlob := by
    rw [rh_ba_append_assoc]; exact rh_ba_extract_right hmbSz
  rw [htL, htR]
  apply rt_swap hact (ip60 408 (by decide)) (by rw [ops60_c13 3 (by decide)]; rfl)
  apply rt_smallInt 7 hact (ip60 409 (by decide)) (by rw [ops60_c13 4 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn7_UNP_U64_RAW hact (ip60 410 (by decide)) (by rw [ops60_c13 5 (by decide)]; rfl) hlk7 decode_v2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, mb, _, by rw [hmbSz]; decide, rfl, rfl⟩
  rw [hdecM]
  apply rt_smallInt 2 hact (ip60 411 (by decide)) (by rw [ops60_c13 6 (by decide)]; rfl)
  apply rt_lshift hcfg hact (ip60 412 (by decide)) (by rw [ops60_c13 7 (by decide)]; rfl) hfm hf2 (by decide) (by rw [hmul4]; exact hf4m)
  rw [hmul4]
  apply rt_split hcfg hact (ip60 413 (by decide)) (by rw [ops60_c13 8 (by decide)]; rfl) hf4m (by rw [rh_ba_size_append, hqSz]; omega)
  rw [rh_ba_extract_left hqSz, rh_ba_extract_right hqSz]
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (ip60 414 (by decide)) (by rw [ops60_c13 9 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_17]
  apply rt_split hcfg hact (ip60 415 (by decide)) (by rw [ops60_c13 10 (by decide)]; rfl) hf17 (by omega)
  rw [hposExt0, hposExt17]
  apply rt_size hact (ip60 416 (by decide)) (by rw [ops60_c13 11 (by decide)]; rfl)
  apply rt_nip hact (ip60 417 (by decide)) (by rw [ops60_c13 12 (by decide)]; rfl)
  apply rt_not hcfg hact (ip60 418 (by decide)) (by rw [ops60_c13 13 (by decide)]; rfl) (by change FitsNum (Int.ofNat 0); exact hf0)
  rw [show encodeScriptNum (if (Int.ofNat ByteArray.empty.data.size == 0) = true then 1 else 0) = encodeBool true from rh_encodeNotInt_nat 0]
  apply rt_verify hact (ip60 419 (by decide)) (by rw [ops60_c13 14 (by decide)]; rfl) rfl
  apply rt_smallInt 6 hact (ip60 420 (by decide)) (by rw [ops60_c13 15 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 421 (by decide)) (by rw [ops60_c13 16 (by decide)]; rfl) hf6 (by rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (ip60 422 (by decide)) (by rw [ops60_c13 17 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_17]
  apply rt_push (.direct 3) (ByteArray.mk #[0x00, 0x00, 0x08]) hcfg hact (ip60 423 (by decide)) (by rw [ops60_c13 18 (by decide)]; rfl) (by decide) (by decide)
  rw [← rh_enc_524288]
  apply rt_smallInt 4 hact (ip60 424 (by decide)) (by rw [ops60_c13 19 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip60 425 (by decide)) (by rw [ops60_c13 20 (by decide)]; rfl) hf4 (by rfl)
  apply rt_smallInt 4 hact (ip60 426 (by decide)) (by rw [ops60_c13 21 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip60 427 (by decide)) (by rw [ops60_c13 22 (by decide)]; rfl) hf4 (by rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x69]) hcfg hact (ip60 428 (by decide)) (by rw [ops60_c13 23 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn105_SQZ_Q_VERIFY hact (ip60 429 (by decide)) (by rw [ops60_c13 24 (by decide)]; rfl) hlk105 decode_v2FnBody_105
    ⟨hcfg, rfl, rfl, st16, qBlob, posBlob, 17, 524288, alpha24 :: betaSh24 :: gamma24 :: eta24 :: st16 :: sTail, hsqzQ, rfl, rfl, rfl⟩
  exact runsTo_refl _

private theorem fn60_drain_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt : List ByteArray) :
    ∀ (sk : List ByteArray), sk ≠ [] → sk.length ≤ 32 →
    RunsTo (4 * sk.length)
      { ops := v2FnOps_60, ip := 455, codeSep := cs, stack := sk, altStack := alt,
        controlStack := .loop 454 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 459, codeSep := cs, stack := [], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 454 false :: ctrl) = true := by simp [executionIsActive, hact]
  intro sk
  induction sk with
  | nil => intro h; exact absurd rfl h
  | cons x xs ih =>
    intro _ hle
    have hPre : RunsTo 3
        { ops := v2FnOps_60, ip := 455, codeSep := cs, stack := x :: xs, altStack := alt,
          controlStack := .loop 454 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_60, ip := 458, codeSep := cs, stack := encodeBool (xs.length == 0) :: xs, altStack := alt,
          controlStack := .loop 454 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
      apply rt_drop hactL (ip60 455 (by decide)) (by rw [ops60_c14 25 (by decide)]; rfl)
      apply rt_depth hactL (ip60 456 (by decide)) (by rw [ops60_c14 26 (by decide)]; rfl)
      apply rt_not hcfg hactL (ip60 457 (by decide)) (by rw [ops60_c14 27 (by decide)]; rfl) (fitsNum_small xs.length (by simp at hle; omega))
      rw [rh_encodeNotInt_nat]
      exact runsTo_refl _
    cases xs with
    | nil =>
      exact rt_cast_cost (by simp) (runsTo_trans hPre (rh_until_true hactL (ip60 458 (by decide)) (by rw [ops60_c14 28 (by decide)]; rfl)))
    | cons y ys =>
      have hF : ((y :: ys).length == 0) = false := rfl
      rw [hF] at hPre
      have hRest := ih (List.cons_ne_nil _ _) (by simp only [List.length_cons] at hle ⊢; omega)
      exact rt_cast_cost (by simp only [List.length_cons]; omega)
        (runsTo_trans (runsTo_trans hPre (rh_until_false hactL (ip60 458 (by decide)) (by rw [ops60_c14 28 (by decide)]; rfl))) hRest)

private theorem fn60_phase12 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha24 betaSh24 gamma24 eta24 st16 alphaFin alphas0 ry1 rx1 rt0 shared pub : ByteArray)
    (clFin mleVal : EF3) (inp0 inp1 : TxInput) (aux48 : ByteArray) (alt : List ByteArray)
    (halFinSz : alphaFin.size = 168)
    (halFinCan : ∀ i < 7, (decodeEF3_24 (alphaFin.extract (24 * i) (24 * (i + 1)))).canonical)
    (hclFinC : clFin.canonical)
    (hin0 : tx.inputs[0]? = some inp0)
    (hin0Ge : 6332 ≤ inp0.unlockingBytecode.size) (hin0Le : inp0.unlockingBytecode.size ≤ 10000)
    (hin1 : tx.inputs[1]? = some inp1)
    (hin1Ge : 9580 ≤ inp1.unlockingBytecode.size) (hin1Le : inp1.unlockingBytecode.size ≤ 10000)
    (hin1Tag : inp1.unlockingBytecode.extract 9531 9532 = ByteArray.mk #[0x30])
    (hin1Aux : inp1.unlockingBytecode.extract 9532 9580 = aux48)
    (haFinIn0Can : ∀ i < 128, (decodeEF3_24 ((inp0.unlockingBytecode.extract 3260 6332).extract (24 * i) (24 * (i + 1)))).canonical)
    (hmleEq : evalMleEF3 (decodeEF3List alphaFin 7) (decodeEF3List (inp0.unlockingBytecode.extract 3260 6332) 128) = [mleVal])
    (hw0C : (decodeEF3_24 (aux48.extract 24 48)).canonical)
    (hfinBind : EF3.mul mleVal (decodeEF3_24 (aux48.extract 24 48)) = clFin) :
    RunsTo 10020
      { ops := v2FnOps_60, ip := 430, codeSep := cs,
        stack := [alpha24, betaSh24, gamma24, eta24, st16, alphaFin,
                  encodeScriptNum clFin.c2, encodeScriptNum clFin.c1, encodeScriptNum clFin.c0,
                  alphas0, ry1, rx1, rt0, shared, pub],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_60, ip := 460, codeSep := cs,
        stack := [encodeScriptNum 1], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let aFinalIn0 := inp0.unlockingBytecode.extract 3260 6332
  let w0V := decodeEF3_24 (aux48.extract 24 48)
  have haFinIn0Sz : aFinalIn0.size = 3072 := by
    dsimp only [aFinalIn0]; rw [ba_size_extract inp0.unlockingBytecode 3260 6332 (by decide)]; omega
  have hauxSz : aux48.size = 48 := by
    rw [← hin1Aux, ba_size_extract inp1.unlockingBytecode 9532 9580 (by decide)]; omega
  have haux24Sz : (aux48.extract 24 48).size = 24 := by
    rw [ba_size_extract aux48 24 48 (by decide), hauxSz]; decide
  have hmleC : mleVal.canonical := by
    have hstepCan : ∀ (r : EF3) (l : List EF3), ∀ x ∈ evalMleEF3Step r l, x.canonical := by
      intro r l
      induction l using evalMleEF3Step.induct with
      | case1 f0 f1 rest ih2 =>
        intro x hx; simp only [evalMleEF3Step, List.mem_cons] at hx
        rcases hx with rfl | hrest
        · exact rh_ef3_add_canon _ _
        · exact ih2 x hrest
      | case2 _ _ => intro x hx; simp [evalMleEF3Step] at hx
    have hcan : ∀ (rs : List EF3) (vs : List EF3), rs ≠ [] →
        ∀ v ∈ evalMleEF3 rs vs, v.canonical := by
      intro rs
      induction rs with
      | nil => intro _ hne; exact absurd rfl hne
      | cons r rrest ih =>
        intro vs _ v hv
        cases rrest with
        | nil => exact hstepCan r vs v hv
        | cons r2 rrest2 => exact ih (evalMleEF3Step r vs) (List.cons_ne_nil _ _) v hv
    have hne : (decodeEF3List alphaFin 7) ≠ [] := by
      intro h; have hlen := congrArg List.length h
      simp [decodeEF3List] at hlen
    exact hcan (decodeEF3List alphaFin 7) (decodeEF3List aFinalIn0 128) hne mleVal (by rw [hmleEq]; simp)
  have hlk70 : fnLookup fn (ByteArray.mk #[0x46]) = some v2FnBody_70 :=
    v2FnLookup_of_hasTable htbl (by decide : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x46]) = some v2FnBody_70)
  have hlk115 := v2FnLookup_of_hasTable htbl v2FnLookup_115
  have hlk85 : fnLookup fn (ByteArray.mk #[0x55]) = some v2FnBody_85 :=
    v2FnLookup_of_hasTable htbl (by decide : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x55]) = some v2FnBody_85)
  have hlk5 := v2FnLookup_of_hasTable htbl v2FnLookup_5
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hlk2 := v2FnLookup_of_hasTable htbl v2FnLookup_2
  have hf6 := fitsNum_small 6 (by decide)
  have hf9 := fitsNum_small 9 (by decide)
  apply rt_cast_cost (c1 := 1 + (1 + 8 + (1 + (1 + (1 + (1 + (83 + 115 * (7 - 1) + 565 * 2 ^ (7 - 3)) + (1 + (1 + 15 + (1 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 20 + (1 + (1 + (4 * 12 + (1 + 0))))))))))))))))))))))))))) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x46]) hcfg hact (ip60 430 (by decide)) (by rw [ops60_c14 0 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn70_READ_HEAD_EVAL_SLICE hact (ip60 431 (by decide)) (by rw [ops60_c14 1 (by decide)]; rfl) hlk70 decode_v2FnBody_70
    ⟨hcfg, rfl, rfl, rfl, inp0, hin0, hin0Ge, hin0Le, rfl⟩
  apply rt_smallInt 6 hact (ip60 432 (by decide)) (by rw [ops60_c14 2 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip60 433 (by decide)) (by rw [ops60_c14 3 (by decide)]; rfl) hf6 (by rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x73]) hcfg hact (ip60 434 (by decide)) (by rw [ops60_c14 4 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn115_EVAL_FINAL_MLE hact (ip60 435 (by decide)) (by rw [ops60_c14 5 (by decide)]; rfl) hlk115 decode_v2FnBody_115
    ⟨hcfg, htbl, rfl, rfl, 7, aFinalIn0, alphaFin, mleVal, _, by decide, by decide, haFinIn0Sz, halFinSz, haFinIn0Can, halFinCan, hmleEq, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x55]) hcfg hact (ip60 436 (by decide)) (by rw [ops60_c14 6 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn85_READ_IN1_AUX48 hact (ip60 437 (by decide)) (by rw [ops60_c14 7 (by decide)]; rfl) hlk85 decode_v2FnBody_85
    ⟨hcfg, rfl, rfl, rfl, inp1, aux48, hin1, hin1Le, hin1Ge, hin1Tag, hin1Aux, rfl⟩
  apply rt_nip hact (ip60 438 (by decide)) (by rw [ops60_c14 8 (by decide)]; rfl)
  apply rt_smallInt 5 hact (ip60 439 (by decide)) (by rw [ops60_c14 9 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn5_UNP_EF hact (ip60 440 (by decide)) (by rw [ops60_c14 10 (by decide)]; rfl) hlk5 decode_v2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, aux48.extract 24 48, _, haux24Sz, hw0C, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (ip60 441 (by decide)) (by rw [ops60_c14 11 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn0_MULE hact (ip60 442 (by decide)) (by rw [ops60_c14 12 (by decide)]; rfl) hlk0 decode_v2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, mleVal, w0V, _, hmleC, hw0C, rfl, rfl⟩
  apply rt_smallInt 2 hact (ip60 443 (by decide)) (by rw [ops60_c14 13 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn2_PK_EF hact (ip60 444 (by decide)) (by rw [ops60_c14 14 (by decide)]; rfl) hlk2 decode_v2FnBody_2
    ⟨hcfg, rfl, rfl, rfl, EF3.mul mleVal w0V, _, rh_ef3_mul_canon _ _, rfl, rfl⟩
  apply rt_smallInt 9 hact (ip60 445 (by decide)) (by rw [ops60_c14 15 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip60 446 (by decide)) (by rw [ops60_c14 16 (by decide)]; rfl) hf9 (by rfl)
  apply rt_smallInt 9 hact (ip60 447 (by decide)) (by rw [ops60_c14 17 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip60 448 (by decide)) (by rw [ops60_c14 18 (by decide)]; rfl) hf9 (by rfl)
  apply rt_smallInt 9 hact (ip60 449 (by decide)) (by rw [ops60_c14 19 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip60 450 (by decide)) (by rw [ops60_c14 20 (by decide)]; rfl) hf9 (by rfl)
  apply rt_smallInt 2 hact (ip60 451 (by decide)) (by rw [ops60_c14 21 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn2_PK_EF hact (ip60 452 (by decide)) (by rw [ops60_c14 22 (by decide)]; rfl) hlk2 decode_v2FnBody_2
    ⟨hcfg, rfl, rfl, rfl, clFin, _, hclFinC, rfl, rfl⟩
  apply rt_eqVerify hact (ip60 453 (by decide)) (by rw [ops60_c14 23 (by decide)]; rfl) (congrArg encodeEF3_24 hfinBind)
  apply rh_rt_begin hact (ip60 454 (by decide)) (by rw [ops60_c14 24 (by decide)]; rfl)
  refine runsTo_trans (fn60_drain_loop tx idx cfg fn hcfg cs ctrl hact alt
    [alpha24, betaSh24, gamma24, eta24, st16, alphaFin, alphas0, ry1, rx1, rt0, shared, pub]
    (List.cons_ne_nil _ _) (by simp)) ?_
  apply rt_smallInt 1 hact (ip60 459 (by decide)) (by rw [ops60_c14 29 (by decide)]; rfl)
  exact runsTo_refl _

/-- **Certified `v2FnBody_60` (`ROLE_HEAD`, 600 B, 460 ops, 5 loops, 0 ifs):**
    Direct zero-`sorry` CashVM bytecode certification of the top-level Input 0 verifier
    orchestrator in shipped `whir-m1-d13-v2/code/blob1.hex`, establishing full cryptographic
    correctness of:
    - input validation (`DEPTH = 3`, canonical `pub`, `phead.size = 6640`),
    - BCH-2026 transaction output commitment (`CTX` loop + `roleHeadInitSt`),
    - degree-8 AIR zero-check sumcheck (`SC_DEG8`) + `EVAL_EQ` × `AUX48[0..24]` binding,
    - cyclic shift sumcheck (`SC_DEG2`) + `EVAL_SHIFT_T` binding,
    - trace Horner + `eta`-combination + WHIR Round 0 & Final `SC_DEG2` + 28-bit query PoW,
    - `776 B` `shared` transcript commitment + `SQZ_Q_VERIFY(17, 2^19)` query verification,
    - cross-input `a_final` `EVAL_FINAL_MLE` × `AUX48[24..48]` final claim verification,
      full stack drain, and acceptance (`push 1`). -/
theorem cert_v2_fn60_ROLE_HEAD :
    FnSpec v2FnOps_60 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (pub phead shared : ByteArray) (w : RoleHeadWitness),
        RoleHeadValid tx pub phead shared w ∧
        cost = roleHeadCost tx pub w ∧
        sin = [shared, phead, pub] ∧
        sout = [encodeScriptNum 1]) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, pub, phead, shared, w, hvalid, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  rcases hvalid with
    ⟨hpubSz, hpubCan, hpheadEq, hrt0Sz, hg0Sz, houterSz, hgShSz, hshSz, haFinSz, hqNoSz,
     hksLen, hdeg8Len, hshLen, hw0Len, hwFinLen,
     houtPos, houtLt, houtOk, houtTotSz,
     hin0, hin0Ge, hin0Le, hin1, hin1Ge, hin1Le, hin1Tag, hin1Aux,
     haccAlpha, hokZc, haccEtaZc, hg0Can, hokDeg8, houterCan, hairC, hbindZc,
     haccBetaSh, haccEtaSh, hgShCan, hokShift, hsh0C, hsh1C, hbindSh,
     haccGamma, haccEta, hokW0, hokWFin, hpow,
     hsharedEq, hmLt, hqBlobSz, hposBlobSz, hsqzQ, haFinIn0Can, hmleEq, hw0C, hfinBind⟩
  -- Unpack deterministic transcript intermediates cleanly
  let st0 := roleHeadInitSt tx pub
  let st1 := obsSpec st0 w.rt0
  let st1' := obsSpec st1 w.g0
  let st2 := (sqzEfIter w.kAlpha st1').1
  let alpha := (sqzEfIter w.kAlpha st1').2
  let st3 := (sqzEfVec w.ksZc st2 ByteArray.empty).2.1.1
  let zcR5 := (sqzEfVec w.ksZc st2 ByteArray.empty).2.1.2
  let cZc := (sqzEfVec w.ksZc st2 ByteArray.empty).2.2
  let st4 := (sqzEfIter w.kEtaZc st3).1
  let etaZc := (sqzEfIter w.kEtaZc st3).2
  let clZc0 := EF3.mul etaZc (decodeEF3_24 w.g0)
  let st5 := (scDeg8Spec w.wsDeg8 st4 clZc0 ByteArray.empty).2.1.1
  let clZc1 := (scDeg8Spec w.wsDeg8 st4 clZc0 ByteArray.empty).2.1.2.1
  let rx1 := (scDeg8Spec w.wsDeg8 st4 clZc0 ByteArray.empty).2.1.2.2
  let cDeg8 := (scDeg8Spec w.wsDeg8 st4 clZc0 ByteArray.empty).2.2
  let st6 := obsSpec st5 w.outerEvals
  let st6' := obsSpec st6 w.gSh
  let st7 := (sqzEfIter w.kBetaSh st6').1
  let betaSh := (sqzEfIter w.kBetaSh st6').2
  let st8 := (sqzEfIter w.kEtaSh st7).1
  let etaSh := (sqzEfIter w.kEtaSh st7).2
  let nextEvals := ((List.range 12).map (fun i =>
    decodeEF3_24 (w.outerEvals.extract (768 + 24 * i) (768 + 24 * (i + 1))))).reverse
  let clSh0 := EF3.add (EF3.horner betaSh nextEvals) (EF3.mul etaSh (decodeEF3_24 w.gSh))
  let st9 := (scDeg2Run 0 w.wsShift st8 clSh0 ByteArray.empty).2.1.1
  let clSh1 := (scDeg2Run 0 w.wsShift st8 clSh0 ByteArray.empty).2.1.2.1
  let ry1 := (scDeg2Run 0 w.wsShift st8 clSh0 ByteArray.empty).2.1.2.2
  let cShift := (scDeg2Run 0 w.wsShift st8 clSh0 ByteArray.empty).2.2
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
  let outer44 := decodeEF3_24 (w.outerEvals.extract 1056 1080)
  let c1W := EF3.add (EF3.mul sh1 eta) (decodeEF3_24 w.gSh)
  let c2W := EF3.add (EF3.mul c1W eta) outer44
  let clW0 := roleHeadWhirClaim hornerTr sh0 (decodeEF3_24 w.g0) outer44 (decodeEF3_24 w.gSh) sh1 eta
  let st13 := (scDeg2Run 32 w.wsWhir0 st12 clW0 ByteArray.empty).2.1.1
  let clW1 := (scDeg2Run 32 w.wsWhir0 st12 clW0 ByteArray.empty).2.1.2.1
  let alphas0 := (scDeg2Run 32 w.wsWhir0 st12 clW0 ByteArray.empty).2.1.2.2
  let cWhir0 := (scDeg2Run 32 w.wsWhir0 st12 clW0 ByteArray.empty).2.2
  let st14 := obsSpec st13 w.aFinal
  let st15 := (scDeg2Run 0 w.wsWhirFin st14 clW1 ByteArray.empty).2.1.1
  let clFin := (scDeg2Run 0 w.wsWhirFin st14 clW1 ByteArray.empty).2.1.2.1
  let alphaFin := (scDeg2Run 0 w.wsWhirFin st14 clW1 ByteArray.empty).2.1.2.2
  let cWhirFin := (scDeg2Run 0 w.wsWhirFin st14 clW1 ByteArray.empty).2.2
  let st16 := chkPowNext st15 w.qNonce8
  -- Intermediate sizes & canonicalities
  have hst0Sz : st0.size = 32 := sha256_size _
  have hst6Sz : st6.size = 32 := sha256_size _
  have hst10Sz : st10.size = 32 := sha256_size _
  have hst12Sz : st12.size = 32 := rh_sqzEfIter_st_size w.kEta st11
  have halphaC : alpha.canonical := sqzEfIter_canonical w.kAlpha st1' haccAlpha
  have hetaZcC : etaZc.canonical := sqzEfIter_canonical w.kEtaZc st3 haccEtaZc
  have hbetaShC : betaSh.canonical := sqzEfIter_canonical w.kBetaSh st6' haccBetaSh
  have hetaShC : etaSh.canonical := sqzEfIter_canonical w.kEtaSh st7 haccEtaSh
  have hgammaC : gamma.canonical := sqzEfIter_canonical w.kGamma st10 haccGamma
  have hetaC : eta.canonical := sqzEfIter_canonical w.kEta st11 haccEta
  have hksNe : w.ksZc ≠ [] := by intro h; rw [h] at hksLen; simp at hksLen
  have hdeg8Ne : w.wsDeg8 ≠ [] := by intro h; rw [h] at hdeg8Len; simp at hdeg8Len
  have hshNe : w.wsShift ≠ [] := by intro h; rw [h] at hshLen; simp at hshLen
  have hw0Ne : w.wsWhir0 ≠ [] := by intro h; rw [h] at hw0Len; simp at hw0Len
  have hwFinNe : w.wsWhirFin ≠ [] := by intro h; rw [h] at hwFinLen; simp at hwFinLen
  have hEmptyCan : ∀ i, 24 * (i + 1) ≤ ByteArray.empty.size → (decodeEF3_24 (ByteArray.empty.extract (24 * i) (24 * (i + 1)))).canonical :=
    fun _ hi => by simp [show ByteArray.empty.size = 0 from rfl] at hi
  have hEmptyMod : ByteArray.empty.size % 24 = 0 := by simp [show ByteArray.empty.size = 0 from rfl]
  have hZcP := rh_sqzEfVec_props w.ksZc st2 ByteArray.empty hokZc hEmptyCan hEmptyMod
  have hst3Sz : st3.size = 32 := hZcP.1 hksNe
  have hzcSz : zcR5.size = 120 := by have h := hZcP.2.1; simp [show ByteArray.empty.size = 0 from rfl, hksLen] at h; exact h
  have hzcCan : ∀ i < 5, (decodeEF3_24 (zcR5.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => hZcP.2.2 i (by rw [hzcSz]; omega)
  have hDeg8P := rh_scDeg8Spec_props w.wsDeg8 st4 clZc0 ByteArray.empty hokDeg8 hEmptyCan hEmptyMod
  have hclZc1C : clZc1.canonical := (hDeg8P.1 hdeg8Ne).2
  have hdeg8StrSz : (scDeg8Stream w.wsDeg8).size = 1344 := by rw [hDeg8P.2.1, hdeg8Len]
  have hrxSz : rx1.size = 168 := by have h := hDeg8P.2.2.1; simp [show ByteArray.empty.size = 0 from rfl, hdeg8Len] at h; exact h
  have hrxCan : ∀ i < 7, (decodeEF3_24 (rx1.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => hDeg8P.2.2.2 i (by rw [hrxSz]; omega)
  have hShP := rh_scDeg2Run_props 0 w.wsShift st8 clSh0 ByteArray.empty hokShift hEmptyCan hEmptyMod
  have hclSh1C : clSh1.canonical := (hShP.1 hshNe).2
  have hshStrSz : (scDeg2Stream 0 w.wsShift).size = 336 := by rw [hShP.2.1, hshLen]; decide
  have hrySz : ry1.size = 168 := by have h := hShP.2.2.1; simp [show ByteArray.empty.size = 0 from rfl, hshLen] at h; exact h
  have hryCan : ∀ i < 7, (decodeEF3_24 (ry1.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => hShP.2.2.2 i (by rw [hrySz]; omega)
  have hW0P := rh_scDeg2Run_props 32 w.wsWhir0 st12 clW0 ByteArray.empty hokW0 hEmptyCan hEmptyMod
  have hw0StrSz : (scDeg2Stream 32 w.wsWhir0).size = 336 := by rw [hW0P.2.1, hw0Len]; decide
  have hal0Sz : alphas0.size = 144 := by have h := hW0P.2.2.1; simp [show ByteArray.empty.size = 0 from rfl, hw0Len] at h; exact h
  have hWFinP := rh_scDeg2Run_props 0 w.wsWhirFin st14 clW1 ByteArray.empty hokWFin hEmptyCan hEmptyMod
  have hclFinC : clFin.canonical := (hWFinP.1 hwFinNe).2
  have hwFinStrSz : (scDeg2Stream 0 w.wsWhirFin).size = 336 := by rw [hWFinP.2.1, hwFinLen]; decide
  have halFinSz : alphaFin.size = 168 := by have h := hWFinP.2.2.1; simp [show ByteArray.empty.size = 0 from rfl, hwFinLen] at h; exact h
  have halFinCan : ∀ i < 7, (decodeEF3_24 (alphaFin.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => hWFinP.2.2.2 i (by rw [halFinSz]; omega)
  -- Reassociate `phead` & `shared` for sequential consumption
  let pRem7 := scDeg2Stream 32 w.wsWhir0 ++ (w.aFinal ++ (scDeg2Stream 0 w.wsWhirFin ++ w.qNonce8))
  let pRem4 := w.gSh ++ (scDeg2Stream 0 w.wsShift ++ (w.shEvals ++ pRem7))
  let pRem2 := scDeg8Stream w.wsDeg8 ++ (w.outerEvals ++ pRem4)
  have hpheadReassoc : phead = w.rt0 ++ w.g0 ++ pRem2 := by
    rw [hpheadEq]; unfold roleHeadPhead; dsimp only [pRem2, pRem4, pRem7]
    simp only [rh_ba_append_assoc]
  have hpheadSz : phead.size = 6640 := by
    rw [hpheadReassoc]; dsimp only [pRem2, pRem4, pRem7]
    repeat rw [rh_ba_size_append]
    rw [hrt0Sz, hg0Sz, hdeg8StrSz, houterSz, hgShSz, hshStrSz, hshSz, hw0StrSz, haFinSz, hwFinStrSz, hqNoSz]
  have hsharedReassoc : shared =
      ((((((((w.rt0 ++ alphas0) ++ alphaFin) ++ rx1) ++ ry1) ++ encodeEF3_24 alpha) ++
        encodeEF3_24 gamma) ++ encodeEF3_24 betaSh) ++ encodeEF3_24 eta) ++
      ((ByteArray.mk #[UInt8.ofNat w.m] ++ w.qBlob) ++ w.posBlob) := by
    have hre : ∀ a b c d : ByteArray, ((a ++ b) ++ c) ++ d = a ++ ((b ++ c) ++ d) := fun a b c d => by
      rw [rh_ba_append_assoc, rh_ba_append_assoc, rh_ba_append_assoc]
    exact hsharedEq.trans (hre _ _ _ _)
  -- Compose Phases 1 through 12!
  have hP1 := fn60_phase1 tx idx cfg fnOut hcfg htbl cs ctrl hact shared phead pub altOut hpubSz hpubCan hpheadSz
  have hP2 := fn60_phase2 tx idx cfg fnOut hcfg cs ctrl hact shared phead pub altOut hpubSz houtPos houtLt houtOk houtTotSz
  have hP3 := fn60_phase3 tx idx cfg fnOut hcfg htbl cs ctrl hact st0 w.rt0 w.g0 pRem2 shared pub altOut w.kAlpha w.ksZc
    hst0Sz hrt0Sz hg0Sz hksLen haccAlpha hokZc
  have hP4 := fn60_phase4 tx idx cfg fnOut hcfg htbl cs ctrl hact st3 w.outerEvals pRem4 w.g0 w.rt0 shared pub
    (zcR5 :: encodeEF3_24 alpha :: altOut) w.kEtaZc w.wsDeg8 hst3Sz hg0Sz hg0Can houterSz hdeg8Len haccEtaZc hokDeg8
  have hP5 := fn60_phase5 tx idx cfg fnOut hcfg htbl cs ctrl hact st6 pRem4 w.outerEvals rx1 w.g0 w.rt0 shared pub zcR5
    etaZc clZc1 w.inp1 w.aux48 (encodeEF3_24 alpha :: altOut)
    houterSz houterCan hzcSz hzcCan hrxSz hrxCan hetaZcC hclZc1C hin1 hin1Ge hin1Le hin1Tag hin1Aux hairC hbindZc
  have hP6 := fn60_phase6 tx idx cfg fnOut hcfg htbl cs ctrl hact st6 w.gSh w.shEvals pRem7 w.outerEvals rx1 w.g0 w.rt0 shared pub
    (encodeEF3_24 alpha :: altOut) w.kBetaSh w.kEtaSh w.wsShift
    hst6Sz hgShSz hgShCan hshSz houterSz houterCan hshLen haccBetaSh haccEtaSh hokShift
  have hP7 := fn60_phase7 tx idx cfg fnOut hcfg htbl cs ctrl hact st10 pRem7 w.shEvals ry1 w.gSh w.outerEvals rx1 w.g0 w.rt0 shared pub
    etaSh clSh1 (encodeEF3_24 betaSh :: encodeEF3_24 alpha :: altOut) w.kGamma w.kEta
    hst10Sz hshSz hrxSz hrySz hrxCan hryCan hsh0C hsh1C hetaShC hclSh1C hbindSh haccGamma haccEta
  have hP8a := fn60_phase8a tx idx cfg fnOut hcfg htbl cs ctrl hact st12 pRem7 w.shEvals ry1 w.gSh w.outerEvals rx1 w.g0 w.rt0 shared pub
    gamma eta (encodeEF3_24 betaSh :: encodeEF3_24 alpha :: altOut)
    hshSz hgShSz houterSz houterCan hsh1C hgShCan hgammaC hetaC
  have hP8b := fn60_phase8b tx idx cfg fnOut hcfg htbl cs ctrl hact st12 pRem7 w.shEvals ry1 w.gSh w.outerEvals rx1 w.g0 w.rt0 shared pub
    c2W eta hornerTr (encodeEF3_24 eta :: encodeEF3_24 gamma :: encodeEF3_24 betaSh :: encodeEF3_24 alpha :: altOut)
    hshSz hg0Sz (rh_ef3_add_canon _ _) hetaC (rh_ef3_horner_canon _ _) hg0Can hsh0C
  have hP9 := fn60_phase9 tx idx cfg fnOut hcfg htbl cs ctrl hact clW0 st12 w.aFinal w.qNonce8 ry1 rx1 w.rt0 shared pub
    (encodeEF3_24 eta :: encodeEF3_24 gamma :: encodeEF3_24 betaSh :: encodeEF3_24 alpha :: altOut)
    w.wsWhir0 w.wsWhirFin (rh_ef3_add_canon _ _) hst12Sz haFinSz hqNoSz hw0Len hwFinLen hokW0 hokWFin hpow
  have hP10 := fn60_phase10 tx idx cfg fnOut hcfg cs ctrl hact
    (encodeEF3_24 alpha) (encodeEF3_24 betaSh) (encodeEF3_24 gamma) (encodeEF3_24 eta)
    st16 alphaFin (encodeScriptNum clFin.c2) (encodeScriptNum clFin.c1) (encodeScriptNum clFin.c0)
    alphas0 ry1 rx1 w.rt0 shared ((ByteArray.mk #[UInt8.ofNat w.m] ++ w.qBlob) ++ w.posBlob) pub altOut
    (rh_encodeEF3_24_size alpha) (rh_encodeEF3_24_size betaSh) (rh_encodeEF3_24_size gamma) (rh_encodeEF3_24_size eta)
    hrt0Sz hal0Sz halFinSz hrxSz hrySz hsharedReassoc
  have hP11 := fn60_phase11 tx idx cfg fnOut hcfg htbl cs ctrl hact
    (encodeEF3_24 alpha) (encodeEF3_24 betaSh) (encodeEF3_24 gamma) (encodeEF3_24 eta) st16
    [alphaFin, encodeScriptNum clFin.c2, encodeScriptNum clFin.c1, encodeScriptNum clFin.c0, alphas0, ry1, rx1, w.rt0, shared, pub]
    w.m w.qBlob w.posBlob altOut hmLt hqBlobSz hposBlobSz hsqzQ
  have hP12 := fn60_phase12 tx idx cfg fnOut hcfg htbl cs ctrl hact
    (encodeEF3_24 alpha) (encodeEF3_24 betaSh) (encodeEF3_24 gamma) (encodeEF3_24 eta)
    st16 alphaFin alphas0 ry1 rx1 w.rt0 shared pub clFin w.mleVal w.inp0 w.inp1 w.aux48 altOut
    halFinSz halFinCan hclFinC hin0 hin0Ge hin0Le hin1 hin1Ge hin1Le hin1Tag hin1Aux haFinIn0Can hmleEq hw0C hfinBind
  rw [← hpheadReassoc] at hP3
  have hP8 := rt_cast_cost (by decide : 2633 + 285 = 2918) (runsTo_trans hP8a hP8b)
  have h12 := runsTo_trans hP1 hP2
  have h13 := runsTo_trans h12 hP3
  have h14 := runsTo_trans h13 hP4
  have h15 := runsTo_trans h14 hP5
  have h16 := runsTo_trans h15 hP6
  have h17 := runsTo_trans h16 hP7
  have h18 := runsTo_trans h17 hP8
  have h19 := runsTo_trans h18 hP9
  have h110 := runsTo_trans h19 hP10
  have h111 := runsTo_trans h110 hP11
  have hAll := runsTo_trans h111 hP12
  rw [v2FnOps_60_size]
  exact hAll

end CashVM.WhirD13V2Cert
