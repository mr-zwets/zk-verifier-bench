import CashVM.MiniVmV3CertCore
import CashVM.MiniVmV3CertAirCore
import CashVM.MiniVmV3CertEqShift
import CashVM.MiniVmV3CertScMle
import CashVM.MiniVmV3CertMle
import CashVM.MiniVmV3CertRoleCode
import CashVM.MiniVmV3CertRoleT0

/-!
# CashVM.MiniVmV3CertRoleHeadSpec

Specification, O(log N) bytecode indexing, and generic slice-embedding theorems for the
top-level `minivm-v3` `ROLE_HEAD` orchestrator (`mv3FnBody_87`, 684 ops, Input 0):
- `mv3InitStBytes`, `MiniVmV3RoleHeadWitness`, `miniVmV3RoleHeadPhead`, `miniVmV3RoleHeadInitSt`,
  `MiniVmV3RoleHeadValid`
- `mv3FnOps_87_size` (`684`) & `mv3Fn87_op_c0..c17`
- `runsTo_embed_slice` & `runsTo_embed_pure_eval` lifting `cert_mv3_progCtlCheck_iff` (`23..52`),
  `cert_mv3_fn87_CTX_loop` (`65..118`), and `cert_mv3_digitLoop` (`280..327`) directly into `mv3FnOps_87`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV3Spec

open CashVM CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert CashVM.WhirD13V2Spec
open CashVM.MiniVmV2Spec CashVM.MiniVmV3Cert

/-- Exact 32-byte domain-separated SHA-256 initial state (`sha256(domainHeader(cfg))`)
    embedded at `mv3FnOps_87[144]`. -/
def mv3InitStBytes : ByteArray := ByteArray.mk #[
  0x49, 0x81, 0xc8, 0xba, 0x74, 0x12, 0x67, 0x06, 0x87, 0x95, 0xe2, 0x21, 0x01, 0xe5, 0x8e, 0x7a,
  0x95, 0x07, 0xe4, 0xac, 0x20, 0x24, 0x1e, 0x11, 0x4b, 0xd2, 0xd2, 0x0d, 0x06, 0xc4, 0x3e, 0xeb
]

/-- Witness bundle for a valid `minivm-v3` `ROLE_HEAD` (`fn87`) verification transcript. -/
structure MiniVmV3RoleHeadWitness where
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

/-- Reconstructed `7,144`-byte `phead` proof payload consumed sequentially by `mv3FnBody_87`. -/
def miniVmV3RoleHeadPhead (w : MiniVmV3RoleHeadWitness) : ByteArray :=
  w.rt0 ++ w.g0 ++ scDeg8Stream w.wsDeg8 ++ w.outerEvals ++ w.gSh ++
  scDeg2Stream 0 w.wsShift ++ w.shEvals ++ scDeg2Stream 32 w.wsWhir0 ++
  w.aFinal ++ scDeg2Stream 0 w.wsWhirFin ++ w.qNonce8

/-- Initial Fiat-Shamir transcript state `st0` bound to `mv3InitStBytes`, `pub96`, and `tx.outputs`. -/
def miniVmV3RoleHeadInitSt (tx : Tx) (pub96 : ByteArray) : ByteArray :=
  let ctxLanes := ctxHashToLanes32 (Sha256.sha256 (serializeOutputsVm tx.outputs))
  Sha256.sha256 (((mv3InitStBytes ++ ByteArray.mk #[0x00]) ++ pub96) ++ ctxLanes)

/-- Complete mathematical validity predicate `MiniVmV3RoleHeadValid tx pub96 prog320 phead shared w`
    capturing every cryptographic check enforced by `mv3FnBody_87` (`ROLE_HEAD`, Input 0). -/
def MiniVmV3RoleHeadValid (tx : Tx) (pub96 prog320 phead shared : ByteArray)
    (w : MiniVmV3RoleHeadWitness) : Prop :=
  -- 1. Universal program (including 512-bit SWAR control-word validation) & public state + proof sizes
  pub96.size = 96 ∧
  prog320.size = 320 ∧
  Sha256.sha256 prog320 = pub96.extract 0 32 ∧
  mv3ProgCtlValid (prog320.extract 0 64) ∧
  (∀ i < 32, FpCanon (Int.ofNat (decodeNatLE ((prog320.extract 64 320).extract (8 * i) (8 * (i + 1))).data.toList))) ∧
  (∀ i < 8, FpCanon (Int.ofNat (decodeNatLE ((pub96.extract 32 96).extract (8 * i) (8 * (i + 1))).data.toList))) ∧
  phead = miniVmV3RoleHeadPhead w ∧
  w.rt0.size = 32 ∧ w.g0.size = 24 ∧ w.outerEvals.size = 1584 ∧
  w.gSh.size = 24 ∧ w.shEvals.size = 48 ∧ w.aFinal.size = 3072 ∧ w.qNonce8.size = 8 ∧
  w.ksZc.length = 6 ∧ w.wsDeg8.length = 7 ∧ w.wsShift.length = 7 ∧
  w.wsWhir0.length = 6 ∧ w.wsWhirFin.length = 7 ∧
  -- 2. Transaction outputs & cross-input commitments
  1 ≤ tx.outputs.size ∧ tx.outputs.size < 100000 ∧
  (∀ k : Nat, (hk : k < tx.outputs.size) → OkCtxOutput (tx.outputs[k]'hk)) ∧
  (serializeOutputsVm tx.outputs).size ≤ 10000 ∧
  tx.inputs[0]? = some w.inp0 ∧
  7224 ≤ w.inp0.unlockingBytecode.size ∧ w.inp0.unlockingBytecode.size ≤ 10000 ∧
  tx.inputs[1]? = some w.inp1 ∧
  9019 ≤ w.inp1.unlockingBytecode.size ∧ w.inp1.unlockingBytecode.size ≤ 10000 ∧
  w.inp1.unlockingBytecode.extract 8970 8971 = ByteArray.mk #[0x30] ∧
  w.inp1.unlockingBytecode.extract 8971 9019 = w.aux48 ∧
  -- 3. Transcript progression & degree-8 universal 84-constraint AIR zero-check sumcheck
  let st0 := miniVmV3RoleHeadInitSt tx pub96
  let st1 := obsSpec st0 w.rt0
  let st1' := obsSpec st1 w.g0
  let (st2, alpha) := sqzEfIter w.kAlpha st1'
  let (okZc, (st3, zcR6), _) := sqzEfVec w.ksZc st2 ByteArray.empty
  let (st4, etaZc) := sqzEfIter w.kEtaZc st3
  let g0Val := decodeEF3_24 w.g0
  let clZc0 := EF3.mul etaZc g0Val
  let (okDeg8, (st5, clZc1, rx1), _) := scDeg8Spec w.wsDeg8 st4 clZc0 ByteArray.empty
  let st6 := obsSpec st5 w.outerEvals
  let eq6Val := evalEqListEF3 (decodeEF3List zcR6 6) (decodeEF3List (rx1.extract 0 144) 6)
  let eqVal := EF3.mul eq6Val (EF3.oneMinus (decodeEF3_24 (rx1.extract 144 168)))
  let air62 := decodeEF3_24 (w.aux48.extract 0 24)
  let digL := decodeEF3List (w.outerEvals.extract 1056 1584) 22
  let air84 := (digL.map digitChkEF3).foldl (fun a c => EF3.add (EF3.mul a alpha) c) air62
  let outer11 := decodeEF3_24 (w.outerEvals.extract 264 288)
  -- 4. 6-bit cyclic shift sumcheck (`N_NEXT = 11` at `outerEvals[0..264)`)
  let st6' := obsSpec st6 w.gSh
  let (st7, betaSh) := sqzEfIter w.kBetaSh st6'
  let (st8, etaSh) := sqzEfIter w.kEtaSh st7
  let nextEvals := ((List.range 11).map (fun i =>
    decodeEF3_24 (w.outerEvals.extract (24 * i) (24 * (i + 1))))).reverse
  let gShVal := decodeEF3_24 w.gSh
  let clSh0 := EF3.add (EF3.horner betaSh nextEvals) (EF3.mul etaSh gShVal)
  let (okShift, (st9, clSh1, ry1), _) := scDeg2Run 0 w.wsShift st8 clSh0 ByteArray.empty
  let st10 := obsSpec st9 w.shEvals
  let shiftT := evalMinivmShiftTSpec (decodeEF3List rx1 7) (decodeEF3List ry1 7)
  let sh0 := decodeEF3_24 (w.shEvals.extract 0 24)
  let sh1 := decodeEF3_24 (w.shEvals.extract 24 48)
  -- 5. 54-column witness Horner (`outerEvals[288..1584)`) + WHIR Round 0 & Final sumcheck + Query PoW
  let (st11, gamma) := sqzEfIter w.kGamma st10
  let (st12, eta) := sqzEfIter w.kEta st11
  let traceEvals := ((List.range 54).map (fun i =>
    decodeEF3_24 (w.outerEvals.extract (288 + 24 * i) (288 + 24 * (i + 1))))).reverse
  let clW0 := roleHeadWhirClaim (EF3.horner gamma traceEvals) sh0 g0Val outer11 gShVal sh1 eta
  let (okWhir0, (st13, clW1, alphas0), _) := scDeg2Run 32 w.wsWhir0 st12 clW0 ByteArray.empty
  let st14 := obsSpec st13 w.aFinal
  let (okWhirFin, (st15, clFin, alphaFin), _) := scDeg2Run 0 w.wsWhirFin st14 clW1 ByteArray.empty
  let st16 := chkPowNext st15 w.qNonce8
  -- 6. Canonical `shared` transcript prefix (776 B) & query payload + `EVAL_FINAL_MLE`
  let sharedPref :=
    (((((((w.rt0 ++ alphas0) ++ alphaFin) ++ rx1) ++ ry1) ++ encodeEF3_24 alpha) ++
      encodeEF3_24 gamma) ++ encodeEF3_24 betaSh) ++ encodeEF3_24 eta
  let aFinalIn0 := w.inp0.unlockingBytecode.extract 4152 7224
  let w0V := decodeEF3_24 (w.aux48.extract 24 48)
  -- Conjunction of all cryptographic checks
  SqzAcceptsAt w.kAlpha st1' ∧
  okZc ∧
  SqzAcceptsAt w.kEtaZc st3 ∧
  g0Val.canonical ∧
  okDeg8 ∧
  (∀ i < 66, (decodeEF3_24 (w.outerEvals.extract (24 * i) (24 * (i + 1)))).canonical) ∧
  air62.canonical ∧
  EF3.add (EF3.mul eqVal air84) (EF3.mul etaZc outer11) = clZc1 ∧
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

end CashVM.MiniVmV3Spec

namespace CashVM.MiniVmV3Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec CashVM.MiniVmV2Cert
open CashVM.MiniVmV3Bytes CashVM.MiniVmV3Decode CashVM.MiniVmV3Spec

/-! ## Section 1: O(log N) Indexing for `mv3FnOps_87` (684 ops) -/

theorem mv3FnOps_87_size : mv3FnOps_87.size = 684 := by
  simp [mv3FnOps_87, Array.size_append, mv3Fn_87__sz_t3_0, mv3Fn_87__sz_t0_8]

theorem ip87 (k : Nat) (hk : k < 684) : k < mv3FnOps_87.size := by
  rw [mv3FnOps_87_size]; exact hk

private theorem mv3Fn87_op_t3_0 {i : Nat} (hi : i < 640) :
    mv3FnOps_87[i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__t3_0[i]'(by rw [mv3Fn_87__sz_t3_0]; omega) := by
  unfold mv3FnOps_87; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_t3_0]; omega)]

private theorem mv3Fn87_op_t2_0 {i : Nat} (hi : i < 320) :
    mv3FnOps_87[i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__t2_0[i]'(by rw [mv3Fn_87__sz_t2_0]; omega) := by
  rw [mv3Fn87_op_t3_0 (by omega)]; unfold mv3Fn_87__t3_0; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_t2_0]; omega)]

private theorem mv3Fn87_op_t2_1 {i : Nat} (hi : i < 320) :
    mv3FnOps_87[320 + i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__t2_1[i]'(by rw [mv3Fn_87__sz_t2_1]; omega) := by
  rw [mv3Fn87_op_t3_0 (by omega)]; unfold mv3Fn_87__t3_0; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_t2_0]; omega)]
  simp only [mv3Fn_87__sz_t2_0, show 320 + i - 320 = i by omega]

theorem mv3Fn87_op_c0 (i : Nat) (hi : i < 40) : mv3FnOps_87[i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__c0[i]'hi := by
  rw [mv3Fn87_op_t2_0 (by omega)]; unfold mv3Fn_87__t2_0; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_t1_0]; omega)]
  unfold mv3Fn_87__t1_0; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_t0_0]; omega)]
  unfold mv3Fn_87__t0_0; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_c0]; omega)]; rfl

theorem mv3Fn87_op_c1 (i : Nat) (hi : i < 40) : mv3FnOps_87[40 + i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__c1[i]'hi := by
  rw [mv3Fn87_op_t2_0 (by omega)]; unfold mv3Fn_87__t2_0; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_t1_0]; omega)]
  unfold mv3Fn_87__t1_0; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_t0_0]; omega)]
  unfold mv3Fn_87__t0_0; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_c0]; omega)]
  simp only [mv3Fn_87__sz_c0, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn87_op_c2 (i : Nat) (hi : i < 40) : mv3FnOps_87[80 + i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__c2[i]'hi := by
  rw [mv3Fn87_op_t2_0 (by omega)]; unfold mv3Fn_87__t2_0; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_t1_0]; omega)]
  unfold mv3Fn_87__t1_0; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_t0_0]; omega)]
  simp only [mv3Fn_87__sz_t0_0, show 80 + i - 80 = i by omega]
  unfold mv3Fn_87__t0_1; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_c2]; omega)]; rfl

theorem mv3Fn87_op_c3 (i : Nat) (hi : i < 40) : mv3FnOps_87[120 + i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__c3[i]'hi := by
  rw [mv3Fn87_op_t2_0 (by omega)]; unfold mv3Fn_87__t2_0; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_t1_0]; omega)]
  unfold mv3Fn_87__t1_0; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_t0_0]; omega)]
  simp only [mv3Fn_87__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold mv3Fn_87__t0_1; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_c2]; omega)]
  simp only [mv3Fn_87__sz_c2, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn87_op_c4 (i : Nat) (hi : i < 40) : mv3FnOps_87[160 + i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__c4[i]'hi := by
  rw [mv3Fn87_op_t2_0 (by omega)]; unfold mv3Fn_87__t2_0; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_t1_0]; omega)]
  simp only [mv3Fn_87__sz_t1_0, show 160 + i - 160 = i by omega]
  unfold mv3Fn_87__t1_1; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_t0_2]; omega)]
  unfold mv3Fn_87__t0_2; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_c4]; omega)]; rfl

theorem mv3Fn87_op_c5 (i : Nat) (hi : i < 40) : mv3FnOps_87[200 + i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__c5[i]'hi := by
  rw [mv3Fn87_op_t2_0 (by omega)]; unfold mv3Fn_87__t2_0; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_t1_0]; omega)]
  simp only [mv3Fn_87__sz_t1_0, show 200 + i - 160 = 40 + i by omega]
  unfold mv3Fn_87__t1_1; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_t0_2]; omega)]
  unfold mv3Fn_87__t0_2; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_c4]; omega)]
  simp only [mv3Fn_87__sz_c4, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn87_op_c6 (i : Nat) (hi : i < 40) : mv3FnOps_87[240 + i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__c6[i]'hi := by
  rw [mv3Fn87_op_t2_0 (by omega)]; unfold mv3Fn_87__t2_0; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_t1_0]; omega)]
  simp only [mv3Fn_87__sz_t1_0, show 240 + i - 160 = 80 + i by omega]
  unfold mv3Fn_87__t1_1; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_t0_2]; omega)]
  simp only [mv3Fn_87__sz_t0_2, show 80 + i - 80 = i by omega]
  unfold mv3Fn_87__t0_3; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_c6]; omega)]; rfl

theorem mv3Fn87_op_c7 (i : Nat) (hi : i < 40) : mv3FnOps_87[280 + i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__c7[i]'hi := by
  rw [mv3Fn87_op_t2_0 (by omega)]; unfold mv3Fn_87__t2_0; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_t1_0]; omega)]
  simp only [mv3Fn_87__sz_t1_0, show 280 + i - 160 = 120 + i by omega]
  unfold mv3Fn_87__t1_1; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_t0_2]; omega)]
  simp only [mv3Fn_87__sz_t0_2, show 120 + i - 80 = 40 + i by omega]
  unfold mv3Fn_87__t0_3; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_c6]; omega)]
  simp only [mv3Fn_87__sz_c6, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn87_op_c8 (i : Nat) (hi : i < 40) : mv3FnOps_87[320 + i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__c8[i]'hi := by
  rw [mv3Fn87_op_t2_1 (by omega)]; unfold mv3Fn_87__t2_1; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_t1_2]; omega)]
  unfold mv3Fn_87__t1_2; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_t0_4]; omega)]
  unfold mv3Fn_87__t0_4; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_c8]; omega)]; rfl

private theorem mrh3ArrIdxEq {α : Type} (a : Array α) {i j : Nat} (hij : i = j)
    (hi : i < a.size) (hj : j < a.size) : a[i]'hi = a[j]'hj := by subst hij; rfl

theorem mv3Fn87_op_c9 (i : Nat) (hi : i < 40) : mv3FnOps_87[360 + i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__c9[i]'hi := by
  rw [mrh3ArrIdxEq mv3FnOps_87 (show 360 + i = 320 + (40 + i) by omega) (by rw [mv3FnOps_87_size]; omega) (by rw [mv3FnOps_87_size]; omega),
      mv3Fn87_op_t2_1 (by omega)]
  unfold mv3Fn_87__t2_1; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_t1_2]; omega)]
  unfold mv3Fn_87__t1_2; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_t0_4]; omega)]
  unfold mv3Fn_87__t0_4; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_c8]; omega)]
  simp only [mv3Fn_87__sz_c8, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn87_op_c10 (i : Nat) (hi : i < 40) : mv3FnOps_87[400 + i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__c10[i]'hi := by
  rw [mrh3ArrIdxEq mv3FnOps_87 (show 400 + i = 320 + (80 + i) by omega) (by rw [mv3FnOps_87_size]; omega) (by rw [mv3FnOps_87_size]; omega),
      mv3Fn87_op_t2_1 (by omega)]
  unfold mv3Fn_87__t2_1; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_t1_2]; omega)]
  unfold mv3Fn_87__t1_2; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_t0_4]; omega)]
  simp only [mv3Fn_87__sz_t0_4, show 80 + i - 80 = i by omega]
  unfold mv3Fn_87__t0_5; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_c10]; omega)]; rfl

theorem mv3Fn87_op_c11 (i : Nat) (hi : i < 40) : mv3FnOps_87[440 + i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__c11[i]'hi := by
  rw [mrh3ArrIdxEq mv3FnOps_87 (show 440 + i = 320 + (120 + i) by omega) (by rw [mv3FnOps_87_size]; omega) (by rw [mv3FnOps_87_size]; omega),
      mv3Fn87_op_t2_1 (by omega)]
  unfold mv3Fn_87__t2_1; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_t1_2]; omega)]
  unfold mv3Fn_87__t1_2; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_t0_4]; omega)]
  simp only [mv3Fn_87__sz_t0_4, show 120 + i - 80 = 40 + i by omega]
  unfold mv3Fn_87__t0_5; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_c10]; omega)]
  simp only [mv3Fn_87__sz_c10, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn87_op_c12 (i : Nat) (hi : i < 40) : mv3FnOps_87[480 + i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__c12[i]'hi := by
  rw [mrh3ArrIdxEq mv3FnOps_87 (show 480 + i = 320 + (160 + i) by omega) (by rw [mv3FnOps_87_size]; omega) (by rw [mv3FnOps_87_size]; omega),
      mv3Fn87_op_t2_1 (by omega)]
  unfold mv3Fn_87__t2_1; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_t1_2]; omega)]
  simp only [mv3Fn_87__sz_t1_2, show 160 + i - 160 = i by omega]
  unfold mv3Fn_87__t1_3; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_t0_6]; omega)]
  unfold mv3Fn_87__t0_6; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_c12]; omega)]; rfl

theorem mv3Fn87_op_c13 (i : Nat) (hi : i < 40) : mv3FnOps_87[520 + i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__c13[i]'hi := by
  rw [mrh3ArrIdxEq mv3FnOps_87 (show 520 + i = 320 + (200 + i) by omega) (by rw [mv3FnOps_87_size]; omega) (by rw [mv3FnOps_87_size]; omega),
      mv3Fn87_op_t2_1 (by omega)]
  unfold mv3Fn_87__t2_1; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_t1_2]; omega)]
  simp only [mv3Fn_87__sz_t1_2, show 200 + i - 160 = 40 + i by omega]
  unfold mv3Fn_87__t1_3; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_t0_6]; omega)]
  unfold mv3Fn_87__t0_6; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_c12]; omega)]
  simp only [mv3Fn_87__sz_c12, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn87_op_c14 (i : Nat) (hi : i < 40) : mv3FnOps_87[560 + i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__c14[i]'hi := by
  rw [mrh3ArrIdxEq mv3FnOps_87 (show 560 + i = 320 + (240 + i) by omega) (by rw [mv3FnOps_87_size]; omega) (by rw [mv3FnOps_87_size]; omega),
      mv3Fn87_op_t2_1 (by omega)]
  unfold mv3Fn_87__t2_1; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_t1_2]; omega)]
  simp only [mv3Fn_87__sz_t1_2, show 240 + i - 160 = 80 + i by omega]
  unfold mv3Fn_87__t1_3; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_t0_6]; omega)]
  simp only [mv3Fn_87__sz_t0_6, show 80 + i - 80 = i by omega]
  unfold mv3Fn_87__t0_7; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_c14]; omega)]; rfl

theorem mv3Fn87_op_c15 (i : Nat) (hi : i < 40) : mv3FnOps_87[600 + i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__c15[i]'hi := by
  rw [mrh3ArrIdxEq mv3FnOps_87 (show 600 + i = 320 + (280 + i) by omega) (by rw [mv3FnOps_87_size]; omega) (by rw [mv3FnOps_87_size]; omega),
      mv3Fn87_op_t2_1 (by omega)]
  unfold mv3Fn_87__t2_1; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_t1_2]; omega)]
  simp only [mv3Fn_87__sz_t1_2, show 280 + i - 160 = 120 + i by omega]
  unfold mv3Fn_87__t1_3; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_t0_6]; omega)]
  simp only [mv3Fn_87__sz_t0_6, show 120 + i - 80 = 40 + i by omega]
  unfold mv3Fn_87__t0_7; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_c14]; omega)]
  simp only [mv3Fn_87__sz_c14, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn87_op_c16 (i : Nat) (hi : i < 40) : mv3FnOps_87[640 + i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__c16[i]'hi := by
  unfold mv3FnOps_87; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_t3_0]; omega)]
  simp only [mv3Fn_87__sz_t3_0, show 640 + i - 640 = i by omega]
  unfold mv3Fn_87__t0_8; rw [Array.getElem_append_left (by rw [mv3Fn_87__sz_c16]; omega)]; rfl

theorem mv3Fn87_op_c17 (i : Nat) (hi : i < 4) : mv3FnOps_87[680 + i]'(by rw [mv3FnOps_87_size]; omega) = mv3Fn_87__c17[i]'hi := by
  unfold mv3FnOps_87; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_t3_0]; omega)]
  simp only [mv3Fn_87__sz_t3_0, show 680 + i - 640 = 40 + i by omega]
  unfold mv3Fn_87__t0_8; rw [Array.getElem_append_right (by rw [mv3Fn_87__sz_c16]; omega)]
  simp only [mv3Fn_87__sz_c16, show 40 + i - 40 = i by omega]; rfl

/-! ## Section 2: Generic Slice Embedding (`runsTo_embed_slice` & `runsTo_embed_pure_eval`) -/

private def noCodeSep : Opcode → Bool
  | .opCodeSeparator | .opActiveBytecode => false
  | _ => true

private def isPureNoAltNoCall : Opcode → Bool
  | .opCodeSeparator | .opActiveBytecode | .opInvoke | .opDefine | .opToAltStack | .opFromAltStack => false
  | _ => true

private def shiftCtrlInner (base : Nat) (outer : List ControlEntry) :
    List ControlEntry → List ControlEntry
  | [] => outer
  | .cond b :: tl => .cond b :: shiftCtrlInner base outer tl
  | .loop lp false :: tl => .loop (base + lp) false :: shiftCtrlInner base outer tl
  | .loop lp true :: tl => .loop lp true :: shiftCtrlInner base outer tl
  | .callFrame ro rip rcs :: tl => .callFrame ro rip rcs :: shiftCtrlInner base outer tl

private def ctrlInnerOnly : List ControlEntry → Prop
  | [] => True
  | .cond _ :: tl => ctrlInnerOnly tl
  | .loop _ false :: tl => ctrlInnerOnly tl
  | .loop _ true :: tl => executionIsActive tl = false ∧ ctrlInnerOnly tl
  | .callFrame _ _ _ :: _ => False

private theorem shiftCtrlInner_active (base : Nat) (outer : List ControlEntry)
    (hout : executionIsActive outer = true) :
    ∀ c, ctrlInnerOnly c → executionIsActive (shiftCtrlInner base outer c) = executionIsActive c := by
  intro c; induction c with
  | nil => intro _; exact hout
  | cons e tl ih =>
    cases e with
    | cond b => cases b <;> intro h <;> simp [shiftCtrlInner, executionIsActive, ih h]
    | loop lp sk => cases sk with
      | false => intro h; simp [shiftCtrlInner, executionIsActive, ih h]
      | true => intro h; simp [shiftCtrlInner, executionIsActive, ih h.2]
    | callFrame _ _ _ => intro h; cases h

private theorem executionIsActive_append_frame_eq (top : List ControlEntry)
    (ro1 ro2 : Array Opcode) (rip1 rip2 rcs1 rcs2 : Nat)
    (rest1 rest2 : List ControlEntry) (hrest : executionIsActive rest2 = executionIsActive rest1) :
    executionIsActive (top ++ .callFrame ro2 rip2 rcs2 :: rest2) =
    executionIsActive (top ++ .callFrame ro1 rip1 rcs1 :: rest1) := by
  induction top with
  | nil => simp [executionIsActive, hrest]
  | cons e tl ih =>
    cases e with
    | cond b => cases b <;> simp [executionIsActive, ih]
    | loop lp sk => simp [executionIsActive, ih]
    | callFrame _ _ _ => simp [executionIsActive, ih]

private theorem unwind_inner_inBounds {st : VmState} (hip : st.ip < st.ops.size) :
    ∀ k, unwindFrames st k = st := by
  intro k; cases k with
  | zero => rfl
  | succ k' => unfold unwindFrames; simp [Nat.not_le.mpr hip]

private theorem unwind_inner_end {st : VmState} (hc : ctrlInnerOnly st.controlStack) :
    ∀ k, unwindFrames st k = st := by
  intro k; cases k with
  | zero => rfl
  | succ k' =>
    unfold unwindFrames
    split
    · cases hcs : st.controlStack with
      | nil => rfl
      | cons e tl =>
        rw [hcs] at hc; cases e with
        | cond _ => rfl
        | loop _ _ => rfl
        | callFrame _ _ _ => cases hc
    · rfl

private def isCtrlOp : Opcode → Bool
  | .opIf | .opNotIf | .opElse | .opEndIf | .opBegin | .opUntil => true
  | _ => false

private theorem stepOne_eq_stepActive (st : VmState) (op : Opcode)
    (hact : executionIsActive st.controlStack = true) (hnc : isCtrlOp op = false) :
    stepOne st op = stepActive st op := by
  cases op <;> simp_all [isCtrlOp, stepOne]

private theorem stepOne_inactive_nonCtrl (st : VmState) (op : Opcode)
    (hact : executionIsActive st.controlStack = false) (hnc : isCtrlOp op = false) :
    stepOne st op = { st with ip := st.ip + 1 } := by
  cases op <;> simp_all [isCtrlOp, stepOne]

set_option maxHeartbeats 800000 in
private theorem stepActive_frame_indep (op : Opcode)
    (hno : op ≠ .opCodeSeparator ∧ op ≠ .opActiveBytecode ∧ op ≠ .opInvoke ∧ isCtrlOp op = false)
    (o1 o2 : Array Opcode) (ip1 ip2 cs1 cs2 : Nat) (stk alt : List ByteArray)
    (c1 c2 : List ControlEntry) (fn : List (ByteArray × ByteArray))
    (tx : Tx) (idx : Nat) (cfg : VmConfig) :
    let s1 : VmState := { ops := o1, ip := ip1, codeSep := cs1, stack := stk, altStack := alt,
                          controlStack := c1, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let s2 : VmState := { ops := o2, ip := ip2, codeSep := cs2, stack := stk, altStack := alt,
                          controlStack := c2, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let r1 := stepActive s1 op
    let r2 := stepActive s2 op
    r1.error = none →
      r1.ops = o1 ∧ r1.ip = ip1 + 1 ∧ r1.codeSep = cs1 ∧ r1.controlStack = c1 ∧
      r1.tx = tx ∧ r1.inputIndex = idx ∧ r1.cfg = cfg ∧
      r2 = { r1 with ops := o2, ip := ip2 + 1, codeSep := cs2, controlStack := c2 } := by
  intro s1 s2 r1 r2 hok
  cases op with
  | opCodeSeparator => exact absurd rfl hno.1
  | opActiveBytecode => exact absurd rfl hno.2.1
  | opInvoke => exact absurd rfl hno.2.2.1
  | opIf | opNotIf | opElse | opEndIf | opBegin | opUntil => simp [isCtrlOp] at hno
  | _ =>
    dsimp only [r1, r2, s1, s2, stepActive, fail, pushChecked, unaryNumOp, binaryNumOp, binaryCmpOp] at hok ⊢
    repeat (first
      | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | (cases hok; done)
      | (split <;> simp_all)
      | (split at hok <;> simp_all))

private theorem stepOne_sub_embed (base : Nat) (sub big : Array Opcode) (cs : Nat)
    (outer : List ControlEntry) (hout : executionIsActive outer = true)
    (op : Opcode) (hncs : noCodeSep op = true)
    (ip : Nat) (stk alt : List ByteArray) (c1 : List ControlEntry) (hc1 : ctrlInnerOnly c1)
    (fn : List (ByteArray × ByteArray)) (tx : Tx) (idx : Nat) (cfg : VmConfig) :
    let s1 : VmState := { ops := sub, ip := ip, codeSep := cs, stack := stk, altStack := alt,
                          controlStack := c1, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let s2 : VmState := { ops := big, ip := base + ip, codeSep := cs, stack := stk, altStack := alt,
                          controlStack := shiftCtrlInner base outer c1,
                          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let r1 := stepOne s1 op
    let r2 := stepOne s2 op
    r1.error = none →
      r2.error = none ∧ r1.stack = r2.stack ∧ r1.altStack = r2.altStack ∧ r1.fnTable = r2.fnTable ∧
      r1.tx = tx ∧ r1.inputIndex = idx ∧ r1.cfg = cfg ∧
      r2.tx = tx ∧ r2.inputIndex = idx ∧ r2.cfg = cfg ∧
      ((r1.ops = sub ∧ r2.ops = big ∧ r1.codeSep = cs ∧ r2.codeSep = cs ∧
        r2.ip = base + r1.ip ∧ ctrlInnerOnly r1.controlStack ∧
        r2.controlStack = shiftCtrlInner base outer r1.controlStack) ∨
       (∃ calleeOps,
        r1.ops = calleeOps ∧ r2.ops = calleeOps ∧ r1.ip = 0 ∧ r2.ip = 0 ∧
        r1.codeSep = cs ∧ r2.codeSep = cs ∧
        r1.controlStack = .callFrame sub (ip + 1) cs :: c1 ∧
        r2.controlStack = .callFrame big (base + (ip + 1)) cs :: shiftCtrlInner base outer c1)) := by
  intro s1 s2 r1 r2 hok
  have hact := shiftCtrlInner_active base outer hout c1 hc1
  by_cases ha : executionIsActive c1 = true
  · have ha2 : executionIsActive (shiftCtrlInner base outer c1) = true := by rw [hact, ha]
    by_cases hctrl : isCtrlOp op = true
    · cases op with
      | opIf =>
        dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
        cases stk with | nil => simp [ha, fail] at hok | cons _ _ => simp [ha, ha2, ctrlInnerOnly, shiftCtrlInner, hc1, Nat.add_assoc]
      | opNotIf =>
        dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
        cases stk with | nil => simp [ha, fail] at hok | cons _ _ => simp [ha, ha2, ctrlInnerOnly, shiftCtrlInner, hc1, Nat.add_assoc]
      | opElse =>
        dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
        cases c1 with
        | nil => simp [fail] at hok
        | cons e tl => cases e with
          | cond _ => simp [ctrlInnerOnly, shiftCtrlInner, Nat.add_assoc] at hc1 ⊢; exact hc1
          | loop _ _ => simp [fail] at hok
          | callFrame _ _ _ => cases hc1
      | opEndIf =>
        dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
        cases c1 with
        | nil => simp [fail] at hok
        | cons e tl => cases e with
          | cond _ => simp [ctrlInnerOnly, shiftCtrlInner, Nat.add_assoc] at hc1 ⊢; exact hc1
          | loop _ _ => simp [fail] at hok
          | callFrame _ _ _ => cases hc1
      | opBegin =>
        dsimp only [r1, r2, s1, s2, stepOne]
        simp [ha, ha2, ctrlInnerOnly, shiftCtrlInner, hc1, Nat.add_assoc]
      | opUntil =>
        dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
        cases c1 with
        | nil => simp [fail] at hok
        | cons e tl => cases e with
          | cond _ => simp [fail] at hok
          | callFrame _ _ _ => cases hc1
          | loop lp sk =>
            cases stk with
            | nil => simp [ha, fail] at hok
            | cons cond _ =>
              cases sk with
              | false =>
                simp only [shiftCtrlInner, executionIsActive] at ha ha2
                cases htb : toBool cond <;> (simp [ha, ha2, htb, ctrlInnerOnly, shiftCtrlInner, Nat.add_assoc] at hc1 ⊢; exact hc1)
              | true =>
                simp only [executionIsActive] at ha
                exact absurd ha (by rw [hc1.1]; decide)
      | _ => simp [isCtrlOp] at hctrl
    · have hnc : isCtrlOp op = false := Bool.eq_false_iff.mpr hctrl
      by_cases hinv : op = .opInvoke
      · subst hinv
        dsimp only [r1, r2, s1, s2, stepOne, stepActive] at hok ⊢
        cases stk with
        | nil => simp [ha, fail] at hok
        | cons fid rest =>
          cases hlk : fnLookup fn fid with
          | none => simp [ha, hlk, fail] at hok
          | some body =>
            cases hdec : decodeBytecode body with
            | none => simp [ha, hlk, hdec, fail] at hok
            | some calleeOps => simp [ha, ha2, hlk, hdec, Nat.add_assoc]
      · have hne1 : op ≠ .opCodeSeparator := by intro h; subst h; simp [noCodeSep] at hncs
        have hne2 : op ≠ .opActiveBytecode := by intro h; subst h; simp [noCodeSep] at hncs
        have hstep1 : r1 = stepActive s1 op := stepOne_eq_stepActive s1 op ha hnc
        have hstep2 : r2 = stepActive s2 op := stepOne_eq_stepActive s2 op ha2 hnc
        rw [hstep1] at hok ⊢; rw [hstep2]
        dsimp only [s1, s2] at hok ⊢
        obtain ⟨hops, hip1, hcs1, hc1', htx1, hidx1, hcfg1, hr2⟩ :=
          stepActive_frame_indep op ⟨hne1, hne2, hinv, hnc⟩ sub big ip (base + ip) cs cs stk alt c1 (shiftCtrlInner base outer c1) fn tx idx cfg hok
        rw [hr2]; simp [hok, hops, hip1, hcs1, hc1', htx1, hidx1, hcfg1, hc1, Nat.add_assoc]
  · have ha1 : executionIsActive c1 = false := Bool.eq_false_iff.mpr ha
    have ha2 : executionIsActive (shiftCtrlInner base outer c1) = false := by rw [hact, ha1]
    by_cases hctrl : isCtrlOp op = true
    · cases op with
      | opIf => dsimp only [r1, r2, s1, s2, stepOne]; simp [ha1, ha2, ctrlInnerOnly, shiftCtrlInner, hc1, Nat.add_assoc]
      | opNotIf => dsimp only [r1, r2, s1, s2, stepOne]; simp [ha1, ha2, ctrlInnerOnly, shiftCtrlInner, hc1, Nat.add_assoc]
      | opElse =>
        dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
        cases c1 with
        | nil => simp [fail] at hok
        | cons e tl => cases e with
          | cond _ => simp [ctrlInnerOnly, shiftCtrlInner, Nat.add_assoc] at hc1 ⊢; exact hc1
          | loop _ _ => simp [fail] at hok
          | callFrame _ _ _ => cases hc1
      | opEndIf =>
        dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
        cases c1 with
        | nil => simp [fail] at hok
        | cons e tl => cases e with
          | cond _ => simp [ctrlInnerOnly, shiftCtrlInner, Nat.add_assoc] at hc1 ⊢; exact hc1
          | loop _ _ => simp [fail] at hok
          | callFrame _ _ _ => cases hc1
      | opBegin => dsimp only [r1, r2, s1, s2, stepOne]; simp [ha1, ha2, ctrlInnerOnly, shiftCtrlInner, hc1, Nat.add_assoc]
      | opUntil =>
        dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
        cases c1 with
        | nil => simp [fail] at hok
        | cons e tl => cases e with
          | loop lp sk =>
            cases sk with
            | false => simp [ha1, fail] at hok
            | true =>
              simp only [shiftCtrlInner, executionIsActive] at ha1 ha2
              simp [ha1, ha2, ctrlInnerOnly, shiftCtrlInner, Nat.add_assoc] at hc1 ⊢; exact hc1
          | cond _ => simp [fail] at hok
          | callFrame _ _ _ => cases hc1
      | _ => simp [isCtrlOp] at hctrl
    · have hnc : isCtrlOp op = false := Bool.eq_false_iff.mpr hctrl
      have h1 : r1 = { s1 with ip := ip + 1 } := stepOne_inactive_nonCtrl s1 op ha1 hnc
      have h2 : r2 = { s2 with ip := base + ip + 1 } := stepOne_inactive_nonCtrl s2 op ha2 hnc
      rw [h1, h2]; simp [s1, s2, hc1, Nat.add_assoc]

private theorem stepOne_callee_embed (base : Nat) (sub big : Array Opcode) (cs : Nat)
    (outer : List ControlEntry) (hout : executionIsActive outer = true)
    (op : Opcode) (ops' : Array Opcode) (ip' cs' : Nat)
    (stk alt : List ByteArray) (top : List ControlEntry) (retIp : Nat)
    (cRest : List ControlEntry) (hcRest : ctrlInnerOnly cRest)
    (fn : List (ByteArray × ByteArray)) (tx : Tx) (idx : Nat) (cfg : VmConfig) :
    let s1 : VmState := { ops := ops', ip := ip', codeSep := cs', stack := stk, altStack := alt,
                          controlStack := top ++ .callFrame sub retIp cs :: cRest,
                          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let s2 : VmState := { ops := ops', ip := ip', codeSep := cs', stack := stk, altStack := alt,
                          controlStack := top ++ .callFrame big (base + retIp) cs :: shiftCtrlInner base outer cRest,
                          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let r1 := stepOne s1 op
    let r2 := stepOne s2 op
    r1.error = none →
      r1.tx = tx ∧ r1.inputIndex = idx ∧ r1.cfg = cfg ∧
      ∃ top',
        r1.controlStack = top' ++ .callFrame sub retIp cs :: cRest ∧
        r2 = { r1 with controlStack := top' ++ .callFrame big (base + retIp) cs :: shiftCtrlInner base outer cRest } := by
  intro s1 s2 r1 r2 hok
  have hact := executionIsActive_append_frame_eq top sub big retIp (base + retIp) cs cs cRest
    (shiftCtrlInner base outer cRest) (shiftCtrlInner_active base outer hout cRest hcRest)
  by_cases ha : executionIsActive (top ++ .callFrame sub retIp cs :: cRest) = true
  · have ha2 : executionIsActive (top ++ .callFrame big (base + retIp) cs :: shiftCtrlInner base outer cRest) = true := by rw [hact, ha]
    by_cases hctrl : isCtrlOp op = true
    · cases op with
      | opIf =>
        dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢; simp only [ha, ha2, ↓reduceIte] at hok ⊢
        cases stk with | nil => simp [fail] at hok | cons cond _ => exact ⟨rfl, rfl, rfl, .cond (toBool cond) :: top, rfl, rfl⟩
      | opNotIf =>
        dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢; simp only [ha, ha2, ↓reduceIte] at hok ⊢
        cases stk with | nil => simp [fail] at hok | cons cond _ => exact ⟨rfl, rfl, rfl, .cond (!toBool cond) :: top, rfl, rfl⟩
      | opElse =>
        dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
        cases top with | nil => simp [fail] at hok | cons e tl => cases e with | cond b => exact ⟨rfl, rfl, rfl, .cond (!b) :: tl, rfl, rfl⟩ | _ => simp [fail] at hok
      | opEndIf =>
        dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
        cases top with | nil => simp [fail] at hok | cons e tl => cases e with | cond _ => exact ⟨rfl, rfl, rfl, tl, rfl, rfl⟩ | _ => simp [fail] at hok
      | opBegin =>
        dsimp only [r1, r2, s1, s2, stepOne]; simp only [ha, ha2, ↓reduceIte]; exact ⟨trivial, trivial, trivial, .loop ip' false :: top, rfl, rfl⟩
      | opUntil =>
        dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
        cases top with
        | nil => simp [fail] at hok
        | cons e tl => cases e with
          | loop lp sk =>
            simp only [List.cons_append, executionIsActive] at ha ha2
            cases stk with
            | nil => simp [List.cons_append, ha, fail] at hok
            | cons cond _ =>
              cases htb : toBool cond with
              | true => refine ⟨?_, ?_, ?_, tl, ?_, ?_⟩ <;> simp [List.cons_append, ha, ha2, htb]
              | false => refine ⟨?_, ?_, ?_, .loop lp sk :: tl, ?_, ?_⟩ <;> simp [List.cons_append, ha, ha2, htb]
          | _ => simp [fail] at hok
      | _ => simp [isCtrlOp] at hctrl
    · have hnc : isCtrlOp op = false := Bool.eq_false_iff.mpr hctrl
      by_cases hinv : op = .opInvoke
      · subst hinv
        dsimp only [r1, r2, s1, s2, stepOne, stepActive] at hok ⊢
        simp only [ha, ha2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        cases stk with
        | nil => simp [fail] at hok
        | cons fid _ =>
          cases hlk : fnLookup fn fid with
          | none => simp [hlk, fail] at hok
          | some body => cases hdec : decodeBytecode body with
            | none => simp [hlk, hdec, fail] at hok
            | some calleeOps => simp only [hlk, hdec]; exact ⟨trivial, trivial, trivial, .callFrame ops' (ip' + 1) cs' :: top, rfl, rfl⟩
      · by_cases hcsOp : op = .opCodeSeparator
        · subst hcsOp
          dsimp only [r1, r2, s1, s2, stepOne, stepActive]
          simp only [ha, ha2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, trivial, trivial, top, rfl, rfl⟩
        · by_cases hab : op = .opActiveBytecode
          · subst hab
            dsimp only [r1, r2, s1, s2, stepOne, stepActive, pushChecked, fail] at hok ⊢
            cases hcl : checkItemLen cfg (encodeBytecode (ops'.extract cs' ops'.size)) with
            | some e => simp [ha, hcl] at hok
            | none => refine ⟨?_, ?_, ?_, top, ?_, ?_⟩ <;> simp [ha, ha2, hcl]
          · have hstep1 : r1 = stepActive s1 op := stepOne_eq_stepActive s1 op ha hnc
            have hstep2 : r2 = stepActive s2 op := stepOne_eq_stepActive s2 op ha2 hnc
            rw [hstep1] at hok ⊢; rw [hstep2]
            dsimp only [s1, s2] at hok ⊢
            obtain ⟨hops, hip1, hcs1, hc1', htx1, hidx1, hcfg1, hr2⟩ :=
              stepActive_frame_indep op ⟨hcsOp, hab, hinv, hnc⟩ ops' ops' ip' ip' cs' cs' stk alt
                (top ++ .callFrame sub retIp cs :: cRest)
                (top ++ .callFrame big (base + retIp) cs :: shiftCtrlInner base outer cRest) fn tx idx cfg hok
            refine ⟨htx1, hidx1, hcfg1, top, hc1', ?_⟩
            rw [hr2]; cases hr : stepActive { ops := ops', ip := ip', codeSep := cs', stack := stk, altStack := alt, controlStack := top ++ .callFrame sub retIp cs :: cRest, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } op; simp_all
  · have ha1 : executionIsActive (top ++ .callFrame sub retIp cs :: cRest) = false := Bool.eq_false_iff.mpr ha
    have ha2 : executionIsActive (top ++ .callFrame big (base + retIp) cs :: shiftCtrlInner base outer cRest) = false := by rw [hact, ha1]
    by_cases hctrl : isCtrlOp op = true
    · cases op with
      | opIf => dsimp only [r1, r2, s1, s2, stepOne]; simp only [ha1, ha2, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, trivial, trivial, .cond false :: top, rfl, rfl⟩
      | opNotIf => dsimp only [r1, r2, s1, s2, stepOne]; simp only [ha1, ha2, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, trivial, trivial, .cond false :: top, rfl, rfl⟩
      | opElse =>
        dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
        cases top with | nil => simp [fail] at hok | cons e tl => cases e with | cond b => exact ⟨rfl, rfl, rfl, .cond (!b) :: tl, rfl, rfl⟩ | _ => simp [fail] at hok
      | opEndIf =>
        dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
        cases top with | nil => simp [fail] at hok | cons e tl => cases e with | cond _ => exact ⟨rfl, rfl, rfl, tl, rfl, rfl⟩ | _ => simp [fail] at hok
      | opBegin => dsimp only [r1, r2, s1, s2, stepOne]; simp only [ha1, ha2, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, trivial, trivial, .loop 0 true :: top, rfl, rfl⟩
      | opUntil =>
        dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
        cases top with
        | nil => simp [fail] at hok
        | cons e tl => cases e with
          | loop lp sk =>
            simp only [List.cons_append, executionIsActive] at ha1 ha2
            cases sk with
            | false => simp [List.cons_append, ha1, fail] at hok
            | true => refine ⟨?_, ?_, ?_, tl, ?_, ?_⟩ <;> simp [List.cons_append, ha1, ha2]
          | _ => simp [fail] at hok
      | _ => simp [isCtrlOp] at hctrl
    · have hnc : isCtrlOp op = false := Bool.eq_false_iff.mpr hctrl
      have h1 : r1 = { s1 with ip := ip' + 1 } := stepOne_inactive_nonCtrl s1 op ha1 hnc
      have h2 : r2 = { s2 with ip := ip' + 1 } := stepOne_inactive_nonCtrl s2 op ha2 hnc
      rw [h1, h2]; exact ⟨rfl, rfl, rfl, top, rfl, rfl⟩

private theorem unwind_callee_embed (base : Nat) (sub big : Array Opcode) (cs : Nat)
    (outer : List ControlEntry) (tx : Tx) (idx : Nat) (cfg : VmConfig)
    (fn : List (ByteArray × ByteArray)) :
    ∀ (k : Nat) (ops' : Array Opcode) (ip' cs' : Nat) (stk alt : List ByteArray)
      (top : List ControlEntry) (retIp : Nat) (cRest : List ControlEntry),
      ctrlInnerOnly cRest → base + retIp < big.size →
      let s1 : VmState := { ops := ops', ip := ip', codeSep := cs', stack := stk, altStack := alt,
                            controlStack := top ++ .callFrame sub retIp cs :: cRest,
                            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      let s2 : VmState := { ops := ops', ip := ip', codeSep := cs', stack := stk, altStack := alt,
                            controlStack := top ++ .callFrame big (base + retIp) cs :: shiftCtrlInner base outer cRest,
                            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      let u1 := unwindFrames s1 k
      (k = (top ++ .callFrame sub retIp cs :: cRest).length + 1) →
      (u1.ops = sub ∧ u1.ip = retIp ∧ u1.codeSep = cs ∧ u1.stack = stk ∧ u1.altStack = alt ∧ u1.fnTable = fn ∧
       u1.tx = tx ∧ u1.inputIndex = idx ∧ u1.cfg = cfg ∧ u1.error = none ∧
       u1.controlStack = cRest ∧
       unwindFrames s2 (s2.controlStack.length + 1) =
         { ops := big, ip := base + retIp, codeSep := cs, stack := stk, altStack := alt,
           controlStack := shiftCtrlInner base outer cRest,
           fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) ∨
      (∃ ops'' ip'' cs'' top'',
        u1 = { ops := ops'', ip := ip'', codeSep := cs'', stack := stk, altStack := alt,
               controlStack := top'' ++ .callFrame sub retIp cs :: cRest,
               fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } ∧
        unwindFrames s2 (s2.controlStack.length + 1) =
          { ops := ops'', ip := ip'', codeSep := cs'', stack := stk, altStack := alt,
            controlStack := top'' ++ .callFrame big (base + retIp) cs :: shiftCtrlInner base outer cRest,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) := by
  intro k; induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hk; simp at hk
  | succ k' ih =>
    intro ops' ip' cs' stk alt top retIp cRest hcRest hltBig s1 s2 u1 hk
    by_cases hge : ip' ≥ ops'.size
    · cases top with
      | nil =>
        have hu1 : u1 = unwindFrames
            ({ ops := sub, ip := retIp, codeSep := cs, stack := stk, altStack := alt,
               controlStack := cRest, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } : VmState) k' := by
          dsimp only [u1, s1]; conv => lhs; unfold unwindFrames
          simp [hge]
        have hu2 : unwindFrames s2 (s2.controlStack.length + 1) =
            unwindFrames
              ({ ops := big, ip := base + retIp, codeSep := cs, stack := stk, altStack := alt,
                 controlStack := shiftCtrlInner base outer cRest, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } : VmState)
              ((shiftCtrlInner base outer cRest).length + 1) := by
          dsimp only [s2]; conv => lhs; unfold unwindFrames
          simp [hge]
        left
        rw [hu1, unwind_inner_end hcRest]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        rw [hu2, unwind_inner_inBounds hltBig]
      | cons e tl =>
        cases e with
        | callFrame ro rip rcs =>
          have hu1 : u1 = unwindFrames
              ({ ops := ro, ip := rip, codeSep := rcs, stack := stk, altStack := alt,
                 controlStack := tl ++ .callFrame sub retIp cs :: cRest,
                 fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } : VmState) k' := by
            dsimp only [u1, s1]; conv => lhs; unfold unwindFrames
            simp [hge]
          have hu2 : unwindFrames s2 (s2.controlStack.length + 1) =
              unwindFrames
                ({ ops := ro, ip := rip, codeSep := rcs, stack := stk, altStack := alt,
                   controlStack := tl ++ .callFrame big (base + retIp) cs :: shiftCtrlInner base outer cRest,
                   fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } : VmState)
                ((tl ++ .callFrame big (base + retIp) cs :: shiftCtrlInner base outer cRest).length + 1) := by
            dsimp only [s2]; conv => lhs; unfold unwindFrames
            simp [hge]
          have hsub := ih ro rip rcs stk alt tl retIp cRest hcRest hltBig (by simp at hk ⊢; omega)
          rw [hu1, hu2]; exact hsub
        | cond b =>
          right
          have hu1 : u1 = s1 := by dsimp only [u1, s1]; simp only [List.cons_append]; conv => lhs; unfold unwindFrames; simp [hge]
          have hu2 : unwindFrames s2 (s2.controlStack.length + 1) = s2 := by
            dsimp only [s2]; simp only [List.cons_append]; conv => lhs; unfold unwindFrames; simp [hge]
          exact ⟨ops', ip', cs', .cond b :: tl, hu1, hu2⟩
        | loop lp sk =>
          right
          have hu1 : u1 = s1 := by dsimp only [u1, s1]; simp only [List.cons_append]; conv => lhs; unfold unwindFrames; simp [hge]
          have hu2 : unwindFrames s2 (s2.controlStack.length + 1) = s2 := by
            dsimp only [s2]; simp only [List.cons_append]; conv => lhs; unfold unwindFrames; simp [hge]
          exact ⟨ops', ip', cs', .loop lp sk :: tl, hu1, hu2⟩
    · right
      have hlt : ip' < ops'.size := Nat.lt_of_not_le hge
      have hu1 : u1 = s1 := unwind_inner_inBounds hlt _
      have hu2 : unwindFrames s2 (s2.controlStack.length + 1) = s2 := unwind_inner_inBounds hlt _
      exact ⟨ops', ip', cs', top, hu1, hu2⟩

/-- **Generic Slice Embedding Theorem (`runsTo_embed_slice`):**
    If `sub` is embedded inside `big` starting at `base` with `base + sub.size < big.size` and
    `sub` contains no `OP_CODESEPARATOR`, then any terminating execution `runLoop c s1 = stEnd1`
    starting at `(sub, ip=0, ctrl=[])` and ending at `(sub, ip=sub.size, ctrl=[])` lifts cleanly
    to `∃ c' ≤ c, RunsTo c'` on `(big, ip=base, ctrl=outer)` → `(big, ip=base+sub.size, ctrl=outer)`
    for any active `outer` and `cs`! -/
theorem runsTo_embed_slice (base : Nat) (sub big : Array Opcode)
    (hfit : base + sub.size < big.size)
    (hslice : ∀ i (hi : i < sub.size), big[base + i]'(by omega) = sub[i]'hi)
    (hncs : ∀ i (hi : i < sub.size), noCodeSep (sub[i]'hi) = true)
    (tx : Tx) (idx : Nat) (cfg : VmConfig)
    (cs : Nat) (outer : List ControlEntry) (hout : executionIsActive outer = true)
    (fn fnOut : List (ByteArray × ByteArray)) (sin altIn sout altOut : List ByteArray) (c : Nat)
    (hrun : runLoop c
      { ops := sub, ip := 0, codeSep := cs, stack := sin, altStack := altIn,
        controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } =
      { ops := sub, ip := sub.size, codeSep := cs, stack := sout, altStack := altOut,
        controlStack := [], fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }) :
    ∃ c', c' ≤ c ∧ RunsTo c'
      { ops := big, ip := base, codeSep := cs, stack := sin, altStack := altIn,
        controlStack := outer, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := big, ip := base + sub.size, codeSep := cs, stack := sout, altStack := altOut,
        controlStack := outer, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let stEnd1 : VmState := { ops := sub, ip := sub.size, codeSep := cs, stack := sout, altStack := altOut,
                            controlStack := [], fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  let stEnd2 : VmState := { ops := big, ip := base + sub.size, codeSep := cs, stack := sout, altStack := altOut,
                            controlStack := outer, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hmain : ∀ (n : Nat) (s1 s2 : VmState),
      ((∃ ip stk alt c1 f, ctrlInnerOnly c1 ∧
        s1 = { ops := sub, ip := ip, codeSep := cs, stack := stk, altStack := alt, controlStack := c1,
               fnTable := f, tx := tx, inputIndex := idx, cfg := cfg, error := none } ∧
        s2 = { ops := big, ip := base + ip, codeSep := cs, stack := stk, altStack := alt,
               controlStack := shiftCtrlInner base outer c1,
               fnTable := f, tx := tx, inputIndex := idx, cfg := cfg, error := none }) ∨
       (∃ ops' ip' cs' stk alt top retIp cRest f, ctrlInnerOnly cRest ∧ base + retIp < big.size ∧
        s1 = { ops := ops', ip := ip', codeSep := cs', stack := stk, altStack := alt,
               controlStack := top ++ .callFrame sub retIp cs :: cRest,
               fnTable := f, tx := tx, inputIndex := idx, cfg := cfg, error := none } ∧
        s2 = { ops := ops', ip := ip', codeSep := cs', stack := stk, altStack := alt,
               controlStack := top ++ .callFrame big (base + retIp) cs :: shiftCtrlInner base outer cRest,
               fnTable := f, tx := tx, inputIndex := idx, cfg := cfg, error := none })) →
      runLoop n s1 = stEnd1 →
      ∃ c', c' ≤ n ∧ RunsTo c' s2 stEnd2 := by
    intro n; induction n with
    | zero =>
      intro s1 s2 hrel h0
      rcases hrel with ⟨ip, stk, alt, c1, f, hc1, rfl, rfl⟩ | ⟨ops', ip', cs', stk, alt, top, retIp, cRest, f, hcRest, hltB, rfl, rfl⟩
      · unfold runLoop at h0
        rw [unwind_inner_end hc1] at h0
        by_cases hip : ip < sub.size
        · simp only [hip, ↓reduceDIte, fail] at h0
          exact absurd (congrArg VmState.error h0) (by simp [stEnd1])
        · simp only [hip, ↓reduceDIte] at h0
          cases hce : c1.isEmpty with
          | false =>
            simp only [hce, Bool.false_eq_true, ↓reduceIte, fail] at h0
            exact absurd (congrArg VmState.error h0) (by simp [stEnd1])
          | true =>
            have heqC : c1 = [] := List.isEmpty_iff.mp hce
            subst heqC; simp only [hce, ↓reduceIte] at h0
            have heqIp : ip = sub.size := congrArg VmState.ip h0
            have heqStk : stk = sout := congrArg VmState.stack h0
            have heqAlt : alt = altOut := congrArg VmState.altStack h0
            have heqF : f = fnOut := congrArg VmState.fnTable h0
            subst heqIp; subst heqStk; subst heqAlt; subst heqF
            exact ⟨0, Nat.le_refl 0, by simp only [shiftCtrlInner]; exact runsTo_refl stEnd2⟩
      · unfold runLoop at h0
        have hu := unwind_callee_embed base sub big cs outer tx idx cfg f _ ops' ip' cs' stk alt top retIp cRest hcRest hltB rfl
        rcases hu with ⟨huO, huIp, huCs, huStk, huAlt, huF, huTx, huIdx, huCfg, huErr, huC, hu2⟩ | ⟨ops'', ip'', cs'', top'', hu1, hu2⟩
        · have hu1eq : unwindFrames
              ({ ops := ops', ip := ip', codeSep := cs', stack := stk, altStack := alt,
                 controlStack := top ++ .callFrame sub retIp cs :: cRest,
                 fnTable := f, tx := tx, inputIndex := idx, cfg := cfg, error := none } : VmState)
              ((top ++ .callFrame sub retIp cs :: cRest).length + 1) =
              ({ ops := sub, ip := retIp, codeSep := cs, stack := stk, altStack := alt,
                 controlStack := cRest, fnTable := f, tx := tx, inputIndex := idx, cfg := cfg, error := none } : VmState) := by
            cases hU : unwindFrames _ _; simp_all
          rw [hu1eq] at h0; dsimp only at h0
          by_cases hlt : retIp < sub.size
          · simp only [hlt, ↓reduceDIte, fail] at h0
            exact absurd (congrArg VmState.error h0) (by simp [stEnd1])
          · simp only [hlt, ↓reduceDIte] at h0
            cases hce : cRest.isEmpty with
            | false =>
              simp only [hce, Bool.false_eq_true, ↓reduceIte, fail] at h0
              exact absurd (congrArg VmState.error h0) (by simp [stEnd1])
            | true =>
              have h2C : cRest = [] := List.isEmpty_iff.mp hce
              subst h2C; simp only [hce, ↓reduceIte] at h0
              have h2Ip : retIp = sub.size := congrArg VmState.ip h0
              have h2Stk : stk = sout := congrArg VmState.stack h0
              have h2Alt : alt = altOut := congrArg VmState.altStack h0
              have h2F : f = fnOut := congrArg VmState.fnTable h0
              subst h2Ip; subst h2Stk; subst h2Alt; subst h2F
              refine ⟨0, Nat.le_refl 0, fun extra => ?_⟩
              simp only [Nat.zero_add]
              cases extra with
              | zero =>
                conv => lhs; unfold runLoop; rw [hu2]; simp only [shiftCtrlInner]
                conv => rhs; unfold runLoop; rw [unwind_inner_inBounds hltB]
                rfl
              | succ e' =>
                conv => lhs; unfold runLoop; rw [hu2]; simp only [shiftCtrlInner]
                conv => rhs; unfold runLoop; rw [unwind_inner_inBounds hltB]
                rfl
        · rw [hu1] at h0; dsimp only at h0
          by_cases hlt : ip'' < ops''.size
          · simp only [hlt, ↓reduceDIte, fail] at h0
            exact absurd (congrArg VmState.error h0) (by simp [stEnd1])
          · simp only [hlt, ↓reduceDIte] at h0
            have hne : (top'' ++ .callFrame sub retIp cs :: cRest).isEmpty = false := by cases top'' <;> rfl
            simp only [hne, Bool.false_eq_true, ↓reduceIte, fail] at h0
            exact absurd (congrArg VmState.error h0) (by simp [stEnd1])
    | succ m ih =>
      intro s1 s2 hrel hrun
      have hrunErr : ∀ st (e : VmError), st.error = some e → runLoop m st ≠ stEnd1 := by
        intro st e heq hbad
        have hfl : runLoop m st = st := by cases m <;> (unfold runLoop; rw [heq])
        rw [hfl] at hbad; have := congrArg VmState.error hbad; rw [heq] at this; cases this
      rcases hrel with ⟨ip, stk, alt, c1, f, hc1, rfl, rfl⟩ | ⟨ops', ip', cs', stk, alt, top, retIp, cRest, f, hcRest, hltB, rfl, rfl⟩
      · let s1a : VmState := { ops := sub, ip := ip, codeSep := cs, stack := stk, altStack := alt,
                               controlStack := c1, fnTable := f, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        let s2a : VmState := { ops := big, ip := base + ip, codeSep := cs, stack := stk, altStack := alt,
                               controlStack := shiftCtrlInner base outer c1, fnTable := f, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        change runLoop (m + 1) s1a = stEnd1 at hrun
        change ∃ c', c' ≤ m + 1 ∧ RunsTo c' s2a stEnd2
        unfold runLoop at hrun
        have hu1a : unwindFrames s1a (s1a.controlStack.length + 1) = s1a := unwind_inner_end hc1 _
        rw [hu1a] at hrun; dsimp only [s1a] at hrun
        by_cases hip : ip < sub.size
        · simp only [hip, ↓reduceDIte] at hrun
          have hlt2 : base + ip < big.size := by omega
          have hstep := stepOne_sub_embed base sub big cs outer hout (sub[ip]'hip) (hncs ip hip) ip stk alt c1 hc1 f tx idx cfg
          have hok1 : (stepOne s1a (sub[ip]'hip)).error = none := by
            cases he : (stepOne s1a (sub[ip]'hip)).error with
            | none => rfl
            | some e => exact absurd hrun (hrunErr _ e he)
          obtain ⟨hok2, hstkE, haltE, hfnE, htx1, hidx1, hcfg1, htx2, hidx2, hcfg2, hcase⟩ := hstep hok1
          have hrt1 : RunsTo 1 s2a (stepOne s2a (sub[ip]'hip)) := by
            intro extra
            rw [show 1 + extra = extra + 1 by omega]
            conv => lhs; unfold runLoop
            have hu2a : unwindFrames s2a (s2a.controlStack.length + 1) = s2a := unwind_inner_inBounds hlt2 _
            rw [hu2a]; simp only [s2a, hlt2, ↓reduceDIte, hslice ip hip]
          have hsub : ∃ c', c' ≤ m ∧ RunsTo c' (stepOne s2a (sub[ip]'hip)) stEnd2 := by
            let r1 := stepOne s1a (sub[ip]'hip)
            let r2 := stepOne s2a (sub[ip]'hip)
            rcases hcase with ⟨ho1, ho2, hcs1, hcs2, hip2, hc1', hc2'⟩ | ⟨calleeOps, ho1, ho2, hip1, hip2, hcs1, hcs2, hc1', hc2'⟩
            · refine ih r1 r2 (Or.inl ⟨r1.ip, r1.stack, r1.altStack, r1.controlStack, r1.fnTable, hc1', ?_, ?_⟩) hrun
              · cases hr1 : r1; simp_all [r1, s1a]
              · cases hr2 : r2; simp_all [r1, r2, s1a, s2a]
            · refine ih r1 r2 (Or.inr ⟨calleeOps, 0, cs, r1.stack, r1.altStack, [], ip + 1, c1, r1.fnTable, hc1, by omega, ?_, ?_⟩) hrun
              · cases hr1 : r1; simp_all [r1, s1a]
              · cases hr2 : r2; simp_all [r1, r2, s1a, s2a]
          obtain ⟨c', hc'le, hrt'⟩ := hsub
          exact ⟨1 + c', by omega, runsTo_trans hrt1 hrt'⟩
        · simp only [hip, ↓reduceDIte] at hrun
          cases hce : c1.isEmpty with
          | false =>
            simp only [hce, Bool.false_eq_true, ↓reduceIte, fail] at hrun
            exact absurd (congrArg VmState.error hrun) (by simp [stEnd1])
          | true =>
            have heqC : c1 = [] := List.isEmpty_iff.mp hce
            subst heqC; simp only [hce, ↓reduceIte] at hrun
            have heqIp : ip = sub.size := congrArg VmState.ip hrun
            have heqStk : stk = sout := congrArg VmState.stack hrun
            have heqAlt : alt = altOut := congrArg VmState.altStack hrun
            have heqF : f = fnOut := congrArg VmState.fnTable hrun
            subst heqIp; subst heqStk; subst heqAlt; subst heqF
            exact ⟨0, Nat.zero_le _, by simp only [s2a, shiftCtrlInner]; exact runsTo_refl stEnd2⟩
      · let s1b : VmState := { ops := ops', ip := ip', codeSep := cs', stack := stk, altStack := alt,
                               controlStack := top ++ .callFrame sub retIp cs :: cRest,
                               fnTable := f, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        let s2b : VmState := { ops := ops', ip := ip', codeSep := cs', stack := stk, altStack := alt,
                               controlStack := top ++ .callFrame big (base + retIp) cs :: shiftCtrlInner base outer cRest,
                               fnTable := f, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        change runLoop (m + 1) s1b = stEnd1 at hrun
        change ∃ c', c' ≤ m + 1 ∧ RunsTo c' s2b stEnd2
        unfold runLoop at hrun
        have hu := unwind_callee_embed base sub big cs outer tx idx cfg f _ ops' ip' cs' stk alt top retIp cRest hcRest hltB rfl
        rcases hu with ⟨huO, huIp, huCs, huStk, huAlt, huF, huTx, huIdx, huCfg, huErr, huC, hu2⟩ | ⟨ops'', ip'', cs'', top'', hu1, hu2⟩
        · let s1r : VmState := { ops := sub, ip := retIp, codeSep := cs, stack := stk, altStack := alt,
                                 controlStack := cRest, fnTable := f, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          let s2r : VmState := { ops := big, ip := base + retIp, codeSep := cs, stack := stk, altStack := alt,
                                 controlStack := shiftCtrlInner base outer cRest, fnTable := f, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          have hu1eq : unwindFrames s1b (s1b.controlStack.length + 1) = s1r := by
            cases hU : unwindFrames s1b (s1b.controlStack.length + 1); simp_all [s1b, s1r]
          rw [hu1eq] at hrun; dsimp only [s1r] at hrun
          by_cases hip : retIp < sub.size
          · simp only [hip, ↓reduceDIte] at hrun
            have hstep := stepOne_sub_embed base sub big cs outer hout (sub[retIp]'hip) (hncs retIp hip) retIp stk alt cRest hcRest f tx idx cfg
            have hok1 : (stepOne s1r (sub[retIp]'hip)).error = none := by
              cases he : (stepOne s1r (sub[retIp]'hip)).error with
              | none => rfl
              | some e => exact absurd hrun (hrunErr _ e he)
            obtain ⟨hok2, hstkE, haltE, hfnE, htx1, hidx1, hcfg1, htx2, hidx2, hcfg2, hcase⟩ := hstep hok1
            have hrt1 : RunsTo 1 s2b (stepOne s2r (sub[retIp]'hip)) := by
              intro extra
              rw [show 1 + extra = extra + 1 by omega]
              conv => lhs; unfold runLoop
              rw [hu2]; simp only [s2r, hltB, ↓reduceDIte, hslice retIp hip]
            have hsub : ∃ c', c' ≤ m ∧ RunsTo c' (stepOne s2r (sub[retIp]'hip)) stEnd2 := by
              let r1 := stepOne s1r (sub[retIp]'hip)
              let r2 := stepOne s2r (sub[retIp]'hip)
              rcases hcase with ⟨ho1, ho2, hcs1, hcs2, hip2, hc1', hc2'⟩ | ⟨calleeOps, ho1, ho2, hip1, hip2, hcs1, hcs2, hc1', hc2'⟩
              · refine ih r1 r2 (Or.inl ⟨r1.ip, r1.stack, r1.altStack, r1.controlStack, r1.fnTable, hc1', ?_, ?_⟩) hrun
                · cases hr1 : r1; simp_all [r1, s1r]
                · cases hr2 : r2; simp_all [r1, r2, s1r, s2r]
              · refine ih r1 r2 (Or.inr ⟨calleeOps, 0, cs, r1.stack, r1.altStack, [], retIp + 1, cRest, r1.fnTable, hcRest, by omega, ?_, ?_⟩) hrun
                · cases hr1 : r1; simp_all [r1, s1r]
                · cases hr2 : r2; simp_all [r1, r2, s1r, s2r]
            obtain ⟨c', hc'le, hrt'⟩ := hsub
            exact ⟨1 + c', by omega, runsTo_trans hrt1 hrt'⟩
          · simp only [hip, ↓reduceDIte] at hrun
            cases hce : cRest.isEmpty with
            | false =>
              simp only [hce, Bool.false_eq_true, ↓reduceIte, fail] at hrun
              exact absurd (congrArg VmState.error hrun) (by simp [stEnd1])
            | true =>
              have heqC : cRest = [] := List.isEmpty_iff.mp hce
              subst heqC; simp only [hce, ↓reduceIte] at hrun
              have heqIp : retIp = sub.size := congrArg VmState.ip hrun
              have heqStk : stk = sout := congrArg VmState.stack hrun
              have heqAlt : alt = altOut := congrArg VmState.altStack hrun
              have heqF : f = fnOut := congrArg VmState.fnTable hrun
              subst heqIp; subst heqStk; subst heqAlt; subst heqF
              refine ⟨0, Nat.zero_le _, fun extra => ?_⟩
              simp only [Nat.zero_add]
              cases extra with
              | zero =>
                conv => lhs; unfold runLoop; rw [hu2]; simp only [shiftCtrlInner]
                conv => rhs; unfold runLoop; rw [unwind_inner_inBounds hltB]
                rfl
              | succ e' =>
                conv => lhs; unfold runLoop; rw [hu2]; simp only [shiftCtrlInner]
                conv => rhs; unfold runLoop; rw [unwind_inner_inBounds hltB]
                rfl
        · let s1u : VmState := { ops := ops'', ip := ip'', codeSep := cs'', stack := stk, altStack := alt,
                                 controlStack := top'' ++ .callFrame sub retIp cs :: cRest,
                                 fnTable := f, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          let s2u : VmState := { ops := ops'', ip := ip'', codeSep := cs'', stack := stk, altStack := alt,
                                 controlStack := top'' ++ .callFrame big (base + retIp) cs :: shiftCtrlInner base outer cRest,
                                 fnTable := f, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          rw [hu1] at hrun; dsimp only at hrun
          by_cases hip : ip'' < ops''.size
          · simp only [hip, ↓reduceDIte] at hrun
            have hstep := stepOne_callee_embed base sub big cs outer hout (ops''[ip'']'hip) ops'' ip'' cs'' stk alt top'' retIp cRest hcRest f tx idx cfg
            have hok1 : (stepOne s1u (ops''[ip'']'hip)).error = none := by
              cases he : (stepOne s1u (ops''[ip'']'hip)).error with
              | none => rfl
              | some e => exact absurd hrun (hrunErr _ e he)
            obtain ⟨htx1, hidx1, hcfg1, topNext, htop1, hstep2⟩ := hstep hok1
            have hrt1 : RunsTo 1 s2b (stepOne s2u (ops''[ip'']'hip)) := by
              intro extra
              rw [show 1 + extra = extra + 1 by omega]
              conv => lhs; unfold runLoop
              rw [hu2]; simp only [s2u, hip, ↓reduceDIte]
            have hsub : ∃ c', c' ≤ m ∧ RunsTo c' (stepOne s2u (ops''[ip'']'hip)) stEnd2 := by
              let r1 := stepOne s1u (ops''[ip'']'hip)
              rw [hstep2]
              refine ih r1 _ (Or.inr ⟨r1.ops, r1.ip, r1.codeSep, r1.stack, r1.altStack, topNext, retIp, cRest, r1.fnTable, hcRest, hltB, ?_, ?_⟩) hrun
              · cases hr1 : r1; simp_all [r1, s1u]
              · cases hr1 : r1; simp_all [r1, s1u]
            obtain ⟨c', hc'le, hrt'⟩ := hsub
            exact ⟨1 + c', by omega, runsTo_trans hrt1 hrt'⟩
          · simp only [hip, ↓reduceDIte] at hrun
            have hne : (top'' ++ .callFrame sub retIp cs :: cRest).isEmpty = false := by cases top'' <;> rfl
            simp only [hne, Bool.false_eq_true, ↓reduceIte, fail] at hrun
            exact absurd (congrArg VmState.error hrun) (by simp [stEnd1])
  exact hmain c _ _ (Or.inl ⟨0, sin, altIn, [], fn, trivial, rfl, rfl⟩) hrun

/-! ## Section 3: Pure-Slice `altStack`/`fnTable` Generalization & 3 Embedded Sub-Kernels -/

set_option maxHeartbeats 800000 in
private theorem stepActive_pure_indep (op : Opcode)
    (hp : isPureNoAltNoCall op = true) (hnc : isCtrlOp op = false)
    (ops : Array Opcode) (ip cs1 cs2 : Nat) (stk alt1 alt2 : List ByteArray)
    (ctrl : List ControlEntry) (fn1 fn2 : List (ByteArray × ByteArray))
    (tx : Tx) (idx : Nat) (cfg : VmConfig) :
    let s1 : VmState := { ops := ops, ip := ip, codeSep := cs1, stack := stk, altStack := alt1,
                          controlStack := ctrl, fnTable := fn1, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let s2 : VmState := { ops := ops, ip := ip, codeSep := cs2, stack := stk, altStack := alt2,
                          controlStack := ctrl, fnTable := fn2, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let r1 := stepActive s1 op
    let r2 := stepActive s2 op
    r1.error = none →
      r1.altStack = alt1 ∧ r1.fnTable = fn1 ∧ r1.ops = ops ∧ r1.codeSep = cs1 ∧
      r1.ip = ip + 1 ∧ r1.controlStack = ctrl ∧ r1.tx = tx ∧ r1.inputIndex = idx ∧ r1.cfg = cfg ∧
      r2 = { r1 with codeSep := cs2, altStack := alt2, fnTable := fn2 } := by
  intro s1 s2 r1 r2 hok
  cases op with
  | opCodeSeparator | opActiveBytecode | opInvoke | opDefine | opToAltStack | opFromAltStack =>
    simp [isPureNoAltNoCall] at hp
  | opIf | opNotIf | opElse | opEndIf | opBegin | opUntil =>
    simp [isCtrlOp] at hnc
  | _ =>
    dsimp only [r1, r2, s1, s2, stepActive, fail, pushChecked, unaryNumOp, binaryNumOp, binaryCmpOp] at hok ⊢
    repeat (first
      | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | (cases hok; done)
      | (split <;> simp_all)
      | (split at hok <;> simp_all))

private theorem stepOne_pure_alt_fn (op : Opcode) (hp : isPureNoAltNoCall op = true)
    (ops : Array Opcode) (ip cs1 cs2 : Nat) (stk alt1 alt2 : List ByteArray)
    (ctrl : List ControlEntry) (fn1 fn2 : List (ByteArray × ByteArray))
    (tx : Tx) (idx : Nat) (cfg : VmConfig) :
    let s1 : VmState := { ops := ops, ip := ip, codeSep := cs1, stack := stk, altStack := alt1,
                          controlStack := ctrl, fnTable := fn1, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let s2 : VmState := { ops := ops, ip := ip, codeSep := cs2, stack := stk, altStack := alt2,
                          controlStack := ctrl, fnTable := fn2, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let r1 := stepOne s1 op
    let r2 := stepOne s2 op
    r1.error = none → ctrlInnerOnly ctrl →
      r1.altStack = alt1 ∧ r1.fnTable = fn1 ∧ r1.ops = ops ∧ r1.codeSep = cs1 ∧
      r1.tx = tx ∧ r1.inputIndex = idx ∧ r1.cfg = cfg ∧
      ctrlInnerOnly r1.controlStack ∧
      r2 = { r1 with codeSep := cs2, altStack := alt2, fnTable := fn2 } := by
  intro s1 s2 r1 r2 hok hc
  by_cases ha : executionIsActive ctrl = true
  · by_cases hctrl : isCtrlOp op = true
    · cases op with
      | opIf => dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
                cases stk with | nil => simp [ha, fail] at hok | cons _ _ => simp [ha, ctrlInnerOnly, hc]
      | opNotIf => dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
                   cases stk with | nil => simp [ha, fail] at hok | cons _ _ => simp [ha, ctrlInnerOnly, hc]
      | opElse => dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
                  cases ctrl with | nil => simp [fail] at hok | cons e tl => cases e with | cond _ => simp [ctrlInnerOnly] at hc ⊢; exact hc | _ => simp [fail] at hok
      | opEndIf => dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
                   cases ctrl with | nil => simp [fail] at hok | cons e tl => cases e with | cond _ => simp [ctrlInnerOnly] at hc ⊢; exact hc | _ => simp [fail] at hok
      | opBegin => dsimp only [r1, r2, s1, s2, stepOne]; simp [ha, ctrlInnerOnly, hc]
      | opUntil =>
        dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
        cases ctrl with
        | nil => simp [fail] at hok
        | cons e tl => cases e with
          | loop _ sk =>
            cases sk with
            | false =>
              cases stk with
              | nil => simp [ha, fail] at hok
              | cons cond _ => cases htb : toBool cond <;> (simp [ha, htb, ctrlInnerOnly] at hc ⊢; exact hc)
            | true =>
              simp only [executionIsActive] at ha
              exact absurd ha (by rw [hc.1]; decide)
          | _ => simp [fail] at hok
      | _ => simp [isCtrlOp] at hctrl
    · have hnc : isCtrlOp op = false := Bool.eq_false_iff.mpr hctrl
      have hstep1 : r1 = stepActive s1 op := stepOne_eq_stepActive s1 op ha hnc
      have hstep2 : r2 = stepActive s2 op := stepOne_eq_stepActive s2 op ha hnc
      rw [hstep1] at hok ⊢; rw [hstep2]
      obtain ⟨halt1, hfn1, hops1, hcs1, _, hc1', htx1, hidx1, hcfg1, hr2⟩ :=
        stepActive_pure_indep op hp hnc ops ip cs1 cs2 stk alt1 alt2 ctrl fn1 fn2 tx idx cfg hok
      exact ⟨halt1, hfn1, hops1, hcs1, htx1, hidx1, hcfg1, by rw [hc1']; exact hc, hr2⟩
  · have ha0 : executionIsActive ctrl = false := Bool.eq_false_iff.mpr ha
    by_cases hctrl : isCtrlOp op = true
    · cases op with
      | opIf => dsimp only [r1, r2, s1, s2, stepOne]; simp [ha0, ctrlInnerOnly, hc]
      | opNotIf => dsimp only [r1, r2, s1, s2, stepOne]; simp [ha0, ctrlInnerOnly, hc]
      | opElse => dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
                  cases ctrl with | nil => simp [fail] at hok | cons e tl => cases e with | cond _ => simp [ctrlInnerOnly] at hc ⊢; exact hc | _ => simp [fail] at hok
      | opEndIf => dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
                   cases ctrl with | nil => simp [fail] at hok | cons e tl => cases e with | cond _ => simp [ctrlInnerOnly] at hc ⊢; exact hc | _ => simp [fail] at hok
      | opBegin => dsimp only [r1, r2, s1, s2, stepOne]; simp [ha0, ctrlInnerOnly, hc]
      | opUntil =>
        dsimp only [r1, r2, s1, s2, stepOne] at hok ⊢
        cases ctrl with
        | nil => simp [fail] at hok
        | cons e tl => cases e with
          | loop _ sk =>
            cases sk with
            | false => simp [ha0, fail] at hok
            | true => simp [ha0, ctrlInnerOnly] at hc ⊢; exact hc.2
          | _ => simp [fail] at hok
      | _ => simp [isCtrlOp] at hctrl
    · have hnc : isCtrlOp op = false := Bool.eq_false_iff.mpr hctrl
      have h1 : r1 = { s1 with ip := ip + 1 } := stepOne_inactive_nonCtrl s1 op ha0 hnc
      have h2 : r2 = { s2 with ip := ip + 1 } := stepOne_inactive_nonCtrl s2 op ha0 hnc
      rw [h1, h2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc, rfl⟩

/-- Lifts a pure `evalOps` success (no `OP_INVOKE`, no `altStack`, no `OP_CODESEPARATOR`)
    whose final state satisfies `ip = sub.size ∧ controlStack = []` directly into an embedded
    slice of `big` with arbitrary `alt`, `fn`, `cs`, and active `outer`! -/
theorem runsTo_embed_pure_eval (base : Nat) (sub big : Array Opcode)
    (hfit : base + sub.size < big.size)
    (hslice : ∀ i (hi : i < sub.size), big[base + i]'(by omega) = sub[i]'hi)
    (hpure : ∀ i (hi : i < sub.size), isPureNoAltNoCall (sub[i]'hi) = true)
    (tx : Tx) (idx : Nat) (cfg : VmConfig)
    (cs : Nat) (outer : List ControlEntry) (hout : executionIsActive outer = true)
    (fn : List (ByteArray × ByteArray)) (sin sout alt : List ByteArray) (fuel : Nat)
    (heval : (evalOps sub sin tx idx cfg fuel).error = none ∧
             (evalOps sub sin tx idx cfg fuel).stack = sout ∧
             (evalOps sub sin tx idx cfg fuel).controlStack = [] ∧
             (evalOps sub sin tx idx cfg fuel).ip = sub.size) :
    ∃ c', c' ≤ fuel ∧ RunsTo c'
      { ops := big, ip := base, codeSep := cs, stack := sin, altStack := alt,
        controlStack := outer, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := big, ip := base + sub.size, codeSep := cs, stack := sout, altStack := alt,
        controlStack := outer, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hncs : ∀ i (hi : i < sub.size), noCodeSep (sub[i]'hi) = true := fun i hi => by
    have h := hpure i hi; cases h1 : sub[i]'hi <;> simp [h1, isPureNoAltNoCall, noCodeSep] at h ⊢
  have hgen : ∀ (n : Nat) (ip : Nat) (stk : List ByteArray) (c1 : List ControlEntry),
      ctrlInnerOnly c1 →
      let s1 : VmState := { ops := sub, ip := ip, codeSep := 0, stack := stk, altStack := [],
                            controlStack := c1, fnTable := [], tx := tx, inputIndex := idx, cfg := cfg, error := none }
      let s2 : VmState := { ops := sub, ip := ip, codeSep := cs, stack := stk, altStack := alt,
                            controlStack := c1, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (runLoop n s1).error = none →
      (runLoop n s1).stack = sout →
      (runLoop n s1).controlStack = [] →
      (runLoop n s1).ip = sub.size →
      runLoop n s2 = { ops := sub, ip := sub.size, codeSep := cs, stack := sout, altStack := alt,
                       controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro n; induction n with
    | zero =>
      intro ip stk c1 hc1 s1 s2 hok hstk hctrl hip
      unfold runLoop at hok hstk hctrl hip ⊢
      have hu1 : unwindFrames s1 (s1.controlStack.length + 1) = s1 := unwind_inner_end hc1 _
      have hu2 : unwindFrames s2 (s2.controlStack.length + 1) = s2 := unwind_inner_end hc1 _
      rw [hu1] at hok hstk hctrl hip; rw [hu2]
      dsimp only [s1, s2] at hok hstk hctrl hip ⊢
      by_cases hlt : ip < sub.size
      · simp [hlt, fail] at hok
      · simp only [hlt, ↓reduceDIte] at hok hstk hctrl hip ⊢
        cases hce : c1.isEmpty with
        | false => simp [hce, fail] at hok
        | true =>
          have hcNil : c1 = [] := List.isEmpty_iff.mp hce
          subst hcNil; simp only [hce, ↓reduceIte] at hstk hip ⊢
          subst hstk; subst hip; rfl
    | succ m ih =>
      intro ip stk c1 hc1 s1 s2 hok hstk hctrl hip
      unfold runLoop at hok hstk hctrl hip ⊢
      have hu1 : unwindFrames s1 (s1.controlStack.length + 1) = s1 := unwind_inner_end hc1 _
      have hu2 : unwindFrames s2 (s2.controlStack.length + 1) = s2 := unwind_inner_end hc1 _
      rw [hu1] at hok hstk hctrl hip; rw [hu2]
      dsimp only [s1, s2] at hok hstk hctrl hip ⊢
      by_cases hlt : ip < sub.size
      · simp only [hlt, ↓reduceDIte] at hok hstk hctrl hip ⊢
        have hstepOk : (stepOne s1 (sub[ip]'hlt)).error = none := by
          cases he : (stepOne s1 (sub[ip]'hlt)).error with
          | none => rfl
          | some e =>
            have hfl : runLoop m (stepOne s1 (sub[ip]'hlt)) = stepOne s1 (sub[ip]'hlt) := by
              cases m <;> (unfold runLoop; rw [he])
            change (runLoop m (stepOne s1 (sub[ip]'hlt))).error = none at hok
            rw [hfl, he] at hok; cases hok
        have hsp := stepOne_pure_alt_fn (sub[ip]'hlt) (hpure ip hlt) sub ip 0 cs stk [] alt c1 [] fn tx idx cfg hstepOk hc1
        obtain ⟨halt1, hfn1, hops1, hcs1, htx1, hidx1, hcfg1, hc1', hs2eq⟩ := hsp
        change runLoop m (stepOne s2 (sub[ip]'hlt)) = _
        rw [hs2eq]
        cases hr1 : stepOne s1 (sub[ip]'hlt)
        dsimp only [s1] at hr1 hstepOk
        simp only [hr1] at hstepOk halt1 hfn1 hops1 hcs1 htx1 hidx1 hcfg1 hc1' hok hstk hctrl hip
        subst hstepOk; subst halt1; subst hfn1; subst hops1; subst hcs1; subst htx1; subst hidx1; subst hcfg1
        exact ih _ _ _ hc1' hok hstk hctrl hip
      · simp only [hlt, ↓reduceDIte] at hok hstk hctrl hip ⊢
        cases hce : c1.isEmpty with
        | false => simp [hce, fail] at hok
        | true =>
          have hcNil : c1 = [] := List.isEmpty_iff.mp hce
          subst hcNil; simp only [hce, ↓reduceIte] at hstk hip ⊢
          subst hstk; subst hip; rfl
  have hrun2 := hgen fuel 0 sin [] trivial heval.1 heval.2.1 heval.2.2.1 heval.2.2.2
  exact runsTo_embed_slice base sub big hfit hslice hncs tx idx cfg cs outer hout fn fn sin alt sout alt fuel hrun2

/-! ## Section 4: 3 Embedded Sub-Kernels Inside `mv3FnOps_87` -/

private theorem mv3Fn87_slice_progCtl (i : Nat) (hi : i < mv3ProgCtlCheck_ops.size) :
    mv3FnOps_87[23 + i]'(by rw [mv3FnOps_87_size]; have : mv3ProgCtlCheck_ops.size = 29 := rfl; omega) =
    mv3ProgCtlCheck_ops[i]'hi := by
  have hsz : mv3ProgCtlCheck_ops.size = 29 := rfl
  by_cases h1 : i < 17
  · rw [mv3Fn87_op_c0 (23 + i) (by omega)]
    have : ∀ j (hj : j < 17), mv3Fn_87__c0[23 + j]'(by rw [mv3Fn_87__sz_c0]; omega) = mv3ProgCtlCheck_ops[j]'(by rw [hsz]; omega) := by
      intro j hj
      have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨
                j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    exact this i h1
  · rw [mrh3ArrIdxEq mv3FnOps_87 (show 23 + i = 40 + (i - 17) by omega) (by rw [mv3FnOps_87_size]; omega) (by rw [mv3FnOps_87_size]; omega),
        mv3Fn87_op_c1 (i - 17) (by omega)]
    have : ∀ j (hj : j < 12), mv3Fn_87__c1[j]'(by rw [mv3Fn_87__sz_c1]; omega) = mv3ProgCtlCheck_ops[17 + j]'(by rw [hsz]; omega) := by
      intro j hj
      have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    exact (this (i - 17) (by omega)).trans (mrh3ArrIdxEq mv3ProgCtlCheck_ops (by omega) _ _)

private theorem mv3ProgCtlCheck_pure (i : Nat) (hi : i < mv3ProgCtlCheck_ops.size) :
    isPureNoAltNoCall (mv3ProgCtlCheck_ops[i]'hi) = true := by
  have hall : mv3ProgCtlCheck_ops.all isPureNoAltNoCall = true := array_all_of_list_all (by decide)
  exact Array.all_eq_true.mp hall i hi

private theorem mv3ProgCtlCheck_end_inv (tx : Tx) (idx : Nat) (cfg : VmConfig) :
    ∀ (n ip : Nat) (stk : List ByteArray) (c1 : List ControlEntry),
      ((ip < 4 ∧ c1 = []) ∨ (4 ≤ ip ∧ ip ≤ 9 ∧ c1 = [.loop 3 false]) ∨ (10 ≤ ip ∧ ip ≤ 29 ∧ c1 = [])) →
      let st : VmState := { ops := mv3ProgCtlCheck_ops, ip := ip, codeSep := 0, stack := stk, altStack := [],
                            controlStack := c1, fnTable := [], tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (runLoop n st).error = none →
      (runLoop n st).controlStack = [] ∧ (runLoop n st).ip = 29 := by
  intro n; induction n with
  | zero =>
    intro ip stk c1 hinv st hok
    have hc1 : ctrlInnerOnly c1 := by rcases hinv with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
    unfold runLoop at hok ⊢
    have hu : unwindFrames st (st.controlStack.length + 1) = st := unwind_inner_end hc1 _
    rw [hu] at hok ⊢; dsimp only [st] at hok ⊢
    by_cases hlt : ip < 29
    · simp [show ip < mv3ProgCtlCheck_ops.size from hlt, fail] at hok
    · simp only [show ¬ ip < mv3ProgCtlCheck_ops.size from hlt, ↓reduceDIte]
      rcases hinv with ⟨h1, rfl⟩ | ⟨_, h2, rfl⟩ | ⟨_, h3, rfl⟩
      · omega
      · omega
      · simp [show ip = 29 by omega]
  | succ m ih =>
    intro ip stk c1 hinv st hok
    have hc1 : ctrlInnerOnly c1 := by rcases hinv with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
    unfold runLoop at hok ⊢
    have hu : unwindFrames st (st.controlStack.length + 1) = st := unwind_inner_end hc1 _
    rw [hu] at hok ⊢; dsimp only [st] at hok ⊢
    by_cases hlt : ip < 29
    · have hlt' : ip < mv3ProgCtlCheck_ops.size := hlt
      simp only [hlt', ↓reduceDIte] at hok ⊢
      have hstepOk : (stepOne st (mv3ProgCtlCheck_ops[ip]'hlt')).error = none := by
        cases he : (stepOne st (mv3ProgCtlCheck_ops[ip]'hlt')).error with
        | none => rfl
        | some e =>
          have hfl : runLoop m (stepOne st (mv3ProgCtlCheck_ops[ip]'hlt')) = stepOne st (mv3ProgCtlCheck_ops[ip]'hlt') := by
            cases m <;> (unfold runLoop; rw [he])
          change (runLoop m (stepOne st (mv3ProgCtlCheck_ops[ip]'hlt'))).error = none at hok
          rw [hfl, he] at hok; cases hok
      have hsp := stepOne_pure_alt_fn (mv3ProgCtlCheck_ops[ip]'hlt') (mv3ProgCtlCheck_pure ip hlt')
        mv3ProgCtlCheck_ops ip 0 0 stk [] [] c1 [] [] tx idx cfg hstepOk hc1
      have hnextInv :
          let r := stepOne st (mv3ProgCtlCheck_ops[ip]'hlt')
          ((r.ip < 4 ∧ r.controlStack = []) ∨ (4 ≤ r.ip ∧ r.ip ≤ 9 ∧ r.controlStack = [.loop 3 false]) ∨ (10 ≤ r.ip ∧ r.ip ≤ 29 ∧ r.controlStack = [])) := by
        have hact : executionIsActive c1 = true := by rcases hinv with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
        by_cases h3 : ip = 3
        · subst h3
          rcases hinv with ⟨_, rfl⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
          · dsimp only [st, stepOne]; simp [mv3ProgCtlCheck_ops, hact]
          · omega
          · omega
        · by_cases h9 : ip = 9
          · subst h9
            rcases hinv with ⟨h1, _⟩ | ⟨_, _, rfl⟩ | ⟨h1, _, _⟩
            · omega
            · dsimp only [st, stepOne] at hstepOk ⊢
              simp only [mv3ProgCtlCheck_ops, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstepOk ⊢
              cases stk with
              | nil => simp [fail] at hstepOk
              | cons cond rest => cases htb : toBool cond <;> simp [htb]
            · omega
          · have hnc : isCtrlOp (mv3ProgCtlCheck_ops[ip]'hlt') = false := by
              have hc : ip = 0 ∨ ip = 1 ∨ ip = 2 ∨ ip = 4 ∨ ip = 5 ∨ ip = 6 ∨ ip = 7 ∨ ip = 8 ∨
                        ip = 10 ∨ ip = 11 ∨ ip = 12 ∨ ip = 13 ∨ ip = 14 ∨ ip = 15 ∨ ip = 16 ∨ ip = 17 ∨
                        ip = 18 ∨ ip = 19 ∨ ip = 20 ∨ ip = 21 ∨ ip = 22 ∨ ip = 23 ∨ ip = 24 ∨ ip = 25 ∨
                        ip = 26 ∨ ip = 27 ∨ ip = 28 := by omega
              rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
            have hstepEq : stepOne st (mv3ProgCtlCheck_ops[ip]'hlt') = stepActive st (mv3ProgCtlCheck_ops[ip]'hlt') :=
              stepOne_eq_stepActive st _ hact hnc
            have hstepOk' : (stepActive st (mv3ProgCtlCheck_ops[ip]'hlt')).error = none := by rw [← hstepEq]; exact hstepOk
            have hpi := stepActive_pure_indep (mv3ProgCtlCheck_ops[ip]'hlt') (mv3ProgCtlCheck_pure ip hlt') hnc
              mv3ProgCtlCheck_ops ip 0 0 stk [] [] c1 [] [] tx idx cfg hstepOk'
            dsimp only; rw [hstepEq, hpi.2.2.2.2.1, hpi.2.2.2.2.2.1]
            rcases hinv with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
            · left; exact ⟨by omega, rfl⟩
            · right; left; exact ⟨by omega, by omega, rfl⟩
            · right; right; exact ⟨by omega, by omega, rfl⟩
      cases hr : stepOne st (mv3ProgCtlCheck_ops[ip]'hlt')
      dsimp only [st] at hr hstepOk hnextInv
      simp only [hr] at hstepOk hsp hnextInv hok
      obtain ⟨halt1, hfn1, hops1, hcs1, htx1, hidx1, hcfg1, _, _⟩ := hsp
      subst hstepOk; subst halt1; subst hfn1; subst hops1; subst hcs1; subst htx1; subst hidx1; subst hcfg1
      exact ih _ _ _ hnextInv hok
    · simp only [show ¬ ip < mv3ProgCtlCheck_ops.size from hlt, ↓reduceDIte]
      rcases hinv with ⟨h1, rfl⟩ | ⟨_, h2, rfl⟩ | ⟨_, h3, rfl⟩
      · omega
      · omega
      · simp [show ip = 29 by omega]

/-- Embedded 512-bit SWAR `progCtlCheck` (`ip = 23 → 52`) inside `mv3FnOps_87`! -/
theorem mv3Fn87_progCtlCheck_runsTo (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (ctl : ByteArray) (rest alt : List ByteArray)
    (hctlSz : ctl.size = 64) (hvalid : mv3ProgCtlValid ctl) :
    ∃ c, c ≤ 53 ∧ RunsTo c
      { ops := mv3FnOps_87, ip := 23, codeSep := cs, stack := ctl :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 52, codeSep := cs, stack := rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hev := (cert_mv3_progCtlCheck_iff tx idx cfg hcfg ctl hctlSz rest 53 (Nat.le_refl 53)).mpr hvalid
  have hend := mv3ProgCtlCheck_end_inv tx idx cfg 53 0 (ctl :: rest) [] (Or.inl ⟨by decide, rfl⟩) hev.1
  have hlift := runsTo_embed_pure_eval 23 mv3ProgCtlCheck_ops mv3FnOps_87
    (by rw [mv3FnOps_87_size]; decide) mv3Fn87_slice_progCtl mv3ProgCtlCheck_pure
    tx idx cfg cs ctrl hact fn (ctl :: rest) rest alt 53 ⟨hev.1, hev.2, hend.1, hend.2⟩
  simpa only [show 23 + mv3ProgCtlCheck_ops.size = 52 by rfl] using hlift

private theorem mv3Fn87_slice_ctx (i : Nat) (hi : i < roleHead_ctx_ops.size) :
    mv3FnOps_87[65 + i]'(by rw [mv3FnOps_87_size]; have : roleHead_ctx_ops.size = 53 := rfl; omega) =
    roleHead_ctx_ops[i]'hi := by
  have hsz : roleHead_ctx_ops.size = 53 := rfl
  by_cases h1 : i < 15
  · rw [mrh3ArrIdxEq mv3FnOps_87 (show 65 + i = 40 + (25 + i) by omega) (by rw [mv3FnOps_87_size]; omega) (by rw [mv3FnOps_87_size]; omega),
        mv3Fn87_op_c1 (25 + i) (by omega)]
    have : ∀ j (hj : j < 15), mv3Fn_87__c1[25 + j]'(by rw [mv3Fn_87__sz_c1]; omega) = roleHead_ctx_ops[j]'(by rw [hsz]; omega) := by
      intro j hj
      have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
                j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    exact this i h1
  · rw [mrh3ArrIdxEq mv3FnOps_87 (show 65 + i = 80 + (i - 15) by omega) (by rw [mv3FnOps_87_size]; omega) (by rw [mv3FnOps_87_size]; omega),
        mv3Fn87_op_c2 (i - 15) (by omega)]
    have : ∀ j (hj : j < 38), mv3Fn_87__c2[j]'(by rw [mv3Fn_87__sz_c2]; omega) = roleHead_ctx_ops[15 + j]'(by rw [hsz]; omega) := by
      intro j hj
      have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
                j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨
                j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨
                j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    exact (this (i - 15) (by omega)).trans (mrh3ArrIdxEq roleHead_ctx_ops (by omega) _ _)

/-- Embedded 53-op `CTX` output-introspection loop (`ip = 65 → 118`) inside `mv3FnOps_87`! -/
theorem mv3Fn87_ctxLoop_runsTo (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (rest alt : List ByteArray)
    (hNpos : 1 ≤ tx.outputs.size) (hNlt : tx.outputs.size < 100000)
    (hOutOk : ∀ k : Nat, (hk : k < tx.outputs.size) → OkCtxOutput (tx.outputs[k]'hk))
    (hSerLe : (serializeOutputsVm tx.outputs).size ≤ 10000) :
    ∃ c, c ≤ 10 + 43 * tx.outputs.size ∧ RunsTo c
      { ops := mv3FnOps_87, ip := 65, codeSep := cs, stack := rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 118, codeSep := cs,
        stack := Sha256.sha256 (serializeOutputsVm tx.outputs) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hctx := cert_roleHead_CTX_loop tx idx cfg fn rest alt
    (10 + 43 * tx.outputs.size) (Sha256.sha256 (serializeOutputsVm tx.outputs) :: rest) alt fn
    ⟨hcfg, rfl, rfl, hNpos, hNlt, hOutOk, hSerLe, rfl, rfl⟩ cs [] rfl 0
  simp only [Nat.add_zero] at hctx
  have hncs : ∀ i (hi : i < roleHead_ctx_ops.size), noCodeSep (roleHead_ctx_ops[i]'hi) = true := fun i hi =>
    Array.all_eq_true.mp (array_all_of_list_all (by decide) : roleHead_ctx_ops.all noCodeSep = true) i hi
  let stEnd : VmState := {
    ops := roleHead_ctx_ops, ip := roleHead_ctx_ops.size, codeSep := cs,
    stack := Sha256.sha256 (serializeOutputsVm tx.outputs) :: rest, altStack := alt,
    controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 : runLoop 0 stEnd = stEnd := by unfold runLoop unwindFrames; simp [stEnd]
  change runLoop _ _ = runLoop 0 stEnd at hctx
  rw [h0] at hctx
  have hlift := runsTo_embed_slice 65 roleHead_ctx_ops mv3FnOps_87
    (by rw [mv3FnOps_87_size]; decide) mv3Fn87_slice_ctx hncs tx idx cfg cs ctrl hact fn fn rest alt _ alt _ hctx
  simpa only [show 65 + roleHead_ctx_ops.size = 118 by rfl] using hlift

private theorem mv3Fn87_slice_digitLoop (i : Nat) (hi : i < mv3DigitLoop_ops.size) :
    mv3FnOps_87[280 + i]'(by rw [mv3FnOps_87_size]; have : mv3DigitLoop_ops.size = 47 := rfl; omega) =
    mv3DigitLoop_ops[i]'hi := by
  have hsz : mv3DigitLoop_ops.size = 47 := rfl
  by_cases h1 : i < 40
  · rw [mv3Fn87_op_c7 i h1]
    have : ∀ j (hj : j < 40), mv3Fn_87__c7[j]'(by rw [mv3Fn_87__sz_c7]; omega) = mv3DigitLoop_ops[j]'(by rw [hsz]; omega) := by
      intro j hj
      have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
                j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨
                j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨
                j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    exact this i h1
  · rw [mrh3ArrIdxEq mv3FnOps_87 (show 280 + i = 320 + (i - 40) by omega) (by rw [mv3FnOps_87_size]; omega) (by rw [mv3FnOps_87_size]; omega),
        mv3Fn87_op_c8 (i - 40) (by omega)]
    have : ∀ j (hj : j < 7), mv3Fn_87__c8[j]'(by rw [mv3Fn_87__sz_c8]; omega) = mv3DigitLoop_ops[40 + j]'(by rw [hsz]; omega) := by
      intro j hj
      have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    exact (this (i - 40) (by omega)).trans (mrh3ArrIdxEq mv3DigitLoop_ops (by omega) _ _)

/-- Embedded 47-op 22-digit Horner check loop (`ip = 280 → 327`) inside `mv3FnOps_87`! -/
theorem mv3Fn87_digitLoop_runsTo (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasMiniVmV3Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alpha airV : EF3) (dig : ByteArray) (rest alt : List ByteArray)
    (halpha : alpha.canonical) (hairV : airV.canonical) (hdigSz : dig.size = 528)
    (hdigC : ∀ i < 22, (decodeEF3_24 (dig.extract (24 * i) (24 * (i + 1)))).canonical) :
    let digL := decodeEF3List dig 22
    let res := (digL.map digitChkEF3).foldl (fun a c => EF3.add (EF3.mul a alpha) c) airV
    ∃ c, c ≤ 4704 ∧ RunsTo c
      { ops := mv3FnOps_87, ip := 280, codeSep := cs,
        stack := encodeEF3_24 airV :: dig ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 327, codeSep := cs,
        stack := encodeScriptNum (pack17 res) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: rest,
        altStack := (digL.reverse.map (fun x => encodeScriptNum (pack17 x))) ++ alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let digL := decodeEF3List dig 22
  let res := (digL.map digitChkEF3).foldl (fun a c => EF3.add (EF3.mul a alpha) c) airV
  have hdl := cert_mv3_digitLoop tx idx cfg fn _ alt 4704 _ _ fn
    ⟨hcfg, htbl, rfl, rfl, alpha, airV, dig, rest, halpha, hairV, hdigSz, hdigC, rfl, rfl, rfl⟩ cs [] rfl 0
  simp only [Nat.add_zero] at hdl
  have hncs : ∀ i (hi : i < mv3DigitLoop_ops.size), noCodeSep (mv3DigitLoop_ops[i]'hi) = true := fun i hi =>
    Array.all_eq_true.mp (array_all_of_list_all (by decide) : mv3DigitLoop_ops.all noCodeSep = true) i hi
  let stEnd : VmState := {
    ops := mv3DigitLoop_ops, ip := mv3DigitLoop_ops.size, codeSep := cs,
    stack := encodeScriptNum (pack17 res) :: encodeScriptNum (colsk alpha).2.2 ::
             encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
    altStack := (digL.reverse.map (fun x => encodeScriptNum (pack17 x))) ++ alt,
    controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 : runLoop 0 stEnd = stEnd := by unfold runLoop unwindFrames; simp [stEnd]
  change runLoop _ _ = runLoop 0 stEnd at hdl
  rw [h0] at hdl
  have hlift := runsTo_embed_slice 280 mv3DigitLoop_ops mv3FnOps_87
    (by rw [mv3FnOps_87_size]; decide) mv3Fn87_slice_digitLoop hncs tx idx cfg cs ctrl hact fn fn _ alt _ _ _ hdl
  simpa only [show 280 + mv3DigitLoop_ops.size = 327 by rfl] using hlift

/-! ## Section 5: Shared Constants & Lookup Helpers for `ROLE_HEAD` -/

theorem mrh3_enc_1 : encodeScriptNum (Int.ofNat 1) = ByteArray.mk #[0x01] := mv3_enc_small 1 (by decide) (by decide)
theorem mrh3_enc_2 : encodeScriptNum (Int.ofNat 2) = ByteArray.mk #[0x02] := mv3_enc_small 2 (by decide) (by decide)
theorem mrh3_enc_3 : encodeScriptNum (Int.ofNat 3) = ByteArray.mk #[0x03] := mv3_enc_small 3 (by decide) (by decide)
theorem mrh3_enc_4 : encodeScriptNum (Int.ofNat 4) = ByteArray.mk #[0x04] := mv3_enc_small 4 (by decide) (by decide)
theorem mrh3_enc_5 : encodeScriptNum (Int.ofNat 5) = ByteArray.mk #[0x05] := mv3_enc_small 5 (by decide) (by decide)
theorem mrh3_enc_7 : encodeScriptNum (Int.ofNat 7) = ByteArray.mk #[0x07] := mv3_enc_small 7 (by decide) (by decide)
theorem mrh3_enc_8 : encodeScriptNum (Int.ofNat 8) = ByteArray.mk #[0x08] := mv3_enc_small 8 (by decide) (by decide)
theorem mrh3_enc_9 : encodeScriptNum (Int.ofNat 9) = ByteArray.mk #[0x09] := mv3_enc_small 9 (by decide) (by decide)
theorem mrh3_enc_10 : encodeScriptNum (Int.ofNat 10) = ByteArray.mk #[0x0a] := mv3_enc_small 10 (by decide) (by decide)
theorem mrh3_enc_14 : encodeScriptNum (Int.ofNat 14) = ByteArray.mk #[0x0e] := mv3_enc_small 14 (by decide) (by decide)
theorem mrh3_enc_16 : encodeScriptNum (Int.ofNat 16) = ByteArray.mk #[0x10] := mv3_enc_small 16 (by decide) (by decide)
theorem mrh3_enc_17 : encodeScriptNum (Int.ofNat 17) = ByteArray.mk #[0x11] :=
  encodeScriptNum_of_pos_bytes 17 [0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem mrh3_enc_24 : encodeScriptNum (Int.ofNat 24) = ByteArray.mk #[0x18] :=
  encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem mrh3_enc_32 : encodeScriptNum (Int.ofNat 32) = ByteArray.mk #[0x20] :=
  encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem mrh3_enc_48 : encodeScriptNum (Int.ofNat 48) = ByteArray.mk #[0x30] :=
  encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem mrh3_enc_54 : encodeScriptNum (Int.ofNat 54) = ByteArray.mk #[0x36] :=
  encodeScriptNum_of_pos_bytes 54 [0x36] _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem mrh3_enc_64 : encodeScriptNum (Int.ofNat 64) = ByteArray.mk #[0x40] :=
  encodeScriptNum_of_pos_bytes 64 [0x40] _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem mrh3_enc_96 : encodeScriptNum (Int.ofNat 96) = ByteArray.mk #[0x60] :=
  encodeScriptNum_of_pos_bytes 96 [0x60] _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem mrh3_enc_144 : encodeScriptNum (Int.ofNat 144) = ByteArray.mk #[0x90, 0x00] :=
  encodeScriptNum_of_pos_bytes 144 [0x90] _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem mrh3_enc_264 : encodeScriptNum (Int.ofNat 264) = ByteArray.mk #[0x08, 0x01] :=
  encodeScriptNum_of_pos_bytes 264 [0x08, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem mrh3_enc_288 : encodeScriptNum (Int.ofNat 288) = ByteArray.mk #[0x20, 0x01] :=
  encodeScriptNum_of_pos_bytes 288 [0x20, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem mrh3_enc_320 : encodeScriptNum (Int.ofNat 320) = ByteArray.mk #[0x40, 0x01] :=
  encodeScriptNum_of_pos_bytes 320 [0x40, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem mrh3_enc_768 : encodeScriptNum (Int.ofNat 768) = ByteArray.mk #[0x00, 0x03] :=
  encodeScriptNum_of_pos_bytes 768 [0x00, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem mrh3_enc_776 : encodeScriptNum (Int.ofNat 776) = ByteArray.mk #[0x08, 0x03] :=
  encodeScriptNum_of_pos_bytes 776 [0x08, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem mrh3_enc_1584 : encodeScriptNum (Int.ofNat 1584) = ByteArray.mk #[0x30, 0x06] :=
  encodeScriptNum_of_pos_bytes 1584 [0x30, 0x06] _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem mrh3_enc_3072 : encodeScriptNum (Int.ofNat 3072) = ByteArray.mk #[0x00, 0x0c] :=
  encodeScriptNum_of_pos_bytes 3072 [0x00, 0x0c] _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem mrh3_enc_7144 : encodeScriptNum (Int.ofNat 7144) = ByteArray.mk #[0xe8, 0x1b] :=
  encodeScriptNum_of_pos_bytes 7144 [0xe8, 0x1b] _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem mrh3_enc_524288 : encodeScriptNum (Int.ofNat 524288) = ByteArray.mk #[0x00, 0x00, 0x08] :=
  encodeScriptNum_of_pos_bytes 524288 [0x00, 0x00, 0x08] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem mrh3_lk_small {fn : List (ByteArray × ByteArray)} (htbl : HasMiniVmV3Table fn)
    (n : Nat) (b : UInt8) (body : ByteArray)
    (he : encodeScriptNum (Int.ofNat n) = ByteArray.mk #[b])
    (hlk : fnLookup miniVmV3_fnTable (ByteArray.mk #[b]) = some body) :
    fnLookup fn (encodeScriptNum (Int.ofNat n)) = some body := by
  rw [he]; exact mv3FnLookup_of_hasTable htbl hlk

end CashVM.MiniVmV3Cert


