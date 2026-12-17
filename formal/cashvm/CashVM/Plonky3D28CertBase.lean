import CashVM.Hoare
import CashVM.HoareStep
import CashVM.WhirLayer2
import CashVM.WhirD13Bytes
import CashVM.WhirD13Spec
import CashVM.WhirD13CertBase
import CashVM.Plonky3D28Bytes
import CashVM.Plonky3D28ShaBlob1
import CashVM.Plonky3D28ShaPref
import CashVM.Plonky3D28Spec

/-!
# CashVM.Plonky3D28CertBase

Direct zero-`sorry` Lean 4 bytecode certification (Part 1) on the **EXACT shipped bytes** of
`d28-p2-1tx-cap5/code/R.hex` (`50 B`, code-blob SHA-256 authentication & invocation) and
`d28-p2-1tx-cap5/code/blob1.hex` (`8,122 B`, `102` `OP_DEFINE`s + 8-input covenant pinning loop
+ 8-input role dispatch `1000 + INPUTINDEX`) — **ZERO `sorry`**, **ZERO custom axioms**,
**ZERO `native_decide`**.

Certifies:
- 100% of `code/R.hex` (`50 / 50 B`, 16 opcodes): unconditional `SHA256(u1[0..8125)) = prefHash`
  extraction (`plonky3D28_R_auth_code`) and forward 16-step execution (`plonky3D28_R_run_to_blob1`)
- 100% of `code/blob1.hex` table install (`102` `OP_DEFINE`s, 306 steps)
- 100% of `code/blob1.hex` 8-input covenant pinning loop (`plonky3D28_R_e2e_pinning`)
- 100% of `code/blob1.hex` 8-input role dispatch (`plonky3D28_blob1_dispatch`, `plonky3D28_R_e2e_dispatch`)
- Shared `step1_*` / `rt_*` combinators (`reverseBytes`, `boolOr`, `txInputCount`, `utxoBytecode`, `tuck`)
-/

namespace CashVM.Plonky3D28Cert

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.Groth16Calibration
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.Plonky3D28Bytes
open CashVM.Plonky3D28Spec

/-! ## Section 0: 102-Entry Table Predicate & Missing `step1_*` / `rt_*` Combinators -/

/-- Exact 102-element `(id, body)` definition order of `plonky3D28_blob1_ops[0..306)`. -/
def plonky3D28_defPairs : List (ByteArray × ByteArray) := plonky3D28_fnTable.reverse

/-- A function table `tbl` contains the complete 102-function `plonky3D28_blob1` dictionary. -/
def HasPlonky3D28Table (tbl : List (ByteArray × ByteArray)) : Prop :=
  ∃ tail, tbl = plonky3D28_fnTable ++ tail

theorem hasPlonky3D28Table_self : HasPlonky3D28Table plonky3D28_fnTable :=
  ⟨[], (List.append_nil _).symm⟩

theorem hasPlonky3D28Table_after_R :
    HasPlonky3D28Table (plonky3D28_fnTable ++ [(ByteArray.mk #[0x81], plonky3D28_blob1)]) :=
  ⟨[(ByteArray.mk #[0x81], plonky3D28_blob1)], rfl⟩

theorem p3FnLookup_of_hasTable {tbl : List (ByteArray × ByteArray)} (htbl : HasPlonky3D28Table tbl)
    {k v : ByteArray} (h : fnLookup plonky3D28_fnTable k = some v) :
    fnLookup tbl k = some v := by
  obtain ⟨tail, rfl⟩ := htbl
  exact fnLookup_append_some h

theorem step1_reverseBytes (st : VmState) (a : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opReverseBytes)
    (hs : st.stack = a :: r) :
    RunsTo 1 st { st with stack := reverseBytes a :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opReverseBytes he hip hop
  unfold stepOne stepActive
  simp [hact, hs]

theorem step1_boolOr (st : VmState) (a b : Int) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opBoolOr)
    (ha : FitsNum a) (hb : FitsNum b)
    (hs : st.stack = encodeScriptNum b :: encodeScriptNum a :: r) :
    RunsTo 1 st { st with stack := encodeBool (a != 0 || b != 0) :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opBoolOr he hip hop
  unfold stepOne stepActive binaryCmpOp
  simp [hact, hs, decodeNum_okCfg_encode hcfg ha, decodeNum_okCfg_encode hcfg hb]

theorem step1_txInputCount (st : VmState)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opTxInputCount) :
    RunsTo 1 st { st with stack := encodeScriptNum (Int.ofNat st.tx.inputs.size) :: st.stack, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opTxInputCount he hip hop
  unfold stepOne stepActive
  simp [hact]

theorem step1_utxoBytecode (st : VmState) (k : Nat) (u : TxOutput) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opUtxoBytecode)
    (hk : FitsNum (Int.ofNat k)) (hu : st.tx.sourceOutputs[k]? = some u)
    (hsz : u.lockingBytecode.size ≤ 10000)
    (hs : st.stack = encodeScriptNum (Int.ofNat k) :: r) :
    RunsTo 1 st { st with stack := u.lockingBytecode :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opUtxoBytecode he hip hop
  unfold stepOne stepActive
  have hnotNeg : ¬ (Int.ofNat k < 0) := Int.not_lt.mpr (Int.ofNat_nonneg _)
  have htoNat : (Int.ofNat k).toNat = k := rfl
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs,
             decodeNum_okCfg_encode hcfg hk, hnotNeg, htoNat, hu]
  exact pushChecked_okCfg hcfg hsz r

theorem rt_tuck {ops ip cs b a r alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opTuck)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := b :: a :: b :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := b :: a :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_tuck _ b a r rfl hact hip hop rfl) hnext

theorem rt_reverseBytes {ops ip cs a r alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opReverseBytes)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := reverseBytes a :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := a :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_reverseBytes _ a r rfl hact hip hop rfl) hnext

theorem rt_boolOr {ops ip cs a b r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opBoolOr)
    (ha : FitsNum a) (hb : FitsNum b)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := encodeBool (a != 0 || b != 0) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum b :: encodeScriptNum a :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_boolOr _ a b r rfl hcfg hact hip hop ha hb rfl) hnext

theorem rt_txInputCount {ops ip cs sk alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opTxInputCount)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := sk, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_txInputCount _ rfl hact hip hop) hnext

theorem rt_utxoBytecode {ops ip cs k u r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opUtxoBytecode)
    (hk : FitsNum (Int.ofNat k)) (hu : tx.sourceOutputs[k]? = some u)
    (hsz : u.lockingBytecode.size ≤ 10000)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := u.lockingBytecode :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum (Int.ofNat k) :: r,
                     altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (step1_utxoBytecode _ k u r rfl hcfg hact hip hop hk hu hsz rfl) hnext

/-! ## Section 1: 8-Input Expected Role Dispatch & Cross-Input Binding Predicate -/

/-- Exact 8-input role body dispatched by `plonky3D28_blob1` (`OP_INPUTINDEX + 1000`):
    - Input `0` → `id = 1000` (`0xe803`, `p3FnBody_1`, `ROLE_HEAD`)
    - Input `1` → `id = 1001` (`0xe903`, `p3FnBody_0`, `ROLE_CODE`)
    - Input `2` → `id = 1002` (`0xea03`, `p3FnBody_91`, `ROLE_QRY_0`: queries `[0, 3)`)
    - Input `3` → `id = 1003` (`0xeb03`, `p3FnBody_92`, `ROLE_QRY_1`: queries `[3, 6)`)
    - Input `4` → `id = 1004` (`0xec03`, `p3FnBody_93`, `ROLE_QRY_2`: queries `[6, 9)`)
    - Input `5` → `id = 1005` (`0xed03`, `p3FnBody_94`, `ROLE_QRY_3`: queries `[9, 12)`)
    - Input `6` → `id = 1006` (`0xee03`, `p3FnBody_95`, `ROLE_QRY_4`: queries `[12, 15)`)
    - Input `7` → `id = 1007` (`0xef03`, `p3FnBody_90`, `ROLE_QRY_5`: queries `[15, 17)`) -/
def p3ExpectedRoleBody (inputIdx : Nat) : ByteArray :=
  match inputIdx with
  | 0 => p3FnBody_1
  | 1 => p3FnBody_0
  | 2 => p3FnBody_91
  | 3 => p3FnBody_92
  | 4 => p3FnBody_93
  | 5 => p3FnBody_94
  | 6 => p3FnBody_95
  | _ => p3FnBody_90

/-- 8-input cross-input covenant pinning & SHA-256 code-blob authentication property
    enforced by shipped `d28-p2-1tx-cap5/code/R.hex` + `code/blob1.hex`. -/
def Plonky3D28CrossInputBinding (tx : Tx) (lockR prefHash codeHash : ByteArray) : Prop :=
  tx.inputs.size = 8 ∧
  tx.sourceOutputs.size = 8 ∧
  (∀ k : Nat, (hk : k < tx.sourceOutputs.size) → (tx.sourceOutputs[k]'hk).lockingBytecode = lockR) ∧
  ∃ (inp1 : TxInput) (codeBlob : ByteArray),
    tx.inputs[1]? = some inp1 ∧
    inp1.unlockingBytecode.size ≥ 8125 ∧
    inp1.unlockingBytecode.extract 0 3 = ByteArray.mk #[0x4d, 0xba, 0x1f] ∧
    inp1.unlockingBytecode.extract 3 8125 = codeBlob ∧
    codeBlob.size = 8122 ∧
    Sha256.sha256 (ByteArray.mk #[0x4d, 0xba, 0x1f] ++ codeBlob) = prefHash ∧
    Sha256.sha256 codeBlob = codeHash

/-! ## Section 2: 100% Certified Shipped `d28-p2-1tx-cap5/code/R.hex` (50/50 B, 16 ops) -/

private theorem p3_enc_8125 : ByteArray.mk #[0xbd, 0x1f] = encodeScriptNum (Int.ofNat 8125) :=
  (encodeScriptNum_of_pos_bytes 8125 [0xbd, 0x1f] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem p3_enc_1000 : ByteArray.mk #[0xe8, 0x03] = encodeScriptNum (Int.ofNat 1000) :=
  (encodeScriptNum_of_pos_bytes 1000 [0xe8, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem p3_ba_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  change (a ++ b).data.size = a.data.size + b.data.size
  rw [ba_data_append, Array.size_append]

private theorem p3_ba_extract_append_left (a b : ByteArray) {k : Nat} (hk : a.size = k) :
    (a ++ b).extract 0 k = a := by
  apply ba_ext
  rw [ba_data_extract _ 0 k (by omega)]
  apply Array.toList_inj.mp
  rw [ba_data_append, Array.toList_extract, Array.toList_append, List.extract_eq_drop_take,
      List.drop_zero, Nat.sub_zero, ← hk, List.take_left' (by simp [ByteArray.size])]

private theorem p3_ba_extract_append_right (a b : ByteArray) {k : Nat} (hk : a.size = k) :
    (a ++ b).extract k (a ++ b).size = b := by
  apply ba_ext
  rw [ba_data_extract _ k (a ++ b).size (by rw [p3_ba_size_append]; omega)]
  apply Array.toList_inj.mp
  rw [p3_ba_size_append, ba_data_append, Array.toList_extract, Array.toList_append,
      List.extract_eq_drop_take, ← hk, List.drop_left' (by simp [ByteArray.size])]
  have hlen : a.size + b.size - a.size = b.data.toList.length := by simp [ByteArray.size]
  rw [hlen, List.take_length]

/-- Forward 16-step execution of shipped `R.hex` (`50 B`): reads `u1[0..8125)`, checks
    `SHA256 = plonky3D28_prefHash`, strips the 3-byte `PUSHDATA2` header to obtain `plonky3D28_blob1`,
    defines it as `0x81`, and invokes `plonky3D28_blob1_ops`! -/
private theorem p3_R_run_to_blob_gen (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray) (u1Tail : ByteArray) (blob : ByteArray) (blobOps : Array Opcode)
    (hBlobSz : blob.size = 8122)
    (hPrefSha : Sha256.sha256 (ByteArray.mk #[0x4d, 0xba, 0x1f] ++ blob) = plonky3D28_prefHash)
    (hDec : decodeBytecode blob = some blobOps)
    (hIn1 : 1 < tx.inputs.size)
    (hU1 : (tx.inputs[1]'hIn1).unlockingBytecode =
      ByteArray.mk #[0x4d, 0xba, 0x1f] ++ blob ++ u1Tail)
    (hU1Chk : checkItemLen cfg (tx.inputs[1]'hIn1).unlockingBytecode = none) :
    RunsTo 16
      { ops := plonky3D28_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := blobOps, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [.callFrame plonky3D28_R_ops 16 0],
        fnTable := [(ByteArray.mk #[0x81], blob)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
  let pref := ByteArray.mk #[0x4d, 0xba, 0x1f] ++ blob
  have hPrefSz : pref.size = 8125 := by
    show (ByteArray.mk #[0x4d, 0xba, 0x1f] ++ blob).size = 8125
    rw [p3_ba_size_append, hBlobSz]; decide
  have hU1Eq : (tx.inputs[1]'hIn1).unlockingBytecode = pref ++ u1Tail := hU1
  have hU1Ge : 8125 ≤ (tx.inputs[1]'hIn1).unlockingBytecode.size := by
    rw [hU1Eq, p3_ba_size_append, hPrefSz]; omega
  have hSplit8125 : (tx.inputs[1]'hIn1).unlockingBytecode.extract 0 8125 = pref := by
    rw [hU1Eq]; exact p3_ba_extract_append_left pref u1Tail hPrefSz
  have hSplit3R : pref.extract 3 pref.size = blob :=
    p3_ba_extract_append_right (ByteArray.mk #[0x4d, 0xba, 0x1f]) blob rfl
  have hIn1Some : tx.inputs[1]? = some (tx.inputs[1]'hIn1) := Array.getElem?_eq_getElem hIn1
  have hact0 : executionIsActive ([] : List ControlEntry) = true := rfl
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))))))) = 16)
  apply rt_smallInt 1 hact0 (by decide) rfl
  have hstepIB : RunsTo 1
      { ops := plonky3D28_R_ops, ip := 1, codeSep := 0, stack := encodeScriptNum 1 :: sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := plonky3D28_R_ops, ip := 2, codeSep := 0, stack := (tx.inputs[1]'hIn1).unlockingBytecode :: sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
    apply runsTo_step_eq _ _ .opInputBytecode rfl (by dsimp; decide) rfl
    have hd1 : decodeNum cfg (encodeScriptNum 1) = .ok 1 := decodeNum_okCfg_encode hcfg (fitsNum_small 1 (by decide))
    unfold stepOne stepActive
    simp [hact0, hd1, hIn1Some, pushChecked, hU1Chk]
  apply runsTo_trans hstepIB
  apply rt_push (.direct 2) (ByteArray.mk #[0xbd, 0x1f]) hcfg hact0 (by decide) rfl (by decide) (by decide)
  rw [p3_enc_8125]
  apply rt_split hcfg hact0 (by decide) rfl (fitsNum_small 8125 (by decide)) hU1Ge
  rw [hSplit8125]
  apply rt_drop hact0 (by decide) rfl
  apply rt_dup hact0 (by decide) rfl
  apply rt_sha256 hact0 (by decide) rfl
  apply rt_push (.direct 32) plonky3D28_prefHash hcfg hact0 (by decide) rfl (by decide) (by decide)
  apply rt_eqVerify hact0 (by decide) rfl hPrefSha
  apply rt_smallInt 3 hact0 (by decide) rfl
  apply rt_split hcfg hact0 (by decide) rfl (fitsNum_small 3 (by decide)) (by rw [hPrefSz]; decide)
  rw [hSplit3R]
  apply rt_nip hact0 (by decide) rfl
  apply rt_op1Negate hact0 (by decide) rfl
  apply runsTo_trans (define_spec
    { ops := plonky3D28_R_ops, ip := 13, codeSep := 0,
      stack := ByteArray.mk #[0x81] :: blob :: sk, altStack := [],
      controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
    (ByteArray.mk #[0x81]) blob sk rfl hact0 (by dsimp; decide) rfl rfl
    (Nat.le_trans (by decide) hcfg.2.2.2) rfl)
  dsimp only
  apply rt_op1Negate hact0 (by decide) rfl
  apply runsTo_step_eq _ _ .opInvoke rfl (by dsimp; decide) rfl
  unfold stepOne stepActive
  simp only [hact0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, fnLookup, beq_self_eq_true, hDec]

/-- **100% Certified Shipped `R.hex` Entrypoint (`16` steps):**
    Authenticates `u1[0..8125)` against `plonky3D28_prefHash`, strips the 3-byte `PUSHDATA2`
    header `0x4d 0xba 0x1f`, defines `plonky3D28_blob1` as `0x81`, and invokes it! -/
theorem plonky3D28_R_run_to_blob1 (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray) (u1Tail : ByteArray)
    (hIn1 : 1 < tx.inputs.size)
    (hU1 : (tx.inputs[1]'hIn1).unlockingBytecode =
      ByteArray.mk #[0x4d, 0xba, 0x1f] ++ plonky3D28_blob1 ++ u1Tail)
    (hU1Sz : (tx.inputs[1]'hIn1).unlockingBytecode.size ≤ 10000) :
    RunsTo 16
      { ops := plonky3D28_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := plonky3D28_blob1_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [.callFrame plonky3D28_R_ops 16 0],
        fnTable := [(ByteArray.mk #[0x81], plonky3D28_blob1)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } :=
  p3_R_run_to_blob_gen tx inputIdx cfg hcfg sk u1Tail plonky3D28_blob1 plonky3D28_blob1_ops
    plonky3D28_blob1_size plonky3D28_sha256_pref plonky3D28_decode_blob1 hIn1 hU1
    (by unfold checkItemLen
        rcases hcfg.2.1 with h0 | h10k
        · simp [h0]
        · have hng : ¬ ((tx.inputs[1]'hIn1).unlockingBytecode.data.size > cfg.maxStackItemLength) := by
            change ¬ ((tx.inputs[1]'hIn1).unlockingBytecode.size > cfg.maxStackItemLength); omega
          simp [ByteArray.size] at hU1Sz ⊢
          intro h; omega)

/-! ## Section 3: 100% Certified Shipped `blob1.hex` 102-Function Installer (306 steps) -/

private theorem p3_define_triple_spec (st : VmState) (pk1 pk2 : PushKind) (bodyBytes idBytes : ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip + 2 < st.ops.size)
    (hop0 : st.ops[st.ip]'(by omega) = .push pk1 bodyBytes)
    (hop1 : st.ops[st.ip + 1]'(by omega) = .push pk2 idBytes)
    (hop2 : st.ops[st.ip + 2]'hip = .opDefine)
    (hmin1 : isMinimalPush pk1 bodyBytes = true) (hmin2 : isMinimalPush pk2 idBytes = true)
    (hszB : bodyBytes.size ≤ 10000) (hszI : idBytes.size ≤ 7)
    (hfresh : fnLookup st.fnTable idBytes = none) :
    RunsTo 3 st { st with fnTable := (idBytes, bodyBytes) :: st.fnTable, ip := st.ip + 3 } := by
  have h1 := step1_push st pk1 bodyBytes he hcfg hact (by omega) hop0 hmin1 hszB
  have h2 := step1_push { st with stack := bodyBytes :: st.stack, ip := st.ip + 1 }
    pk2 idBytes he hcfg hact (by dsimp; omega) (by simpa using hop1) hmin2 (by change idBytes.size ≤ 10000; omega)
  have h3 := define_spec { st with stack := idBytes :: bodyBytes :: st.stack, ip := st.ip + 2 }
    idBytes bodyBytes st.stack he hact (by dsimp; omega) (by simpa using hop2) rfl
    (Nat.le_trans hszI hcfg.2.2.2) hfresh
  simpa [Nat.add_assoc] using runsTo_trans (runsTo_trans h1 h2) h3

private theorem p3_encodeScriptNum_small_1_16 (n : Nat) (h1 : 1 ≤ n) (h16 : n ≤ 16) :
    encodeScriptNum (Int.ofNat n) = ByteArray.mk #[UInt8.ofNat n] := by
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
                n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact encodeScriptNum_of_pos_bytes 1 [1] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 2 [2] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 3 [3] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 4 [4] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 5 [5] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 6 [6] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 7 [7] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 8 [8] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 9 [9] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 10 [10] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 11 [11] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 12 [12] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 13 [13] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 14 [14] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 15 [15] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 16 [16] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private def p3AsPush? : Opcode → Option (PushKind × ByteArray)
  | .push pk b => some (pk, b)
  | _ => none

private theorem p3AsPush?_eq_some {o : Opcode} {pk : PushKind} {b : ByteArray}
    (h : p3AsPush? o = some (pk, b)) : o = .push pk b := by
  cases o <;> simp [p3AsPush?] at h
  rcases h with ⟨rfl, rfl⟩; rfl

private def p3AsSmallInt? : Opcode → Option Nat
  | .opSmallInt n => some n
  | _ => none

private theorem p3AsSmallInt?_eq_some {o : Opcode} {n : Nat}
    (h : p3AsSmallInt? o = some n) : o = .opSmallInt n := by
  cases o <;> simp [p3AsSmallInt?] at h
  subst h; rfl

private def p3IsDefine : Opcode → Bool
  | .opDefine => true
  | _ => false

private theorem p3IsDefine_eq_true {o : Opcode} (h : p3IsDefine o = true) : o = .opDefine := by
  cases o <;> simp [p3IsDefine] at h
  rfl

private def p3CheckDefTripleOps (o0 o1 o2 : Opcode) (idBytes bodyBytes : ByteArray) : Bool :=
  match p3AsPush? o0, p3IsDefine o2 with
  | some (pk1, b), true =>
    match p3AsPush? o1, p3AsSmallInt? o1 with
    | some (pk2, id), _ =>
      (b == bodyBytes) && (id == idBytes) && isMinimalPush pk1 b && isMinimalPush pk2 id && decide (b.size ≤ 10000) && decide (id.size ≤ 7)
    | none, some n =>
      (b == bodyBytes) && decide (1 ≤ n ∧ n ≤ 16) && (ByteArray.mk #[UInt8.ofNat n] == idBytes) && isMinimalPush pk1 b && decide (b.size ≤ 10000) && decide (idBytes.size ≤ 7)
    | none, none => false
  | _, _ => false

private def p3CheckDefTriple (ops : Array Opcode) (ip : Nat) (idBytes bodyBytes : ByteArray) : Bool :=
  match ops[ip]?, ops[ip + 1]?, ops[ip + 2]? with
  | some o0, some o1, some o2 => p3CheckDefTripleOps o0 o1 o2 idBytes bodyBytes
  | _, _, _ => false

private def p3CheckDefPairs (ops : Array Opcode) (ip : Nat) : List (ByteArray × ByteArray) → Bool
  | [] => true
  | (idB, bodyB) :: rest => p3CheckDefTriple ops ip idB bodyB && p3CheckDefPairs ops (ip + 3) rest

private def p3IdsDistinct : List ByteArray → Bool
  | [] => true
  | k :: ks => !(ks.any (fun x => x == k)) && p3IdsDistinct ks

private theorem p3_runsTo_installDefPairs (ops : Array Opcode) (pairs : List (ByteArray × ByteArray))
    (ip : Nat) (st : VmState)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = ops) (hipEq : st.ip = ip)
    (hchk : p3CheckDefPairs ops ip pairs = true)
    (hdist : p3IdsDistinct (pairs.map Prod.fst) = true)
    (hdisj : ∀ id ∈ pairs.map Prod.fst, fnLookup st.fnTable id = none) :
    RunsTo (3 * pairs.length) st
      { st with fnTable := pairs.reverse ++ st.fnTable, ip := ip + 3 * pairs.length } := by
  induction pairs generalizing ip st with
  | nil => subst hipEq; simpa using runsTo_refl st
  | cons hd tl ih =>
    rcases hd with ⟨idB, bodyB⟩
    simp only [p3CheckDefPairs, Bool.and_eq_true] at hchk
    obtain ⟨htriple, hrestChk⟩ := hchk
    simp only [List.map_cons, p3IdsDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    obtain ⟨hnotInTl, htlDist⟩ := hdist
    have hfreshId : fnLookup st.fnTable idB = none := hdisj idB (List.mem_cons_self ..)
    have hstep3 : RunsTo 3 st { st with fnTable := (idB, bodyB) :: st.fnTable, ip := ip + 3 } := by
      unfold p3CheckDefTriple p3CheckDefTripleOps at htriple
      cases h0 : ops[ip]? with
      | none => simp [h0] at htriple
      | some o0 =>
        cases h1 : ops[ip + 1]? with
        | none => simp [h0, h1] at htriple
        | some o1 =>
          cases h2 : ops[ip + 2]? with
          | none => simp [h0, h1, h2] at htriple
          | some o2 =>
            simp only [h0, h1, h2] at htriple
            have hlt2 : ip + 2 < ops.size := by
              apply Classical.byContradiction; intro hge
              have : ops[ip + 2]? = none := Array.getElem?_eq_none (by omega)
              rw [this] at h2; cases h2
            have hop0 : st.ops[st.ip]'(by rw [hops, hipEq]; omega) = o0 := by
              subst hops; subst hipEq; exact (Option.some.inj (by rw [← h0]; exact Array.getElem?_eq_getElem (by omega))).symm
            have hop1 : st.ops[st.ip + 1]'(by rw [hops, hipEq]; omega) = o1 := by
              subst hops; subst hipEq; exact (Option.some.inj (by rw [← h1]; exact Array.getElem?_eq_getElem (by omega))).symm
            have hop2 : st.ops[st.ip + 2]'(by rw [hops, hipEq]; omega) = o2 := by
              subst hops; subst hipEq; exact (Option.some.inj (by rw [← h2]; exact Array.getElem?_eq_getElem hlt2)).symm
            cases hp0 : p3AsPush? o0 with
            | none => simp [hp0] at htriple
            | some pb =>
              rcases pb with ⟨pk1, b⟩
              cases hd2 : p3IsDefine o2 with
              | false => simp [hp0, hd2] at htriple
              | true =>
                have ho0 : o0 = .push pk1 b := p3AsPush?_eq_some hp0
                have ho2 : o2 = .opDefine := p3IsDefine_eq_true hd2
                rw [ho0] at hop0; rw [ho2] at hop2
                cases hp1 : p3AsPush? o1 with
                | some pi =>
                  rcases pi with ⟨pk2, id⟩
                  have ho1 : o1 = .push pk2 id := p3AsPush?_eq_some hp1
                  rw [ho1] at hop1
                  simp only [hp0, hd2, hp1, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htriple
                  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hmin1⟩, hmin2⟩, hbSz⟩, hiSz⟩ := htriple
                  have hr := p3_define_triple_spec st pk1 pk2 b id he hcfg hact (by rw [hops, hipEq]; omega) hop0 hop1 hop2 hmin1 hmin2 hbSz hiSz hfreshId
                  simpa [hipEq] using hr
                | none =>
                  cases hs1 : p3AsSmallInt? o1 with
                  | none => simp [hp0, hd2, hp1, hs1] at htriple
                  | some n =>
                    have ho1 : o1 = .opSmallInt n := p3AsSmallInt?_eq_some hs1
                    rw [ho1] at hop1
                    simp only [hp0, hd2, hp1, hs1, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htriple
                    obtain ⟨⟨⟨⟨⟨rfl, hn1, hn16⟩, hidEq⟩, hmin1⟩, hbSz⟩, hiSz⟩ := htriple
                    have h1s := step1_push st pk1 b he hcfg hact (by rw [hops, hipEq]; omega) hop0 hmin1 hbSz
                    have h2s := step1_smallInt { st with stack := b :: st.stack, ip := st.ip + 1 } n
                      he hact (by dsimp; rw [hops, hipEq]; omega) (by simpa using hop1)
                    rw [p3_encodeScriptNum_small_1_16 n hn1 hn16, hidEq] at h2s
                    have h3s := define_spec { st with stack := idB :: b :: st.stack, ip := st.ip + 2 }
                      idB b st.stack he hact (by dsimp; rw [hops, hipEq]; omega) (by simpa using hop2) rfl
                      (Nat.le_trans hiSz hcfg.2.2.2) hfreshId
                    simpa [hipEq, Nat.add_assoc] using runsTo_trans (runsTo_trans h1s h2s) h3s
    have hdisj' : ∀ id ∈ tl.map Prod.fst, fnLookup ((idB, bodyB) :: st.fnTable) id = none := by
      intro id hid
      have hne : (idB == id) = false := by
        cases hEq : (idB == id)
        · rfl
        · have heq' : idB = id := beq_iff_eq.mp hEq
          have hany : (tl.map Prod.fst).any (fun x => x == idB) = true :=
            List.any_eq_true.mpr ⟨id, hid, by simp [heq']⟩
          rw [hany] at hnotInTl; cases hnotInTl
      simp only [fnLookup, hne, Bool.false_eq_true, ↓reduceIte]
      exact hdisj id (List.mem_cons_of_mem _ hid)
    have hrest := ih (ip + 3) { st with fnTable := (idB, bodyB) :: st.fnTable, ip := ip + 3 }
      he hcfg hact hops rfl hrestChk htlDist hdisj'
    have hcomb := runsTo_trans hstep3 hrest
    have hlen : 3 + 3 * tl.length = 3 * (tl.length + 1) := by omega
    have hip' : ip + 3 + 3 * tl.length = ip + 3 * (tl.length + 1) := by omega
    have hrev : tl.reverse ++ (idB, bodyB) :: st.fnTable = ((idB, bodyB) :: tl).reverse ++ st.fnTable := by
      simp [List.reverse_cons, List.append_assoc]
    simpa only [List.length_cons, hlen, hip', hrev] using hcomb

private def p3CheckDefList : List Opcode → List (ByteArray × ByteArray) → Bool
  | _, [] => true
  | o0 :: o1 :: o2 :: restOps, (idB, bodyB) :: rest =>
    p3CheckDefTripleOps o0 o1 o2 idB bodyB && p3CheckDefList restOps rest
  | _, _ => false

private theorem p3_drop_cons_of_getElem {α : Type} (l : List α) (i : Nat) (h : i < l.length) :
    l.drop i = l[i]'h :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih j (by simpa using h)

private theorem p3CheckDefPairs_of_list (ops : Array Opcode) (pairs : List (ByteArray × ByteArray)) :
    ∀ ip : Nat, p3CheckDefList (ops.toList.drop ip) pairs = true → p3CheckDefPairs ops ip pairs = true := by
  induction pairs with
  | nil => intro _ _; rfl
  | cons hd tl ih =>
    rcases hd with ⟨idB, bodyB⟩
    intro ip h
    cases h0 : ops.toList.drop ip with
    | nil => rw [h0] at h; cases h
    | cons o0 r0 =>
      cases r0 with
      | nil => rw [h0] at h; cases h
      | cons o1 r1 =>
        cases r1 with
        | nil => rw [h0] at h; cases h
        | cons o2 r2 =>
          rw [h0] at h
          simp only [p3CheckDefList, Bool.and_eq_true] at h
          have hlenDrop : (ops.toList.drop ip).length = 3 + r2.length := by rw [h0]; simp; omega
          have hlt2 : ip + 2 < ops.toList.length := by rw [List.length_drop] at hlenDrop; omega
          have hd0 := p3_drop_cons_of_getElem ops.toList ip (by omega)
          have hd1 := p3_drop_cons_of_getElem ops.toList (ip + 1) (by omega)
          have hd2 := p3_drop_cons_of_getElem ops.toList (ip + 2) hlt2
          rw [hd0, hd1, hd2] at h0
          injection h0 with he0 hr0
          injection hr0 with he1 hr1
          injection hr1 with he2 hr2
          have hg0 : ops[ip]? = some o0 := by
            rw [Array.getElem?_eq_getElem (by simpa using (show ip < ops.toList.length by omega))]; congr 1
          have hg1 : ops[ip + 1]? = some o1 := by
            rw [Array.getElem?_eq_getElem (by simpa using (show ip + 1 < ops.toList.length by omega))]; congr 1
          have hg2 : ops[ip + 2]? = some o2 := by
            rw [Array.getElem?_eq_getElem (by simpa using hlt2)]; congr 1
          simp only [p3CheckDefPairs, p3CheckDefTriple, hg0, hg1, hg2, Bool.and_eq_true]
          exact ⟨h.1, ih (ip + 3) (by rw [hr2]; exact h.2)⟩

private def p3Blob1OpsList : List Opcode := [
  .push .pushData2 p3FnBody_0, .push (.direct 2) (ByteArray.mk #[0xe9, 0x03]), .opDefine,
  .push .pushData2 p3FnBody_1, .push (.direct 2) (ByteArray.mk #[0xe8, 0x03]), .opDefine,
  .push .pushData2 p3FnBody_2, .push (.direct 1) (ByteArray.mk #[0x4b]), .opDefine,
  .push .pushData2 p3FnBody_3, .push (.direct 1) (ByteArray.mk #[0x4e]), .opDefine,
  .push .pushData2 p3FnBody_4, .opSmallInt 12, .opDefine,
  .push .pushData1 p3FnBody_5, .push (.direct 1) (ByteArray.mk #[0x2c]), .opDefine,
  .push .pushData1 p3FnBody_6, .push (.direct 1) (ByteArray.mk #[0x4c]), .opDefine,
  .push .pushData1 p3FnBody_7, .push (.direct 1) (ByteArray.mk #[0x27]), .opDefine,
  .push .pushData1 p3FnBody_8, .push (.direct 1) (ByteArray.mk #[0x45]), .opDefine,
  .push .pushData1 p3FnBody_9, .push (.direct 1) (ByteArray.mk #[0x49]), .opDefine,
  .push .pushData1 p3FnBody_10, .opSmallInt 13, .opDefine,
  .push .pushData1 p3FnBody_11, .push (.direct 1) (ByteArray.mk #[0x29]), .opDefine,
  .push .pushData1 p3FnBody_12, .opSmallInt 1, .opDefine,
  .push .pushData1 p3FnBody_13, .push (.direct 1) (ByteArray.mk #[0x25]), .opDefine,
  .push .pushData1 p3FnBody_14, .push (.direct 1) (ByteArray.mk #[0x4f]), .opDefine,
  .push (.direct 69) p3FnBody_15, .push (.direct 1) (ByteArray.mk #[0x41]), .opDefine,
  .push (.direct 65) p3FnBody_16, .push (.direct 1) (ByteArray.mk #[0x6e]), .opDefine,
  .push (.direct 58) p3FnBody_17, .push (.direct 1) (ByteArray.mk #[0x4d]), .opDefine,
  .push (.direct 55) p3FnBody_18, .push (.direct 1) (ByteArray.mk #[0x11]), .opDefine,
  .push (.direct 54) p3FnBody_19, .push (.direct 1) (ByteArray.mk #[0x2f]), .opDefine,
  .push (.direct 50) p3FnBody_20, .push (.direct 1) (ByteArray.mk #[0x68]), .opDefine,
  .push (.direct 48) p3FnBody_21, .opSmallInt 16, .opDefine,
  .push (.direct 47) p3FnBody_22, .push (.direct 1) (ByteArray.mk #[0x2d]), .opDefine,
  .push (.direct 47) p3FnBody_23, .push (.direct 1) (ByteArray.mk #[0x23]), .opDefine,
  .push (.direct 46) p3FnBody_24, .push (.direct 1) (ByteArray.mk #[0x47]), .opDefine,
  .push (.direct 43) p3FnBody_25, .push (.direct 1) (ByteArray.mk #[0x18]), .opDefine,
  .push (.direct 42) p3FnBody_26, .push (.direct 1) (ByteArray.mk #[0x40]), .opDefine,
  .push (.direct 39) p3FnBody_27, .push (.direct 1) (ByteArray.mk #[0x2a]), .opDefine,
  .push (.direct 37) p3FnBody_28, .push (.direct 1) (ByteArray.mk #[0x46]), .opDefine,
  .push (.direct 33) p3FnBody_29, .push (.direct 1) (ByteArray.mk #[0x48]), .opDefine,
  .push (.direct 32) p3FnBody_30, .push (.direct 1) (ByteArray.mk #[0x6f]), .opDefine,
  .push (.direct 30) p3FnBody_31, .push (.direct 1) (ByteArray.mk #[0x43]), .opDefine,
  .push (.direct 29) p3FnBody_32, .push (.direct 1) (ByteArray.mk #[0x70]), .opDefine,
  .push (.direct 28) p3FnBody_33, .push (.direct 1) (ByteArray.mk #[0x2b]), .opDefine,
  .push (.direct 27) p3FnBody_34, .push (.direct 1) (ByteArray.mk #[0x30]), .opDefine,
  .push (.direct 26) p3FnBody_35, .push (.direct 1) (ByteArray.mk #[0x22]), .opDefine,
  .push (.direct 23) p3FnBody_36, .push (.direct 1) (ByteArray.mk #[0x2e]), .opDefine,
  .push (.direct 23) p3FnBody_37, .push (.direct 1) (ByteArray.mk #[0x24]), .opDefine,
  .push (.direct 23) p3FnBody_38, .push (.direct 1) (ByteArray.mk #[0x44]), .opDefine,
  .push (.direct 24) p3FnBody_39, .opSmallInt 6, .opDefine,
  .push (.direct 23) p3FnBody_40, .push (.direct 1) (ByteArray.mk #[0x3f]), .opDefine,
  .push (.direct 23) p3FnBody_41, .opSmallInt 3, .opDefine,
  .push (.direct 22) p3FnBody_42, .push (.direct 1) (ByteArray.mk #[0x31]), .opDefine,
  .push (.direct 19) p3FnBody_43, .push (.direct 1) (ByteArray.mk #[0x42]), .opDefine,
  .push (.direct 19) p3FnBody_44, .push (.direct 1) (ByteArray.mk #[0x71]), .opDefine,
  .push (.direct 18) p3FnBody_45, .push (.direct 1) (ByteArray.mk #[0x1b]), .opDefine,
  .push (.direct 18) p3FnBody_46, .push (.direct 1) (ByteArray.mk #[0x34]), .opDefine,
  .push (.direct 17) p3FnBody_47, .push (.direct 1) (ByteArray.mk #[0x64]), .opDefine,
  .push (.direct 17) p3FnBody_48, .push (.direct 1) (ByteArray.mk #[0x69]), .opDefine,
  .push (.direct 17) p3FnBody_49, .push (.direct 1) (ByteArray.mk #[0x32]), .opDefine,
  .push (.direct 17) p3FnBody_50, .push (.direct 1) (ByteArray.mk #[0x33]), .opDefine,
  .push (.direct 16) p3FnBody_51, .push (.direct 1) (ByteArray.mk #[0x17]), .opDefine,
  .push (.direct 16) p3FnBody_52, .push (.direct 1) (ByteArray.mk #[0x19]), .opDefine,
  .push (.direct 16) p3FnBody_53, .push (.direct 1) (ByteArray.mk #[0x36]), .opDefine,
  .push (.direct 15) p3FnBody_54, .push (.direct 1) (ByteArray.mk #[0x28]), .opDefine,
  .push (.direct 15) p3FnBody_55, .push (.direct 1) (ByteArray.mk #[0x1a]), .opDefine,
  .push (.direct 15) p3FnBody_56, .push (.direct 1) (ByteArray.mk #[0x35]), .opDefine,
  .push (.direct 15) p3FnBody_57, .push (.direct 1) (ByteArray.mk #[0x39]), .opDefine,
  .push (.direct 15) p3FnBody_58, .push (.direct 1) (ByteArray.mk #[0x3b]), .opDefine,
  .push (.direct 15) p3FnBody_59, .push (.direct 1) (ByteArray.mk #[0x3c]), .opDefine,
  .push (.direct 14) p3FnBody_60, .push (.direct 1) (ByteArray.mk #[0x4a]), .opDefine,
  .push (.direct 14) p3FnBody_61, .push (.direct 1) (ByteArray.mk #[0x1c]), .opDefine,
  .push (.direct 14) p3FnBody_62, .push (.direct 1) (ByteArray.mk #[0x1e]), .opDefine,
  .push (.direct 14) p3FnBody_63, .push (.direct 1) (ByteArray.mk #[0x37]), .opDefine,
  .push (.direct 14) p3FnBody_64, .push (.direct 1) (ByteArray.mk #[0x38]), .opDefine,
  .push (.direct 14) p3FnBody_65, .push (.direct 1) (ByteArray.mk #[0x3a]), .opDefine,
  .push (.direct 13) p3FnBody_66, .push (.direct 1) (ByteArray.mk #[0x65]), .opDefine,
  .push (.direct 13) p3FnBody_67, .push (.direct 1) (ByteArray.mk #[0x15]), .opDefine,
  .push (.direct 13) p3FnBody_68, .push (.direct 1) (ByteArray.mk #[0x1d]), .opDefine,
  .push (.direct 13) p3FnBody_69, .opSmallInt 11, .opDefine,
  .push (.direct 12) p3FnBody_70, .push (.direct 1) (ByteArray.mk #[0x1f]), .opDefine,
  .push (.direct 12) p3FnBody_71, .push (.direct 1) (ByteArray.mk #[0x16]), .opDefine,
  .push (.direct 12) p3FnBody_72, .push (.direct 1) (ByteArray.mk #[0x3d]), .opDefine,
  .push (.direct 12) p3FnBody_73, .push (.direct 1) (ByteArray.mk #[0x3e]), .opDefine,
  .push (.direct 12) p3FnBody_74, .push .op0 ByteArray.empty, .opDefine,
  .push (.direct 11) p3FnBody_75, .push (.direct 1) (ByteArray.mk #[0x6a]), .opDefine,
  .push (.direct 11) p3FnBody_76, .push (.direct 1) (ByteArray.mk #[0x6d]), .opDefine,
  .push (.direct 12) p3FnBody_77, .opSmallInt 14, .opDefine,
  .push (.direct 11) p3FnBody_78, .push (.direct 1) (ByteArray.mk #[0x14]), .opDefine,
  .push (.direct 10) p3FnBody_79, .push (.direct 1) (ByteArray.mk #[0x26]), .opDefine,
  .push (.direct 10) p3FnBody_80, .push (.direct 1) (ByteArray.mk #[0x67]), .opDefine,
  .push (.direct 11) p3FnBody_81, .opSmallInt 8, .opDefine,
  .push (.direct 10) p3FnBody_82, .push (.direct 1) (ByteArray.mk #[0x12]), .opDefine,
  .push (.direct 10) p3FnBody_83, .opSmallInt 7, .opDefine,
  .push (.direct 9) p3FnBody_84, .push (.direct 1) (ByteArray.mk #[0x13]), .opDefine,
  .push (.direct 9) p3FnBody_85, .push (.direct 1) (ByteArray.mk #[0x20]), .opDefine,
  .push (.direct 9) p3FnBody_86, .push (.direct 1) (ByteArray.mk #[0x21]), .opDefine,
  .push (.direct 8) p3FnBody_87, .push (.direct 1) (ByteArray.mk #[0x6c]), .opDefine,
  .push (.direct 9) p3FnBody_88, .opSmallInt 2, .opDefine,
  .push (.direct 7) p3FnBody_89, .push (.direct 1) (ByteArray.mk #[0x66]), .opDefine,
  .push (.direct 5) p3FnBody_90, .push (.direct 2) (ByteArray.mk #[0xef, 0x03]), .opDefine,
  .push (.direct 4) p3FnBody_91, .push (.direct 2) (ByteArray.mk #[0xea, 0x03]), .opDefine,
  .push (.direct 4) p3FnBody_92, .push (.direct 2) (ByteArray.mk #[0xeb, 0x03]), .opDefine,
  .push (.direct 4) p3FnBody_93, .push (.direct 2) (ByteArray.mk #[0xec, 0x03]), .opDefine,
  .push (.direct 4) p3FnBody_94, .push (.direct 2) (ByteArray.mk #[0xed, 0x03]), .opDefine,
  .push (.direct 4) p3FnBody_95, .push (.direct 2) (ByteArray.mk #[0xee, 0x03]), .opDefine,
  .push (.direct 6) p3FnBody_96, .opSmallInt 10, .opDefine,
  .push (.direct 6) p3FnBody_97, .opSmallInt 4, .opDefine,
  .push (.direct 6) p3FnBody_98, .opSmallInt 15, .opDefine,
  .push (.direct 4) p3FnBody_99, .push (.direct 1) (ByteArray.mk #[0x6b]), .opDefine,
  .push (.direct 4) p3FnBody_100, .opSmallInt 5, .opDefine,
  .push (.direct 3) p3FnBody_101, .opSmallInt 9, .opDefine,
  .opSmallInt 8, .opTxInputCount, .opNumEqualVerify,
  .opInputIndex, .opUtxoBytecode, .opSmallInt 7,
  .opBegin, .opDup, .opUtxoBytecode,
  .opSmallInt 2, .opPick, .opEqualVerify,
  .op1Sub, .opDup, .push .op0 ByteArray.empty,
  .opLessThan, .opUntil, .op2Drop,
  .opInputIndex, .push (.direct 2) (ByteArray.mk #[0xe8, 0x03]), .opAdd,
  .opInvoke
]

set_option maxRecDepth 80000 in
private theorem p3_blob1_ops_toList_eq : plonky3D28_blob1_ops.toList = p3Blob1OpsList := by
  unfold plonky3D28_blob1_ops
  rw [List.toList_toArray]
  rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 80000 in
private theorem p3_blob1_defPairs_check :
    p3CheckDefPairs plonky3D28_blob1_ops 0 plonky3D28_defPairs = true := by
  apply p3CheckDefPairs_of_list plonky3D28_blob1_ops plonky3D28_defPairs 0
  have hrev : plonky3D28_defPairs = [
    (p3FnId_0, p3FnBody_0), (p3FnId_1, p3FnBody_1), (p3FnId_2, p3FnBody_2), (p3FnId_3, p3FnBody_3),
    (p3FnId_4, p3FnBody_4), (p3FnId_5, p3FnBody_5), (p3FnId_6, p3FnBody_6), (p3FnId_7, p3FnBody_7),
    (p3FnId_8, p3FnBody_8), (p3FnId_9, p3FnBody_9), (p3FnId_10, p3FnBody_10), (p3FnId_11, p3FnBody_11),
    (p3FnId_12, p3FnBody_12), (p3FnId_13, p3FnBody_13), (p3FnId_14, p3FnBody_14), (p3FnId_15, p3FnBody_15),
    (p3FnId_16, p3FnBody_16), (p3FnId_17, p3FnBody_17), (p3FnId_18, p3FnBody_18), (p3FnId_19, p3FnBody_19),
    (p3FnId_20, p3FnBody_20), (p3FnId_21, p3FnBody_21), (p3FnId_22, p3FnBody_22), (p3FnId_23, p3FnBody_23),
    (p3FnId_24, p3FnBody_24), (p3FnId_25, p3FnBody_25), (p3FnId_26, p3FnBody_26), (p3FnId_27, p3FnBody_27),
    (p3FnId_28, p3FnBody_28), (p3FnId_29, p3FnBody_29), (p3FnId_30, p3FnBody_30), (p3FnId_31, p3FnBody_31),
    (p3FnId_32, p3FnBody_32), (p3FnId_33, p3FnBody_33), (p3FnId_34, p3FnBody_34), (p3FnId_35, p3FnBody_35),
    (p3FnId_36, p3FnBody_36), (p3FnId_37, p3FnBody_37), (p3FnId_38, p3FnBody_38), (p3FnId_39, p3FnBody_39),
    (p3FnId_40, p3FnBody_40), (p3FnId_41, p3FnBody_41), (p3FnId_42, p3FnBody_42), (p3FnId_43, p3FnBody_43),
    (p3FnId_44, p3FnBody_44), (p3FnId_45, p3FnBody_45), (p3FnId_46, p3FnBody_46), (p3FnId_47, p3FnBody_47),
    (p3FnId_48, p3FnBody_48), (p3FnId_49, p3FnBody_49), (p3FnId_50, p3FnBody_50), (p3FnId_51, p3FnBody_51),
    (p3FnId_52, p3FnBody_52), (p3FnId_53, p3FnBody_53), (p3FnId_54, p3FnBody_54), (p3FnId_55, p3FnBody_55),
    (p3FnId_56, p3FnBody_56), (p3FnId_57, p3FnBody_57), (p3FnId_58, p3FnBody_58), (p3FnId_59, p3FnBody_59),
    (p3FnId_60, p3FnBody_60), (p3FnId_61, p3FnBody_61), (p3FnId_62, p3FnBody_62), (p3FnId_63, p3FnBody_63),
    (p3FnId_64, p3FnBody_64), (p3FnId_65, p3FnBody_65), (p3FnId_66, p3FnBody_66), (p3FnId_67, p3FnBody_67),
    (p3FnId_68, p3FnBody_68), (p3FnId_69, p3FnBody_69), (p3FnId_70, p3FnBody_70), (p3FnId_71, p3FnBody_71),
    (p3FnId_72, p3FnBody_72), (p3FnId_73, p3FnBody_73), (p3FnId_74, p3FnBody_74), (p3FnId_75, p3FnBody_75),
    (p3FnId_76, p3FnBody_76), (p3FnId_77, p3FnBody_77), (p3FnId_78, p3FnBody_78), (p3FnId_79, p3FnBody_79),
    (p3FnId_80, p3FnBody_80), (p3FnId_81, p3FnBody_81), (p3FnId_82, p3FnBody_82), (p3FnId_83, p3FnBody_83),
    (p3FnId_84, p3FnBody_84), (p3FnId_85, p3FnBody_85), (p3FnId_86, p3FnBody_86), (p3FnId_87, p3FnBody_87),
    (p3FnId_88, p3FnBody_88), (p3FnId_89, p3FnBody_89), (p3FnId_90, p3FnBody_90), (p3FnId_91, p3FnBody_91),
    (p3FnId_92, p3FnBody_92), (p3FnId_93, p3FnBody_93), (p3FnId_94, p3FnBody_94), (p3FnId_95, p3FnBody_95),
    (p3FnId_96, p3FnBody_96), (p3FnId_97, p3FnBody_97), (p3FnId_98, p3FnBody_98), (p3FnId_99, p3FnBody_99),
    (p3FnId_100, p3FnBody_100), (p3FnId_101, p3FnBody_101)
  ] := rfl
  rw [p3_blob1_ops_toList_eq, hrev]
  simp only [p3Blob1OpsList, List.drop_zero,
             p3CheckDefList, p3CheckDefTripleOps, p3AsPush?, p3AsSmallInt?, p3IsDefine,
             beq_self_eq_true, Bool.true_and,
             isMinimalPush,
             p3FnBody_0_size, p3FnBody_1_size, p3FnBody_2_size, p3FnBody_3_size, p3FnBody_4_size,
             p3FnBody_5_size, p3FnBody_6_size, p3FnBody_7_size, p3FnBody_8_size, p3FnBody_9_size,
             p3FnBody_10_size, p3FnBody_11_size, p3FnBody_12_size, p3FnBody_13_size, p3FnBody_14_size,
             p3FnBody_15_size, p3FnBody_16_size, p3FnBody_17_size, p3FnBody_18_size, p3FnBody_19_size,
             p3FnBody_20_size, p3FnBody_21_size, p3FnBody_22_size, p3FnBody_23_size, p3FnBody_24_size,
             p3FnBody_25_size, p3FnBody_26_size, p3FnBody_27_size, p3FnBody_28_size, p3FnBody_29_size,
             p3FnBody_30_size, p3FnBody_31_size, p3FnBody_32_size, p3FnBody_33_size, p3FnBody_34_size,
             p3FnBody_35_size, p3FnBody_36_size, p3FnBody_37_size, p3FnBody_38_size, p3FnBody_39_size,
             p3FnBody_40_size, p3FnBody_41_size, p3FnBody_42_size, p3FnBody_43_size, p3FnBody_44_size,
             p3FnBody_45_size, p3FnBody_46_size, p3FnBody_47_size, p3FnBody_48_size, p3FnBody_49_size,
             p3FnBody_50_size, p3FnBody_51_size, p3FnBody_52_size, p3FnBody_53_size, p3FnBody_54_size,
             p3FnBody_55_size, p3FnBody_56_size, p3FnBody_57_size, p3FnBody_58_size, p3FnBody_59_size,
             p3FnBody_60_size, p3FnBody_61_size, p3FnBody_62_size, p3FnBody_63_size, p3FnBody_64_size,
             p3FnBody_65_size, p3FnBody_66_size, p3FnBody_67_size, p3FnBody_68_size, p3FnBody_69_size,
             p3FnBody_70_size, p3FnBody_71_size, p3FnBody_72_size, p3FnBody_73_size, p3FnBody_74_size,
             p3FnBody_75_size, p3FnBody_76_size, p3FnBody_77_size, p3FnBody_78_size, p3FnBody_79_size,
             p3FnBody_80_size, p3FnBody_81_size, p3FnBody_82_size, p3FnBody_83_size, p3FnBody_84_size,
             p3FnBody_85_size, p3FnBody_86_size, p3FnBody_87_size, p3FnBody_88_size, p3FnBody_89_size,
             p3FnBody_90_size, p3FnBody_91_size, p3FnBody_92_size, p3FnBody_93_size, p3FnBody_94_size,
             p3FnBody_95_size, p3FnBody_96_size, p3FnBody_97_size, p3FnBody_98_size, p3FnBody_99_size,
             p3FnBody_100_size, p3FnBody_101_size]
  decide

set_option maxRecDepth 40000 in
private theorem p3_blob1_defPairs_distinct :
    p3IdsDistinct (plonky3D28_defPairs.map Prod.fst) = true := by
  decide

set_option maxRecDepth 40000 in
private theorem p3_blob1_defPairs_fresh_after_R :
    ∀ id ∈ plonky3D28_defPairs.map Prod.fst,
      fnLookup [(ByteArray.mk #[0x81], plonky3D28_blob1)] id = none := by
  have hall : (plonky3D28_defPairs.map Prod.fst).all
      (fun id => (ByteArray.mk #[0x81] == id) == false) = true := by decide
  intro id hid
  have hne : (ByteArray.mk #[0x81] == id) = false :=
    beq_iff_eq.mp (List.all_eq_true.mp hall id hid)
  simp [fnLookup, hne]

/-- **100% Certified 102-Function Installer (`plonky3D28_blob1_ops[0..306)`):**
    In 306 steps, installs all 102 `OP_DEFINE`s of shipped `d28-p2-1tx-cap5/code/blob1.hex`
    into `plonky3D28_fnTable ++ fn0`. -/
theorem plonky3D28_blob1_install_table (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk alt : List ByteArray) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (fn0 : List (ByteArray × ByteArray))
    (hdisj : ∀ id ∈ plonky3D28_defPairs.map Prod.fst, fnLookup fn0 id = none) :
    RunsTo 306
      { ops := plonky3D28_blob1_ops, ip := 0, codeSep := 0, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn0, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := plonky3D28_blob1_ops, ip := 306, codeSep := 0, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := plonky3D28_fnTable ++ fn0, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
  have h := p3_runsTo_installDefPairs plonky3D28_blob1_ops plonky3D28_defPairs 0
    { ops := plonky3D28_blob1_ops, ip := 0, codeSep := 0, stack := sk, altStack := alt,
      controlStack := ctrl, fnTable := fn0, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
    rfl hcfg hact rfl rfl p3_blob1_defPairs_check p3_blob1_defPairs_distinct hdisj
  have hrev : plonky3D28_defPairs.reverse = plonky3D28_fnTable := List.reverse_reverse _
  have hlen : plonky3D28_defPairs.length = 102 := rfl
  simpa only [hrev, hlen] using h

/-! ## Section 4: 8-Input Covenant Pinning Loop & 8-Input Role Dispatch (`ops 306..328`) -/

set_option maxRecDepth 20000 in
private theorem p3_blob1_ops_size : plonky3D28_blob1_ops.size = 328 := by
  rw [← Array.length_toList, p3_blob1_ops_toList_eq]; rfl

private def p3_blob1_tail_ops : Array Opcode := #[
  .opSmallInt 8, .opTxInputCount, .opNumEqualVerify,
  .opInputIndex, .opUtxoBytecode, .opSmallInt 7, .opBegin,
  .opDup, .opUtxoBytecode, .opSmallInt 2, .opPick, .opEqualVerify,
  .op1Sub, .opDup, .push .op0 ByteArray.empty, .opLessThan, .opUntil,
  .op2Drop, .opInputIndex, .push (.direct 2) (ByteArray.mk #[0xe8, 0x03]), .opAdd, .opInvoke
]

private theorem p3_blob1_op_tail (j : Nat) (hj : j < 22) :
    plonky3D28_blob1_ops[306 + j]'(by rw [p3_blob1_ops_size]; omega) = p3_blob1_tail_ops[j]'hj := by
  have hL : plonky3D28_blob1_ops[306 + j]'(by rw [p3_blob1_ops_size]; omega) =
      p3Blob1OpsList[306 + j]'(by rw [← p3_blob1_ops_toList_eq, Array.length_toList, p3_blob1_ops_size]; omega) := by
    simp only [← Array.getElem_toList, p3_blob1_ops_toList_eq]
  rw [hL]
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
            j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨
            j = 20 ∨ j = 21 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem p3_blob1_pin_loop_fwd (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk alt : List ByteArray) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (fn : List (ByteArray × ByteArray))
    (hSrc8 : tx.sourceOutputs.size = 8)
    (hAllR : ∀ k : Nat, (hk : k < 8) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = plonky3D28_R) :
    ∀ (k : Nat), k < 8 →
      RunsTo (10 * (k + 1))
        { ops := plonky3D28_blob1_ops, ip := 313, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat k) :: plonky3D28_R :: sk, altStack := alt,
          controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := plonky3D28_blob1_ops, ip := 323, codeSep := 0,
          stack := encodeScriptNum (-1) :: plonky3D28_R :: sk, altStack := alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 312 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hRSz : plonky3D28_R.size ≤ 10000 := by rw [plonky3D28_R_size]; decide
  have hfitM1 : FitsNum (-1) := fitsNum_of_natAbs_lt (-1) 1 (by decide) (by decide)
  intro k
  induction k with
  | zero =>
    intro _
    have hU0 : tx.sourceOutputs[0]? = some (tx.sourceOutputs[0]'(by omega)) := Array.getElem?_eq_getElem (by omega)
    have hL0 : (tx.sourceOutputs[0]'(by omega)).lockingBytecode = plonky3D28_R := hAllR 0 (by decide)
    apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))) = 10 * (0 + 1))
    apply rt_dup hact1 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 7 (by decide))
    apply rt_utxoBytecode hcfg hact1 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 8 (by decide)) (fitsNum_small 0 (by decide)) hU0 (by rw [hL0]; exact hRSz)
    rw [hL0]
    apply rt_smallInt 2 hact1 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 9 (by decide))
    apply rt_pick hcfg hact1 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 10 (by decide)) (fitsNum_small 2 (by decide)) (item := plonky3D28_R) rfl
    apply rt_eqVerify hact1 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 11 (by decide)) rfl
    apply rt_1sub hcfg hact1 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 12 (by decide)) (fitsNum_small 0 (by decide)) hfitM1
    apply rt_dup hact1 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 13 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact1 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 14 (by decide)) (by decide) (by decide)
    have hlt := step1_lt
      { ops := plonky3D28_blob1_ops, ip := 321, codeSep := 0,
        stack := encodeScriptNum 0 :: encodeScriptNum (-1) :: encodeScriptNum (-1) :: plonky3D28_R :: sk,
        altStack := alt, controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      (-1) 0 (encodeScriptNum (-1) :: plonky3D28_R :: sk) rfl hcfg hact1 (by dsimp; rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 15 (by decide)) hfitM1 (fitsNum_small 0 (by decide)) rfl
    apply runsTo_trans hlt
    dsimp only
    simpa only [] using runsTo_until_exit
      { ops := plonky3D28_blob1_ops, ip := 322, codeSep := 0,
        stack := encodeBool (decide ((-1 : Int) < 0)) :: encodeScriptNum (-1) :: plonky3D28_R :: sk,
        altStack := alt, controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      312 ctrl (encodeBool (decide ((-1 : Int) < 0))) (encodeScriptNum (-1) :: plonky3D28_R :: sk)
      rfl hact (by dsimp; rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 16 (by decide)) rfl rfl (by decide)
  | succ m ih =>
    intro hlt
    have hUm : tx.sourceOutputs[m + 1]? = some (tx.sourceOutputs[m + 1]'(by omega)) := Array.getElem?_eq_getElem (by omega)
    have hLm : (tx.sourceOutputs[m + 1]'(by omega)).lockingBytecode = plonky3D28_R := hAllR (m + 1) hlt
    have hfitM1' : FitsNum (Int.ofNat (m + 1)) := fitsNum_small (m + 1) (by omega)
    have hsubEq : Int.ofNat (m + 1) - 1 = Int.ofNat m := by simp only [Int.ofNat_eq_coe]; omega
    have hfitM : FitsNum (Int.ofNat (m + 1) - 1) := by rw [hsubEq]; exact fitsNum_small m (by omega)
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 10 * (m + 1)))))))))) = 10 * (m + 1 + 1))
    apply rt_dup hact1 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 7 (by decide))
    apply rt_utxoBytecode hcfg hact1 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 8 (by decide)) hfitM1' hUm (by rw [hLm]; exact hRSz)
    rw [hLm]
    apply rt_smallInt 2 hact1 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 9 (by decide))
    apply rt_pick hcfg hact1 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 10 (by decide)) (fitsNum_small 2 (by decide)) (item := plonky3D28_R) rfl
    apply rt_eqVerify hact1 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 11 (by decide)) rfl
    apply rt_1sub hcfg hact1 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 12 (by decide)) hfitM1' hfitM
    rw [hsubEq]
    apply rt_dup hact1 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 13 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact1 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 14 (by decide)) (by decide) (by decide)
    have hltStep := step1_lt
      { ops := plonky3D28_blob1_ops, ip := 321, codeSep := 0,
        stack := encodeScriptNum 0 :: encodeScriptNum (Int.ofNat m) :: encodeScriptNum (Int.ofNat m) :: plonky3D28_R :: sk,
        altStack := alt, controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      (Int.ofNat m) 0 (encodeScriptNum (Int.ofNat m) :: plonky3D28_R :: sk) rfl hcfg hact1
      (by dsimp; rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 15 (by decide)) (fitsNum_small m (by omega)) (fitsNum_small 0 (by decide)) rfl
    apply runsTo_trans hltStep
    dsimp only
    have hltFalse : decide (Int.ofNat m < 0) = false := by simp
    rw [hltFalse]
    have hcont := runsTo_until_continue
      { ops := plonky3D28_blob1_ops, ip := 322, codeSep := 0,
        stack := encodeBool false :: encodeScriptNum (Int.ofNat m) :: plonky3D28_R :: sk,
        altStack := alt, controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      312 ctrl (encodeBool false) (encodeScriptNum (Int.ofNat m) :: plonky3D28_R :: sk)
      rfl hact (by dsimp; rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 16 (by decide)) rfl rfl (by decide)
    apply runsTo_trans hcont
    dsimp only
    exact ih (by omega)

private theorem p3_role_id_lookup (inputIdx : Nat) (hidx : inputIdx < 8) :
    fnLookup plonky3D28_fnTable (encodeScriptNum (Int.ofNat inputIdx + 1000)) =
      some (p3ExpectedRoleBody inputIdx) := by
  have hc : inputIdx = 0 ∨ inputIdx = 1 ∨ inputIdx = 2 ∨ inputIdx = 3 ∨
            inputIdx = 4 ∨ inputIdx = 5 ∨ inputIdx = 6 ∨ inputIdx = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he : encodeScriptNum (Int.ofNat 0 + 1000) = p3FnId_1 :=
      encodeScriptNum_of_pos_bytes 1000 [0xe8, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [he]; exact p3FnLookup_1
  · have he : encodeScriptNum (Int.ofNat 1 + 1000) = p3FnId_0 :=
      encodeScriptNum_of_pos_bytes 1001 [0xe9, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [he]; exact p3FnLookup_0
  · have he : encodeScriptNum (Int.ofNat 2 + 1000) = p3FnId_91 :=
      encodeScriptNum_of_pos_bytes 1002 [0xea, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [he]; exact p3FnLookup_91
  · have he : encodeScriptNum (Int.ofNat 3 + 1000) = p3FnId_92 :=
      encodeScriptNum_of_pos_bytes 1003 [0xeb, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [he]; exact p3FnLookup_92
  · have he : encodeScriptNum (Int.ofNat 4 + 1000) = p3FnId_93 :=
      encodeScriptNum_of_pos_bytes 1004 [0xec, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [he]; exact p3FnLookup_93
  · have he : encodeScriptNum (Int.ofNat 5 + 1000) = p3FnId_94 :=
      encodeScriptNum_of_pos_bytes 1005 [0xed, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [he]; exact p3FnLookup_94
  · have he : encodeScriptNum (Int.ofNat 6 + 1000) = p3FnId_95 :=
      encodeScriptNum_of_pos_bytes 1006 [0xee, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [he]; exact p3FnLookup_95
  · have he : encodeScriptNum (Int.ofNat 7 + 1000) = p3FnId_90 :=
      encodeScriptNum_of_pos_bytes 1007 [0xef, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [he]; exact p3FnLookup_90

/-- **100% Certified 8-Input `blob1.hex` Install + Pinning + Dispatch (`398` steps):**
    Installs all 102 `OP_DEFINE`s (`306` steps), verifies `TXINPUTCOUNT = 8` and all 8 UTXO locking
    scripts equal `plonky3D28_R` (`87` steps), and invokes `1000 + inputIdx` (`5` steps). -/
theorem plonky3D28_blob1_dispatch (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk alt : List ByteArray) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (fn0 : List (ByteArray × ByteArray)) (roleOps : Array Opcode)
    (hN8 : tx.inputs.size = 8) (hSrc8 : tx.sourceOutputs.size = 8) (hidx : inputIdx < 8)
    (hAllR : ∀ k : Nat, (hk : k < 8) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = plonky3D28_R)
    (hdisj : ∀ id ∈ plonky3D28_defPairs.map Prod.fst, fnLookup fn0 id = none)
    (hdecRole : decodeBytecode (p3ExpectedRoleBody inputIdx) = some roleOps) :
    RunsTo 398
      { ops := plonky3D28_blob1_ops, ip := 0, codeSep := 0, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn0, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := alt,
        controlStack := .callFrame plonky3D28_blob1_ops 328 0 :: ctrl,
        fnTable := plonky3D28_fnTable ++ fn0, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
  have hInst := plonky3D28_blob1_install_table tx inputIdx cfg hcfg sk alt ctrl hact fn0 hdisj
  have hUidx : tx.sourceOutputs[inputIdx]? = some (tx.sourceOutputs[inputIdx]'(by omega)) :=
    Array.getElem?_eq_getElem (by omega)
  have hLidx : (tx.sourceOutputs[inputIdx]'(by omega)).lockingBytecode = plonky3D28_R := hAllR inputIdx hidx
  have hRSz : plonky3D28_R.size ≤ 10000 := by rw [plonky3D28_R_size]; decide
  apply rt_cast_cost (by decide : 306 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (10 * (7 + 1) + (1 + (1 + (1 + (1 + 1)))))))))))) = 398)
  apply runsTo_trans hInst
  apply rt_smallInt 8 hact (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 0 (by decide))
  apply rt_txInputCount hact (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 1 (by decide))
  rw [hN8]
  apply rt_numEqVerify hcfg hact (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 2 (by decide)) (fitsNum_small 8 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_inputIndex hact (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 3 (by decide))
  apply rt_utxoBytecode hcfg hact (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 4 (by decide)) (fitsNum_small inputIdx (by omega)) hUidx (by rw [hLidx]; exact hRSz)
  rw [hLidx]
  apply rt_smallInt 7 hact (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 5 (by decide))
  have hbeg := runsTo_begin
    { ops := plonky3D28_blob1_ops, ip := 312, codeSep := 0,
      stack := encodeScriptNum 7 :: plonky3D28_R :: sk, altStack := alt,
      controlStack := ctrl, fnTable := plonky3D28_fnTable ++ fn0,
      tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
    rfl hact (by dsimp; rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 6 (by decide))
  apply runsTo_trans hbeg
  dsimp only
  have hloop := p3_blob1_pin_loop_fwd tx inputIdx cfg hcfg sk alt ctrl hact (plonky3D28_fnTable ++ fn0) hSrc8 hAllR 7 (by decide)
  apply runsTo_trans hloop
  apply rt_2drop hact (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 17 (by decide))
  apply rt_inputIndex hact (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 18 (by decide))
  apply rt_push (.direct 2) (ByteArray.mk #[0xe8, 0x03]) hcfg hact (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 19 (by decide)) (by decide) (by decide)
  rw [p3_enc_1000]
  apply rt_add hcfg hact (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 20 (by decide)) (fitsNum_small inputIdx (by omega)) (fitsNum_small 1000 (by decide))
    (by have : Int.ofNat inputIdx + Int.ofNat 1000 = Int.ofNat (inputIdx + 1000) := by simp only [Int.ofNat_eq_coe]; omega
        rw [this]; exact fitsNum_small (inputIdx + 1000) (by omega))
  have hlk : fnLookup (plonky3D28_fnTable ++ fn0) (encodeScriptNum (Int.ofNat inputIdx + Int.ofNat 1000)) =
      some (p3ExpectedRoleBody inputIdx) :=
    fnLookup_append_some (p3_role_id_lookup inputIdx hidx)
  apply runsTo_step_eq _ _ .opInvoke rfl (by dsimp; rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 21 (by decide))
  unfold stepOne stepActive
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlk, hdecRole]

/-- **End-to-End 8-Input Dispatch Theorem (`414` steps):**
    From `ip = 0` of `R.hex` on ANY of the 8 inputs (`inputIdx < 8`), executes `R.hex` (`16` steps),
    installs all 102 `OP_DEFINE`s of `blob1.hex` (`306` steps), verifies the 8-input covenant (`87` steps),
    and enters `p3ExpectedRoleBody inputIdx` (`5` steps) with exact `fnTable` and call stack! -/
theorem plonky3D28_R_e2e_dispatch (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray) (roleOps : Array Opcode)
    (hN8 : tx.inputs.size = 8) (hSrc8 : tx.sourceOutputs.size = 8) (hidx : inputIdx < 8)
    (hAllR : ∀ k : Nat, (hk : k < 8) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = plonky3D28_R)
    (u1Tail : ByteArray)
    (hU1 : (tx.inputs[1]'(by omega)).unlockingBytecode =
      ByteArray.mk #[0x4d, 0xba, 0x1f] ++ plonky3D28_blob1 ++ u1Tail)
    (hU1Sz : (tx.inputs[1]'(by omega)).unlockingBytecode.size ≤ 10000)
    (hdecRole : decodeBytecode (p3ExpectedRoleBody inputIdx) = some roleOps) :
    RunsTo 414
      { ops := plonky3D28_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [
          .callFrame plonky3D28_blob1_ops 328 0,
          .callFrame plonky3D28_R_ops 16 0
        ],
        fnTable := plonky3D28_fnTable ++ [(ByteArray.mk #[0x81], plonky3D28_blob1)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
  have h1 := plonky3D28_R_run_to_blob1 tx inputIdx cfg hcfg sk u1Tail (by omega) hU1 hU1Sz
  have h2 := plonky3D28_blob1_dispatch tx inputIdx cfg hcfg sk []
    [.callFrame plonky3D28_R_ops 16 0] rfl [(ByteArray.mk #[0x81], plonky3D28_blob1)] roleOps
    hN8 hSrc8 hidx hAllR p3_blob1_defPairs_fresh_after_R hdecRole
  exact runsTo_trans h1 h2

/-! ## Section 5: Backward Soundness Extraction (`AcceptsTx` → Code Auth & 8-Input Covenant Pinning) -/

/-- **Unconditional `R.hex` Code-Blob Authentication Soundness:**
    For ANY accepted transaction whose Input 0 is locked by `plonky3D28_R`, Input 1 MUST exist,
    its unlocking bytecode MUST have length ≥ `8,125 B`, and `SHA256(u1[0..8125)) = plonky3D28_prefHash`! -/
theorem plonky3D28_R_auth_code (tx : Tx) (cfg : VmConfig) (fuel : Nat) (hcfg : OkCfg cfg)
    (hpos : 0 < tx.inputs.size)
    (hlock0 : ∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = plonky3D28_R)
    (hacc : AcceptsTx tx cfg fuel) :
    ∃ (inp1 : TxInput) (pref : ByteArray) (sk : List ByteArray) (fuel' : Nat),
      tx.inputs[1]? = some inp1 ∧
      8125 ≤ inp1.unlockingBytecode.size ∧
      checkItemLen cfg inp1.unlockingBytecode = none ∧
      inp1.unlockingBytecode.extract 0 8125 = pref ∧
      Sha256.sha256 pref = plonky3D28_prefHash ∧
      (runLoop fuel'
        { ops := plonky3D28_R_ops, ip := 9, codeSep := 0,
          stack := pref :: sk, altStack := [], controlStack := [], fnTable := [],
          tx := tx, inputIndex := 0, cfg := cfg, error := none }).error = none := by
  have hIn0 := hacc.2 0 hpos
  unfold InputAccepts evalInput at hIn0
  have hsrc0 : 0 < tx.sourceOutputs.size := by rw [← hacc.1]; exact hpos
  have hu0 : tx.sourceOutputs[0]? = some (tx.sourceOutputs[0]'hsrc0) := Array.getElem?_eq_getElem hsrc0
  have hi0 : tx.inputs[0]? = some (tx.inputs[0]'hpos) := Array.getElem?_eq_getElem hpos
  rw [hi0, hu0] at hIn0
  simp only [hlock0 hsrc0] at hIn0
  cases hdecU : decodeBytecode (tx.inputs[0]'hpos).unlockingBytecode with
  | none => simp [hdecU] at hIn0
  | some uOps =>
    simp only [hdecU] at hIn0
    by_cases hpush : cfg.requirePushOnlyUnlocking && !allPushOnly uOps
    · simp [hpush] at hIn0
    · simp only [hpush, Bool.false_eq_true, ↓reduceIte] at hIn0
      cases hu : evalOps uOps [] tx 0 cfg fuel with | mk _ _ _ sk _ _ _ _ _ _ err =>
      simp only [hu] at hIn0
      cases err with
      | some _ => simp at hIn0
      | none =>
        have hNotP2sh : isP2SH32 plonky3D28_R = none := by decide
        simp only [hNotP2sh, evalScript, plonky3D28_decode_R] at hIn0
        have hok : (runLoop fuel
            { ops := plonky3D28_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
              controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }).error = none := by
          cases herr : (evalOps plonky3D28_R_ops sk tx 0 cfg fuel).error with
          | none => exact herr
          | some _ => rw [herr] at hIn0; simp [herr] at hIn0
        -- Step 0: OP_1
        obtain ⟨f1, _, h1⟩ := runLoop_step_of_ok hok rfl (by decide : 0 < plonky3D28_R_ops.size)
        rw [h1] at hok; clear h1
        have hs0 : stepOne
            { ops := plonky3D28_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
              controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
            (.opSmallInt 1) =
            { ops := plonky3D28_R_ops, ip := 1, codeSep := 0, stack := encodeScriptNum 1 :: sk, altStack := [],
              controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
          unfold stepOne stepActive; simp [executionIsActive]
        change (runLoop f1 (stepOne _ (.opSmallInt 1))).error = none at hok
        rw [hs0] at hok
        -- Step 1: OP_INPUTBYTECODE
        obtain ⟨f2, _, h2⟩ := runLoop_step_of_ok hok rfl (by decide : 1 < plonky3D28_R_ops.size)
        rw [h2] at hok; clear h2
        change (runLoop f2 (stepOne _ .opInputBytecode)).error = none at hok
        have hd1 : decodeNum cfg (encodeScriptNum 1) = .ok 1 :=
          decodeNum_okCfg_encode hcfg (fitsNum_small 1 (by decide))
        cases hIn1 : tx.inputs[1]? with
        | none =>
          have hs1 : stepOne
              { ops := plonky3D28_R_ops, ip := 1, codeSep := 0, stack := encodeScriptNum 1 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              .opInputBytecode =
              fail { ops := plonky3D28_R_ops, ip := 1, codeSep := 0, stack := encodeScriptNum 1 :: sk, altStack := [],
                     controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .invalidInputIndex := by
            unfold stepOne stepActive; simp [executionIsActive, hd1, hIn1]
          rw [hs1, runLoop_error f2 _ .invalidInputIndex rfl] at hok; simp [fail] at hok
        | some inp1 =>
          let u1 := inp1.unlockingBytecode
          cases hchkU1 : checkItemLen cfg u1 with
          | some errU1 =>
            have hs1 : stepOne
                { ops := plonky3D28_R_ops, ip := 1, codeSep := 0, stack := encodeScriptNum 1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                .opInputBytecode =
                fail { ops := plonky3D28_R_ops, ip := 1, codeSep := 0, stack := encodeScriptNum 1 :: sk, altStack := [],
                       controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } errU1 := by
              unfold stepOne stepActive; simp [executionIsActive, hd1, hIn1, pushChecked, u1, hchkU1]
            rw [hs1, runLoop_error f2 _ errU1 rfl] at hok; simp [fail] at hok
          | none =>
            have hs1 : stepOne
                { ops := plonky3D28_R_ops, ip := 1, codeSep := 0, stack := encodeScriptNum 1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                .opInputBytecode =
                { ops := plonky3D28_R_ops, ip := 2, codeSep := 0, stack := u1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
              unfold stepOne stepActive; simp [executionIsActive, hd1, hIn1, pushChecked, u1, hchkU1]
            rw [hs1] at hok
            -- Step 2: PUSH 8125
            obtain ⟨f3, _, h3⟩ := runLoop_step_of_ok hok rfl (by decide : 2 < plonky3D28_R_ops.size)
            rw [h3] at hok; clear h3
            have hs2 : stepOne
                { ops := plonky3D28_R_ops, ip := 2, codeSep := 0, stack := u1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                (.push (.direct 2) (ByteArray.mk #[0xbd, 0x1f])) =
                { ops := plonky3D28_R_ops, ip := 3, codeSep := 0,
                  stack := encodeScriptNum 8125 :: u1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
              unfold stepOne stepActive
              simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                         show cfg.requireMinimalEncoding = true from hcfg.1]
              have h8125 : ByteArray.mk #[0xbd, 0x1f] = encodeScriptNum 8125 := p3_enc_8125
              rw [← h8125]
              exact pushChecked_okCfg hcfg (by decide) _
            change (runLoop f3 (stepOne _ (.push (.direct 2) (ByteArray.mk #[0xbd, 0x1f])))).error = none at hok
            rw [hs2] at hok
            -- Step 3: OP_SPLIT
            obtain ⟨f4, _, h4⟩ := runLoop_step_of_ok hok rfl (by decide : 3 < plonky3D28_R_ops.size)
            rw [h4] at hok; clear h4
            change (runLoop f4 (stepOne _ .opSplit)).error = none at hok
            have hd8125 : decodeNum cfg (encodeScriptNum 8125) = .ok 8125 :=
              decodeNum_okCfg_encode hcfg (fitsNum_small 8125 (by decide))
            have hnn8125 : ¬ ((8125 : Int) < 0) := by decide
            by_cases hgt : 8125 > u1.size
            · have hgtI : (u1.size : Int) < 8125 := by omega
              have hs3 : stepOne
                  { ops := plonky3D28_R_ops, ip := 3, codeSep := 0,
                    stack := encodeScriptNum 8125 :: u1 :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                  .opSplit =
                  fail { ops := plonky3D28_R_ops, ip := 3, codeSep := 0,
                         stack := encodeScriptNum 8125 :: u1 :: sk, altStack := [],
                         controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .invalidSplitIndex := by
                unfold stepOne stepActive; simp [executionIsActive, hd8125, hnn8125, hgtI]; intro hle; omega
              rw [hs3, runLoop_error f4 _ .invalidSplitIndex rfl] at hok; simp [fail] at hok
            · have hle : 8125 ≤ u1.size := Nat.le_of_not_lt hgt
              have hngtI : ¬ ((u1.size : Int) < 8125) := by omega
              let pref := u1.extract 0 8125
              have hs3 : stepOne
                  { ops := plonky3D28_R_ops, ip := 3, codeSep := 0,
                    stack := encodeScriptNum 8125 :: u1 :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                  .opSplit =
                  { ops := plonky3D28_R_ops, ip := 4, codeSep := 0,
                    stack := u1.extract 8125 u1.size :: pref :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive; simp [executionIsActive, hd8125, hnn8125, hngtI, pref]; intro hlt; omega
              rw [hs3] at hok
              -- Step 4: OP_DROP
              obtain ⟨f5, _, h5⟩ := runLoop_step_of_ok hok rfl (by decide : 4 < plonky3D28_R_ops.size)
              rw [h5] at hok; clear h5
              have hs4 : stepOne
                  { ops := plonky3D28_R_ops, ip := 4, codeSep := 0,
                    stack := u1.extract 8125 u1.size :: pref :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                  .opDrop =
                  { ops := plonky3D28_R_ops, ip := 5, codeSep := 0, stack := pref :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive; simp [executionIsActive]
              change (runLoop f5 (stepOne _ .opDrop)).error = none at hok
              rw [hs4] at hok
              -- Step 5: OP_DUP
              obtain ⟨f6, _, h6⟩ := runLoop_step_of_ok hok rfl (by decide : 5 < plonky3D28_R_ops.size)
              rw [h6] at hok; clear h6
              have hs5 : stepOne
                  { ops := plonky3D28_R_ops, ip := 5, codeSep := 0, stack := pref :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                  .opDup =
                  { ops := plonky3D28_R_ops, ip := 6, codeSep := 0, stack := pref :: pref :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive; simp [executionIsActive]
              change (runLoop f6 (stepOne _ .opDup)).error = none at hok
              rw [hs5] at hok
              -- Step 6: OP_SHA256
              obtain ⟨f7, _, h7⟩ := runLoop_step_of_ok hok rfl (by decide : 6 < plonky3D28_R_ops.size)
              rw [h7] at hok; clear h7
              have hs6 : stepOne
                  { ops := plonky3D28_R_ops, ip := 6, codeSep := 0, stack := pref :: pref :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                  .opSha256 =
                  { ops := plonky3D28_R_ops, ip := 7, codeSep := 0, stack := Sha256.sha256 pref :: pref :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive; simp [executionIsActive]
              change (runLoop f7 (stepOne _ .opSha256)).error = none at hok
              rw [hs6] at hok
              -- Step 7: PUSH prefHash
              obtain ⟨f8, _, h8⟩ := runLoop_step_of_ok hok rfl (by decide : 7 < plonky3D28_R_ops.size)
              rw [h8] at hok; clear h8
              have hs7 : stepOne
                  { ops := plonky3D28_R_ops, ip := 7, codeSep := 0, stack := Sha256.sha256 pref :: pref :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                  (.push (.direct 32) plonky3D28_prefHash) =
                  { ops := plonky3D28_R_ops, ip := 8, codeSep := 0,
                    stack := plonky3D28_prefHash :: Sha256.sha256 pref :: pref :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive
                simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                           show cfg.requireMinimalEncoding = true from hcfg.1]
                exact pushChecked_okCfg hcfg (by decide) _
              change (runLoop f8 (stepOne _ (.push (.direct 32) plonky3D28_prefHash))).error = none at hok
              rw [hs7] at hok
              -- Step 8: OP_EQUALVERIFY
              obtain ⟨hHashEq, f9, _, h9⟩ := equalVerify_extract hok rfl rfl (by decide : 8 < plonky3D28_R_ops.size) rfl rfl
              rw [h9] at hok
              exact ⟨inp1, pref, sk, f9, rfl, hle, hchkU1, rfl, hHashEq, hok⟩

private theorem p3_runLoop_mono_of_ok : ∀ (fuel : Nat) (st : VmState),
    (runLoop fuel st).error = none → ∀ n : Nat, runLoop (fuel + n) st = runLoop fuel st := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hok n
    unfold runLoop at hok ⊢
    cases herr : st.error with
    | some e => simp [herr] at hok
    | none =>
      simp only [herr] at hok ⊢
      let st' := unwindFrames st (st.controlStack.length + 1)
      by_cases hlt : st'.ip < st'.ops.size
      · simp only [st', hlt, ↓reduceDIte, fail] at hok; cases hok
      · simp only [st', hlt, ↓reduceDIte]
  | succ f ih =>
    intro st hok n
    have hsucc : f + 1 + n = (f + n) + 1 := by omega
    rw [hsucc]
    unfold runLoop at hok ⊢
    cases herr : st.error with
    | some e => simp [herr] at hok
    | none =>
      simp only [herr] at hok ⊢
      let st' := unwindFrames st (st.controlStack.length + 1)
      by_cases hlt : st'.ip < st'.ops.size
      · simp only [st', hlt, ↓reduceDIte] at hok ⊢
        exact ih _ hok n
      · simp only [st', hlt, ↓reduceDIte]

private theorem p3_runLoop_of_runsTo_ok {c : Nat} {st1 st2 : VmState}
    (hrun : RunsTo c st1 st2) {fuel : Nat} (hok : (runLoop fuel st1).error = none) :
    ∃ fuel', runLoop fuel st1 = runLoop fuel' st2 := by
  by_cases hle : c ≤ fuel
  · refine ⟨fuel - c, ?_⟩
    have h := hrun (fuel - c)
    rw [Nat.add_sub_of_le hle] at h
    exact h
  · refine ⟨0, ?_⟩
    have h1 := p3_runLoop_mono_of_ok fuel st1 hok (c - fuel)
    have hsum : fuel + (c - fuel) = c + 0 := by omega
    rw [hsum, hrun 0] at h1
    exact h1.symm

private theorem p3_blob1_pin_loop_extract (tx : Tx) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray) (fn : List (ByteArray × ByteArray)) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (hSrc8 : tx.sourceOutputs.size = 8)
    (k : Nat) (hk : k < 8) (fuel : Nat)
    (hok : (runLoop fuel
      { ops := plonky3D28_blob1_ops, ip := 313, codeSep := 0,
        stack := encodeScriptNum (Int.ofNat k) :: plonky3D28_R :: sk, altStack := [],
        controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx,
        inputIndex := 0, cfg := cfg, error := none }).error = none) :
    ∀ j : Nat, j ≤ k → (hj : j < 8) → (tx.sourceOutputs[j]'(by omega)).lockingBytecode = plonky3D28_R := by
  have hact1 : executionIsActive (.loop 312 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hsz313 : 313 < plonky3D28_blob1_ops.size := by rw [p3_blob1_ops_size]; decide
  have hsz314 : 314 < plonky3D28_blob1_ops.size := by rw [p3_blob1_ops_size]; decide
  have hsz315 : 315 < plonky3D28_blob1_ops.size := by rw [p3_blob1_ops_size]; decide
  have hsz316 : 316 < plonky3D28_blob1_ops.size := by rw [p3_blob1_ops_size]; decide
  have hsz317 : 317 < plonky3D28_blob1_ops.size := by rw [p3_blob1_ops_size]; decide
  induction k generalizing fuel with
  | zero =>
    intro j hj _
    have rflj : j = 0 := by omega
    subst rflj
    have hU0 : tx.sourceOutputs[0]? = some (tx.sourceOutputs[0]'(by omega)) := Array.getElem?_eq_getElem (by omega)
    obtain ⟨f1, _, h1⟩ := runLoop_step_of_ok hok rfl hsz313
    rw [h1, p3_blob1_op_tail 7 (by decide)] at hok; clear h1
    have hstep0 : stepOne
        { ops := plonky3D28_blob1_ops, ip := 313, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat 0) :: plonky3D28_R :: sk, altStack := [],
          controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx,
          inputIndex := 0, cfg := cfg, error := none } .opDup =
        { ops := plonky3D28_blob1_ops, ip := 314, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (Int.ofNat 0) :: plonky3D28_R :: sk, altStack := [],
          controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx,
          inputIndex := 0, cfg := cfg, error := none } := by
      unfold stepOne stepActive; simp [hact1]
    change (runLoop f1 (stepOne _ .opDup)).error = none at hok
    rw [hstep0] at hok
    obtain ⟨f2, _, h2⟩ := runLoop_step_of_ok hok rfl hsz314
    rw [h2, p3_blob1_op_tail 8 (by decide)] at hok; clear h2
    change (runLoop f2 (stepOne _ .opUtxoBytecode)).error = none at hok
    have hd0 : decodeNum cfg (encodeScriptNum 0) = .ok 0 :=
      decodeNum_okCfg_encode hcfg (fitsNum_small 0 (by decide))
    have hnotNeg0 : ¬ ((0 : Int) < 0) := by decide
    let st314_0 : VmState :=
      { ops := plonky3D28_blob1_ops, ip := 314, codeSep := 0,
        stack := encodeScriptNum 0 :: encodeScriptNum 0 :: plonky3D28_R :: sk, altStack := [],
        controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx,
        inputIndex := 0, cfg := cfg, error := none }
    cases hchkU : checkItemLen cfg (tx.sourceOutputs[0]'(by omega)).lockingBytecode with
    | some errU =>
      have hs1 : stepOne st314_0 .opUtxoBytecode = fail st314_0 errU := by
        unfold stepOne stepActive
        simp only [st314_0, hact1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd0, hnotNeg0, Int.toNat_zero, hU0, pushChecked, hchkU]
      change (runLoop f2 (stepOne st314_0 .opUtxoBytecode)).error = none at hok
      rw [hs1, runLoop_error f2 _ errU rfl] at hok; simp [fail] at hok
    | none =>
      have hs1 : stepOne st314_0 .opUtxoBytecode =
          { ops := plonky3D28_blob1_ops, ip := 315, codeSep := 0,
            stack := (tx.sourceOutputs[0]'(by omega)).lockingBytecode :: encodeScriptNum 0 :: plonky3D28_R :: sk,
            altStack := [], controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx,
            inputIndex := 0, cfg := cfg, error := none } := by
        unfold stepOne stepActive
        simp only [st314_0, hact1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd0, hnotNeg0, Int.toNat_zero, hU0, pushChecked, hchkU]
      change (runLoop f2 (stepOne st314_0 .opUtxoBytecode)).error = none at hok
      rw [hs1] at hok
      obtain ⟨f3, _, h3⟩ := runLoop_step_of_ok hok rfl hsz315
      rw [h3, p3_blob1_op_tail 9 (by decide)] at hok; clear h3
      have hs2 : stepOne
          { ops := plonky3D28_blob1_ops, ip := 315, codeSep := 0,
            stack := (tx.sourceOutputs[0]'(by omega)).lockingBytecode :: encodeScriptNum 0 :: plonky3D28_R :: sk,
            altStack := [], controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx,
            inputIndex := 0, cfg := cfg, error := none } (.opSmallInt 2) =
          { ops := plonky3D28_blob1_ops, ip := 316, codeSep := 0,
            stack := encodeScriptNum 2 :: (tx.sourceOutputs[0]'(by omega)).lockingBytecode :: encodeScriptNum 0 :: plonky3D28_R :: sk,
            altStack := [], controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx,
            inputIndex := 0, cfg := cfg, error := none } := by
        unfold stepOne stepActive; simp [hact1]
      change (runLoop f3 (stepOne _ (.opSmallInt 2))).error = none at hok
      rw [hs2] at hok
      obtain ⟨f4, _, h4⟩ := runLoop_step_of_ok hok rfl hsz316
      rw [h4, p3_blob1_op_tail 10 (by decide)] at hok; clear h4
      have hd2 : decodeNum cfg (encodeScriptNum 2) = .ok 2 :=
        decodeNum_okCfg_encode hcfg (fitsNum_small 2 (by decide))
      have hs3 : stepOne
          { ops := plonky3D28_blob1_ops, ip := 316, codeSep := 0,
            stack := encodeScriptNum 2 :: (tx.sourceOutputs[0]'(by omega)).lockingBytecode :: encodeScriptNum 0 :: plonky3D28_R :: sk,
            altStack := [], controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx,
            inputIndex := 0, cfg := cfg, error := none } .opPick =
          { ops := plonky3D28_blob1_ops, ip := 317, codeSep := 0,
            stack := plonky3D28_R :: (tx.sourceOutputs[0]'(by omega)).lockingBytecode :: encodeScriptNum 0 :: plonky3D28_R :: sk,
            altStack := [], controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx,
            inputIndex := 0, cfg := cfg, error := none } := by
        unfold stepOne stepActive; simp [hact1, hd2]
      change (runLoop f4 (stepOne _ .opPick)).error = none at hok
      rw [hs3] at hok
      obtain ⟨hEq, _, _, _⟩ := equalVerify_extract hok rfl hact1 hsz317 (p3_blob1_op_tail 11 (by decide)) rfl
      exact hEq
  | succ m ih =>
    have hUm : tx.sourceOutputs[m + 1]? = some (tx.sourceOutputs[m + 1]'(by omega)) := Array.getElem?_eq_getElem (by omega)
    have hfitM1 : FitsNum (Int.ofNat (m + 1)) := fitsNum_small (m + 1) (by omega)
    have hfitM : FitsNum (Int.ofNat m) := fitsNum_small m (by omega)
    have hdM1 : decodeNum cfg (encodeScriptNum (Int.ofNat (m + 1))) = .ok (Int.ofNat (m + 1)) :=
      decodeNum_okCfg_encode hcfg hfitM1
    have hnotNeg : ¬ (Int.ofNat (m + 1) < 0) := Int.not_lt.mpr (Int.ofNat_nonneg _)
    have htoNat : (Int.ofNat (m + 1)).toNat = m + 1 := rfl
    obtain ⟨f1, _, h1⟩ := runLoop_step_of_ok hok rfl hsz313
    rw [h1, p3_blob1_op_tail 7 (by decide)] at hok; clear h1
    have hs0 : stepOne
        { ops := plonky3D28_blob1_ops, ip := 313, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat (m + 1)) :: plonky3D28_R :: sk, altStack := [],
          controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx,
          inputIndex := 0, cfg := cfg, error := none } .opDup =
        { ops := plonky3D28_blob1_ops, ip := 314, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat (m + 1)) :: encodeScriptNum (Int.ofNat (m + 1)) :: plonky3D28_R :: sk,
          altStack := [], controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx,
          inputIndex := 0, cfg := cfg, error := none } := by
      unfold stepOne stepActive; simp [hact1]
    change (runLoop f1 (stepOne _ .opDup)).error = none at hok
    rw [hs0] at hok
    obtain ⟨f2, _, h2⟩ := runLoop_step_of_ok hok rfl hsz314
    rw [h2, p3_blob1_op_tail 8 (by decide)] at hok; clear h2
    change (runLoop f2 (stepOne _ .opUtxoBytecode)).error = none at hok
    let st314_m : VmState :=
      { ops := plonky3D28_blob1_ops, ip := 314, codeSep := 0,
        stack := encodeScriptNum (Int.ofNat (m + 1)) :: encodeScriptNum (Int.ofNat (m + 1)) :: plonky3D28_R :: sk,
        altStack := [], controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx,
        inputIndex := 0, cfg := cfg, error := none }
    cases hchkU : checkItemLen cfg (tx.sourceOutputs[m + 1]'(by omega)).lockingBytecode with
    | some errU =>
      have hs1 : stepOne st314_m .opUtxoBytecode = fail st314_m errU := by
        unfold stepOne stepActive
        simp only [st314_m, hact1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdM1, hnotNeg, htoNat, hUm, pushChecked, hchkU]
      change (runLoop f2 (stepOne st314_m .opUtxoBytecode)).error = none at hok
      rw [hs1, runLoop_error f2 _ errU rfl] at hok; simp [fail] at hok
    | none =>
      have hs1 : stepOne st314_m .opUtxoBytecode =
          { ops := plonky3D28_blob1_ops, ip := 315, codeSep := 0,
            stack := (tx.sourceOutputs[m + 1]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat (m + 1)) :: plonky3D28_R :: sk,
            altStack := [], controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx,
            inputIndex := 0, cfg := cfg, error := none } := by
        unfold stepOne stepActive
        simp only [st314_m, hact1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdM1, hnotNeg, htoNat, hUm, pushChecked, hchkU]
      change (runLoop f2 (stepOne st314_m .opUtxoBytecode)).error = none at hok
      rw [hs1] at hok
      obtain ⟨f3, _, h3⟩ := runLoop_step_of_ok hok rfl hsz315
      rw [h3, p3_blob1_op_tail 9 (by decide)] at hok; clear h3
      have hs2 : stepOne
          { ops := plonky3D28_blob1_ops, ip := 315, codeSep := 0,
            stack := (tx.sourceOutputs[m + 1]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat (m + 1)) :: plonky3D28_R :: sk,
            altStack := [], controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx,
            inputIndex := 0, cfg := cfg, error := none } (.opSmallInt 2) =
          { ops := plonky3D28_blob1_ops, ip := 316, codeSep := 0,
            stack := encodeScriptNum 2 :: (tx.sourceOutputs[m + 1]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat (m + 1)) :: plonky3D28_R :: sk,
            altStack := [], controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx,
            inputIndex := 0, cfg := cfg, error := none } := by
        unfold stepOne stepActive; simp [hact1]
      change (runLoop f3 (stepOne _ (.opSmallInt 2))).error = none at hok
      rw [hs2] at hok
      obtain ⟨f4, _, h4⟩ := runLoop_step_of_ok hok rfl hsz316
      rw [h4, p3_blob1_op_tail 10 (by decide)] at hok; clear h4
      have hd2 : decodeNum cfg (encodeScriptNum 2) = .ok 2 :=
        decodeNum_okCfg_encode hcfg (fitsNum_small 2 (by decide))
      have hs3 : stepOne
          { ops := plonky3D28_blob1_ops, ip := 316, codeSep := 0,
            stack := encodeScriptNum 2 :: (tx.sourceOutputs[m + 1]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat (m + 1)) :: plonky3D28_R :: sk,
            altStack := [], controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx,
            inputIndex := 0, cfg := cfg, error := none } .opPick =
          { ops := plonky3D28_blob1_ops, ip := 317, codeSep := 0,
            stack := plonky3D28_R :: (tx.sourceOutputs[m + 1]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat (m + 1)) :: plonky3D28_R :: sk,
            altStack := [], controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx,
            inputIndex := 0, cfg := cfg, error := none } := by
        unfold stepOne stepActive; simp [hact1, hd2]
      change (runLoop f4 (stepOne _ .opPick)).error = none at hok
      rw [hs3] at hok
      obtain ⟨hEqM1, f5, _, h5⟩ := equalVerify_extract hok rfl hact1 hsz317 (p3_blob1_op_tail 11 (by decide)) rfl
      rw [h5] at hok; clear h5
      -- Run steps 318..322 (5 steps) forward to ip = 313 with counter m!
      have hsubEq : Int.ofNat (m + 1) - 1 = Int.ofNat m := by simp only [Int.ofNat_eq_coe]; omega
      have h5steps : RunsTo 5
          { ops := plonky3D28_blob1_ops, ip := 318, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (m + 1)) :: plonky3D28_R :: sk, altStack := [],
            controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx, inputIndex := 0, cfg := cfg, error := none }
          { ops := plonky3D28_blob1_ops, ip := 313, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat m) :: plonky3D28_R :: sk, altStack := [],
            controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
        apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + 1))) = 5)
        apply rt_1sub hcfg hact1 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 12 (by decide)) hfitM1 (by rw [hsubEq]; exact hfitM)
        rw [hsubEq]
        apply rt_dup hact1 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 13 (by decide))
        apply rt_push .op0 ByteArray.empty hcfg hact1 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 14 (by decide)) (by decide) (by decide)
        have hltStep := step1_lt
          { ops := plonky3D28_blob1_ops, ip := 321, codeSep := 0,
            stack := encodeScriptNum 0 :: encodeScriptNum (Int.ofNat m) :: encodeScriptNum (Int.ofNat m) :: plonky3D28_R :: sk,
            altStack := [], controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx, inputIndex := 0, cfg := cfg, error := none }
          (Int.ofNat m) 0 (encodeScriptNum (Int.ofNat m) :: plonky3D28_R :: sk) rfl hcfg hact1
          (by dsimp; rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 15 (by decide)) hfitM (fitsNum_small 0 (by decide)) rfl
        apply runsTo_trans hltStep
        dsimp only
        have hltFalse : decide (Int.ofNat m < 0) = false := by simp
        rw [hltFalse]
        simpa only [] using runsTo_until_continue
          { ops := plonky3D28_blob1_ops, ip := 322, codeSep := 0,
            stack := encodeBool false :: encodeScriptNum (Int.ofNat m) :: plonky3D28_R :: sk,
            altStack := [], controlStack := .loop 312 false :: ctrl, fnTable := fn, tx := tx, inputIndex := 0, cfg := cfg, error := none }
          312 ctrl (encodeBool false) (encodeScriptNum (Int.ofNat m) :: plonky3D28_R :: sk)
          rfl hact (by dsimp; rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 16 (by decide)) rfl rfl (by decide)
      obtain ⟨fNext, hrunEq⟩ := p3_runLoop_of_runsTo_ok h5steps hok
      rw [hrunEq] at hok
      have hprev := ih (by omega) fNext hok
      intro j hj hj8
      by_cases hjm : j = m + 1
      · subst hjm; exact hEqM1
      · exact hprev j (by omega) hj8

/-- **End-to-End 8-Input Covenant Pinning & Code Authentication Soundness (`plonky3D28_R_e2e_pinning`):**
    Under SHA-256 second-preimage resistance at `plonky3D28_prefHash`, ANY accepted transaction
    (for arbitrary `fuel : Nat`) whose Input 0 is locked by `plonky3D28_R` MUST satisfy:
    - `tx.inputs.size = 8` and `tx.sourceOutputs.size = 8`
    - ALL 8 inputs `k ∈ 0..7` are locked by `plonky3D28_R`
    - Input 1's unlocking script begins with `0x4d 0xba 0x1f ++ plonky3D28_blob1` (authenticated
      by both `plonky3D28_prefHash` and `plonky3D28_codeHash`). -/
theorem plonky3D28_R_e2e_pinning (tx : Tx) (cfg : VmConfig) (fuel : Nat) (hcfg : OkCfg cfg)
    (hpos : 0 < tx.inputs.size)
    (hlock0 : ∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = plonky3D28_R)
    (hPreimg : ∀ x : ByteArray, Sha256.sha256 x = plonky3D28_prefHash →
      x = ByteArray.mk #[0x4d, 0xba, 0x1f] ++ plonky3D28_blob1)
    (hacc : AcceptsTx tx cfg fuel) :
    Plonky3D28CrossInputBinding tx plonky3D28_R plonky3D28_prefHash plonky3D28_codeHash := by
  obtain ⟨inp1, pref, _, _, hIn1, hU1Ge, hU1Chk, hPrefEq, hPrefHash, _⟩ :=
    plonky3D28_R_auth_code tx cfg fuel hcfg hpos hlock0 hacc
  have hPrefVal : pref = ByteArray.mk #[0x4d, 0xba, 0x1f] ++ plonky3D28_blob1 := hPreimg pref hPrefHash
  have hU1Decomp : inp1.unlockingBytecode =
      ByteArray.mk #[0x4d, 0xba, 0x1f] ++ plonky3D28_blob1 ++
      inp1.unlockingBytecode.extract 8125 inp1.unlockingBytecode.size := by
    rw [← hPrefVal, ← hPrefEq]
    apply ba_ext; apply Array.toList_inj.mp
    rw [ba_data_append, Array.toList_append,
        ba_data_extract _ 0 8125 (by omega),
        ba_data_extract _ 8125 inp1.unlockingBytecode.size (by omega),
        Array.toList_extract, Array.toList_extract,
        List.extract_eq_drop_take, List.extract_eq_drop_take,
        List.drop_zero, Nat.sub_zero]
    have hlen : inp1.unlockingBytecode.size - 8125 = (inp1.unlockingBytecode.data.toList.drop 8125).length := by
      simp [ByteArray.size]
    rw [hlen, List.take_length, List.take_append_drop]
  have hIn1Idx : 1 < tx.inputs.size := by
    apply Classical.byContradiction; intro hge
    have : tx.inputs[1]? = none := Array.getElem?_eq_none (by omega)
    rw [this] at hIn1; cases hIn1
  have hInp1Eq : tx.inputs[1]'hIn1Idx = inp1 := by
    have := Array.getElem?_eq_getElem hIn1Idx
    rw [hIn1] at this; exact Option.some.inj this.symm
  have hIn0 := hacc.2 0 hpos
  unfold InputAccepts evalInput at hIn0
  have hsrc0 : 0 < tx.sourceOutputs.size := by rw [← hacc.1]; exact hpos
  rw [Array.getElem?_eq_getElem hpos, Array.getElem?_eq_getElem hsrc0] at hIn0
  simp only [hlock0 hsrc0] at hIn0
  cases hdecU : decodeBytecode (tx.inputs[0]'hpos).unlockingBytecode with
  | none => simp [hdecU] at hIn0
  | some uOps =>
    simp only [hdecU] at hIn0
    by_cases hpush : cfg.requirePushOnlyUnlocking && !allPushOnly uOps
    · simp [hpush] at hIn0
    · simp only [hpush, Bool.false_eq_true, ↓reduceIte] at hIn0
      cases hu : evalOps uOps [] tx 0 cfg fuel with | mk _ _ _ sk0 _ _ _ _ _ _ err =>
      simp only [hu] at hIn0
      cases err with
      | some _ => simp at hIn0
      | none =>
        have hNotP2sh : isP2SH32 plonky3D28_R = none := by decide
        simp only [hNotP2sh, evalScript, plonky3D28_decode_R] at hIn0
        have hok : (runLoop fuel
            { ops := plonky3D28_R_ops, ip := 0, codeSep := 0, stack := sk0, altStack := [],
              controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }).error = none := by
          cases herr : (evalOps plonky3D28_R_ops sk0 tx 0 cfg fuel).error with
          | none => exact herr
          | some _ => rw [herr] at hIn0; simp [herr] at hIn0
        have hR16 := p3_R_run_to_blob_gen tx 0 cfg hcfg sk0
          (inp1.unlockingBytecode.extract 8125 inp1.unlockingBytecode.size)
          plonky3D28_blob1 plonky3D28_blob1_ops plonky3D28_blob1_size plonky3D28_sha256_pref plonky3D28_decode_blob1
          hIn1Idx (by rw [hInp1Eq]; exact hU1Decomp) (by rw [hInp1Eq]; exact hU1Chk)
        have hInst306 := plonky3D28_blob1_install_table tx 0 cfg hcfg sk0 []
          [.callFrame plonky3D28_R_ops 16 0] rfl [(ByteArray.mk #[0x81], plonky3D28_blob1)]
          p3_blob1_defPairs_fresh_after_R
        obtain ⟨f306, hrun322⟩ := p3_runLoop_of_runsTo_ok (runsTo_trans hR16 hInst306) hok
        rw [hrun322] at hok
        let fnAll := plonky3D28_fnTable ++ [(ByteArray.mk #[0x81], plonky3D28_blob1)]
        let ctrl0 : List ControlEntry := [.callFrame plonky3D28_R_ops 16 0]
        have hact0 : executionIsActive ctrl0 = true := rfl
        have h2s : RunsTo 2
            { ops := plonky3D28_blob1_ops, ip := 306, codeSep := 0, stack := sk0, altStack := [],
              controlStack := ctrl0, fnTable := fnAll, tx := tx, inputIndex := 0, cfg := cfg, error := none }
            { ops := plonky3D28_blob1_ops, ip := 308, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat tx.inputs.size) :: encodeScriptNum 8 :: sk0, altStack := [],
              controlStack := ctrl0, fnTable := fnAll, tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
          apply rt_cast_cost (by decide : 1 + 1 = 2)
          apply rt_smallInt 8 hact0 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 0 (by decide))
          simpa only [] using step1_txInputCount _ rfl hact0 (by dsimp; rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 1 (by decide))
        obtain ⟨f308, hrun2⟩ := p3_runLoop_of_runsTo_ok h2s hok
        rw [hrun2] at hok
        have hN8 : tx.inputs.size = 8 := by
          apply Classical.byContradiction; intro hne
          have hsz308 : 308 < plonky3D28_blob1_ops.size := by rw [p3_blob1_ops_size]; decide
          obtain ⟨f309, _, h309⟩ := runLoop_step_of_ok hok rfl hsz308
          rw [h309, p3_blob1_op_tail 2 (by decide)] at hok; clear h309
          change (runLoop f309 (stepOne _ .opNumEqualVerify)).error = none at hok
          have hd8 : decodeNum cfg (encodeScriptNum 8) = .ok 8 :=
            decodeNum_okCfg_encode hcfg (fitsNum_small 8 (by decide))
          let st308 : VmState :=
            { ops := plonky3D28_blob1_ops, ip := 308, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat tx.inputs.size) :: encodeScriptNum 8 :: sk0, altStack := [],
              controlStack := ctrl0, fnTable := fnAll, tx := tx, inputIndex := 0, cfg := cfg, error := none }
          cases hdecN : decodeNum cfg (encodeScriptNum (Int.ofNat tx.inputs.size)) with
          | error e =>
            have hs : stepOne st308 .opNumEqualVerify = fail st308 e := by
              unfold stepOne stepActive
              simp only [st308, hact0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd8, hdecN]
            change (runLoop f309 (stepOne st308 .opNumEqualVerify)).error = none at hok
            rw [hs, runLoop_error f309 _ e rfl] at hok; simp [fail] at hok
          | ok bv =>
            have hbv : bv = Int.ofNat tx.inputs.size := by
              unfold decodeNum at hdecN
              split at hdecN
              · cases hdecN
              · split at hdecN
                · cases hdecN
                · rw [decode_encode_id] at hdecN; exact (Except.ok.inj hdecN).symm
            subst hbv
            have hneq : ((8 : Int) == Int.ofNat tx.inputs.size) = false := by
              simp [Int.ofNat_eq_coe]; omega
            have hs : stepOne st308 .opNumEqualVerify = fail st308 .failedVerify := by
              unfold stepOne stepActive
              simp only [st308, hact0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd8, hdecN, hneq]
            change (runLoop f309 (stepOne st308 .opNumEqualVerify)).error = none at hok
            rw [hs, runLoop_error f309 _ .failedVerify rfl] at hok; simp [fail] at hok
        have hSrc8 : tx.sourceOutputs.size = 8 := by rw [← hacc.1, hN8]
        have h5s : RunsTo 5
            { ops := plonky3D28_blob1_ops, ip := 308, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat tx.inputs.size) :: encodeScriptNum 8 :: sk0, altStack := [],
              controlStack := ctrl0, fnTable := fnAll, tx := tx, inputIndex := 0, cfg := cfg, error := none }
            { ops := plonky3D28_blob1_ops, ip := 313, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat 7) :: plonky3D28_R :: sk0, altStack := [],
              controlStack := .loop 312 false :: ctrl0, fnTable := fnAll, tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
          rw [hN8]
          apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + 1))) = 5)
          apply rt_numEqVerify hcfg hact0 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 2 (by decide)) (fitsNum_small 8 (by decide)) (fitsNum_small 8 (by decide)) rfl
          apply rt_inputIndex hact0 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 3 (by decide))
          have hU0 : tx.sourceOutputs[0]? = some (tx.sourceOutputs[0]'hsrc0) := Array.getElem?_eq_getElem hsrc0
          apply rt_utxoBytecode hcfg hact0 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 4 (by decide)) (fitsNum_small 0 (by decide)) hU0
            (by rw [hlock0 hsrc0, plonky3D28_R_size]; decide)
          rw [hlock0 hsrc0]
          apply rt_smallInt 7 hact0 (by rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 5 (by decide))
          simpa only [] using runsTo_begin _ rfl hact0 (by dsimp; rw [p3_blob1_ops_size]; decide) (p3_blob1_op_tail 6 (by decide))
        obtain ⟨f313, hrun5⟩ := p3_runLoop_of_runsTo_ok h5s hok
        rw [hrun5] at hok
        have hAllR := p3_blob1_pin_loop_extract tx cfg hcfg sk0 fnAll ctrl0 hact0 hSrc8 7 (by decide) f313 hok
        have hHdr : inp1.unlockingBytecode.extract 0 3 = ByteArray.mk #[0x4d, 0xba, 0x1f] := by
          rw [hU1Decomp, show ByteArray.mk #[0x4d, 0xba, 0x1f] ++ plonky3D28_blob1 ++ inp1.unlockingBytecode.extract 8125 inp1.unlockingBytecode.size =
            ByteArray.mk #[0x4d, 0xba, 0x1f] ++ (plonky3D28_blob1 ++ inp1.unlockingBytecode.extract 8125 inp1.unlockingBytecode.size) by
            apply ba_ext; simp [ba_data_append, Array.append_assoc]]
          exact p3_ba_extract_append_left (ByteArray.mk #[0x4d, 0xba, 0x1f]) _ rfl
        have hCb : inp1.unlockingBytecode.extract 3 8125 = plonky3D28_blob1 := by
          have h1 := ba_extract_extract inp1.unlockingBytecode 0 8125 3 8122 (by omega) (by omega)
          rw [show 0 + 3 = 3 by omega, show 3 + 8122 = 8125 by omega, hPrefEq, hPrefVal] at h1
          have h2 : (ByteArray.mk #[0x4d, 0xba, 0x1f] ++ plonky3D28_blob1).size = 8125 := by
            rw [p3_ba_size_append, plonky3D28_blob1_size]; decide
          rw [← h1, ← h2]
          exact p3_ba_extract_append_right (ByteArray.mk #[0x4d, 0xba, 0x1f]) plonky3D28_blob1 rfl
        exact ⟨hN8, hSrc8, fun k hk => hAllR k (by omega) (by omega),
               inp1, plonky3D28_blob1, hIn1, hU1Ge, hHdr, hCb, plonky3D28_blob1_size,
               plonky3D28_sha256_pref, plonky3D28_sha256_blob1⟩

end CashVM.Plonky3D28Cert
