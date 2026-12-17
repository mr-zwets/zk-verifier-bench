import CashVM.MiniVmV2CertAir

/-!
# CashVM.MiniVmV2CertRoleCode

Direct zero-`sorry` Lean 4 bytecode certification of `mv2FnBody_61` (`ROLE_CODE`, 162 B, 117 ops,
1 `OP_BEGIN..OP_UNTIL` drain loop, 0 branches) extracted directly from shipped
`minivm-v2/code/blob1.hex` (Input 1):

1. Stack depth check (`DEPTH = 2`) and cross-input `aux48` size check (`48 B`)
2. Cross-input `READ_HEAD_SHARED` (`fn 54`) reading `shared` from Input 0 (`offset 7040/7043`)
3. Extracting `rZc = shared[344..512)` (`168 B`), `col = inp0[1824..2592)` (`768 B`),
   `next = inp0[2592..2856)` (`264 B`), `prog320 = inp0[101..421)` (`320 B`),
   `stateIn = inp0[34..66)` (`32 B`), `stateOut = inp0[66..98)` (`32 B`), `alpha = shared[680..704)` (`24 B`)
4. Evaluating the full universal 62-constraint 13-opcode `G1` zkVM AIR (`EVAL_AIR`, `fn 80`, 29,562 steps)
   and verifying `encodeEF3_24 airV = aux48[0..24)`
5. Extracting `z = shared[32..344)` (`312 B`), `r = shared[344..512)`, `rp = shared[512..680)`,
   `gamma = shared[704..728)`, `beta = shared[728..752)`, `eta = shared[752..776)`
6. Evaluating the WHIR `M_0 = 13` analytic weight & block-spread Libra mask polynomial
   (`EVAL_W0`, `fn 81`, 18,539 steps) and verifying `encodeEF3_24 w0V = aux48[24..48)`
7. Draining the 4-element stack cleanly (`OP_BEGIN OP_DROP OP_DEPTH OP_NOT OP_UNTIL`) and pushing `1`.

Advances direct certification from `81 / 83` to **`82 / 83`**!
**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**, **ZERO warnings**.
-/

namespace CashVM.MiniVmV2Spec

open CashVM CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert CashVM.WhirD13V2Spec

/-- **Complete mathematical specification of shipped `minivm-v2` `ROLE_CODE` (`mv2FnBody_61`, Input 1):**
    Verifies Input-0 framing of `shared` (`offset 7040/7043`), `col` (`768 B`), `next` (`264 B`),
    `prog320` (`320 B`), `stateIn` (`32 B`), `stateOut` (`32 B`), canonicality of every `EF3` / `F_p`
    witness input, and exact equality of `aux48[0..24)` with `encodeEF3_24 (evalMinivmAirSpec ...)`
    and `aux48[24..48)` with `encodeEF3_24 (evalMinivmW0V2Spec ...)`! -/
def MiniVmRoleCodeValidV2 (tx : Tx) (aux48 : ByteArray) : Prop :=
  aux48.size = 48 ∧
  ∃ inp0 : TxInput,
    tx.inputs[0]? = some inp0 ∧
    7043 ≤ inp0.unlockingBytecode.size ∧ inp0.unlockingBytecode.size ≤ 10000 ∧
    inp0.unlockingBytecode.extract 7040 7041 = ByteArray.mk #[0x4d] ∧
    let len2   := inp0.unlockingBytecode.extract 7041 7043
    let shared := inp0.unlockingBytecode.extract 7043 inp0.unlockingBytecode.size
    decodeNatLE len2.data.toList = shared.size ∧
    776 ≤ shared.size ∧
    let z        := shared.extract 32 344
    let r        := shared.extract 344 512
    let rp       := shared.extract 512 680
    let alB      := shared.extract 680 704
    let gm       := shared.extract 704 728
    let bt       := shared.extract 728 752
    let et       := shared.extract 752 776
    let col      := inp0.unlockingBytecode.extract 1824 2592
    let next     := inp0.unlockingBytecode.extract 2592 2856
    let prog320  := inp0.unlockingBytecode.extract 101 421
    let stateIn  := inp0.unlockingBytecode.extract 34 66
    let stateOut := inp0.unlockingBytecode.extract 66 98
    let alpha    := decodeEF3_24 alB
    alpha.canonical ∧
    (∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    (∀ i < 7,  (decodeEF3_24 (r.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    (∀ i < 7,  (decodeEF3_24 (rp.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    (∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    (∀ i < 11, (decodeEF3_24 (next.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    (∀ k < 32, FpCanon (readU64LEInt prog320 (64 + 8 * k))) ∧
    (∀ k < 4,  FpCanon (readU64LEInt stateIn (8 * k))) ∧
    (∀ k < 4,  FpCanon (readU64LEInt stateOut (8 * k))) ∧
    (decodeEF3_24 gm).canonical ∧ (decodeEF3_24 bt).canonical ∧ (decodeEF3_24 et).canonical ∧
    let airV := evalMinivmAirSpec (decodeEF3List r 7) (decodeEF3List col 32) (decodeEF3List next 11)
                  prog320 stateIn stateOut alpha
    let w0V  := evalMinivmW0V2Spec (decodeEF3List z 13) (decodeEF3List r 7) (decodeEF3List rp 7)
                  (decodeEF3_24 gm) (decodeEF3_24 bt) (decodeEF3_24 et)
    encodeEF3_24 airV = aux48.extract 0 24 ∧
    encodeEF3_24 w0V  = aux48.extract 24 48

end CashVM.MiniVmV2Spec

namespace CashVM.MiniVmV2Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec

/-! ## Section 1: Exact Shipped Bytecode Decoding (`mv2FnBody_61`, 162 B, 117 ops) -/

private def mv2Fn61_c0 : Array Opcode := #[
  .opDepth, .opSmallInt 2, .opNumEqualVerify, .opDepth, .opSmallInt 2, .opSub, .opPick, .opSize, .push (.direct 1) (ByteArray.mk #[0x30]), .opNumEqualVerify, .push (.direct 1) (ByteArray.mk #[0x36]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x58, 0x01]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSplit, .opDrop, .push .op0 ByteArray.empty, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0x20, 0x07]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .opSplit, .opDrop, .push .op0 ByteArray.empty, .opInputBytecode, .push (.direct 1) (ByteArray.mk #[0x65]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x40, 0x01]), .opSplit, .opDrop, .push .op0 ByteArray.empty, .opInputBytecode, .push (.direct 1) (ByteArray.mk #[0x22]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x40]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0xa8, 0x02]), .push (.direct 1) (ByteArray.mk #[0x17])]
private def mv2Fn61_b0 : List UInt8 := [0x74, 0x52, 0x9d, 0x74, 0x52, 0x94, 0x79, 0x82, 0x01, 0x30, 0x9d, 0x01, 0x36, 0x8a, 0x02, 0x58, 0x01, 0x7f, 0x77, 0x02, 0xa8, 0x00, 0x7f, 0x75, 0x00, 0xca, 0x02, 0x20, 0x07, 0x7f, 0x77, 0x02, 0x00, 0x03, 0x7f, 0x02, 0x08, 0x01, 0x7f, 0x75, 0x00, 0xca, 0x01, 0x65, 0x7f, 0x77, 0x02, 0x40, 0x01, 0x7f, 0x75, 0x00, 0xca, 0x01, 0x22, 0x7f, 0x77, 0x01, 0x40, 0x7f, 0x75, 0x01, 0x20, 0x7f, 0x56, 0x79, 0x02, 0xa8, 0x02, 0x01, 0x17]
private def mv2Fn61_c1 : Array Opcode := #[
  .opInvoke, .opSmallInt 7, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x50]), .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opEqualVerify, .opDup, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x38, 0x01]), .opSplit, .opDrop, .opSmallInt 1, .opPick, .push (.direct 2) (ByteArray.mk #[0x58, 0x01]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSplit, .opDrop, .opSmallInt 2, .opPick, .push (.direct 2) (ByteArray.mk #[0x00, 0x02]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSplit, .opDrop, .opSmallInt 3, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opSmallInt 4, .opPick, .push (.direct 2) (ByteArray.mk #[0xd8, 0x02]), .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opSmallInt 5, .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x17])]
private def mv2Fn61_b1 : List UInt8 := [0x8a, 0x57, 0x8a, 0x01, 0x50, 0x8a, 0x53, 0x8a, 0x52, 0x79, 0x01, 0x18, 0x7f, 0x75, 0x88, 0x76, 0x01, 0x20, 0x7f, 0x77, 0x02, 0x38, 0x01, 0x7f, 0x75, 0x51, 0x79, 0x02, 0x58, 0x01, 0x7f, 0x77, 0x02, 0xa8, 0x00, 0x7f, 0x75, 0x52, 0x79, 0x02, 0x00, 0x02, 0x7f, 0x77, 0x02, 0xa8, 0x00, 0x7f, 0x75, 0x53, 0x79, 0x02, 0xc0, 0x02, 0x01, 0x17, 0x8a, 0x54, 0x79, 0x02, 0xd8, 0x02, 0x01, 0x17, 0x8a, 0x55, 0x79, 0x02, 0xf0, 0x02, 0x01, 0x17]
private def mv2Fn61_c2 : Array Opcode := #[
  .opInvoke, .push (.direct 1) (ByteArray.mk #[0x51]), .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .opEqualVerify, .opBegin, .opDrop, .opDepth, .opNot, .opUntil, .opSmallInt 1]
private def mv2Fn61_b2 : List UInt8 := [0x8a, 0x01, 0x51, 0x8a, 0x53, 0x8a, 0x52, 0x79, 0x01, 0x18, 0x7f, 0x77, 0x88, 0x65, 0x75, 0x74, 0x91, 0x66, 0x51]
private def mv2Fn61_t0_0 : Array Opcode := mv2Fn61_c0 ++ mv2Fn61_c1
def mv2FnOps_61 : Array Opcode := mv2Fn61_t0_0 ++ mv2Fn61_c2

set_option maxRecDepth 80000 in
theorem decode_mv2FnBody_61 : decodeBytecode mv2FnBody_61 = some mv2FnOps_61 := by
  apply decode_of_chunks_eq mv2FnBody_61 mv2FnOps_61
    [mv2Fn61_b0, mv2Fn61_b1, mv2Fn61_b2]
    [mv2Fn61_c0, mv2Fn61_c1, mv2Fn61_c2]
  · decide
  · simp only [mv2Fn61_t0_0, mv2FnOps_61, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> decide

private theorem mv2Fn61_sz_c0 : mv2Fn61_c0.size = 50 := rfl
private theorem mv2Fn61_sz_c1 : mv2Fn61_c1.size = 50 := rfl
private theorem mv2Fn61_sz_c2 : mv2Fn61_c2.size = 17 := rfl
private theorem mv2Fn61_sz_mv2Fn61_t0_0 : mv2Fn61_t0_0.size = 100 := by simp [mv2Fn61_t0_0, Array.size_append, mv2Fn61_sz_c0, mv2Fn61_sz_c1]
private theorem mv2FnOps_61_size : mv2FnOps_61.size = 117 := by simp [mv2FnOps_61, Array.size_append, mv2Fn61_sz_mv2Fn61_t0_0, mv2Fn61_sz_c2]

private theorem mv2Fn61_op_c0 (i : Nat) (hi : i < 50) :
    mv2FnOps_61[i]'(by rw [mv2FnOps_61_size]; omega) = mv2Fn61_c0[i]'hi := by
  unfold mv2FnOps_61
  rw [Array.getElem_append_left (by rw [mv2Fn61_sz_mv2Fn61_t0_0]; omega)]
  unfold mv2Fn61_t0_0
  rw [Array.getElem_append_left (by rw [mv2Fn61_sz_c0]; omega)]
private theorem mv2Fn61_op_c1 (i : Nat) (hi : i < 50) :
    mv2FnOps_61[50 + i]'(by rw [mv2FnOps_61_size]; omega) = mv2Fn61_c1[i]'hi := by
  unfold mv2FnOps_61
  rw [Array.getElem_append_left (by rw [mv2Fn61_sz_mv2Fn61_t0_0]; omega)]
  unfold mv2Fn61_t0_0
  rw [Array.getElem_append_right (by rw [mv2Fn61_sz_c0]; omega)]
  simp only [mv2Fn61_sz_c0, show 50 + i - 50 = i by omega]
private theorem mv2Fn61_op_c2 (i : Nat) (hi : i < 17) :
    mv2FnOps_61[100 + i]'(by rw [mv2FnOps_61_size]; omega) = mv2Fn61_c2[i]'hi := by
  unfold mv2FnOps_61
  rw [Array.getElem_append_right (by rw [mv2Fn61_sz_mv2Fn61_t0_0]; omega)]
  simp only [mv2Fn61_sz_mv2Fn61_t0_0, show 100 + i - 100 = i by omega]


/-! ## Section 2: Constant Encodings & Drain Loop -/

private theorem rc_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem rc_enc_32 : ByteArray.mk #[0x20] = encodeScriptNum (Int.ofNat 32) :=
  (encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem rc_enc_34 : ByteArray.mk #[0x22] = encodeScriptNum (Int.ofNat 34) :=
  (encodeScriptNum_of_pos_bytes 34 [0x22] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem rc_enc_48 : ByteArray.mk #[0x30] = encodeScriptNum (Int.ofNat 48) :=
  (encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem rc_enc_64 : ByteArray.mk #[0x40] = encodeScriptNum (Int.ofNat 64) :=
  (encodeScriptNum_of_pos_bytes 64 [0x40] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem rc_enc_101 : ByteArray.mk #[0x65] = encodeScriptNum (Int.ofNat 101) :=
  (encodeScriptNum_of_pos_bytes 101 [0x65] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem rc_enc_168 : ByteArray.mk #[0xa8, 0x00] = encodeScriptNum (Int.ofNat 168) :=
  (encodeScriptNum_of_pos_bytes 168 [0xa8] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem rc_enc_264 : ByteArray.mk #[0x08, 0x01] = encodeScriptNum (Int.ofNat 264) :=
  (encodeScriptNum_of_pos_bytes 264 [0x08, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem rc_enc_312 : ByteArray.mk #[0x38, 0x01] = encodeScriptNum (Int.ofNat 312) :=
  (encodeScriptNum_of_pos_bytes 312 [0x38, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem rc_enc_320 : ByteArray.mk #[0x40, 0x01] = encodeScriptNum (Int.ofNat 320) :=
  (encodeScriptNum_of_pos_bytes 320 [0x40, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem rc_enc_344 : ByteArray.mk #[0x58, 0x01] = encodeScriptNum (Int.ofNat 344) :=
  (encodeScriptNum_of_pos_bytes 344 [0x58, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem rc_enc_512 : ByteArray.mk #[0x00, 0x02] = encodeScriptNum (Int.ofNat 512) :=
  (encodeScriptNum_of_pos_bytes 512 [0x00, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem rc_enc_680 : ByteArray.mk #[0xa8, 0x02] = encodeScriptNum (Int.ofNat 680) :=
  (encodeScriptNum_of_pos_bytes 680 [0xa8, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem rc_enc_704 : ByteArray.mk #[0xc0, 0x02] = encodeScriptNum (Int.ofNat 704) :=
  (encodeScriptNum_of_pos_bytes 704 [0xc0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem rc_enc_728 : ByteArray.mk #[0xd8, 0x02] = encodeScriptNum (Int.ofNat 728) :=
  (encodeScriptNum_of_pos_bytes 728 [0xd8, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem rc_enc_752 : ByteArray.mk #[0xf0, 0x02] = encodeScriptNum (Int.ofNat 752) :=
  (encodeScriptNum_of_pos_bytes 752 [0xf0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem rc_enc_768 : ByteArray.mk #[0x00, 0x03] = encodeScriptNum (Int.ofNat 768) :=
  (encodeScriptNum_of_pos_bytes 768 [0x00, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem rc_enc_1824 : ByteArray.mk #[0x20, 0x07] = encodeScriptNum (Int.ofNat 1824) :=
  (encodeScriptNum_of_pos_bytes 1824 [0x20, 0x07] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem rc_lk_small {fn : List (ByteArray × ByteArray)} (htbl : HasMiniVmV2Table fn)
    (n : Nat) (b : UInt8) (body : ByteArray)
    (he : encodeScriptNum (Int.ofNat n) = ByteArray.mk #[b])
    (hlk : fnLookup miniVmV2_fnTable (ByteArray.mk #[b]) = some body) :
    fnLookup fn (encodeScriptNum (Int.ofNat n)) = some body := by
  rw [he]; exact mv2FnLookup_of_hasTable htbl hlk

private theorem rc_enc_3 : encodeScriptNum (Int.ofNat 3) = ByteArray.mk #[0x03] :=
  encodeScriptNum_of_pos_bytes 3 [0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rc_enc_7 : encodeScriptNum (Int.ofNat 7) = ByteArray.mk #[0x07] :=
  encodeScriptNum_of_pos_bytes 7 [0x07] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rc_encodeNotInt_nat (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum 1 = ByteArray.mk #[1]
    exact encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by simp [BEq.beq]; omega
    have h2 : (m + 1 == 0) = false := by simp [BEq.beq]
    rw [h1, h2]; rfl

private theorem mv2_evalAir_canon (rL colL nextL : List EF3) (prog320 stateIn stateOut : ByteArray) (alpha : EF3) :
    (evalMinivmAirSpec rL colL nextL prog320 stateIn stateOut alpha).canonical := by
  unfold evalMinivmAirSpec; exact mv2_ef3_mul_canon _ _

private theorem mv2_evalW0_canon (z r rp : List EF3) (gm bt et : EF3) :
    (evalMinivmW0V2Spec z r rp gm bt et).canonical := by
  unfold evalMinivmW0V2Spec; exact mv2_ef3_add_canon _ _

private theorem mv2_fn61_drain_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (alt : List ByteArray)
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true) :
    ∀ (sk : List ByteArray),
      sk ≠ [] → sk.length ≤ 16 →
      RunsTo (4 * sk.length)
        { ops := mv2FnOps_61, ip := 112, codeSep := cs,
          stack := sk, altStack := alt, controlStack := .loop 111 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_61, ip := 116, codeSep := cs,
          stack := [], altStack := alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 111 false :: ctrl) = true := by simp [executionIsActive, hact]
  intro sk; induction sk with
  | nil => intro hne; exact absurd rfl hne
  | cons a tl ih =>
    intro _ hle
    have hBody : RunsTo 3
        { ops := mv2FnOps_61, ip := 112, codeSep := cs,
          stack := a :: tl, altStack := alt, controlStack := .loop 111 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_61, ip := 115, codeSep := cs,
          stack := encodeBool (tl.length == 0) :: tl, altStack := alt,
          controlStack := .loop 111 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
      apply rt_drop hact1 (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c2 12 (by decide))
      apply rt_depth hact1 (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c2 13 (by decide))
      apply rt_not hcfg hact1 (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c2 14 (by decide)) (fitsNum_small tl.length (by simp only [List.length_cons] at hle; omega))
      rw [rc_encodeNotInt_nat tl.length]
      exact runsTo_refl _
    cases tl with
    | nil =>
      have hExit := runsTo_until_exit
        { ops := mv2FnOps_61, ip := 115, codeSep := cs,
          stack := encodeBool true :: [], altStack := alt,
          controlStack := .loop 111 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        111 ctrl (encodeBool true) [] rfl hact (by dsimp only; rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c2 15 (by decide)) rfl rfl rfl
      exact rt_cast_cost (by simp) (runsTo_trans hBody hExit)
    | cons b tl2 =>
      have hbf : ((b :: tl2).length == 0) = false := by simp [BEq.beq]
      rw [hbf] at hBody
      have hCont := runsTo_until_continue
        { ops := mv2FnOps_61, ip := 115, codeSep := cs,
          stack := encodeBool false :: b :: tl2, altStack := alt,
          controlStack := .loop 111 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        111 ctrl (encodeBool false) (b :: tl2) rfl hact (by dsimp only; rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c2 15 (by decide)) rfl rfl rfl
      have hRec := ih (List.cons_ne_nil b tl2) (by simp at hle ⊢; omega)
      exact rt_cast_cost (by simp; omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

/-! ## Section 3: Master Theorem `cert_mv2_fn61_ROLE_CODE` -/

private theorem rc_extract_size (b : ByteArray) (s e : Nat) (h1 : s ≤ e) (h2 : e ≤ b.size) :
    (b.extract s e).size = e - s := by
  rw [ba_size_extract b s e h1, Nat.min_eq_left h2]

private theorem rc_extract_tail_ge (b : ByteArray) (s k : Nat) (h : s + k ≤ b.size) :
    k ≤ (b.extract s b.size).size := by
  rw [ba_size_extract b s b.size (by omega), Nat.min_eq_left (Nat.le_refl _)]; omega

private theorem rc_extract_tail_head (b : ByteArray) (s k : Nat) (h : s + k ≤ b.size) :
    (b.extract s b.size).extract 0 k = b.extract s (s + k) := by
  have h1 := ba_extract_extract b s b.size 0 k (by omega) (by omega)
  simpa only [Nat.zero_add, Nat.add_zero] using h1

set_option maxHeartbeats 800000 in
/-- **Certified Shipped `mv2FnBody_61` (`ROLE_CODE`, 162 B, 117 ops, 1 loop, 0 branches):**
    Full Input-1 verifier of `minivm-v2`.
    Composes `fn 54` (`READ_HEAD_SHARED`), `fn 23` (`SLICE_24`), `fn 7` (`UNP_EF`),
    `fn 80` (`EVAL_AIR`), `fn 81` (`EVAL_W0`), and `fn 3` (`PK_EF`) to prove that whenever
    `MiniVmRoleCodeValidV2 tx aux48` holds, `mv2FnBody_61` runs to completion in exactly
    `48337` CashVM steps with output stack `[encodeScriptNum 1]`! -/
theorem cert_mv2_fn61_ROLE_CODE :
    FnSpec mv2FnOps_61 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 48337 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (aux48 codeBlob : ByteArray),
        MiniVmRoleCodeValidV2 tx aux48 ∧
        sin = [aux48, codeBlob] ∧
        sout = [encodeScriptNum 1]) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, aux48, codeBlob, hvalid, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  rcases hvalid with ⟨hauxSz, inp0, hin0, hge0, hle0, htag, hszEq, hshGe,
    halphaC, hzC, hrC, hrpC, hcolC, hnextC, hprogImmC, hsiC, hsoC, hgmC, hbtC, hetC, hairEq, hw0Eq⟩
  let u0       := inp0.unlockingBytecode
  let shared   := u0.extract 7043 u0.size
  let z        := shared.extract 32 344
  let r        := shared.extract 344 512
  let rp       := shared.extract 512 680
  let alB      := shared.extract 680 704
  let gm       := shared.extract 704 728
  let bt       := shared.extract 728 752
  let et       := shared.extract 752 776
  let col      := u0.extract 1824 2592
  let next     := u0.extract 2592 2856
  let prog320  := u0.extract 101 421
  let stateIn  := u0.extract 34 66
  let stateOut := u0.extract 66 98
  let alpha    := decodeEF3_24 alB
  let airV     := evalMinivmAirSpec (decodeEF3List r 7) (decodeEF3List col 32) (decodeEF3List next 11)
                    prog320 stateIn stateOut alpha
  let w0V      := evalMinivmW0V2Spec (decodeEF3List z 13) (decodeEF3List r 7) (decodeEF3List rp 7)
                    (decodeEF3_24 gm) (decodeEF3_24 bt) (decodeEF3_24 et)
  have hlk3  := rc_lk_small htbl 3 0x03 mv2FnBody_3 rc_enc_3 mv2FnLookup_3
  have hlk7  := rc_lk_small htbl 7 0x07 mv2FnBody_7 rc_enc_7 mv2FnLookup_7
  have hlk23 := mv2FnLookup_of_hasTable htbl mv2FnLookup_23
  have hlk54 := mv2FnLookup_of_hasTable htbl mv2FnLookup_54
  have hlk80 := mv2FnLookup_of_hasTable htbl mv2FnLookup_80
  have hlk81 := mv2FnLookup_of_hasTable htbl mv2FnLookup_81
  -- Extract / size identities
  have hu0Ge : 7043 ≤ u0.size := hge0
  have hu0Le : u0.size ≤ 10000 := hle0
  have hshSz : 776 ≤ shared.size := hshGe
  have hrSz : r.size = 168 := rc_extract_size shared 344 512 (by omega) (by omega)
  have hrpSz : rp.size = 168 := rc_extract_size shared 512 680 (by omega) (by omega)
  have hzSz : z.size = 312 := rc_extract_size shared 32 344 (by omega) (by omega)
  have halBSz : alB.size = 24 := rc_extract_size shared 680 704 (by omega) (by omega)
  have hgmSz : gm.size = 24 := rc_extract_size shared 704 728 (by omega) (by omega)
  have hbtSz : bt.size = 24 := rc_extract_size shared 728 752 (by omega) (by omega)
  have hetSz : et.size = 24 := rc_extract_size shared 752 776 (by omega) (by omega)
  have hcolSz : col.size = 768 := rc_extract_size u0 1824 2592 (by omega) (by omega)
  have hnextSz : next.size = 264 := rc_extract_size u0 2592 2856 (by omega) (by omega)
  have hprogSz : prog320.size = 320 := rc_extract_size u0 101 421 (by omega) (by omega)
  have hsiSz : stateIn.size = 32 := rc_extract_size u0 34 66 (by omega) (by omega)
  have hsoSz : stateOut.size = 32 := rc_extract_size u0 66 98 (by omega) (by omega)
  have hsh344Sz : 168 ≤ (shared.extract 344 shared.size).size := rc_extract_tail_ge shared 344 168 (by omega)
  have hsh344_r : (shared.extract 344 shared.size).extract 0 168 = r := rc_extract_tail_head shared 344 168 (by omega)
  have hsh512Sz : 168 ≤ (shared.extract 512 shared.size).size := rc_extract_tail_ge shared 512 168 (by omega)
  have hsh512_rp : (shared.extract 512 shared.size).extract 0 168 = rp := rc_extract_tail_head shared 512 168 (by omega)
  have hsh32Sz : 312 ≤ (shared.extract 32 shared.size).size := rc_extract_tail_ge shared 32 312 (by omega)
  have hsh32_z : (shared.extract 32 shared.size).extract 0 312 = z := rc_extract_tail_head shared 32 312 (by omega)
  have hu1824Sz : 768 ≤ (u0.extract 1824 u0.size).size := rc_extract_tail_ge u0 1824 768 (by omega)
  have hu1824_col : (u0.extract 1824 u0.size).extract 0 768 = col := rc_extract_tail_head u0 1824 768 (by omega)
  have hu1824_tail : (u0.extract 1824 u0.size).extract 768 (u0.extract 1824 u0.size).size = u0.extract 2592 u0.size := by
    have hsz : (u0.extract 1824 u0.size).size = u0.size - 1824 := rc_extract_size u0 1824 u0.size (by omega) (Nat.le_refl _)
    rw [hsz]; have h := ba_extract_extract u0 1824 u0.size 768 (u0.size - 2592) (by omega) (by omega)
    rw [show 768 + (u0.size - 2592) = u0.size - 1824 by omega, show 1824 + 768 = 2592 by omega,
        show 2592 + (u0.size - 2592) = u0.size by omega] at h; exact h
  have hu2592Sz : 264 ≤ (u0.extract 2592 u0.size).size := rc_extract_tail_ge u0 2592 264 (by omega)
  have hu2592_next : (u0.extract 2592 u0.size).extract 0 264 = next := rc_extract_tail_head u0 2592 264 (by omega)
  have hu101Sz : 320 ≤ (u0.extract 101 u0.size).size := rc_extract_tail_ge u0 101 320 (by omega)
  have hu101_prog : (u0.extract 101 u0.size).extract 0 320 = prog320 := rc_extract_tail_head u0 101 320 (by omega)
  have hu34Sz : 64 ≤ (u0.extract 34 u0.size).size := rc_extract_tail_ge u0 34 64 (by omega)
  have hu34_64 : (u0.extract 34 u0.size).extract 0 64 = u0.extract 34 98 := rc_extract_tail_head u0 34 64 (by omega)
  have hu34_98Sz : (u0.extract 34 98).size = 64 := rc_extract_size u0 34 98 (by omega) (by omega)
  have hu34_si : (u0.extract 34 98).extract 0 32 = stateIn := by
    have h := ba_extract_extract u0 34 98 0 32 (by omega) (by omega); simpa using h
  have hu34_so : (u0.extract 34 98).extract 32 64 = stateOut := by
    have h := ba_extract_extract u0 34 98 32 32 (by omega) (by omega); simpa using h
  -- Phase 1: ips 0..63 (DEPTH/aux48 check, READ_HEAD_SHARED, EVAL_AIR, PK_EF, aux48[0..24] EQUALVERIFY)
  have hPart1 : RunsTo 29697
      { ops := mv2FnOps_61, ip := 0, codeSep := cs,
        stack := [aux48, codeBlob], altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_61, ip := 63, codeSep := cs,
        stack := [shared, aux48, aux48, codeBlob], altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 23 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 5 + (1 + (1 + 24 + (1 + (1 + 29562 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_depth hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 0 (by decide))
    apply rt_smallInt 2 hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 1 (by decide))
    apply rt_numEqVerify hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 2 (by decide)) (fitsNum_small 2 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_depth hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 3 (by decide))
    apply rt_smallInt 2 hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 4 (by decide))
    apply rt_sub hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 5 (by decide)) (fitsNum_small 2 (by decide)) (fitsNum_small 2 (by decide)) (fitsNum_small 0 (by decide))
    rw [show (Int.ofNat 2 - Int.ofNat 2 : Int) = Int.ofNat 0 by decide]
    apply rt_pick hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 6 (by decide)) (fitsNum_small 0 (by decide)) rfl
    apply rt_size hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 7 (by decide))
    have hauxDataSz : aux48.data.size = 48 := hauxSz
    rw [hauxDataSz]
    apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 8 (by decide)) (by decide) (by decide)
    rw [rc_enc_48]
    apply rt_numEqVerify hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 9 (by decide)) (fitsNum_small 48 (by decide)) (fitsNum_small 48 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x36]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 10 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn54_READ_HEAD_SHARED hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 11 (by decide)) hlk54 decode_mv2FnBody_54
      ⟨hcfg, htbl, rfl, rfl, rfl, inp0, u0.extract 7041 7043, shared, hin0, hle0, hge0, htag, rfl, rfl, hszEq, rfl⟩
    apply rt_push (.direct 2) (ByteArray.mk #[0x58, 0x01]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 12 (by decide)) (by decide) (by decide)
    rw [rc_enc_344]
    apply rt_split hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 13 (by decide)) (fitsNum_small 344 (by decide)) (by omega)
    apply rt_nip hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 14 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0xa8, 0x00]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 15 (by decide)) (by decide) (by decide)
    rw [rc_enc_168]
    apply rt_split hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 16 (by decide)) (fitsNum_small 168 (by decide)) hsh344Sz
    rw [hsh344_r]
    apply rt_drop hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 17 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 18 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_inputBytecode hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 19 (by decide)) (fitsNum_small 0 (by decide)) hin0 hle0
    apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x07]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 20 (by decide)) (by decide) (by decide)
    rw [rc_enc_1824]
    apply rt_split hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 21 (by decide)) (fitsNum_small 1824 (by decide)) (by omega)
    apply rt_nip hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 22 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x03]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 23 (by decide)) (by decide) (by decide)
    rw [rc_enc_768]
    apply rt_split hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 24 (by decide)) (fitsNum_small 768 (by decide)) hu1824Sz
    rw [hu1824_col, hu1824_tail]
    apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x01]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 25 (by decide)) (by decide) (by decide)
    rw [rc_enc_264]
    apply rt_split hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 26 (by decide)) (fitsNum_small 264 (by decide)) hu2592Sz
    rw [hu2592_next]
    apply rt_drop hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 27 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 28 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_inputBytecode hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 29 (by decide)) (fitsNum_small 0 (by decide)) hin0 hle0
    apply rt_push (.direct 1) (ByteArray.mk #[0x65]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 30 (by decide)) (by decide) (by decide)
    rw [rc_enc_101]
    apply rt_split hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 31 (by decide)) (fitsNum_small 101 (by decide)) (by omega)
    apply rt_nip hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 32 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0x40, 0x01]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 33 (by decide)) (by decide) (by decide)
    rw [rc_enc_320]
    apply rt_split hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 34 (by decide)) (fitsNum_small 320 (by decide)) hu101Sz
    rw [hu101_prog]
    apply rt_drop hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 35 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 36 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_inputBytecode hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 37 (by decide)) (fitsNum_small 0 (by decide)) hin0 hle0
    apply rt_push (.direct 1) (ByteArray.mk #[0x22]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 38 (by decide)) (by decide) (by decide)
    rw [rc_enc_34]
    apply rt_split hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 39 (by decide)) (fitsNum_small 34 (by decide)) (by omega)
    apply rt_nip hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 40 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x40]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 41 (by decide)) (by decide) (by decide)
    rw [rc_enc_64]
    apply rt_split hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 42 (by decide)) (fitsNum_small 64 (by decide)) hu34Sz
    rw [hu34_64]
    apply rt_drop hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 43 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 44 (by decide)) (by decide) (by decide)
    rw [rc_enc_32]
    apply rt_split hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 45 (by decide)) (fitsNum_small 32 (by decide)) (by rw [hu34_98Sz]; decide)
    rw [hu34_98Sz, hu34_si, hu34_so]
    apply rt_smallInt 6 hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 46 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 47 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xa8, 0x02]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 48 (by decide)) (by decide) (by decide)
    rw [rc_enc_680]
    apply rt_push (.direct 1) (ByteArray.mk #[0x17]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c0 49 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_fn23_SLICE_24 hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 0 (by decide)) hlk23 decode_mv2FnBody_23
      ⟨hcfg, rfl, rfl, rfl, 680, shared, _, fitsNum_small 680 (by decide), by omega, rfl, rfl⟩
    apply rt_smallInt 7 hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 1 (by decide))
    apply rt_invoke cert_v2_fn5_UNP_EF hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 2 (by decide)) hlk7 decode_mv2FnBody_7
      ⟨hcfg, rfl, rfl, rfl, alB, _, halBSz, halphaC, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x50]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 3 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn80_EVAL_AIR hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 4 (by decide)) hlk80 decode_mv2FnBody_80
      ⟨hcfg, htbl, rfl, rfl, rfl, alpha, stateOut, stateIn, prog320, next, col, r, _,
       halphaC, hsoSz, hsiSz, hprogSz, hnextSz, hcolSz, hrSz, hcolC, hnextC, hrC, hprogImmC, hsiC, hsoC, rfl, rfl⟩
    apply rt_smallInt 3 hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 5 (by decide))
    apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 6 (by decide)) hlk3 decode_mv2FnBody_3
      ⟨hcfg, rfl, rfl, rfl, airV, _, mv2_evalAir_canon _ _ _ _ _ _ _, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 7 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 8 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 9 (by decide)) (by decide) (by decide)
    rw [rc_enc_24]
    apply rt_split hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 10 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
    apply rt_drop hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 11 (by decide))
    apply rt_eqVerify hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 12 (by decide)) (by exact hairEq)
    exact runsTo_refl _
  -- Phase 2: ips 63..111 (extract z, r, rp, gm, bt, et; EVAL_W0; PK_EF; aux48[24..48] EQUALVERIFY)
  have hPart2 : RunsTo 18622
      { ops := mv2FnOps_61, ip := 63, codeSep := cs,
        stack := [shared, aux48, aux48, codeBlob], altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_61, ip := 111, codeSep := cs,
        stack := [shared, aux48, aux48, codeBlob], altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 5 + (1 + (1 + (1 + (1 + (1 + 5 + (1 + (1 + (1 + (1 + (1 + 5 + (1 + (1 + 18539 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (0))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_dup hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 13 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 14 (by decide)) (by decide) (by decide)
    rw [rc_enc_32]
    apply rt_split hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 15 (by decide)) (fitsNum_small 32 (by decide)) (by omega)
    apply rt_nip hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 16 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0x38, 0x01]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 17 (by decide)) (by decide) (by decide)
    rw [rc_enc_312]
    apply rt_split hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 18 (by decide)) (fitsNum_small 312 (by decide)) hsh32Sz
    rw [hsh32_z]
    apply rt_drop hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 19 (by decide))
    apply rt_smallInt 1 hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 20 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 21 (by decide)) (fitsNum_small 1 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x58, 0x01]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 22 (by decide)) (by decide) (by decide)
    rw [rc_enc_344]
    apply rt_split hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 23 (by decide)) (fitsNum_small 344 (by decide)) (by omega)
    apply rt_nip hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 24 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0xa8, 0x00]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 25 (by decide)) (by decide) (by decide)
    rw [rc_enc_168]
    apply rt_split hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 26 (by decide)) (fitsNum_small 168 (by decide)) hsh344Sz
    rw [hsh344_r]
    apply rt_drop hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 27 (by decide))
    apply rt_smallInt 2 hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 28 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 29 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x02]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 30 (by decide)) (by decide) (by decide)
    rw [rc_enc_512]
    apply rt_split hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 31 (by decide)) (fitsNum_small 512 (by decide)) (by omega)
    apply rt_nip hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 32 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0xa8, 0x00]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 33 (by decide)) (by decide) (by decide)
    rw [rc_enc_168]
    apply rt_split hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 34 (by decide)) (fitsNum_small 168 (by decide)) hsh512Sz
    rw [hsh512_rp]
    apply rt_drop hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 35 (by decide))
    apply rt_smallInt 3 hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 36 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 37 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x02]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 38 (by decide)) (by decide) (by decide)
    rw [rc_enc_704]
    apply rt_push (.direct 1) (ByteArray.mk #[0x17]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 39 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_fn23_SLICE_24 hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 40 (by decide)) hlk23 decode_mv2FnBody_23
      ⟨hcfg, rfl, rfl, rfl, 704, shared, _, fitsNum_small 704 (by decide), by omega, rfl, rfl⟩
    apply rt_smallInt 4 hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 41 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 42 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xd8, 0x02]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 43 (by decide)) (by decide) (by decide)
    rw [rc_enc_728]
    apply rt_push (.direct 1) (ByteArray.mk #[0x17]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 44 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_fn23_SLICE_24 hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 45 (by decide)) hlk23 decode_mv2FnBody_23
      ⟨hcfg, rfl, rfl, rfl, 728, shared, _, fitsNum_small 728 (by decide), by omega, rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 46 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 47 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x02]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 48 (by decide)) (by decide) (by decide)
    rw [rc_enc_752]
    apply rt_push (.direct 1) (ByteArray.mk #[0x17]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c1 49 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_fn23_SLICE_24 hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c2 0 (by decide)) hlk23 decode_mv2FnBody_23
      ⟨hcfg, rfl, rfl, rfl, 752, shared, _, fitsNum_small 752 (by decide), by omega, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x51]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c2 1 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn81_EVAL_W0 hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c2 2 (by decide)) hlk81 decode_mv2FnBody_81
      ⟨hcfg, htbl, rfl, rfl, rfl, z, r, rp, gm, bt, et, _,
       hzSz, hrSz, hrpSz, hgmSz, hbtSz, hetSz, hzC, hrC, hrpC, hgmC, hbtC, hetC, rfl, rfl⟩
    apply rt_smallInt 3 hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c2 3 (by decide))
    apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c2 4 (by decide)) hlk3 decode_mv2FnBody_3
      ⟨hcfg, rfl, rfl, rfl, w0V, _, mv2_evalW0_canon _ _ _ _ _ _, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c2 5 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c2 6 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c2 7 (by decide)) (by decide) (by decide)
    rw [rc_enc_24]
    apply rt_split hcfg hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c2 8 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
    apply rt_nip hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c2 9 (by decide))
    rw [hauxSz]
    apply rt_eqVerify hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c2 10 (by decide)) (by exact hw0Eq)
    exact runsTo_refl _
  -- Phase 3: Drain 4 items & push 1 (ips 111..117)
  have hBegin := runsTo_begin
    { ops := mv2FnOps_61, ip := 111, codeSep := cs,
      stack := [shared, aux48, aux48, codeBlob], altStack := altOut, controlStack := ctrl,
      fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (by dsimp only; rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c2 11 (by decide))
  have hDrain := mv2_fn61_drain_loop tx idx cfg fnOut cs ctrl altOut hcfg hact [shared, aux48, aux48, codeBlob] (by simp) (by simp)
  have hEnd : RunsTo 1
      { ops := mv2FnOps_61, ip := 116, codeSep := cs,
        stack := [], altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_61, ip := 117, codeSep := cs,
        stack := [encodeScriptNum 1], altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 0) (by decide)
    apply rt_smallInt 1 hact (by rw [mv2FnOps_61_size]; omega) (mv2Fn61_op_c2 16 (by decide))
    exact runsTo_refl _
  rw [mv2FnOps_61_size]
  exact rt_cast_cost (by simp) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPart1 hPart2) hBegin) hDrain) hEnd)

end CashVM.MiniVmV2Cert
