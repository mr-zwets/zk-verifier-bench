import CashVM.HoareStep
import CashVM.WhirD13V2Spec
import CashVM.WhirD13V2CertAir
import CashVM.WhirD13V2CertW0

/-!
# CashVM.WhirD13V2CertRoleCode

Direct zero-`sorry` Lean 4 bytecode certification of `v2FnBody_61` (`ROLE_CODE`, 135 B, 98 ops,
1 `OP_BEGIN..OP_UNTIL` drain loop, 0 branches) extracted directly from shipped
`whir-m1-d13-v2/code/blob1.hex` (Input 1):

1. Stack depth check (`DEPTH = 2`) and cross-input `aux48` size check (`48 B`)
2. Cross-input `READ_HEAD_SHARED` (`fn 86`) reading `shared` from Input 0 (`offset 6676`)
3. Extracting `r = shared[344..512)` (`168 B`), `col = inp0[1436..2204)` (`768 B`),
   `nxt = inp0[2204..2492)` (`288 B`), `nf = inp0[1..33)` (`32 B`), `alpha = shared[680..704)` (`24 B`)
4. Evaluating the full 32-S-box 3-phase Poseidon2 AIR (`EVAL_AIR`, `fn 113`, 31,844 steps)
   and verifying `encodeEF3_24 airV = aux48[0..24)`
5. Extracting `z = shared[32..344)` (`312 B`), `r = shared[344..512)`, `rp = shared[512..680)`,
   `gamma = shared[704..728)`, `beta = shared[728..752)`, `eta = shared[752..776)`
6. Evaluating the WHIR `M_0 = 13` analytic weight & block-spread Libra mask polynomial
   (`EVAL_W0`, `fn 114`, 18,592 steps) and verifying `encodeEF3_24 w0V = aux48[24..48)`
7. Draining the 4-element stack cleanly (`OP_BEGIN OP_DROP OP_DEPTH OP_NOT OP_UNTIL`) and pushing `1`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**, **ZERO warnings**.
-/

/-! ## Section 0: Mathematical Specification (`CashVM.WhirD13V2Spec`) -/

namespace CashVM.WhirD13V2Spec

open CashVM
open CashVM.WhirLayer2
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert

/-- **Complete mathematical specification of `ROLE_CODE` (`v2FnBody_61`, Input 1):**
    Verifies Input-0 framing of `shared`, `col` (`768 B`), `nxt` (`288 B`), `nf` (`32 B`),
    canonicality of every `EF3` / `F_p` witness input, and exact equality of `aux48[0..24)`
    with `encodeEF3_24 (evalAirV2Spec ...)` and `aux48[24..48)` with `encodeEF3_24 (evalW0Spec ...)`! -/
def RoleCodeValid (tx : Tx) (aux48 : ByteArray) : Prop :=
  aux48.size = 48 ∧
  ∃ inp0 : TxInput,
    tx.inputs[0]? = some inp0 ∧
    6679 ≤ inp0.unlockingBytecode.size ∧ inp0.unlockingBytecode.size ≤ 10000 ∧
    inp0.unlockingBytecode.extract 6676 6677 = ByteArray.mk #[0x4d] ∧
    let len2 := inp0.unlockingBytecode.extract 6677 6679
    let shared := inp0.unlockingBytecode.extract 6679 inp0.unlockingBytecode.size
    decodeNatLE len2.data.toList = shared.size ∧
    776 ≤ shared.size ∧
    let z     := shared.extract 32 344
    let r     := shared.extract 344 512
    let rp    := shared.extract 512 680
    let alB   := shared.extract 680 704
    let gm    := shared.extract 704 728
    let bt    := shared.extract 728 752
    let et    := shared.extract 752 776
    let col   := inp0.unlockingBytecode.extract 1436 2204
    let nxt   := inp0.unlockingBytecode.extract 2204 2492
    let nf    := inp0.unlockingBytecode.extract 1 33
    let alpha := decodeEF3_24 alB
    alpha.canonical ∧
    (∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    (∀ i < 7,  (decodeEF3_24 (r.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    (∀ i < 7,  (decodeEF3_24 (rp.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    (∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    (∀ i < 12, (decodeEF3_24 (nxt.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    (∀ j < 4,  decodeNatLE (nf.extract (8 * j) (8 * (j + 1))).data.toList < CashVM.WhirD13V2Cert.PNat) ∧
    (decodeEF3_24 gm).canonical ∧ (decodeEF3_24 bt).canonical ∧ (decodeEF3_24 et).canonical ∧
    let rArr   := Array.ofFn (n := 7)  fun i => decodeEF3_24 (r.extract (24 * i.val) (24 * (i.val + 1)))
    let colArr := Array.ofFn (n := 32) fun i => decodeEF3_24 (col.extract (24 * i.val) (24 * (i.val + 1)))
    let nxtArr := Array.ofFn (n := 12) fun i => decodeEF3_24 (nxt.extract (24 * i.val) (24 * (i.val + 1)))
    let nfArr  := Array.ofFn (n := 4)  fun j => Int.ofNat (decodeNatLE (nf.extract (8 * j.val) (8 * (j.val + 1))).data.toList)
    let airV   := evalAirV2Spec rArr colArr nxtArr nfArr alpha
    let w0V    := evalW0Spec (decodeEF3List z 13) (decodeEF3List r 7) (decodeEF3List rp 7)
                    (decodeEF3_24 gm) (decodeEF3_24 bt) (decodeEF3_24 et)
    encodeEF3_24 airV = aux48.extract 0 24 ∧
    encodeEF3_24 w0V  = aux48.extract 24 48

end CashVM.WhirD13V2Spec

/-! ## Section 1: Chunked Bytecode Decoding & O(1) Indexing (`v2FnBody_61`) -/

namespace CashVM.WhirD13V2Cert

set_option maxRecDepth 2000

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes
open CashVM.WhirD13V2Spec

private def v2FnOps_61_c0 : Array Opcode := #[
  .opDepth, .opSmallInt 2, .opNumEqualVerify, .opDepth, .opSmallInt 2, .opSub,
  .opPick, .opSize, .push (.direct 1) (ByteArray.mk #[0x30]), .opNumEqualVerify,
  .push (.direct 1) (ByteArray.mk #[0x56]), .opInvoke,
  .push (.direct 2) (ByteArray.mk #[0x58, 0x01]), .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke,
  .push .op0 ByteArray.empty, .opInputBytecode,
  .push (.direct 2) (ByteArray.mk #[0x9c, 0x05]), .opSplit, .opNip,
  .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit,
  .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .opSplit, .opDrop,
  .push .op0 ByteArray.empty, .opInputBytecode,
  .opSmallInt 1, .opSplit, .opNip,
  .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opDrop,
  .opSmallInt 4, .opPick,
  .push (.direct 2) (ByteArray.mk #[0xa8, 0x02]), .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke,
  .opSmallInt 5, .opInvoke,
  .push (.direct 1) (ByteArray.mk #[0x71]), .opInvoke,
  .opSmallInt 2, .opInvoke,
  .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opEqualVerify
]

private def v2FnOps_61_c1 : Array Opcode := #[
  .opDup, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opNip,
  .push (.direct 2) (ByteArray.mk #[0x38, 0x01]), .opSplit, .opDrop,
  .opSmallInt 1, .opPick, .push (.direct 2) (ByteArray.mk #[0x58, 0x01]), .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke,
  .opSmallInt 2, .opPick, .push (.direct 2) (ByteArray.mk #[0x00, 0x02]), .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke,
  .opSmallInt 3, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke,
  .opSmallInt 4, .opPick, .push (.direct 2) (ByteArray.mk #[0xd8, 0x02]), .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke,
  .opSmallInt 5, .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke,
  .push (.direct 1) (ByteArray.mk #[0x72]), .opInvoke,
  .opSmallInt 2, .opInvoke,
  .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .opEqualVerify,
  .opBegin, .opDrop, .opDepth, .opNot, .opUntil, .opSmallInt 1
]

def v2FnOps_61 : Array Opcode := v2FnOps_61_c0 ++ v2FnOps_61_c1

private def fn61_b0 : List UInt8 := [
  0x74, 0x52, 0x9d, 0x74, 0x52, 0x94, 0x79, 0x82, 0x01, 0x30, 0x9d,
  0x01, 0x56, 0x8a,
  0x02, 0x58, 0x01, 0x01, 0x23, 0x8a,
  0x00, 0xca, 0x02, 0x9c, 0x05, 0x7f, 0x77, 0x02, 0x00, 0x03, 0x7f, 0x02, 0x20, 0x01, 0x7f, 0x75,
  0x00, 0xca, 0x51, 0x7f, 0x77, 0x01, 0x20, 0x7f, 0x75,
  0x54, 0x79, 0x02, 0xa8, 0x02, 0x01, 0x21, 0x8a,
  0x55, 0x8a, 0x01, 0x71, 0x8a, 0x52, 0x8a,
  0x52, 0x79, 0x01, 0x18, 0x7f, 0x75, 0x88
]

private def fn61_b1 : List UInt8 := [
  0x76, 0x01, 0x20, 0x7f, 0x77, 0x02, 0x38, 0x01, 0x7f, 0x75,
  0x51, 0x79, 0x02, 0x58, 0x01, 0x01, 0x23, 0x8a,
  0x52, 0x79, 0x02, 0x00, 0x02, 0x01, 0x23, 0x8a,
  0x53, 0x79, 0x02, 0xc0, 0x02, 0x01, 0x21, 0x8a,
  0x54, 0x79, 0x02, 0xd8, 0x02, 0x01, 0x21, 0x8a,
  0x55, 0x79, 0x02, 0xf0, 0x02, 0x01, 0x21, 0x8a,
  0x01, 0x72, 0x8a, 0x52, 0x8a,
  0x52, 0x79, 0x01, 0x18, 0x7f, 0x77, 0x88,
  0x65, 0x75, 0x74, 0x91, 0x66, 0x51
]

set_option maxRecDepth 20000 in
theorem decode_v2FnBody_61 : decodeBytecode v2FnBody_61 = some v2FnOps_61 := by
  apply decode_of_chunks_eq v2FnBody_61 v2FnOps_61 [fn61_b0, fn61_b1] [v2FnOps_61_c0, v2FnOps_61_c1]
  · decide
  · simp only [v2FnOps_61, Array.toList_append, List.map_cons, List.map_nil,
               List.flatten_cons, List.flatten_nil, List.append_nil]
  · refine ⟨rfl, fun i h1 _ => ?_⟩
    have hc : i = 0 ∨ i = 1 := by simp at h1; omega
    rcases hc with rfl | rfl <;> rfl
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)

theorem v2FnLookup_61 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x3d]) = some v2FnBody_61 := rfl

private theorem v2FnOps_61_size : v2FnOps_61.size = 98 := by
  simp only [v2FnOps_61, Array.size_append]; decide

private theorem ip61 (k : Nat) (hk : k < 98) : k < v2FnOps_61.size := by
  rw [v2FnOps_61_size]; exact hk

private theorem op61_c0 (i : Nat) (hi : i < 50) :
    v2FnOps_61[i]'(ip61 i (by omega)) = v2FnOps_61_c0[i]'hi := by
  unfold v2FnOps_61; exact Array.getElem_append_left hi

private theorem op61_c1 (i : Nat) (hi : i < 48) :
    v2FnOps_61[50 + i]'(ip61 (50 + i) (by omega)) = v2FnOps_61_c1[i]'hi := by
  unfold v2FnOps_61
  exact Eq.trans
    (Array.getElem_append_right (xs := v2FnOps_61_c0) (ys := v2FnOps_61_c1) (i := 50 + i) (by change 50 ≤ 50 + i; omega))
    (by simp only [show v2FnOps_61_c0.size = 50 from rfl, Nat.add_sub_cancel_left]; rfl)

/-! ## Section 2: Constant Encodings & Phase Lemmas -/

private theorem rc_enc_24 : encodeScriptNum (Int.ofNat 24) = ByteArray.mk #[0x18] :=
  encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rc_enc_32 : encodeScriptNum (Int.ofNat 32) = ByteArray.mk #[0x20] :=
  encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rc_enc_48 : encodeScriptNum (Int.ofNat 48) = ByteArray.mk #[0x30] :=
  encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rc_enc_288 : encodeScriptNum (Int.ofNat 288) = ByteArray.mk #[0x20, 0x01] :=
  encodeScriptNum_of_pos_bytes 288 [0x20, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rc_enc_312 : encodeScriptNum (Int.ofNat 312) = ByteArray.mk #[0x38, 0x01] :=
  encodeScriptNum_of_pos_bytes 312 [0x38, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rc_enc_344 : encodeScriptNum (Int.ofNat 344) = ByteArray.mk #[0x58, 0x01] :=
  encodeScriptNum_of_pos_bytes 344 [0x58, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rc_enc_512 : encodeScriptNum (Int.ofNat 512) = ByteArray.mk #[0x00, 0x02] :=
  encodeScriptNum_of_pos_bytes 512 [0x00, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rc_enc_680 : encodeScriptNum (Int.ofNat 680) = ByteArray.mk #[0xa8, 0x02] :=
  encodeScriptNum_of_pos_bytes 680 [0xa8, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rc_enc_704 : encodeScriptNum (Int.ofNat 704) = ByteArray.mk #[0xc0, 0x02] :=
  encodeScriptNum_of_pos_bytes 704 [0xc0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rc_enc_728 : encodeScriptNum (Int.ofNat 728) = ByteArray.mk #[0xd8, 0x02] :=
  encodeScriptNum_of_pos_bytes 728 [0xd8, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rc_enc_752 : encodeScriptNum (Int.ofNat 752) = ByteArray.mk #[0xf0, 0x02] :=
  encodeScriptNum_of_pos_bytes 752 [0xf0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rc_enc_768 : encodeScriptNum (Int.ofNat 768) = ByteArray.mk #[0x00, 0x03] :=
  encodeScriptNum_of_pos_bytes 768 [0x00, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rc_enc_1436 : encodeScriptNum (Int.ofNat 1436) = ByteArray.mk #[0x9c, 0x05] :=
  encodeScriptNum_of_pos_bytes 1436 [0x9c, 0x05] _ (by decide) (by decide) (by decide) (by decide) (by decide)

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

private theorem evalAirV2Spec_canonical (rArr colArr nxtArr : Array EF3) (nfArr : Array Int) (alpha : EF3) :
    (evalAirV2Spec rArr colArr nxtArr nfArr alpha).canonical := by
  unfold evalAirV2Spec
  exact EF3.add_canonical _ _

private theorem evalW0Spec_canonical (z r rp : List EF3) (gm bt et : EF3) :
    (evalW0Spec z r rp gm bt et).canonical := by
  unfold evalW0Spec
  exact EF3.add_canonical _ _

private theorem v2FnLookup_86_rc : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x56]) = some v2FnBody_86 := rfl
private theorem v2FnLookup_35_rc : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x23]) = some v2FnBody_35 := rfl
private theorem v2FnLookup_33_rc : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x21]) = some v2FnBody_33 := rfl
private theorem v2FnLookup_113_rc : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x71]) = some v2FnBody_113 := rfl
private theorem v2FnLookup_114_rc : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x72]) = some v2FnBody_114 := rfl

private theorem fn61_drain_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (alt : List ByteArray)
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true) :
    ∀ (sk : List ByteArray),
      sk ≠ [] → sk.length ≤ 16 →
      RunsTo (4 * sk.length)
        { ops := v2FnOps_61, ip := 93, codeSep := cs,
          stack := sk, altStack := alt, controlStack := .loop 92 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_61, ip := 97, codeSep := cs,
          stack := [], altStack := alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 92 false :: ctrl) = true := by simp [executionIsActive, hact]
  intro sk
  induction sk with
  | nil => intro hne; exact absurd rfl hne
  | cons a tl ih =>
    intro _ hle
    have hBody : RunsTo 3
        { ops := v2FnOps_61, ip := 93, codeSep := cs,
          stack := a :: tl, altStack := alt, controlStack := .loop 92 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_61, ip := 96, codeSep := cs,
          stack := encodeBool (tl.length == 0) :: tl, altStack := alt,
          controlStack := .loop 92 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
      apply rt_drop hact1 (ip61 93 (by decide)) (by rw [op61_c1 43 (by decide)]; rfl)
      apply rt_depth hact1 (ip61 94 (by decide)) (by rw [op61_c1 44 (by decide)]; rfl)
      apply rt_not hcfg hact1 (ip61 95 (by decide)) (by rw [op61_c1 45 (by decide)]; rfl)
        (fitsNum_small tl.length (by simp only [List.length_cons] at hle; omega))
      rw [rc_encodeNotInt_nat tl.length]
      exact runsTo_refl _
    cases tl with
    | nil =>
      have hExit := runsTo_until_exit
        { ops := v2FnOps_61, ip := 96, codeSep := cs,
          stack := encodeBool true :: [], altStack := alt,
          controlStack := .loop 92 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        92 ctrl (encodeBool true) [] rfl hact (ip61 96 (by decide)) (by rw [op61_c1 46 (by decide)]; rfl) rfl rfl rfl
      exact rt_cast_cost (by simp) (runsTo_trans hBody hExit)
    | cons b tl2 =>
      have hbf : ((b :: tl2).length == 0) = false := by simp [BEq.beq]
      rw [hbf] at hBody
      have hCont := runsTo_until_continue
        { ops := v2FnOps_61, ip := 96, codeSep := cs,
          stack := encodeBool false :: b :: tl2, altStack := alt,
          controlStack := .loop 92 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        92 ctrl (encodeBool false) (b :: tl2) rfl hact (ip61 96 (by decide)) (by rw [op61_c1 46 (by decide)]; rfl) rfl rfl rfl
      have hRec := ih (List.cons_ne_nil b tl2) (by simp at hle ⊢; omega)
      exact rt_cast_cost (by simp; omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

/-! ## Section 3: Master Theorem `cert_v2_fn61_ROLE_CODE` -/

/-- **Certified `v2FnBody_61` (`ROLE_CODE`, 135 B, 98 ops, 1 loop, 0 branches):**
    Full Input-1 verifier of `whir-m1-d13-v2`.
    Composes `fn 86` (`READ_HEAD_SHARED`), `fn 35` (`SLICE_168`), `fn 33` (`SLICE_24`),
    `fn 5` (`UNP_EF`), `fn 113` (`EVAL_AIR`), `fn 114` (`EVAL_W0`), and `fn 2` (`PK_EF`)
    to prove that whenever `RoleCodeValid tx aux48` holds, `v2FnBody_61` runs to completion in
    exactly `50,668` CashVM steps with output stack `[encodeScriptNum 1]` and unmodified
    `altStack` and `fnTable`! -/
theorem cert_v2_fn61_ROLE_CODE :
    FnSpec v2FnOps_61 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 50668 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (aux48 codeBlob : ByteArray),
        RoleCodeValid tx aux48 ∧
        sin = [aux48, codeBlob] ∧
        sout = [encodeScriptNum 1]) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, aux48, codeBlob, hvalid, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  rcases hvalid with ⟨hauxSz, inp0, hin0, hge0, hle0, htag, hszEq, hshGe,
    halphaC, hzC, hrC, hrpC, hcolC, hnxtC, hnfC, hgmC, hbtC, hetC, hairEq, hw0Eq⟩
  let u0 := inp0.unlockingBytecode
  let shared := u0.extract 6679 u0.size
  let z   := shared.extract 32 344
  let r   := shared.extract 344 512
  let rp  := shared.extract 512 680
  let alB := shared.extract 680 704
  let gm  := shared.extract 704 728
  let bt  := shared.extract 728 752
  let et  := shared.extract 752 776
  let col := u0.extract 1436 2204
  let nxt := u0.extract 2204 2492
  let nf  := u0.extract 1 33
  have hge0' : 6679 ≤ u0.size := hge0
  have hle0' : u0.size ≤ 10000 := hle0
  have hshGe' : 776 ≤ shared.size := hshGe
  have hlk86  := v2FnLookup_of_hasTable htbl v2FnLookup_86_rc
  have hlk35  := v2FnLookup_of_hasTable htbl v2FnLookup_35_rc
  have hlk33  := v2FnLookup_of_hasTable htbl v2FnLookup_33_rc
  have hlk5   := v2FnLookup_of_hasTable htbl v2FnLookup_5
  have hlk2   := v2FnLookup_of_hasTable htbl v2FnLookup_2
  have hlk113 := v2FnLookup_of_hasTable htbl v2FnLookup_113_rc
  have hlk114 := v2FnLookup_of_hasTable htbl v2FnLookup_114_rc
  -- Exact extract size & slice lemmas
  have hu1436Sz : (u0.extract 1436 u0.size).size = u0.size - 1436 := by
    rw [ba_size_extract u0 1436 u0.size (by omega), Nat.min_self]
  have hcolEq : (u0.extract 1436 u0.size).extract 0 768 = col :=
    ba_extract_extract u0 1436 u0.size 0 768 (by omega) (by omega)
  have hu2204Eq : (u0.extract 1436 u0.size).extract 768 (u0.extract 1436 u0.size).size = u0.extract 2204 u0.size := by
    rw [hu1436Sz]
    have h := ba_extract_extract u0 1436 u0.size 768 (u0.size - 2204) (by omega) (by omega)
    rw [show 1436 + 768 = 2204 by rfl, show 768 + (u0.size - 2204) = u0.size - 1436 by omega,
        show 2204 + (u0.size - 2204) = u0.size by omega] at h
    exact h
  have hu2204Sz : (u0.extract 2204 u0.size).size = u0.size - 2204 := by
    rw [ba_size_extract u0 2204 u0.size (by omega), Nat.min_self]
  have hnxtEq : (u0.extract 2204 u0.size).extract 0 288 = nxt :=
    ba_extract_extract u0 2204 u0.size 0 288 (by omega) (by omega)
  have hu1Sz : (u0.extract 1 u0.size).size = u0.size - 1 := by
    rw [ba_size_extract u0 1 u0.size (by omega), Nat.min_self]
  have hnfEq : (u0.extract 1 u0.size).extract 0 32 = nf :=
    ba_extract_extract u0 1 u0.size 0 32 (by omega) (by omega)
  have hsh32Sz : (shared.extract 32 shared.size).size = shared.size - 32 := by
    rw [ba_size_extract shared 32 shared.size (by omega), Nat.min_self]
  have hzEq : (shared.extract 32 shared.size).extract 0 312 = z :=
    ba_extract_extract shared 32 shared.size 0 312 (by omega) (by omega)
  have hzSz : z.size = 312 := by rw [ba_size_extract shared 32 344 (by decide), Nat.min_eq_left (by omega)]
  have hrSz : r.size = 168 := by rw [ba_size_extract shared 344 512 (by decide), Nat.min_eq_left (by omega)]
  have hrpSz : rp.size = 168 := by rw [ba_size_extract shared 512 680 (by decide), Nat.min_eq_left (by omega)]
  have halSz : alB.size = 24 := by rw [ba_size_extract shared 680 704 (by decide), Nat.min_eq_left (by omega)]
  have hgmSz : gm.size = 24 := by rw [ba_size_extract shared 704 728 (by decide), Nat.min_eq_left (by omega)]
  have hbtSz : bt.size = 24 := by rw [ba_size_extract shared 728 752 (by decide), Nat.min_eq_left (by omega)]
  have hetSz : et.size = 24 := by rw [ba_size_extract shared 752 776 (by decide), Nat.min_eq_left (by omega)]
  have hcolSz : col.size = 768 := by rw [ba_size_extract u0 1436 2204 (by decide), Nat.min_eq_left (by omega)]
  have hnxtSz : nxt.size = 288 := by rw [ba_size_extract u0 2204 2492 (by decide), Nat.min_eq_left (by omega)]
  have hnfSz : nf.size = 32 := by rw [ba_size_extract u0 1 33 (by decide), Nat.min_eq_left (by omega)]
  let rArr   := Array.ofFn (n := 7)  fun i => decodeEF3_24 (r.extract (24 * i.val) (24 * (i.val + 1)))
  let colArr := Array.ofFn (n := 32) fun i => decodeEF3_24 (col.extract (24 * i.val) (24 * (i.val + 1)))
  let nxtArr := Array.ofFn (n := 12) fun i => decodeEF3_24 (nxt.extract (24 * i.val) (24 * (i.val + 1)))
  let nfArr  := Array.ofFn (n := 4)  fun j => Int.ofNat (decodeNatLE (nf.extract (8 * j.val) (8 * (j.val + 1))).data.toList)
  let airV   := evalAirV2Spec rArr colArr nxtArr nfArr (decodeEF3_24 alB)
  let w0V    := evalW0Spec (decodeEF3List z 13) (decodeEF3List r 7) (decodeEF3List rp 7)
                  (decodeEF3_24 gm) (decodeEF3_24 bt) (decodeEF3_24 et)
  -- Phase A: ops 0..49 (input checks + READ_HEAD_SHARED + AIR eval & verify)
  have hPhaseA : RunsTo 31971
      { ops := v2FnOps_61, ip := 0, codeSep := cs,
        stack := [aux48, codeBlob], altStack := altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_61, ip := 50, codeSep := cs,
        stack := [shared, aux48, aux48, codeBlob], altStack := altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 :=
      1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 23 +
      (1 + (1 + (1 + 5 +
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 5 +
      (1 + (1 + 24 + (1 + (1 + 31844 + (1 + (1 + 20 +
      (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_depth hact (ip61 0 (by decide)) (by rw [op61_c0 0 (by decide)]; rfl)
    apply rt_smallInt 2 hact (ip61 1 (by decide)) (by rw [op61_c0 1 (by decide)]; rfl)
    apply rt_numEqVerify hcfg hact (ip61 2 (by decide)) (by rw [op61_c0 2 (by decide)]; rfl)
      (fitsNum_small 2 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_depth hact (ip61 3 (by decide)) (by rw [op61_c0 3 (by decide)]; rfl)
    apply rt_smallInt 2 hact (ip61 4 (by decide)) (by rw [op61_c0 4 (by decide)]; rfl)
    apply rt_sub hcfg hact (ip61 5 (by decide)) (by rw [op61_c0 5 (by decide)]; rfl)
      (fitsNum_small 2 (by decide)) (fitsNum_small 2 (by decide)) (fitsNum_small 0 (by decide))
    apply rt_pick hcfg hact (ip61 6 (by decide)) (by rw [op61_c0 6 (by decide)]; rfl) (fitsNum_small 0 (by decide)) rfl
    apply rt_size hact (ip61 7 (by decide)) (by rw [op61_c0 7 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (ip61 8 (by decide)) (by rw [op61_c0 8 (by decide)]; rfl) (by decide) (by decide)
    rw [← rc_enc_48]
    apply rt_numEqVerify hcfg hact (ip61 9 (by decide)) (by rw [op61_c0 9 (by decide)]; rfl)
      (by change FitsNum (Int.ofNat aux48.size); rw [hauxSz]; exact fitsNum_small 48 (by decide))
      (fitsNum_small 48 (by decide)) (by change Int.ofNat aux48.size = Int.ofNat 48; rw [hauxSz])
    apply rt_push (.direct 1) (ByteArray.mk #[0x56]) hcfg hact (ip61 10 (by decide)) (by rw [op61_c0 10 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn86_READ_HEAD_SHARED hact (ip61 11 (by decide)) (by rw [op61_c0 11 (by decide)]; rfl) hlk86 decode_v2FnBody_86
      ⟨hcfg, htbl, rfl, rfl, rfl, inp0, u0.extract 6677 6679, shared, hin0, hle0, hge0, htag, rfl, rfl, hszEq, rfl⟩
    apply rt_push (.direct 2) (ByteArray.mk #[0x58, 0x01]) hcfg hact (ip61 12 (by decide)) (by rw [op61_c0 12 (by decide)]; rfl) (by decide) (by decide)
    rw [← rc_enc_344]
    apply rt_push (.direct 1) (ByteArray.mk #[0x23]) hcfg hact (ip61 13 (by decide)) (by rw [op61_c0 13 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn35_SLICE_168 hact (ip61 14 (by decide)) (by rw [op61_c0 14 (by decide)]; rfl) hlk35 decode_v2FnBody_35
      ⟨hcfg, rfl, rfl, rfl, 344, shared, [shared, aux48, aux48, codeBlob], fitsNum_small 344 (by decide), by omega, rfl, rfl⟩
    apply rt_push .op0 ByteArray.empty hcfg hact (ip61 15 (by decide)) (by rw [op61_c0 15 (by decide)]; rfl) (by decide) (by decide)
    apply rt_inputBytecode hcfg hact (ip61 16 (by decide)) (by rw [op61_c0 16 (by decide)]; rfl)
      (fitsNum_small 0 (by decide)) hin0 hle0
    apply rt_push (.direct 2) (ByteArray.mk #[0x9c, 0x05]) hcfg hact (ip61 17 (by decide)) (by rw [op61_c0 17 (by decide)]; rfl) (by decide) (by decide)
    rw [← rc_enc_1436]
    apply rt_split hcfg hact (ip61 18 (by decide)) (by rw [op61_c0 18 (by decide)]; rfl) (fitsNum_small 1436 (by decide)) (by omega)
    apply rt_nip hact (ip61 19 (by decide)) (by rw [op61_c0 19 (by decide)]; rfl)
    apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x03]) hcfg hact (ip61 20 (by decide)) (by rw [op61_c0 20 (by decide)]; rfl) (by decide) (by decide)
    rw [← rc_enc_768]
    apply rt_split hcfg hact (ip61 21 (by decide)) (by rw [op61_c0 21 (by decide)]; rfl) (fitsNum_small 768 (by decide)) (by rw [hu1436Sz]; omega)
    rw [hcolEq, hu2204Eq]
    apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (ip61 22 (by decide)) (by rw [op61_c0 22 (by decide)]; rfl) (by decide) (by decide)
    rw [← rc_enc_288]
    apply rt_split hcfg hact (ip61 23 (by decide)) (by rw [op61_c0 23 (by decide)]; rfl) (fitsNum_small 288 (by decide)) (by rw [hu2204Sz]; omega)
    rw [hnxtEq]
    apply rt_drop hact (ip61 24 (by decide)) (by rw [op61_c0 24 (by decide)]; rfl)
    apply rt_push .op0 ByteArray.empty hcfg hact (ip61 25 (by decide)) (by rw [op61_c0 25 (by decide)]; rfl) (by decide) (by decide)
    apply rt_inputBytecode hcfg hact (ip61 26 (by decide)) (by rw [op61_c0 26 (by decide)]; rfl)
      (fitsNum_small 0 (by decide)) hin0 hle0
    apply rt_smallInt 1 hact (ip61 27 (by decide)) (by rw [op61_c0 27 (by decide)]; rfl)
    apply rt_split hcfg hact (ip61 28 (by decide)) (by rw [op61_c0 28 (by decide)]; rfl) (fitsNum_small 1 (by decide)) (by omega)
    apply rt_nip hact (ip61 29 (by decide)) (by rw [op61_c0 29 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip61 30 (by decide)) (by rw [op61_c0 30 (by decide)]; rfl) (by decide) (by decide)
    rw [← rc_enc_32]
    apply rt_split hcfg hact (ip61 31 (by decide)) (by rw [op61_c0 31 (by decide)]; rfl) (fitsNum_small 32 (by decide)) (by rw [hu1Sz]; omega)
    rw [hnfEq]
    apply rt_drop hact (ip61 32 (by decide)) (by rw [op61_c0 32 (by decide)]; rfl)
    apply rt_smallInt 4 hact (ip61 33 (by decide)) (by rw [op61_c0 33 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip61 34 (by decide)) (by rw [op61_c0 34 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xa8, 0x02]) hcfg hact (ip61 35 (by decide)) (by rw [op61_c0 35 (by decide)]; rfl) (by decide) (by decide)
    rw [← rc_enc_680]
    apply rt_push (.direct 1) (ByteArray.mk #[0x21]) hcfg hact (ip61 36 (by decide)) (by rw [op61_c0 36 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn33_SLICE_24 hact (ip61 37 (by decide)) (by rw [op61_c0 37 (by decide)]; rfl) hlk33 decode_v2FnBody_33
      ⟨hcfg, rfl, rfl, rfl, 680, shared, [nf, nxt, col, r, shared, aux48, aux48, codeBlob], fitsNum_small 680 (by decide), by omega, rfl, rfl⟩
    apply rt_smallInt 5 hact (ip61 38 (by decide)) (by rw [op61_c0 38 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn5_UNP_EF hact (ip61 39 (by decide)) (by rw [op61_c0 39 (by decide)]; rfl) hlk5 decode_v2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, alB, [nf, nxt, col, r, shared, aux48, aux48, codeBlob], halSz, halphaC, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x71]) hcfg hact (ip61 40 (by decide)) (by rw [op61_c0 40 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn113_EVAL_AIR hact (ip61 41 (by decide)) (by rw [op61_c0 41 (by decide)]; rfl) hlk113 decode_v2FnBody_113
      ⟨hcfg, htbl, rfl, rfl, rfl, r, col, nxt, nf, decodeEF3_24 alB, [shared, aux48, aux48, codeBlob],
       hrSz, hcolSz, hnxtSz, hnfSz, halphaC, hrC, hcolC, hnxtC, hnfC, rfl, rfl⟩
    apply rt_smallInt 2 hact (ip61 42 (by decide)) (by rw [op61_c0 42 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn2_PK_EF hact (ip61 43 (by decide)) (by rw [op61_c0 43 (by decide)]; rfl) hlk2 decode_v2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, airV, [shared, aux48, aux48, codeBlob], evalAirV2Spec_canonical _ _ _ _ _, rfl, rfl⟩
    apply rt_smallInt 2 hact (ip61 44 (by decide)) (by rw [op61_c0 44 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip61 45 (by decide)) (by rw [op61_c0 45 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip61 46 (by decide)) (by rw [op61_c0 46 (by decide)]; rfl) (by decide) (by decide)
    rw [← rc_enc_24]
    apply rt_split hcfg hact (ip61 47 (by decide)) (by rw [op61_c0 47 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by omega)
    apply rt_drop hact (ip61 48 (by decide)) (by rw [op61_c0 48 (by decide)]; rfl)
    apply rt_eqVerify hact (ip61 49 (by decide)) (by rw [op61_c0 49 (by decide)]; rfl) hairEq
    exact runsTo_refl _
  -- Phase B: ops 50..91 (W0 eval & verify)
  have hPhaseB : RunsTo 18679
      { ops := v2FnOps_61, ip := 50, codeSep := cs,
        stack := [shared, aux48, aux48, codeBlob], altStack := altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_61, ip := 92, codeSep := cs,
        stack := [shared, aux48, aux48, codeBlob], altStack := altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 :=
      1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 5 +
      (1 + (1 + (1 + (1 + (1 + 5 +
      (1 + (1 + (1 + (1 + (1 + 5 +
      (1 + (1 + (1 + (1 + (1 + 5 +
      (1 + (1 + (1 + (1 + (1 + 5 +
      (1 + (1 + 18592 + (1 + (1 + 20 +
      (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_dup hact (ip61 50 (by decide)) (by rw [op61_c1 0 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip61 51 (by decide)) (by rw [op61_c1 1 (by decide)]; rfl) (by decide) (by decide)
    rw [← rc_enc_32]
    apply rt_split hcfg hact (ip61 52 (by decide)) (by rw [op61_c1 2 (by decide)]; rfl) (fitsNum_small 32 (by decide)) (by omega)
    apply rt_nip hact (ip61 53 (by decide)) (by rw [op61_c1 3 (by decide)]; rfl)
    apply rt_push (.direct 2) (ByteArray.mk #[0x38, 0x01]) hcfg hact (ip61 54 (by decide)) (by rw [op61_c1 4 (by decide)]; rfl) (by decide) (by decide)
    rw [← rc_enc_312]
    apply rt_split hcfg hact (ip61 55 (by decide)) (by rw [op61_c1 5 (by decide)]; rfl) (fitsNum_small 312 (by decide)) (by rw [hsh32Sz]; omega)
    rw [hzEq]
    apply rt_drop hact (ip61 56 (by decide)) (by rw [op61_c1 6 (by decide)]; rfl)
    apply rt_smallInt 1 hact (ip61 57 (by decide)) (by rw [op61_c1 7 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip61 58 (by decide)) (by rw [op61_c1 8 (by decide)]; rfl) (fitsNum_small 1 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x58, 0x01]) hcfg hact (ip61 59 (by decide)) (by rw [op61_c1 9 (by decide)]; rfl) (by decide) (by decide)
    rw [← rc_enc_344]
    apply rt_push (.direct 1) (ByteArray.mk #[0x23]) hcfg hact (ip61 60 (by decide)) (by rw [op61_c1 10 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn35_SLICE_168 hact (ip61 61 (by decide)) (by rw [op61_c1 11 (by decide)]; rfl) hlk35 decode_v2FnBody_35
      ⟨hcfg, rfl, rfl, rfl, 344, shared, [z, shared, aux48, aux48, codeBlob], fitsNum_small 344 (by decide), by omega, rfl, rfl⟩
    apply rt_smallInt 2 hact (ip61 62 (by decide)) (by rw [op61_c1 12 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip61 63 (by decide)) (by rw [op61_c1 13 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x02]) hcfg hact (ip61 64 (by decide)) (by rw [op61_c1 14 (by decide)]; rfl) (by decide) (by decide)
    rw [← rc_enc_512]
    apply rt_push (.direct 1) (ByteArray.mk #[0x23]) hcfg hact (ip61 65 (by decide)) (by rw [op61_c1 15 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn35_SLICE_168 hact (ip61 66 (by decide)) (by rw [op61_c1 16 (by decide)]; rfl) hlk35 decode_v2FnBody_35
      ⟨hcfg, rfl, rfl, rfl, 512, shared, [r, z, shared, aux48, aux48, codeBlob], fitsNum_small 512 (by decide), by omega, rfl, rfl⟩
    apply rt_smallInt 3 hact (ip61 67 (by decide)) (by rw [op61_c1 17 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip61 68 (by decide)) (by rw [op61_c1 18 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x02]) hcfg hact (ip61 69 (by decide)) (by rw [op61_c1 19 (by decide)]; rfl) (by decide) (by decide)
    rw [← rc_enc_704]
    apply rt_push (.direct 1) (ByteArray.mk #[0x21]) hcfg hact (ip61 70 (by decide)) (by rw [op61_c1 20 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn33_SLICE_24 hact (ip61 71 (by decide)) (by rw [op61_c1 21 (by decide)]; rfl) hlk33 decode_v2FnBody_33
      ⟨hcfg, rfl, rfl, rfl, 704, shared, [rp, r, z, shared, aux48, aux48, codeBlob], fitsNum_small 704 (by decide), by omega, rfl, rfl⟩
    apply rt_smallInt 4 hact (ip61 72 (by decide)) (by rw [op61_c1 22 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip61 73 (by decide)) (by rw [op61_c1 23 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xd8, 0x02]) hcfg hact (ip61 74 (by decide)) (by rw [op61_c1 24 (by decide)]; rfl) (by decide) (by decide)
    rw [← rc_enc_728]
    apply rt_push (.direct 1) (ByteArray.mk #[0x21]) hcfg hact (ip61 75 (by decide)) (by rw [op61_c1 25 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn33_SLICE_24 hact (ip61 76 (by decide)) (by rw [op61_c1 26 (by decide)]; rfl) hlk33 decode_v2FnBody_33
      ⟨hcfg, rfl, rfl, rfl, 728, shared, [gm, rp, r, z, shared, aux48, aux48, codeBlob], fitsNum_small 728 (by decide), by omega, rfl, rfl⟩
    apply rt_smallInt 5 hact (ip61 77 (by decide)) (by rw [op61_c1 27 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip61 78 (by decide)) (by rw [op61_c1 28 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x02]) hcfg hact (ip61 79 (by decide)) (by rw [op61_c1 29 (by decide)]; rfl) (by decide) (by decide)
    rw [← rc_enc_752]
    apply rt_push (.direct 1) (ByteArray.mk #[0x21]) hcfg hact (ip61 80 (by decide)) (by rw [op61_c1 30 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn33_SLICE_24 hact (ip61 81 (by decide)) (by rw [op61_c1 31 (by decide)]; rfl) hlk33 decode_v2FnBody_33
      ⟨hcfg, rfl, rfl, rfl, 752, shared, [bt, gm, rp, r, z, shared, aux48, aux48, codeBlob], fitsNum_small 752 (by decide), by omega, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x72]) hcfg hact (ip61 82 (by decide)) (by rw [op61_c1 32 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn114_EVAL_W0 hact (ip61 83 (by decide)) (by rw [op61_c1 33 (by decide)]; rfl) hlk114 decode_v2FnBody_114
      ⟨hcfg, htbl, rfl, rfl, rfl, z, r, rp, gm, bt, et, [shared, aux48, aux48, codeBlob],
       hzSz, hrSz, hrpSz, hgmSz, hbtSz, hetSz, hzC, hrC, hrpC, hgmC, hbtC, hetC, rfl, rfl⟩
    apply rt_smallInt 2 hact (ip61 84 (by decide)) (by rw [op61_c1 34 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn2_PK_EF hact (ip61 85 (by decide)) (by rw [op61_c1 35 (by decide)]; rfl) hlk2 decode_v2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, w0V, [shared, aux48, aux48, codeBlob], evalW0Spec_canonical _ _ _ _ _ _, rfl, rfl⟩
    apply rt_smallInt 2 hact (ip61 86 (by decide)) (by rw [op61_c1 36 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip61 87 (by decide)) (by rw [op61_c1 37 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip61 88 (by decide)) (by rw [op61_c1 38 (by decide)]; rfl) (by decide) (by decide)
    rw [← rc_enc_24]
    apply rt_split hcfg hact (ip61 89 (by decide)) (by rw [op61_c1 39 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by omega)
    apply rt_nip hact (ip61 90 (by decide)) (by rw [op61_c1 40 (by decide)]; rfl)
    rw [hauxSz]
    apply rt_eqVerify hact (ip61 91 (by decide)) (by rw [op61_c1 41 (by decide)]; rfl) hw0Eq
    exact runsTo_refl _
  -- Phase C: ops 92..97 (drain 4 stack items + push 1)
  have hBegin := runsTo_begin
    { ops := v2FnOps_61, ip := 92, codeSep := cs,
      stack := [shared, aux48, aux48, codeBlob], altStack := altOut,
      controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (ip61 92 (by decide)) (by rw [op61_c1 42 (by decide)]; rfl)
  have hDrain := fn61_drain_loop tx idx cfg fnOut cs ctrl altOut hcfg hact
    [shared, aux48, aux48, codeBlob] (List.cons_ne_nil _ _) (by simp)
  have hPush1 := step1_smallInt
    { ops := v2FnOps_61, ip := 97, codeSep := cs,
      stack := [], altStack := altOut, controlStack := ctrl,
      fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    1 rfl hact (ip61 97 (by decide)) (by rw [op61_c1 47 (by decide)]; rfl)
  rw [v2FnOps_61_size]
  exact rt_cast_cost (by simp) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPhaseA hPhaseB) hBegin) hDrain) hPush1)

end CashVM.WhirD13V2Cert
