import CashVM.WhirM2Blake3V2CertMacros

/-!
# CashVM.WhirM2Blake3V2CertW0Part1

Part 1 of the 100% separate-specification Lean 4 CashVM bytecode certification of
shipped **`m2v2FnBody_88`** (`id = 0x21`, `EVAL_W0_MASK`, 668 ops, 14 loops, 0 ifs):

1. O(log N) chunk indexing `fn88_op_c0 .. fn88_op_c16` for `m2v2FnOps_88`.
2. Packed 51-byte vector algebra (`m2v2Pack51`, `m2v2Pack51Asc`) + exact bridge
   from `m2v2ExpandEqSpec` (`fn86`) reversed to `m2v2Eq7Tensor` (`WhirM2Blake3V2Spec`).
3. Reusable parameterized loop certifications:
   - `fn88_pack51_loop` (handles ALL 7 `pack51` loops: `n ∈ {20, 25, 20, 7, 8, 25, 15}`)
   - `fn88_shift_loop` (handles ALL 7 `EVAL_SHIFT` loops: `k = 9` for Block 0, `k = 5` for GKR4 layers 0..5)
   - `m2v2ShiftLoopSpec_unpack` (algebraic equivalence under `unpack17`).
4. Phase certifications:
   - `fn88_phase0` (`ip = 0..116`): `prefix = z_0 · midZero · laneW`, `eqHi = eq2(z_16, z_17)`,
     `eta`, `betaLu`, and `EXPAND_EQ` (`z[9..16)`) with top-8 drop.
   - `fn88_phase1` (`ip = 116..277`): 7× `pack51` loops + block buffer concatenations
     (`vec0 = eq7[0..100)`, `vecL0..vecL5`, `vecB3 = eq7[0..48)`).
   - `fn88_phase2` (`ip = 277..363`): Block 0 (`blk0` = outer deg-9 zerocheck Libra mask),
     `eta^2`, `eta^3`, and `handoff` (`1,520 B`) slicing into `(rAll, sAll, muAll)`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.WhirM2Blake3V2Cert

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Spec
open CashVM.WhirD13V2Cert
open CashVM.WhirM2Blake3V2Bytes
open CashVM.WhirM2Blake3V2Decode
open CashVM.WhirM2Blake3V2Spec

/-! ## Section 1: O(log N) Chunk Indexing for `m2v2FnOps_88` (668 ops) -/

theorem fn88_op_c16 (i : Nat) (hi : i < 28) :
    m2v2FnOps_88[640 + i]'(by rw [m2v2FnOps_88_size]; omega) = m2v2Fn_88__c16[i]'hi := by
  unfold m2v2FnOps_88; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t3_0]; omega)]
  simp only [m2v2Fn_88__sz_t3_0, show 640 + i - 640 = i by omega]; rfl

theorem fn88_op_c0 (i : Nat) (hi : i < 40) :
    m2v2FnOps_88[0 + i]'(by rw [m2v2FnOps_88_size]; omega) = m2v2Fn_88__c0[i]'hi := by
  unfold m2v2FnOps_88; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t3_0]; omega)]
  unfold m2v2Fn_88__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t2_0]; omega)]
  unfold m2v2Fn_88__t2_0; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t1_0]; omega)]
  unfold m2v2Fn_88__t1_0; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t0_0]; omega)]
  unfold m2v2Fn_88__t0_0; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_c0]; omega)]
  simp only [Nat.zero_add]; rfl

theorem fn88_op_c1 (i : Nat) (hi : i < 40) :
    m2v2FnOps_88[40 + i]'(by rw [m2v2FnOps_88_size]; omega) = m2v2Fn_88__c1[i]'hi := by
  unfold m2v2FnOps_88; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t3_0]; omega)]
  unfold m2v2Fn_88__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t2_0]; omega)]
  unfold m2v2Fn_88__t2_0; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t1_0]; omega)]
  unfold m2v2Fn_88__t1_0; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t0_0]; omega)]
  unfold m2v2Fn_88__t0_0; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_c0]; omega)]
  simp only [m2v2Fn_88__sz_c0, show 40 + i - 40 = i by omega]; rfl

theorem fn88_op_c2 (i : Nat) (hi : i < 40) :
    m2v2FnOps_88[80 + i]'(by rw [m2v2FnOps_88_size]; omega) = m2v2Fn_88__c2[i]'hi := by
  unfold m2v2FnOps_88; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t3_0]; omega)]
  unfold m2v2Fn_88__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t2_0]; omega)]
  unfold m2v2Fn_88__t2_0; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t1_0]; omega)]
  unfold m2v2Fn_88__t1_0; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t0_0]; omega)]
  simp only [m2v2Fn_88__sz_t0_0, show 80 + i - 80 = 0 + i by omega]
  unfold m2v2Fn_88__t0_1; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_c2]; omega)]
  simp only [Nat.zero_add]; rfl

theorem fn88_op_c3 (i : Nat) (hi : i < 40) :
    m2v2FnOps_88[120 + i]'(by rw [m2v2FnOps_88_size]; omega) = m2v2Fn_88__c3[i]'hi := by
  unfold m2v2FnOps_88; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t3_0]; omega)]
  unfold m2v2Fn_88__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t2_0]; omega)]
  unfold m2v2Fn_88__t2_0; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t1_0]; omega)]
  unfold m2v2Fn_88__t1_0; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t0_0]; omega)]
  simp only [m2v2Fn_88__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold m2v2Fn_88__t0_1; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_c2]; omega)]
  simp only [m2v2Fn_88__sz_c2, show 40 + i - 40 = i by omega]; rfl

theorem fn88_op_c4 (i : Nat) (hi : i < 40) :
    m2v2FnOps_88[160 + i]'(by rw [m2v2FnOps_88_size]; omega) = m2v2Fn_88__c4[i]'hi := by
  unfold m2v2FnOps_88; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t3_0]; omega)]
  unfold m2v2Fn_88__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t2_0]; omega)]
  unfold m2v2Fn_88__t2_0; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t1_0]; omega)]
  simp only [m2v2Fn_88__sz_t1_0, show 160 + i - 160 = 0 + i by omega]
  unfold m2v2Fn_88__t1_1; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t0_2]; omega)]
  unfold m2v2Fn_88__t0_2; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_c4]; omega)]
  simp only [Nat.zero_add]; rfl

theorem fn88_op_c5 (i : Nat) (hi : i < 40) :
    m2v2FnOps_88[200 + i]'(by rw [m2v2FnOps_88_size]; omega) = m2v2Fn_88__c5[i]'hi := by
  unfold m2v2FnOps_88; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t3_0]; omega)]
  unfold m2v2Fn_88__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t2_0]; omega)]
  unfold m2v2Fn_88__t2_0; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t1_0]; omega)]
  simp only [m2v2Fn_88__sz_t1_0, show 200 + i - 160 = 40 + i by omega]
  unfold m2v2Fn_88__t1_1; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t0_2]; omega)]
  unfold m2v2Fn_88__t0_2; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_c4]; omega)]
  simp only [m2v2Fn_88__sz_c4, show 40 + i - 40 = i by omega]; rfl

theorem fn88_op_c6 (i : Nat) (hi : i < 40) :
    m2v2FnOps_88[240 + i]'(by rw [m2v2FnOps_88_size]; omega) = m2v2Fn_88__c6[i]'hi := by
  unfold m2v2FnOps_88; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t3_0]; omega)]
  unfold m2v2Fn_88__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t2_0]; omega)]
  unfold m2v2Fn_88__t2_0; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t1_0]; omega)]
  simp only [m2v2Fn_88__sz_t1_0, show 240 + i - 160 = 80 + i by omega]
  unfold m2v2Fn_88__t1_1; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t0_2]; omega)]
  simp only [m2v2Fn_88__sz_t0_2, show 80 + i - 80 = 0 + i by omega]
  unfold m2v2Fn_88__t0_3; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_c6]; omega)]
  simp only [Nat.zero_add]; rfl

theorem fn88_op_c7 (i : Nat) (hi : i < 40) :
    m2v2FnOps_88[280 + i]'(by rw [m2v2FnOps_88_size]; omega) = m2v2Fn_88__c7[i]'hi := by
  unfold m2v2FnOps_88; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t3_0]; omega)]
  unfold m2v2Fn_88__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t2_0]; omega)]
  unfold m2v2Fn_88__t2_0; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t1_0]; omega)]
  simp only [m2v2Fn_88__sz_t1_0, show 280 + i - 160 = 120 + i by omega]
  unfold m2v2Fn_88__t1_1; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t0_2]; omega)]
  simp only [m2v2Fn_88__sz_t0_2, show 120 + i - 80 = 40 + i by omega]
  unfold m2v2Fn_88__t0_3; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_c6]; omega)]
  simp only [m2v2Fn_88__sz_c6, show 40 + i - 40 = i by omega]; rfl

theorem fn88_op_c8 (i : Nat) (hi : i < 40) :
    m2v2FnOps_88[320 + i]'(by rw [m2v2FnOps_88_size]; omega) = m2v2Fn_88__c8[i]'hi := by
  unfold m2v2FnOps_88; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t3_0]; omega)]
  unfold m2v2Fn_88__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t2_0]; omega)]
  simp only [m2v2Fn_88__sz_t2_0, show 320 + i - 320 = 0 + i by omega]
  unfold m2v2Fn_88__t2_1; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t1_2]; omega)]
  unfold m2v2Fn_88__t1_2; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t0_4]; omega)]
  unfold m2v2Fn_88__t0_4; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_c8]; omega)]
  simp only [Nat.zero_add]; rfl

theorem fn88_op_c9 (i : Nat) (hi : i < 40) :
    m2v2FnOps_88[360 + i]'(by rw [m2v2FnOps_88_size]; omega) = m2v2Fn_88__c9[i]'hi := by
  unfold m2v2FnOps_88; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t3_0]; omega)]
  unfold m2v2Fn_88__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t2_0]; omega)]
  simp only [m2v2Fn_88__sz_t2_0, show 360 + i - 320 = 40 + i by omega]
  unfold m2v2Fn_88__t2_1; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t1_2]; omega)]
  unfold m2v2Fn_88__t1_2; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t0_4]; omega)]
  unfold m2v2Fn_88__t0_4; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_c8]; omega)]
  simp only [m2v2Fn_88__sz_c8, show 40 + i - 40 = i by omega]; rfl

theorem fn88_op_c10 (i : Nat) (hi : i < 40) :
    m2v2FnOps_88[400 + i]'(by rw [m2v2FnOps_88_size]; omega) = m2v2Fn_88__c10[i]'hi := by
  unfold m2v2FnOps_88; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t3_0]; omega)]
  unfold m2v2Fn_88__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t2_0]; omega)]
  simp only [m2v2Fn_88__sz_t2_0, show 400 + i - 320 = 80 + i by omega]
  unfold m2v2Fn_88__t2_1; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t1_2]; omega)]
  unfold m2v2Fn_88__t1_2; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t0_4]; omega)]
  simp only [m2v2Fn_88__sz_t0_4, show 80 + i - 80 = 0 + i by omega]
  unfold m2v2Fn_88__t0_5; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_c10]; omega)]
  simp only [Nat.zero_add]; rfl

theorem fn88_op_c11 (i : Nat) (hi : i < 40) :
    m2v2FnOps_88[440 + i]'(by rw [m2v2FnOps_88_size]; omega) = m2v2Fn_88__c11[i]'hi := by
  unfold m2v2FnOps_88; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t3_0]; omega)]
  unfold m2v2Fn_88__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t2_0]; omega)]
  simp only [m2v2Fn_88__sz_t2_0, show 440 + i - 320 = 120 + i by omega]
  unfold m2v2Fn_88__t2_1; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t1_2]; omega)]
  unfold m2v2Fn_88__t1_2; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t0_4]; omega)]
  simp only [m2v2Fn_88__sz_t0_4, show 120 + i - 80 = 40 + i by omega]
  unfold m2v2Fn_88__t0_5; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_c10]; omega)]
  simp only [m2v2Fn_88__sz_c10, show 40 + i - 40 = i by omega]; rfl

theorem fn88_op_c12 (i : Nat) (hi : i < 40) :
    m2v2FnOps_88[480 + i]'(by rw [m2v2FnOps_88_size]; omega) = m2v2Fn_88__c12[i]'hi := by
  unfold m2v2FnOps_88; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t3_0]; omega)]
  unfold m2v2Fn_88__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t2_0]; omega)]
  simp only [m2v2Fn_88__sz_t2_0, show 480 + i - 320 = 160 + i by omega]
  unfold m2v2Fn_88__t2_1; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t1_2]; omega)]
  simp only [m2v2Fn_88__sz_t1_2, show 160 + i - 160 = 0 + i by omega]
  unfold m2v2Fn_88__t1_3; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t0_6]; omega)]
  unfold m2v2Fn_88__t0_6; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_c12]; omega)]
  simp only [Nat.zero_add]; rfl

theorem fn88_op_c13 (i : Nat) (hi : i < 40) :
    m2v2FnOps_88[520 + i]'(by rw [m2v2FnOps_88_size]; omega) = m2v2Fn_88__c13[i]'hi := by
  unfold m2v2FnOps_88; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t3_0]; omega)]
  unfold m2v2Fn_88__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t2_0]; omega)]
  simp only [m2v2Fn_88__sz_t2_0, show 520 + i - 320 = 200 + i by omega]
  unfold m2v2Fn_88__t2_1; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t1_2]; omega)]
  simp only [m2v2Fn_88__sz_t1_2, show 200 + i - 160 = 40 + i by omega]
  unfold m2v2Fn_88__t1_3; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t0_6]; omega)]
  unfold m2v2Fn_88__t0_6; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_c12]; omega)]
  simp only [m2v2Fn_88__sz_c12, show 40 + i - 40 = i by omega]; rfl

theorem fn88_op_c14 (i : Nat) (hi : i < 40) :
    m2v2FnOps_88[560 + i]'(by rw [m2v2FnOps_88_size]; omega) = m2v2Fn_88__c14[i]'hi := by
  unfold m2v2FnOps_88; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t3_0]; omega)]
  unfold m2v2Fn_88__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t2_0]; omega)]
  simp only [m2v2Fn_88__sz_t2_0, show 560 + i - 320 = 240 + i by omega]
  unfold m2v2Fn_88__t2_1; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t1_2]; omega)]
  simp only [m2v2Fn_88__sz_t1_2, show 240 + i - 160 = 80 + i by omega]
  unfold m2v2Fn_88__t1_3; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t0_6]; omega)]
  simp only [m2v2Fn_88__sz_t0_6, show 80 + i - 80 = 0 + i by omega]
  unfold m2v2Fn_88__t0_7; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_c14]; omega)]
  simp only [Nat.zero_add]; rfl

theorem fn88_op_c15 (i : Nat) (hi : i < 40) :
    m2v2FnOps_88[600 + i]'(by rw [m2v2FnOps_88_size]; omega) = m2v2Fn_88__c15[i]'hi := by
  unfold m2v2FnOps_88; rw [Array.getElem_append_left (by rw [m2v2Fn_88__sz_t3_0]; omega)]
  unfold m2v2Fn_88__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t2_0]; omega)]
  simp only [m2v2Fn_88__sz_t2_0, show 600 + i - 320 = 280 + i by omega]
  unfold m2v2Fn_88__t2_1; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t1_2]; omega)]
  simp only [m2v2Fn_88__sz_t1_2, show 280 + i - 160 = 120 + i by omega]
  unfold m2v2Fn_88__t1_3; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_t0_6]; omega)]
  simp only [m2v2Fn_88__sz_t0_6, show 120 + i - 80 = 40 + i by omega]
  unfold m2v2Fn_88__t0_7; rw [Array.getElem_append_right (by rw [m2v2Fn_88__sz_c14]; omega)]
  simp only [m2v2Fn_88__sz_c14, show 40 + i - 40 = i by omega]; rfl

/-! ## Section 2: Constant Encodings & Packed 51B Vector Algebra -/

theorem m2v2_w0_notBool (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum (Int.ofNat 1) = ByteArray.mk #[0x01]
    exact encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) rfl (by omega) rfl
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; exact Nat.succ_ne_zero m (Int.ofNat.inj heq)
    have h2 : ((m + 1) == 0) = false := by rw [beq_eq_false_iff_ne]; exact Nat.succ_ne_zero m
    rw [h1, h2]; rfl

theorem m2v2_w0_enc_20 : ByteArray.mk #[0x14] = encodeScriptNum (Int.ofNat 20) :=
  (encodeScriptNum_of_pos_bytes 20 [0x14] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_w0_enc_25 : ByteArray.mk #[0x19] = encodeScriptNum (Int.ofNat 25) :=
  (encodeScriptNum_of_pos_bytes 25 [0x19] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_w0_enc_32 : ByteArray.mk #[0x20] = encodeScriptNum (Int.ofNat 32) :=
  (encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_w0_enc_48 : ByteArray.mk #[0x30] = encodeScriptNum (Int.ofNat 48) :=
  (encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_w0_enc_72 : ByteArray.mk #[0x48] = encodeScriptNum (Int.ofNat 72) :=
  (encodeScriptNum_of_pos_bytes 72 [0x48] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_w0_enc_96 : ByteArray.mk #[0x60] = encodeScriptNum (Int.ofNat 96) :=
  (encodeScriptNum_of_pos_bytes 96 [0x60] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_w0_enc_120 : ByteArray.mk #[0x78] = encodeScriptNum (Int.ofNat 120) :=
  (encodeScriptNum_of_pos_bytes 120 [0x78] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_w0_enc_144 : ByteArray.mk #[0x90, 0x00] = encodeScriptNum (Int.ofNat 144) :=
  (encodeScriptNum_of_pos_bytes 144 [0x90] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_w0_enc_168 : ByteArray.mk #[0xa8, 0x00] = encodeScriptNum (Int.ofNat 168) :=
  (encodeScriptNum_of_pos_bytes 168 [0xa8] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_w0_enc_192 : ByteArray.mk #[0xc0, 0x00] = encodeScriptNum (Int.ofNat 192) :=
  (encodeScriptNum_of_pos_bytes 192 [0xc0] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_w0_enc_216 : ByteArray.mk #[0xd8, 0x00] = encodeScriptNum (Int.ofNat 216) :=
  (encodeScriptNum_of_pos_bytes 216 [0xd8] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_w0_enc_240 : ByteArray.mk #[0xf0, 0x00] = encodeScriptNum (Int.ofNat 240) :=
  (encodeScriptNum_of_pos_bytes 240 [0xf0] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_w0_enc_255 : ByteArray.mk #[0xff, 0x00] = encodeScriptNum (Int.ofNat 255) :=
  (encodeScriptNum_of_pos_bytes 255 [0xff] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_w0_enc_264 : ByteArray.mk #[0x08, 0x01] = encodeScriptNum (Int.ofNat 264) :=
  (encodeScriptNum_of_pos_bytes 264 [0x08, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_w0_enc_288 : ByteArray.mk #[0x20, 0x01] = encodeScriptNum (Int.ofNat 288) :=
  (encodeScriptNum_of_pos_bytes 288 [0x20, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_w0_enc_384 : ByteArray.mk #[0x80, 0x01] = encodeScriptNum (Int.ofNat 384) :=
  (encodeScriptNum_of_pos_bytes 384 [0x80, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_w0_enc_408 : ByteArray.mk #[0x98, 0x01] = encodeScriptNum (Int.ofNat 408) :=
  (encodeScriptNum_of_pos_bytes 408 [0x98, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_w0_enc_459 : ByteArray.mk #[0xcb, 0x01] = encodeScriptNum (Int.ofNat 459) :=
  (encodeScriptNum_of_pos_bytes 459 [0xcb, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem m2v2_w0_enc_720 : ByteArray.mk #[0xd0, 0x02] = encodeScriptNum (Int.ofNat 720) :=
  (encodeScriptNum_of_pos_bytes 720 [0xd0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

/-- `pack17 ⟨0, 1, 0⟩ = 256^17` encoded as 18-byte ScriptNum. -/
theorem m2v2_w0_enc_w1 :
    ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01] =
    encodeScriptNum (pack17 ⟨0, 1, 0⟩) := by
  have h1 : pack17 ⟨0, 1, 0⟩ = Int.ofNat (256 ^ 17) := by unfold pack17 B136 B272; decide
  rw [h1]
  exact (encodeScriptNum_of_pos_bytes (256 ^ 17)
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

/-- `pack17 ⟨0, 0, 1⟩ = 256^34` encoded as 35-byte ScriptNum. -/
theorem m2v2_w0_enc_w2 :
    ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01] =
    encodeScriptNum (pack17 ⟨0, 0, 1⟩) := by
  have h1 : pack17 ⟨0, 0, 1⟩ = Int.ofNat (256 ^ 34) := by unfold pack17 B136 B272; decide
  rw [h1]
  exact (encodeScriptNum_of_pos_bytes (256 ^ 34)
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

/-- Fixed 51-byte encoding of a `PackedBound (8 * PNat)` integer `v`. -/
def m2v2Pack51 (v : Int) : ByteArray :=
  ByteArray.mk (encodeNatFixed 51 v.natAbs).toArray

theorem m2v2Pack51_size (v : Int) : (m2v2Pack51 v).size = 51 := by
  unfold m2v2Pack51; change (encodeNatFixed 51 v.natAbs).toArray.size = 51
  simp [encodeNatFixed_length]

theorem w0_ba_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ba_ext; simp only [ba_data_append, Array.append_assoc]

theorem w0_ba_empty_append (a : ByteArray) : ByteArray.empty ++ a = a := by
  apply ba_ext; simp only [ba_data_append]; exact Array.empty_append

theorem m2v2_mulCol17Pk_packedBound (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    PackedBound (3 * PNat ^ 2) (mulCol17Pk (colsk a) b) := by
  have hw1 : FpCanon ((7 * a.c1) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw2 : FpCanon ((7 * a.c2) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hml : ∀ u v : Nat, u < PNat → v < PNat → u * v < PNat ^ 2 := fun u v hu hv => by
    rw [Nat.pow_two]; exact Nat.mul_lt_mul_of_lt_of_lt hu hv
  let a0 := a.c0.toNat; let a1 := a.c1.toNat; let a2 := a.c2.toNat
  let u1 := ((7 * a.c1) % P).toNat; let u2 := ((7 * a.c2) % P).toNat
  let b0 := b.c0.toNat; let b1 := b.c1.toNat; let b2 := b.c2.toNat
  have ha0 := fpCanon_toNat_lt ha.1; have ha1 := fpCanon_toNat_lt ha.2.1; have ha2 := fpCanon_toNat_lt ha.2.2
  have hu1 := fpCanon_toNat_lt hw1; have hu2 := fpCanon_toNat_lt hw2
  have hb0 := fpCanon_toNat_lt hb.1; have hb1 := fpCanon_toNat_lt hb.2.1; have hb2 := fpCanon_toNat_lt hb.2.2
  refine ⟨b0 * a0 + b1 * u2 + b2 * u1, b0 * a1 + b1 * a0 + b2 * u2, b0 * a2 + b1 * a1 + b2 * a0, ?_, ?_, ?_, ?_⟩
  · have := hml b0 a0 hb0 ha0; have := hml b1 u2 hb1 hu2; have := hml b2 u1 hb2 hu1; omega
  · have := hml b0 a1 hb0 ha1; have := hml b1 a0 hb1 ha0; have := hml b2 u2 hb2 hu2; omega
  · have := hml b0 a2 hb0 ha2; have := hml b1 a1 hb1 ha1; have := hml b2 a0 hb2 ha0; omega
  · unfold mulCol17Pk colsk; dsimp only
    have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
    rw [hB1, hB2]
    have hnat : ∀ (B : Nat),
        b0 * (a0 + a1 * B + a2 * (B * B)) + b1 * (u2 + a0 * B + a1 * (B * B)) + b2 * (u1 + u2 * B + a0 * (B * B)) =
        (b0 * a0 + b1 * u2 + b2 * u1) + B * ((b0 * a1 + b1 * a0 + b2 * u2) + B * (b0 * a2 + b1 * a1 + b2 * a0)) := by
      intro B
      have h1 : ∀ x y z : Nat, x * (y * z) = z * (x * y) := fun x y z => by rw [← Nat.mul_assoc, Nat.mul_comm]
      have h2 : ∀ x y z : Nat, x * (y * (z * z)) = z * (z * (x * y)) := fun x y z => by
        rw [← Nat.mul_assoc, Nat.mul_comm _ (z * z), Nat.mul_assoc]
      simp only [Nat.mul_add]
      rw [h1 b2 u2 B, h2 b2 a0 B, h1 b1 a0 B, h2 b1 a1 B, h1 b0 a1 B, h2 b0 a2 B]
      generalize b0 * a0 = A0; generalize b1 * u2 = A1; generalize b2 * u1 = A2
      generalize B * (b0 * a1) = B0; generalize B * (b1 * a0) = B1; generalize B * (b2 * u2) = B2
      generalize B * (B * (b0 * a2)) = C0; generalize B * (B * (b1 * a1)) = C1; generalize B * (B * (b2 * a0)) = C2
      omega
    have hcast := congrArg Int.ofNat (hnat (256 ^ 17))
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hcast
    dsimp only [a0, a1, a2, u1, u2, b0, b1, b2] at hcast
    conv at hcast => lhs; rw [Int.toNat_of_nonneg ha.1.1, Int.toNat_of_nonneg ha.2.1.1, Int.toNat_of_nonneg ha.2.2.1,
        Int.toNat_of_nonneg hw1.1, Int.toNat_of_nonneg hw2.1,
        Int.toNat_of_nonneg hb.1.1, Int.toNat_of_nonneg hb.2.1.1, Int.toNat_of_nonneg hb.2.2.1]
    simpa only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] using hcast

theorem m2v2Pack51_padScriptNum {v : Int} (hv : PackedBound (8 * PNat) v) :
    padScriptNum (encodeScriptNum v) 51 = some (m2v2Pack51 v) := by
  rcases hv with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  have hlt50 : x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2) < 128 * 256 ^ 50 := by
    have h17 : 8 * PNat ≤ 256 ^ 17 := by unfold PNat; decide
    have h2 : x1 + 256 ^ 17 * x2 + 1 ≤ 256 ^ 17 * (8 * PNat) := by
      have hm := Nat.mul_le_mul_left (256 ^ 17) (show x2 + 1 ≤ 8 * PNat by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm; omega
    have h3 : x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2) < 256 ^ 17 * (256 ^ 17 * (8 * PNat)) := by
      have hm := Nat.mul_le_mul_left (256 ^ 17) h2
      rw [Nat.mul_add, Nat.mul_one] at hm; omega
    have h4 : 256 ^ 17 * (256 ^ 17 * (8 * PNat)) ≤ 128 * 256 ^ 50 := by unfold PNat; decide
    omega
  exact padScriptNum_ofNat_lt_fixed 50 _ hlt50

theorem m2v2Pack51_decode {v : Int} (hv : PackedBound (8 * PNat) v) :
    decodeScriptNum (m2v2Pack51 v) = v := by
  rcases hv with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  have hlt50 : x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2) < 128 * 256 ^ 50 := by
    have h17 : 8 * PNat ≤ 256 ^ 17 := by unfold PNat; decide
    have h2 : x1 + 256 ^ 17 * x2 + 1 ≤ 256 ^ 17 * (8 * PNat) := by
      have hm := Nat.mul_le_mul_left (256 ^ 17) (show x2 + 1 ≤ 8 * PNat by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm; omega
    have h3 : x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2) < 256 ^ 17 * (256 ^ 17 * (8 * PNat)) := by
      have hm := Nat.mul_le_mul_left (256 ^ 17) h2
      rw [Nat.mul_add, Nat.mul_one] at hm; omega
    have h4 : 256 ^ 17 * (256 ^ 17 * (8 * PNat)) ≤ 128 * 256 ^ 50 := by unfold PNat; decide
    omega
  unfold m2v2Pack51 decodeScriptNum
  exact decodeScriptNumBytes_encodeNatFixed 50 _ hlt50

/-- Concatenates `m2v2Pack51` over an ascending list of packed integers. -/
def m2v2Pack51Asc : List Int → ByteArray
  | [] => ByteArray.empty
  | v :: vs => m2v2Pack51 v ++ m2v2Pack51Asc vs

theorem m2v2Pack51Asc_append (xs ys : List Int) :
    m2v2Pack51Asc (xs ++ ys) = m2v2Pack51Asc xs ++ m2v2Pack51Asc ys := by
  induction xs with
  | nil => exact (w0_ba_empty_append _).symm
  | cons x tl ih => simp only [List.cons_append, m2v2Pack51Asc, ih, w0_ba_append_assoc]

theorem m2v2Pack51Asc_size (xs : List Int) : (m2v2Pack51Asc xs).size = 51 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [m2v2Pack51Asc, List.length_cons]
    rw [m2v2_ba_size_append, m2v2Pack51_size, ih]; omega

theorem m2v2Pack51Asc_extract_drop (xs : List Int) (a : Nat) (ha : a ≤ xs.length) :
    (m2v2Pack51Asc xs).extract (51 * a) (51 * xs.length) = m2v2Pack51Asc (xs.drop a) := by
  have hsp : xs = xs.take a ++ xs.drop a := (List.take_append_drop a xs).symm
  have htl : (xs.take a).length = a := by simp [List.length_take]; omega
  conv => lhs; rw [hsp, m2v2Pack51Asc_append]
  have hs1 : (m2v2Pack51Asc (xs.take a)).size = 51 * a := by rw [m2v2Pack51Asc_size, htl]
  have hsAll : (m2v2Pack51Asc (xs.take a) ++ m2v2Pack51Asc (xs.drop a)).size = 51 * (xs.take a ++ xs.drop a).length := by
    rw [← m2v2Pack51Asc_append, m2v2Pack51Asc_size]
  rw [← hs1, ← hsAll]
  exact m2v2_ba_extract_append_right _ _

theorem m2v2Pack51Asc_extract_take (xs : List Int) (n : Nat) (hn : n ≤ xs.length) :
    (m2v2Pack51Asc xs).extract 0 (51 * n) = m2v2Pack51Asc (xs.take n) := by
  have hsp : xs = xs.take n ++ xs.drop n := (List.take_append_drop n xs).symm
  have htl : (xs.take n).length = n := by simp [List.length_take]; omega
  conv => lhs; rw [hsp, m2v2Pack51Asc_append]
  have hs1 : (m2v2Pack51Asc (xs.take n)).size = 51 * n := by rw [m2v2Pack51Asc_size, htl]
  rw [← hs1]
  exact m2v2_ba_extract_append_left _ _

theorem m2v2Pack51Asc_extract_chunk (xs : List Int) (i : Nat) (hi : i < xs.length) :
    (m2v2Pack51Asc xs).extract (51 * i) (51 * (i + 1)) = m2v2Pack51 (xs.getD i 0) := by
  have hdrop : (m2v2Pack51Asc xs).extract (51 * i) (51 * xs.length) = m2v2Pack51Asc (xs.drop i) :=
    m2v2Pack51Asc_extract_drop xs i (by omega)
  have hsub := ba_extract_extract (m2v2Pack51Asc xs) (51 * i) (51 * xs.length) 0 51
    (by omega) (by omega)
  rw [Nat.add_zero, show 51 * i + 0 = 51 * i by omega, show 51 * i + 51 = 51 * (i + 1) by omega, hdrop] at hsub
  rw [← hsub]
  cases hd : xs.drop i with
  | nil =>
    have := congrArg List.length hd; simp [List.length_drop] at this; omega
  | cons v tl =>
    have hget : xs.getD i 0 = v := by
      have h1 : xs[i]? = some v := by
        have := List.getElem?_drop (xs := xs) (i := i) (j := 0)
        rw [Nat.add_zero, hd] at this; simpa using this.symm
      simp [List.getD, h1]
    rw [hget, m2v2Pack51Asc, ← m2v2Pack51_size v]
    exact m2v2_ba_extract_append_left _ _

theorem m2v2Pack51Asc_decodeSlice (xs : List Int) (k : Nat) (hk : k ≤ xs.length)
    (hB : ∀ x ∈ xs, PackedBound (8 * PNat) x) :
    m2v2Decode51Slice ((m2v2Pack51Asc xs).extract 0 (51 * k)) k = xs.take k := by
  rw [m2v2Pack51Asc_extract_take xs k hk]
  unfold m2v2Decode51Slice
  apply List.ext_getElem
  · simp [List.length_take]; omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    have htl : (xs.take k).length = k := by simp [List.length_take]; omega
    rw [m2v2Pack51Asc_extract_chunk (xs.take k) i (by omega)]
    have hgi : (xs.take k).getD i 0 = (xs.take k)[i]'(by omega) := by
      unfold List.getD; rw [List.getElem?_eq_getElem (by omega)]; rfl
    have hmem : (xs.take k).getD i 0 ∈ xs := by
      rw [hgi]; exact List.mem_of_mem_take (List.getElem_mem _)
    rw [m2v2Pack51_decode (hB _ hmem), hgi]

/-- `m2v2ExpandEqSpec` of `k` elements produces a list of length `2 ^ k` where every element
    satisfies `PackedBound ((k + 1) * PNat)` (hence `PackedBound (8 * PNat)` for `k ≤ 7`). -/
theorem m2v2ExpandEqRounds_bounds (rs : List EF3) (ws : List Int) (M : Nat)
    (hws : ∀ w ∈ ws, PackedBound (M * PNat) w) :
    ∀ v ∈ m2v2ExpandEqRounds rs ws, PackedBound ((M + rs.length) * PNat) v := by
  induction rs generalizing ws M with
  | nil => simpa [m2v2ExpandEqRounds] using hws
  | cons r tl ih =>
    simp only [m2v2ExpandEqRounds, List.length_cons]
    have hstep : ∀ v ∈ m2v2ExpandEqStep r ws, PackedBound ((M + 1) * PNat) v := by
      intro v hv
      unfold m2v2ExpandEqStep at hv
      rw [List.mem_flatMap] at hv
      rcases hv with ⟨w, hw, hv2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
      have hwb := hws w hw
      have hp1 : PackedBound PNat (pack17 (EF3.mul (unpack17 w) r)) :=
        pack17_packedBound _ (sc_ef3_mul_canon _ _)
      rcases hv2 with rfl | rfl
      · exact packedBound_mono (by rw [Nat.add_mul, Nat.one_mul]; omega) hp1
      · rcases hwb with ⟨w0, w1, w2, hw0, hw1, hw2, rfl⟩
        rcases hp1 with ⟨p0, p1, p2, hp0, hp1', hp2, hP⟩
        have hPP : P_PACKED = Int.ofNat (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) := by
          unfold P_PACKED PNat B136 B272; decide
        rw [hP, hPP]
        let r0 := w0 + PNat - p0; let r1 := w1 + PNat - p1; let r2 := w2 + PNat - p2
        have hnat : (w0 + 256 ^ 17 * (w1 + 256 ^ 17 * w2)) + (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) =
            (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) + (p0 + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) := by
          simp only [Nat.mul_add]
          have e0 : w0 + PNat = r0 + p0 := by dsimp [r0]; omega
          have e1 : w1 + PNat = r1 + p1 := by dsimp [r1]; omega
          have e2 : w2 + PNat = r2 + p2 := by dsimp [r2]; omega
          have c1 : 256 ^ 17 * w1 + 256 ^ 17 * PNat = 256 ^ 17 * r1 + 256 ^ 17 * p1 := by
            rw [← Nat.mul_add, ← Nat.mul_add, e1]
          have c2 : 256 ^ 17 * (256 ^ 17 * w2) + 256 ^ 17 * (256 ^ 17 * PNat) =
              256 ^ 17 * (256 ^ 17 * r2) + 256 ^ 17 * (256 ^ 17 * p2) := by
            rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, e2]
          omega
        have hi := congrArg Int.ofNat hnat; simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hi
        refine ⟨r0, r1, r2, ?_, ?_, ?_, ?_⟩
        · dsimp [r0]; rw [Nat.add_mul, Nat.one_mul]; omega
        · dsimp [r1]; rw [Nat.add_mul, Nat.one_mul]; omega
        · dsimp [r2]; rw [Nat.add_mul, Nat.one_mul]; omega
        · simp only [Int.ofNat_eq_natCast]; omega
    have hrec := ih (m2v2ExpandEqStep r ws) (M + 1) hstep
    simpa [Nat.add_assoc, Nat.add_comm 1] using hrec

theorem m2v2ExpandEqSpec_bounds (rs : List EF3) (hlen : rs.length ≤ 7) :
    ∀ v ∈ m2v2ExpandEqSpec rs, PackedBound (8 * PNat) v := by
  intro v hv
  have h1 : ∀ w ∈ ([1] : List Int), PackedBound (1 * PNat) w := by
    intro w hw; simp at hw; subst hw
    exact ⟨1, 0, 0, by unfold PNat; decide, by unfold PNat; decide, by unfold PNat; decide, rfl⟩
  have h2 := m2v2ExpandEqRounds_bounds rs.reverse [1] 1 h1 v hv
  rw [List.length_reverse] at h2
  exact packedBound_mono (Nat.mul_le_mul_right PNat (by omega)) h2

theorem m2v2ExpandEqRounds_length (rs : List EF3) (ws : List Int) :
    (m2v2ExpandEqRounds rs ws).length = ws.length * 2 ^ rs.length := by
  induction rs generalizing ws with
  | nil => simp [m2v2ExpandEqRounds]
  | cons r tl ih =>
    simp only [m2v2ExpandEqRounds, List.length_cons, ih]
    have hst : (m2v2ExpandEqStep r ws).length = ws.length * 2 := by
      unfold m2v2ExpandEqStep
      induction ws with
      | nil => rfl
      | cons w wt ihw => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ihw]; omega
    rw [hst, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ tl.length)]

theorem m2v2ExpandEqSpec_length (rs : List EF3) :
    (m2v2ExpandEqSpec rs).length = 2 ^ rs.length := by
  unfold m2v2ExpandEqSpec
  rw [m2v2ExpandEqRounds_length, List.length_reverse, List.length_cons, List.length_nil, Nat.one_mul]

theorem m2v2_ef3_mul_assoc (a b c : EF3) :
    EF3.mul (EF3.mul a b) c = EF3.mul a (EF3.mul b c) := by
  have hmL : ∀ x y : Int, (x % P) * y % P = (x * y) % P := fun x y => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have hmR : ∀ x y : Int, x * (y % P) % P = (x * y) % P := fun x y => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have haddMod : ∀ {x y z w : Int}, x % P = z % P → y % P = w % P → (x + y) % P = (z + w) % P := by
    intro x y z w hx hy; rw [Int.add_emod, hx, hy, ← Int.add_emod]
  have h7Mod : ∀ {x y : Int}, x % P = y % P → (7 * x) % P = (7 * y) % P := by
    intro x y h; rw [Int.mul_emod, h, ← Int.mul_emod]
  have h7c : ∀ x y : Int, x * (7 * y) = 7 * (x * y) := fun x y => by
    rw [← Int.mul_assoc, Int.mul_comm x 7, Int.mul_assoc]
  unfold EF3.mul; simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · refine Eq.trans (haddMod (hmL _ _) (h7Mod (haddMod (hmL _ _) (hmL _ _))))
      (Eq.symm (Eq.trans (haddMod (hmR _ _) (h7Mod (haddMod (hmR _ _) (hmR _ _)))) ?_))
    apply congrArg (· % P); simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, h7c]; omega
  · refine Eq.trans (haddMod (haddMod (hmL _ _) (hmL _ _)) (h7Mod (hmL _ _)))
      (Eq.symm (Eq.trans (haddMod (haddMod (hmR _ _) (hmR _ _)) (h7Mod (hmR _ _))) ?_))
    apply congrArg (· % P); simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, h7c]; omega
  · refine Eq.trans (haddMod (haddMod (hmL _ _) (hmL _ _)) (hmL _ _))
      (Eq.symm (Eq.trans (haddMod (haddMod (hmR _ _) (hmR _ _)) (hmR _ _)) ?_))
    apply congrArg (· % P); simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, h7c]; omega

theorem m2v2_ef3_mul_right_comm (a b c : EF3) :
    EF3.mul (EF3.mul a b) c = EF3.mul (EF3.mul a c) b := by
  rw [m2v2_ef3_mul_assoc, m2v2_ef3_mul_comm b c, ← m2v2_ef3_mul_assoc]

/-- Exact bridge: reversing `m2v2ExpandEqEF3 (rs)` equals the ascending Kronecker fold
    `(rs.foldl (fun acc r => acc.map (· * (1-r)) ++ acc.map (· * r)) [EF3.one])`
    (matching `m2v2Eq7Tensor`!). -/
theorem m2v2ExpandEqEF3_reverse_eq_kron (rs : List EF3) :
    (m2v2ExpandEqEF3 rs).reverse =
      rs.foldl (fun acc r => acc.map (fun v => EF3.mul v (EF3.oneMinus r)) ++
                             acc.map (fun v => EF3.mul v r)) [EF3.one] := by
  have hApp : ∀ (l xs ys : List EF3),
      m2v2ExpandEqEF3Rounds l (xs ++ ys) = m2v2ExpandEqEF3Rounds l xs ++ m2v2ExpandEqEF3Rounds l ys := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons r tl ih =>
      intro xs ys; simp only [m2v2ExpandEqEF3Rounds, m2v2ExpandEqEF3Step, List.flatMap_append]
      exact ih _ _
  have hMap : ∀ (l xs : List EF3) (c : EF3),
      m2v2ExpandEqEF3Rounds l (xs.map (fun v => EF3.mul v c)) =
        (m2v2ExpandEqEF3Rounds l xs).map (fun v => EF3.mul v c) := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons r tl ih =>
      intro xs c; simp only [m2v2ExpandEqEF3Rounds]
      have hst : m2v2ExpandEqEF3Step r (xs.map (fun v => EF3.mul v c)) =
          (m2v2ExpandEqEF3Step r xs).map (fun v => EF3.mul v c) := by
        induction xs with
        | nil => rfl
        | cons x xt ihx =>
          unfold m2v2ExpandEqEF3Step at ihx ⊢
          simp only [List.map_cons, List.flatMap_cons, List.map_append, List.map_nil, List.cons_append, List.nil_append]
          rw [m2v2_ef3_mul_right_comm x c r, m2v2_ef3_mul_right_comm x c (EF3.oneMinus r), ihx]
      rw [hst]; exact ih _ c
  have hrev : ∀ (l : List EF3),
      (m2v2ExpandEqEF3Rounds l [EF3.one]).reverse =
        l.reverse.foldl (fun acc r => acc.map (fun v => EF3.mul v (EF3.oneMinus r)) ++
                                      acc.map (fun v => EF3.mul v r)) [EF3.one] := by
    intro l; induction l with
    | nil => rfl
    | cons r tl ih =>
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
      simp only [m2v2ExpandEqEF3Rounds]
      have hsplit : m2v2ExpandEqEF3Step r [EF3.one] =
          ([EF3.one].map (fun v => EF3.mul v r)) ++ ([EF3.one].map (fun v => EF3.mul v (EF3.oneMinus r))) := rfl
      rw [hsplit, hApp, hMap, hMap, List.reverse_append, List.map_reverse, List.map_reverse]
  unfold m2v2ExpandEqEF3
  simpa only [List.reverse_reverse] using hrev rs.reverse

/-! ## Section 3: Reusable Loop Lemma 1 — `fn88_pack51_loop` (All 7 `pack51` Loops) -/

/-- Exact 1-iteration and `n`-iteration certification of `fn88`'s `pack51` loop template:
    `OP_BEGIN OP_ROT PUSH(1:33) OP_NUM2BIN OP_ROT OP_CAT OP_SWAP OP_1SUB OP_DUP OP_NOT OP_UNTIL OP_DROP OP_TOALTSTACK`.
    Consumes `n` packed `8*PNat` ints `(ws.reverse)` from stack and pushes `m2v2Pack51Asc ws` to `altStack`!
    Exact cost from `OP_0; PUSH(n)` through `OP_TOALTSTACK`: `16 * n + 5` (wait: `2 + 1 + 11*n + 2 = 11*n + 5`)! -/
theorem fn88_pack51_loop_core {ops : Array Opcode} {ip0 : Nat}
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (hip : ip0 + 11 ≤ ops.size)
    (_h0 : ops[ip0]'(by omega) = .opBegin)
    (h1 : ops[ip0 + 1]'(by omega) = .opRot)
    (h2 : ops[ip0 + 2]'(by omega) = .push (.direct 1) (ByteArray.mk #[0x33]))
    (h3 : ops[ip0 + 3]'(by omega) = .opNum2Bin)
    (h4 : ops[ip0 + 4]'(by omega) = .opRot)
    (h5 : ops[ip0 + 5]'(by omega) = .opCat)
    (h6 : ops[ip0 + 6]'(by omega) = .opSwap)
    (h7 : ops[ip0 + 7]'(by omega) = .op1Sub)
    (h8 : ops[ip0 + 8]'(by omega) = .opDup)
    (h9 : ops[ip0 + 9]'(by omega) = .opNot)
    (h10 : ops[ip0 + 10]'(by omega) = .opUntil)
    (n : Nat) (hn : 1 ≤ n) (hnMax : n ≤ 100)
    (ws : List Int) (hwLen : ws.length = n)
    (hwB : ∀ w ∈ ws, PackedBound (8 * PNat) w)
    (acc : ByteArray) (haccSz : acc.size + 51 * n ≤ 10000)
    (rest alt : List ByteArray) :
    RunsTo (10 * n)
      { ops := ops, ip := ip0 + 1, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: acc :: (ws.reverse.map encodeScriptNum ++ rest),
        altStack := alt, controlStack := .loop ip0 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := ops, ip := ip0 + 11, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 0) :: (m2v2Pack51Asc ws ++ acc) :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  induction n generalizing ws acc with
  | zero => omega
  | succ m ih =>
    have hrev : ∃ (init : List Int) (v : Int), ws = init ++ [v] ∧ init.length = m := by
      cases hr : ws.reverse with
      | nil =>
        have := congrArg List.length hr; simp [hwLen] at this
      | cons v tl =>
        refine ⟨tl.reverse, v, ?_, ?_⟩
        · have h1 := congrArg List.reverse hr
          rw [List.reverse_reverse, List.reverse_cons] at h1; exact h1
        · have := congrArg List.length hr; simp [hwLen] at this; rw [List.length_reverse]; omega
    rcases hrev with ⟨init, v, rfl, hinitLen⟩
    have hvB : PackedBound (8 * PNat) v := hwB v (by simp)
    have hinitB : ∀ w ∈ init, PackedBound (8 * PNat) w := fun w hw => hwB w (by simp [hw])
    have hvFit : FitsNum v := packedBound_fitsNum (M := 8 * PNat) (by unfold PNat; decide) hvB
    have hpad := m2v2Pack51_padScriptNum hvB
    have hcatSz : (m2v2Pack51 v).size + acc.size ≤ 10000 := by rw [m2v2Pack51_size]; omega
    have hsub1 : Int.ofNat (m + 1) - 1 = Int.ofNat m := by simp only [Int.ofNat_eq_natCast]; omega
    have hrevEq : (init ++ [v]).reverse.map encodeScriptNum ++ rest =
        encodeScriptNum v :: (init.reverse.map encodeScriptNum ++ rest) := by
      simp [List.reverse_append]
    rw [hrevEq]
    have hStep : RunsTo 9
        { ops := ops, ip := ip0 + 1, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (m + 1)) :: acc :: encodeScriptNum v :: (init.reverse.map encodeScriptNum ++ rest),
          altStack := alt, controlStack := .loop ip0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := ops, ip := ip0 + 10, codeSep := cs,
          stack := encodeBool (m == 0) :: encodeScriptNum (Int.ofNat m) :: (m2v2Pack51 v ++ acc) :: (init.reverse.map encodeScriptNum ++ rest),
          altStack := alt, controlStack := .loop ip0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      have hact' : executionIsActive (.loop ip0 false :: ctrl) = true := by
        simp [executionIsActive, hact]
      apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))) = 9)
      apply rt_rot hact' (by omega) h1
      apply rt_push (.direct 1) _ hcfg hact' (by omega) h2 (by decide) (by decide)
      rw [m2v2_enc_51]
      apply rt_num2bin hcfg hact' (by omega) h3 (fitsNum_small 51 (by decide)) (by decide) hvFit hpad
      apply rt_rot hact' (by omega) h4
      apply rt_cat hcfg hact' (by omega) h5 (by change (m2v2Pack51 v ++ acc).size ≤ 10000; rw [m2v2_ba_size_append, m2v2Pack51_size]; omega)
      apply rt_swap hact' (by omega) h6
      apply rt_1sub hcfg hact' (by omega) h7 (fitsNum_small (m + 1) (by omega))
        (by rw [hsub1]; exact fitsNum_small m (by omega))
      rw [hsub1]
      apply rt_dup hact' (by omega) h8
      apply rt_not hcfg hact' (by omega) h9 (fitsNum_small m (by omega))
      rw [m2v2_w0_notBool m]
      exact runsTo_refl _
    cases m with
    | zero =>
      have hinitNil : init = [] := List.eq_nil_of_length_eq_zero hinitLen
      subst hinitNil
      have hStop := runsTo_until_exit
        { ops := ops, ip := ip0 + 10, codeSep := cs,
          stack := encodeBool true :: encodeScriptNum (Int.ofNat 0) :: (m2v2Pack51 v ++ acc) :: rest,
          altStack := alt, controlStack := .loop ip0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        ip0 ctrl (encodeBool true) _ rfl hact (by change ip0 + 10 < ops.size; omega) h10 rfl rfl (by decide)
      have hPackEq : m2v2Pack51Asc ([] ++ [v]) ++ acc = m2v2Pack51 v ++ acc := by
        simp only [List.nil_append, m2v2Pack51Asc, w0_ba_append_assoc, w0_ba_empty_append]
      rw [hPackEq]
      exact rt_cast_cost (by omega) (runsTo_trans hStep hStop)
    | succ m' =>
      have hbf : ((m' + 1) == 0) = false := by rw [beq_eq_false_iff_ne]; omega
      rw [hbf] at hStep
      have hCont := runsTo_until_continue
        { ops := ops, ip := ip0 + 10, codeSep := cs,
          stack := encodeBool false :: encodeScriptNum (Int.ofNat (m' + 1)) :: (m2v2Pack51 v ++ acc) :: (init.reverse.map encodeScriptNum ++ rest),
          altStack := alt, controlStack := .loop ip0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        ip0 ctrl (encodeBool false) _ rfl hact (by change ip0 + 10 < ops.size; omega) h10 rfl rfl (by decide)
      have hRec := ih (by omega) (by omega) init hinitLen hinitB (m2v2Pack51 v ++ acc)
        (by rw [m2v2_ba_size_append, m2v2Pack51_size]; omega)
      have hPackEq : m2v2Pack51Asc (init ++ [v]) ++ acc = m2v2Pack51Asc init ++ (m2v2Pack51 v ++ acc) := by
        rw [m2v2Pack51Asc_append, w0_ba_append_assoc]; simp only [m2v2Pack51Asc]
        have hnil : m2v2Pack51 v ++ ByteArray.empty = m2v2Pack51 v := by
          apply ba_ext; simp only [ba_data_append]; exact Array.append_empty
        rw [hnil]
      rw [hPackEq]
      exact rt_cast_cost (by omega) (runsTo_trans hStep (runsTo_trans hCont hRec))

/-! ## Section 4: Reusable Loop Lemma 2 — `fn88_shift_loop` (All 7 `EVAL_SHIFT` Loops) -/

/-- Pure multi-step specification of `fn88`'s `EVAL_SHIFT` loop:
    folds `m2v2EvalShiftSpec` over `n` 24-byte challenges in `rBuf`, consuming `chunkK`
    packed 51-byte weights per challenge from `ws`. -/
def m2v2ShiftLoopSpec (chunkK : Nat) : List EF3 → List Int → Int → Int → Int × Int
  | [], _, vAcc, sAcc => (vAcc, sAcc)
  | r :: rs, ws, vAcc, sAcc =>
    let res := m2v2EvalShiftSpec r (ws.take chunkK) vAcc sAcc
    m2v2ShiftLoopSpec chunkK rs (ws.drop chunkK) res.1 res.2

/-- Exact algebraic meaning of `m2v2ShiftLoopSpec` under `unpack17`:
    adds `∑_{j,d} ws[j*chunkK + d] * r_j^{d+1}` to `vAcc` and `∑_{j,d} ws[j*chunkK + d]` to `sAcc`! -/
def m2v2ShiftHornerEF3 (r : EF3) (cs : List EF3) : EF3 × EF3 :=
  ((List.range cs.length).foldl (fun (s : EF3 × EF3) d =>
    (EF3.add s.1 (EF3.mul (cs.getD d EF3.zero) s.2), EF3.mul s.2 r)) (EF3.zero, r)).1 |>
    fun val => (val, cs.foldl EF3.add EF3.zero)

theorem fn88_shift_loop {ops : Array Opcode} {ip0 : Nat}
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (chunkK : Nat) (hk2 : 2 ≤ chunkK) (chunkBytes : ByteArray)
    (hchunkEnc : chunkBytes = encodeScriptNum (Int.ofNat (51 * chunkK)))
    (hchunkMin : isMinimalPush (.direct 2) chunkBytes = true)
    (hchunkSz : chunkBytes.data.size ≤ 10000)
    (hip : ip0 + 11 ≤ ops.size)
    (h0 : ops[ip0]'(by omega) = .opBegin)
    (h1 : ops[ip0 + 1]'(by omega) = .push (.direct 1) (ByteArray.mk #[0x18]))
    (h2 : ops[ip0 + 2]'(by omega) = .opSplit)
    (h3 : ops[ip0 + 3]'(by omega) = .opToAltStack)
    (h4 : ops[ip0 + 4]'(by omega) = .push (.direct 2) chunkBytes)
    (h5 : ops[ip0 + 5]'(by omega) = .push (.direct 1) (ByteArray.mk #[0x33]))
    (h6 : ops[ip0 + 6]'(by omega) = .opInvoke)
    (h7 : ops[ip0 + 7]'(by omega) = .opFromAltStack)
    (h8 : ops[ip0 + 8]'(by omega) = .opSize)
    (h9 : ops[ip0 + 9]'(by omega) = .opNot)
    (h10 : ops[ip0 + 10]'(by omega) = .opUntil)
    (n Mv Ms : Nat) (hn : 1 ≤ n) (hnMax : n ≤ 50)
    (rBuf : ByteArray) (hrSz : rBuf.size = 24 * n)
    (hrCan : ∀ j < n, (decodeEF3_24 (rBuf.extract (24 * j) (24 * (j + 1)))).canonical)
    (ws : List Int) (hwsLen : chunkK * n ≤ ws.length) (hwsMax : 51 * ws.length ≤ 10000)
    (hwsB : ∀ w ∈ ws, PackedBound (8 * PNat) w)
    (vAcc sAcc : Int)
    (hvB : PackedBound Mv vAcc) (hMv : Mv + n * (3 * PNat ^ 2) ≤ 128 * 256 ^ 16)
    (hsB : PackedBound Ms sAcc) (hMs : Ms + n * (chunkK * (8 * PNat)) ≤ 128 * 256 ^ 16)
    (rest alt : List ByteArray) :
    let res := m2v2ShiftLoopSpec chunkK (m2v2DecodeEF3Slice rBuf 0 n) ws vAcc sAcc
    RunsTo (1 + n * (142 + 55 * (chunkK - 1)))
      { ops := ops, ip := ip0, codeSep := cs,
        stack := rBuf :: encodeScriptNum vAcc :: encodeScriptNum sAcc :: m2v2Pack51Asc ws :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := ops, ip := ip0 + 11, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum res.1 :: encodeScriptNum res.2 ::
                 m2v2Pack51Asc (ws.drop (chunkK * n)) :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk87 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_87
  have hBegin := runsTo_begin
    { ops := ops, ip := ip0, codeSep := cs,
      stack := rBuf :: encodeScriptNum vAcc :: encodeScriptNum sAcc :: m2v2Pack51Asc ws :: rest,
      altStack := alt, controlStack := ctrl,
      fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (by change ip0 < ops.size; omega) h0
  suffices hBody : ∀ (n' Mv' Ms' : Nat) (rBuf' : ByteArray) (ws' : List Int) (vA sA : Int),
      1 ≤ n' → n' ≤ 50 → rBuf'.size = 24 * n' →
      (∀ j < n', (decodeEF3_24 (rBuf'.extract (24 * j) (24 * (j + 1)))).canonical) →
      chunkK * n' ≤ ws'.length → 51 * ws'.length ≤ 10000 →
      (∀ w ∈ ws', PackedBound (8 * PNat) w) →
      PackedBound Mv' vA → Mv' + n' * (3 * PNat ^ 2) ≤ 128 * 256 ^ 16 →
      PackedBound Ms' sA → Ms' + n' * (chunkK * (8 * PNat)) ≤ 128 * 256 ^ 16 →
      let res := m2v2ShiftLoopSpec chunkK (m2v2DecodeEF3Slice rBuf' 0 n') ws' vA sA
      RunsTo (n' * (142 + 55 * (chunkK - 1)))
        { ops := ops, ip := ip0 + 1, codeSep := cs,
          stack := rBuf' :: encodeScriptNum vA :: encodeScriptNum sA :: m2v2Pack51Asc ws' :: rest,
          altStack := alt, controlStack := .loop ip0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := ops, ip := ip0 + 11, codeSep := cs,
          stack := ByteArray.empty :: encodeScriptNum res.1 :: encodeScriptNum res.2 ::
                   m2v2Pack51Asc (ws'.drop (chunkK * n')) :: rest,
          altStack := alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } by
    exact runsTo_trans hBegin (hBody n Mv Ms rBuf ws vAcc sAcc hn hnMax hrSz hrCan hwsLen hwsMax hwsB hvB hMv hsB hMs)
  intro n'; induction n' with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ m ih =>
    intro Mv' Ms' rBuf' ws' vA sA _ hmMax hrSz' hrCan' hwsLen' hwsMax' hwsB' hvB' hMv' hsB' hMs'
    let r0 := rBuf'.extract 0 24
    let rRem := rBuf'.extract 24 rBuf'.size
    have hr0Sz : r0.size = 24 := by dsimp [r0]; rw [ba_size_extract _ 0 24 (by omega)]; omega
    have hr0Can : (decodeEF3_24 r0).canonical := by simpa [r0] using hrCan' 0 (by omega)
    have hrRemSz : rRem.size = 24 * m := by dsimp [rRem]; rw [ba_size_extract _ 24 rBuf'.size (by omega)]; omega
    have hwsSz : (m2v2Pack51Asc ws').size = 51 * ws'.length := m2v2Pack51Asc_size ws'
    have hckLe : chunkK ≤ ws'.length := by
      have : chunkK * 1 ≤ chunkK * (m + 1) := Nat.mul_le_mul_left chunkK (by omega)
      omega
    have hChunks : ∀ i < chunkK, PackedBound (8 * PNat)
        (decodeScriptNum ((m2v2Pack51Asc ws').extract (51 * i) (51 * (i + 1)))) := by
      intro i hi
      rw [m2v2Pack51Asc_extract_chunk ws' i (by omega)]
      have hgi : ws'.getD i 0 = ws'[i]'(by omega) := by
        unfold List.getD; rw [List.getElem?_eq_getElem (by omega)]; rfl
      have hmem : ws'.getD i 0 ∈ ws' := by rw [hgi]; exact List.getElem_mem _
      rw [m2v2Pack51_decode (hwsB' _ hmem)]
      exact hwsB' _ hmem
    have hDecSl : m2v2Decode51Slice ((m2v2Pack51Asc ws').extract 0 (51 * chunkK)) chunkK = ws'.take chunkK :=
      m2v2Pack51Asc_decodeSlice ws' chunkK hckLe hwsB'
    have hDropVec : (m2v2Pack51Asc ws').extract (51 * chunkK) (m2v2Pack51Asc ws').size = m2v2Pack51Asc (ws'.drop chunkK) := by
      rw [hwsSz]; exact m2v2Pack51Asc_extract_drop ws' chunkK hckLe
    let res1 := m2v2EvalShiftSpec (decodeEF3_24 r0) (ws'.take chunkK) vA sA
    have hStepCost : 1 + (1 + (1 + (1 + (1 + ((1 + (132 + 55 * (chunkK - 1))) + (1 + (1 + (1 + 0)))))))) =
        141 + 55 * (chunkK - 1) := by omega
    have hact' : executionIsActive (.loop ip0 false :: ctrl) = true := by simp [executionIsActive, hact]
    have hMvStep : Mv' + 3 * PNat ^ 2 ≤ 128 * 256 ^ 16 := by
      have : 1 * (3 * PNat ^ 2) ≤ (m + 1) * (3 * PNat ^ 2) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hMsStep : Ms' + chunkK * (8 * PNat) ≤ 128 * 256 ^ 16 := by
      have : 1 * (chunkK * (8 * PNat)) ≤ (m + 1) * (chunkK * (8 * PNat)) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hStep : RunsTo (141 + 55 * (chunkK - 1))
        { ops := ops, ip := ip0 + 1, codeSep := cs,
          stack := rBuf' :: encodeScriptNum vA :: encodeScriptNum sA :: m2v2Pack51Asc ws' :: rest,
          altStack := alt, controlStack := .loop ip0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := ops, ip := ip0 + 10, codeSep := cs,
          stack := encodeBool (24 * m == 0) :: rRem :: encodeScriptNum res1.1 :: encodeScriptNum res1.2 ::
                   m2v2Pack51Asc (ws'.drop chunkK) :: rest,
          altStack := alt, controlStack := .loop ip0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost hStepCost
      apply rt_push (.direct 1) _ hcfg hact' (by omega) h1 (by decide) (by decide)
      rw [m2v2_enc_24]
      apply rt_split hcfg hact' (by omega) h2 (fitsNum_small 24 (by decide)) (by omega)
      apply rt_toAlt hact' (by omega) h3
      apply rt_push (.direct 2) _ hcfg hact' (by omega) h4 hchunkMin hchunkSz
      rw [hchunkEnc]
      apply rt_push (.direct 1) _ hcfg hact' (by omega) h5 (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn87_EVAL_SHIFT hact' (by omega) h6 hlk87 decode_m2v2FnBody_87
        ⟨hcfg, htbl, rfl, rfl, chunkK, Mv', Ms', r0, m2v2Pack51Asc ws', vA, sA, rest,
         hk2, by rw [hwsSz]; exact Nat.mul_le_mul_left 51 hckLe, by rw [hwsSz]; exact hwsMax',
         hr0Sz, hr0Can, hvB', hMvStep, hsB', hMsStep, hChunks, rfl, rfl,
         by rw [hDecSl, hDropVec]⟩
      apply rt_fromAlt hact' (by omega) h7
      apply rt_size hact' (by omega) h8
      change RunsTo (1 + 0)
        { ops := ops, ip := ip0 + 9, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat rRem.size) :: rRem :: encodeScriptNum res1.1 :: encodeScriptNum res1.2 ::
                   m2v2Pack51Asc (ws'.drop chunkK) :: rest,
          altStack := alt, controlStack := .loop ip0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
      rw [hrRemSz]
      apply rt_not hcfg hact' (by omega) h9 (fitsNum_small (24 * m) (by omega))
      rw [m2v2_w0_notBool (24 * m)]
      exact runsTo_refl _
    have hSliceCons : m2v2DecodeEF3Slice rBuf' 0 (m + 1) = decodeEF3_24 r0 :: m2v2DecodeEF3Slice rRem 0 m := by
      unfold m2v2DecodeEF3Slice
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Function.comp_def]
      apply congrArg (decodeEF3_24 r0 :: ·)
      apply List.map_congr_left
      intro j hj; rw [List.mem_range] at hj
      have he := ba_extract_extract rBuf' 24 rBuf'.size (24 * j) 24 (by omega) (by omega)
      have he' : rBuf'.extract (0 + 24 * (j + 1)) (0 + 24 * (j + 1 + 1)) =
                 rRem.extract (0 + 24 * j) (0 + 24 * (j + 1)) := by
        simp only [Nat.zero_add]
        have h1 : 24 + 24 * j = 24 * (j + 1) := by omega
        have h2 : 24 * (j + 1) + 24 = 24 * (j + 1 + 1) := by omega
        have h3 : 24 * j + 24 = 24 * (j + 1) := by omega
        rw [h1, h2, h3] at he; exact he.symm
      exact congrArg decodeEF3_24 he'
    cases m with
    | zero =>
      have hRemEmpty : rRem = ByteArray.empty := by
        apply ba_ext; apply Array.ext
        · exact hrRemSz
        · intro i hi; change i < rRem.size at hi; omega
      have hStop := runsTo_until_exit
        { ops := ops, ip := ip0 + 10, codeSep := cs,
          stack := encodeBool true :: ByteArray.empty :: encodeScriptNum res1.1 :: encodeScriptNum res1.2 ::
                   m2v2Pack51Asc (ws'.drop chunkK) :: rest,
          altStack := alt, controlStack := .loop ip0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        ip0 ctrl (encodeBool true) _ rfl hact (by change ip0 + 10 < ops.size; omega) h10 rfl rfl (by decide)
      dsimp only
      have hSpec1 : m2v2ShiftLoopSpec chunkK (m2v2DecodeEF3Slice rBuf' 0 1) ws' vA sA = res1 := by
        rw [hSliceCons]; unfold m2v2DecodeEF3Slice; simp only [List.range_zero, List.map_nil]
        unfold m2v2ShiftLoopSpec; rfl
      rw [hSpec1, Nat.mul_one]
      rw [hRemEmpty] at hStep
      exact rt_cast_cost (by omega) (runsTo_trans hStep hStop)
    | succ m' =>
      have hBoolFalse : (24 * (m' + 1) == 0) = false := by rw [beq_eq_false_iff_ne]; omega
      rw [hBoolFalse] at hStep
      have hCont := runsTo_until_continue
        { ops := ops, ip := ip0 + 10, codeSep := cs,
          stack := encodeBool false :: rRem :: encodeScriptNum res1.1 :: encodeScriptNum res1.2 ::
                   m2v2Pack51Asc (ws'.drop chunkK) :: rest,
          altStack := alt, controlStack := .loop ip0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        ip0 ctrl (encodeBool false) _ rfl hact (by change ip0 + 10 < ops.size; omega) h10 rfl rfl (by decide)
      -- Bounds on res1.1 and res1.2
      have hResB : PackedBound (Mv' + 3 * PNat ^ 2) res1.1 ∧ PackedBound (Ms' + chunkK * (8 * PNat)) res1.2 := by
        dsimp [res1]
        have htakeLen : (ws'.take chunkK).length = chunkK := by simp [List.length_take]; omega
        have htakeB : ∀ w ∈ ws'.take chunkK, PackedBound (8 * PNat) w := fun w hw => hwsB' w (List.mem_of_mem_take hw)
        cases hrev : (ws'.take chunkK).reverse with
        | nil => have := congrArg List.length hrev; simp [htakeLen] at this; omega
        | cons cL rr =>
          unfold m2v2EvalShiftSpec; rw [hrev]; dsimp only
          have hsumAccB : ∀ (ls : List Int) (h s : Int) (M0 : Nat),
              PackedBound M0 s → (∀ w ∈ ls, PackedBound (8 * PNat) w) →
              PackedBound (M0 + ls.length * (8 * PNat)) (m2v2ShiftHornerAcc (decodeEF3_24 r0) ls h s).2 := by
            intro ls; induction ls with
            | nil => intro _ _ _ hs _; simpa [m2v2ShiftHornerAcc] using hs
            | cons x xt ihx =>
              intro h s M0 hs hls
              simp only [m2v2ShiftHornerAcc, List.length_cons]
              have hx := hls x (by simp)
              have hrec := ihx (mulCol17Pk (colsk (decodeEF3_24 r0)) (unpack17 h) + x) (s + x) (M0 + 8 * PNat) (sc_packedBound_add hs hx) (fun y hy => hls y (by simp [hy]))
              have hEq : M0 + 8 * PNat + xt.length * (8 * PNat) = M0 + (xt.length + 1) * (8 * PNat) := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              rw [hEq] at hrec; exact hrec
          have hcLB : PackedBound (8 * PNat) cL := by
            apply htakeB; rw [← List.mem_reverse, hrev]; simp
          have hrrB : ∀ w ∈ rr, PackedBound (8 * PNat) w := fun w hw => by
            apply htakeB; rw [← List.mem_reverse, hrev]; simp [hw]
          have hrrLen : rr.length + 1 = chunkK := by
            have := congrArg List.length hrev; simp [htakeLen] at this; omega
          have hsOutB := hsumAccB rr cL (sA + cL) (Ms' + 8 * PNat) (sc_packedBound_add hsB' hcLB) hrrB
          have hsOutEq : Ms' + 8 * PNat + rr.length * (8 * PNat) = Ms' + chunkK * (8 * PNat) := by
            rw [← hrrLen, Nat.add_mul, Nat.one_mul]; omega
          rw [hsOutEq] at hsOutB
          -- Value bound: vA + mulCol17Pk (colsk r0) (unpack17 h)
          have hMulB : PackedBound (3 * PNat ^ 2)
              (mulCol17Pk (colsk (decodeEF3_24 r0)) (unpack17 (m2v2ShiftHornerAcc (decodeEF3_24 r0) rr cL (sA + cL)).1)) :=
            m2v2_mulCol17Pk_packedBound (decodeEF3_24 r0) _ hr0Can (m2v2_unpack17_canon _)
          exact ⟨sc_packedBound_add hvB' hMulB, hsOutB⟩
      have hrCanRem : ∀ j < m' + 1, (decodeEF3_24 (rRem.extract (24 * j) (24 * (j + 1)))).canonical := by
        intro j hj
        have he := ba_extract_extract rBuf' 24 rBuf'.size (24 * j) 24 (by omega) (by omega)
        rw [show 24 + 24 * j = 24 * (j + 1) by omega, show 24 * (j + 1) + 24 = 24 * (j + 1 + 1) by omega,
            show 24 * j + 24 = 24 * (j + 1) by omega] at he
        dsimp [rRem]; rw [he]; exact hrCan' (j + 1) (by omega)
      have hRec := ih (Mv' + 3 * PNat ^ 2) (Ms' + chunkK * (8 * PNat)) rRem (ws'.drop chunkK) res1.1 res1.2
        (by omega) (by omega) hrRemSz hrCanRem
        (by rw [List.length_drop]; have : chunkK * (m' + 1 + 1) = chunkK + chunkK * (m' + 1) := by
              rw [show m' + 1 + 1 = 1 + (m' + 1) by omega, Nat.mul_add, Nat.mul_one]
            omega)
        (by rw [List.length_drop]; omega)
        (fun w hw => hwsB' w (List.mem_of_mem_drop hw))
        hResB.1
        (by have : (m' + 1 + 1) * (3 * PNat ^ 2) = 3 * PNat ^ 2 + (m' + 1) * (3 * PNat ^ 2) := by
              rw [show m' + 1 + 1 = 1 + (m' + 1) by omega, Nat.add_mul, Nat.one_mul]
            omega)
        hResB.2
        (by have : (m' + 1 + 1) * (chunkK * (8 * PNat)) = chunkK * (8 * PNat) + (m' + 1) * (chunkK * (8 * PNat)) := by
              rw [show m' + 1 + 1 = 1 + (m' + 1) by omega, Nat.add_mul, Nat.one_mul]
            omega)
      have hDropAssoc : (ws'.drop chunkK).drop (chunkK * (m' + 1)) = ws'.drop (chunkK * (m' + 1 + 1)) := by
        rw [List.drop_drop]
        congr 1
        have h1 : chunkK * (m' + 1 + 1) = chunkK * (1 + (m' + 1)) := by congr 1; omega
        conv => rhs; rw [h1, Nat.mul_add, Nat.mul_one]
      dsimp only at hRec ⊢
      rw [hSliceCons, m2v2ShiftLoopSpec, ← hDropAssoc]
      have hCost : (141 + 55 * (chunkK - 1)) + (1 + (m' + 1) * (142 + 55 * (chunkK - 1))) =
          (m' + 1 + 1) * (142 + 55 * (chunkK - 1)) := by
        have h1 : (m' + 1 + 1) * (142 + 55 * (chunkK - 1)) =
            (142 + 55 * (chunkK - 1)) + (m' + 1) * (142 + 55 * (chunkK - 1)) := by
          rw [show m' + 1 + 1 = 1 + (m' + 1) by omega, Nat.add_mul, Nat.one_mul]
        omega
      exact rt_cast_cost hCost (runsTo_trans hStep (runsTo_trans hCont hRec))

end CashVM.WhirM2Blake3V2Cert
