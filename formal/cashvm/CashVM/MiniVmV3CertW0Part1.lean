import CashVM.MiniVmV3Spec

/-!
# CashVM.MiniVmV3CertW0Part1

Part 1 of direct zero-`sorry` Lean 4 bytecode certification of shipped `mv3FnBody_85`
(`EVAL_W0`, 810 ops, 4 loops, 0 branches) extracted from `minivm-v3/code/blob1.hex`:
- Balanced-tree O(log N) opcode indexing (`mv3Fn85_op_c0..c20`, `mv3FnOps_85_size = 810`)
- Shared `EF3` / `PackedBound` / `P_PK` / `MULE_PK` (1P×4P) / `UNPK_SK` / `dotZc` helpers
- `mv3Fn85_phases12` (`ip = 0..263`): 54-column witness weight (`32` base + `22` digit) + `N_NEXT = 11` shift weight → `encodeEF3_24 witVal`
- `mv3Fn85_phase3a` (`ip = 263..299`), `mv3Fn85_loop1_sumSh` (`ip = 299..317`), `mv3Fn85_loop2_copy14` (`ip = 317..330`)

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV3Cert

set_option maxRecDepth 4000

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec CashVM.MiniVmV2Cert
open CashVM.MiniVmV3Bytes CashVM.MiniVmV3Decode CashVM.MiniVmV3Spec

/-! ## Section 1: O(log N) Indexing into `mv3FnOps_85` (810 ops) -/

private theorem mv3Fn85_sz_c0 : mv3Fn_85__c0.size = 40 := rfl
private theorem mv3Fn85_sz_c1 : mv3Fn_85__c1.size = 40 := rfl
private theorem mv3Fn85_sz_c2 : mv3Fn_85__c2.size = 40 := rfl
private theorem mv3Fn85_sz_c3 : mv3Fn_85__c3.size = 40 := rfl
private theorem mv3Fn85_sz_c4 : mv3Fn_85__c4.size = 40 := rfl
private theorem mv3Fn85_sz_c5 : mv3Fn_85__c5.size = 40 := rfl
private theorem mv3Fn85_sz_c6 : mv3Fn_85__c6.size = 40 := rfl
private theorem mv3Fn85_sz_c7 : mv3Fn_85__c7.size = 40 := rfl
private theorem mv3Fn85_sz_c8 : mv3Fn_85__c8.size = 40 := rfl
private theorem mv3Fn85_sz_c9 : mv3Fn_85__c9.size = 40 := rfl
private theorem mv3Fn85_sz_c10 : mv3Fn_85__c10.size = 40 := rfl
private theorem mv3Fn85_sz_c11 : mv3Fn_85__c11.size = 40 := rfl
private theorem mv3Fn85_sz_c12 : mv3Fn_85__c12.size = 40 := rfl
private theorem mv3Fn85_sz_c13 : mv3Fn_85__c13.size = 40 := rfl
private theorem mv3Fn85_sz_c14 : mv3Fn_85__c14.size = 40 := rfl
private theorem mv3Fn85_sz_c15 : mv3Fn_85__c15.size = 40 := rfl
private theorem mv3Fn85_sz_c16 : mv3Fn_85__c16.size = 40 := rfl
private theorem mv3Fn85_sz_c17 : mv3Fn_85__c17.size = 40 := rfl
private theorem mv3Fn85_sz_c18 : mv3Fn_85__c18.size = 40 := rfl
private theorem mv3Fn85_sz_c19 : mv3Fn_85__c19.size = 40 := rfl
private theorem mv3Fn85_sz_c20 : mv3Fn_85__c20.size = 10 := rfl

private theorem mv3Fn85_sz_t0_0 : mv3Fn_85__t0_0.size = 80 := by simp [mv3Fn_85__t0_0, Array.size_append, mv3Fn85_sz_c0, mv3Fn85_sz_c1]
private theorem mv3Fn85_sz_t0_1 : mv3Fn_85__t0_1.size = 80 := by simp [mv3Fn_85__t0_1, Array.size_append, mv3Fn85_sz_c2, mv3Fn85_sz_c3]
private theorem mv3Fn85_sz_t0_2 : mv3Fn_85__t0_2.size = 80 := by simp [mv3Fn_85__t0_2, Array.size_append, mv3Fn85_sz_c4, mv3Fn85_sz_c5]
private theorem mv3Fn85_sz_t0_3 : mv3Fn_85__t0_3.size = 80 := by simp [mv3Fn_85__t0_3, Array.size_append, mv3Fn85_sz_c6, mv3Fn85_sz_c7]
private theorem mv3Fn85_sz_t0_4 : mv3Fn_85__t0_4.size = 80 := by simp [mv3Fn_85__t0_4, Array.size_append, mv3Fn85_sz_c8, mv3Fn85_sz_c9]
private theorem mv3Fn85_sz_t0_5 : mv3Fn_85__t0_5.size = 80 := by simp [mv3Fn_85__t0_5, Array.size_append, mv3Fn85_sz_c10, mv3Fn85_sz_c11]
private theorem mv3Fn85_sz_t0_6 : mv3Fn_85__t0_6.size = 80 := by simp [mv3Fn_85__t0_6, Array.size_append, mv3Fn85_sz_c12, mv3Fn85_sz_c13]
private theorem mv3Fn85_sz_t0_7 : mv3Fn_85__t0_7.size = 80 := by simp [mv3Fn_85__t0_7, Array.size_append, mv3Fn85_sz_c14, mv3Fn85_sz_c15]
private theorem mv3Fn85_sz_t0_8 : mv3Fn_85__t0_8.size = 80 := by simp [mv3Fn_85__t0_8, Array.size_append, mv3Fn85_sz_c16, mv3Fn85_sz_c17]
private theorem mv3Fn85_sz_t0_9 : mv3Fn_85__t0_9.size = 80 := by simp [mv3Fn_85__t0_9, Array.size_append, mv3Fn85_sz_c18, mv3Fn85_sz_c19]
private theorem mv3Fn85_sz_t1_0 : mv3Fn_85__t1_0.size = 160 := by simp [mv3Fn_85__t1_0, Array.size_append, mv3Fn85_sz_t0_0, mv3Fn85_sz_t0_1]
private theorem mv3Fn85_sz_t1_1 : mv3Fn_85__t1_1.size = 160 := by simp [mv3Fn_85__t1_1, Array.size_append, mv3Fn85_sz_t0_2, mv3Fn85_sz_t0_3]
private theorem mv3Fn85_sz_t1_2 : mv3Fn_85__t1_2.size = 160 := by simp [mv3Fn_85__t1_2, Array.size_append, mv3Fn85_sz_t0_4, mv3Fn85_sz_t0_5]
private theorem mv3Fn85_sz_t1_3 : mv3Fn_85__t1_3.size = 160 := by simp [mv3Fn_85__t1_3, Array.size_append, mv3Fn85_sz_t0_6, mv3Fn85_sz_t0_7]
private theorem mv3Fn85_sz_t1_4 : mv3Fn_85__t1_4.size = 160 := by simp [mv3Fn_85__t1_4, Array.size_append, mv3Fn85_sz_t0_8, mv3Fn85_sz_t0_9]
private theorem mv3Fn85_sz_t2_0 : mv3Fn_85__t2_0.size = 320 := by simp [mv3Fn_85__t2_0, Array.size_append, mv3Fn85_sz_t1_0, mv3Fn85_sz_t1_1]
private theorem mv3Fn85_sz_t2_1 : mv3Fn_85__t2_1.size = 320 := by simp [mv3Fn_85__t2_1, Array.size_append, mv3Fn85_sz_t1_2, mv3Fn85_sz_t1_3]
private theorem mv3Fn85_sz_t2_2 : mv3Fn_85__t2_2.size = 170 := by simp [mv3Fn_85__t2_2, Array.size_append, mv3Fn85_sz_t1_4, mv3Fn85_sz_c20]
private theorem mv3Fn85_sz_t3_0 : mv3Fn_85__t3_0.size = 640 := by simp [mv3Fn_85__t3_0, Array.size_append, mv3Fn85_sz_t2_0, mv3Fn85_sz_t2_1]

theorem mv3FnOps_85_size : mv3FnOps_85.size = 810 := by
  simp [mv3FnOps_85, Array.size_append, mv3Fn85_sz_t3_0, mv3Fn85_sz_t2_2]

theorem mv3Fn85_op_c0 (i : Nat) (hi : i < 40) : mv3FnOps_85[i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c0[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t3_0]; omega)]
  unfold mv3Fn_85__t3_0; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t2_0]; omega)]
  unfold mv3Fn_85__t2_0; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t1_0]; omega)]
  unfold mv3Fn_85__t1_0; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t0_0]; omega)]
  unfold mv3Fn_85__t0_0; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_c0]; omega)]; rfl

theorem mv3Fn85_op_c1 (i : Nat) (hi : i < 40) : mv3FnOps_85[40 + i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c1[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t3_0]; omega)]
  unfold mv3Fn_85__t3_0; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t2_0]; omega)]
  unfold mv3Fn_85__t2_0; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t1_0]; omega)]
  unfold mv3Fn_85__t1_0; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t0_0]; omega)]
  unfold mv3Fn_85__t0_0; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_c0]; omega)]
  simp only [mv3Fn85_sz_c0, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn85_op_c2 (i : Nat) (hi : i < 40) : mv3FnOps_85[80 + i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c2[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t3_0]; omega)]
  unfold mv3Fn_85__t3_0; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t2_0]; omega)]
  unfold mv3Fn_85__t2_0; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t1_0]; omega)]
  unfold mv3Fn_85__t1_0; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t0_0]; omega)]
  simp only [mv3Fn85_sz_t0_0, show 80 + i - 80 = i by omega]
  unfold mv3Fn_85__t0_1; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_c2]; omega)]; rfl

theorem mv3Fn85_op_c3 (i : Nat) (hi : i < 40) : mv3FnOps_85[120 + i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c3[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t3_0]; omega)]
  unfold mv3Fn_85__t3_0; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t2_0]; omega)]
  unfold mv3Fn_85__t2_0; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t1_0]; omega)]
  unfold mv3Fn_85__t1_0; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t0_0]; omega)]
  simp only [mv3Fn85_sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold mv3Fn_85__t0_1; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_c2]; omega)]
  simp only [mv3Fn85_sz_c2, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn85_op_c4 (i : Nat) (hi : i < 40) : mv3FnOps_85[160 + i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c4[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t3_0]; omega)]
  unfold mv3Fn_85__t3_0; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t2_0]; omega)]
  unfold mv3Fn_85__t2_0; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t1_0]; omega)]
  simp only [mv3Fn85_sz_t1_0, show 160 + i - 160 = i by omega]
  unfold mv3Fn_85__t1_1; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t0_2]; omega)]
  unfold mv3Fn_85__t0_2; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_c4]; omega)]; rfl

theorem mv3Fn85_op_c5 (i : Nat) (hi : i < 40) : mv3FnOps_85[200 + i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c5[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t3_0]; omega)]
  unfold mv3Fn_85__t3_0; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t2_0]; omega)]
  unfold mv3Fn_85__t2_0; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t1_0]; omega)]
  simp only [mv3Fn85_sz_t1_0, show 200 + i - 160 = 40 + i by omega]
  unfold mv3Fn_85__t1_1; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t0_2]; omega)]
  unfold mv3Fn_85__t0_2; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_c4]; omega)]
  simp only [mv3Fn85_sz_c4, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn85_op_c6 (i : Nat) (hi : i < 40) : mv3FnOps_85[240 + i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c6[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t3_0]; omega)]
  unfold mv3Fn_85__t3_0; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t2_0]; omega)]
  unfold mv3Fn_85__t2_0; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t1_0]; omega)]
  simp only [mv3Fn85_sz_t1_0, show 240 + i - 160 = 80 + i by omega]
  unfold mv3Fn_85__t1_1; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t0_2]; omega)]
  simp only [mv3Fn85_sz_t0_2, show 80 + i - 80 = i by omega]
  unfold mv3Fn_85__t0_3; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_c6]; omega)]; rfl

theorem mv3Fn85_op_c7 (i : Nat) (hi : i < 40) : mv3FnOps_85[280 + i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c7[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t3_0]; omega)]
  unfold mv3Fn_85__t3_0; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t2_0]; omega)]
  unfold mv3Fn_85__t2_0; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t1_0]; omega)]
  simp only [mv3Fn85_sz_t1_0, show 280 + i - 160 = 120 + i by omega]
  unfold mv3Fn_85__t1_1; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t0_2]; omega)]
  simp only [mv3Fn85_sz_t0_2, show 120 + i - 80 = 40 + i by omega]
  unfold mv3Fn_85__t0_3; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_c6]; omega)]
  simp only [mv3Fn85_sz_c6, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn85_op_c8 (i : Nat) (hi : i < 40) : mv3FnOps_85[320 + i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c8[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t3_0]; omega)]
  unfold mv3Fn_85__t3_0; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t2_0]; omega)]
  simp only [mv3Fn85_sz_t2_0, show 320 + i - 320 = i by omega]
  unfold mv3Fn_85__t2_1; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t1_2]; omega)]
  unfold mv3Fn_85__t1_2; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t0_4]; omega)]
  unfold mv3Fn_85__t0_4; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_c8]; omega)]; rfl

theorem mv3Fn85_op_c9 (i : Nat) (hi : i < 40) : mv3FnOps_85[360 + i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c9[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t3_0]; omega)]
  unfold mv3Fn_85__t3_0; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t2_0]; omega)]
  simp only [mv3Fn85_sz_t2_0, show 360 + i - 320 = 40 + i by omega]
  unfold mv3Fn_85__t2_1; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t1_2]; omega)]
  unfold mv3Fn_85__t1_2; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t0_4]; omega)]
  unfold mv3Fn_85__t0_4; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_c8]; omega)]
  simp only [mv3Fn85_sz_c8, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn85_op_c10 (i : Nat) (hi : i < 40) : mv3FnOps_85[400 + i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c10[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t3_0]; omega)]
  unfold mv3Fn_85__t3_0; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t2_0]; omega)]
  simp only [mv3Fn85_sz_t2_0, show 400 + i - 320 = 80 + i by omega]
  unfold mv3Fn_85__t2_1; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t1_2]; omega)]
  unfold mv3Fn_85__t1_2; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t0_4]; omega)]
  simp only [mv3Fn85_sz_t0_4, show 80 + i - 80 = i by omega]
  unfold mv3Fn_85__t0_5; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_c10]; omega)]; rfl

theorem mv3Fn85_op_c11 (i : Nat) (hi : i < 40) : mv3FnOps_85[440 + i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c11[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t3_0]; omega)]
  unfold mv3Fn_85__t3_0; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t2_0]; omega)]
  simp only [mv3Fn85_sz_t2_0, show 440 + i - 320 = 120 + i by omega]
  unfold mv3Fn_85__t2_1; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t1_2]; omega)]
  unfold mv3Fn_85__t1_2; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t0_4]; omega)]
  simp only [mv3Fn85_sz_t0_4, show 120 + i - 80 = 40 + i by omega]
  unfold mv3Fn_85__t0_5; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_c10]; omega)]
  simp only [mv3Fn85_sz_c10, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn85_op_c12 (i : Nat) (hi : i < 40) : mv3FnOps_85[480 + i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c12[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t3_0]; omega)]
  unfold mv3Fn_85__t3_0; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t2_0]; omega)]
  simp only [mv3Fn85_sz_t2_0, show 480 + i - 320 = 160 + i by omega]
  unfold mv3Fn_85__t2_1; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t1_2]; omega)]
  simp only [mv3Fn85_sz_t1_2, show 160 + i - 160 = i by omega]
  unfold mv3Fn_85__t1_3; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t0_6]; omega)]
  unfold mv3Fn_85__t0_6; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_c12]; omega)]; rfl

theorem mv3Fn85_op_c13 (i : Nat) (hi : i < 40) : mv3FnOps_85[520 + i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c13[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t3_0]; omega)]
  unfold mv3Fn_85__t3_0; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t2_0]; omega)]
  simp only [mv3Fn85_sz_t2_0, show 520 + i - 320 = 200 + i by omega]
  unfold mv3Fn_85__t2_1; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t1_2]; omega)]
  simp only [mv3Fn85_sz_t1_2, show 200 + i - 160 = 40 + i by omega]
  unfold mv3Fn_85__t1_3; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t0_6]; omega)]
  unfold mv3Fn_85__t0_6; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_c12]; omega)]
  simp only [mv3Fn85_sz_c12, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn85_op_c14 (i : Nat) (hi : i < 40) : mv3FnOps_85[560 + i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c14[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t3_0]; omega)]
  unfold mv3Fn_85__t3_0; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t2_0]; omega)]
  simp only [mv3Fn85_sz_t2_0, show 560 + i - 320 = 240 + i by omega]
  unfold mv3Fn_85__t2_1; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t1_2]; omega)]
  simp only [mv3Fn85_sz_t1_2, show 240 + i - 160 = 80 + i by omega]
  unfold mv3Fn_85__t1_3; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t0_6]; omega)]
  simp only [mv3Fn85_sz_t0_6, show 80 + i - 80 = i by omega]
  unfold mv3Fn_85__t0_7; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_c14]; omega)]; rfl

theorem mv3Fn85_op_c15 (i : Nat) (hi : i < 40) : mv3FnOps_85[600 + i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c15[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t3_0]; omega)]
  unfold mv3Fn_85__t3_0; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t2_0]; omega)]
  simp only [mv3Fn85_sz_t2_0, show 600 + i - 320 = 280 + i by omega]
  unfold mv3Fn_85__t2_1; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t1_2]; omega)]
  simp only [mv3Fn85_sz_t1_2, show 280 + i - 160 = 120 + i by omega]
  unfold mv3Fn_85__t1_3; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t0_6]; omega)]
  simp only [mv3Fn85_sz_t0_6, show 120 + i - 80 = 40 + i by omega]
  unfold mv3Fn_85__t0_7; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_c14]; omega)]
  simp only [mv3Fn85_sz_c14, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn85_op_c16 (i : Nat) (hi : i < 40) : mv3FnOps_85[640 + i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c16[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t3_0]; omega)]
  simp only [mv3Fn85_sz_t3_0, show 640 + i - 640 = i by omega]
  unfold mv3Fn_85__t2_2; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t1_4]; omega)]
  unfold mv3Fn_85__t1_4; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t0_8]; omega)]
  unfold mv3Fn_85__t0_8; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_c16]; omega)]; rfl

theorem mv3Fn85_op_c17 (i : Nat) (hi : i < 40) : mv3FnOps_85[680 + i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c17[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t3_0]; omega)]
  simp only [mv3Fn85_sz_t3_0, show 680 + i - 640 = 40 + i by omega]
  unfold mv3Fn_85__t2_2; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t1_4]; omega)]
  unfold mv3Fn_85__t1_4; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t0_8]; omega)]
  unfold mv3Fn_85__t0_8; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_c16]; omega)]
  simp only [mv3Fn85_sz_c16, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn85_op_c18 (i : Nat) (hi : i < 40) : mv3FnOps_85[720 + i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c18[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t3_0]; omega)]
  simp only [mv3Fn85_sz_t3_0, show 720 + i - 640 = 80 + i by omega]
  unfold mv3Fn_85__t2_2; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t1_4]; omega)]
  unfold mv3Fn_85__t1_4; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t0_8]; omega)]
  simp only [mv3Fn85_sz_t0_8, show 80 + i - 80 = i by omega]
  unfold mv3Fn_85__t0_9; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_c18]; omega)]; rfl

theorem mv3Fn85_op_c19 (i : Nat) (hi : i < 40) : mv3FnOps_85[760 + i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c19[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t3_0]; omega)]
  simp only [mv3Fn85_sz_t3_0, show 760 + i - 640 = 120 + i by omega]
  unfold mv3Fn_85__t2_2; rw [Array.getElem_append_left (by rw [mv3Fn85_sz_t1_4]; omega)]
  unfold mv3Fn_85__t1_4; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t0_8]; omega)]
  simp only [mv3Fn85_sz_t0_8, show 120 + i - 80 = 40 + i by omega]
  unfold mv3Fn_85__t0_9; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_c18]; omega)]
  simp only [mv3Fn85_sz_c18, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn85_op_c20 (i : Nat) (hi : i < 10) : mv3FnOps_85[800 + i]'(by rw [mv3FnOps_85_size]; omega) = mv3Fn_85__c20[i]'hi := by
  unfold mv3FnOps_85; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t3_0]; omega)]
  simp only [mv3Fn85_sz_t3_0, show 800 + i - 640 = 160 + i by omega]
  unfold mv3Fn_85__t2_2; rw [Array.getElem_append_right (by rw [mv3Fn85_sz_t1_4]; omega)]
  simp only [mv3Fn85_sz_t1_4, show 160 + i - 160 = i by omega]; rfl

/-! ## Section 2: Shared Constants & Algebraic Helpers -/

theorem mv3_w0_enc_18 : ByteArray.mk #[0x12] = encodeScriptNum (Int.ofNat 18) :=
  (encodeScriptNum_of_pos_bytes 18 [0x12] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_w0_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_w0_enc_42 : ByteArray.mk #[0x2a] = encodeScriptNum (Int.ofNat 42) :=
  (encodeScriptNum_of_pos_bytes 42 [0x2a] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_w0_enc_48 : ByteArray.mk #[0x30] = encodeScriptNum (Int.ofNat 48) :=
  (encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_w0_enc_55 : ByteArray.mk #[0x37] = encodeScriptNum (Int.ofNat 55) :=
  (encodeScriptNum_of_pos_bytes 55 [0x37] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_w0_enc_56 : ByteArray.mk #[0x38] = encodeScriptNum (Int.ofNat 56) :=
  (encodeScriptNum_of_pos_bytes 56 [0x38] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_w0_enc_57 : ByteArray.mk #[0x39] = encodeScriptNum (Int.ofNat 57) :=
  (encodeScriptNum_of_pos_bytes 57 [0x39] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_w0_enc_63 : ByteArray.mk #[0x3f] = encodeScriptNum (Int.ofNat 63) :=
  (encodeScriptNum_of_pos_bytes 63 [0x3f] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_w0_enc_64 : ByteArray.mk #[0x40] = encodeScriptNum (Int.ofNat 64) :=
  (encodeScriptNum_of_pos_bytes 64 [0x40] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_w0_enc_72 : ByteArray.mk #[0x48] = encodeScriptNum (Int.ofNat 72) :=
  (encodeScriptNum_of_pos_bytes 72 [0x48] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_w0_enc_76 : ByteArray.mk #[0x4c] = encodeScriptNum (Int.ofNat 76) :=
  (encodeScriptNum_of_pos_bytes 76 [0x4c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_w0_enc_96 : ByteArray.mk #[0x60] = encodeScriptNum (Int.ofNat 96) :=
  (encodeScriptNum_of_pos_bytes 96 [0x60] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_w0_enc_120 : ByteArray.mk #[0x78] = encodeScriptNum (Int.ofNat 120) :=
  (encodeScriptNum_of_pos_bytes 120 [0x78] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_w0_enc_128 : ByteArray.mk #[0x80, 0x00] = encodeScriptNum (Int.ofNat 128) :=
  (encodeScriptNum_of_pos_bytes 128 [0x80] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_w0_enc_144 : ByteArray.mk #[0x90, 0x00] = encodeScriptNum (Int.ofNat 144) :=
  (encodeScriptNum_of_pos_bytes 144 [0x90] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_w0_enc_168 : ByteArray.mk #[0xa8, 0x00] = encodeScriptNum (Int.ofNat 168) :=
  (encodeScriptNum_of_pos_bytes 168 [0xa8] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_w0_enc_192 : ByteArray.mk #[0xc0, 0x00] = encodeScriptNum (Int.ofNat 192) :=
  (encodeScriptNum_of_pos_bytes 192 [0xc0] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_w0_enc_216 : ByteArray.mk #[0xd8, 0x00] = encodeScriptNum (Int.ofNat 216) :=
  (encodeScriptNum_of_pos_bytes 216 [0xd8] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_w0_enc_240 : ByteArray.mk #[0xf0, 0x00] = encodeScriptNum (Int.ofNat 240) :=
  (encodeScriptNum_of_pos_bytes 240 [0xf0] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_w0_enc_264 : ByteArray.mk #[0x08, 0x01] = encodeScriptNum (Int.ofNat 264) :=
  (encodeScriptNum_of_pos_bytes 264 [0x08, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_w0_enc_288 : ByteArray.mk #[0x20, 0x01] = encodeScriptNum (Int.ofNat 288) :=
  (encodeScriptNum_of_pos_bytes 288 [0x20, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem mv3_w0_enc_small : ∀ (n : Nat), 1 ≤ n → n ≤ 16 →
    encodeScriptNum (Int.ofNat n) = ByteArray.mk #[UInt8.ofNat n] := mv3_enc_small

theorem mv3_w0_lk_small {fn : List (ByteArray × ByteArray)} (htbl : HasMiniVmV3Table fn)
    (n : Nat) (b : UInt8) (body : ByteArray)
    (he : encodeScriptNum (Int.ofNat n) = ByteArray.mk #[b])
    (hlk : fnLookup miniVmV3_fnTable (ByteArray.mk #[b]) = some body) :
    fnLookup fn (encodeScriptNum (Int.ofNat n)) = some body := by
  rw [he]; exact mv3FnLookup_of_hasTable htbl hlk

private theorem mv3_w0_int_mul_comm_3 (a0 a1 a2 b0 b1 b2 : Int) :
    (a0 * b0 + 7 * (a1 * b2 + a2 * b1)) = (b0 * a0 + 7 * (b1 * a2 + b2 * a1)) ∧
    (a0 * b1 + a1 * b0 + 7 * (a2 * b2)) = (b0 * a1 + b1 * a0 + 7 * (b2 * a2)) ∧
    (a0 * b2 + a1 * b1 + a2 * b0) = (b0 * a2 + b1 * a1 + b2 * a0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Int.mul_comm a0 b0, Int.mul_comm a1 b2, Int.mul_comm a2 b1, Int.add_comm (b2 * a1)]
  · rw [Int.mul_comm a0 b1, Int.mul_comm a1 b0, Int.mul_comm a2 b2, Int.add_comm (b1 * a0)]
  · rw [Int.mul_comm a0 b2, Int.mul_comm a1 b1, Int.mul_comm a2 b0]; omega

theorem mv3_w0_ef3_mul_comm' (a b : EF3) : EF3.mul a b = EF3.mul b a := by
  unfold EF3.mul
  have ⟨h0, h1, h2⟩ := mv3_w0_int_mul_comm_3 a.c0 a.c1 a.c2 b.c0 b.c1 b.c2
  simp only [EF3.mk.injEq, h0, h1, h2, and_self]

theorem mv3_w0_ef3_add_comm (a b : EF3) : EF3.add a b = EF3.add b a := by
  unfold EF3.add fAdd; simp only [EF3.mk.injEq, Int.add_comm, and_self]

theorem mv3_w0_ef3_add_assoc (a b c : EF3) : EF3.add (EF3.add a b) c = EF3.add a (EF3.add b c) := by
  unfold EF3.add fAdd; simp only [EF3.mk.injEq]
  have h : ∀ x y z : Int, ((x + y) % P + z) % P = (x + (y + z) % P) % P := fun x y z => by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, Int.add_assoc, Int.add_emod, ← Int.emod_emod (y + z) P, ← Int.add_emod, Int.emod_emod]
  exact ⟨h _ _ _, h _ _ _, h _ _ _⟩

theorem mv3_w0_ef3_zero_add (a : EF3) (ha : a.canonical) : EF3.add EF3.zero a = a := by
  unfold EF3.add EF3.zero fAdd; simp only [Int.zero_add]
  rw [Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2]

theorem mv3_w0_ef3_one_canon : EF3.one.canonical :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

theorem mv3_w0_ef3_scale_canon (a : EF3) (s : Int) : (EF3.scale a s).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

theorem mv3_w0_pack17_one : pack17 EF3.one = Int.ofNat 1 := by
  unfold pack17 EF3.one; decide

theorem mv3_w0_colwStep_eq (acc g z : EF3) :
    EF3.mul (EF3.add (ef3OneMinus z) (EF3.mul g z)) acc = colwStepEF3 acc g z := by
  unfold colwStepEF3
  congr 1
  unfold EF3.add EF3.addBase ef3OneMinus EF3.sub EF3.one EF3.mul fAdd fSub
  simp only [EF3.mk.injEq, Int.zero_sub, Int.sub_zero]
  have hm : ∀ a b : Int, (a * (b % P)) % P = (a * b) % P := fun a b => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have hsubp : ∀ a : Int, (a + P) % P = a % P := fun a => Int.add_emod_right a P
  have hmod7 : ∀ a b c : Int, (a + 7 * (b + c)) % P = (a % P + (7 * (b % P + c % P)) % P) % P := fun a b c => by
    rw [Int.add_emod a (7 * (b + c)) P]
    congr 1; congr 1
    rw [Int.mul_emod 7 (b + c) P, Int.add_emod b c P, ← Int.mul_emod 7 (b % P + c % P) P]
  have hmod3 : ∀ a b c : Int, (a + b + c) % P = ((a % P + b % P) % P + c % P) % P := fun a b c => by
    rw [Int.add_emod, Int.add_emod a b P]
  simp only [hsubp]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Int.add_emod]
    conv => rhs; rw [Int.add_emod, Int.emod_emod, hmod7, hm, hm, hm, ← hmod7, ← Int.add_emod]
    congr 1
    have h1 : z.c0 * (g.c0 - 1) = g.c0 * z.c0 - z.c0 := by rw [Int.mul_sub, Int.mul_one, Int.mul_comm]
    have h2 : z.c1 * g.c2 = g.c2 * z.c1 := Int.mul_comm _ _
    have h3 : z.c2 * g.c1 = g.c1 * z.c2 := Int.mul_comm _ _
    rw [h1, h2, h3]; omega
  · rw [← Int.add_emod]
    conv => rhs; rw [Int.emod_emod, hmod3, hm, hm, Int.mul_emod 7 (z.c2 * (g.c2 % P)) P, hm z.c2 g.c2, ← Int.mul_emod 7 (z.c2 * g.c2) P, ← hmod3]
    congr 1
    have h1 : z.c1 * (g.c0 - 1) = g.c0 * z.c1 - z.c1 := by rw [Int.mul_sub, Int.mul_one, Int.mul_comm]
    have h2 : z.c0 * g.c1 = g.c1 * z.c0 := Int.mul_comm _ _
    have h3 : z.c2 * g.c2 = g.c2 * z.c2 := Int.mul_comm _ _
    rw [h1, h2, h3]; omega
  · rw [← Int.add_emod]
    conv => rhs; rw [Int.emod_emod, hmod3, hm, hm, hm, ← hmod3]
    congr 1
    have h1 : z.c2 * (g.c0 - 1) = g.c0 * z.c2 - z.c2 := by rw [Int.mul_sub, Int.mul_one, Int.mul_comm]
    have h2 : z.c0 * g.c2 = g.c2 * z.c0 := Int.mul_comm _ _
    have h3 : z.c1 * g.c1 = g.c1 * z.c1 := Int.mul_comm _ _
    rw [h1, h2, h3]; omega

theorem mv3_w0_pPk_oneMinus (z : EF3) (hz : z.canonical) :
    PackedBound (2 * PNat) (P_PACKED + 1 - pack17 z) ∧
    unpack17 (P_PACKED + 1 - pack17 z) = EF3.oneMinus z := by
  have hz0 := fpCanon_toNat_lt hz.1; have hz1 := fpCanon_toNat_lt hz.2.1; have hz2 := fpCanon_toNat_lt hz.2.2
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  have hPeq : P_PACKED = Int.ofNat (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) := by decide
  have hpkZ : pack17 z = Int.ofNat (z.c0.toNat + 256 ^ 17 * (z.c1.toNat + 256 ^ 17 * z.c2.toNat)) := by
    unfold pack17; rw [hB1, hB2]
    have h0 := ofNat_toNat_eq hz.1.1; have h1 := ofNat_toNat_eq hz.2.1.1; have h2 := ofNat_toNat_eq hz.2.2.1
    conv => lhs; rw [← h0, ← h1, ← h2]
    change Int.ofNat (z.c0.toNat + z.c1.toNat * 256 ^ 17 + z.c2.toNat * (256 ^ 17 * 256 ^ 17)) = _
    congr 1
    have hnat : ∀ (B x0 x1 x2 : Nat), x0 + x1 * B + x2 * (B * B) = x0 + B * (x1 + B * x2) := fun B x0 x1 x2 => by
      rw [Nat.mul_add, Nat.mul_comm B x1, Nat.add_assoc]; congr 1; congr 1
      rw [Nat.mul_comm x2 (B * B), Nat.mul_assoc]
    exact hnat (256 ^ 17) z.c0.toNat z.c1.toNat z.c2.toNat
  have hval : P_PACKED + 1 - pack17 z =
      Int.ofNat ((PNat + 1 - z.c0.toNat) + 256 ^ 17 * ((PNat - z.c1.toNat) + 256 ^ 17 * (PNat - z.c2.toNat))) := by
    rw [hPeq, hpkZ]
    have hsub : ∀ (B : Nat),
        (PNat + 1 - z.c0.toNat) + B * ((PNat - z.c1.toNat) + B * (PNat - z.c2.toNat)) +
        (z.c0.toNat + B * (z.c1.toNat + B * z.c2.toNat)) =
        (PNat + B * (PNat + B * PNat)) + 1 := fun B => by
      simp only [Nat.mul_add, Nat.add_mul]
      have h1 : B * (PNat - z.c1.toNat) + B * z.c1.toNat = B * PNat := by rw [← Nat.mul_add]; congr 1; omega
      have h2 : B * (B * (PNat - z.c2.toNat)) + B * (B * z.c2.toNat) = B * (B * PNat) := by
        rw [← Nat.mul_add, ← Nat.mul_add]; congr 2; omega
      omega
    have hcast := congrArg Int.ofNat (hsub (256 ^ 17))
    simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hcast
    change Int.ofNat (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) + 1 - Int.ofNat (z.c0.toNat + 256 ^ 17 * (z.c1.toNat + 256 ^ 17 * z.c2.toNat)) = _
    simp only [Int.ofNat_eq_natCast]; omega
  have h2Plt : 2 * PNat < 256 ^ 17 := by decide
  have hPgt1 : 1 < PNat := by decide
  refine ⟨⟨PNat + 1 - z.c0.toNat, PNat - z.c1.toNat, PNat - z.c2.toNat, by omega, by omega, by omega, hval⟩, ?_⟩
  rw [hval, unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.oneMinus EF3.sub EF3.one fSub; simp only [EF3.mk.injEq]
  have hPof : (P : Int) = Int.ofNat PNat := rfl
  refine ⟨?_, ?_, ?_⟩
  · have h : Int.ofNat (PNat + 1 - z.c0.toNat) = 1 - z.c0 + P := by
      have h0 := ofNat_toNat_eq hz.1.1; rw [hPof]
      simp only [Int.ofNat_eq_natCast] at h0 ⊢; rw [Int.ofNat_sub (by omega), Int.natCast_add]; omega
    rw [h]
  · have h : Int.ofNat (PNat - z.c1.toNat) = 0 - z.c1 + P := by
      have h1 := ofNat_toNat_eq hz.2.1.1; rw [hPof]
      simp only [Int.ofNat_eq_natCast] at h1 ⊢; rw [Int.ofNat_sub (by omega)]; omega
    rw [h]
  · have h : Int.ofNat (PNat - z.c2.toNat) = 0 - z.c2 + P := by
      have h2 := ofNat_toNat_eq hz.2.2.1; rw [hPof]
      simp only [Int.ofNat_eq_natCast] at h2 ⊢; rw [Int.ofNat_sub (by omega)]; omega
    rw [h]

theorem mv3_w0_fitsNum_pPk : FitsNum P_PACKED :=
  fitsNum_of_natAbs_lt _ 51 (by decide) (by decide)

theorem mv3_w0_fitsNum_pPk1 : FitsNum (P_PACKED + 1) :=
  fitsNum_of_natAbs_lt _ 51 (by decide) (by decide)

theorem mv3_w0_ba_extract_full (bs : ByteArray) (n : Nat) (h : bs.size = n) : bs.extract 0 n = bs := by
  subst h
  apply ba_ext; apply Array.ext
  · change (bs.extract 0 bs.size).size = bs.size; rw [ba_size_extract bs 0 bs.size (Nat.zero_le _)]; omega
  · intro i hi hi2
    have h1 : (bs.extract 0 bs.size).data = bs.data.extract 0 bs.size := ba_data_extract bs 0 bs.size (Nat.zero_le _)
    simp only [h1, Array.getElem_extract, Nat.zero_add]

theorem mv3_w0_decodeEF3List_getD (bs : ByteArray) (n i : Nat) (hi : i < n) :
    (decodeEF3List bs n).getD i EF3.zero = decodeEF3_24 (bs.extract (24 * i) (24 * (i + 1))) := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [decodeEF3List]
    have hlen : (decodeEF3List bs m).length = m := by
      clear hi ih; induction m with | zero => rfl | succ k ihk => simp [decodeEF3List, ihk]
    by_cases hlt : i < m
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      rw [← List.getD_eq_getElem?_getD]; exact ih hlt
    · have him : i = m := by omega
      subst him
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp [hlen]

theorem mv3_w0_packedBound_add_unp {M1 M2 : Nat} {u v : Int}
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) (hM : M1 + M2 ≤ 128 * 256 ^ 16) :
    PackedBound (M1 + M2) (u + v) ∧ unpack17 (u + v) = EF3.add (unpack17 u) (unpack17 v) := by
  have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  rcases hu with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  rcases hv with ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩
  have hadd : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) + Int.ofNat (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2)) =
      Int.ofNat ((x0 + y0) + 256 ^ 17 * ((x1 + y1) + 256 ^ 17 * (x2 + y2))) := by
    have hnat : ∀ (B : Nat), (x0 + B * (x1 + B * x2)) + (y0 + B * (y1 + B * y2)) = (x0 + y0) + B * ((x1 + y1) + B * (x2 + y2)) :=
      fun B => by simp only [Nat.mul_add, Nat.add_mul]; omega
    simpa only [Int.ofNat_eq_natCast, Int.natCast_add] using congrArg Int.ofNat (hnat (256 ^ 17))
  refine ⟨⟨x0 + y0, x1 + y1, x2 + y2, by omega, by omega, by omega, hadd⟩, ?_⟩
  rw [hadd, unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.add fAdd; simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> (change Int.ofNat (_ + _) % P = _; rw [show ∀ a b : Nat, Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b from fun _ _ => rfl, Int.add_emod])

theorem mv3_w0_unpkSk_bound {ops : Array Opcode} {ip cs : Nat} {w : Int} {rest alt : List ByteArray}
    {ctrl : List ControlEntry} {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    {c : Nat} {stEnd : VmState} {M : Nat}
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (hact : executionIsActive ctrl = true)
    (h1 : ip < ops.size) (ho1 : ops[ip]'h1 = .opSmallInt 7)
    (h2 : ip + 1 < ops.size) (ho2 : ops[ip + 1]'h2 = .opInvoke)
    (hM : M ≤ 128 * 256 ^ 16) (hbd : PackedBound M w)
    (hnext : RunsTo c
      { ops := ops, ip := ip + 2, codeSep := cs,
        stack := encodeScriptNum (unpack17 w).c2 :: encodeScriptNum (unpack17 w).c1 :: encodeScriptNum (unpack17 w).c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (21 + c)
      { ops := ops, ip := ip, codeSep := cs, stack := encodeScriptNum w :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  have hlk58 := mv3_w0_lk_small htbl 7 0x07 mv3FnBody_58 (mv3_w0_enc_small 7 (by decide) (by decide)) mv3FnLookup_58
  rcases hbd with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hunp := unpack17_of_packed (by omega : x0 < 256 ^ 17) (by omega : x1 < 256 ^ 17) (by omega : x2 < 256 ^ 17)
  rw [hunp] at hnext
  apply rt_cast_cost (c1 := 1 + (1 + 19 + c)) (by omega)
  apply rt_smallInt 7 hact h1 ho1
  apply rt_invoke cert_mv3_fn58_UNPK_SK hact h2 ho2 hlk58 decode_mv3FnBody_58
    ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, rest, by omega, by omega, by omega, rfl, rfl⟩
  simpa only [Nat.add_assoc] using hnext

/-- Symmetric 1P×4P `MULE_PK` theorem (via commutativity of `OP_MUL` at `ip = 0`). -/
theorem cert_mv3_fn36_MULE_PK_unred1P4P :
    FnSpec mv3FnOps_36 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 34 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (wa wb : Int) (rest : List ByteArray),
        PackedBound PNat wa ∧ PackedBound (4 * PNat) wb ∧
        sin = encodeScriptNum wb :: encodeScriptNum wa :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.mul (unpack17 wa) (unpack17 wb))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, wa, wb, rest, hwa, hwb, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have h41 := cert_mv3_fn36_MULE_PK_unred4P1P tx idx cfg fnOut
    (encodeScriptNum wa :: encodeScriptNum wb :: rest) altOut 34
    (encodeScriptNum (pack17 (EF3.mul (unpack17 wb) (unpack17 wa))) :: rest) altOut fnOut
    ⟨hcfg, rfl, rfl, rfl, wb, wa, rest, hwb, hwa, rfl, rfl⟩ cs ctrl hact
  rw [mv3_w0_ef3_mul_comm' (unpack17 wb) (unpack17 wa)] at h41
  -- Both start with `.opMul` on `wa * wb = wb * wa`!
  have hfitA : FitsNum wa := packedBound_fitsNum (by decide) hwa
  have hfitB : FitsNum wb := packedBound_fitsNum (by decide) hwb
  have hfitProd : FitsNum (wa * wb) := by
    rcases hwa with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
    rcases hwb with ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
    have hltA : a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2) < 256 ^ 34 * (PNat + 2) := by
      have h1 : PNat < 256 ^ 17 := by decide
      have h2 : a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2) < 256 ^ 17 + 256 ^ 17 * (256 ^ 17 + 256 ^ 17 * PNat) := by
        have := Nat.mul_lt_mul_of_pos_left ha2 (by decide : 0 < 256 ^ 17)
        have := Nat.mul_lt_mul_of_pos_left (show a1 + 256 ^ 17 * a2 < 256 ^ 17 + 256 ^ 17 * PNat by omega) (by decide : 0 < 256 ^ 17)
        omega
      have h3 : 256 ^ 17 + 256 ^ 17 * (256 ^ 17 + 256 ^ 17 * PNat) ≤ 256 ^ 34 * (PNat + 2) := by decide
      exact Nat.lt_of_lt_of_le h2 h3
    have hltB : b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2) < 256 ^ 34 * (4 * PNat + 2) := by
      have h1 : 4 * PNat < 256 ^ 17 := by decide
      have h2 : b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2) < 256 ^ 17 + 256 ^ 17 * (256 ^ 17 + 256 ^ 17 * (4 * PNat)) := by
        have := Nat.mul_lt_mul_of_pos_left hb2 (by decide : 0 < 256 ^ 17)
        have := Nat.mul_lt_mul_of_pos_left (show b1 + 256 ^ 17 * b2 < 256 ^ 17 + 256 ^ 17 * (4 * PNat) by omega) (by decide : 0 < 256 ^ 17)
        omega
      have h3 : 256 ^ 17 + 256 ^ 17 * (256 ^ 17 + 256 ^ 17 * (4 * PNat)) ≤ 256 ^ 34 * (4 * PNat + 2) := by decide
      exact Nat.lt_of_lt_of_le h2 h3
    have hmul : (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) * (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) < (256 ^ 34 * (PNat + 2)) * (256 ^ 34 * (4 * PNat + 2)) :=
      Nat.mul_lt_mul'' hltA hltB
    have hbound : (256 ^ 34 * (PNat + 2)) * (256 ^ 34 * (4 * PNat + 2)) < 256 ^ 85 := by decide
    exact fitsNum_of_natAbs_lt _ 85 (by decide) (by change (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) * (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) < 256 ^ 85; exact Nat.lt_trans hmul hbound)
  have hstep1 : stepOne
      { ops := mv3FnOps_36, ip := 0, codeSep := cs, stack := encodeScriptNum wb :: encodeScriptNum wa :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (mv3FnOps_36[0]'(by decide)) =
      stepOne
      { ops := mv3FnOps_36, ip := 0, codeSep := cs, stack := encodeScriptNum wa :: encodeScriptNum wb :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (mv3FnOps_36[0]'(by decide)) := by
    change stepOne _ .opMul = stepOne _ .opMul
    have hdA := decodeNum_okCfg_encode hcfg hfitA
    have hdB := decodeNum_okCfg_encode hcfg hfitB
    have heP := encodeNumChecked_okCfg hcfg hfitProd
    have hcomm : wb * wa = wa * wb := Int.mul_comm wb wa
    unfold stepOne stepActive binaryNumOp; simp [hact, hdA, hdB, hcomm, heP]
  intro extra
  have hu1 : unwindFrames { ops := mv3FnOps_36, ip := 0, codeSep := cs, stack := encodeScriptNum wb :: encodeScriptNum wa :: rest, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } (ctrl.length + 1) =
      { ops := mv3FnOps_36, ip := 0, codeSep := cs, stack := encodeScriptNum wb :: encodeScriptNum wa :: rest, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    unfold unwindFrames; simp [show ¬ mv3FnOps_36.size ≤ 0 by decide]
  have hu2 : unwindFrames { ops := mv3FnOps_36, ip := 0, codeSep := cs, stack := encodeScriptNum wa :: encodeScriptNum wb :: rest, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } (ctrl.length + 1) =
      { ops := mv3FnOps_36, ip := 0, codeSep := cs, stack := encodeScriptNum wa :: encodeScriptNum wb :: rest, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    unfold unwindFrames; simp [show ¬ mv3FnOps_36.size ≤ 0 by decide]
  have h41e := h41 extra
  rw [show 34 + extra = (33 + extra) + 1 by omega] at h41e ⊢
  unfold runLoop at h41e ⊢
  simp only [hu1, hu2, show (0 : Nat) < mv3FnOps_36.size by decide, ↓reduceDIte] at h41e ⊢
  rw [hstep1]; exact h41e

/-! ## Section 3: `mv3Fn85_phases12` (`ip = 0..263`, exact `encodeEF3_24 witVal`) -/

private theorem mv3_w0_getSlice (buf : ByteArray) (n i : Nat) (_hsz : buf.size = 24 * n) (hi : i < n) :
    decodeEF3_24 (buf.extract (24 * i) (24 * i + 24)) = (decodeEF3List buf n).getD i EF3.zero := by
  rw [mv3_w0_decodeEF3List_getD buf n i hi, show 24 * (i + 1) = 24 * i + 24 by omega]

private theorem mv3_w0_slice_sub_eq (buf : ByteArray) (s len i : Nat)
    (_h1 : s + len ≤ buf.size) (h2 : 24 * (i + 1) ≤ len) :
    (buf.extract s (s + len)).extract (24 * i) (24 * (i + 1)) =
      buf.extract (s + 24 * i) (s + 24 * (i + 1)) := by
  have h := ba_extract_extract buf s (s + len) (24 * i) 24 (by omega) (by omega)
  simpa only [show 24 * i + 24 = 24 * (i + 1) by omega,
              show s + 24 * i + 24 = s + 24 * (i + 1) by omega] using h

private theorem mv3_w0_b11_unp (beta z0 z1 z2 z3 : EF3) :
    let b11 := colWBeta11CoreEF3 beta z0 z1 z2 z3
    PackedBound (2 * PNat) (pack17 b11.1 + pack17 b11.2) ∧
    unpack17 (pack17 b11.1 + pack17 b11.2) = EF3.add b11.1 b11.2 := by
  dsimp only
  have h1C : (colWBeta11CoreEF3 beta z0 z1 z2 z3).1.canonical := by
    unfold colWBeta11CoreEF3; dsimp only; exact mv2_ef3_mul_canon _ _
  have h2C : (colWBeta11CoreEF3 beta z0 z1 z2 z3).2.canonical := by
    unfold colWBeta11CoreEF3; dsimp only; exact mv2_ef3_mul_canon _ _
  have h := mv3_w0_packedBound_add_unp (pack17_packedBound _ h1C) (pack17_packedBound _ h2C) (by decide)
  rw [unpack17_pack17 _ h1C, unpack17_pack17 _ h2C, show PNat + PNat = 2 * PNat by omega] at h
  exact h

private theorem mv3_w0_phase1a (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (et bt gm rp r z : ByteArray) (rest altOut : List ByteArray)
    (hzSz : z.size = 312) (hgmSz : gm.size = 24)
    (hzC : ∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical)
    (hgmC : (decodeEF3_24 gm).canonical) :
    let getZ i := (decodeEF3List z 13).getD i EF3.zero
    let gamma := decodeEF3_24 gm
    let g1 := EF3.sq gamma; let g2 := EF3.sq g1; let g3 := EF3.sq g2; let g4 := EF3.sq g3; let g5 := EF3.sq g4
    let cG1 := colwStepEF3 EF3.one gamma (getZ 7)
    let cG2 := colwStepEF3 cG1 g1 (getZ 8)
    let cG3 := colwStepEF3 cG2 g2 (getZ 9)
    let cG4 := colwStepEF3 cG3 g3 (getZ 10)
    let colWLo32 := colwStepEF3 cG4 g4 (getZ 11)
    let b11Hi := colWBeta11CoreEF3 g1 (getZ 9) (getZ 10) (getZ 11) (getZ 12)
    let colWHi22 := EF3.mul (colwStepEF3 g5 gamma (getZ 8)) (EF3.add b11Hi.1 b11Hi.2)
    RunsTo 1883
      { ops := mv3FnOps_85, ip := 0, codeSep := cs, stack := et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 81, codeSep := cs,
        stack := encodeScriptNum (pack17 colWHi22) :: encodeScriptNum (pack17 colWLo32) :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk3  := mv3_w0_lk_small htbl 3 0x03 mv3FnBody_36 (mv3_w0_enc_small 3 (by decide) (by decide)) mv3FnLookup_36
  have hlk5  := mv3_w0_lk_small htbl 5 0x05 mv3FnBody_69 (mv3_w0_enc_small 5 (by decide) (by decide)) mv3FnLookup_69
  have hlk72 := mv3FnLookup_of_hasTable htbl mv3FnLookup_72
  have hlk84 := mv3FnLookup_of_hasTable htbl mv3FnLookup_84
  let getZ i := (decodeEF3List z 13).getD i EF3.zero
  have hgetZC : ∀ i < 13, (getZ i).canonical := fun i hi => by
    dsimp only [getZ]; rw [mv3_w0_decodeEF3List_getD z 13 i hi]; exact hzC i hi
  let gamma := decodeEF3_24 gm
  have hgm0 : decodeEF3_24 (gm.extract 0 (0 + 24)) = gamma := by
    rw [Nat.zero_add, mv3_w0_ba_extract_full gm 24 hgmSz]
  let g1 := EF3.sq gamma; let g2 := EF3.sq g1; let g3 := EF3.sq g2; let g4 := EF3.sq g3; let g5 := EF3.sq g4
  have hg1C : g1.canonical := mv2_ef3_mul_canon _ _
  have hg2C : g2.canonical := mv2_ef3_mul_canon _ _
  have hg3C : g3.canonical := mv2_ef3_mul_canon _ _
  have hg4C : g4.canonical := mv2_ef3_mul_canon _ _
  have hg5C : g5.canonical := mv2_ef3_mul_canon _ _
  let cG1 := colwStepEF3 EF3.one gamma (getZ 7)
  let cG2 := colwStepEF3 cG1 g1 (getZ 8)
  let cG3 := colwStepEF3 cG2 g2 (getZ 9)
  let cG4 := colwStepEF3 cG3 g3 (getZ 10)
  let colWLo32 := colwStepEF3 cG4 g4 (getZ 11)
  have hcG1C : cG1.canonical := mv2_ef3_mul_canon _ _
  have hcG2C : cG2.canonical := mv2_ef3_mul_canon _ _
  have hcG3C : cG3.canonical := mv2_ef3_mul_canon _ _
  have hcG4C : cG4.canonical := mv2_ef3_mul_canon _ _
  have hLoC : colWLo32.canonical := mv2_ef3_mul_canon _ _
  have hHiStepC : (colwStepEF3 g5 gamma (getZ 8)).canonical := mv2_ef3_mul_canon _ _
  have hPartA : RunsTo 780
      { ops := mv3FnOps_85, ip := 0, codeSep := cs, stack := et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 56, codeSep := cs,
        stack := encodeScriptNum (pack17 g5) :: encodeScriptNum (pack17 colWLo32) :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+24+
      (1+(1+(1+(1+(1+24+(1+(1+82+(1+(1+(1+34+
      (1+(1+(1+(1+(1+24+(1+(1+82+(1+(1+(1+34+
      (1+(1+(1+(1+(1+24+(1+(1+82+(1+(1+(1+34+
      (1+(1+(1+(1+(1+24+(1+(1+82+(1+(1+(1+34+
      (1+(1+(1+(1+(1+24+(1+(1+82+(1+(1+(1+34+0)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_smallInt 1 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 0 (by decide))
    rw [← mv3_w0_pack17_one]
    apply rt_smallInt 3 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 1 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 2 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 3 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 4 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 5 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, gm, 0, _, fitsNum_small 0 (by decide), by omega, rfl, rfl⟩
    rw [hgm0]
    -- bit 7 (off 168)
    apply rt_smallInt 7 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 6 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 7 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 8 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_168]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 9 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 10 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 168, _, fitsNum_small 168 (by decide), by omega, rfl, rfl⟩
    rw [show (168 : Nat) = 24 * 7 by decide, mv3_w0_getSlice z 13 7 hzSz (by decide)]
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 11 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn72_EQ_PART_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 12 (by decide)) hlk72 decode_mv3FnBody_72
      ⟨hcfg, htbl, rfl, rfl, rfl, EF3.one, gamma, getZ 7, _, mv3_w0_ef3_one_canon, hgmC, hgetZC 7 (by decide), rfl, rfl⟩
    rw [mv3_w0_colwStep_eq]
    apply rt_dup hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 13 (by decide))
    apply rt_smallInt 3 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 14 (by decide))
    apply rt_invoke cert_mv3_fn36_MULE_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 15 (by decide)) hlk3 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, gamma, gamma, _, hgmC, hgmC, rfl, rfl⟩
    -- bit 8 (off 192)
    apply rt_smallInt 7 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 16 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 17 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 18 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_192]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 19 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 20 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 192, _, fitsNum_small 192 (by decide), by omega, rfl, rfl⟩
    rw [show (192 : Nat) = 24 * 8 by decide, mv3_w0_getSlice z 13 8 hzSz (by decide)]
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 21 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn72_EQ_PART_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 22 (by decide)) hlk72 decode_mv3FnBody_72
      ⟨hcfg, htbl, rfl, rfl, rfl, cG1, g1, getZ 8, _, hcG1C, hg1C, hgetZC 8 (by decide), rfl, rfl⟩
    rw [mv3_w0_colwStep_eq]
    apply rt_dup hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 23 (by decide))
    apply rt_smallInt 3 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 24 (by decide))
    apply rt_invoke cert_mv3_fn36_MULE_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 25 (by decide)) hlk3 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, g1, g1, _, hg1C, hg1C, rfl, rfl⟩
    -- bit 9 (off 216)
    apply rt_smallInt 7 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 26 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 27 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 28 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_216]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 29 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 30 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 216, _, fitsNum_small 216 (by decide), by omega, rfl, rfl⟩
    rw [show (216 : Nat) = 24 * 9 by decide, mv3_w0_getSlice z 13 9 hzSz (by decide)]
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 31 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn72_EQ_PART_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 32 (by decide)) hlk72 decode_mv3FnBody_72
      ⟨hcfg, htbl, rfl, rfl, rfl, cG2, g2, getZ 9, _, hcG2C, hg2C, hgetZC 9 (by decide), rfl, rfl⟩
    rw [mv3_w0_colwStep_eq]
    apply rt_dup hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 33 (by decide))
    apply rt_smallInt 3 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 34 (by decide))
    apply rt_invoke cert_mv3_fn36_MULE_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 35 (by decide)) hlk3 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, g2, g2, _, hg2C, hg2C, rfl, rfl⟩
    -- bit 10 (off 240)
    apply rt_smallInt 7 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 36 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 37 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 38 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_240]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c0 39 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 0 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 240, _, fitsNum_small 240 (by decide), by omega, rfl, rfl⟩
    rw [show (240 : Nat) = 24 * 10 by decide, mv3_w0_getSlice z 13 10 hzSz (by decide)]
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 1 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn72_EQ_PART_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 2 (by decide)) hlk72 decode_mv3FnBody_72
      ⟨hcfg, htbl, rfl, rfl, rfl, cG3, g3, getZ 10, _, hcG3C, hg3C, hgetZC 10 (by decide), rfl, rfl⟩
    rw [mv3_w0_colwStep_eq]
    apply rt_dup hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 3 (by decide))
    apply rt_smallInt 3 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 4 (by decide))
    apply rt_invoke cert_mv3_fn36_MULE_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 5 (by decide)) hlk3 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, g3, g3, _, hg3C, hg3C, rfl, rfl⟩
    -- bit 11 (off 264)
    apply rt_smallInt 7 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 6 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 7 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 8 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_264]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 9 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 10 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 264, _, fitsNum_small 264 (by decide), by omega, rfl, rfl⟩
    rw [show (264 : Nat) = 24 * 11 by decide, mv3_w0_getSlice z 13 11 hzSz (by decide)]
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 11 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn72_EQ_PART_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 12 (by decide)) hlk72 decode_mv3FnBody_72
      ⟨hcfg, htbl, rfl, rfl, rfl, cG4, g4, getZ 11, _, hcG4C, hg4C, hgetZC 11 (by decide), rfl, rfl⟩
    rw [mv3_w0_colwStep_eq]
    apply rt_dup hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 13 (by decide))
    apply rt_smallInt 3 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 14 (by decide))
    apply rt_invoke cert_mv3_fn36_MULE_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 15 (by decide)) hlk3 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, g4, g4, _, hg4C, hg4C, rfl, rfl⟩
    exact runsTo_refl _
  -- Part B (`ip = 56..81`): `colWHi22`
  have hzTailSz : (z.extract 216 312).size = 96 := by rw [ba_size_extract z 216 312 (by omega), hzSz]; decide
  have hzSub : ∀ j < 4, decodeEF3_24 ((z.extract 216 312).extract (24 * j) (24 * (j + 1))) = getZ (9 + j) := fun j hj => by
    rw [show (312 : Nat) = 216 + 96 by decide, mv3_w0_slice_sub_eq z 216 96 j (by omega) (by omega)]
    rw [show 216 + 24 * j = 24 * (9 + j) by omega, show 216 + 24 * (j + 1) = 24 * (9 + j + 1) by omega]
    exact (mv3_w0_decodeEF3List_getD z 13 (9 + j) (by omega)).symm
  have hb11P := mv3_w0_b11_unp g1 (getZ 9) (getZ 10) (getZ 11) (getZ 12)
  have hPartB : RunsTo 1103
      { ops := mv3FnOps_85, ip := 56, codeSep := cs,
        stack := encodeScriptNum (pack17 g5) :: encodeScriptNum (pack17 colWLo32) :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 81, codeSep := cs,
        stack := encodeScriptNum (pack17 (EF3.mul (colwStepEF3 g5 gamma (getZ 8)) (EF3.add (colWBeta11CoreEF3 g1 (getZ 9) (getZ 10) (getZ 11) (getZ 12)).1 (colWBeta11CoreEF3 g1 (getZ 9) (getZ 10) (getZ 11) (getZ 12)).2))) ::
                 encodeScriptNum (pack17 colWLo32) :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+24+(1+(1+(1+(1+(1+24+(1+(1+82+(1+(1+(1+34+(1+(1+(1+(1+(1+(1+(1+(1+880+(1+(1+34+0))))))))))))))))))))))))) (by decide)
    apply rt_smallInt 4 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 16 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 17 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 18 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 19 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 20 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, gm, 0, _, fitsNum_small 0 (by decide), by omega, rfl, rfl⟩
    rw [hgm0]
    apply rt_smallInt 8 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 21 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 22 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 23 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_192]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 24 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 25 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 192, _, fitsNum_small 192 (by decide), by omega, rfl, rfl⟩
    rw [show (192 : Nat) = 24 * 8 by decide, mv3_w0_getSlice z 13 8 hzSz (by decide)]
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 26 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn72_EQ_PART_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 27 (by decide)) hlk72 decode_mv3FnBody_72
      ⟨hcfg, htbl, rfl, rfl, rfl, g5, gamma, getZ 8, _, hg5C, hgmC, hgetZC 8 (by decide), rfl, rfl⟩
    rw [mv3_w0_colwStep_eq]
    apply rt_dup hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 28 (by decide))
    apply rt_smallInt 3 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 29 (by decide))
    apply rt_invoke cert_mv3_fn36_MULE_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 30 (by decide)) hlk3 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, gamma, gamma, _, hgmC, hgmC, rfl, rfl⟩
    apply rt_smallInt 8 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 31 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 32 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 33 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_216]
    apply rt_split hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 34 (by decide)) (fitsNum_small 216 (by decide)) (by omega)
    rw [hzSz]
    apply rt_nip hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 35 (by decide))
    apply rt_swap hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 36 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 37 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn84_EVAL_COLW_BETA11 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 38 (by decide)) hlk84 decode_mv3FnBody_84
      ⟨hcfg, htbl, rfl, rfl, rfl, g1, z.extract 216 312, _, hg1C, by omega,
       by simpa [hzSub 0 (by decide)] using hgetZC 9 (by decide),
       by simpa [hzSub 1 (by decide)] using hgetZC 10 (by decide),
       by simpa [hzSub 2 (by decide)] using hgetZC 11 (by decide),
       by simpa [hzSub 3 (by decide)] using hgetZC 12 (by decide), rfl, rfl⟩
    rw [show (24 : Nat) = 24 * 1 by decide, show (48 : Nat) = 24 * 2 by decide, show (72 : Nat) = 24 * 3 by decide, show (96 : Nat) = 24 * 4 by decide]
    rw [show (0 : Nat) = 24 * 0 by decide, hzSub 0 (by decide), hzSub 1 (by decide), hzSub 2 (by decide), hzSub 3 (by decide)]
    apply rt_smallInt 3 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c1 39 (by decide))
    apply rt_invoke cert_mv3_fn36_MULE_PK_unred hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 0 (by decide)) hlk3 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, pack17 (colwStepEF3 g5 gamma (getZ 8)), _, _,
       packedBound_mono (by omega : PNat ≤ 2 * PNat) (pack17_packedBound _ hHiStepC), hb11P.1, rfl, rfl⟩
    rw [unpack17_pack17 _ hHiStepC, hb11P.2]
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans hPartA hPartB)

theorem mv3Fn85_phases12 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (et bt gm rp r z : ByteArray) (rest altOut : List ByteArray)
    (hzSz : z.size = 312) (hrSz : r.size = 168) (hrpSz : rp.size = 168)
    (hgmSz : gm.size = 24) (hbtSz : bt.size = 24) (hetSz : et.size = 24)
    (hzC : ∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical)
    (hrC : ∀ i < 7, (decodeEF3_24 (r.extract (24 * i) (24 * (i + 1)))).canonical)
    (hrpC : ∀ i < 7, (decodeEF3_24 (rp.extract (24 * i) (24 * (i + 1)))).canonical)
    (hgmC : (decodeEF3_24 gm).canonical) (hbtC : (decodeEF3_24 bt).canonical) (hetC : (decodeEF3_24 et).canonical) :
    let getZ i := (decodeEF3List z 13).getD i EF3.zero
    let getR i := (decodeEF3List r 7).getD i EF3.zero
    let getRp i := (decodeEF3List rp 7).getD i EF3.zero
    let gamma := decodeEF3_24 gm; let beta := decodeEF3_24 bt; let eta := decodeEF3_24 et
    let g1 := EF3.sq gamma; let g2 := EF3.sq g1; let g3 := EF3.sq g2; let g4 := EF3.sq g3; let g5 := EF3.sq g4
    let cG1 := colwStepEF3 EF3.one gamma (getZ 7)
    let cG2 := colwStepEF3 cG1 g1 (getZ 8)
    let cG3 := colwStepEF3 cG2 g2 (getZ 9)
    let cG4 := colwStepEF3 cG3 g3 (getZ 10)
    let colWLo32 := colwStepEF3 cG4 g4 (getZ 11)
    let b11Hi := colWBeta11CoreEF3 g1 (getZ 9) (getZ 10) (getZ 11) (getZ 12)
    let colWHi22 := EF3.mul (colwStepEF3 g5 gamma (getZ 8)) (EF3.add b11Hi.1 b11Hi.2)
    let hiTerm := EF3.mul (EF3.mul (EF3.mul colWHi22 (getZ 0)) (ef3EqBit (getR 6) (getZ 1))) (ef3EqBit (getR 0) (getZ 7))
    let loTerm := EF3.mul (EF3.mul (EF3.mul colWLo32 (EF3.oneMinus (getZ 0))) (ef3EqBit (getR 0) (getZ 1))) (ef3EqBit (getR 6) (getZ 12))
    let termA := EF3.mul (EF3.add hiTerm loTerm) (evalEqListEF3 [getR 1, getR 2, getR 3, getR 4, getR 5] [getZ 2, getZ 3, getZ 4, getZ 5, getZ 6])
    let b11Sh := colWBeta11CoreEF3 beta (getZ 7) (getZ 8) (getZ 9) (getZ 10)
    let colWSh := EF3.add b11Sh.1 b11Sh.2
    let shPre := EF3.mul (EF3.mul (EF3.mul (EF3.mul colWSh eta) (EF3.oneMinus (getZ 0))) (EF3.oneMinus (getZ 11))) (ef3EqBit (getRp 6) (getZ 12))
    let termB := EF3.mul shPre (evalEqListEF3 [getRp 0, getRp 1, getRp 2, getRp 3, getRp 4, getRp 5] [getZ 1, getZ 2, getZ 3, getZ 4, getZ 5, getZ 6])
    let witVal := EF3.add termA termB
    RunsTo 5690
      { ops := mv3FnOps_85, ip := 0, codeSep := cs, stack := et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 263, codeSep := cs,
        stack := encodeEF3_24 witVal :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk1  := mv3_w0_lk_small htbl 1 0x01 mv3FnBody_35 (mv3_w0_enc_small 1 (by decide) (by decide)) mv3FnLookup_35
  have hlk2  := mv3_w0_lk_small htbl 2 0x02 mv3FnBody_38 (mv3_w0_enc_small 2 (by decide) (by decide)) mv3FnLookup_38
  have hlk3  := mv3_w0_lk_small htbl 3 0x03 mv3FnBody_36 (mv3_w0_enc_small 3 (by decide) (by decide)) mv3FnLookup_36
  have hlk4  := mv3_w0_lk_small htbl 4 0x04 mv3FnBody_43 (mv3_w0_enc_small 4 (by decide) (by decide)) mv3FnLookup_43
  have hlk5  := mv3_w0_lk_small htbl 5 0x05 mv3FnBody_69 (mv3_w0_enc_small 5 (by decide) (by decide)) mv3FnLookup_69
  have hlk14 := mv3_w0_lk_small htbl 14 0x0e mv3FnBody_56 (mv3_w0_enc_small 14 (by decide) (by decide)) mv3FnLookup_56
  have hlk71 := mv3FnLookup_of_hasTable htbl mv3FnLookup_71
  have hlk81 := mv3FnLookup_of_hasTable htbl mv3FnLookup_81
  have hlk84 := mv3FnLookup_of_hasTable htbl mv3FnLookup_84
  let getZ i := (decodeEF3List z 13).getD i EF3.zero
  let getR i := (decodeEF3List r 7).getD i EF3.zero
  let getRp i := (decodeEF3List rp 7).getD i EF3.zero
  have hgetZC : ∀ i < 13, (getZ i).canonical := fun i hi => by dsimp only [getZ]; rw [mv3_w0_decodeEF3List_getD z 13 i hi]; exact hzC i hi
  have hgetRC : ∀ i < 7, (getR i).canonical := fun i hi => by dsimp only [getR]; rw [mv3_w0_decodeEF3List_getD r 7 i hi]; exact hrC i hi
  have hgetRpC : ∀ i < 7, (getRp i).canonical := fun i hi => by dsimp only [getRp]; rw [mv3_w0_decodeEF3List_getD rp 7 i hi]; exact hrpC i hi
  let gamma := decodeEF3_24 gm; let beta := decodeEF3_24 bt; let eta := decodeEF3_24 et
  let g1 := EF3.sq gamma; let g2 := EF3.sq g1; let g3 := EF3.sq g2; let g4 := EF3.sq g3; let g5 := EF3.sq g4
  let cG1 := colwStepEF3 EF3.one gamma (getZ 7)
  let cG2 := colwStepEF3 cG1 g1 (getZ 8)
  let cG3 := colwStepEF3 cG2 g2 (getZ 9)
  let cG4 := colwStepEF3 cG3 g3 (getZ 10)
  let colWLo32 := colwStepEF3 cG4 g4 (getZ 11)
  let b11Hi := colWBeta11CoreEF3 g1 (getZ 9) (getZ 10) (getZ 11) (getZ 12)
  let colWHi22 := EF3.mul (colwStepEF3 g5 gamma (getZ 8)) (EF3.add b11Hi.1 b11Hi.2)
  let hiTerm := EF3.mul (EF3.mul (EF3.mul colWHi22 (getZ 0)) (ef3EqBit (getR 6) (getZ 1))) (ef3EqBit (getR 0) (getZ 7))
  let loTerm := EF3.mul (EF3.mul (EF3.mul colWLo32 (EF3.oneMinus (getZ 0))) (ef3EqBit (getR 0) (getZ 1))) (ef3EqBit (getR 6) (getZ 12))
  let termA := EF3.mul (EF3.add hiTerm loTerm) (evalEqListEF3 [getR 1, getR 2, getR 3, getR 4, getR 5] [getZ 2, getZ 3, getZ 4, getZ 5, getZ 6])
  let b11Sh := colWBeta11CoreEF3 beta (getZ 7) (getZ 8) (getZ 9) (getZ 10)
  let colWSh := EF3.add b11Sh.1 b11Sh.2
  let shPre := EF3.mul (EF3.mul (EF3.mul (EF3.mul colWSh eta) (EF3.oneMinus (getZ 0))) (EF3.oneMinus (getZ 11))) (ef3EqBit (getRp 6) (getZ 12))
  let termB := EF3.mul shPre (evalEqListEF3 [getRp 0, getRp 1, getRp 2, getRp 3, getRp 4, getRp 5] [getZ 1, getZ 2, getZ 3, getZ 4, getZ 5, getZ 6])
  have hP1a := mv3_w0_phase1a tx idx cfg fnOut hcfg htbl cs ctrl hact et bt gm rp r z rest altOut hzSz hgmSz hzC hgmC
  -- Phase 1b (`ip = 81..180`): finish `termA`
  have hHiC : colWHi22.canonical := mv2_ef3_mul_canon _ _
  have hLoC : colWLo32.canonical := mv2_ef3_mul_canon _ _
  have hHi1C : (EF3.mul colWHi22 (getZ 0)).canonical := mv2_ef3_mul_canon _ _
  have hHi2C : (EF3.mul (EF3.mul colWHi22 (getZ 0)) (ef3EqBit (getR 6) (getZ 1))).canonical := mv2_ef3_mul_canon _ _
  have hHiTC : hiTerm.canonical := mv2_ef3_mul_canon _ _
  have hLo1C : (EF3.mul colWLo32 (EF3.oneMinus (getZ 0))).canonical := mv2_ef3_mul_canon _ _
  have hLo2C : (EF3.mul (EF3.mul colWLo32 (EF3.oneMinus (getZ 0))) (ef3EqBit (getR 0) (getZ 1))).canonical := mv2_ef3_mul_canon _ _
  have hLoTC : loTerm.canonical := mv2_ef3_mul_canon _ _
  have homZ0 := mv3_w0_pPk_oneMinus (getZ 0) (hgetZC 0 (by decide))
  have haddHiLo := mv3_w0_packedBound_add_unp (pack17_packedBound hiTerm hHiTC) (pack17_packedBound loTerm hLoTC) (by decide)
  rw [unpack17_pack17 hiTerm hHiTC, unpack17_pack17 loTerm hLoTC] at haddHiLo
  have hr15Eq : (r.extract 24 168).extract 0 120 = r.extract 24 144 := by
    simpa only [Nat.add_zero] using ba_extract_extract r 24 168 0 120 (by decide) (by omega)
  have hz26Eq : (z.extract 48 312).extract 0 120 = z.extract 48 168 := by
    simpa only [Nat.add_zero] using ba_extract_extract z 48 312 0 120 (by decide) (by omega)
  have hr15Sz : (r.extract 24 144).size = 120 := by rw [ba_size_extract r 24 144 (by decide), hrSz]; decide
  have hz26Sz : (z.extract 48 168).size = 120 := by rw [ba_size_extract z 48 168 (by decide), hzSz]; decide
  have hr15Sub : ∀ i < 5, (r.extract 24 144).extract (24 * i) (24 * (i + 1)) = r.extract (24 * (1 + i)) (24 * (1 + i + 1)) := fun i hi => by
    rw [show (144 : Nat) = 24 + 120 by decide, mv3_w0_slice_sub_eq r 24 120 i (by omega) (by omega)]
    rw [show 24 + 24 * i = 24 * (1 + i) by omega, show 24 + 24 * (i + 1) = 24 * (1 + i + 1) by omega]
  have hz26Sub : ∀ i < 5, (z.extract 48 168).extract (24 * i) (24 * (i + 1)) = z.extract (24 * (2 + i)) (24 * (2 + i + 1)) := fun i hi => by
    rw [show (168 : Nat) = 48 + 120 by decide, mv3_w0_slice_sub_eq z 48 120 i (by omega) (by omega)]
    rw [show 48 + 24 * i = 24 * (2 + i) by omega, show 48 + 24 * (i + 1) = 24 * (2 + i + 1) by omega]
  have hdecR15 : decodeEF3List (r.extract 24 144) 5 = [getR 1, getR 2, getR 3, getR 4, getR 5] := by
    simp only [decodeEF3List, List.nil_append, List.cons_append]
    rw [hr15Sub 0 (by decide), hr15Sub 1 (by decide), hr15Sub 2 (by decide), hr15Sub 3 (by decide), hr15Sub 4 (by decide)]
    dsimp only [getR]; rw [mv3_w0_decodeEF3List_getD r 7 1 (by decide), mv3_w0_decodeEF3List_getD r 7 2 (by decide),
      mv3_w0_decodeEF3List_getD r 7 3 (by decide), mv3_w0_decodeEF3List_getD r 7 4 (by decide), mv3_w0_decodeEF3List_getD r 7 5 (by decide)]
  have hdecZ26 : decodeEF3List (z.extract 48 168) 5 = [getZ 2, getZ 3, getZ 4, getZ 5, getZ 6] := by
    simp only [decodeEF3List, List.nil_append, List.cons_append]
    rw [hz26Sub 0 (by decide), hz26Sub 1 (by decide), hz26Sub 2 (by decide), hz26Sub 3 (by decide), hz26Sub 4 (by decide)]
    dsimp only [getZ]; rw [mv3_w0_decodeEF3List_getD z 13 2 (by decide), mv3_w0_decodeEF3List_getD z 13 3 (by decide),
      mv3_w0_decodeEF3List_getD z 13 4 (by decide), mv3_w0_decodeEF3List_getD z 13 5 (by decide), mv3_w0_decodeEF3List_getD z 13 6 (by decide)]
  have hP1b : RunsTo 1536
      { ops := mv3FnOps_85, ip := 81, codeSep := cs,
        stack := encodeScriptNum (pack17 colWHi22) :: encodeScriptNum (pack17 colWLo32) :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 180, codeSep := cs,
        stack := encodeScriptNum termA.c2 :: encodeScriptNum termA.c1 :: encodeScriptNum termA.c0 :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+24+(1+(1+34+
      (1+(1+(1+(1+(1+24+(1+(1+(1+(1+(1+24+(1+(1+48+(1+(1+34+
      (1+(1+(1+(1+(1+24+(1+(1+(1+(1+(1+24+(1+(1+48+(1+(1+34+
      (1+(1+(1+(1+(1+(1+24+(1+(1+1+(1+(1+(1+(1+(1+34+
      (1+(1+(1+(1+(1+24+(1+(1+(1+(1+(1+24+(1+(1+48+(1+(1+34+
      (1+(1+(1+(1+(1+24+(1+(1+(1+(1+(1+24+(1+(1+48+(1+(1+34+
      (1+(21+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+735+(1+(1+46+0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    -- colWHi22 * z[0]
    apply rt_smallInt 7 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 1 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 2 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 3 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 4 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 5 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 0, _, fitsNum_small 0 (by decide), by omega, rfl, rfl⟩
    rw [show (0 : Nat) = 24 * 0 by decide, mv3_w0_getSlice z 13 0 hzSz (by decide)]
    apply rt_smallInt 3 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 6 (by decide))
    apply rt_invoke cert_mv3_fn36_MULE_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 7 (by decide)) hlk3 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, colWHi22, getZ 0, _, hHiC, hgetZC 0 (by decide), rfl, rfl⟩
    -- * eq(r[6], z[1])
    apply rt_smallInt 6 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 8 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 9 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 10 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_144]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 11 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 12 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, r, 144, _, fitsNum_small 144 (by decide), by omega, rfl, rfl⟩
    rw [show (144 : Nat) = 24 * 6 by decide, mv3_w0_getSlice r 7 6 hrSz (by decide)]
    apply rt_smallInt 8 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 13 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 14 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 15 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_24]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 16 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 17 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 24, _, fitsNum_small 24 (by decide), by omega, rfl, rfl⟩
    rw [show (24 : Nat) = 24 * 1 by decide, mv3_w0_getSlice z 13 1 hzSz (by decide)]
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 18 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn71_EQ_STEP_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 19 (by decide)) hlk71 decode_mv3FnBody_71
      ⟨hcfg, htbl, rfl, rfl, rfl, getR 6, getZ 1, _, hgetRC 6 (by decide), hgetZC 1 (by decide), rfl, rfl⟩
    have heq1 := eqStepPkVal_props (getR 6) (getZ 1) (hgetRC 6 (by decide)) (hgetZC 1 (by decide))
    apply rt_smallInt 3 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 20 (by decide))
    apply rt_invoke cert_mv3_fn36_MULE_PK_unred1P4P hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 21 (by decide)) hlk3 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, pack17 (EF3.mul colWHi22 (getZ 0)), eqStepPkVal (getR 6) (getZ 1), _, pack17_packedBound _ hHi1C, heq1.1, rfl, rfl⟩
    rw [unpack17_pack17 _ hHi1C, heq1.2, ← mv3_ef3_eqBit_eq_eqFactor]
    -- * eq(r[0], z[7])
    apply rt_smallInt 6 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 22 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 23 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 24 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 25 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 26 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, r, 0, _, fitsNum_small 0 (by decide), by omega, rfl, rfl⟩
    rw [show (0 : Nat) = 24 * 0 by decide, mv3_w0_getSlice r 7 0 hrSz (by decide)]
    apply rt_smallInt 8 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 27 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 28 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 29 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_168]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 30 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 31 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 168, _, fitsNum_small 168 (by decide), by omega, rfl, rfl⟩
    rw [show (168 : Nat) = 24 * 7 by decide, mv3_w0_getSlice z 13 7 hzSz (by decide)]
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 32 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn71_EQ_STEP_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 33 (by decide)) hlk71 decode_mv3FnBody_71
      ⟨hcfg, htbl, rfl, rfl, rfl, getR 0, getZ 7, _, hgetRC 0 (by decide), hgetZC 7 (by decide), rfl, rfl⟩
    have heq2 := eqStepPkVal_props (getR 0) (getZ 7) (hgetRC 0 (by decide)) (hgetZC 7 (by decide))
    apply rt_smallInt 3 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 34 (by decide))
    apply rt_invoke cert_mv3_fn36_MULE_PK_unred1P4P hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 35 (by decide)) hlk3 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, pack17 (EF3.mul (EF3.mul colWHi22 (getZ 0)) (ef3EqBit (getR 6) (getZ 1))), eqStepPkVal (getR 0) (getZ 7), _, pack17_packedBound _ hHi2C, heq2.1, rfl, rfl⟩
    rw [unpack17_pack17 _ hHi2C, heq2.2, ← mv3_ef3_eqBit_eq_eqFactor]
    -- swap; colWLo32 * (1 - z[0])
    apply rt_swap hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 36 (by decide))
    apply rt_smallInt 7 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 37 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 38 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c2 39 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 0 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 1 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 0, _, fitsNum_small 0 (by decide), by omega, rfl, rfl⟩
    rw [show (0 : Nat) = 24 * 0 by decide, mv3_w0_getSlice z 13 0 hzSz (by decide)]
    apply rt_smallInt 14 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 2 (by decide))
    apply rt_invoke cert_mv3_fn56_P_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 3 (by decide)) hlk14 decode_mv3FnBody_56 ⟨hcfg, rfl, rfl, rfl, rfl⟩
    apply rt_1add hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 4 (by decide)) mv3_w0_fitsNum_pPk mv3_w0_fitsNum_pPk1
    apply rt_swap hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 5 (by decide))
    apply rt_sub hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 6 (by decide)) mv3_w0_fitsNum_pPk1
      (packedBound_fitsNum (by decide) (pack17_packedBound _ (hgetZC 0 (by decide)))) (packedBound_fitsNum (by decide) homZ0.1)
    apply rt_smallInt 3 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 7 (by decide))
    apply rt_invoke cert_mv3_fn36_MULE_PK_unred hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 8 (by decide)) hlk3 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, pack17 colWLo32, P_PACKED + 1 - pack17 (getZ 0), _,
       packedBound_mono (by omega : PNat ≤ 2 * PNat) (pack17_packedBound _ hLoC), homZ0.1, rfl, rfl⟩
    rw [unpack17_pack17 _ hLoC, homZ0.2]
    -- * eq(r[0], z[1])
    apply rt_smallInt 6 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 9 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 10 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 11 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 12 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 13 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, r, 0, _, fitsNum_small 0 (by decide), by omega, rfl, rfl⟩
    rw [show (0 : Nat) = 24 * 0 by decide, mv3_w0_getSlice r 7 0 hrSz (by decide)]
    apply rt_smallInt 8 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 14 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 15 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 16 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_24]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 17 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 18 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 24, _, fitsNum_small 24 (by decide), by omega, rfl, rfl⟩
    rw [show (24 : Nat) = 24 * 1 by decide, mv3_w0_getSlice z 13 1 hzSz (by decide)]
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 19 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn71_EQ_STEP_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 20 (by decide)) hlk71 decode_mv3FnBody_71
      ⟨hcfg, htbl, rfl, rfl, rfl, getR 0, getZ 1, _, hgetRC 0 (by decide), hgetZC 1 (by decide), rfl, rfl⟩
    have heq3 := eqStepPkVal_props (getR 0) (getZ 1) (hgetRC 0 (by decide)) (hgetZC 1 (by decide))
    apply rt_smallInt 3 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 21 (by decide))
    apply rt_invoke cert_mv3_fn36_MULE_PK_unred1P4P hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 22 (by decide)) hlk3 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, pack17 (EF3.mul colWLo32 (EF3.oneMinus (getZ 0))), eqStepPkVal (getR 0) (getZ 1), _, pack17_packedBound _ hLo1C, heq3.1, rfl, rfl⟩
    rw [unpack17_pack17 _ hLo1C, heq3.2, ← mv3_ef3_eqBit_eq_eqFactor]
    -- * eq(r[6], z[12])
    apply rt_smallInt 6 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 23 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 24 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 25 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_144]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 26 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 27 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, r, 144, _, fitsNum_small 144 (by decide), by omega, rfl, rfl⟩
    rw [show (144 : Nat) = 24 * 6 by decide, mv3_w0_getSlice r 7 6 hrSz (by decide)]
    apply rt_smallInt 8 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 28 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 29 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 30 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_288]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 31 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 32 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 288, _, fitsNum_small 288 (by decide), by omega, rfl, rfl⟩
    rw [show (288 : Nat) = 24 * 12 by decide, mv3_w0_getSlice z 13 12 hzSz (by decide)]
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 33 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn71_EQ_STEP_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 34 (by decide)) hlk71 decode_mv3FnBody_71
      ⟨hcfg, htbl, rfl, rfl, rfl, getR 6, getZ 12, _, hgetRC 6 (by decide), hgetZC 12 (by decide), rfl, rfl⟩
    have heq4 := eqStepPkVal_props (getR 6) (getZ 12) (hgetRC 6 (by decide)) (hgetZC 12 (by decide))
    apply rt_smallInt 3 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 35 (by decide))
    apply rt_invoke cert_mv3_fn36_MULE_PK_unred1P4P hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 36 (by decide)) hlk3 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, pack17 (EF3.mul (EF3.mul colWLo32 (EF3.oneMinus (getZ 0))) (ef3EqBit (getR 0) (getZ 1))), eqStepPkVal (getR 6) (getZ 12), _, pack17_packedBound _ hLo2C, heq4.1, rfl, rfl⟩
    rw [unpack17_pack17 _ hLo2C, heq4.2, ← mv3_ef3_eqBit_eq_eqFactor]
    -- add & unpk_sk
    apply rt_add hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 37 (by decide))
      (packedBound_fitsNum (by decide) (pack17_packedBound hiTerm hHiTC))
      (packedBound_fitsNum (by decide) (pack17_packedBound loTerm hLoTC))
      (packedBound_fitsNum (by decide) haddHiLo.1)
    apply mv3_w0_unpkSk_bound hcfg htbl hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 38 (by decide))
      (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c3 39 (by decide)) (by decide) haddHiLo.1
    rw [haddHiLo.2]
    -- eq(r[1..5], z[2..6]) via fn81 (n=5, cost 735) & MULE
    apply rt_smallInt 7 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 0 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 1 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 2 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_24]
    apply rt_split hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 3 (by decide)) (fitsNum_small 24 (by decide)) (by omega); rw [hrSz]
    apply rt_nip hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 4 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 5 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_120]
    apply rt_split hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 6 (by decide)) (fitsNum_small 120 (by decide)) (by rw [ba_size_extract r 24 168 (by decide), hrSz]; decide)
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 7 (by decide)); rw [hr15Eq]
    apply rt_smallInt 9 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 8 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 9 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 10 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_48]
    apply rt_split hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 11 (by decide)) (fitsNum_small 48 (by decide)) (by omega); rw [hzSz]
    apply rt_nip hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 12 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 13 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_120]
    apply rt_split hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 14 (by decide)) (fitsNum_small 120 (by decide)) (by rw [ba_size_extract z 48 312 (by decide), hzSz]; decide)
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 15 (by decide)); rw [hz26Eq]
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 16 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn81_EQ_FOLD_LOOP hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 17 (by decide)) hlk81 decode_mv3FnBody_81
      ⟨hcfg, htbl, rfl, rfl, 5, r.extract 24 144, z.extract 48 168, _, by decide, hr15Sz, hz26Sz, by decide,
       fun i hi => by rw [hr15Sub i hi]; exact hrC (1 + i) (by omega),
       fun i hi => by rw [hz26Sub i hi]; exact hzC (2 + i) (by omega), rfl, rfl, rfl⟩
    rw [hdecR15, hdecZ26]
    apply rt_smallInt 1 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 18 (by decide))
    apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 19 (by decide)) hlk1 decode_mv3FnBody_35
      ⟨hcfg, htbl, rfl, rfl, rfl, EF3.add hiTerm loTerm, _, _, mv2_ef3_add_canon _ _, mv3_evalEqList_canon _ _, rfl, rfl⟩
    exact runsTo_refl _
  -- Phase 2 (`ip = 180..263`): compute `termB`, add `termA + termB`, pack `encodeEF3_24 witVal`
  have hz710Eq : (z.extract 168 312).extract 0 96 = z.extract 168 264 := by
    simpa only [Nat.add_zero] using ba_extract_extract z 168 312 0 96 (by decide) (by omega)
  have hz710Sz : (z.extract 168 264).size = 96 := by rw [ba_size_extract z 168 264 (by decide), hzSz]; decide
  have hz710Sub : ∀ j < 4, decodeEF3_24 ((z.extract 168 264).extract (24 * j) (24 * (j + 1))) = getZ (7 + j) := fun j hj => by
    rw [show (264 : Nat) = 168 + 96 by decide, mv3_w0_slice_sub_eq z 168 96 j (by omega) (by omega)]
    rw [show 168 + 24 * j = 24 * (7 + j) by omega, show 168 + 24 * (j + 1) = 24 * (7 + j + 1) by omega]
    exact (mv3_w0_decodeEF3List_getD z 13 (7 + j) (by omega)).symm
  have hbt0 : decodeEF3_24 (bt.extract 0 (0 + 24)) = beta := by rw [Nat.zero_add, mv3_w0_ba_extract_full bt 24 hbtSz]
  have het0 : decodeEF3_24 (et.extract 0 (0 + 24)) = eta := by rw [Nat.zero_add, mv3_w0_ba_extract_full et 24 hetSz]
  have hb11ShP := mv3_w0_b11_unp beta (getZ 7) (getZ 8) (getZ 9) (getZ 10)
  have hSh1C : (EF3.mul colWSh eta).canonical := mv2_ef3_mul_canon _ _
  have hSh2C : (EF3.mul (EF3.mul colWSh eta) (EF3.oneMinus (getZ 0))).canonical := mv2_ef3_mul_canon _ _
  have hSh3C : (EF3.mul (EF3.mul (EF3.mul colWSh eta) (EF3.oneMinus (getZ 0))) (EF3.oneMinus (getZ 11))).canonical := mv2_ef3_mul_canon _ _
  have hShPreC : shPre.canonical := mv2_ef3_mul_canon _ _
  have homZ11 := mv3_w0_pPk_oneMinus (getZ 11) (hgetZC 11 (by decide))
  have hz16Eq : (z.extract 24 312).extract 0 144 = z.extract 24 168 := by
    simpa only [Nat.add_zero] using ba_extract_extract z 24 312 0 144 (by decide) (by omega)
  have hrp05Sz : (rp.extract 0 144).size = 144 := by rw [ba_size_extract rp 0 144 (by decide), hrpSz]; decide
  have hz16Sz : (z.extract 24 168).size = 144 := by rw [ba_size_extract z 24 168 (by decide), hzSz]; decide
  have hrp05Sub : ∀ i < 6, (rp.extract 0 144).extract (24 * i) (24 * (i + 1)) = rp.extract (24 * i) (24 * (i + 1)) := fun i hi => by
    simpa only [Nat.zero_add] using mv3_w0_slice_sub_eq rp 0 144 i (by omega) (by omega)
  have hz16Sub : ∀ i < 6, (z.extract 24 168).extract (24 * i) (24 * (i + 1)) = z.extract (24 * (1 + i)) (24 * (1 + i + 1)) := fun i hi => by
    rw [show (168 : Nat) = 24 + 144 by decide, mv3_w0_slice_sub_eq z 24 144 i (by omega) (by omega)]
    rw [show 24 + 24 * i = 24 * (1 + i) by omega, show 24 + 24 * (i + 1) = 24 * (1 + i + 1) by omega]
  have hdecRp05 : decodeEF3List (rp.extract 0 144) 6 = [getRp 0, getRp 1, getRp 2, getRp 3, getRp 4, getRp 5] := by
    simp only [decodeEF3List, List.nil_append, List.cons_append]
    rw [hrp05Sub 0 (by decide), hrp05Sub 1 (by decide), hrp05Sub 2 (by decide), hrp05Sub 3 (by decide), hrp05Sub 4 (by decide), hrp05Sub 5 (by decide)]
    dsimp only [getRp]; rw [mv3_w0_decodeEF3List_getD rp 7 0 (by decide), mv3_w0_decodeEF3List_getD rp 7 1 (by decide),
      mv3_w0_decodeEF3List_getD rp 7 2 (by decide), mv3_w0_decodeEF3List_getD rp 7 3 (by decide),
      mv3_w0_decodeEF3List_getD rp 7 4 (by decide), mv3_w0_decodeEF3List_getD rp 7 5 (by decide)]
  have hdecZ16 : decodeEF3List (z.extract 24 168) 6 = [getZ 1, getZ 2, getZ 3, getZ 4, getZ 5, getZ 6] := by
    simp only [decodeEF3List, List.nil_append, List.cons_append]
    rw [hz16Sub 0 (by decide), hz16Sub 1 (by decide), hz16Sub 2 (by decide), hz16Sub 3 (by decide), hz16Sub 4 (by decide), hz16Sub 5 (by decide)]
    dsimp only [getZ]; rw [mv3_w0_decodeEF3List_getD z 13 1 (by decide), mv3_w0_decodeEF3List_getD z 13 2 (by decide),
      mv3_w0_decodeEF3List_getD z 13 3 (by decide), mv3_w0_decodeEF3List_getD z 13 4 (by decide),
      mv3_w0_decodeEF3List_getD z 13 5 (by decide), mv3_w0_decodeEF3List_getD z 13 6 (by decide)]
  have hP2 : RunsTo 2271
      { ops := mv3FnOps_85, ip := 180, codeSep := cs,
        stack := encodeScriptNum termA.c2 :: encodeScriptNum termA.c1 :: encodeScriptNum termA.c0 :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_85, ip := 263, codeSep := cs,
        stack := encodeEF3_24 (EF3.add termA termB) :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+24+(1+(1+880+
      (1+(1+(1+(1+(1+24+(1+(1+34+
      (1+(1+(1+(1+(1+24+(1+(1+1+(1+(1+(1+(1+(1+34+
      (1+(1+(1+(1+(1+24+(1+(1+1+(1+(1+(1+(1+(1+34+
      (1+(1+(1+(1+(1+24+(1+(1+(1+(1+(1+24+(1+(1+48+(1+(1+34+
      (21+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+877+(1+(1+46+(1+(1+16+(1+(1+20+0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    -- colWSh = evalColwBeta11(z[7..10], beta)
    apply rt_smallInt 8 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 20 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 21 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 22 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_168]
    apply rt_split hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 23 (by decide)) (fitsNum_small 168 (by decide)) (by omega); rw [hzSz]
    apply rt_nip hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 24 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 25 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_96]
    apply rt_split hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 26 (by decide)) (fitsNum_small 96 (by decide)) (by rw [ba_size_extract z 168 312 (by decide), hzSz]; decide)
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 27 (by decide)); rw [hz710Eq]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 28 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 29 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 30 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 31 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 32 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, bt, 0, _, fitsNum_small 0 (by decide), by omega, rfl, rfl⟩
    rw [hbt0]
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 33 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn84_EVAL_COLW_BETA11 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 34 (by decide)) hlk84 decode_mv3FnBody_84
      ⟨hcfg, htbl, rfl, rfl, rfl, beta, z.extract 168 264, _, hbtC, by omega,
       by simpa [hz710Sub 0 (by decide)] using hgetZC 7 (by decide),
       by simpa [hz710Sub 1 (by decide)] using hgetZC 8 (by decide),
       by simpa [hz710Sub 2 (by decide)] using hgetZC 9 (by decide),
       by simpa [hz710Sub 3 (by decide)] using hgetZC 10 (by decide), rfl, rfl⟩
    rw [show (24 : Nat) = 24 * 1 by decide, show (48 : Nat) = 24 * 2 by decide, show (72 : Nat) = 24 * 3 by decide, show (96 : Nat) = 24 * 4 by decide]
    rw [show (0 : Nat) = 24 * 0 by decide, hz710Sub 0 (by decide), hz710Sub 1 (by decide), hz710Sub 2 (by decide), hz710Sub 3 (by decide)]
    -- * eta
    apply rt_smallInt 4 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 35 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 36 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 37 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 38 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c4 39 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, et, 0, _, fitsNum_small 0 (by decide), by omega, rfl, rfl⟩
    rw [het0]
    apply rt_smallInt 3 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 0 (by decide))
    apply rt_invoke cert_mv3_fn36_MULE_PK_unred hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 1 (by decide)) hlk3 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, _, pack17 eta, _, hb11ShP.1, packedBound_mono (by omega : PNat ≤ 2 * PNat) (pack17_packedBound eta hetC), rfl, rfl⟩
    rw [hb11ShP.2, unpack17_pack17 eta hetC]
    -- * (1 - z[0])
    apply rt_smallInt 9 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 2 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 3 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 4 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 5 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 6 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 0, _, fitsNum_small 0 (by decide), by omega, rfl, rfl⟩
    rw [show (0 : Nat) = 24 * 0 by decide, mv3_w0_getSlice z 13 0 hzSz (by decide)]
    apply rt_smallInt 14 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 7 (by decide))
    apply rt_invoke cert_mv3_fn56_P_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 8 (by decide)) hlk14 decode_mv3FnBody_56 ⟨hcfg, rfl, rfl, rfl, rfl⟩
    apply rt_1add hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 9 (by decide)) mv3_w0_fitsNum_pPk mv3_w0_fitsNum_pPk1
    apply rt_swap hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 10 (by decide))
    apply rt_sub hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 11 (by decide)) mv3_w0_fitsNum_pPk1
      (packedBound_fitsNum (by decide) (pack17_packedBound _ (hgetZC 0 (by decide)))) (packedBound_fitsNum (by decide) homZ0.1)
    apply rt_smallInt 3 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 12 (by decide))
    apply rt_invoke cert_mv3_fn36_MULE_PK_unred hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 13 (by decide)) hlk3 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, pack17 (EF3.mul colWSh eta), P_PACKED + 1 - pack17 (getZ 0), _,
       packedBound_mono (by omega : PNat ≤ 2 * PNat) (pack17_packedBound _ hSh1C), homZ0.1, rfl, rfl⟩
    rw [unpack17_pack17 _ hSh1C, homZ0.2]
    -- * (1 - z[11])
    apply rt_smallInt 9 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 14 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 15 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 16 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_264]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 17 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 18 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 264, _, fitsNum_small 264 (by decide), by omega, rfl, rfl⟩
    rw [show (264 : Nat) = 24 * 11 by decide, mv3_w0_getSlice z 13 11 hzSz (by decide)]
    apply rt_smallInt 14 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 19 (by decide))
    apply rt_invoke cert_mv3_fn56_P_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 20 (by decide)) hlk14 decode_mv3FnBody_56 ⟨hcfg, rfl, rfl, rfl, rfl⟩
    apply rt_1add hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 21 (by decide)) mv3_w0_fitsNum_pPk mv3_w0_fitsNum_pPk1
    apply rt_swap hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 22 (by decide))
    apply rt_sub hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 23 (by decide)) mv3_w0_fitsNum_pPk1
      (packedBound_fitsNum (by decide) (pack17_packedBound _ (hgetZC 11 (by decide)))) (packedBound_fitsNum (by decide) homZ11.1)
    apply rt_smallInt 3 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 24 (by decide))
    apply rt_invoke cert_mv3_fn36_MULE_PK_unred hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 25 (by decide)) hlk3 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, pack17 (EF3.mul (EF3.mul colWSh eta) (EF3.oneMinus (getZ 0))), P_PACKED + 1 - pack17 (getZ 11), _,
       packedBound_mono (by omega : PNat ≤ 2 * PNat) (pack17_packedBound _ hSh2C), homZ11.1, rfl, rfl⟩
    rw [unpack17_pack17 _ hSh2C, homZ11.2]
    -- * eq(rp[6], z[12])
    apply rt_smallInt 7 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 26 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 27 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 28 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_144]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 29 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 30 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, rp, 144, _, fitsNum_small 144 (by decide), by omega, rfl, rfl⟩
    rw [show (144 : Nat) = 24 * 6 by decide, mv3_w0_getSlice rp 7 6 hrpSz (by decide)]
    apply rt_smallInt 10 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 31 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 32 (by decide)) (fitsNum_small 10 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 33 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_288]
    apply rt_smallInt 5 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 34 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 35 (by decide)) hlk5 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 288, _, fitsNum_small 288 (by decide), by omega, rfl, rfl⟩
    rw [show (288 : Nat) = 24 * 12 by decide, mv3_w0_getSlice z 13 12 hzSz (by decide)]
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 36 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn71_EQ_STEP_PK hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 37 (by decide)) hlk71 decode_mv3FnBody_71
      ⟨hcfg, htbl, rfl, rfl, rfl, getRp 6, getZ 12, _, hgetRpC 6 (by decide), hgetZC 12 (by decide), rfl, rfl⟩
    have heq5 := eqStepPkVal_props (getRp 6) (getZ 12) (hgetRpC 6 (by decide)) (hgetZC 12 (by decide))
    apply rt_smallInt 3 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 38 (by decide))
    apply rt_invoke cert_mv3_fn36_MULE_PK_unred1P4P hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c5 39 (by decide)) hlk3 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, pack17 (EF3.mul (EF3.mul (EF3.mul colWSh eta) (EF3.oneMinus (getZ 0))) (EF3.oneMinus (getZ 11))), eqStepPkVal (getRp 6) (getZ 12), _, pack17_packedBound _ hSh3C, heq5.1, rfl, rfl⟩
    rw [unpack17_pack17 _ hSh3C, heq5.2, ← mv3_ef3_eqBit_eq_eqFactor]
    -- UNPK_SK, eq(rp[0..5], z[1..6]), MULE, ADDE, PK_EF
    apply mv3_w0_unpkSk_bound hcfg htbl hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 0 (by decide))
      (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 1 (by decide)) (by decide) (pack17_packedBound shPre hShPreC)
    rw [unpack17_pack17 shPre hShPreC]
    apply rt_smallInt 9 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 2 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 3 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 4 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_144]
    apply rt_split hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 5 (by decide)) (fitsNum_small 144 (by decide)) (by omega)
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 6 (by decide))
    apply rt_smallInt 12 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 7 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 8 (by decide)) (fitsNum_small 12 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 9 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_24]
    apply rt_split hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 10 (by decide)) (fitsNum_small 24 (by decide)) (by omega); rw [hzSz]
    apply rt_nip hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 11 (by decide))
    apply rt_push (.direct 2) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 12 (by decide)) (by decide) (by decide); rw [mv3_w0_enc_144]
    apply rt_split hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 13 (by decide)) (fitsNum_small 144 (by decide)) (by rw [ba_size_extract z 24 312 (by decide), hzSz]; decide)
    apply rt_drop hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 14 (by decide)); rw [hz16Eq]
    apply rt_push (.direct 1) _ hcfg hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 15 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn81_EQ_FOLD_LOOP hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 16 (by decide)) hlk81 decode_mv3FnBody_81
      ⟨hcfg, htbl, rfl, rfl, 6, rp.extract 0 144, z.extract 24 168, _, by decide, hrp05Sz, hz16Sz, by decide,
       fun i hi => by rw [hrp05Sub i hi]; exact hrpC i (by omega),
       fun i hi => by rw [hz16Sub i hi]; exact hzC (1 + i) (by omega), rfl, rfl, rfl⟩
    rw [hdecRp05, hdecZ16]
    apply rt_smallInt 1 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 17 (by decide))
    apply rt_invoke cert_mv3_fn35_MULE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 18 (by decide)) hlk1 decode_mv3FnBody_35
      ⟨hcfg, htbl, rfl, rfl, rfl, shPre, _, _, hShPreC, mv3_evalEqList_canon _ _, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 19 (by decide))
    apply rt_invoke cert_mv3_fn38_ADDE hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 20 (by decide)) hlk2 decode_mv3FnBody_38
      ⟨hcfg, rfl, rfl, rfl, termA, termB, _, mv2_ef3_mul_canon _ _, mv2_ef3_mul_canon _ _, rfl, rfl⟩
    apply rt_smallInt 4 hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 21 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_85_size]; omega) (mv3Fn85_op_c6 22 (by decide)) hlk4 decode_mv3FnBody_43
      ⟨hcfg, rfl, rfl, rfl, EF3.add termA termB, _, mv2_ef3_add_canon _ _, rfl, rfl⟩
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hP1a hP1b) hP2)

end CashVM.MiniVmV3Cert
