import CashVM.WhirM2Blake3V2CertBlob2Macros

/-!
# CashVM.WhirM2Blake3V2CertBlob2MainBase

Foundational lemmas for certifying `b2Fn71` (`EVAL_AIR_AND_LEAF_V2`, 2,776 ops):
1. O(log 70) chunk accessor theorems `b2Fn71_op_c0 .. b2Fn71_op_c69` resolving any opcode in
   `m2v2B2FnOps_71` in 7 array-append steps.
2. Reusable `M2V2TTblChunks` invariant and inductive loop lemma `b2Fn71_ttbl_double_loop` proving
   all 5 identical 15-op `tTbl` doubling loops (`ip = 1202, 1228, 1254, 1280, 1306`).
3. Packed-17B arithmetic, subtraction, and `EF3` algebraic bridge lemmas.

**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO `SlExec`**, **ZERO oracle placeholders**.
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

/-! ## Section 1: O(log 70) Chunk Accessors for `m2v2B2FnOps_71` (2,776 ops) -/

private theorem b2_arr_get_L {a b : Array Opcode} {i n : Nat}
    (ha : a.size = n) (hi : i < n) (h : i < (a ++ b).size) :
    (a ++ b)[i]'h = a[i]'(by omega) :=
  Array.getElem_append_left (by omega)

private theorem b2_arr_get_R {a b : Array Opcode} {i n i' : Nat}
    (ha : a.size = n) (hge : n ≤ i) (hi' : i' = i - n) (h : i < (a ++ b).size) :
    (a ++ b)[i]'h = b[i']'(by simp only [Array.size_append, ha] at h; omega) := by
  subst hi'
  rw [Array.getElem_append_right (by omega)]
  congr 1; omega

theorem b2Fn71_op_c0 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c0[j]'(by rw [m2v2B2Fn_71__sz_c0]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_0 (by omega)]
  unfold m2v2B2Fn_71__t3_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_0 (by omega)]
  unfold m2v2B2Fn_71__t2_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_0 (by omega)]
  unfold m2v2B2Fn_71__t1_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_0 (by omega)]
  unfold m2v2B2Fn_71__t0_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c0 (by omega)]

theorem b2Fn71_op_c1 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[40 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c1[j]'(by rw [m2v2B2Fn_71__sz_c1]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_0 (by omega)]
  unfold m2v2B2Fn_71__t3_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_0 (by omega)]
  unfold m2v2B2Fn_71__t2_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_0 (by omega)]
  unfold m2v2B2Fn_71__t1_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_0 (by omega)]
  unfold m2v2B2Fn_71__t0_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c0 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c2 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[80 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c2[j]'(by rw [m2v2B2Fn_71__sz_c2]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_0 (by omega)]
  unfold m2v2B2Fn_71__t3_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_0 (by omega)]
  unfold m2v2B2Fn_71__t2_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_0 (by omega)]
  unfold m2v2B2Fn_71__t1_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_0 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c2 (by omega)]

theorem b2Fn71_op_c3 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[120 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c3[j]'(by rw [m2v2B2Fn_71__sz_c3]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_0 (by omega)]
  unfold m2v2B2Fn_71__t3_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_0 (by omega)]
  unfold m2v2B2Fn_71__t2_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_0 (by omega)]
  unfold m2v2B2Fn_71__t1_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_0 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c2 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c4 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[160 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c4[j]'(by rw [m2v2B2Fn_71__sz_c4]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_0 (by omega)]
  unfold m2v2B2Fn_71__t3_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_0 (by omega)]
  unfold m2v2B2Fn_71__t2_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_0 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_2 (by omega)]
  unfold m2v2B2Fn_71__t0_2
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c4 (by omega)]

theorem b2Fn71_op_c5 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[200 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c5[j]'(by rw [m2v2B2Fn_71__sz_c5]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_0 (by omega)]
  unfold m2v2B2Fn_71__t3_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_0 (by omega)]
  unfold m2v2B2Fn_71__t2_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_0 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_2 (by omega)]
  unfold m2v2B2Fn_71__t0_2
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c4 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c6 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[240 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c6[j]'(by rw [m2v2B2Fn_71__sz_c6]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_0 (by omega)]
  unfold m2v2B2Fn_71__t3_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_0 (by omega)]
  unfold m2v2B2Fn_71__t2_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_0 (i' := 80 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_2 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_3
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c6 (by omega)]

theorem b2Fn71_op_c7 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[280 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c7[j]'(by rw [m2v2B2Fn_71__sz_c7]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_0 (by omega)]
  unfold m2v2B2Fn_71__t3_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_0 (by omega)]
  unfold m2v2B2Fn_71__t2_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_0 (i' := 120 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_2 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_3
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c6 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c8 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[320 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c8[j]'(by rw [m2v2B2Fn_71__sz_c8]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_0 (by omega)]
  unfold m2v2B2Fn_71__t3_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_0 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_2 (by omega)]
  unfold m2v2B2Fn_71__t1_2
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_4 (by omega)]
  unfold m2v2B2Fn_71__t0_4
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c8 (by omega)]

theorem b2Fn71_op_c9 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[360 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c9[j]'(by rw [m2v2B2Fn_71__sz_c9]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_0 (by omega)]
  unfold m2v2B2Fn_71__t3_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_0 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_2 (by omega)]
  unfold m2v2B2Fn_71__t1_2
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_4 (by omega)]
  unfold m2v2B2Fn_71__t0_4
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c8 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c10 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[400 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c10[j]'(by rw [m2v2B2Fn_71__sz_c10]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_0 (by omega)]
  unfold m2v2B2Fn_71__t3_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_0 (i' := 80 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_2 (by omega)]
  unfold m2v2B2Fn_71__t1_2
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_4 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_5
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c10 (by omega)]

theorem b2Fn71_op_c11 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[440 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c11[j]'(by rw [m2v2B2Fn_71__sz_c11]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_0 (by omega)]
  unfold m2v2B2Fn_71__t3_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_0 (i' := 120 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_2 (by omega)]
  unfold m2v2B2Fn_71__t1_2
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_4 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_5
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c10 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c12 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[480 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c12[j]'(by rw [m2v2B2Fn_71__sz_c12]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_0 (by omega)]
  unfold m2v2B2Fn_71__t3_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_0 (i' := 160 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_2 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_3
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_6 (by omega)]
  unfold m2v2B2Fn_71__t0_6
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c12 (by omega)]

theorem b2Fn71_op_c13 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[520 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c13[j]'(by rw [m2v2B2Fn_71__sz_c13]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_0 (by omega)]
  unfold m2v2B2Fn_71__t3_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_0 (i' := 200 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_2 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_3
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_6 (by omega)]
  unfold m2v2B2Fn_71__t0_6
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c12 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c14 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[560 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c14[j]'(by rw [m2v2B2Fn_71__sz_c14]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_0 (by omega)]
  unfold m2v2B2Fn_71__t3_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_0 (i' := 240 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_2 (i' := 80 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_3
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_6 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_7
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c14 (by omega)]

theorem b2Fn71_op_c15 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[600 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c15[j]'(by rw [m2v2B2Fn_71__sz_c15]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_0 (by omega)]
  unfold m2v2B2Fn_71__t3_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_0 (i' := 280 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_2 (i' := 120 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_3
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_6 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_7
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c14 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c16 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[640 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c16[j]'(by rw [m2v2B2Fn_71__sz_c16]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_0 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_2 (by omega)]
  unfold m2v2B2Fn_71__t2_2
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_4 (by omega)]
  unfold m2v2B2Fn_71__t1_4
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_8 (by omega)]
  unfold m2v2B2Fn_71__t0_8
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c16 (by omega)]

theorem b2Fn71_op_c17 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[680 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c17[j]'(by rw [m2v2B2Fn_71__sz_c17]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_0 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_2 (by omega)]
  unfold m2v2B2Fn_71__t2_2
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_4 (by omega)]
  unfold m2v2B2Fn_71__t1_4
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_8 (by omega)]
  unfold m2v2B2Fn_71__t0_8
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c16 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c18 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[720 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c18[j]'(by rw [m2v2B2Fn_71__sz_c18]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_0 (i' := 80 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_2 (by omega)]
  unfold m2v2B2Fn_71__t2_2
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_4 (by omega)]
  unfold m2v2B2Fn_71__t1_4
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_8 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_9
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c18 (by omega)]

theorem b2Fn71_op_c19 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[760 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c19[j]'(by rw [m2v2B2Fn_71__sz_c19]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_0 (i' := 120 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_2 (by omega)]
  unfold m2v2B2Fn_71__t2_2
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_4 (by omega)]
  unfold m2v2B2Fn_71__t1_4
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_8 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_9
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c18 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c20 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[800 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c20[j]'(by rw [m2v2B2Fn_71__sz_c20]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_0 (i' := 160 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_2 (by omega)]
  unfold m2v2B2Fn_71__t2_2
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_4 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_5
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_10 (by omega)]
  unfold m2v2B2Fn_71__t0_10
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c20 (by omega)]

theorem b2Fn71_op_c21 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[840 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c21[j]'(by rw [m2v2B2Fn_71__sz_c21]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_0 (i' := 200 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_2 (by omega)]
  unfold m2v2B2Fn_71__t2_2
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_4 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_5
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_10 (by omega)]
  unfold m2v2B2Fn_71__t0_10
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c20 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c22 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[880 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c22[j]'(by rw [m2v2B2Fn_71__sz_c22]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_0 (i' := 240 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_2 (by omega)]
  unfold m2v2B2Fn_71__t2_2
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_4 (i' := 80 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_5
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_10 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_11
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c22 (by omega)]

theorem b2Fn71_op_c23 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[920 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c23[j]'(by rw [m2v2B2Fn_71__sz_c23]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_0 (i' := 280 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_2 (by omega)]
  unfold m2v2B2Fn_71__t2_2
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_4 (i' := 120 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_5
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_10 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_11
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c22 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c24 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[960 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c24[j]'(by rw [m2v2B2Fn_71__sz_c24]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_0 (i' := 320 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_2 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_3
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_6 (by omega)]
  unfold m2v2B2Fn_71__t1_6
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_12 (by omega)]
  unfold m2v2B2Fn_71__t0_12
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c24 (by omega)]

theorem b2Fn71_op_c25 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1000 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c25[j]'(by rw [m2v2B2Fn_71__sz_c25]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_0 (i' := 360 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_2 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_3
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_6 (by omega)]
  unfold m2v2B2Fn_71__t1_6
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_12 (by omega)]
  unfold m2v2B2Fn_71__t0_12
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c24 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c26 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1040 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c26[j]'(by rw [m2v2B2Fn_71__sz_c26]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_0 (i' := 400 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_2 (i' := 80 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_3
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_6 (by omega)]
  unfold m2v2B2Fn_71__t1_6
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_12 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_13
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c26 (by omega)]

theorem b2Fn71_op_c27 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1080 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c27[j]'(by rw [m2v2B2Fn_71__sz_c27]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_0 (i' := 440 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_2 (i' := 120 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_3
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_6 (by omega)]
  unfold m2v2B2Fn_71__t1_6
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_12 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_13
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c26 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c28 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1120 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c28[j]'(by rw [m2v2B2Fn_71__sz_c28]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_0 (i' := 480 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_2 (i' := 160 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_3
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_6 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_7
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_14 (by omega)]
  unfold m2v2B2Fn_71__t0_14
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c28 (by omega)]

theorem b2Fn71_op_c29 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1160 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c29[j]'(by rw [m2v2B2Fn_71__sz_c29]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_0 (i' := 520 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_2 (i' := 200 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_3
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_6 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_7
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_14 (by omega)]
  unfold m2v2B2Fn_71__t0_14
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c28 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c30 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1200 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c30[j]'(by rw [m2v2B2Fn_71__sz_c30]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_0 (i' := 560 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_2 (i' := 240 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_3
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_6 (i' := 80 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_7
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_14 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_15
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c30 (by omega)]

theorem b2Fn71_op_c31 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1240 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c31[j]'(by rw [m2v2B2Fn_71__sz_c31]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t4_0 (by omega)]
  unfold m2v2B2Fn_71__t4_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_0 (i' := 600 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_2 (i' := 280 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_3
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_6 (i' := 120 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_7
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_14 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_15
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c30 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c32 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1280 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c32[j]'(by rw [m2v2B2Fn_71__sz_c32]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_2 (by omega)]
  unfold m2v2B2Fn_71__t3_2
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_4 (by omega)]
  unfold m2v2B2Fn_71__t2_4
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_8 (by omega)]
  unfold m2v2B2Fn_71__t1_8
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_16 (by omega)]
  unfold m2v2B2Fn_71__t0_16
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c32 (by omega)]

theorem b2Fn71_op_c33 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1320 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c33[j]'(by rw [m2v2B2Fn_71__sz_c33]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_2 (by omega)]
  unfold m2v2B2Fn_71__t3_2
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_4 (by omega)]
  unfold m2v2B2Fn_71__t2_4
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_8 (by omega)]
  unfold m2v2B2Fn_71__t1_8
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_16 (by omega)]
  unfold m2v2B2Fn_71__t0_16
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c32 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c34 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1360 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c34[j]'(by rw [m2v2B2Fn_71__sz_c34]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 80 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_2 (by omega)]
  unfold m2v2B2Fn_71__t3_2
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_4 (by omega)]
  unfold m2v2B2Fn_71__t2_4
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_8 (by omega)]
  unfold m2v2B2Fn_71__t1_8
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_16 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_17
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c34 (by omega)]

theorem b2Fn71_op_c35 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1400 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c35[j]'(by rw [m2v2B2Fn_71__sz_c35]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 120 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_2 (by omega)]
  unfold m2v2B2Fn_71__t3_2
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_4 (by omega)]
  unfold m2v2B2Fn_71__t2_4
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_8 (by omega)]
  unfold m2v2B2Fn_71__t1_8
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_16 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_17
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c34 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c36 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1440 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c36[j]'(by rw [m2v2B2Fn_71__sz_c36]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 160 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_2 (by omega)]
  unfold m2v2B2Fn_71__t3_2
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_4 (by omega)]
  unfold m2v2B2Fn_71__t2_4
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_8 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_9
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_18 (by omega)]
  unfold m2v2B2Fn_71__t0_18
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c36 (by omega)]

theorem b2Fn71_op_c37 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1480 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c37[j]'(by rw [m2v2B2Fn_71__sz_c37]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 200 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_2 (by omega)]
  unfold m2v2B2Fn_71__t3_2
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_4 (by omega)]
  unfold m2v2B2Fn_71__t2_4
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_8 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_9
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_18 (by omega)]
  unfold m2v2B2Fn_71__t0_18
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c36 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c38 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1520 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c38[j]'(by rw [m2v2B2Fn_71__sz_c38]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 240 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_2 (by omega)]
  unfold m2v2B2Fn_71__t3_2
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_4 (by omega)]
  unfold m2v2B2Fn_71__t2_4
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_8 (i' := 80 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_9
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_18 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_19
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c38 (by omega)]

theorem b2Fn71_op_c39 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1560 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c39[j]'(by rw [m2v2B2Fn_71__sz_c39]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 280 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_2 (by omega)]
  unfold m2v2B2Fn_71__t3_2
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_4 (by omega)]
  unfold m2v2B2Fn_71__t2_4
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_8 (i' := 120 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_9
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_18 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_19
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c38 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c40 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1600 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c40[j]'(by rw [m2v2B2Fn_71__sz_c40]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 320 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_2 (by omega)]
  unfold m2v2B2Fn_71__t3_2
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_4 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_5
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_10 (by omega)]
  unfold m2v2B2Fn_71__t1_10
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_20 (by omega)]
  unfold m2v2B2Fn_71__t0_20
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c40 (by omega)]

theorem b2Fn71_op_c41 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1640 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c41[j]'(by rw [m2v2B2Fn_71__sz_c41]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 360 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_2 (by omega)]
  unfold m2v2B2Fn_71__t3_2
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_4 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_5
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_10 (by omega)]
  unfold m2v2B2Fn_71__t1_10
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_20 (by omega)]
  unfold m2v2B2Fn_71__t0_20
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c40 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c42 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1680 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c42[j]'(by rw [m2v2B2Fn_71__sz_c42]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 400 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_2 (by omega)]
  unfold m2v2B2Fn_71__t3_2
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_4 (i' := 80 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_5
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_10 (by omega)]
  unfold m2v2B2Fn_71__t1_10
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_20 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_21
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c42 (by omega)]

theorem b2Fn71_op_c43 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1720 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c43[j]'(by rw [m2v2B2Fn_71__sz_c43]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 440 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_2 (by omega)]
  unfold m2v2B2Fn_71__t3_2
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_4 (i' := 120 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_5
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_10 (by omega)]
  unfold m2v2B2Fn_71__t1_10
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_20 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_21
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c42 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c44 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1760 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c44[j]'(by rw [m2v2B2Fn_71__sz_c44]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 480 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_2 (by omega)]
  unfold m2v2B2Fn_71__t3_2
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_4 (i' := 160 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_5
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_10 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_11
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_22 (by omega)]
  unfold m2v2B2Fn_71__t0_22
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c44 (by omega)]

theorem b2Fn71_op_c45 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1800 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c45[j]'(by rw [m2v2B2Fn_71__sz_c45]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 520 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_2 (by omega)]
  unfold m2v2B2Fn_71__t3_2
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_4 (i' := 200 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_5
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_10 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_11
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_22 (by omega)]
  unfold m2v2B2Fn_71__t0_22
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c44 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c46 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1840 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c46[j]'(by rw [m2v2B2Fn_71__sz_c46]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 560 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_2 (by omega)]
  unfold m2v2B2Fn_71__t3_2
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_4 (i' := 240 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_5
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_10 (i' := 80 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_11
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_22 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_23
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c46 (by omega)]

theorem b2Fn71_op_c47 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1880 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c47[j]'(by rw [m2v2B2Fn_71__sz_c47]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 600 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t3_2 (by omega)]
  unfold m2v2B2Fn_71__t3_2
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_4 (i' := 280 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_5
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_10 (i' := 120 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_11
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_22 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_23
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c46 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c48 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1920 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c48[j]'(by rw [m2v2B2Fn_71__sz_c48]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 640 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_2 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_3
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_6 (by omega)]
  unfold m2v2B2Fn_71__t2_6
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_12 (by omega)]
  unfold m2v2B2Fn_71__t1_12
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_24 (by omega)]
  unfold m2v2B2Fn_71__t0_24
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c48 (by omega)]

theorem b2Fn71_op_c49 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[1960 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c49[j]'(by rw [m2v2B2Fn_71__sz_c49]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 680 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_2 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_3
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_6 (by omega)]
  unfold m2v2B2Fn_71__t2_6
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_12 (by omega)]
  unfold m2v2B2Fn_71__t1_12
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_24 (by omega)]
  unfold m2v2B2Fn_71__t0_24
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c48 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c50 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[2000 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c50[j]'(by rw [m2v2B2Fn_71__sz_c50]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 720 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_2 (i' := 80 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_3
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_6 (by omega)]
  unfold m2v2B2Fn_71__t2_6
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_12 (by omega)]
  unfold m2v2B2Fn_71__t1_12
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_24 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_25
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c50 (by omega)]

theorem b2Fn71_op_c51 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[2040 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c51[j]'(by rw [m2v2B2Fn_71__sz_c51]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 760 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_2 (i' := 120 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_3
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_6 (by omega)]
  unfold m2v2B2Fn_71__t2_6
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_12 (by omega)]
  unfold m2v2B2Fn_71__t1_12
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_24 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_25
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c50 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c52 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[2080 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c52[j]'(by rw [m2v2B2Fn_71__sz_c52]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 800 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_2 (i' := 160 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_3
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_6 (by omega)]
  unfold m2v2B2Fn_71__t2_6
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_12 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_13
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_26 (by omega)]
  unfold m2v2B2Fn_71__t0_26
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c52 (by omega)]

theorem b2Fn71_op_c53 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[2120 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c53[j]'(by rw [m2v2B2Fn_71__sz_c53]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 840 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_2 (i' := 200 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_3
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_6 (by omega)]
  unfold m2v2B2Fn_71__t2_6
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_12 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_13
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_26 (by omega)]
  unfold m2v2B2Fn_71__t0_26
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c52 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c54 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[2160 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c54[j]'(by rw [m2v2B2Fn_71__sz_c54]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 880 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_2 (i' := 240 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_3
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_6 (by omega)]
  unfold m2v2B2Fn_71__t2_6
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_12 (i' := 80 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_13
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_26 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_27
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c54 (by omega)]

theorem b2Fn71_op_c55 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[2200 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c55[j]'(by rw [m2v2B2Fn_71__sz_c55]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 920 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_2 (i' := 280 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_3
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t2_6 (by omega)]
  unfold m2v2B2Fn_71__t2_6
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_12 (i' := 120 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_13
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_26 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_27
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c54 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c56 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[2240 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c56[j]'(by rw [m2v2B2Fn_71__sz_c56]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 960 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_2 (i' := 320 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_3
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_6 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_7
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_14 (by omega)]
  unfold m2v2B2Fn_71__t1_14
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_28 (by omega)]
  unfold m2v2B2Fn_71__t0_28
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c56 (by omega)]

theorem b2Fn71_op_c57 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[2280 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c57[j]'(by rw [m2v2B2Fn_71__sz_c57]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 1000 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_2 (i' := 360 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_3
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_6 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_7
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_14 (by omega)]
  unfold m2v2B2Fn_71__t1_14
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_28 (by omega)]
  unfold m2v2B2Fn_71__t0_28
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c56 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c58 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[2320 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c58[j]'(by rw [m2v2B2Fn_71__sz_c58]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 1040 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_2 (i' := 400 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_3
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_6 (i' := 80 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_7
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_14 (by omega)]
  unfold m2v2B2Fn_71__t1_14
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_28 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_29
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c58 (by omega)]

theorem b2Fn71_op_c59 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[2360 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c59[j]'(by rw [m2v2B2Fn_71__sz_c59]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 1080 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_2 (i' := 440 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_3
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_6 (i' := 120 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_7
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_14 (by omega)]
  unfold m2v2B2Fn_71__t1_14
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_28 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_29
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c58 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c60 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[2400 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c60[j]'(by rw [m2v2B2Fn_71__sz_c60]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 1120 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_2 (i' := 480 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_3
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_6 (i' := 160 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_7
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_14 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_15
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_30 (by omega)]
  unfold m2v2B2Fn_71__t0_30
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c60 (by omega)]

theorem b2Fn71_op_c61 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[2440 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c61[j]'(by rw [m2v2B2Fn_71__sz_c61]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 1160 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_2 (i' := 520 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_3
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_6 (i' := 200 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_7
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_14 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_15
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_30 (by omega)]
  unfold m2v2B2Fn_71__t0_30
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c60 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c62 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[2480 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c62[j]'(by rw [m2v2B2Fn_71__sz_c62]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 1200 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_2 (i' := 560 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_3
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_6 (i' := 240 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_7
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_14 (i' := 80 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_15
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_30 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_31
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c62 (by omega)]

theorem b2Fn71_op_c63 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[2520 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c63[j]'(by rw [m2v2B2Fn_71__sz_c63]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t5_0 (by omega)]
  unfold m2v2B2Fn_71__t5_0
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t4_0 (i' := 1240 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t4_1
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t3_2 (i' := 600 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t3_3
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t2_6 (i' := 280 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_7
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_14 (i' := 120 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t1_15
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_30 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_31
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c62 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c64 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[2560 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c64[j]'(by rw [m2v2B2Fn_71__sz_c64]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t5_0 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_8
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_16 (by omega)]
  unfold m2v2B2Fn_71__t1_16
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_32 (by omega)]
  unfold m2v2B2Fn_71__t0_32
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c64 (by omega)]

theorem b2Fn71_op_c65 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[2600 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c65[j]'(by rw [m2v2B2Fn_71__sz_c65]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t5_0 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_8
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_16 (by omega)]
  unfold m2v2B2Fn_71__t1_16
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t0_32 (by omega)]
  unfold m2v2B2Fn_71__t0_32
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c64 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c66 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[2640 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c66[j]'(by rw [m2v2B2Fn_71__sz_c66]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t5_0 (i' := 80 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_8
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_16 (by omega)]
  unfold m2v2B2Fn_71__t1_16
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_32 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_33
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c66 (by omega)]

theorem b2Fn71_op_c67 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[2680 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c67[j]'(by rw [m2v2B2Fn_71__sz_c67]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t5_0 (i' := 120 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_8
  rw [b2_arr_get_L m2v2B2Fn_71__sz_t1_16 (by omega)]
  unfold m2v2B2Fn_71__t1_16
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t0_32 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_33
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c66 (i' := j) (by omega) (by omega)]

theorem b2Fn71_op_c68 (j : Nat) (hj : j < 40) :
    m2v2B2FnOps_71[2720 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c68[j]'(by rw [m2v2B2Fn_71__sz_c68]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t5_0 (i' := 160 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_8
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_16 (i' := j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_34
  rw [b2_arr_get_L m2v2B2Fn_71__sz_c68 (by omega)]

theorem b2Fn71_op_c69 (j : Nat) (hj : j < 16) :
    m2v2B2FnOps_71[2760 + j]'(by rw [m2v2B2FnOps_71_size]; omega) = m2v2B2Fn_71__c69[j]'(by rw [m2v2B2Fn_71__sz_c69]; omega) := by
  unfold m2v2B2FnOps_71
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t5_0 (i' := 200 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t2_8
  rw [b2_arr_get_R m2v2B2Fn_71__sz_t1_16 (i' := 40 + j) (by omega) (by omega)]
  unfold m2v2B2Fn_71__t0_34
  rw [b2_arr_get_R m2v2B2Fn_71__sz_c68 (i' := j) (by omega) (by omega)]


/-! ## Section 2: `tTbl` 51-Byte Buffer Invariant & Reusable Doubling Loop Lemma -/

/-- A 51-byte chunk representing `e : EF3` with `PackedBound ((k + 1) * PNat)`. -/
def M2V2TTblChunk (k : Nat) (b51 : ByteArray) (e : EF3) : Prop :=
  ∃ w : Int, PackedBound ((k + 1) * PNat) w ∧ unpack17 w = e ∧ b51.size = 51 ∧ decodeScriptNum b51 = w

theorem b2_ttbl_chunk_to_entry {k : Nat} (hk : k ≤ 5) {b51 : ByteArray} {e : EF3}
    (h : M2V2TTblChunk k b51 e) : M2V2TTblEntry b51 e := by
  rcases h with ⟨w, hpb, hu, hsz, hdec⟩
  exact ⟨w, sc_packedBound_mono (Nat.mul_le_mul_right PNat (by omega)) hpb, hu, hsz, hdec⟩

def m2v2ConcatBA : List ByteArray → ByteArray
  | [] => ByteArray.empty
  | b :: bs => b ++ m2v2ConcatBA bs

theorem m2v2ConcatBA_append (xs ys : List ByteArray) :
    m2v2ConcatBA (xs ++ ys) = m2v2ConcatBA xs ++ m2v2ConcatBA ys := by
  induction xs with
  | nil => simp [m2v2ConcatBA, b3_ba_empty_append]
  | cons x tl ih =>
    simp only [List.cons_append, m2v2ConcatBA, ih]
    apply ba_ext; simp only [ba_data_append, Array.append_assoc]

theorem m2v2ConcatBA_size_51 (xs : List ByteArray) (h51 : ∀ b ∈ xs, b.size = 51) :
    (m2v2ConcatBA xs).size = 51 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [m2v2ConcatBA, List.length_cons, m2v2_ba_size_append]
    rw [h51 x (by simp), ih (fun b hb => h51 b (by simp [hb]))]; omega

/-- Predicate: `bs` is a list of 51-byte chunks matching `es` at level `k`. -/
def M2V2TTblChunks (k : Nat) (bs : List ByteArray) (es : List EF3) : Prop :=
  bs.length = es.length ∧ ∀ i < es.length, M2V2TTblChunk k (bs.getD i ByteArray.empty) (es.getD i EF3.zero)

theorem b2_ttbl_chunks_mono {k1 k2 : Nat} (hle : k1 ≤ k2) {bs : List ByteArray} {es : List EF3}
    (h : M2V2TTblChunks k1 bs es) : M2V2TTblChunks k2 bs es := by
  refine ⟨h.1, fun i hi => ?_⟩
  rcases h.2 i hi with ⟨w, hpb, hu, hsz, hdec⟩
  exact ⟨w, sc_packedBound_mono (Nat.mul_le_mul_right PNat (by omega)) hpb, hu, hsz, hdec⟩

theorem b2_ttbl_chunks_append {k : Nat} {bs1 bs2 : List ByteArray} {es1 es2 : List EF3}
    (h1 : M2V2TTblChunks k bs1 es1) (h2 : M2V2TTblChunks k bs2 es2) :
    M2V2TTblChunks k (bs1 ++ bs2) (es1 ++ es2) := by
  have h1len := h1.1
  refine ⟨by simp [h1.1, h2.1], fun i hi => ?_⟩
  simp only [List.length_append] at hi
  by_cases hlt : i < es1.length
  · have hltB : i < bs1.length := by omega
    simp only [List.getD, List.getElem?_append_left hltB, List.getElem?_append_left hlt]
    exact h1.2 i hlt
  · have hgeB : bs1.length ≤ i := by omega
    have hgeE : es1.length ≤ i := by omega
    simp only [List.getD, List.getElem?_append_right hgeB, List.getElem?_append_right hgeE]
    rw [h1.1]
    exact h2.2 (i - es1.length) (by omega)

theorem b2_ttbl_chunks_single (e : EF3) (he : e.canonical) :
    M2V2TTblChunks 0 [m2v2Pack51EF3 e] [e] := by
  refine ⟨rfl, fun i hi => ?_⟩
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  have ⟨_, _, hsz, hdec⟩ := b3_pack17_fits51 e he
  exact ⟨pack17 e, sc_packedBound_mono (by omega) (pack17_packedBound e he), unpack17_pack17 e he, hsz, hdec⟩

/-- Any packed `w` with `PackedBound (6 * PNat) w` encodes into 51 bytes cleanly via `padScriptNum`. -/
theorem b2_pack51_of_pb6 {w : Int} (hw : PackedBound (6 * PNat) w) :
    ∃ b51 : ByteArray, padScriptNum (encodeScriptNum w) 51 = some b51 ∧
      b51.size = 51 ∧ decodeScriptNum b51 = w := by
  have hpb8 : PackedBound (8 * PNat) w := sc_packedBound_mono (Nat.mul_le_mul_right PNat (by decide)) hw
  refine ⟨m2v2Pack51 w, m2v2Pack51_padScriptNum hpb8, ?_, m2v2Pack51_decode hpb8⟩
  unfold m2v2Pack51; change (encodeNatFixed 51 _).toArray.size = 51; simp [encodeNatFixed_length]

/-- Reusable inductive proof for all 5 identical 15-op `tTbl` doubling loops in `b2Fn71`
    (`ip0 = 1202, 1228, 1254, 1280, 1306`). -/
theorem b2Fn71_ttbl_double_loop {ops : Array Opcode} {ip0 cs : Nat} {cfg : VmConfig} (hcfg : OkCfg cfg)
    {fn : List (ByteArray × ByteArray)} {ctrl : List ControlEntry} (hact : executionIsActive ctrl = true)
    {alt rest : List ByteArray} {tx : Tx} {idx : Nat}
    (hLen : ip0 + 15 ≤ ops.size)
    (h0  : ops[ip0 + 0]'(by omega) = .opBegin)
    (h1  : ops[ip0 + 1]'(by omega) = .push (.direct 1) (ByteArray.mk #[0x33]))
    (h2  : ops[ip0 + 2]'(by omega) = .opSplit)
    (h3  : ops[ip0 + 3]'(by omega) = .opToAltStack)
    (h4  : ops[ip0 + 4]'(by omega) = .opBin2Num)
    (h5  : ops[ip0 + 5]'(by omega) = .opSmallInt 2)
    (h6  : ops[ip0 + 6]'(by omega) = .opPick)
    (h7  : ops[ip0 + 7]'(by omega) = .opAdd)
    (h8  : ops[ip0 + 8]'(by omega) = .push (.direct 1) (ByteArray.mk #[0x33]))
    (h9  : ops[ip0 + 9]'(by omega) = .opNum2Bin)
    (h10 : ops[ip0 + 10]'(by omega) = .opCat)
    (h11 : ops[ip0 + 11]'(by omega) = .opFromAltStack)
    (h12 : ops[ip0 + 12]'(by omega) = .opSize)
    (h13 : ops[ip0 + 13]'(by omega) = .opNot)
    (h14 : ops[ip0 + 14]'(by omega) = .opUntil)
    {k : Nat} (hk : k ≤ 4) {del : EF3} (hdel : del.canonical)
    {bs : List ByteArray} {es : List EF3} (hCh : M2V2TTblChunks k bs es)
    (hne : bs ≠ []) {acc : ByteArray} (hCap : acc.size + 51 * bs.length ≤ 10000) :
    ∃ bs' : List ByteArray,
      M2V2TTblChunks (k + 1) bs' (es.map (fun t => EF3.add t del)) ∧
      RunsTo (1 + 14 * bs.length)
        { ops, ip := ip0, codeSep := cs,
          stack := m2v2ConcatBA bs :: acc :: encodeScriptNum (pack17 del) :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
        { ops, ip := ip0 + 15, codeSep := cs,
          stack := ByteArray.empty :: (acc ++ m2v2ConcatBA bs') :: encodeScriptNum (pack17 del) :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hIter : ∀ (bsRem : List ByteArray) (esRem : List EF3) (accCur : ByteArray),
      M2V2TTblChunks k bsRem esRem → bsRem ≠ [] → accCur.size + 51 * bsRem.length ≤ 10000 →
      ∃ bsOut : List ByteArray,
        M2V2TTblChunks (k + 1) bsOut (esRem.map (fun t => EF3.add t del)) ∧
        RunsTo (14 * bsRem.length)
          { ops, ip := ip0 + 1, codeSep := cs,
            stack := m2v2ConcatBA bsRem :: accCur :: encodeScriptNum (pack17 del) :: rest,
            altStack := alt, controlStack := .loop ip0 false :: ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
          { ops, ip := ip0 + 15, codeSep := cs,
            stack := ByteArray.empty :: (accCur ++ m2v2ConcatBA bsOut) :: encodeScriptNum (pack17 del) :: rest,
            altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    intro bsRem
    induction bsRem with
    | nil => intro _ _ _ hne; exact absurd rfl hne
    | cons hd tl ih =>
      intro esRem accCur hC _ hCsz
      cases esRem with
      | nil => exact absurd hC.1 (by simp)
      | cons e0 esTl =>
        have hactL : executionIsActive (.loop ip0 false :: ctrl) = true := by
          simp [executionIsActive, hact]
        have hHd : M2V2TTblChunk k hd e0 := hC.2 0 (by simp)
        rcases hHd with ⟨w0, hw0B, hw0U, hhdSz, hhdDec⟩
        have hK2 : (k + 1) * PNat + PNat = (k + 2) * PNat := by
          simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]; omega
        have hSumB : PackedBound ((k + 2) * PNat) (w0 + pack17 del) :=
          sc_packedBound_mono (by rw [hK2]; exact Nat.le_refl _) (sc_packedBound_add hw0B (pack17_packedBound del hdel))
        have hSumB6 : PackedBound (6 * PNat) (w0 + pack17 del) :=
          sc_packedBound_mono (Nat.mul_le_mul_right PNat (by omega)) hSumB
        have hSumU : unpack17 (w0 + pack17 del) = EF3.add e0 del := by
          have hle6 : (k + 1) * PNat + PNat ≤ 6 * PNat := by
            rw [hK2]; exact Nat.mul_le_mul_right PNat (by omega)
          have h6le : 6 * PNat ≤ 256 ^ 17 := by unfold PNat; decide
          rw [sc_unpack17_add hw0B (pack17_packedBound del hdel) (Nat.le_trans hle6 h6le), hw0U, unpack17_pack17 del hdel]
        have ⟨b51', hpad', hsz51', hdec51'⟩ := b2_pack51_of_pb6 hSumB6
        have hSpL : (hd ++ m2v2ConcatBA tl).extract 0 51 = hd := by
          rw [← hhdSz]; exact m2v2_ba_extract_append_left _ _
        have hSpR : (hd ++ m2v2ConcatBA tl).extract 51 (hd ++ m2v2ConcatBA tl).size = m2v2ConcatBA tl := by
          rw [← hhdSz]; exact m2v2_ba_extract_append_right _ _
        have hCatSz : (accCur ++ b51').data.size ≤ 10000 := by
          show (accCur ++ b51').size ≤ 10000
          rw [m2v2_ba_size_append, hsz51']
          simp only [List.length_cons] at hCsz; omega
        have hTailC : M2V2TTblChunks k tl esTl :=
          ⟨by have := hC.1; simp at this; exact this, fun j hj => by
            have := hC.2 (j + 1) (by simp; omega)
            simpa [List.getD] using this⟩
        have hTlSz : (m2v2ConcatBA tl).size = 51 * tl.length :=
          m2v2ConcatBA_size_51 tl (fun b hb => by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
            have hlt : j < esTl.length := by rw [← hTailC.1]; exact hj
            have hcj := hTailC.2 j hlt
            have heq : tl.getD j ByteArray.empty = tl[j]'hj := by simp [List.getD, hj]
            rw [heq] at hcj; exact hcj.choose_spec.2.2.1)
        have hfw0 : FitsNum w0 := packedBound_fitsNum (by
          have : (k + 1) * PNat ≤ 5 * PNat := Nat.mul_le_mul_right PNat (by omega)
          have : 5 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
          omega) hw0B
        have hfDel : FitsNum (pack17 del) := packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound del hdel)
        have hfSum : FitsNum (w0 + pack17 del) := packedBound_fitsNum (by unfold PNat; decide) hSumB6
        have hhdFit : hd.data.size ≤ 10000 := by show hd.size ≤ 10000; omega
        have hstep13 : ∀ (cond : ByteArray) (hcond : cond = encodeScriptNum (if (Int.ofNat (m2v2ConcatBA tl).size == 0) = true then 1 else 0)),
            RunsTo 13
              { ops, ip := ip0 + 1, codeSep := cs,
                stack := m2v2ConcatBA (hd :: tl) :: accCur :: encodeScriptNum (pack17 del) :: rest,
                altStack := alt, controlStack := .loop ip0 false :: ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
              { ops, ip := ip0 + 14, codeSep := cs,
                stack := cond :: m2v2ConcatBA tl :: (accCur ++ b51') :: encodeScriptNum (pack17 del) :: rest,
                altStack := alt, controlStack := .loop ip0 false :: ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
          intro cond hcond
          apply rt_cast_cost (show 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))))) = 13 by decide)
          apply rt_push (.direct 1) _ hcfg hactL (by omega) h1 (by decide) (by decide)
          rw [b2_enc_u8 51 (by decide) (by decide)]
          apply rt_split hcfg hactL (by omega) h2 (fitsNum_small 51 (by decide))
            (by show 51 ≤ (hd ++ m2v2ConcatBA tl).size; rw [m2v2_ba_size_append, hhdSz]; omega)
          simp only [m2v2ConcatBA]
          rw [hSpL, hSpR]
          apply rt_toAlt hactL (by omega) h3
          apply rt_bin2num hcfg hactL (by omega) h4 hhdFit (by rw [hhdDec]; exact hfw0)
          rw [hhdDec]
          apply rt_smallInt 2 hactL (by omega) h5
          apply rt_pick hcfg hactL (by omega) h6 (fitsNum_small 2 (by decide)) rfl
          apply rt_add hcfg hactL (by omega) h7 hfw0 hfDel hfSum
          apply rt_push (.direct 1) _ hcfg hactL (by omega) h8 (by decide) (by decide)
          rw [b2_enc_u8 51 (by decide) (by decide)]
          apply rt_num2bin hcfg hactL (by omega) h9 (fitsNum_small 51 (by decide)) (by decide) hfSum hpad'
          apply rt_cat hcfg hactL (by omega) h10 hCatSz
          apply rt_fromAlt hactL (by omega) h11
          apply rt_size hactL (by omega) h12
          apply rt_not hcfg hactL (by omega) h13 (fitsNum_small (m2v2ConcatBA tl).size (by rw [hTlSz]; simp only [List.length_cons] at hCsz; omega))
          rw [hcond]
          exact runsTo_refl _
        cases tl with
        | nil =>
          cases esTl with
          | cons _ _ => exact absurd hTailC.1 (by simp)
          | nil =>
            refine ⟨[b51'], ⟨rfl, fun j hj => ?_⟩, ?_⟩
            · have hj0 : j = 0 := by simp at hj; omega
              subst hj0; exact ⟨w0 + pack17 del, hSumB, hSumU, hsz51', hdec51'⟩
            · apply rt_cast_cost (show 13 + 1 = 14 * 1 by decide)
              apply runsTo_trans (hstep13 (encodeScriptNum 1) (by rfl))
              have hExit := runsTo_step_eq
                { ops, ip := ip0 + 14, codeSep := cs,
                  stack := encodeScriptNum 1 :: ByteArray.empty :: (accCur ++ b51') :: encodeScriptNum (pack17 del) :: rest,
                  altStack := alt, controlStack := .loop ip0 false :: ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
                { ops, ip := ip0 + 15, codeSep := cs,
                  stack := ByteArray.empty :: (accCur ++ b51') :: encodeScriptNum (pack17 del) :: rest,
                  altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
                .opUntil rfl (by dsimp only; omega) h14 (by
                  have h1e : encodeScriptNum 1 = ByteArray.mk #[0x01] := (b2_enc_u8 1 (by decide) (by decide)).symm
                  rw [h1e]; unfold stepOne; simp [executionIsActive, hact, toBool, toBoolBytes])
              have heq : accCur ++ m2v2ConcatBA [b51'] = accCur ++ b51' := by
                simp only [m2v2ConcatBA, b3_ba_append_empty]
              rw [heq]; exact hExit
        | cons hd2 tl2 =>
          have hne2 : hd2 :: tl2 ≠ [] := List.cons_ne_nil _ _
          have hCsz2 : (accCur ++ b51').size + 51 * (hd2 :: tl2).length ≤ 10000 := by
            rw [m2v2_ba_size_append, hsz51']; simp only [List.length_cons] at hCsz ⊢; omega
          have ⟨bsOut2, hCh2, hRun2⟩ := ih esTl (accCur ++ b51') hTailC hne2 hCsz2
          have hSzPos : (m2v2ConcatBA (hd2 :: tl2)).size ≠ 0 := by rw [hTlSz]; simp only [List.length_cons]; omega
          refine ⟨b51' :: bsOut2, ⟨by simp [hCh2.1], fun j hj => ?_⟩, ?_⟩
          · cases j with
            | zero => exact ⟨w0 + pack17 del, hSumB, hSumU, hsz51', hdec51'⟩
            | succ j' =>
              have hj' : j' < (esTl.map (fun t => EF3.add t del)).length := by simp at hj ⊢; omega
              simpa [List.getD] using hCh2.2 j' hj'
          · apply rt_cast_cost (show 13 + (1 + 14 * (hd2 :: tl2).length) = 14 * (hd :: hd2 :: tl2).length by
              simp only [List.length_cons]; omega)
            have hBeq0 : (Int.ofNat (m2v2ConcatBA (hd2 :: tl2)).size == 0) = false := by
              simp only [beq_eq_false_iff_ne]; intro h; exact hSzPos (Int.ofNat.inj h)
            apply runsTo_trans (hstep13 (encodeScriptNum 0) (by rw [hBeq0]; rfl))
            have hCont := runsTo_step_eq
              { ops, ip := ip0 + 14, codeSep := cs,
                stack := encodeScriptNum 0 :: m2v2ConcatBA (hd2 :: tl2) :: (accCur ++ b51') :: encodeScriptNum (pack17 del) :: rest,
                altStack := alt, controlStack := .loop ip0 false :: ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
              { ops, ip := ip0 + 1, codeSep := cs,
                stack := m2v2ConcatBA (hd2 :: tl2) :: (accCur ++ b51') :: encodeScriptNum (pack17 del) :: rest,
                altStack := alt, controlStack := .loop ip0 false :: ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
              .opUntil rfl (by dsimp only; omega) h14 (by
                have h0e : encodeScriptNum 0 = ByteArray.empty := rfl
                rw [h0e]; unfold stepOne; simp [executionIsActive, hact, toBool, toBoolBytes])
            apply runsTo_trans hCont
            have heq : (accCur ++ b51') ++ m2v2ConcatBA bsOut2 = accCur ++ m2v2ConcatBA (b51' :: bsOut2) := by
              simp only [m2v2ConcatBA]; apply ba_ext; simp only [ba_data_append, Array.append_assoc]
            rw [← heq]; exact hRun2
  have ⟨bs', hCh', hRun⟩ := hIter bs es acc hCh hne hCap
  refine ⟨bs', hCh', ?_⟩
  have hBeg := runsTo_step_eq
    { ops, ip := ip0, codeSep := cs,
      stack := m2v2ConcatBA bs :: acc :: encodeScriptNum (pack17 del) :: rest,
      altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
    { ops, ip := ip0 + 1, codeSep := cs,
      stack := m2v2ConcatBA bs :: acc :: encodeScriptNum (pack17 del) :: rest,
      altStack := alt, controlStack := .loop ip0 false :: ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
    .opBegin rfl (by dsimp only; omega) h0 (by unfold stepOne; simp [executionIsActive, hact])
  exact runsTo_trans hBeg hRun

/-! ## Section 3: Additional Packed-17B & `EF3` Algebra Helpers for `b2Fn71` -/

private theorem b2m_ofNat_pack3_sub (a0 a1 a2 b0 b1 b2 : Nat)
    (h0 : b0 ≤ a0) (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) :
    Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) -
    Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) =
    Int.ofNat ((a0 - b0) + 256 ^ 17 * ((a1 - b1) + 256 ^ 17 * (a2 - b2))) := by
  have hNat : (a0 - b0) + 256 ^ 17 * ((a1 - b1) + 256 ^ 17 * (a2 - b2)) +
      (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) = a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2) := by
    have s0 : a0 - b0 + b0 = a0 := Nat.sub_add_cancel h0
    have s1 : a1 - b1 + b1 = a1 := Nat.sub_add_cancel h1
    have s2 : a2 - b2 + b2 = a2 := Nat.sub_add_cancel h2
    have hinner : ((a1 - b1) + 256 ^ 17 * (a2 - b2)) + (b1 + 256 ^ 17 * b2) = a1 + 256 ^ 17 * a2 := by
      calc ((a1 - b1) + 256 ^ 17 * (a2 - b2)) + (b1 + 256 ^ 17 * b2)
          = ((a1 - b1) + b1) + (256 ^ 17 * (a2 - b2) + 256 ^ 17 * b2) := by omega
        _ = a1 + 256 ^ 17 * ((a2 - b2) + b2) := by rw [s1, ← Nat.mul_add]
        _ = a1 + 256 ^ 17 * a2 := by rw [s2]
    calc (a0 - b0) + 256 ^ 17 * ((a1 - b1) + 256 ^ 17 * (a2 - b2)) + (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))
        = ((a0 - b0) + b0) + (256 ^ 17 * ((a1 - b1) + 256 ^ 17 * (a2 - b2)) + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) := by omega
      _ = a0 + 256 ^ 17 * (((a1 - b1) + 256 ^ 17 * (a2 - b2)) + (b1 + 256 ^ 17 * b2)) := by rw [s0, ← Nat.mul_add]
      _ = a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2) := by rw [hinner]
  have hI : Int.ofNat ((a0 - b0) + 256 ^ 17 * ((a1 - b1) + 256 ^ 17 * (a2 - b2))) +
      Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) =
      Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) := congrArg Int.ofNat hNat
  omega

theorem b2_packedBound_add_1 {M : Nat} {w : Int} (hw : PackedBound M w) :
    PackedBound (M + 2) (w + 1) ∧ (M + 2 ≤ 256 ^ 17 → unpack17 (w + 1) = EF3.add (unpack17 w) EF3.one) := by
  have h1 : PackedBound 2 (pack17 EF3.one) := by
    rw [b2_pack17_one]; exact ⟨1, 0, 0, by decide, by decide, by decide, rfl⟩
  have hB : PackedBound (M + 2) (w + 1) := by
    have := sc_packedBound_add hw h1; rw [b2_pack17_one] at this; exact this
  refine ⟨hB, fun hle => ?_⟩
  have hU : unpack17 (w + pack17 EF3.one) = EF3.add (unpack17 w) (unpack17 (pack17 EF3.one)) :=
    sc_unpack17_add hw h1 (by omega)
  rw [b2_pack17_one] at hU
  rw [hU, ← b2_pack17_one, unpack17_pack17 EF3.one b2_ef3_one_canon]

theorem b2_packedBound_kP (k : Nat) (hk : k * PNat < 256 ^ 17) :
    PackedBound (k * PNat + 1) (P_PACKED * Int.ofNat k) ∧
    unpack17 (P_PACKED * Int.ofNat k) = EF3.zero := by
  have hEq : P_PACKED * Int.ofNat k =
      Int.ofNat (k * PNat + 256 ^ 17 * (k * PNat + 256 ^ 17 * (k * PNat))) := by
    have hP : P_PACKED = Int.ofNat (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) := by
      unfold P_PACKED PNat B136 B272 P; decide
    rw [hP]
    change Int.ofNat ((PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) * k) = _
    congr 1; simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm PNat k]
  rw [hEq]
  refine ⟨⟨k * PNat, k * PNat, k * PNat, by omega, by omega, by omega, rfl⟩, ?_⟩
  rw [unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.zero; simp only [EF3.mk.injEq]
  have h0 : Int.ofNat (k * PNat) % P = 0 := by
    have : Int.ofNat (k * PNat) = Int.ofNat k * P := by unfold PNat P; rfl
    rw [this, Int.mul_emod_left]
  exact ⟨h0, h0, h0⟩

theorem b2_packedBound_sub_from_kP {k : Nat} (hk : k * PNat + 1 < 256 ^ 17)
    {w : Int} {M : Nat} (hM : M ≤ k * PNat) (hw : PackedBound M w) :
    PackedBound (k * PNat + 1) (P_PACKED * Int.ofNat k - w) ∧
    unpack17 (P_PACKED * Int.ofNat k - w) = ef3Neg (unpack17 w) := by
  rcases hw with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  have hP : P_PACKED * Int.ofNat k =
      Int.ofNat (k * PNat + 256 ^ 17 * (k * PNat + 256 ^ 17 * (k * PNat))) := by
    have h1 : P_PACKED = Int.ofNat (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) := by
      unfold P_PACKED PNat B136 B272 P; decide
    rw [h1]
    change Int.ofNat ((PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) * k) = _
    congr 1; simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm PNat k]
  rw [hP, b2m_ofNat_pack3_sub _ _ _ _ _ _ (by omega) (by omega) (by omega)]
  refine ⟨⟨k * PNat - a0, k * PNat - a1, k * PNat - a2, by omega, by omega, by omega, rfl⟩, ?_⟩
  rw [unpack17_of_packed (by omega) (by omega) (by omega), unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold ef3Neg; simp only [EF3.mk.injEq]
  have hNeg : ∀ a : Nat, a < k * PNat → (Int.ofNat (k * PNat - a)) % P = (P - (Int.ofNat a % P) % P) % P := fun a ha => by
    have h1 : Int.ofNat (k * PNat - a) = (P - Int.ofNat a % P) + (Int.ofNat k - 1 - Int.ofNat a / P) * P := by
      have hsub : (k * PNat - a) + a = k * PNat := Nat.sub_add_cancel (by omega)
      have hi : Int.ofNat (k * PNat - a) + Int.ofNat a = Int.ofNat (k * PNat) := congrArg Int.ofNat hsub
      have hdm := Int.mul_ediv_add_emod (Int.ofNat a) P
      have hkp : Int.ofNat (k * PNat) = Int.ofNat k * P := by unfold PNat P; rfl
      rw [hkp] at hi
      have hmul : (Int.ofNat k - 1 - Int.ofNat a / P) * P = Int.ofNat k * P - P - P * (Int.ofNat a / P) := by
        simp only [Int.sub_mul, Int.one_mul, Int.mul_comm (Int.ofNat a / P) P]
      omega
    rw [h1, Int.add_mul_emod_self_right, Int.emod_emod]
  exact ⟨hNeg a0 (by omega), hNeg a1 (by omega), hNeg a2 (by omega)⟩

theorem b2_ef3_sub_assoc_add (a b c : EF3) :
    EF3.sub (EF3.sub a b) c = EF3.sub a (EF3.add b c) := by
  unfold EF3.sub EF3.add fSub fAdd; simp only [EF3.mk.injEq]
  have h : ∀ x y z : Int, ((x - y + P) % P - z + P) % P = (x - (y + z) % P + P) % P := fun x y z => by
    have h1 : (x - y + P) % P - z + P = (x - y - z + 2 * P) - ((x - y + P) / P) * P := by
      have hdm := Int.mul_ediv_add_emod (x - y + P) P; rw [Int.mul_comm] at hdm; omega
    have h2 : x - (y + z) % P + P = (x - y - z + 2 * P) + ((y + z) / P - 1) * P := by
      have hdm := Int.mul_ediv_add_emod (y + z) P; rw [Int.mul_comm] at hdm
      have hmul : ((y + z) / P - 1) * P = ((y + z) / P) * P - P := by simp [Int.sub_mul]
      omega
    rw [h1, Int.sub_mul_emod_self_right, Int.add_mul_emod_self_right, h2, Int.add_mul_emod_self_right, Int.add_mul_emod_self_right]
  exact ⟨h _ _ _, h _ _ _, h _ _ _⟩

theorem b2_enc_768 : ByteArray.mk #[0x00, 0x03] = encodeScriptNum (Int.ofNat 768) :=
  (encodeScriptNum_of_pos_bytes 768 [0x00, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

end CashVM.WhirM2Blake3V2Cert
