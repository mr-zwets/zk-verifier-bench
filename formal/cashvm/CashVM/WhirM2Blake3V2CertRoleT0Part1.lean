import CashVM.WhirM2Blake3V2CertEqQuad
import CashVM.WhirM2Blake3V2CertMerkle
import CashVM.WhirM2Blake3V2CertRoleHeadPart1
import CashVM.WhirM2Blake3V2CertBlob2MainA

/-!
# CashVM.WhirM2Blake3V2CertRoleT0Part1

O(log n) chunk indexing, shared algebraic/VM helpers, complete separate mathematical
specifications (`WhirM2V2RoleT0AValid`, `WhirM2V2RoleT0BValid`), and pure-kernel CashVM
Hoare certification of **IN 4 (`idx = 4`, `T0-A`)** in `m2v2FnBody_93` (`ROLE_T0`, `853 ops`,
`id = 0x39`) from shipped `whir-m2-blake3-v2/code/blob1.hex`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**, **ZERO warnings**.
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

/-! ## Section 1: O(log n) Opcode Indexing for `m2v2FnOps_93` (`853` ops, 22 chunks) -/

theorem ip93 (k : Nat) (hk : k < 853) : k < m2v2FnOps_93.size := by
  rw [m2v2FnOps_93_size]; exact hk

theorem fn93_op_c0 (k : Nat) (hk : k < 40) : m2v2FnOps_93[k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c0[k]'(by rw [m2v2Fn_93__sz_c0]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  unfold m2v2Fn_93__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t2_0]; omega)]
  unfold m2v2Fn_93__t2_0; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t1_0]; omega)]
  unfold m2v2Fn_93__t1_0; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t0_0]; omega)]
  unfold m2v2Fn_93__t0_0; exact Array.getElem_append_left (by rw [m2v2Fn_93__sz_c0]; omega)

theorem fn93_op_c1 (k : Nat) (hk : k < 40) : m2v2FnOps_93[40 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c1[k]'(by rw [m2v2Fn_93__sz_c1]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  unfold m2v2Fn_93__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t2_0]; omega)]
  unfold m2v2Fn_93__t2_0; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t1_0]; omega)]
  unfold m2v2Fn_93__t1_0; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t0_0]; omega)]
  unfold m2v2Fn_93__t0_0; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_c0]; omega)]
  simp only [m2v2Fn_93__sz_c0, show 40 + k - 40 = k by omega]

theorem fn93_op_c2 (k : Nat) (hk : k < 40) : m2v2FnOps_93[80 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c2[k]'(by rw [m2v2Fn_93__sz_c2]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  unfold m2v2Fn_93__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t2_0]; omega)]
  unfold m2v2Fn_93__t2_0; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t1_0]; omega)]
  unfold m2v2Fn_93__t1_0; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t0_0]; omega)]
  simp only [m2v2Fn_93__sz_t0_0, show 80 + k - 80 = k by omega]
  unfold m2v2Fn_93__t0_1; exact Array.getElem_append_left (by rw [m2v2Fn_93__sz_c2]; omega)

theorem fn93_op_c3 (k : Nat) (hk : k < 40) : m2v2FnOps_93[120 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c3[k]'(by rw [m2v2Fn_93__sz_c3]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  unfold m2v2Fn_93__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t2_0]; omega)]
  unfold m2v2Fn_93__t2_0; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t1_0]; omega)]
  unfold m2v2Fn_93__t1_0; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t0_0]; omega)]
  simp only [m2v2Fn_93__sz_t0_0, show 120 + k - 80 = 40 + k by omega]
  unfold m2v2Fn_93__t0_1; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_c2]; omega)]
  simp only [m2v2Fn_93__sz_c2, show 40 + k - 40 = k by omega]

theorem fn93_op_c4 (k : Nat) (hk : k < 40) : m2v2FnOps_93[160 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c4[k]'(by rw [m2v2Fn_93__sz_c4]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  unfold m2v2Fn_93__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t2_0]; omega)]
  unfold m2v2Fn_93__t2_0; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t1_0]; omega)]
  simp only [m2v2Fn_93__sz_t1_0, show 160 + k - 160 = k by omega]
  unfold m2v2Fn_93__t1_1; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t0_2]; omega)]
  unfold m2v2Fn_93__t0_2; exact Array.getElem_append_left (by rw [m2v2Fn_93__sz_c4]; omega)

theorem fn93_op_c5 (k : Nat) (hk : k < 40) : m2v2FnOps_93[200 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c5[k]'(by rw [m2v2Fn_93__sz_c5]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  unfold m2v2Fn_93__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t2_0]; omega)]
  unfold m2v2Fn_93__t2_0; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t1_0]; omega)]
  simp only [m2v2Fn_93__sz_t1_0, show 200 + k - 160 = 40 + k by omega]
  unfold m2v2Fn_93__t1_1; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t0_2]; omega)]
  unfold m2v2Fn_93__t0_2; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_c4]; omega)]
  simp only [m2v2Fn_93__sz_c4, show 40 + k - 40 = k by omega]

theorem fn93_op_c6 (k : Nat) (hk : k < 40) : m2v2FnOps_93[240 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c6[k]'(by rw [m2v2Fn_93__sz_c6]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  unfold m2v2Fn_93__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t2_0]; omega)]
  unfold m2v2Fn_93__t2_0; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t1_0]; omega)]
  simp only [m2v2Fn_93__sz_t1_0, show 240 + k - 160 = 80 + k by omega]
  unfold m2v2Fn_93__t1_1; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t0_2]; omega)]
  simp only [m2v2Fn_93__sz_t0_2, show 80 + k - 80 = k by omega]
  unfold m2v2Fn_93__t0_3; exact Array.getElem_append_left (by rw [m2v2Fn_93__sz_c6]; omega)

theorem fn93_op_c7 (k : Nat) (hk : k < 40) : m2v2FnOps_93[280 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c7[k]'(by rw [m2v2Fn_93__sz_c7]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  unfold m2v2Fn_93__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t2_0]; omega)]
  unfold m2v2Fn_93__t2_0; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t1_0]; omega)]
  simp only [m2v2Fn_93__sz_t1_0, show 280 + k - 160 = 120 + k by omega]
  unfold m2v2Fn_93__t1_1; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t0_2]; omega)]
  simp only [m2v2Fn_93__sz_t0_2, show 120 + k - 80 = 40 + k by omega]
  unfold m2v2Fn_93__t0_3; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_c6]; omega)]
  simp only [m2v2Fn_93__sz_c6, show 40 + k - 40 = k by omega]

theorem fn93_op_c8 (k : Nat) (hk : k < 40) : m2v2FnOps_93[320 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c8[k]'(by rw [m2v2Fn_93__sz_c8]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  unfold m2v2Fn_93__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t2_0]; omega)]
  simp only [m2v2Fn_93__sz_t2_0, show 320 + k - 320 = k by omega]
  unfold m2v2Fn_93__t2_1; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t1_2]; omega)]
  unfold m2v2Fn_93__t1_2; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t0_4]; omega)]
  unfold m2v2Fn_93__t0_4; exact Array.getElem_append_left (by rw [m2v2Fn_93__sz_c8]; omega)

theorem fn93_op_c9 (k : Nat) (hk : k < 40) : m2v2FnOps_93[360 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c9[k]'(by rw [m2v2Fn_93__sz_c9]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  unfold m2v2Fn_93__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t2_0]; omega)]
  simp only [m2v2Fn_93__sz_t2_0, show 360 + k - 320 = 40 + k by omega]
  unfold m2v2Fn_93__t2_1; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t1_2]; omega)]
  unfold m2v2Fn_93__t1_2; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t0_4]; omega)]
  unfold m2v2Fn_93__t0_4; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_c8]; omega)]
  simp only [m2v2Fn_93__sz_c8, show 40 + k - 40 = k by omega]

theorem fn93_op_c10 (k : Nat) (hk : k < 40) : m2v2FnOps_93[400 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c10[k]'(by rw [m2v2Fn_93__sz_c10]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  unfold m2v2Fn_93__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t2_0]; omega)]
  simp only [m2v2Fn_93__sz_t2_0, show 400 + k - 320 = 80 + k by omega]
  unfold m2v2Fn_93__t2_1; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t1_2]; omega)]
  unfold m2v2Fn_93__t1_2; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t0_4]; omega)]
  simp only [m2v2Fn_93__sz_t0_4, show 80 + k - 80 = k by omega]
  unfold m2v2Fn_93__t0_5; exact Array.getElem_append_left (by rw [m2v2Fn_93__sz_c10]; omega)

theorem fn93_op_c11 (k : Nat) (hk : k < 40) : m2v2FnOps_93[440 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c11[k]'(by rw [m2v2Fn_93__sz_c11]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  unfold m2v2Fn_93__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t2_0]; omega)]
  simp only [m2v2Fn_93__sz_t2_0, show 440 + k - 320 = 120 + k by omega]
  unfold m2v2Fn_93__t2_1; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t1_2]; omega)]
  unfold m2v2Fn_93__t1_2; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t0_4]; omega)]
  simp only [m2v2Fn_93__sz_t0_4, show 120 + k - 80 = 40 + k by omega]
  unfold m2v2Fn_93__t0_5; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_c10]; omega)]
  simp only [m2v2Fn_93__sz_c10, show 40 + k - 40 = k by omega]

theorem fn93_op_c12 (k : Nat) (hk : k < 40) : m2v2FnOps_93[480 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c12[k]'(by rw [m2v2Fn_93__sz_c12]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  unfold m2v2Fn_93__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t2_0]; omega)]
  simp only [m2v2Fn_93__sz_t2_0, show 480 + k - 320 = 160 + k by omega]
  unfold m2v2Fn_93__t2_1; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t1_2]; omega)]
  simp only [m2v2Fn_93__sz_t1_2, show 160 + k - 160 = k by omega]
  unfold m2v2Fn_93__t1_3; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t0_6]; omega)]
  unfold m2v2Fn_93__t0_6; exact Array.getElem_append_left (by rw [m2v2Fn_93__sz_c12]; omega)

theorem fn93_op_c13 (k : Nat) (hk : k < 40) : m2v2FnOps_93[520 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c13[k]'(by rw [m2v2Fn_93__sz_c13]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  unfold m2v2Fn_93__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t2_0]; omega)]
  simp only [m2v2Fn_93__sz_t2_0, show 520 + k - 320 = 200 + k by omega]
  unfold m2v2Fn_93__t2_1; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t1_2]; omega)]
  simp only [m2v2Fn_93__sz_t1_2, show 200 + k - 160 = 40 + k by omega]
  unfold m2v2Fn_93__t1_3; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t0_6]; omega)]
  unfold m2v2Fn_93__t0_6; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_c12]; omega)]
  simp only [m2v2Fn_93__sz_c12, show 40 + k - 40 = k by omega]

theorem fn93_op_c14 (k : Nat) (hk : k < 40) : m2v2FnOps_93[560 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c14[k]'(by rw [m2v2Fn_93__sz_c14]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  unfold m2v2Fn_93__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t2_0]; omega)]
  simp only [m2v2Fn_93__sz_t2_0, show 560 + k - 320 = 240 + k by omega]
  unfold m2v2Fn_93__t2_1; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t1_2]; omega)]
  simp only [m2v2Fn_93__sz_t1_2, show 240 + k - 160 = 80 + k by omega]
  unfold m2v2Fn_93__t1_3; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t0_6]; omega)]
  simp only [m2v2Fn_93__sz_t0_6, show 80 + k - 80 = k by omega]
  unfold m2v2Fn_93__t0_7; exact Array.getElem_append_left (by rw [m2v2Fn_93__sz_c14]; omega)

theorem fn93_op_c15 (k : Nat) (hk : k < 40) : m2v2FnOps_93[600 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c15[k]'(by rw [m2v2Fn_93__sz_c15]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  unfold m2v2Fn_93__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t2_0]; omega)]
  simp only [m2v2Fn_93__sz_t2_0, show 600 + k - 320 = 280 + k by omega]
  unfold m2v2Fn_93__t2_1; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t1_2]; omega)]
  simp only [m2v2Fn_93__sz_t1_2, show 280 + k - 160 = 120 + k by omega]
  unfold m2v2Fn_93__t1_3; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t0_6]; omega)]
  simp only [m2v2Fn_93__sz_t0_6, show 120 + k - 80 = 40 + k by omega]
  unfold m2v2Fn_93__t0_7; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_c14]; omega)]
  simp only [m2v2Fn_93__sz_c14, show 40 + k - 40 = k by omega]

theorem fn93_op_c16 (k : Nat) (hk : k < 40) : m2v2FnOps_93[640 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c16[k]'(by rw [m2v2Fn_93__sz_c16]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  simp only [m2v2Fn_93__sz_t3_0, show 640 + k - 640 = k by omega]
  unfold m2v2Fn_93__t2_2; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t1_4]; omega)]
  unfold m2v2Fn_93__t1_4; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t0_8]; omega)]
  unfold m2v2Fn_93__t0_8; exact Array.getElem_append_left (by rw [m2v2Fn_93__sz_c16]; omega)

theorem fn93_op_c17 (k : Nat) (hk : k < 40) : m2v2FnOps_93[680 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c17[k]'(by rw [m2v2Fn_93__sz_c17]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  simp only [m2v2Fn_93__sz_t3_0, show 680 + k - 640 = 40 + k by omega]
  unfold m2v2Fn_93__t2_2; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t1_4]; omega)]
  unfold m2v2Fn_93__t1_4; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t0_8]; omega)]
  unfold m2v2Fn_93__t0_8; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_c16]; omega)]
  simp only [m2v2Fn_93__sz_c16, show 40 + k - 40 = k by omega]

theorem fn93_op_c18 (k : Nat) (hk : k < 40) : m2v2FnOps_93[720 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c18[k]'(by rw [m2v2Fn_93__sz_c18]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  simp only [m2v2Fn_93__sz_t3_0, show 720 + k - 640 = 80 + k by omega]
  unfold m2v2Fn_93__t2_2; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t1_4]; omega)]
  unfold m2v2Fn_93__t1_4; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t0_8]; omega)]
  simp only [m2v2Fn_93__sz_t0_8, show 80 + k - 80 = k by omega]
  unfold m2v2Fn_93__t0_9; exact Array.getElem_append_left (by rw [m2v2Fn_93__sz_c18]; omega)

theorem fn93_op_c19 (k : Nat) (hk : k < 40) : m2v2FnOps_93[760 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c19[k]'(by rw [m2v2Fn_93__sz_c19]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  simp only [m2v2Fn_93__sz_t3_0, show 760 + k - 640 = 120 + k by omega]
  unfold m2v2Fn_93__t2_2; rw [Array.getElem_append_left (by rw [m2v2Fn_93__sz_t1_4]; omega)]
  unfold m2v2Fn_93__t1_4; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t0_8]; omega)]
  simp only [m2v2Fn_93__sz_t0_8, show 120 + k - 80 = 40 + k by omega]
  unfold m2v2Fn_93__t0_9; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_c18]; omega)]
  simp only [m2v2Fn_93__sz_c18, show 40 + k - 40 = k by omega]

theorem fn93_op_c20 (k : Nat) (hk : k < 40) : m2v2FnOps_93[800 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c20[k]'(by rw [m2v2Fn_93__sz_c20]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  simp only [m2v2Fn_93__sz_t3_0, show 800 + k - 640 = 160 + k by omega]
  unfold m2v2Fn_93__t2_2; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t1_4]; omega)]
  simp only [m2v2Fn_93__sz_t1_4, show 160 + k - 160 = k by omega]
  unfold m2v2Fn_93__t0_10; exact Array.getElem_append_left (by rw [m2v2Fn_93__sz_c20]; omega)

theorem fn93_op_c21 (k : Nat) (hk : k < 13) : m2v2FnOps_93[840 + k]'(by rw [m2v2FnOps_93_size]; omega) = m2v2Fn_93__c21[k]'(by rw [m2v2Fn_93__sz_c21]; omega) := by
  unfold m2v2FnOps_93; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t3_0]; omega)]
  simp only [m2v2Fn_93__sz_t3_0, show 840 + k - 640 = 200 + k by omega]
  unfold m2v2Fn_93__t2_2; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_t1_4]; omega)]
  simp only [m2v2Fn_93__sz_t1_4, show 200 + k - 160 = 40 + k by omega]
  unfold m2v2Fn_93__t0_10; rw [Array.getElem_append_right (by rw [m2v2Fn_93__sz_c20]; omega)]
  simp only [m2v2Fn_93__sz_c20, show 40 + k - 40 = k by omega]

def t0IsNonCtrlOp : Opcode → Bool
  | .opIf | .opNotIf | .opElse | .opEndIf | .opBegin | .opUntil => false
  | _ => true

private theorem fn93_c8_nonCtrl : ∀ j : Fin 28,
    t0IsNonCtrlOp (m2v2Fn_93__c8[4 + j.1]'(by rw [m2v2Fn_93__sz_c8]; omega)) = true := by decide

theorem t0_step_inactive_nonCtrl (st : VmState) (hErr : st.error = none)
    (hinact : executionIsActive st.controlStack = false)
    (hip : st.ip < st.ops.size) (hnc : t0IsNonCtrlOp (st.ops[st.ip]'hip) = true) :
    RunsTo 1 st { st with ip := st.ip + 1 } := by
  apply runsTo_step_eq st { st with ip := st.ip + 1 } (st.ops[st.ip]'hip) hErr hip rfl
  cases h : st.ops[st.ip]'hip <;> simp_all [t0IsNonCtrlOp, stepOne, hinact]

/-! ## Section 2: Shared Constants, Algebraic Lemmas & VM Step Combinators -/

def M2V2_W24_INV : Int := 16488041148801377373
def M2V2_COSET_INV : Int := 2635249152773512046
def M2V2_COSET_64 : Int := 11250886851934520606
def M2V2_INV_64 : Int := 18158513693329981441

/-- Tree-0 evaluation inverse point `ybi(q) = (W24_INV^q * 7^{-1}) mod P`. -/
def m2v2T0Ybi (q : Nat) : Int :=
  (((M2V2_W24_INV ^ q) % P) * M2V2_COSET_INV) % P

/-- Tree-0 folded evaluation point `u(q) = ((W24_INV^{(2^23 - q) mod 2^23})^{64} * 7^{64}) mod P`. -/
def m2v2T0U (q : Nat) : Int :=
  ((((M2V2_W24_INV ^ (if q = 0 then 0 else 8388608 - q)) % P) ^ 64) % P * M2V2_COSET_64) % P

/-- Pure specification of sequential SHA-256 leaf hashing for `k` chunks of size `chunkSz`. -/
def m2v2HashChunks (chunkSz : Nat) (buf : ByteArray) : Nat → Nat → ByteArray
  | _, 0 => ByteArray.empty
  | off, k + 1 =>
    Sha256.sha256 (buf.extract (chunkSz * off) (chunkSz * (off + 1))) ++
    m2v2HashChunks chunkSz buf (off + 1) k

/-- Pure specification of the `gamma1`-power weighted sums `(sumW, sumS)` over `mults` (`19 B`). -/
def m2v2T0AGamAccum (mults : ByteArray) (nA : Nat) (gam1 : EF3) (ws fs : List EF3) :
    Nat → Nat → EF3 → EF3 → EF3 → EF3 × EF3
  | _, 0, _, sumW, sumS => (sumW, sumS)
  | off, k + 1, gPow, sumW, sumS =>
    let u := decodeNatLE (mults.extract off (off + 1)).data.toList
    let (sumW', sumS') :=
      if u < nA then
        (EF3.add sumW (EF3.mul (ws.getD u EF3.zero) gPow),
         EF3.add sumS (EF3.mul (fs.getD u EF3.zero) gPow))
      else (sumW, sumS)
    m2v2T0AGamAccum mults nA gam1 ws fs (off + 1) k (EF3.mul gPow gam1) sumW' sumS'

/-- Pure single-accumulator `gamma1`-power sum for shard `[lo, lo + nB)` (`T0-B` & `T1-A`). -/
def m2v2T0BGamAccum (mults : ByteArray) (lo hi : Nat) (gam1 : EF3) (vals : List EF3) :
    Nat → Nat → EF3 → EF3 → EF3
  | _, 0, _, acc => acc
  | off, k + 1, gPow, acc =>
    let u := decodeNatLE (mults.extract off (off + 1)).data.toList
    let acc' :=
      if lo ≤ u ∧ u < hi then
        EF3.add acc (EF3.mul (vals.getD (u - lo) EF3.zero) gPow)
      else acc
    m2v2T0BGamAccum mults lo hi gam1 vals (off + 1) k (EF3.mul gPow gam1) acc'

/-- Extract `k` Merkle leaf entries `(q_i, SHA256(leaf_i))` from `qBlob` and `hashes`. -/
def m2v2ZipMerkleLeaves (qBlob hashes : ByteArray) : Nat → Nat → List (Nat × ByteArray)
  | _, 0 => []
  | off, k + 1 =>
    (readU32LE qBlob (4 * off), hashes.extract (32 * off) (32 * (off + 1))) ::
    m2v2ZipMerkleLeaves qBlob hashes (off + 1) k

/-- **Complete Separate Mathematical Specification of IN 4 (`T0-A`, `ROLE_T0` `idx = 4`):**
    Verifies exact witness framing (`mk0Shard1: 3712 B`, `leavesA: 5808 B`, `out4: 400 B`),
    Input-0 `shared` & Tree-0 query list (`1 ≤ m0 ≤ 19`), non-malleable zero-padding of unused
    leaf slots (`nA = min(m0, 11)`), SHA-256 leaf commitments matching `out4[48..400)`, canonical
    `alphas0`, `zs12`, `gam1`, and all `64` base-field lanes per leaf, 6-level WHIR base-field
    folding `foldT0BaseK6EF3`, quadratic `eq`-power evaluation `m2v2EqPowQuadLoopSpec`, and exact
    `gamma1`-weighted sums matching `out4[24..48)` (`sumWA`) and `out4[0..24)` (`sumSA · 64^{-1}`). -/
def WhirM2V2RoleT0AValid (tx : Tx) (mk0Shard1 leavesA out4 : ByteArray) : Prop :=
  mk0Shard1.size = 3712 ∧ leavesA.size = 5808 ∧ out4.size = 400 ∧
  ∃ (inp0 : TxInput) (m0 : Nat),
    tx.inputs[0]? = some inp0 ∧
    9273 ≤ inp0.unlockingBytecode.size ∧ inp0.unlockingBytecode.size ≤ 10000 ∧
    inp0.unlockingBytecode.extract 8119 8122 = ByteArray.mk #[0x4d, 0x7f, 0x04] ∧
    let shared := inp0.unlockingBytecode.extract 8122 9273
    1 ≤ m0 ∧ m0 ≤ 19 ∧
    decodeNatLE (shared.extract 984 985).data.toList = m0 ∧
    shared.extract (985 + 4 * m0) 1061 = m2v2ZeroBytes (76 - 4 * m0) ∧
    let q0Blob := shared.extract 985 (985 + 4 * m0)
    let mults := shared.extract 1061 1080
    let nA := min m0 11
    let qA := q0Blob.extract 0 (4 * nA)
    leavesA.extract (528 * nA) 5808 = m2v2ZeroBytes (5808 - 528 * nA) ∧
    m2v2HashChunks 528 (leavesA.extract 0 (528 * nA)) 0 nA ++ m2v2ZeroBytes ((11 - nA) * 32) =
      out4.extract 48 400 ∧
    (∀ i < nA, readU32LE qA (4 * i) < 8388608) ∧
    (∀ i < 6, (decodeEF3_24 (shared.extract (144 + 24 * i) (144 + 24 * (i + 1)))).canonical) ∧
    (∀ i < 6, (decodeEF3_24 ((shared.extract 288 576).extract (48 * i) (48 * i + 24))).canonical ∧
              (decodeEF3_24 ((shared.extract 288 576).extract (48 * i + 24) (48 * i + 48))).canonical) ∧
    (decodeEF3_24 (shared.extract 960 984)).canonical ∧
    (∀ i < nA, ∀ j < 64, FpCanon (readU64LE (leavesA.extract (528 * i) (528 * i + 512)) (8 * j))) ∧
    let a0 := decodeEF3_24 (shared.extract 144 168)
    let a1 := decodeEF3_24 (shared.extract 168 192)
    let a2 := decodeEF3_24 (shared.extract 192 216)
    let a3 := decodeEF3_24 (shared.extract 216 240)
    let a4 := decodeEF3_24 (shared.extract 240 264)
    let a5 := decodeEF3_24 (shared.extract 264 288)
    let fs := (List.range nA).map (fun i =>
      foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 (leavesA.extract (528 * i) (528 * i + 512))
        (m2v2T0Ybi (readU32LE qA (4 * i))))
    let entries := quadTableEntries (shared.extract 288 576) 6
    let ws := (List.range nA).map (fun i =>
      m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U (readU32LE qA (4 * i))))
    let gam1 := decodeEF3_24 (shared.extract 960 984)
    let acc := m2v2T0AGamAccum mults nA gam1 ws fs 0 19 (EF3.mul gam1 gam1) EF3.zero EF3.zero
    encodeEF3_24 acc.1 = out4.extract 24 48 ∧
    encodeEF3_24 (EF3.scale acc.2 M2V2_INV_64) = out4.extract 0 24

/-- **Complete Separate Mathematical Specification of IN 5 (`T0-B+MK0`, `ROLE_T0` `idx = 5`):**
    Verifies 5-shard Tree-0 sibling reassembly (`IN5`, `IN4`, `IN1`, `IN6`, `IN2`) with
    non-malleable zero-padding and exact exhaustion, leaf hashing of the remaining `nB = m0 - min(m0, 11)`
    queries merged with IN 4's committed `hashesA`, full height-23 pruned Merkle verification
    (`merkleDfsAux 23`) against `rt0 = shared[0..32)`, and either `sumSBB = zeroBytes 24` (`nB = 0`)
    or exact 6-level WHIR base-field fold + `gamma1`-weighted `sumSB · 64^{-1} = sumSBB` (`nB > 0`). -/
def WhirM2V2RoleT0BValid (tx : Tx) (mk0Shard0 sCount2 leavesB sumSBB : ByteArray) : Prop :=
  mk0Shard0.size = 4640 ∧ sCount2.size = 2 ∧ leavesB.size = 4224 ∧ sumSBB.size = 24 ∧
  ∃ (inp0 inp1 inp2 inp4 inp6 : TxInput) (m0 : Nat),
    tx.inputs[0]? = some inp0 ∧ 9273 ≤ inp0.unlockingBytecode.size ∧ inp0.unlockingBytecode.size ≤ 10000 ∧
    inp0.unlockingBytecode.extract 8119 8122 = ByteArray.mk #[0x4d, 0x7f, 0x04] ∧
    tx.inputs[4]? = some inp4 ∧ 9929 ≤ inp4.unlockingBytecode.size ∧ inp4.unlockingBytecode.size ≤ 10000 ∧
    inp4.unlockingBytecode.extract 0 3 = ByteArray.mk #[0x4d, 0x90, 0x01] ∧
    inp4.unlockingBytecode.extract 6214 6217 = ByteArray.mk #[0x4d, 0x80, 0x0e] ∧
    tx.inputs[1]? = some inp1 ∧ 9671 ≤ inp1.unlockingBytecode.size ∧ inp1.unlockingBytecode.size ≤ 10000 ∧
    inp1.unlockingBytecode.extract 8932 8935 = ByteArray.mk #[0x4d, 0xe0, 0x02] ∧
    tx.inputs[6]? = some inp6 ∧ 9894 ≤ inp6.unlockingBytecode.size ∧ inp6.unlockingBytecode.size ≤ 10000 ∧
    inp6.unlockingBytecode.extract 7875 7878 = ByteArray.mk #[0x4d, 0xe0, 0x07] ∧
    tx.inputs[2]? = some inp2 ∧ 8863 ≤ inp2.unlockingBytecode.size ∧ inp2.unlockingBytecode.size ≤ 10000 ∧
    inp2.unlockingBytecode.extract 8604 8607 = ByteArray.mk #[0x4d, 0x00, 0x01] ∧
    let shared := inp0.unlockingBytecode.extract 8122 9273
    let tot := decodeNatLE sCount2.data.toList * 32
    tot ≤ 11360 ∧
    let t0 := min tot 4640
    let rem1 := tot - t0
    let t1 := min rem1 3712
    let rem2 := rem1 - t1
    let t2 := min rem2 736
    let rem3 := rem2 - t2
    let t3 := min rem3 2016
    let rem4 := rem3 - t3
    let t4 := min rem4 256
    rem4 - t4 = 0 ∧
    let sh0 := mk0Shard0
    let sh1 := inp4.unlockingBytecode.extract 6217 9929
    let sh2 := inp1.unlockingBytecode.extract 8935 9671
    let sh3 := inp6.unlockingBytecode.extract 7878 9894
    let sh4 := inp2.unlockingBytecode.extract 8607 8863
    sh0.extract t0 4640 = m2v2ZeroBytes (4640 - t0) ∧
    sh1.extract t1 3712 = m2v2ZeroBytes (3712 - t1) ∧
    sh2.extract t2 736 = m2v2ZeroBytes (736 - t2) ∧
    sh3.extract t3 2016 = m2v2ZeroBytes (2016 - t3) ∧
    sh4.extract t4 256 = m2v2ZeroBytes (256 - t4) ∧
    1 ≤ m0 ∧ m0 ≤ 19 ∧
    decodeNatLE (shared.extract 984 985).data.toList = m0 ∧
    shared.extract (985 + 4 * m0) 1061 = m2v2ZeroBytes (76 - 4 * m0) ∧
    let q0Blob := shared.extract 985 (985 + 4 * m0)
    let mults := shared.extract 1061 1080
    let nA := min m0 11
    let nB := m0 - nA
    leavesB.extract (528 * nB) 4224 = m2v2ZeroBytes (4224 - 528 * nB) ∧
    let hashesA := (inp4.unlockingBytecode.extract 3 403).extract 48 (48 + 32 * nA)
    let hashesB := m2v2HashChunks 528 (leavesB.extract 0 (528 * nB)) 0 nB
    let allLeaves := m2v2ZipMerkleLeaves q0Blob (hashesA ++ hashesB) 0 m0
    (∀ i < m0, readU32LE q0Blob (4 * i) < 8388608) ∧
    merkleDfsAux 23 allLeaves
      (concatBytes [sh0.extract 0 t0, sh1.extract 0 t1, sh2.extract 0 t2, sh3.extract 0 t3, sh4.extract 0 t4]) [] =
      some (shared.extract 0 32) ∧
    (nB = 0 → sumSBB = m2v2ZeroBytes 24) ∧
    (0 < nB →
      (∀ i < 6, (decodeEF3_24 (shared.extract (144 + 24 * i) (144 + 24 * (i + 1)))).canonical) ∧
      (decodeEF3_24 (shared.extract 960 984)).canonical ∧
      (∀ i < nB, ∀ j < 64, FpCanon (readU64LE (leavesB.extract (528 * i) (528 * i + 512)) (8 * j))) ∧
      let a0 := decodeEF3_24 (shared.extract 144 168)
      let a1 := decodeEF3_24 (shared.extract 168 192)
      let a2 := decodeEF3_24 (shared.extract 192 216)
      let a3 := decodeEF3_24 (shared.extract 216 240)
      let a4 := decodeEF3_24 (shared.extract 240 264)
      let a5 := decodeEF3_24 (shared.extract 264 288)
      let qB := q0Blob.extract (4 * nA) (4 * m0)
      let fs := (List.range nB).map (fun i =>
        foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 (leavesB.extract (528 * i) (528 * i + 512))
          (m2v2T0Ybi (readU32LE qB (4 * i))))
      let gam1 := decodeEF3_24 (shared.extract 960 984)
      let sumS := m2v2T0BGamAccum mults 11 (11 + nB) gam1 fs 0 19 (EF3.mul gam1 gam1) EF3.zero
      encodeEF3_24 (EF3.scale sumS M2V2_INV_64) = sumSBB)

/-! ### VM Step & Constant Encoding Helpers (exported for `RoleT0` & `RoleT1`) -/

theorem t0_ba_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  change (a ++ b).data.size = a.data.size + b.data.size; rw [ba_data_append, Array.size_append]

theorem t0_ba_data_size_append (a b : ByteArray) : (a ++ b).data.size = a.size + b.size :=
  t0_ba_size_append a b

theorem t0_ofNat_add (a b : Nat) : Int.ofNat a + Int.ofNat b = Int.ofNat (a + b) := rfl

theorem t0_ofNat_sub {a b : Nat} (h : b ≤ a) : Int.ofNat a - Int.ofNat b = Int.ofNat (a - b) := by
  simp only [Int.ofNat_eq_natCast]; omega

theorem t0_ofNat_mul (a b : Nat) : Int.ofNat a * Int.ofNat b = Int.ofNat (a * b) := rfl

theorem t0_ofNat_fdiv (a b : Nat) : (Int.ofNat a).fdiv (Int.ofNat b) = Int.ofNat (a / b) := by
  cases a <;> cases b <;> simp [Int.fdiv]

theorem t0_fpCanon_encSize_fits (x : Int) (hx : FpCanon x) :
    FitsNum (Int.ofNat (encodeScriptNum x).data.size) := by
  have hyLt : x.natAbs < 256 ^ 8 := by
    have h1 := fpCanon_toNat_lt hx
    have h2 : PNat < 256 ^ 8 := by decide
    have h3 : x.natAbs = x.toNat := by have := hx.1; omega
    omega
  exact fitsNum_small _ (Nat.lt_of_le_of_lt (encodeScriptNum_size_le x 8 hyLt) (by decide))

def t0MulPow (gam1 : EF3) : Nat → EF3 → EF3
  | 0, g => g
  | k + 1, g => t0MulPow gam1 k (EF3.mul g gam1)

theorem t0_sq_step {ops : Array Opcode} {p cs rest alt ctrl fn tx idx cfg}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (x : Int) (hx : FpCanon x)
    (hp0 : p < ops.size) (hp1 : p + 1 < ops.size)
    (hp2 : p + 2 < ops.size) (hp3 : p + 3 < ops.size)
    (h0 : ops[p]'hp0 = .opDup)
    (h1 : ops[p + 1]'hp1 = .opMul)
    (h2 : ops[p + 2]'hp2 = .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]))
    (h3 : ops[p + 3]'hp3 = .opMod) :
    RunsTo 4
      { ops := ops, ip := p, codeSep := cs, stack := encodeScriptNum x :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := ops, ip := p + 4, codeSep := cs, stack := encodeScriptNum ((x * x) % P) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
  apply rt_dup hact hp0 h0
  apply rt_mul hcfg hact hp1 h1 (m2v2_fitsNum_canon hx) (m2v2_fitsNum_canon hx) (by
    have hP64 : P < (256 : Int) ^ 8 := by unfold P pGoldilocks; decide
    have hx64 : x < (256 : Int) ^ 8 := Int.lt_trans hx.2 hP64
    have hm1 : x * x ≤ x * (256 : Int) ^ 8 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hx64) hx.1
    have hm2 : x * (256 : Int) ^ 8 < (256 : Int) ^ 8 * (256 : Int) ^ 8 := Int.mul_lt_mul_of_pos_right hx64 (by decide)
    have hp : (256 : Int) ^ 8 * (256 : Int) ^ 8 < (256 : Int) ^ 32 := by decide
    exact fitsNum_of_nonneg_lt (Int.mul_nonneg hx.1 hx.1) (Int.lt_trans (Int.lt_of_le_of_lt hm1 hm2) hp) (by decide))
  apply rt_push (.direct 9) _ hcfg hact hp2 h2 (by decide) (by decide)
  rw [m2v2_enc_P]
  have htm : Int.tmod (x * x) P = (x * x) % P := Int.tmod_eq_emod_of_nonneg (Int.mul_nonneg hx.1 hx.1)
  have hsqC : FpCanon ((x * x) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  apply rt_mod hcfg hact hp3 h3
    (by
      have hP64 : P < (256 : Int) ^ 8 := by unfold P pGoldilocks; decide
      have hx64 : x < (256 : Int) ^ 8 := Int.lt_trans hx.2 hP64
      have hm1 : x * x ≤ x * (256 : Int) ^ 8 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hx64) hx.1
      have hm2 : x * (256 : Int) ^ 8 < (256 : Int) ^ 8 * (256 : Int) ^ 8 := Int.mul_lt_mul_of_pos_right hx64 (by decide)
      have hp : (256 : Int) ^ 8 * (256 : Int) ^ 8 < (256 : Int) ^ 32 := by decide
      exact fitsNum_of_nonneg_lt (Int.mul_nonneg hx.1 hx.1) (Int.lt_trans (Int.lt_of_le_of_lt hm1 hm2) hp) (by decide))
    m2v2_fitsNum_P (by decide) (by rw [htm]; exact m2v2_fitsNum_canon hsqC)
  rw [htm]; exact runsTo_refl _

theorem t0_ofNat_1sub (m : Nat) : Int.ofNat (m + 1) - 1 = Int.ofNat m := by
  simp only [Int.ofNat_eq_natCast]; omega

theorem t0_ba_extract_full (a : ByteArray) : a.extract 0 a.size = a := by
  apply ba_ext; rw [ba_data_extract a 0 a.size (Nat.zero_le _)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  exact List.take_of_length_le (Nat.le_refl _)

theorem t0_ba_extract_zero (a : ByteArray) (n : Nat) : a.extract n n = ByteArray.empty := by
  apply ba_ext; rw [ba_data_extract a n n (Nat.le_refl _)]
  apply Array.toList_inj.mp
  simp [Array.toList_extract, List.extract_eq_take_drop]

theorem t0_ba_append_empty (a : ByteArray) : a ++ ByteArray.empty = a := by
  apply ba_ext; rw [ba_data_append]; exact Array.append_empty

theorem t0_ba_empty_append (a : ByteArray) : ByteArray.empty ++ a = a := by
  apply ba_ext; rw [ba_data_append]; exact Array.empty_append

theorem t0_ba_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ba_ext; simp only [ba_data_append, Array.append_assoc]

theorem t0_ba_extract_append_left (a b : ByteArray) : (a ++ b).extract 0 a.size = a := by
  apply ba_ext; rw [ba_data_extract _ 0 a.size (Nat.zero_le _)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append,
             List.drop_zero, Nat.sub_zero]
  have hlen : a.size = a.data.toList.length := rfl
  rw [hlen, List.take_left]

theorem t0_ba_extract_append_right (a b : ByteArray) : (a ++ b).extract a.size (a ++ b).size = b := by
  have hle : a.size ≤ (a ++ b).size := by rw [t0_ba_size_append]; omega
  apply ba_ext; rw [ba_data_extract _ a.size (a ++ b).size hle]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append]
  have hlen : a.size = a.data.toList.length := rfl
  rw [hlen, List.drop_left]
  exact List.take_of_length_le (by
    have hs : (a ++ b).size = a.data.toList.length + b.data.toList.length := t0_ba_size_append a b
    omega)

theorem t0_zeroBytes_zero : m2v2ZeroBytes 0 = ByteArray.empty := rfl

theorem t0_num2bin_zero (n : Nat) (_hn : n ≤ 10000) :
    padScriptNum (encodeScriptNum (Int.ofNat 0)) n = some (m2v2ZeroBytes n) := by
  unfold padScriptNum padScriptNumBytes m2v2ZeroBytes
  cases n with
  | zero => rfl
  | succ m =>
    have h0 : (encodeScriptNum (Int.ofNat 0)).data.toList = [] := rfl
    rw [h0]
    simp only [List.length_nil, gt_iff_lt, Nat.not_lt_zero, ↓reduceIte,
               beq_iff_eq, show (0 : Nat) ≠ m + 1 by omega, splitSign,
               Nat.sub_zero, Nat.add_sub_cancel, List.nil_append, Option.map_some]
    congr 1; apply ba_ext; apply Array.toList_inj.mp
    simp [List.replicate_succ']

theorem t0_rt_begin {ops ip cs sk alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opBegin)
    (hrest : RunsTo c { ops := ops, ip := ip + 1, codeSep := cs, stack := sk, altStack := alt,
                        controlStack := .loop ip false :: ctrl, fnTable := fn, tx := tx,
                        inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops := ops, ip := ip, codeSep := cs, stack := sk, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx,
                     cfg := cfg, error := none } stEnd :=
  runsTo_trans (runsTo_begin _ rfl hact hip hop) hrest

theorem t0_rt_until_cont {ops ip cs top rest alt startIp ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opUntil)
    (htb : toBool top = false)
    (hrest : RunsTo c { ops := ops, ip := startIp + 1, codeSep := cs, stack := rest, altStack := alt,
                        controlStack := .loop startIp false :: ctrl, fnTable := fn, tx := tx,
                        inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops := ops, ip := ip, codeSep := cs, stack := top :: rest, altStack := alt,
                     controlStack := .loop startIp false :: ctrl, fnTable := fn, tx := tx,
                     inputIndex := idx, cfg := cfg, error := none } stEnd :=
  runsTo_trans (runsTo_until_continue _ startIp ctrl top rest rfl hact hip hop rfl rfl htb) hrest

theorem t0_rt_until_exit {ops ip cs top rest alt startIp ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opUntil)
    (htb : toBool top = true)
    (hrest : RunsTo c { ops := ops, ip := ip + 1, codeSep := cs, stack := rest, altStack := alt,
                        controlStack := ctrl, fnTable := fn, tx := tx,
                        inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops := ops, ip := ip, codeSep := cs, stack := top :: rest, altStack := alt,
                     controlStack := .loop startIp false :: ctrl, fnTable := fn, tx := tx,
                     inputIndex := idx, cfg := cfg, error := none } stEnd :=
  runsTo_trans (runsTo_until_exit _ startIp ctrl top rest rfl hact hip hop rfl rfl htb) hrest

theorem t0_rt_if {ops ip cs top rest alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opIf)
    (hrest : RunsTo c { ops := ops, ip := ip + 1, codeSep := cs, stack := rest, altStack := alt,
                        controlStack := .cond (toBool top) :: ctrl, fnTable := fn, tx := tx,
                        inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops := ops, ip := ip, codeSep := cs, stack := top :: rest, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx,
                     cfg := cfg, error := none } stEnd :=
  runsTo_trans (runsTo_step_eq _ _ .opIf rfl hip hop (by simp [stepOne, hact])) hrest

theorem t0_rt_else {ops ip cs sk alt b ctrl fn tx idx cfg c stEnd}
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opElse)
    (hrest : RunsTo c { ops := ops, ip := ip + 1, codeSep := cs, stack := sk, altStack := alt,
                        controlStack := .cond (!b) :: ctrl, fnTable := fn, tx := tx,
                        inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops := ops, ip := ip, codeSep := cs, stack := sk, altStack := alt,
                     controlStack := .cond b :: ctrl, fnTable := fn, tx := tx, inputIndex := idx,
                     cfg := cfg, error := none } stEnd :=
  runsTo_trans (runsTo_else _ b ctrl rfl hip hop rfl) hrest

theorem t0_rt_endif {ops ip cs sk alt b ctrl fn tx idx cfg c stEnd}
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opEndIf)
    (hrest : RunsTo c { ops := ops, ip := ip + 1, codeSep := cs, stack := sk, altStack := alt,
                        controlStack := ctrl, fnTable := fn, tx := tx,
                        inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops := ops, ip := ip, codeSep := cs, stack := sk, altStack := alt,
                     controlStack := .cond b :: ctrl, fnTable := fn, tx := tx, inputIndex := idx,
                     cfg := cfg, error := none } stEnd :=
  runsTo_trans (runsTo_endif _ b ctrl rfl hip hop rfl) hrest

theorem t0_rt_ge {ops ip cs a b r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opGreaterThanOrEqual)
    (ha : FitsNum a) (hb : FitsNum b)
    (hrest : RunsTo c { ops := ops, ip := ip + 1, codeSep := cs,
                        stack := encodeBool (decide (a ≥ b)) :: r, altStack := alt,
                        controlStack := ctrl, fnTable := fn, tx := tx,
                        inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops := ops, ip := ip, codeSep := cs,
                     stack := encodeScriptNum b :: encodeScriptNum a :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx,
                     cfg := cfg, error := none } stEnd := by
  have h1 : RunsTo 1
      { ops := ops, ip := ip, codeSep := cs, stack := encodeScriptNum b :: encodeScriptNum a :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := ops, ip := ip + 1, codeSep := cs, stack := encodeBool (decide (a ≥ b)) :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply runsTo_step_eq _ _ .opGreaterThanOrEqual rfl hip hop
    unfold stepOne stepActive binaryCmpOp
    simp [hact, decodeNum_okCfg_encode hcfg ha, decodeNum_okCfg_encode hcfg hb]
  exact runsTo_trans h1 hrest

theorem t0_rt_boolAnd {ops ip cs a b r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opBoolAnd)
    (ha : FitsNum a) (hb : FitsNum b)
    (hrest : RunsTo c { ops := ops, ip := ip + 1, codeSep := cs,
                        stack := encodeBool (a != 0 && b != 0) :: r, altStack := alt,
                        controlStack := ctrl, fnTable := fn, tx := tx,
                        inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops := ops, ip := ip, codeSep := cs,
                     stack := encodeScriptNum b :: encodeScriptNum a :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx,
                     cfg := cfg, error := none } stEnd := by
  have h1 : RunsTo 1
      { ops := ops, ip := ip, codeSep := cs, stack := encodeScriptNum b :: encodeScriptNum a :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := ops, ip := ip + 1, codeSep := cs, stack := encodeBool (a != 0 && b != 0) :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply runsTo_step_eq _ _ .opBoolAnd rfl hip hop
    unfold stepOne stepActive binaryCmpOp
    simp [hact, decodeNum_okCfg_encode hcfg ha, decodeNum_okCfg_encode hcfg hb]
  exact runsTo_trans h1 hrest

theorem t0_encodeBool_eq (b : Bool) :
    encodeBool b = encodeScriptNum (if b then Int.ofNat 1 else Int.ofNat 0) := by
  cases b with
  | false => rfl
  | true =>
    change ByteArray.mk #[1] = encodeScriptNum 1
    exact (encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_neg1 : ByteArray.mk #[0x81] = encodeScriptNum (-1) := by
  have h1 : encodeNatLE 1 = [1] := by unfold encodeNatLE; simp [encodeNatLE]
  unfold encodeScriptNum encodeScriptNumBytes
  change ByteArray.mk #[0x81] = ByteArray.mk (attachSign true (encodeNatLE 1)).toArray
  rw [h1]; rfl

theorem t0_enc_0 : ByteArray.empty = encodeScriptNum (Int.ofNat 0) := rfl

theorem t0_enc_small1 : encodeScriptNum (Int.ofNat 1) = ByteArray.mk #[0x01] :=
  encodeScriptNum_of_pos_bytes 1 [1] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem t0_enc_small3 : encodeScriptNum (Int.ofNat 3) = ByteArray.mk #[0x03] :=
  encodeScriptNum_of_pos_bytes 3 [3] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem t0_enc_small5 : encodeScriptNum (Int.ofNat 5) = ByteArray.mk #[0x05] :=
  encodeScriptNum_of_pos_bytes 5 [5] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem t0_enc_small6 : encodeScriptNum (Int.ofNat 6) = ByteArray.mk #[0x06] :=
  encodeScriptNum_of_pos_bytes 6 [6] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem t0_enc_small7 : encodeScriptNum (Int.ofNat 7) = ByteArray.mk #[0x07] :=
  encodeScriptNum_of_pos_bytes 7 [7] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem t0_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_32 : ByteArray.mk #[0x20] = encodeScriptNum (Int.ofNat 32) :=
  (encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_48 : ByteArray.mk #[0x30] = encodeScriptNum (Int.ofNat 48) :=
  (encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_256 : ByteArray.mk #[0x00, 0x01] = encodeScriptNum (Int.ofNat 256) :=
  (encodeScriptNum_of_pos_bytes 256 [0x00, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_400 : ByteArray.mk #[0x90, 0x01] = encodeScriptNum (Int.ofNat 400) :=
  (encodeScriptNum_of_pos_bytes 400 [0x90, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_512 : ByteArray.mk #[0x00, 0x02] = encodeScriptNum (Int.ofNat 512) :=
  (encodeScriptNum_of_pos_bytes 512 [0x00, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_528 : ByteArray.mk #[0x10, 0x02] = encodeScriptNum (Int.ofNat 528) :=
  (encodeScriptNum_of_pos_bytes 528 [0x10, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_736 : ByteArray.mk #[0xe0, 0x02] = encodeScriptNum (Int.ofNat 736) :=
  (encodeScriptNum_of_pos_bytes 736 [0xe0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_2016 : ByteArray.mk #[0xe0, 0x07] = encodeScriptNum (Int.ofNat 2016) :=
  (encodeScriptNum_of_pos_bytes 2016 [0xe0, 0x07] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_3712 : ByteArray.mk #[0x80, 0x0e] = encodeScriptNum (Int.ofNat 3712) :=
  (encodeScriptNum_of_pos_bytes 3712 [0x80, 0x0e] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_4224 : ByteArray.mk #[0x80, 0x10] = encodeScriptNum (Int.ofNat 4224) :=
  (encodeScriptNum_of_pos_bytes 4224 [0x80, 0x10] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_4640 : ByteArray.mk #[0x20, 0x12] = encodeScriptNum (Int.ofNat 4640) :=
  (encodeScriptNum_of_pos_bytes 4640 [0x20, 0x12] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_5808 : ByteArray.mk #[0xb0, 0x16] = encodeScriptNum (Int.ofNat 5808) :=
  (encodeScriptNum_of_pos_bytes 5808 [0xb0, 0x16] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_6214 : ByteArray.mk #[0x46, 0x18] = encodeScriptNum (Int.ofNat 6214) :=
  (encodeScriptNum_of_pos_bytes 6214 [0x46, 0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_7875 : ByteArray.mk #[0xc3, 0x1e] = encodeScriptNum (Int.ofNat 7875) :=
  (encodeScriptNum_of_pos_bytes 7875 [0xc3, 0x1e] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_8604 : ByteArray.mk #[0x9c, 0x21] = encodeScriptNum (Int.ofNat 8604) :=
  (encodeScriptNum_of_pos_bytes 8604 [0x9c, 0x21] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_8932 : ByteArray.mk #[0xe4, 0x22] = encodeScriptNum (Int.ofNat 8932) :=
  (encodeScriptNum_of_pos_bytes 8932 [0xe4, 0x22] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_8388608 : ByteArray.mk #[0x00, 0x00, 0x80, 0x00] = encodeScriptNum (Int.ofNat 8388608) :=
  (encodeScriptNum_of_pos_bytes 8388608 [0x00, 0x00, 0x80] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_cosetInv :
    ByteArray.mk #[0x6e, 0xdb, 0xb6, 0x6d, 0x24, 0x49, 0x92, 0x24] = encodeScriptNum M2V2_COSET_INV :=
  (encodeScriptNum_of_pos_bytes 2635249152773512046 [0x6e, 0xdb, 0xb6, 0x6d, 0x24, 0x49, 0x92, 0x24] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_coset64 :
    ByteArray.mk #[0x1e, 0x85, 0xab, 0x69, 0xfb, 0x2d, 0x23, 0x9c, 0x00] = encodeScriptNum M2V2_COSET_64 :=
  (encodeScriptNum_of_pos_bytes 11250886851934520606 [0x1e, 0x85, 0xab, 0x69, 0xfb, 0x2d, 0x23, 0x9c] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_enc_inv64 :
    ByteArray.mk #[0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb, 0x00] = encodeScriptNum M2V2_INV_64 :=
  (encodeScriptNum_of_pos_bytes 18158513693329981441 [0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t0_fitsNum_canon {x : Int} (hx : FpCanon x) : FitsNum x :=
  m2v2_fitsNum_canon hx

theorem t0_fitsNum_mul_canon {a b : Int} (ha : FpCanon a) (hb : FpCanon b) : FitsNum (a * b) := by
  have h0 : 0 ≤ a * b := Int.mul_nonneg ha.1 hb.1
  have hP64 : P < (256 : Int) ^ 8 := by unfold P pGoldilocks; decide
  have ha64 : a < (256 : Int) ^ 8 := Int.lt_trans ha.2 hP64
  have hb64 : b < (256 : Int) ^ 8 := Int.lt_trans hb.2 hP64
  have h1 : a * b ≤ a * (256 : Int) ^ 8 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hb64) ha.1
  have h2 : a * (256 : Int) ^ 8 < (256 : Int) ^ 8 * (256 : Int) ^ 8 :=
    Int.mul_lt_mul_of_pos_right ha64 (by decide)
  have hpow : (256 : Int) ^ 8 * (256 : Int) ^ 8 < (256 : Int) ^ 32 := by decide
  exact fitsNum_of_nonneg_lt h0 (Int.lt_trans (Int.lt_of_le_of_lt h1 h2) hpow) (by decide)

theorem t0_tmod_eq_emod {x : Int} (hx : 0 ≤ x) : Int.tmod x P = x % P :=
  Int.tmod_eq_emod_of_nonneg hx

theorem t0_fpCanon_mod (x : Int) : FpCanon (x % P) :=
  ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩

theorem t0_padNum9_canon {x : Int} (hx : FpCanon x) :
    padScriptNum (encodeScriptNum x) 9 = some (ByteArray.mk (encodeNatFixed 9 x.toNat).toArray) :=
  pad9_of_fpCanon x hx

theorem t0_decodeNum_natFixed9 {x : Int} (hx : FpCanon x) :
    decodeScriptNum (ByteArray.mk (encodeNatFixed 9 x.toNat).toArray) = x := by
  have hlt : x.toNat < 256 ^ 8 := by
    have h1 := fpCanon_toNat_lt hx
    have h2 : PNat < 256 ^ 8 := by decide
    omega
  unfold decodeScriptNum
  simp only [List.toList_toArray]
  rw [decodeScriptNumBytes_encodeNatFixed 8 x.toNat (by omega)]
  exact ofNat_toNat_eq hx.1

/-! ### 6-Table Radix-16 Power Table Correctness (`mkPowTablesSpec 6 base`) -/

private theorem t0_pow_add (a : Int) (p q : Nat) : a ^ (p + q) = a ^ p * a ^ q := by
  induction q with
  | zero => simp
  | succ r ih => rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

private theorem t0_pow_mul (a b : Int) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]
    rw [Int.mul_assoc (a ^ k) (b ^ k), ← Int.mul_assoc (b ^ k) a b,
        Int.mul_comm (b ^ k) a, Int.mul_assoc a (b ^ k) b, ← Int.mul_assoc (a ^ k) a]

private theorem t0_pow_emod (a : Int) (n : Nat) : ((a % P) ^ n) % P = (a ^ n) % P := by
  induction n with
  | zero => simp
  | succ k ih => rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ih, Int.emod_emod, ← Int.mul_emod]

private theorem t0_mkPowIter_props (m : Nat) (base : Int) (stride : Nat) :
    ∀ (start : Nat) (tbl : ByteArray),
      tbl.size = 9 * start →
      (∀ j < start, decodeScriptNum (tbl.extract (9 * j) (9 * j + 9)) = (base ^ (j * stride)) % P) →
      let res := mkPowIter m ((base ^ (start * stride)) % P) ((base ^ stride) % P) tbl
      res.1 = (base ^ ((start + m) * stride)) % P ∧
      res.2.size = 9 * (start + m) ∧
      (∀ j < start + m, decodeScriptNum (res.2.extract (9 * j) (9 * j + 9)) = (base ^ (j * stride)) % P) := by
  induction m with
  | zero =>
    intro start tbl hsz hprev
    exact ⟨by simp [mkPowIter], by simpa [mkPowIter] using hsz, by simpa [mkPowIter] using hprev⟩
  | succ k ih =>
    intro start tbl hsz hprev
    simp only [mkPowIter, mkPowStep]
    have hvalC : FpCanon ((base ^ (start * stride)) % P) := t0_fpCanon_mod _
    have hnext : (((base ^ (start * stride)) % P) * ((base ^ stride) % P)) % P =
        (base ^ ((start + 1) * stride)) % P := by
      rw [← Int.mul_emod, ← t0_pow_add, ← Nat.succ_mul]
    rw [hnext]
    let entry := ByteArray.mk (encodeNatFixed 9 ((base ^ (start * stride)) % P).toNat).toArray
    have hentSz : entry.size = 9 := by
      change (encodeNatFixed 9 _).toArray.size = 9
      rw [List.size_toArray]; exact encodeNatFixed_length 9 _
    have hsz' : (tbl ++ entry).size = 9 * (start + 1) := by
      rw [t0_ba_size_append, hsz, hentSz]; omega
    have hprev' : ∀ j < start + 1,
        decodeScriptNum ((tbl ++ entry).extract (9 * j) (9 * j + 9)) = (base ^ (j * stride)) % P := by
      intro j hj
      by_cases hlt : j < start
      · have hex : (tbl ++ entry).extract (9 * j) (9 * j + 9) = tbl.extract (9 * j) (9 * j + 9) := by
          have h := ba_extract_extract (tbl ++ entry) 0 tbl.size (9 * j) 9 (Nat.zero_le _) (by omega)
          rw [t0_ba_extract_append_left, Nat.zero_add] at h
          exact h.symm
        rw [hex]; exact hprev j hlt
      · have hjEq : j = start := by omega
        rw [hjEq]
        have hex : (tbl ++ entry).extract (9 * start) (9 * start + 9) = entry := by
          have h := t0_ba_extract_append_right tbl entry
          rw [hsz, hsz', show 9 * (start + 1) = 9 * start + 9 by omega] at h
          exact h
        rw [hex]; exact t0_decodeNum_natFixed9 hvalC
    have hrec := ih (start + 1) (tbl ++ entry) hsz' hprev'
    rw [show start + 1 + k = start + (k + 1) by omega] at hrec
    exact hrec

theorem t0_mkPowWindow_isPowTable16 (base : Int) (stride : Nat) :
    let w := mkPowWindow ((base ^ stride) % P)
    w.1 = (base ^ (16 * stride)) % P ∧
    IsPowTable16 w.2 (fun j => (base ^ (j * stride)) % P) := by
  unfold mkPowWindow
  let e0 := ByteArray.mk (encodeNatFixed 9 1).toArray
  have he0Sz : e0.size = 9 := by decide
  have hprev0 : ∀ j < 1, decodeScriptNum (e0.extract (9 * j) (9 * j + 9)) = (base ^ (j * stride)) % P := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [show (base ^ (0 * stride)) % P = 1 by simp; decide]
    decide
  have h := t0_mkPowIter_props 15 base stride 1 e0 he0Sz hprev0
  rw [show (base ^ (1 * stride)) % P = (base ^ stride) % P by simp] at h
  dsimp only at h
  exact ⟨h.1, h.2.1, fun k hk => ⟨t0_fpCanon_mod _, h.2.2 k hk⟩⟩

theorem t0_mkPowTablesSpec_6 (base : Int) (hbase : FpCanon base) :
    ∃ t5 t4 t3 t2 t1 t0 : ByteArray,
      mkPowTablesSpec 6 base = [t5, t4, t3, t2, t1, t0] ∧
      IsPowTable16 t5 (fun k => (base ^ (k * 2 ^ 20)) % P) ∧
      IsPowTable16 t4 (fun k => (base ^ (k * 2 ^ 16)) % P) ∧
      IsPowTable16 t3 (fun k => (base ^ (k * 2 ^ 12)) % P) ∧
      IsPowTable16 t2 (fun k => (base ^ (k * 2 ^ 8)) % P) ∧
      IsPowTable16 t1 (fun k => (base ^ (k * 2 ^ 4)) % P) ∧
      IsPowTable16 t0 (fun k => (base ^ k) % P) := by
  have hb1 : base = (base ^ 1) % P := by
    rw [show base ^ 1 = base by rw [Int.pow_succ, Int.pow_zero, Int.one_mul]]
    exact (Int.emod_eq_of_lt hbase.1 hbase.2).symm
  have hw0 := t0_mkPowWindow_isPowTable16 base 1
  have hw1 := t0_mkPowWindow_isPowTable16 base 16
  have hw2 := t0_mkPowWindow_isPowTable16 base 256
  have hw3 := t0_mkPowWindow_isPowTable16 base 4096
  have hw4 := t0_mkPowWindow_isPowTable16 base 65536
  have hw5 := t0_mkPowWindow_isPowTable16 base 1048576
  dsimp only at hw0 hw1 hw2 hw3 hw4 hw5
  refine ⟨(mkPowWindow ((base ^ 1048576) % P)).2,
          (mkPowWindow ((base ^ 65536) % P)).2,
          (mkPowWindow ((base ^ 4096) % P)).2,
          (mkPowWindow ((base ^ 256) % P)).2,
          (mkPowWindow ((base ^ 16) % P)).2,
          (mkPowWindow ((base ^ 1) % P)).2,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold mkPowTablesSpec
    conv => lhs; rw [hb1]
    simp only [mkPowTablesAux, hw0.1, hw1.1, hw2.1, hw3.1, hw4.1,
               show 16 * 1 = 16 by omega, show 16 * 16 = 256 by omega,
               show 16 * 256 = 4096 by omega, show 16 * 4096 = 65536 by omega,
               show 16 * 65536 = 1048576 by omega]
  · simpa [show (2 : Nat) ^ 20 = 1048576 by omega] using hw5.2
  · simpa [show (2 : Nat) ^ 16 = 65536 by omega] using hw4.2
  · simpa [show (2 : Nat) ^ 12 = 4096 by omega] using hw3.2
  · simpa [show (2 : Nat) ^ 8 = 256 by omega] using hw2.2
  · simpa [show (2 : Nat) ^ 4 = 16 by omega] using hw1.2
  · simpa [Nat.mul_one] using hw0.2

theorem t0_pow6_recombine (base : Int) (e : Nat) (_he : e < 2 ^ 24) :
    let v5 := (base ^ ((e / 2 ^ 20) * 2 ^ 20)) % P
    let v4 := (v5 * ((base ^ (((e / 2 ^ 16) % 16) * 2 ^ 16)) % P)) % P
    let v3 := (v4 * ((base ^ (((e / 2 ^ 12) % 16) * 2 ^ 12)) % P)) % P
    let v2 := (v3 * ((base ^ (((e / 2 ^ 8) % 16) * 2 ^ 8)) % P)) % P
    let v1 := (v2 * ((base ^ (((e / 2 ^ 4) % 16) * 2 ^ 4)) % P)) % P
    (v1 * ((base ^ (e % 16)) % P)) % P = (base ^ e) % P := by
  dsimp only
  have hm : ∀ a b : Nat, ((base ^ a % P) * (base ^ b % P)) % P = (base ^ (a + b)) % P := fun a b => by
    rw [← Int.mul_emod, ← t0_pow_add]
  rw [hm, hm, hm, hm, hm]
  congr 2; omega

theorem t0_sq6_eq_pow64 (x : Int) :
    let s1 := (x * x) % P
    let s2 := (s1 * s1) % P
    let s3 := (s2 * s2) % P
    let s4 := (s3 * s3) % P
    let s5 := (s4 * s4) % P
    (s5 * s5) % P = (x ^ 64) % P := by
  dsimp only
  have hsq : ∀ y : Int, (y * y) % P = (y ^ 2) % P := fun y => by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hpow : ∀ y : Int, ∀ a b : Nat, (((y ^ a) % P) ^ b) % P = (y ^ (a * b)) % P := fun y a b => by
    rw [t0_pow_emod]
    induction b with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Int.pow_succ, Int.mul_emod, ih, ← Int.mul_emod, t0_pow_add]
  rw [hsq, hsq, hsq, hsq, hsq, hsq]
  rw [hpow x 2 2, hpow x (2 * 2) 2, hpow x (2 * 2 * 2) 2, hpow x (2 * 2 * 2 * 2) 2, hpow x (2 * 2 * 2 * 2 * 2) 2]

theorem t0_ybi_pos (q : Nat) : 0 < m2v2T0Ybi q := by
  unfold m2v2T0Ybi
  have hge : 0 ≤ (((M2V2_W24_INV ^ q) % P) * M2V2_COSET_INV) % P := Int.emod_nonneg _ pGoldilocks_ne_zero
  have hne : (((M2V2_W24_INV ^ q) % P) * M2V2_COSET_INV) % P ≠ 0 := by
    intro hz
    have hinvW : (M2V2_W24_INV * 16116352524544190054) % P = 1 := by decide
    have hinvC : (M2V2_COSET_INV * 7) % P = 1 := by decide
    have h1 : (((((M2V2_W24_INV ^ q) % P) * M2V2_COSET_INV) % P) * ((16116352524544190054 ^ q) * 7)) % P = 0 := by
      rw [hz]; simp
    have h2 : (((((M2V2_W24_INV ^ q) % P) * M2V2_COSET_INV) % P) * ((16116352524544190054 ^ q) * 7)) % P = 1 := by
      have hre : (M2V2_W24_INV ^ q * M2V2_COSET_INV) * (16116352524544190054 ^ q * 7) =
          (M2V2_W24_INV * 16116352524544190054) ^ q * (M2V2_COSET_INV * 7) := by
        rw [t0_pow_mul, Int.mul_assoc (M2V2_W24_INV ^ q) M2V2_COSET_INV,
            ← Int.mul_assoc M2V2_COSET_INV (16116352524544190054 ^ q) 7,
            Int.mul_comm M2V2_COSET_INV (16116352524544190054 ^ q),
            Int.mul_assoc (16116352524544190054 ^ q) M2V2_COSET_INV 7,
            ← Int.mul_assoc (M2V2_W24_INV ^ q) (16116352524544190054 ^ q)]
      have hone : ∀ n : Nat, (1 : Int) ^ n = 1 := fun n => by
        induction n with | zero => rfl | succ k ih => rw [Int.pow_succ, ih]; rfl
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have hstep : (((M2V2_W24_INV ^ q % P * M2V2_COSET_INV) * (16116352524544190054 ^ q * 7)) % P) =
          (((M2V2_W24_INV ^ q * M2V2_COSET_INV) * (16116352524544190054 ^ q * 7)) % P) := by
        simp only [Int.mul_emod, Int.emod_emod]
      rw [hstep, hre, Int.mul_emod, ← t0_pow_emod, hinvW, hone, hinvC]; decide
    omega
  omega

theorem t0_pos_size_ne_zero (x : Int) (hx : 0 < x) : (encodeScriptNum x).data.size ≠ 0 := by
  intro h0
  have htb : toBool (encodeScriptNum x) = true := (toBool_encode_iff x).mpr (by omega)
  have hempty : (encodeScriptNum x).data.toList = [] := by
    cases h : (encodeScriptNum x).data.toList with
    | nil => rfl
    | cons _ _ =>
      have : (encodeScriptNum x).data.size = (encodeScriptNum x).data.toList.length := rfl
      rw [h] at this; simp at this; exact absurd (h0.symm.trans this) (Nat.zero_ne_add_one _)
  unfold toBool at htb; rw [hempty] at htb; simp [toBoolBytes] at htb

theorem t0_pack17_nonneg (e : EF3) (he : e.canonical) : 0 ≤ pack17 e := by
  unfold pack17
  have h1 : 0 ≤ e.c1 * (256 : Int) ^ 17 := Int.mul_nonneg he.2.1.1 (by decide)
  have h2 : 0 ≤ e.c2 * B272 := Int.mul_nonneg he.2.2.1 (by unfold B272; decide)
  exact Int.add_nonneg (Int.add_nonneg he.1.1 h1) h2

theorem t0_pack17_fits (e : EF3) (he : e.canonical) : FitsNum (pack17 e) :=
  packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound e he)

theorem t0_pb_mono {M1 M2 : Nat} {w : Int} (h : PackedBound M1 w) (hle : M1 ≤ M2) :
    PackedBound M2 w :=
  packedBound_mono hle h

theorem t0_add_mulUnredPk_spec (s x g : EF3) (hs : s.canonical) (hx : x.canonical) (hg : g.canonical) :
    PackedBound (128 * 256 ^ 16) (pack17 s + m2v2MulUnredPk (pack17 x) (pack17 g)) ∧
    unpack17 (pack17 s + m2v2MulUnredPk (pack17 x) (pack17 g)) = EF3.add s (EF3.mul x g) := by
  have hpS := pack17_packedBound s hs
  have hpX := pack17_packedBound x hx
  have hpG := pack17_packedBound g hg
  have hpM : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 x) (pack17 g)) :=
    m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using hpX) (by simpa only [Nat.one_mul] using hpG)
  have hpAdd : PackedBound (PNat + 15 * (1 * 1) * PNat ^ 2) (pack17 s + m2v2MulUnredPk (pack17 x) (pack17 g)) :=
    sc_packedBound_add hpS hpM
  refine ⟨packedBound_mono (by unfold PNat; decide) hpAdd, ?_⟩
  rw [sc_unpack17_add hpS hpM (by unfold PNat; decide),
      unpack17_pack17 s hs,
      m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using hpX) (by simpa only [Nat.one_mul] using hpG),
      unpack17_pack17 x hx, unpack17_pack17 g hg]

theorem t0_scale_inv64_spec (e : EF3) (he : e.canonical) :
    FitsNum (pack17 e * M2V2_INV_64) ∧
    PackedBound (128 * 256 ^ 16) (pack17 e * M2V2_INV_64) ∧
    unpack17 (pack17 e * M2V2_INV_64) = EF3.scale e M2V2_INV_64 := by
  rcases pack17_packedBound e he with ⟨l0, l1, l2, h0, h1, h2, hw⟩
  let invN : Nat := 18158513693329981441
  have hinvEq : M2V2_INV_64 = Int.ofNat invN := rfl
  have hinvLt : invN < PNat := by decide
  have hmulEq : pack17 e * M2V2_INV_64 =
      Int.ofNat ((l0 * invN) + 256 ^ 17 * ((l1 * invN) + 256 ^ 17 * (l2 * invN))) := by
    rw [hw, hinvEq]
    have hnat : (l0 + 256 ^ 17 * (l1 + 256 ^ 17 * l2)) * invN =
        (l0 * invN) + 256 ^ 17 * ((l1 * invN) + 256 ^ 17 * (l2 * invN)) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc]
    change ((l0 + 256 ^ 17 * (l1 + 256 ^ 17 * l2) : Nat) : Int) * ((invN : Nat) : Int) = _
    rw [← Int.natCast_mul, hnat]; rfl
  have hlt : ∀ l, l < PNat → l * invN < 128 * 256 ^ 16 := fun l hl => by
    have h1 : l * invN < PNat * PNat := Nat.mul_lt_mul'' hl hinvLt
    have h2 : PNat * PNat ≤ 128 * 256 ^ 16 := by decide
    exact Nat.lt_of_lt_of_le h1 h2
  have hpb : PackedBound (128 * 256 ^ 16) (pack17 e * M2V2_INV_64) :=
    ⟨l0 * invN, l1 * invN, l2 * invN, hlt l0 h0, hlt l1 h1, hlt l2 h2, hmulEq⟩
  have hfits : FitsNum (pack17 e * M2V2_INV_64) := packedBound_fitsNum (Nat.le_refl _) hpb
  have hu : unpack17 (pack17 e * M2V2_INV_64) = EF3.scale e M2V2_INV_64 := by
    have hP17 : PNat < 256 ^ 17 := by decide
    have hlt17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
    have huE := unpack17_pack17 e he
    have huE' : unpack17 (pack17 e) = ⟨Int.ofNat l0 % P, Int.ofNat l1 % P, Int.ofNat l2 % P⟩ := by
      rw [hw]; exact unpack17_of_packed (by omega) (by omega) (by omega)
    have hl0' : l0 * invN < 256 ^ 17 := Nat.lt_trans (hlt l0 h0) hlt17
    have hl1' : l1 * invN < 256 ^ 17 := Nat.lt_trans (hlt l1 h1) hlt17
    have hl2' : l2 * invN < 256 ^ 17 := Nat.lt_trans (hlt l2 h2) hlt17
    rw [hmulEq, unpack17_of_packed hl0' hl1' hl2']
    rw [huE.symm.trans huE']
    unfold EF3.scale fMul
    have hmulCast : ∀ a : Nat, Int.ofNat (a * invN) = Int.ofNat a * Int.ofNat invN := fun _ => rfl
    simp only [EF3.mk.injEq, hinvEq, hmulCast, Int.mul_emod, Int.emod_emod]
  exact ⟨hfits, hpb, hu⟩

theorem t0_ef3_zero_canon : EF3.zero.canonical := by
  unfold EF3.zero EF3.canonical FpCanon P pGoldilocks; decide

theorem t0_ef3_add_canon (a b : EF3) : (EF3.add a b).canonical := by
  unfold EF3.add fAdd; exact ⟨t0_fpCanon_mod _, t0_fpCanon_mod _, t0_fpCanon_mod _⟩

theorem t0_ef3_mul_canon (a b : EF3) : (EF3.mul a b).canonical := by
  unfold EF3.mul; exact ⟨t0_fpCanon_mod _, t0_fpCanon_mod _, t0_fpCanon_mod _⟩

theorem t0_ef3_scale_canon (a : EF3) (s : Int) : (EF3.scale a s).canonical := by
  unfold EF3.scale fMul; exact ⟨t0_fpCanon_mod _, t0_fpCanon_mod _, t0_fpCanon_mod _⟩

theorem t0_gam1_accum_canon (mults : ByteArray) (nA : Nat) (gam1 : EF3) (ws fs : List EF3)
    (off k : Nat) (gPow sumW sumS : EF3) (hW : sumW.canonical) (hS : sumS.canonical) :
    (m2v2T0AGamAccum mults nA gam1 ws fs off k gPow sumW sumS).1.canonical ∧
    (m2v2T0AGamAccum mults nA gam1 ws fs off k gPow sumW sumS).2.canonical := by
  induction k generalizing off gPow sumW sumS with
  | zero => exact ⟨hW, hS⟩
  | succ m ih =>
    dsimp only [m2v2T0AGamAccum]
    split
    · exact ih _ _ _ _ (t0_ef3_add_canon _ _) (t0_ef3_add_canon _ _)
    · exact ih _ _ _ _ hW hS

theorem t0_gam1_accumB_canon (mults : ByteArray) (lo hi : Nat) (gam1 : EF3) (vals : List EF3)
    (off k : Nat) (gPow acc : EF3) (hA : acc.canonical) :
    (m2v2T0BGamAccum mults lo hi gam1 vals off k gPow acc).canonical := by
  induction k generalizing off gPow acc with
  | zero => exact hA
  | succ m ih =>
    dsimp only [m2v2T0BGamAccum]
    split
    · exact ih _ _ _ (t0_ef3_add_canon _ _)
    · exact ih _ _ _ hA

/-! ## Section 3: IN 4 (`idx = 4`, `T0-A`) Reusable Loops & Phases 1–4 (`ip = 4..414`) -/

/-- Phase 1 of IN 4 (`ip = 4..92`): size checks, `READ_HEAD_SHARED`, `PARSE_T0_QLIST`,
    `nA = min(m0, 11)`, `CHECK_ZEROPAD`, SHA-256 leaf hashing (`528 B` chunks), zero-pad to `352 B`,
    and verification against `out4[48..400)`. -/
theorem fn93_t0a_phase1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (inp0 : TxInput) (m0 : Nat) (mk0Shard1 leavesA out4 : ByteArray) (alt : List ByteArray)
    (hSh1Sz : mk0Shard1.size = 3712) (hLvSz : leavesA.size = 5808) (hOutSz : out4.size = 400)
    (hIn0 : tx.inputs[0]? = some inp0)
    (hIn0Sz : 9273 ≤ inp0.unlockingBytecode.size ∧ inp0.unlockingBytecode.size ≤ 10000)
    (hIn0Pref : inp0.unlockingBytecode.extract 8119 8122 = ByteArray.mk #[0x4d, 0x7f, 0x04])
    (hm0Lo : 1 ≤ m0) (hm0Hi : m0 ≤ 19)
    (hm0Dec : decodeNatLE ((inp0.unlockingBytecode.extract 8122 9273).extract 984 985).data.toList = m0)
    (hm0Pad : (inp0.unlockingBytecode.extract 8122 9273).extract (985 + 4 * m0) 1061 = m2v2ZeroBytes (76 - 4 * m0))
    (hLvPad : leavesA.extract (528 * min m0 11) 5808 = m2v2ZeroBytes (5808 - 528 * min m0 11))
    (hHashEq : m2v2HashChunks 528 (leavesA.extract 0 (528 * min m0 11)) 0 (min m0 11) ++
               m2v2ZeroBytes ((11 - min m0 11) * 32) = out4.extract 48 400) :
    let shared := inp0.unlockingBytecode.extract 8122 9273
    let q0Blob := shared.extract 985 (985 + 4 * m0)
    let mults := shared.extract 1061 1080
    let nA := min m0 11
    ∃ c, RunsTo c
      { ops := m2v2FnOps_93, ip := 4, codeSep := cs,
        stack := [mk0Shard1, leavesA, out4],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 92, codeSep := cs,
        stack := [leavesA.extract 0 (528 * nA), q0Blob.extract 0 (4 * nA),
                  encodeScriptNum (Int.ofNat nA), mults, shared, out4],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let shared := inp0.unlockingBytecode.extract 8122 9273
  let q0Blob := shared.extract 985 (985 + 4 * m0)
  let mults := shared.extract 1061 1080
  let nA := min m0 11
  let leavesAct := leavesA.extract 0 (528 * nA)
  let qA := q0Blob.extract 0 (4 * nA)
  have hSharedSz : shared.size = 1151 := by
    rw [ba_size_extract _ 8122 9273 (by omega)]; omega
  have hQ0Sz : q0Blob.size = 4 * m0 := by
    rw [ba_size_extract _ 985 (985 + 4 * m0) (by omega), hSharedSz]; omega
  have hLvActSz : leavesAct.size = 528 * nA := by
    rw [ba_size_extract _ 0 (528 * nA) (Nat.zero_le _), hLvSz]; omega
  have hlkB9 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_37
  have hlkBC := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_40
  have hlkB2 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_30
  -- Part A (4..52): framing, READ_HEAD_SHARED, PARSE_T0_QLIST, nA, CHECK_ZEROPAD, enter BEGIN
  have hPre : ∃ c, RunsTo c
      { ops := m2v2FnOps_93, ip := 4, codeSep := cs,
        stack := [mk0Shard1, leavesA, out4],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 53, codeSep := cs,
        stack := [leavesAct, ByteArray.empty, leavesAct, qA, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
        altStack := alt, controlStack := .loop 52 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply Exists.intro
    apply rt_depth hact (ip93 4 (by decide)) (by rw [fn93_op_c0 4 (by decide)]; rfl)
    apply rt_smallInt 3 hact (ip93 5 (by decide)) (by rw [fn93_op_c0 5 (by decide)]; rfl)
    apply rt_numEqVerify hcfg hact (ip93 6 (by decide)) (by rw [fn93_op_c0 6 (by decide)]; rfl)
      (fitsNum_small 3 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_size hact (ip93 7 (by decide)) (by rw [fn93_op_c0 7 (by decide)]; rfl)
    rw [show mk0Shard1.data.size = 3712 from hSh1Sz]
    apply rt_push (.direct 2) _ hcfg hact (ip93 8 (by decide)) (by rw [fn93_op_c0 8 (by decide)]; rfl) (by decide) (by decide)
    rw [t0_enc_3712]
    apply rt_numEqVerify hcfg hact (ip93 9 (by decide)) (by rw [fn93_op_c0 9 (by decide)]; rfl)
      (fitsNum_small 3712 (by decide)) (fitsNum_small 3712 (by decide)) rfl
    apply rt_drop hact (ip93 10 (by decide)) (by rw [fn93_op_c0 10 (by decide)]; rfl)
    apply rt_dup hact (ip93 11 (by decide)) (by rw [fn93_op_c0 11 (by decide)]; rfl)
    apply rt_size hact (ip93 12 (by decide)) (by rw [fn93_op_c0 12 (by decide)]; rfl)
    rw [show leavesA.data.size = 5808 from hLvSz]
    apply rt_nip hact (ip93 13 (by decide)) (by rw [fn93_op_c0 13 (by decide)]; rfl)
    apply rt_push (.direct 2) _ hcfg hact (ip93 14 (by decide)) (by rw [fn93_op_c0 14 (by decide)]; rfl) (by decide) (by decide)
    rw [t0_enc_5808]
    apply rt_numEqVerify hcfg hact (ip93 15 (by decide)) (by rw [fn93_op_c0 15 (by decide)]; rfl)
      (fitsNum_small 5808 (by decide)) (fitsNum_small 5808 (by decide)) rfl
    apply rt_over hact (ip93 16 (by decide)) (by rw [fn93_op_c0 16 (by decide)]; rfl)
    apply rt_size hact (ip93 17 (by decide)) (by rw [fn93_op_c0 17 (by decide)]; rfl)
    rw [show out4.data.size = 400 from hOutSz]
    apply rt_nip hact (ip93 18 (by decide)) (by rw [fn93_op_c0 18 (by decide)]; rfl)
    apply rt_push (.direct 2) _ hcfg hact (ip93 19 (by decide)) (by rw [fn93_op_c0 19 (by decide)]; rfl) (by decide) (by decide)
    rw [t0_enc_400]
    apply rt_numEqVerify hcfg hact (ip93 20 (by decide)) (by rw [fn93_op_c0 20 (by decide)]; rfl)
      (fitsNum_small 400 (by decide)) (fitsNum_small 400 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (ip93 21 (by decide)) (by rw [fn93_op_c0 21 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn37_READ_HEAD_SHARED hact (ip93 22 (by decide)) (by rw [fn93_op_c0 22 (by decide)]; rfl) hlkB9 decode_m2v2FnBody_37
      ⟨hcfg, rfl, rfl, rfl, inp0, _, hIn0, hIn0Sz.1, hIn0Sz.2, hIn0Pref, rfl, rfl⟩
    apply rt_dup hact (ip93 23 (by decide)) (by rw [fn93_op_c0 23 (by decide)]; rfl)
    apply rt_push (.direct 1) _ hcfg hact (ip93 24 (by decide)) (by rw [fn93_op_c0 24 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn40_PARSE_T0_QLIST hact (ip93 25 (by decide)) (by rw [fn93_op_c0 25 (by decide)]; rfl) hlkBC decode_m2v2FnBody_40
      ⟨hcfg, htbl, rfl, rfl, shared, m0, _, by omega, hm0Lo, hm0Hi, hm0Dec, hm0Pad, rfl, rfl, rfl⟩
    apply rt_fromAlt hact (ip93 26 (by decide)) (by rw [fn93_op_c0 26 (by decide)]; rfl)
    apply rt_swap hact (ip93 27 (by decide)) (by rw [fn93_op_c0 27 (by decide)]; rfl)
    apply rt_dup hact (ip93 28 (by decide)) (by rw [fn93_op_c0 28 (by decide)]; rfl)
    apply rt_size hact (ip93 29 (by decide)) (by rw [fn93_op_c0 29 (by decide)]; rfl)
    rw [show q0Blob.data.size = 4 * m0 from hQ0Sz]
    apply rt_nip hact (ip93 30 (by decide)) (by rw [fn93_op_c0 30 (by decide)]; rfl)
    apply rt_smallInt 2 hact (ip93 31 (by decide)) (by rw [fn93_op_c0 31 (by decide)]; rfl)
    apply rt_rshift hcfg hact (ip93 32 (by decide)) (by rw [fn93_op_c0 32 (by decide)]; rfl)
      (fitsNum_small (4 * m0) (by omega)) (fitsNum_small 2 (by decide)) (Int.natCast_nonneg _)
      (by rw [t0_ofNat_fdiv, show 4 * m0 / 2 ^ 2 = m0 by omega]; exact fitsNum_small m0 (by omega))
    rw [t0_ofNat_fdiv, show 4 * m0 / 2 ^ 2 = m0 by omega]
    apply rt_smallInt 11 hact (ip93 33 (by decide)) (by rw [fn93_op_c0 33 (by decide)]; rfl)
    apply rt_min hcfg hact (ip93 34 (by decide)) (by rw [fn93_op_c0 34 (by decide)]; rfl)
      (fitsNum_small m0 (by omega)) (fitsNum_small 11 (by decide))
    rw [show (if Int.ofNat m0 < Int.ofNat 11 then Int.ofNat m0 else Int.ofNat 11) = Int.ofNat nA by simp only [nA, Int.ofNat_eq_natCast]; split <;> omega]
    apply rt_dup hact (ip93 35 (by decide)) (by rw [fn93_op_c0 35 (by decide)]; rfl)
    apply rt_smallInt 2 hact (ip93 36 (by decide)) (by rw [fn93_op_c0 36 (by decide)]; rfl)
    apply rt_lshift hcfg hact (ip93 37 (by decide)) (by rw [fn93_op_c0 37 (by decide)]; rfl)
      (fitsNum_small nA (by omega)) (fitsNum_small 2 (by decide)) (by decide)
      (by rw [t0_ofNat_mul, show nA * 2 ^ 2 = 4 * nA by omega]; exact fitsNum_small (4 * nA) (by omega))
    rw [t0_ofNat_mul, show nA * 2 ^ 2 = 4 * nA by omega]
    apply rt_rot hact (ip93 38 (by decide)) (by rw [fn93_op_c0 38 (by decide)]; rfl)
    apply rt_swap hact (ip93 39 (by decide)) (by rw [fn93_op_c0 39 (by decide)]; rfl)
    apply rt_split hcfg hact (ip93 40 (by decide)) (by rw [fn93_op_c1 0 (by decide)]; rfl)
      (fitsNum_small (4 * nA) (by omega)) (by change 4 * nA ≤ q0Blob.size; omega)
    apply rt_drop hact (ip93 41 (by decide)) (by rw [fn93_op_c1 1 (by decide)]; rfl)
    apply rt_over hact (ip93 42 (by decide)) (by rw [fn93_op_c1 2 (by decide)]; rfl)
    apply rt_push (.direct 2) _ hcfg hact (ip93 43 (by decide)) (by rw [fn93_op_c1 3 (by decide)]; rfl) (by decide) (by decide)
    rw [t0_enc_528]
    apply rt_mul hcfg hact (ip93 44 (by decide)) (by rw [fn93_op_c1 4 (by decide)]; rfl)
      (fitsNum_small nA (by omega)) (fitsNum_small 528 (by decide))
      (by rw [t0_ofNat_mul, show nA * 528 = 528 * nA by omega]; exact fitsNum_small (528 * nA) (by omega))
    rw [t0_ofNat_mul, show nA * 528 = 528 * nA by omega]
    apply rt_smallInt 5 hact (ip93 45 (by decide)) (by rw [fn93_op_c1 5 (by decide)]; rfl)
    apply rt_roll hcfg hact (ip93 46 (by decide)) (by rw [fn93_op_c1 6 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
    apply rt_swap hact (ip93 47 (by decide)) (by rw [fn93_op_c1 7 (by decide)]; rfl)
    apply rt_push (.direct 1) _ hcfg hact (ip93 48 (by decide)) (by rw [fn93_op_c1 8 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn30_CHECK_ZEROPAD_fnSpec hact (ip93 49 (by decide)) (by rw [fn93_op_c1 9 (by decide)]; rfl) hlkB2 decode_m2v2FnBody_30
      ⟨hcfg, rfl, rfl, rfl, leavesA, 528 * nA, _, by omega, by omega, by rw [hLvSz]; exact hLvPad, rfl, rfl⟩
    apply rt_push .op0 ByteArray.empty hcfg hact (ip93 50 (by decide)) (by rw [fn93_op_c1 10 (by decide)]; rfl) (by decide) (by decide)
    apply rt_over hact (ip93 51 (by decide)) (by rw [fn93_op_c1 11 (by decide)]; rfl)
    apply t0_rt_begin hact (ip93 52 (by decide)) (by rw [fn93_op_c1 12 (by decide)]; rfl)
    exact runsTo_refl _
  -- Part B (53..70): SHA-256 leaf hashing loop over `k` chunks of 528 B
  have hactL : executionIsActive (.loop 52 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hHashLoop : ∀ (k off : Nat) (acc : ByteArray),
      off + k = nA → acc.size ≤ 32 * off →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 53, codeSep := cs,
          stack := [leavesAct.extract (528 * off) (528 * nA), acc, leavesAct, qA, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
          altStack := alt, controlStack := .loop 52 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 70, codeSep := cs,
          stack := [ByteArray.empty, acc ++ m2v2HashChunks 528 leavesAct off k, leavesAct, qA, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero =>
      intro off acc hoff hAccSz
      have hoffEq : off = nA := by omega
      subst hoffEq
      rw [t0_ba_extract_zero]
      simp only [m2v2HashChunks, t0_ba_append_empty]
      apply Exists.intro
      apply rt_dup hactL (ip93 53 (by decide)) (by rw [fn93_op_c1 13 (by decide)]; rfl)
      apply rt_size hactL (ip93 54 (by decide)) (by rw [fn93_op_c1 14 (by decide)]; rfl)
      apply rt_nip hactL (ip93 55 (by decide)) (by rw [fn93_op_c1 15 (by decide)]; rfl)
      apply t0_rt_if hactL (ip93 56 (by decide)) (by rw [fn93_op_c1 16 (by decide)]; rfl)
      rw [show toBool (encodeScriptNum (Int.ofNat ByteArray.empty.data.size)) = false by decide]
      -- Skip 57..65 (9 inactive ops)
      have hSkip : RunsTo 9
          { ops := m2v2FnOps_93, ip := 57, codeSep := cs,
            stack := [ByteArray.empty, acc, leavesAct, qA, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
            altStack := alt, controlStack := .cond false :: .loop 52 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 66, codeSep := cs,
            stack := [ByteArray.empty, acc, leavesAct, qA, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
            altStack := alt, controlStack := .cond false :: .loop 52 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        have hinact : executionIsActive (.cond false :: .loop 52 false :: ctrl) = false := rfl
        have hstep : ∀ i (hi : i < 40) (ho : t0IsNonCtrlOp (m2v2Fn_93__c1[i]'(by rw [m2v2Fn_93__sz_c1]; exact hi)) = true),
            RunsTo 1 { ops := m2v2FnOps_93, ip := 40 + i, codeSep := cs,
                       stack := [ByteArray.empty, acc, leavesAct, qA, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
                       altStack := alt, controlStack := .cond false :: .loop 52 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
                     { ops := m2v2FnOps_93, ip := 40 + i + 1, codeSep := cs,
                       stack := [ByteArray.empty, acc, leavesAct, qA, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
                       altStack := alt, controlStack := .cond false :: .loop 52 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
          intro i hi ho
          exact t0_step_inactive_nonCtrl _ rfl hinact (ip93 (40 + i) (by omega)) (by rw [fn93_op_c1 i hi]; exact ho)
        exact runsTo_trans (hstep 17 (by decide) (by decide))
          (runsTo_trans (hstep 18 (by decide) (by decide))
          (runsTo_trans (hstep 19 (by decide) (by decide))
          (runsTo_trans (hstep 20 (by decide) (by decide))
          (runsTo_trans (hstep 21 (by decide) (by decide))
          (runsTo_trans (hstep 22 (by decide) (by decide))
          (runsTo_trans (hstep 23 (by decide) (by decide))
          (runsTo_trans (hstep 24 (by decide) (by decide))
                        (hstep 25 (by decide) (by decide)))))))))
      apply runsTo_trans hSkip
      apply t0_rt_else (ip93 66 (by decide)) (by rw [fn93_op_c1 26 (by decide)]; rfl)
      have hactT : executionIsActive (.cond (!false) :: .loop 52 false :: ctrl) = true := by simp [executionIsActive, hact]
      apply rt_smallInt 1 hactT (ip93 67 (by decide)) (by rw [fn93_op_c1 27 (by decide)]; rfl)
      apply t0_rt_endif (ip93 68 (by decide)) (by rw [fn93_op_c1 28 (by decide)]; rfl)
      apply t0_rt_until_exit hact (ip93 69 (by decide)) (by rw [fn93_op_c1 29 (by decide)]; rfl) toBool_one_true
      exact runsTo_refl _
    | succ k' ih =>
      intro off acc hoff hAccSz
      let rem := leavesAct.extract (528 * off) (528 * nA)
      have hRemSz : rem.size = 528 * (k' + 1) := by
        rw [ba_size_extract _ (528 * off) (528 * nA) (by omega), hLvActSz]; omega
      have hChunk : rem.extract 0 528 = leavesAct.extract (528 * off) (528 * (off + 1)) := by
        have h := ba_extract_extract leavesAct (528 * off) (528 * nA) 0 528 (by omega) (by omega)
        rw [Nat.zero_add, Nat.add_zero, show 528 * off + 528 = 528 * (off + 1) by omega] at h
        exact h
      have hTail : rem.extract 528 rem.size = leavesAct.extract (528 * (off + 1)) (528 * nA) := by
        rw [hRemSz]
        have h := ba_extract_extract leavesAct (528 * off) (528 * nA) 528 (528 * k') (by omega) (by omega)
        rw [show 528 + 528 * k' = 528 * (k' + 1) by omega,
            show 528 * off + 528 = 528 * (off + 1) by omega,
            show 528 * (off + 1) + 528 * k' = 528 * nA by omega] at h
        exact h
      have hOne : ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 53, codeSep := cs,
            stack := [rem, acc, leavesAct, qA, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
            altStack := alt, controlStack := .loop 52 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 53, codeSep := cs,
            stack := [leavesAct.extract (528 * (off + 1)) (528 * nA),
                      acc ++ Sha256.sha256 (leavesAct.extract (528 * off) (528 * (off + 1))),
                      leavesAct, qA, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
            altStack := alt, controlStack := .loop 52 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply Exists.intro
        apply rt_dup hactL (ip93 53 (by decide)) (by rw [fn93_op_c1 13 (by decide)]; rfl)
        apply rt_size hactL (ip93 54 (by decide)) (by rw [fn93_op_c1 14 (by decide)]; rfl)
        rw [show rem.data.size = 528 * (k' + 1) from hRemSz]
        apply rt_nip hactL (ip93 55 (by decide)) (by rw [fn93_op_c1 15 (by decide)]; rfl)
        apply t0_rt_if hactL (ip93 56 (by decide)) (by rw [fn93_op_c1 16 (by decide)]; rfl)
        rw [show toBool (encodeScriptNum (Int.ofNat (528 * (k' + 1)))) = true from (toBool_encode_iff _).mpr (by simp; omega)]
        have hactT : executionIsActive (.cond true :: .loop 52 false :: ctrl) = true := by simp [executionIsActive, hact]
        apply rt_push (.direct 2) _ hcfg hactT (ip93 57 (by decide)) (by rw [fn93_op_c1 17 (by decide)]; rfl) (by decide) (by decide)
        rw [t0_enc_528]
        apply rt_split hcfg hactT (ip93 58 (by decide)) (by rw [fn93_op_c1 18 (by decide)]; rfl)
          (fitsNum_small 528 (by decide)) (by omega)
        rw [hChunk, hTail]
        apply rt_swap hactT (ip93 59 (by decide)) (by rw [fn93_op_c1 19 (by decide)]; rfl)
        apply rt_sha256 hactT (ip93 60 (by decide)) (by rw [fn93_op_c1 20 (by decide)]; rfl)
        apply rt_rot hactT (ip93 61 (by decide)) (by rw [fn93_op_c1 21 (by decide)]; rfl)
        apply rt_swap hactT (ip93 62 (by decide)) (by rw [fn93_op_c1 22 (by decide)]; rfl)
        apply rt_cat hcfg hactT (ip93 63 (by decide)) (by rw [fn93_op_c1 23 (by decide)]; rfl)
          (by rw [t0_ba_data_size_append, sha256_size]; omega)
        apply rt_swap hactT (ip93 64 (by decide)) (by rw [fn93_op_c1 24 (by decide)]; rfl)
        apply rt_push .op0 ByteArray.empty hcfg hactT (ip93 65 (by decide)) (by rw [fn93_op_c1 25 (by decide)]; rfl) (by decide) (by decide)
        apply t0_rt_else (ip93 66 (by decide)) (by rw [fn93_op_c1 26 (by decide)]; rfl)
        -- Skip 67: OP_1
        apply runsTo_trans (t0_step_inactive_nonCtrl _ rfl rfl (ip93 67 (by decide)) (by rw [fn93_op_c1 27 (by decide)]; rfl))
        apply t0_rt_endif (ip93 68 (by decide)) (by rw [fn93_op_c1 28 (by decide)]; rfl)
        apply t0_rt_until_cont hact (ip93 69 (by decide)) (by rw [fn93_op_c1 29 (by decide)]; rfl) rfl
        exact runsTo_refl _
      obtain ⟨c1, h1⟩ := hOne
      obtain ⟨c2, h2⟩ := ih (off + 1) (acc ++ Sha256.sha256 (leavesAct.extract (528 * off) (528 * (off + 1))))
        (by omega) (by rw [t0_ba_size_append, sha256_size]; omega)
      have hAssoc : (acc ++ Sha256.sha256 (leavesAct.extract (528 * off) (528 * (off + 1)))) ++
          m2v2HashChunks 528 leavesAct (off + 1) k' = acc ++ m2v2HashChunks 528 leavesAct off (k' + 1) := by
        simp only [m2v2HashChunks, t0_ba_append_assoc]
      rw [hAssoc] at h2
      exact ⟨c1 + c2, runsTo_trans h1 h2⟩
  -- Part C (70..92): drop empty, pad (11 - nA) * 32 zero bytes, verify against out4[48..400)
  have hPost : ∃ c, RunsTo c
      { ops := m2v2FnOps_93, ip := 70, codeSep := cs,
        stack := [ByteArray.empty, m2v2HashChunks 528 leavesAct 0 nA, leavesAct, qA, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 92, codeSep := cs,
        stack := [leavesAct, qA, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hHashesSz : (m2v2HashChunks 528 leavesAct 0 nA).size = 32 * nA := by
      have hsz : ∀ k off, (m2v2HashChunks 528 leavesAct off k).size = 32 * k := fun k => by
        induction k with
        | zero => intro _; rfl
        | succ m ih => intro off; simp only [m2v2HashChunks, t0_ba_size_append, sha256_size, ih]; omega
      exact hsz nA 0
    have hPre78 : ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 70, codeSep := cs,
          stack := [ByteArray.empty, m2v2HashChunks 528 leavesAct 0 nA, leavesAct, qA, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 78, codeSep := cs,
          stack := [encodeScriptNum (Int.ofNat ((11 - nA) * 32)), encodeScriptNum (Int.ofNat ((11 - nA) * 32)),
                    m2v2HashChunks 528 leavesAct 0 nA, leavesAct, qA, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply Exists.intro
      apply rt_drop hact (ip93 70 (by decide)) (by rw [fn93_op_c1 30 (by decide)]; rfl)
      apply rt_smallInt 11 hact (ip93 71 (by decide)) (by rw [fn93_op_c1 31 (by decide)]; rfl)
      apply rt_smallInt 4 hact (ip93 72 (by decide)) (by rw [fn93_op_c1 32 (by decide)]; rfl)
      apply rt_pick hcfg hact (ip93 73 (by decide)) (by rw [fn93_op_c1 33 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
      apply rt_sub hcfg hact (ip93 74 (by decide)) (by rw [fn93_op_c1 34 (by decide)]; rfl)
        (fitsNum_small 11 (by decide)) (fitsNum_small nA (by omega))
        (by rw [t0_ofNat_sub (by omega)]; exact fitsNum_small (11 - nA) (by omega))
      rw [t0_ofNat_sub (by omega)]
      apply rt_smallInt 5 hact (ip93 75 (by decide)) (by rw [fn93_op_c1 35 (by decide)]; rfl)
      apply rt_lshift hcfg hact (ip93 76 (by decide)) (by rw [fn93_op_c1 36 (by decide)]; rfl)
        (fitsNum_small (11 - nA) (by omega)) (fitsNum_small 5 (by decide)) (by decide)
        (by rw [t0_ofNat_mul, show (11 - nA) * 2 ^ 5 = (11 - nA) * 32 by omega]; exact fitsNum_small ((11 - nA) * 32) (by omega))
      rw [t0_ofNat_mul, show (11 - nA) * 2 ^ 5 = (11 - nA) * 32 by omega]
      apply rt_dup hact (ip93 77 (by decide)) (by rw [fn93_op_c1 37 (by decide)]; rfl)
      exact runsTo_refl _
    have hIf78 : ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 78, codeSep := cs,
          stack := [encodeScriptNum (Int.ofNat ((11 - nA) * 32)), encodeScriptNum (Int.ofNat ((11 - nA) * 32)),
                    m2v2HashChunks 528 leavesAct 0 nA, leavesAct, qA, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 86, codeSep := cs,
          stack := [m2v2HashChunks 528 leavesAct 0 nA ++ m2v2ZeroBytes ((11 - nA) * 32),
                    leavesAct, qA, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      by_cases hlt : nA < 11
      · apply Exists.intro
        apply t0_rt_if hact (ip93 78 (by decide)) (by rw [fn93_op_c1 38 (by decide)]; rfl)
        rw [show toBool (encodeScriptNum (Int.ofNat ((11 - nA) * 32))) = true from (toBool_encode_iff _).mpr (by simp; omega)]
        have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
        apply rt_push .op0 ByteArray.empty hcfg hactT (ip93 79 (by decide)) (by rw [fn93_op_c1 39 (by decide)]; rfl) (by decide) (by decide)
        rw [t0_enc_0]
        apply rt_swap hactT (ip93 80 (by decide)) (by rw [fn93_op_c2 0 (by decide)]; rfl)
        apply rt_num2bin hcfg hactT (ip93 81 (by decide)) (by rw [fn93_op_c2 1 (by decide)]; rfl)
          (fitsNum_small ((11 - nA) * 32) (by omega)) (by omega) (fitsNum_small 0 (by decide))
          (t0_num2bin_zero ((11 - nA) * 32) (by omega))
        apply rt_cat hcfg hactT (ip93 82 (by decide)) (by rw [fn93_op_c2 2 (by decide)]; rfl)
          (by rw [t0_ba_data_size_append, hHashesSz]; change 32 * nA + (List.replicate ((11 - nA) * 32) (0 : UInt8)).toArray.size ≤ 10000; simp; omega)
        apply t0_rt_else (ip93 83 (by decide)) (by rw [fn93_op_c2 3 (by decide)]; rfl)
        apply runsTo_trans (t0_step_inactive_nonCtrl _ rfl rfl (ip93 84 (by decide)) (by rw [fn93_op_c2 4 (by decide)]; rfl))
        apply t0_rt_endif (ip93 85 (by decide)) (by rw [fn93_op_c2 5 (by decide)]; rfl)
        exact runsTo_refl _
      · have hEq0 : (11 - nA) * 32 = 0 := by omega
        rw [hEq0, t0_zeroBytes_zero, t0_ba_append_empty]
        apply Exists.intro
        apply t0_rt_if hact (ip93 78 (by decide)) (by rw [fn93_op_c1 38 (by decide)]; rfl)
        rw [show toBool (encodeScriptNum (Int.ofNat 0)) = false by decide]
        apply runsTo_trans (t0_step_inactive_nonCtrl _ rfl rfl (ip93 79 (by decide)) (by rw [fn93_op_c1 39 (by decide)]; rfl))
        apply runsTo_trans (t0_step_inactive_nonCtrl _ rfl rfl (ip93 80 (by decide)) (by rw [fn93_op_c2 0 (by decide)]; rfl))
        apply runsTo_trans (t0_step_inactive_nonCtrl _ rfl rfl (ip93 81 (by decide)) (by rw [fn93_op_c2 1 (by decide)]; rfl))
        apply runsTo_trans (t0_step_inactive_nonCtrl _ rfl rfl (ip93 82 (by decide)) (by rw [fn93_op_c2 2 (by decide)]; rfl))
        apply t0_rt_else (ip93 83 (by decide)) (by rw [fn93_op_c2 3 (by decide)]; rfl)
        have hactT : executionIsActive (.cond (!false) :: ctrl) = true := by simp [executionIsActive, hact]
        apply rt_drop hactT (ip93 84 (by decide)) (by rw [fn93_op_c2 4 (by decide)]; rfl)
        apply t0_rt_endif (ip93 85 (by decide)) (by rw [fn93_op_c2 5 (by decide)]; rfl)
        exact runsTo_refl _
    have hFin86 : ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 86, codeSep := cs,
          stack := [m2v2HashChunks 528 leavesAct 0 nA ++ m2v2ZeroBytes ((11 - nA) * 32),
                    leavesAct, qA, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 92, codeSep := cs,
          stack := [leavesAct, qA, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply Exists.intro
      apply rt_smallInt 6 hact (ip93 86 (by decide)) (by rw [fn93_op_c2 6 (by decide)]; rfl)
      apply rt_pick hcfg hact (ip93 87 (by decide)) (by rw [fn93_op_c2 7 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
      apply rt_push (.direct 1) _ hcfg hact (ip93 88 (by decide)) (by rw [fn93_op_c2 8 (by decide)]; rfl) (by decide) (by decide)
      rw [t0_enc_48]
      apply rt_split hcfg hact (ip93 89 (by decide)) (by rw [fn93_op_c2 9 (by decide)]; rfl)
        (fitsNum_small 48 (by decide)) (by omega)
      apply rt_nip hact (ip93 90 (by decide)) (by rw [fn93_op_c2 10 (by decide)]; rfl)
      rw [hOutSz]
      apply rt_eqVerify hact (ip93 91 (by decide)) (by rw [fn93_op_c2 11 (by decide)]; rfl) hHashEq
      exact runsTo_refl _
    obtain ⟨c1, h1⟩ := hPre78; obtain ⟨c2, h2⟩ := hIf78; obtain ⟨c3, h3⟩ := hFin86
    exact ⟨c1 + c2 + c3, runsTo_trans (runsTo_trans h1 h2) h3⟩
  obtain ⟨c1, h1⟩ := hPre
  obtain ⟨c2, h2⟩ := hHashLoop nA 0 ByteArray.empty (by omega) (by decide)
  rw [Nat.mul_zero, ← hLvActSz, t0_ba_extract_full, t0_ba_empty_append] at h2
  obtain ⟨c3, h3⟩ := hPost
  exact ⟨c1 + c2 + c3, runsTo_trans (runsTo_trans h1 h2) h3⟩

set_option maxHeartbeats 800000 in
/-- Phase 2 of IN 4 (`ip = 92..243`): `INIT_POW_TABLE`, `ybi` loop, `u` loop (`9*nA B` `uBuf`),
    leaf pairing, `LOAD_T0_PAIR_PK` + `COLSK`, `FOLD_T0_BASE_K6` + `CANON17`, drop 15 hoisted items,
    and pop `[pk(f_0), ..., pk(f_{nA-1})]` from `altStack`. -/
theorem fn93_t0a_phase2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (nA : Nat) (leavesAct qA mults shared out4 : ByteArray) (alt : List ByteArray)
    (hnALo : 1 ≤ nA) (hnAHi : nA ≤ 11)
    (hLvSz : leavesAct.size = 528 * nA) (hQASz : qA.size = 4 * nA) (hSharedSz : shared.size = 1151)
    (hQLt : ∀ i < nA, readU32LE qA (4 * i) < 8388608)
    (hAlpCan : ∀ i < 6, (decodeEF3_24 (shared.extract (144 + 24 * i) (144 + 24 * (i + 1)))).canonical)
    (hLeafCan : ∀ i < nA, ∀ j < 64, FpCanon (readU64LE (leavesAct.extract (528 * i) (528 * i + 512)) (8 * j))) :
    let a0 := decodeEF3_24 (shared.extract 144 168)
    let a1 := decodeEF3_24 (shared.extract 168 192)
    let a2 := decodeEF3_24 (shared.extract 192 216)
    let a3 := decodeEF3_24 (shared.extract 216 240)
    let a4 := decodeEF3_24 (shared.extract 240 264)
    let a5 := decodeEF3_24 (shared.extract 264 288)
    let fs := (List.range nA).map (fun i =>
      encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5
        (leavesAct.extract (528 * i) (528 * i + 512)) (m2v2T0Ybi (readU32LE qA (4 * i))))))
    let uBuf := concatBytes ((List.range nA).map (fun i =>
      ByteArray.mk (encodeNatFixed 9 (m2v2T0U (readU32LE qA (4 * i))).toNat).toArray))
    ∃ c, RunsTo c
      { ops := m2v2FnOps_93, ip := 92, codeSep := cs,
        stack := [leavesAct, qA, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 243, codeSep := cs,
        stack := fs ++ [uBuf, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk9A := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_6
  have hlk1B := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_67
  have hlkB3 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_31
  have hlk16 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_61
  have hlk07 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_53
  have hlk2F := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_82
  have hlk01 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_47
  have hW24C : FpCanon M2V2_W24_INV := ⟨by decide, by unfold M2V2_W24_INV P pGoldilocks; decide⟩
  have hCosetInvC : FpCanon M2V2_COSET_INV := ⟨by decide, by unfold M2V2_COSET_INV P pGoldilocks; decide⟩
  have hCoset64C : FpCanon M2V2_COSET_64 := ⟨by decide, by unfold M2V2_COSET_64 P pGoldilocks; decide⟩
  rcases t0_mkPowTablesSpec_6 M2V2_W24_INV hW24C with ⟨t5, t4, t3, t2, t1, t0, hmkEq, ht5, ht4, ht3, ht2, ht1, ht0⟩
  have hW24Eq : m2v2W24InvTables = [t5, t4, t3, t2, t1, t0] := hmkEq
  let baseRest := [leavesAct, qA, encodeScriptNum (Int.ofNat nA), mults, shared, out4]
  let tbls := [t5, t4, t3, t2, t1, t0]
  -- 1) 92..114: INIT_POW_TABLE + ybi loop
  have hYbiStep : ∀ (k off : Nat) (accAlt : List ByteArray),
      1 ≤ k → off + k = nA →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 95, codeSep := cs,
          stack := qA.extract (4 * off) (4 * nA) :: (tbls ++ baseRest),
          altStack := accAlt, controlStack := .loop 94 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 113, codeSep := cs,
          stack := ByteArray.empty :: (tbls ++ baseRest),
          altStack := ((List.range k).map (fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * (off + j)))))).reverse ++ accAlt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ m ih =>
      intro off accAlt _ hoff
      have hactL : executionIsActive (.loop 94 false :: ctrl) = true := by simp [executionIsActive, hact]
      let rem := qA.extract (4 * off) (4 * nA)
      have hRemSz : rem.size = 4 * (m + 1) := by
        rw [ba_size_extract _ (4 * off) (4 * nA) (by omega), hQASz]; omega
      let qi := readU32LE qA (4 * off)
      have hqiLt : qi < 8388608 := hQLt off (by omega)
      have hHead : rem.extract 0 4 = qA.extract (4 * off) (4 * off + 4) := by
        have h := ba_extract_extract qA (4 * off) (4 * nA) 0 4 (by omega) (by omega)
        rw [Nat.zero_add, Nat.add_zero] at h; exact h
      have hTail : rem.extract 4 rem.size = qA.extract (4 * (off + 1)) (4 * nA) := by
        rw [hRemSz]
        have h := ba_extract_extract qA (4 * off) (4 * nA) 4 (4 * m) (by omega) (by omega)
        rw [show 4 + 4 * m = 4 * (m + 1) by omega, show 4 * off + 4 = 4 * (off + 1) by omega,
            show 4 * (off + 1) + 4 * m = 4 * nA by omega] at h
        exact h
      have hDecQi : decodeScriptNum (qA.extract (4 * off) (4 * off + 4) ++ ByteArray.mk #[0x00]) = Int.ofNat qi := by
        change decodeScriptNum (qA.extract (4 * off) (4 * off + 4) ++ zeroByte) = Int.ofNat qi
        rw [decodeScriptNum_append_zero]; rfl
      have hOne : ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 95, codeSep := cs,
            stack := rem :: (tbls ++ baseRest),
            altStack := accAlt, controlStack := .loop 94 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 112, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (4 * m) == 0) = true then 1 else 0) ::
                     qA.extract (4 * (off + 1)) (4 * nA) :: (tbls ++ baseRest),
            altStack := encodeScriptNum (m2v2T0Ybi qi) :: accAlt,
            controlStack := .loop 94 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply Exists.intro
        apply rt_smallInt 4 hactL (ip93 95 (by decide)) (by rw [fn93_op_c2 15 (by decide)]; rfl)
        apply rt_split hcfg hactL (ip93 96 (by decide)) (by rw [fn93_op_c2 16 (by decide)]; rfl)
          (fitsNum_small 4 (by decide)) (by omega)
        rw [hHead, hTail]
        apply rt_toAlt hactL (ip93 97 (by decide)) (by rw [fn93_op_c2 17 (by decide)]; rfl)
        apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hactL (ip93 98 (by decide)) (by rw [fn93_op_c2 18 (by decide)]; rfl) (by decide) (by decide)
        apply rt_cat hcfg hactL (ip93 99 (by decide)) (by rw [fn93_op_c2 19 (by decide)]; rfl)
          (by rw [t0_ba_data_size_append, ba_size_extract _ (4 * off) (4 * off + 4) (by omega), hQASz]; change min (4 * off + 4) (4 * nA) - 4 * off + 1 ≤ 10000; omega)
        apply rt_bin2num hcfg hactL (ip93 100 (by decide)) (by rw [fn93_op_c2 20 (by decide)]; rfl)
          (by rw [t0_ba_data_size_append, ba_size_extract _ (4 * off) (4 * off + 4) (by omega), hQASz]; change min (4 * off + 4) (4 * nA) - 4 * off + 1 ≤ 10000; omega)
          (by rw [hDecQi]; exact fitsNum_small qi (by omega))
        rw [hDecQi]
        apply rt_push (.direct 1) _ hcfg hactL (ip93 101 (by decide)) (by rw [fn93_op_c2 21 (by decide)]; rfl) (by decide) (by decide)
        apply rt_invoke cert_m2v2_fn67_POW_LOOKUP_24 hactL (ip93 102 (by decide)) (by rw [fn93_op_c2 22 (by decide)]; rfl) hlk1B decode_m2v2FnBody_67
          ⟨hcfg, rfl, rfl, rfl, qi, t5, t4, t3, t2, t1, t0, _, _, _, _, _, _, baseRest,
           by omega, ht5, ht4, ht3, ht2, ht1, ht0, rfl, rfl⟩
        rw [t0_pow6_recombine M2V2_W24_INV qi (by omega)]
        apply rt_push (.direct 8) _ hcfg hactL (ip93 103 (by decide)) (by rw [fn93_op_c2 23 (by decide)]; rfl) (by decide) (by decide)
        rw [t0_enc_cosetInv]
        have hwC : FpCanon ((M2V2_W24_INV ^ qi) % P) := t0_fpCanon_mod _
        apply rt_mul hcfg hactL (ip93 104 (by decide)) (by rw [fn93_op_c2 24 (by decide)]; rfl)
          (t0_fitsNum_canon hwC) (t0_fitsNum_canon hCosetInvC) (t0_fitsNum_mul_canon hwC hCosetInvC)
        apply rt_push (.direct 9) _ hcfg hactL (ip93 105 (by decide)) (by rw [fn93_op_c2 25 (by decide)]; rfl) (by decide) (by decide)
        rw [m2v2_enc_P]
        have htm : Int.tmod (((M2V2_W24_INV ^ qi) % P) * M2V2_COSET_INV) P = m2v2T0Ybi qi :=
          t0_tmod_eq_emod (Int.mul_nonneg hwC.1 hCosetInvC.1)
        apply rt_mod hcfg hactL (ip93 106 (by decide)) (by rw [fn93_op_c2 26 (by decide)]; rfl)
          (t0_fitsNum_mul_canon hwC hCosetInvC) m2v2_fitsNum_P (by decide)
          (by rw [htm]; exact t0_fitsNum_canon (t0_fpCanon_mod _))
        rw [htm]
        apply rt_fromAlt hactL (ip93 107 (by decide)) (by rw [fn93_op_c2 27 (by decide)]; rfl)
        apply rt_swap hactL (ip93 108 (by decide)) (by rw [fn93_op_c2 28 (by decide)]; rfl)
        apply rt_toAlt hactL (ip93 109 (by decide)) (by rw [fn93_op_c2 29 (by decide)]; rfl)
        apply rt_size hactL (ip93 110 (by decide)) (by rw [fn93_op_c2 30 (by decide)]; rfl)
        have hTailSz : (qA.extract (4 * (off + 1)) (4 * nA)).data.size = 4 * m := by
          change (qA.extract (4 * (off + 1)) (4 * nA)).size = 4 * m
          rw [ba_size_extract _ (4 * (off + 1)) (4 * nA) (by omega), hQASz]; omega
        rw [hTailSz]
        apply rt_not hcfg hactL (ip93 111 (by decide)) (by rw [fn93_op_c2 31 (by decide)]; rfl)
          (fitsNum_small (4 * m) (by omega))
        exact runsTo_refl _
      obtain ⟨c1, h1⟩ := hOne
      cases m with
      | zero =>
        rw [show (if (Int.ofNat (4 * 0) == 0) = true then (1 : Int) else 0) = Int.ofNat 1 by decide,
            show off + 1 = nA by omega, t0_ba_extract_zero] at h1
        apply Exists.intro
        apply runsTo_trans h1
        apply t0_rt_until_exit hact (ip93 112 (by decide)) (by rw [fn93_op_c2 32 (by decide)]; rfl) toBool_one_true
        simpa [List.range_succ] using runsTo_refl _
      | succ m' =>
        have hne : (Int.ofNat (4 * (m' + 1)) == 0) = false := beq_false_of_ne (by simp; omega)
        rw [hne] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨c2, h2⟩ := ih (off + 1) (encodeScriptNum (m2v2T0Ybi qi) :: accAlt) (by omega) (by omega)
        have hRev : ((List.range (m' + 1)).map (fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * (off + 1 + j)))))).reverse ++
            encodeScriptNum (m2v2T0Ybi qi) :: accAlt =
            ((List.range (m' + 2)).map (fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * (off + j)))))).reverse ++ accAlt := by
          rw [show List.range (m' + 2) = 0 :: (List.range (m' + 1)).map Nat.succ from List.range_succ_eq_map]
          simp only [List.map_cons, List.map_map, List.reverse_cons, List.append_assoc, List.singleton_append]
          have hmap : List.map (fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * (off + 1 + j))))) (List.range (m' + 1)) =
              List.map ((fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * (off + j))))) ∘ Nat.succ) (List.range (m' + 1)) := by
            apply List.map_congr_left; intro j _; simp only [Function.comp]; rw [show off + j.succ = off + 1 + j by omega]
          rw [hmap, Nat.add_zero]; rfl
        rw [hRev] at h2
        apply Exists.intro
        apply runsTo_trans h1
        apply t0_rt_until_cont hact (ip93 112 (by decide)) (by rw [fn93_op_c2 32 (by decide)]; rfl)
          (htb := (by decide : toBool (encodeScriptNum 0) = false))
        exact h2
  -- 2) 118..171: uBuf loop (9-byte LE script num per query)
  have hUStep : ∀ (k off : Nat) (accU : ByteArray) (altTail : List ByteArray),
      1 ≤ k → off + k = nA → accU.size = 9 * off →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 119, codeSep := cs,
          stack := qA.extract (4 * off) (4 * nA) :: (tbls ++ baseRest),
          altStack := accU :: altTail, controlStack := .loop 118 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 171, codeSep := cs,
          stack := ByteArray.empty :: (tbls ++ baseRest),
          altStack := (accU ++ concatBytes ((List.range k).map (fun j =>
            ByteArray.mk (encodeNatFixed 9 (m2v2T0U (readU32LE qA (4 * (off + j)))).toNat).toArray))) :: altTail,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ _ _ hk; omega
    | succ m ih =>
      intro off accU altTail _ hoff hAccSz
      have hactL : executionIsActive (.loop 118 false :: ctrl) = true := by simp [executionIsActive, hact]
      let rem := qA.extract (4 * off) (4 * nA)
      have hRemSz : rem.size = 4 * (m + 1) := by
        rw [ba_size_extract _ (4 * off) (4 * nA) (by omega), hQASz]; omega
      let qi := readU32LE qA (4 * off)
      have hqiLt : qi < 8388608 := hQLt off (by omega)
      let ei := if qi = 0 then 0 else 8388608 - qi
      have hHead : rem.extract 0 4 = qA.extract (4 * off) (4 * off + 4) := by
        have h := ba_extract_extract qA (4 * off) (4 * nA) 0 4 (by omega) (by omega)
        rw [Nat.zero_add, Nat.add_zero] at h; exact h
      have hTail : rem.extract 4 rem.size = qA.extract (4 * (off + 1)) (4 * nA) := by
        rw [hRemSz]
        have h := ba_extract_extract qA (4 * off) (4 * nA) 4 (4 * m) (by omega) (by omega)
        rw [show 4 + 4 * m = 4 * (m + 1) by omega, show 4 * off + 4 = 4 * (off + 1) by omega,
            show 4 * (off + 1) + 4 * m = 4 * nA by omega] at h
        exact h
      have hDecQi : decodeScriptNum (qA.extract (4 * off) (4 * off + 4) ++ ByteArray.mk #[0x00]) = Int.ofNat qi := by
        change decodeScriptNum (qA.extract (4 * off) (4 * off + 4) ++ zeroByte) = Int.ofNat qi
        rw [decodeScriptNum_append_zero]; rfl
      -- 119..131: split qi, conditional 8388608 - qi
      have hPart1 : ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 119, codeSep := cs,
            stack := rem :: (tbls ++ baseRest),
            altStack := accU :: altTail, controlStack := .loop 118 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 131, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat ei) :: (tbls ++ baseRest),
            altStack := qA.extract (4 * (off + 1)) (4 * nA) :: accU :: altTail,
            controlStack := .loop 118 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        have hA : ∃ c, RunsTo c
            { ops := m2v2FnOps_93, ip := 119, codeSep := cs,
              stack := rem :: (tbls ++ baseRest),
              altStack := accU :: altTail, controlStack := .loop 118 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := m2v2FnOps_93, ip := 126, codeSep := cs,
              stack := encodeScriptNum (Int.ofNat qi) :: encodeScriptNum (Int.ofNat qi) :: (tbls ++ baseRest),
              altStack := qA.extract (4 * (off + 1)) (4 * nA) :: accU :: altTail,
              controlStack := .loop 118 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
          apply Exists.intro
          apply rt_smallInt 4 hactL (ip93 119 (by decide)) (by rw [fn93_op_c2 39 (by decide)]; rfl)
          apply rt_split hcfg hactL (ip93 120 (by decide)) (by rw [fn93_op_c3 0 (by decide)]; rfl)
            (fitsNum_small 4 (by decide)) (by omega)
          rw [hHead, hTail]
          apply rt_toAlt hactL (ip93 121 (by decide)) (by rw [fn93_op_c3 1 (by decide)]; rfl)
          apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hactL (ip93 122 (by decide)) (by rw [fn93_op_c3 2 (by decide)]; rfl) (by decide) (by decide)
          apply rt_cat hcfg hactL (ip93 123 (by decide)) (by rw [fn93_op_c3 3 (by decide)]; rfl)
            (by rw [t0_ba_data_size_append, ba_size_extract _ (4 * off) (4 * off + 4) (by omega), hQASz]; change min (4 * off + 4) (4 * nA) - 4 * off + 1 ≤ 10000; omega)
          apply rt_bin2num hcfg hactL (ip93 124 (by decide)) (by rw [fn93_op_c3 4 (by decide)]; rfl)
            (by rw [t0_ba_data_size_append, ba_size_extract _ (4 * off) (4 * off + 4) (by omega), hQASz]; change min (4 * off + 4) (4 * nA) - 4 * off + 1 ≤ 10000; omega)
            (by rw [hDecQi]; exact fitsNum_small qi (by omega))
          rw [hDecQi]
          apply rt_dup hactL (ip93 125 (by decide)) (by rw [fn93_op_c3 5 (by decide)]; rfl)
          exact runsTo_refl _
        have hB : ∃ c, RunsTo c
            { ops := m2v2FnOps_93, ip := 126, codeSep := cs,
              stack := encodeScriptNum (Int.ofNat qi) :: encodeScriptNum (Int.ofNat qi) :: (tbls ++ baseRest),
              altStack := qA.extract (4 * (off + 1)) (4 * nA) :: accU :: altTail,
              controlStack := .loop 118 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := m2v2FnOps_93, ip := 131, codeSep := cs,
              stack := encodeScriptNum (Int.ofNat ei) :: (tbls ++ baseRest),
              altStack := qA.extract (4 * (off + 1)) (4 * nA) :: accU :: altTail,
              controlStack := .loop 118 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
          by_cases hq0 : qi = 0
          · have hei : ei = 0 := by simp [ei, hq0]
            rw [hq0, hei]
            apply Exists.intro
            apply t0_rt_if hactL (ip93 126 (by decide)) (by rw [fn93_op_c3 6 (by decide)]; rfl)
            rw [show toBool (encodeScriptNum (Int.ofNat 0)) = false by decide]
            apply runsTo_trans (t0_step_inactive_nonCtrl _ rfl rfl (ip93 127 (by decide)) (by rw [fn93_op_c3 7 (by decide)]; rfl))
            apply runsTo_trans (t0_step_inactive_nonCtrl _ rfl rfl (ip93 128 (by decide)) (by rw [fn93_op_c3 8 (by decide)]; rfl))
            apply runsTo_trans (t0_step_inactive_nonCtrl _ rfl rfl (ip93 129 (by decide)) (by rw [fn93_op_c3 9 (by decide)]; rfl))
            apply t0_rt_endif (ip93 130 (by decide)) (by rw [fn93_op_c3 10 (by decide)]; rfl)
            exact runsTo_refl _
          · have hei : ei = 8388608 - qi := by simp [ei, hq0]
            rw [hei]
            apply Exists.intro
            apply t0_rt_if hactL (ip93 126 (by decide)) (by rw [fn93_op_c3 6 (by decide)]; rfl)
            rw [show toBool (encodeScriptNum (Int.ofNat qi)) = true from (toBool_encode_iff _).mpr (by simp; omega)]
            have hactT : executionIsActive (.cond true :: .loop 118 false :: ctrl) = true := by simp [executionIsActive, hact]
            apply rt_push (.direct 4) _ hcfg hactT (ip93 127 (by decide)) (by rw [fn93_op_c3 7 (by decide)]; rfl) (by decide) (by decide)
            rw [t0_enc_8388608]
            apply rt_swap hactT (ip93 128 (by decide)) (by rw [fn93_op_c3 8 (by decide)]; rfl)
            apply rt_sub hcfg hactT (ip93 129 (by decide)) (by rw [fn93_op_c3 9 (by decide)]; rfl)
              (fitsNum_small 8388608 (by decide)) (fitsNum_small qi (by omega))
              (by rw [t0_ofNat_sub (by omega)]; exact fitsNum_small (8388608 - qi) (by omega))
            rw [t0_ofNat_sub (by omega)]
            apply t0_rt_endif (ip93 130 (by decide)) (by rw [fn93_op_c3 10 (by decide)]; rfl)
            exact runsTo_refl _
        obtain ⟨ca, ha⟩ := hA; obtain ⟨cb, hb⟩ := hB
        exact ⟨ca + cb, runsTo_trans ha hb⟩
      -- 131..170: POW_LOOKUP_24, 6 squarings, mul COSET_64, 9 NUM2BIN, CAT onto accU
      have hPart2 : ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 131, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat ei) :: (tbls ++ baseRest),
            altStack := qA.extract (4 * (off + 1)) (4 * nA) :: accU :: altTail,
            controlStack := .loop 118 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 170, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (4 * m) == 0) = true then 1 else 0) ::
                     qA.extract (4 * (off + 1)) (4 * nA) :: (tbls ++ baseRest),
            altStack := (accU ++ ByteArray.mk (encodeNatFixed 9 (m2v2T0U qi).toNat).toArray) :: altTail,
            controlStack := .loop 118 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        have heiLt : ei < 2 ^ 24 := by
          dsimp [ei]; by_cases hq : qi = 0
          · rw [ite_eq_left hq]; decide
          · rw [ite_eq_right hq]; omega
        apply Exists.intro
        apply rt_push (.direct 1) _ hcfg hactL (ip93 131 (by decide)) (by rw [fn93_op_c3 11 (by decide)]; rfl) (by decide) (by decide)
        apply rt_invoke cert_m2v2_fn67_POW_LOOKUP_24 hactL (ip93 132 (by decide)) (by rw [fn93_op_c3 12 (by decide)]; rfl) hlk1B decode_m2v2FnBody_67
          ⟨hcfg, rfl, rfl, rfl, ei, t5, t4, t3, t2, t1, t0, _, _, _, _, _, _, baseRest,
           heiLt, ht5, ht4, ht3, ht2, ht1, ht0, rfl, rfl⟩
        rw [t0_pow6_recombine M2V2_W24_INV ei heiLt]
        -- 6 squarings (133..156)
        apply runsTo_trans (t0_sq_step hcfg hactL _ (t0_fpCanon_mod _) (ip93 133 (by decide)) (ip93 134 (by decide)) (ip93 135 (by decide)) (ip93 136 (by decide))
          (by rw [fn93_op_c3 13 (by decide)]; rfl) (by rw [fn93_op_c3 14 (by decide)]; rfl)
          (by rw [fn93_op_c3 15 (by decide)]; rfl) (by rw [fn93_op_c3 16 (by decide)]; rfl))
        apply runsTo_trans (t0_sq_step hcfg hactL _ (t0_fpCanon_mod _) (ip93 137 (by decide)) (ip93 138 (by decide)) (ip93 139 (by decide)) (ip93 140 (by decide))
          (by rw [fn93_op_c3 17 (by decide)]; rfl) (by rw [fn93_op_c3 18 (by decide)]; rfl)
          (by rw [fn93_op_c3 19 (by decide)]; rfl) (by rw [fn93_op_c3 20 (by decide)]; rfl))
        apply runsTo_trans (t0_sq_step hcfg hactL _ (t0_fpCanon_mod _) (ip93 141 (by decide)) (ip93 142 (by decide)) (ip93 143 (by decide)) (ip93 144 (by decide))
          (by rw [fn93_op_c3 21 (by decide)]; rfl) (by rw [fn93_op_c3 22 (by decide)]; rfl)
          (by rw [fn93_op_c3 23 (by decide)]; rfl) (by rw [fn93_op_c3 24 (by decide)]; rfl))
        apply runsTo_trans (t0_sq_step hcfg hactL _ (t0_fpCanon_mod _) (ip93 145 (by decide)) (ip93 146 (by decide)) (ip93 147 (by decide)) (ip93 148 (by decide))
          (by rw [fn93_op_c3 25 (by decide)]; rfl) (by rw [fn93_op_c3 26 (by decide)]; rfl)
          (by rw [fn93_op_c3 27 (by decide)]; rfl) (by rw [fn93_op_c3 28 (by decide)]; rfl))
        apply runsTo_trans (t0_sq_step hcfg hactL _ (t0_fpCanon_mod _) (ip93 149 (by decide)) (ip93 150 (by decide)) (ip93 151 (by decide)) (ip93 152 (by decide))
          (by rw [fn93_op_c3 29 (by decide)]; rfl) (by rw [fn93_op_c3 30 (by decide)]; rfl)
          (by rw [fn93_op_c3 31 (by decide)]; rfl) (by rw [fn93_op_c3 32 (by decide)]; rfl))
        apply runsTo_trans (t0_sq_step hcfg hactL _ (t0_fpCanon_mod _) (ip93 153 (by decide)) (ip93 154 (by decide)) (ip93 155 (by decide)) (ip93 156 (by decide))
          (by rw [fn93_op_c3 33 (by decide)]; rfl) (by rw [fn93_op_c3 34 (by decide)]; rfl)
          (by rw [fn93_op_c3 35 (by decide)]; rfl) (by rw [fn93_op_c3 36 (by decide)]; rfl))
        rw [t0_sq6_eq_pow64]
        have hp64C : FpCanon (((M2V2_W24_INV ^ ei) % P) ^ 64 % P) := t0_fpCanon_mod _
        apply rt_push (.direct 9) _ hcfg hactL (ip93 157 (by decide)) (by rw [fn93_op_c3 37 (by decide)]; rfl) (by decide) (by decide)
        rw [t0_enc_coset64]
        apply rt_mul hcfg hactL (ip93 158 (by decide)) (by rw [fn93_op_c3 38 (by decide)]; rfl)
          (t0_fitsNum_canon hp64C) (t0_fitsNum_canon hCoset64C) (t0_fitsNum_mul_canon hp64C hCoset64C)
        apply rt_push (.direct 9) _ hcfg hactL (ip93 159 (by decide)) (by rw [fn93_op_c3 39 (by decide)]; rfl) (by decide) (by decide)
        rw [m2v2_enc_P]
        have htmU : Int.tmod (((((M2V2_W24_INV ^ ei) % P) ^ 64 % P)) * M2V2_COSET_64) P = m2v2T0U qi :=
          t0_tmod_eq_emod (Int.mul_nonneg hp64C.1 hCoset64C.1)
        apply rt_mod hcfg hactL (ip93 160 (by decide)) (by rw [fn93_op_c4 0 (by decide)]; rfl)
          (t0_fitsNum_mul_canon hp64C hCoset64C) m2v2_fitsNum_P (by decide)
          (by rw [htmU]; exact t0_fitsNum_canon (t0_fpCanon_mod _))
        rw [htmU]
        apply rt_smallInt 9 hactL (ip93 161 (by decide)) (by rw [fn93_op_c4 1 (by decide)]; rfl)
        apply rt_num2bin hcfg hactL (ip93 162 (by decide)) (by rw [fn93_op_c4 2 (by decide)]; rfl)
          (fitsNum_small 9 (by decide)) (by decide) (t0_fitsNum_canon (t0_fpCanon_mod _))
          (t0_padNum9_canon (t0_fpCanon_mod _))
        apply rt_fromAlt hactL (ip93 163 (by decide)) (by rw [fn93_op_c4 3 (by decide)]; rfl)
        apply rt_fromAlt hactL (ip93 164 (by decide)) (by rw [fn93_op_c4 4 (by decide)]; rfl)
        apply rt_rot hactL (ip93 165 (by decide)) (by rw [fn93_op_c4 5 (by decide)]; rfl)
        apply rt_cat hcfg hactL (ip93 166 (by decide)) (by rw [fn93_op_c4 6 (by decide)]; rfl)
          (by rw [t0_ba_data_size_append, hAccSz]; change 9 * off + (encodeNatFixed 9 _).toArray.size ≤ 10000; rw [List.size_toArray, encodeNatFixed_length]; omega)
        apply rt_toAlt hactL (ip93 167 (by decide)) (by rw [fn93_op_c4 7 (by decide)]; rfl)
        apply rt_size hactL (ip93 168 (by decide)) (by rw [fn93_op_c4 8 (by decide)]; rfl)
        have hTailSz : (qA.extract (4 * (off + 1)) (4 * nA)).data.size = 4 * m := by
          change (qA.extract (4 * (off + 1)) (4 * nA)).size = 4 * m
          rw [ba_size_extract _ (4 * (off + 1)) (4 * nA) (by omega), hQASz]; omega
        rw [hTailSz]
        apply rt_not hcfg hactL (ip93 169 (by decide)) (by rw [fn93_op_c4 9 (by decide)]; rfl)
          (fitsNum_small (4 * m) (by omega))
        exact runsTo_refl _
      obtain ⟨c1, h1⟩ := hPart1; obtain ⟨c2, h2⟩ := hPart2
      have h12 := runsTo_trans h1 h2
      cases m with
      | zero =>
        rw [show (if (Int.ofNat (4 * 0) == 0) = true then (1 : Int) else 0) = Int.ofNat 1 by decide,
            show off + 1 = nA by omega, t0_ba_extract_zero] at h12
        apply Exists.intro
        apply runsTo_trans h12
        apply t0_rt_until_exit hact (ip93 170 (by decide)) (by rw [fn93_op_c4 10 (by decide)]; rfl) toBool_one_true
        simpa [List.range_succ, concatBytes, t0_ba_append_empty] using runsTo_refl _
      | succ m' =>
        have hne : (Int.ofNat (4 * (m' + 1)) == 0) = false := beq_false_of_ne (by simp; omega)
        rw [hne] at h12; simp only [Bool.false_eq_true, ↓reduceIte] at h12
        have hNewSz : (accU ++ ByteArray.mk (encodeNatFixed 9 (m2v2T0U qi).toNat).toArray).size = 9 * (off + 1) := by
          rw [t0_ba_size_append, hAccSz]; change 9 * off + (encodeNatFixed 9 _).toArray.size = 9 * (off + 1)
          rw [List.size_toArray, encodeNatFixed_length]; omega
        obtain ⟨c3, h3⟩ := ih (off + 1) (accU ++ ByteArray.mk (encodeNatFixed 9 (m2v2T0U qi).toNat).toArray) altTail
          (by omega) (by omega) hNewSz
        have hCatEq : (accU ++ ByteArray.mk (encodeNatFixed 9 (m2v2T0U qi).toNat).toArray) ++
            concatBytes ((List.range (m' + 1)).map (fun j => ByteArray.mk (encodeNatFixed 9 (m2v2T0U (readU32LE qA (4 * (off + 1 + j)))).toNat).toArray)) =
            accU ++ concatBytes ((List.range (m' + 2)).map (fun j => ByteArray.mk (encodeNatFixed 9 (m2v2T0U (readU32LE qA (4 * (off + j)))).toNat).toArray)) := by
          rw [show List.range (m' + 2) = 0 :: (List.range (m' + 1)).map Nat.succ from List.range_succ_eq_map]
          simp only [List.map_cons, List.map_map, concatBytes, t0_ba_append_assoc]
          have hmap : List.map (fun j => ByteArray.mk (encodeNatFixed 9 (m2v2T0U (readU32LE qA (4 * (off + 1 + j)))).toNat).toArray) (List.range (m' + 1)) =
              List.map ((fun j => ByteArray.mk (encodeNatFixed 9 (m2v2T0U (readU32LE qA (4 * (off + j)))).toNat).toArray) ∘ Nat.succ) (List.range (m' + 1)) := by
            apply List.map_congr_left; intro j _; simp only [Function.comp]; rw [show off + j.succ = off + 1 + j by omega]
          rw [hmap, Nat.add_zero]; rfl
        rw [hCatEq] at h3
        apply Exists.intro
        apply runsTo_trans h12
        apply t0_rt_until_cont hact (ip93 170 (by decide)) (by rw [fn93_op_c4 10 (by decide)]; rfl)
          (htb := (by decide : toBool (encodeScriptNum 0) = false))
        exact h3
  -- 3) 181..194: leaf pairing loop (k iterations backwards from 528*k down to 0)
  let uBuf := concatBytes ((List.range nA).map (fun i =>
    ByteArray.mk (encodeNatFixed 9 (m2v2T0U (readU32LE qA (4 * i))).toNat).toArray))
  let postPairTail := [ByteArray.empty, uBuf, encodeScriptNum (Int.ofNat nA), mults, shared, out4]
  have hPairLoop : ∀ (k : Nat) (accPairs : List ByteArray),
      1 ≤ k → k ≤ nA →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 182, codeSep := cs,
          stack := leavesAct.extract 0 (528 * k) :: accPairs,
          altStack := ((List.range k).map (fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * j))))).reverse ++ (ByteArray.mk #[0x81] :: alt),
          controlStack := .loop 181 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 194, codeSep := cs,
          stack := ByteArray.empty ::
            (((List.range k).map (fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * j))),
              leavesAct.extract (528 * j) (528 * j + 512)])).flatten ++ accPairs),
          altStack := ByteArray.mk #[0x81] :: alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ hk; omega
    | succ m ih =>
      intro accPairs _ hmLe
      have hactL : executionIsActive (.loop 181 false :: ctrl) = true := by simp [executionIsActive, hact]
      let cur := leavesAct.extract 0 (528 * (m + 1))
      have hCurSz : cur.size = 528 * (m + 1) := by
        rw [ba_size_extract _ 0 (528 * (m + 1)) (Nat.zero_le _), hLvSz]; omega
      have hSplitL : cur.extract 0 (528 * m) = leavesAct.extract 0 (528 * m) := by
        have h := ba_extract_extract leavesAct 0 (528 * (m + 1)) 0 (528 * m) (Nat.zero_le _) (by omega)
        rw [Nat.zero_add, Nat.add_zero] at h; exact h
      have hSplitR : cur.extract (528 * m) cur.size = leavesAct.extract (528 * m) (528 * (m + 1)) := by
        rw [hCurSz]
        have h := ba_extract_extract leavesAct 0 (528 * (m + 1)) (528 * m) 528 (Nat.zero_le _) (by omega)
        rw [Nat.zero_add, show 528 * m + 528 = 528 * (m + 1) by omega] at h; exact h
      have hLeaf512 : (leavesAct.extract (528 * m) (528 * (m + 1))).extract 0 512 =
          leavesAct.extract (528 * m) (528 * m + 512) := by
        have h := ba_extract_extract leavesAct (528 * m) (528 * (m + 1)) 0 512 (by omega) (by omega)
        rw [Nat.zero_add, Nat.add_zero] at h; exact h
      have hAltSplit : ((List.range (m + 1)).map (fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * j))))).reverse ++ (ByteArray.mk #[0x81] :: alt) =
          encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * m))) ::
          (((List.range m).map (fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * j))))).reverse ++ (ByteArray.mk #[0x81] :: alt)) := by
        rw [List.range_succ, List.map_append, List.reverse_append]; simp
      rw [hAltSplit]
      have hOne : ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 182, codeSep := cs,
            stack := cur :: accPairs,
            altStack := encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * m))) ::
              (((List.range m).map (fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * j))))).reverse ++ (ByteArray.mk #[0x81] :: alt)),
            controlStack := .loop 181 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 193, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (528 * m) == 0) = true then 1 else 0) ::
                     leavesAct.extract 0 (528 * m) ::
                     encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * m))) ::
                     leavesAct.extract (528 * m) (528 * m + 512) :: accPairs,
            altStack := ((List.range m).map (fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * j))))).reverse ++ (ByteArray.mk #[0x81] :: alt),
            controlStack := .loop 181 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply Exists.intro
        apply rt_size hactL (ip93 182 (by decide)) (by rw [fn93_op_c4 22 (by decide)]; rfl)
        rw [show cur.data.size = 528 * (m + 1) from hCurSz]
        apply rt_push (.direct 2) _ hcfg hactL (ip93 183 (by decide)) (by rw [fn93_op_c4 23 (by decide)]; rfl) (by decide) (by decide)
        rw [t0_enc_528]
        apply rt_sub hcfg hactL (ip93 184 (by decide)) (by rw [fn93_op_c4 24 (by decide)]; rfl)
          (fitsNum_small (528 * (m + 1)) (by omega)) (fitsNum_small 528 (by decide))
          (by rw [t0_ofNat_sub (by omega), show 528 * (m + 1) - 528 = 528 * m by omega]; exact fitsNum_small (528 * m) (by omega))
        rw [t0_ofNat_sub (by omega), show 528 * (m + 1) - 528 = 528 * m by omega]
        apply rt_split hcfg hactL (ip93 185 (by decide)) (by rw [fn93_op_c4 25 (by decide)]; rfl)
          (fitsNum_small (528 * m) (by omega)) (by omega)
        rw [hSplitL, hSplitR]
        apply rt_push (.direct 2) _ hcfg hactL (ip93 186 (by decide)) (by rw [fn93_op_c4 26 (by decide)]; rfl) (by decide) (by decide)
        rw [t0_enc_512]
        apply rt_split hcfg hactL (ip93 187 (by decide)) (by rw [fn93_op_c4 27 (by decide)]; rfl)
          (fitsNum_small 512 (by decide))
          (by rw [ba_size_extract _ (528 * m) (528 * (m + 1)) (by omega), hLvSz]; omega)
        rw [hLeaf512]
        apply rt_drop hactL (ip93 188 (by decide)) (by rw [fn93_op_c4 28 (by decide)]; rfl)
        apply rt_fromAlt hactL (ip93 189 (by decide)) (by rw [fn93_op_c4 29 (by decide)]; rfl)
        apply rt_rot hactL (ip93 190 (by decide)) (by rw [fn93_op_c4 30 (by decide)]; rfl)
        apply rt_size hactL (ip93 191 (by decide)) (by rw [fn93_op_c4 31 (by decide)]; rfl)
        have hLSz : (leavesAct.extract 0 (528 * m)).data.size = 528 * m := by
          change (leavesAct.extract 0 (528 * m)).size = 528 * m
          rw [ba_size_extract _ 0 (528 * m) (Nat.zero_le _), hLvSz]; omega
        rw [hLSz]
        apply rt_not hcfg hactL (ip93 192 (by decide)) (by rw [fn93_op_c4 32 (by decide)]; rfl)
          (fitsNum_small (528 * m) (by omega))
        exact runsTo_refl _
      obtain ⟨c1, h1⟩ := hOne
      cases m with
      | zero =>
        rw [show (if (Int.ofNat (528 * 0) == 0) = true then (1 : Int) else 0) = Int.ofNat 1 by decide,
            Nat.mul_zero, t0_ba_extract_zero] at h1
        apply Exists.intro
        apply runsTo_trans h1
        apply t0_rt_until_exit hact (ip93 193 (by decide)) (by rw [fn93_op_c4 33 (by decide)]; rfl) toBool_one_true
        simpa [List.range_succ] using runsTo_refl _
      | succ m' =>
        have hne : (Int.ofNat (528 * (m' + 1)) == 0) = false := beq_false_of_ne (by simp; omega)
        rw [hne] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨c2, h2⟩ := ih (encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * (m' + 1)))) ::
          leavesAct.extract (528 * (m' + 1)) (528 * (m' + 1) + 512) :: accPairs) (by omega) (by omega)
        have hFlat : ((List.range (m' + 1)).map (fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * j))),
            leavesAct.extract (528 * j) (528 * j + 512)])).flatten ++
            (encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * (m' + 1)))) ::
             leavesAct.extract (528 * (m' + 1)) (528 * (m' + 1) + 512) :: accPairs) =
            ((List.range (m' + 2)).map (fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * j))),
            leavesAct.extract (528 * j) (528 * j + 512)])).flatten ++ accPairs := by
          rw [show List.range (m' + 2) = List.range (m' + 1) ++ [m' + 1] from List.range_succ]
          simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
        rw [hFlat] at h2
        apply Exists.intro
        apply runsTo_trans h1
        apply t0_rt_until_cont hact (ip93 193 (by decide)) (by rw [fn93_op_c4 33 (by decide)]; rfl)
          (htb := (by decide : toBool (encodeScriptNum 0) = false))
        exact h2
  -- 4) 194..209: LOAD_T0_PAIR_PK + 4-iter COLSK loop
  let a0 := decodeEF3_24 (shared.extract 144 168)
  let a1 := decodeEF3_24 (shared.extract 168 192)
  let a2 := decodeEF3_24 (shared.extract 192 216)
  let a3 := decodeEF3_24 (shared.extract 216 240)
  let a4 := decodeEF3_24 (shared.extract 240 264)
  let a5 := decodeEF3_24 (shared.extract 264 288)
  let pairsStack := ((List.range nA).map (fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * j))),
    leavesAct.extract (528 * j) (528 * j + 512)])).flatten ++ postPairTail
  let hoisted : List ByteArray :=
    [encodeScriptNum (colsk a5).2.2, encodeScriptNum (colsk a5).2.1, encodeScriptNum (colsk a5).1,
     encodeScriptNum (colsk a4).2.2, encodeScriptNum (colsk a4).2.1, encodeScriptNum (colsk a4).1,
     encodeScriptNum (colsk a3).2.2, encodeScriptNum (colsk a3).2.1, encodeScriptNum (colsk a3).1,
     encodeScriptNum (colsk a2).2.2, encodeScriptNum (colsk a2).2.1, encodeScriptNum (colsk a2).1,
     encodeScriptNum (pack17 a1), encodeScriptNum (pack17 a0)]
  have hHoist : ∃ c, RunsTo c
      { ops := m2v2FnOps_93, ip := 194, codeSep := cs,
        stack := ByteArray.empty :: pairsStack,
        altStack := ByteArray.mk #[0x81] :: alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 209, codeSep := cs,
        stack := hoisted ++ pairsStack,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hPairsLen : ((List.range nA).map (fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * j))),
        leavesAct.extract (528 * j) (528 * j + 512)])).flatten.length = 2 * nA := by
      have h : ∀ l : List Nat, (l.map (fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * j))),
          leavesAct.extract (528 * j) (528 * j + 512)])).flatten.length = 2 * l.length := fun l => by
        induction l with | nil => rfl | cons _ _ ih => simp [ih]; omega
      rw [h, List.length_range]
    have hPairsLen2 : pairsStack.length = 2 * nA + 6 := by
      dsimp only [pairsStack]; rw [List.length_append, hPairsLen]; rfl
    have hShPick : pairsStack[pairsStack.length - 2]? = some shared := by
      rw [hPairsLen2]; dsimp only [pairsStack]
      rw [List.getElem?_append_right (by omega), hPairsLen]
      simp [postPairTail, show 2 * nA + 6 - 2 - 2 * nA = 4 by omega]
    have hColIter : ∀ (i : Nat) (remA : ByteArray) (accC : List ByteArray),
        i < 4 → remA = shared.extract (192 + 24 * i) 288 →
        let a := decodeEF3_24 (shared.extract (192 + 24 * i) (192 + 24 * (i + 1)))
        ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 197, codeSep := cs,
            stack := remA :: accC,
            altStack := alt, controlStack := .loop 196 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 207, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (24 * (3 - i)) == 0) = true then 1 else 0) ::
                     shared.extract (192 + 24 * (i + 1)) 288 ::
                     encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: accC,
            altStack := alt, controlStack := .loop 196 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      intro i remA accC hi hrem
      subst hrem
      have hactL : executionIsActive (.loop 196 false :: ctrl) = true := by simp [executionIsActive, hact]
      have hSz : (shared.extract (192 + 24 * i) 288).size = 24 * (4 - i) := by
        rw [ba_size_extract _ (192 + 24 * i) 288 (by omega), hSharedSz]; omega
      have hHd : (shared.extract (192 + 24 * i) 288).extract 0 24 = shared.extract (192 + 24 * i) (192 + 24 * (i + 1)) := by
        have h := ba_extract_extract shared (192 + 24 * i) 288 0 24 (by omega) (by omega)
        rw [Nat.zero_add, Nat.add_zero, show 192 + 24 * i + 24 = 192 + 24 * (i + 1) by omega] at h; exact h
      have hTl : (shared.extract (192 + 24 * i) 288).extract 24 (shared.extract (192 + 24 * i) 288).size =
          shared.extract (192 + 24 * (i + 1)) 288 := by
        rw [hSz]
        have h := ba_extract_extract shared (192 + 24 * i) 288 24 (24 * (3 - i)) (by omega) (by omega)
        rw [show 24 + 24 * (3 - i) = 24 * (4 - i) by omega,
            show 192 + 24 * i + 24 = 192 + 24 * (i + 1) by omega,
            show 192 + 24 * (i + 1) + 24 * (3 - i) = 288 by omega] at h; exact h
      have hACan : (decodeEF3_24 (shared.extract (192 + 24 * i) (192 + 24 * (i + 1)))).canonical := by
        have h := hAlpCan (i + 2) (by omega)
        rw [show 144 + 24 * (i + 2) = 192 + 24 * i by omega,
            show 144 + 24 * (i + 2 + 1) = 192 + 24 * (i + 1) by omega] at h
        exact h
      apply Exists.intro
      apply rt_push (.direct 1) _ hcfg hactL (ip93 197 (by decide)) (by rw [fn93_op_c4 37 (by decide)]; rfl) (by decide) (by decide)
      rw [t0_enc_24]
      apply rt_split hcfg hactL (ip93 198 (by decide)) (by rw [fn93_op_c4 38 (by decide)]; rfl)
        (fitsNum_small 24 (by decide)) (by omega)
      rw [hHd, hTl]
      apply rt_toAlt hactL (ip93 199 (by decide)) (by rw [fn93_op_c4 39 (by decide)]; rfl)
      apply rt_push (.direct 1) _ hcfg hactL (ip93 200 (by decide)) (by rw [fn93_op_c5 0 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn61_UNP_EF hactL (ip93 201 (by decide)) (by rw [fn93_op_c5 1 (by decide)]; rfl) hlk16 decode_m2v2FnBody_61
        ⟨hcfg, rfl, rfl, rfl, _, _, by rw [ba_size_extract _ (192 + 24 * i) (192 + 24 * (i + 1)) (by omega), hSharedSz]; omega, hACan, rfl, rfl⟩
      apply rt_smallInt 7 hactL (ip93 202 (by decide)) (by rw [fn93_op_c5 2 (by decide)]; rfl)
      rw [t0_enc_small7]
      apply rt_invoke cert_m2v2_fn53_COLSK hactL (ip93 203 (by decide)) (by rw [fn93_op_c5 3 (by decide)]; rfl) hlk07 decode_m2v2FnBody_53
        ⟨hcfg, rfl, rfl, rfl, _, _, hACan, rfl, rfl⟩
      apply rt_fromAlt hactL (ip93 204 (by decide)) (by rw [fn93_op_c5 4 (by decide)]; rfl)
      apply rt_size hactL (ip93 205 (by decide)) (by rw [fn93_op_c5 5 (by decide)]; rfl)
      have hTlSz : (shared.extract (192 + 24 * (i + 1)) 288).data.size = 24 * (3 - i) := by
        change (shared.extract (192 + 24 * (i + 1)) 288).size = 24 * (3 - i)
        rw [ba_size_extract _ (192 + 24 * (i + 1)) 288 (by omega), hSharedSz]; omega
      rw [hTlSz]
      apply rt_not hcfg hactL (ip93 206 (by decide)) (by rw [fn93_op_c5 6 (by decide)]; rfl)
        (fitsNum_small (24 * (3 - i)) (by omega))
      exact runsTo_refl _
    obtain ⟨ci0, hi0⟩ := hColIter 0 _ (encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: pairsStack) (by decide) rfl
    obtain ⟨ci1, hi1⟩ := hColIter 1 _ _ (by decide) rfl
    obtain ⟨ci2, hi2⟩ := hColIter 2 _ _ (by decide) rfl
    obtain ⟨ci3, hi3⟩ := hColIter 3 _ _ (by decide) rfl
    apply Exists.intro
    apply rt_push (.direct 1) _ hcfg hact (ip93 194 (by decide)) (by rw [fn93_op_c4 34 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn31_LOAD_T0_PAIR_PK hact (ip93 195 (by decide)) (by rw [fn93_op_c4 35 (by decide)]; rfl) hlkB3 decode_m2v2FnBody_31
      ⟨hcfg, htbl, rfl, rfl, ByteArray.empty, ByteArray.mk #[0x81], shared, pairsStack, alt,
       by rw [hPairsLen2]; omega, by rw [hPairsLen2]; omega,
       hShPick, by omega, hAlpCan 0 (by decide), hAlpCan 1 (by decide), rfl, rfl, rfl, rfl⟩
    apply t0_rt_begin hact (ip93 196 (by decide)) (by rw [fn93_op_c4 36 (by decide)]; rfl)
    apply runsTo_trans hi0
    apply t0_rt_until_cont hact (ip93 207 (by decide)) (by rw [fn93_op_c5 7 (by decide)]; rfl) (by decide)
    apply runsTo_trans hi1
    apply t0_rt_until_cont hact (ip93 207 (by decide)) (by rw [fn93_op_c5 7 (by decide)]; rfl) (by decide)
    apply runsTo_trans hi2
    apply t0_rt_until_cont hact (ip93 207 (by decide)) (by rw [fn93_op_c5 7 (by decide)]; rfl) (by decide)
    apply runsTo_trans hi3
    apply t0_rt_until_exit hact (ip93 207 (by decide)) (by rw [fn93_op_c5 7 (by decide)]; rfl) toBool_one_true
    apply rt_drop hact (ip93 208 (by decide)) (by rw [fn93_op_c5 8 (by decide)]; rfl)
    exact runsTo_refl _
  -- 5) 209..227: FOLD_T0_BASE_K6 + CANON17 loop (`nA` iterations)
  have hFoldLoop : ∀ (k off : Nat) (accF : List ByteArray),
      1 ≤ k → off + k = nA →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 212, codeSep := cs,
          stack := hoisted ++ (((List.range k).map (fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * (off + j)))),
            leavesAct.extract (528 * (off + j)) (528 * (off + j) + 512)])).flatten ++ postPairTail),
          altStack := accF, controlStack := .loop 211 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 227, codeSep := cs,
          stack := hoisted ++ postPairTail,
          altStack := ((List.range k).map (fun j =>
            encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5
              (leavesAct.extract (528 * (off + j)) (528 * (off + j) + 512))
              (m2v2T0Ybi (readU32LE qA (4 * (off + j)))))))).reverse ++ accF,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ m ih =>
      intro off accF _ hoff
      have hactL : executionIsActive (.loop 211 false :: ctrl) = true := by simp [executionIsActive, hact]
      let ybi := m2v2T0Ybi (readU32LE qA (4 * off))
      let leaf := leavesAct.extract (528 * off) (528 * off + 512)
      let tailPairs := ((List.range m).map (fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * (off + 1 + j)))),
        leavesAct.extract (528 * (off + 1 + j)) (528 * (off + 1 + j) + 512)])).flatten ++ postPairTail
      have hSplit : ((List.range (m + 1)).map (fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * (off + j)))),
          leavesAct.extract (528 * (off + j)) (528 * (off + j) + 512)])).flatten ++ postPairTail =
          encodeScriptNum ybi :: leaf :: tailPairs := by
        rw [show List.range (m + 1) = 0 :: (List.range m).map Nat.succ from List.range_succ_eq_map]
        simp only [List.map_cons, List.map_map, List.flatten_cons, List.cons_append, List.nil_append, Nat.add_zero]
        have hmap : List.map ((fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * (off + j)))),
            leavesAct.extract (528 * (off + j)) (528 * (off + j) + 512)]) ∘ Nat.succ) (List.range m) =
            List.map (fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * (off + 1 + j)))),
            leavesAct.extract (528 * (off + 1 + j)) (528 * (off + 1 + j) + 512)]) (List.range m) := by
          apply List.map_congr_left; intro j _; simp only [Function.comp]; rw [show off + j.succ = off + 1 + j by omega]
        rw [hmap]
      rw [hSplit]
      have hLeafSz : leaf.size = 512 := by
        rw [ba_size_extract _ (528 * off) (528 * off + 512) (by omega), hLvSz]; omega
      have hLeafC : ∀ j < 64, FpCanon (readU64LE leaf (8 * j)) := hLeafCan off (by omega)
      have ha0C := hAlpCan 0 (by decide)
      have ha1C := hAlpCan 1 (by decide)
      have ha2C := hAlpCan 2 (by decide)
      have ha3C := hAlpCan 3 (by decide)
      have ha4C := hAlpCan 4 (by decide)
      have ha5C := hAlpCan 5 (by decide)
      have hpbF : PackedBound (128 * 256 ^ 16) (foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 leaf ybi).1 :=
        t0_pb_mono (foldT0BaseK6Spec_packedBound a0 a1 a2 a3 a4 a5 leaf ybi ha2C ha3C ha4C ha5C hLeafSz hLeafC) (by decide)
      have hunpF : unpack17 (foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 leaf ybi).1 =
          foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 leaf ybi :=
        unpack17_foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 leaf ybi ha2C ha3C ha4C ha5C hLeafSz hLeafC
      have hRoll1 : removeAt 15 (hoisted ++ encodeScriptNum ybi :: leaf :: tailPairs) =
          some (leaf, hoisted ++ encodeScriptNum ybi :: tailPairs) := rfl
      have hRoll2 : removeAt 15 (leaf :: (hoisted ++ encodeScriptNum ybi :: tailPairs)) =
          some (encodeScriptNum ybi, leaf :: (hoisted ++ tailPairs)) := rfl
      have hOne : ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 212, codeSep := cs,
            stack := hoisted ++ encodeScriptNum ybi :: leaf :: tailPairs,
            altStack := accF, controlStack := .loop 211 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 221, codeSep := cs,
            stack := hoisted ++ tailPairs,
            altStack := encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 leaf ybi)) :: accF,
            controlStack := .loop 211 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply Exists.intro
        apply rt_smallInt 15 hactL (ip93 212 (by decide)) (by rw [fn93_op_c5 12 (by decide)]; rfl)
        apply rt_roll hcfg hactL (ip93 213 (by decide)) (by rw [fn93_op_c5 13 (by decide)]; rfl) (fitsNum_small 15 (by decide)) hRoll1
        apply rt_smallInt 15 hactL (ip93 214 (by decide)) (by rw [fn93_op_c5 14 (by decide)]; rfl)
        apply rt_roll hcfg hactL (ip93 215 (by decide)) (by rw [fn93_op_c5 15 (by decide)]; rfl) (fitsNum_small 15 (by decide)) hRoll2
        apply rt_push (.direct 1) _ hcfg hactL (ip93 216 (by decide)) (by rw [fn93_op_c5 16 (by decide)]; rfl) (by decide) (by decide)
        apply rt_invoke cert_m2v2_fn82_FOLD_T0_BASE_K6 hactL (ip93 217 (by decide)) (by rw [fn93_op_c5 17 (by decide)]; rfl) hlk2F decode_m2v2FnBody_82
          ⟨hcfg, htbl, rfl, rfl, rfl, a0, a1, a2, a3, a4, a5, leaf, ybi, tailPairs,
           ha0C, ha1C, ha2C, ha3C, ha4C, ha5C, hLeafSz, hLeafC, t0_fpCanon_mod _, rfl, rfl⟩
        apply rt_smallInt 1 hactL (ip93 218 (by decide)) (by rw [fn93_op_c5 18 (by decide)]; rfl)
        rw [t0_enc_small1]
        apply rt_invoke cert_m2v2_fn47_CANON17_pb hactL (ip93 219 (by decide)) (by rw [fn93_op_c5 19 (by decide)]; rfl) hlk01 decode_m2v2FnBody_47
          ⟨hcfg, rfl, rfl, rfl, _, hoisted ++ tailPairs, hpbF, rfl, rfl⟩
        rw [hunpF]
        apply rt_toAlt hactL (ip93 220 (by decide)) (by rw [fn93_op_c5 20 (by decide)]; rfl)
        exact runsTo_refl _
      obtain ⟨c1, h1⟩ := hOne
      cases m with
      | zero =>
        have hPick14 : (hoisted ++ tailPairs)[14]? = some ByteArray.empty := rfl
        have hEnd : ∃ c, RunsTo c
            { ops := m2v2FnOps_93, ip := 221, codeSep := cs,
              stack := hoisted ++ tailPairs,
              altStack := encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 leaf ybi)) :: accF,
              controlStack := .loop 211 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := m2v2FnOps_93, ip := 227, codeSep := cs,
              stack := hoisted ++ postPairTail,
              altStack := encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 leaf ybi)) :: accF,
              controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
          apply Exists.intro
          apply rt_smallInt 14 hactL (ip93 221 (by decide)) (by rw [fn93_op_c5 21 (by decide)]; rfl)
          apply rt_pick hcfg hactL (ip93 222 (by decide)) (by rw [fn93_op_c5 22 (by decide)]; rfl) (fitsNum_small 14 (by decide)) hPick14
          apply rt_size hactL (ip93 223 (by decide)) (by rw [fn93_op_c5 23 (by decide)]; rfl)
          apply rt_nip hactL (ip93 224 (by decide)) (by rw [fn93_op_c5 24 (by decide)]; rfl)
          apply rt_not hcfg hactL (ip93 225 (by decide)) (by rw [fn93_op_c5 25 (by decide)]; rfl) (fitsNum_small 0 (by decide))
          apply t0_rt_until_exit hact (ip93 226 (by decide)) (by rw [fn93_op_c5 26 (by decide)]; rfl)
            (by rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = 1 by decide]; exact toBool_one_true)
          exact runsTo_refl _
        obtain ⟨c2, h2⟩ := hEnd
        have hRes := runsTo_trans h1 h2
        simpa [List.range_succ, tailPairs] using ⟨c1 + c2, hRes⟩
      | succ m' =>
        let ybiNext := m2v2T0Ybi (readU32LE qA (4 * (off + 1)))
        have hPick14 : (hoisted ++ tailPairs)[14]? = some (encodeScriptNum ybiNext) := by
          dsimp only [tailPairs]
          rw [show List.range (m' + 1) = 0 :: (List.range m').map Nat.succ from List.range_succ_eq_map]
          simp [hoisted, ybiNext]
        have hSzNe0 : (encodeScriptNum ybiNext).data.size ≠ 0 := t0_pos_size_ne_zero ybiNext (t0_ybi_pos _)
        have hSzFits : FitsNum (Int.ofNat (encodeScriptNum ybiNext).data.size) :=
          t0_fpCanon_encSize_fits ybiNext (t0_fpCanon_mod _)
        have hCont : ∃ c, RunsTo c
            { ops := m2v2FnOps_93, ip := 221, codeSep := cs,
              stack := hoisted ++ tailPairs,
              altStack := encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 leaf ybi)) :: accF,
              controlStack := .loop 211 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := m2v2FnOps_93, ip := 212, codeSep := cs,
              stack := hoisted ++ tailPairs,
              altStack := encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 leaf ybi)) :: accF,
              controlStack := .loop 211 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
          apply Exists.intro
          apply rt_smallInt 14 hactL (ip93 221 (by decide)) (by rw [fn93_op_c5 21 (by decide)]; rfl)
          apply rt_pick hcfg hactL (ip93 222 (by decide)) (by rw [fn93_op_c5 22 (by decide)]; rfl) (fitsNum_small 14 (by decide)) hPick14
          apply rt_size hactL (ip93 223 (by decide)) (by rw [fn93_op_c5 23 (by decide)]; rfl)
          apply rt_nip hactL (ip93 224 (by decide)) (by rw [fn93_op_c5 24 (by decide)]; rfl)
          apply rt_not hcfg hactL (ip93 225 (by decide)) (by rw [fn93_op_c5 25 (by decide)]; rfl) hSzFits
          have hne0 : (Int.ofNat (encodeScriptNum ybiNext).data.size == 0) = false :=
            beq_false_of_ne (fun h => hSzNe0 (Int.ofNat.inj h))
          rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
          apply t0_rt_until_cont hact (ip93 226 (by decide)) (by rw [fn93_op_c5 26 (by decide)]; rfl) (by decide)
          exact runsTo_refl _
        obtain ⟨c2, h2⟩ := hCont
        obtain ⟨c3, h3⟩ := ih (off + 1) (encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 leaf ybi)) :: accF) (by omega) (by omega)
        have hRev : ((List.range (m' + 1)).map (fun j => encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5
            (leavesAct.extract (528 * (off + 1 + j)) (528 * (off + 1 + j) + 512)) (m2v2T0Ybi (readU32LE qA (4 * (off + 1 + j)))))))).reverse ++
            encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 leaf ybi)) :: accF =
            ((List.range (m' + 2)).map (fun j => encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5
            (leavesAct.extract (528 * (off + j)) (528 * (off + j) + 512)) (m2v2T0Ybi (readU32LE qA (4 * (off + j)))))))).reverse ++ accF := by
          rw [show List.range (m' + 2) = 0 :: (List.range (m' + 1)).map Nat.succ from List.range_succ_eq_map]
          simp only [List.map_cons, List.map_map, List.reverse_cons, List.append_assoc, List.singleton_append, Nat.add_zero]
          have hmap : List.map (fun j => encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5
              (leavesAct.extract (528 * (off + 1 + j)) (528 * (off + 1 + j) + 512)) (m2v2T0Ybi (readU32LE qA (4 * (off + 1 + j))))))) (List.range (m' + 1)) =
              List.map ((fun j => encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5
              (leavesAct.extract (528 * (off + j)) (528 * (off + j) + 512)) (m2v2T0Ybi (readU32LE qA (4 * (off + j))))))) ∘ Nat.succ) (List.range (m' + 1)) := by
            apply List.map_congr_left; intro j _; simp only [Function.comp]; rw [show off + j.succ = off + 1 + j by omega]
          rw [hmap]
        rw [hRev] at h3
        exact ⟨c1 + c2 + c3, runsTo_trans (runsTo_trans h1 h2) h3⟩
  -- 6) 227..243: drop 15 items (hoisted ++ [empty]) and pop `fs` from altStack
  let altF := ((List.range nA).map (fun j => encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5
    (leavesAct.extract (528 * j) (528 * j + 512)) (m2v2T0Ybi (readU32LE qA (4 * j))))))).reverse ++ (ByteArray.mk #[0x81] :: alt)
  have hDrop15 : ∀ (k : Nat) (xs rest : List ByteArray),
      1 ≤ k → k ≤ 15 → xs.length = k →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 229, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat k) :: (xs ++ rest),
          altStack := altF,
          controlStack := .loop 228 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 235, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 0) :: rest,
          altStack := altF,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ m ih =>
      intro xs rest _ hmLe hxsLen
      cases xs with
      | nil => simp at hxsLen
      | cons x xs' =>
        have hactL : executionIsActive (.loop 228 false :: ctrl) = true := by simp [executionIsActive, hact]
        have hOne : ∃ c, RunsTo c
            { ops := m2v2FnOps_93, ip := 229, codeSep := cs,
              stack := encodeScriptNum (Int.ofNat (m + 1)) :: x :: (xs' ++ rest),
              altStack := altF, controlStack := .loop 228 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := m2v2FnOps_93, ip := 234, codeSep := cs,
              stack := encodeScriptNum (if (Int.ofNat m == 0) = true then 1 else 0) :: encodeScriptNum (Int.ofNat m) :: (xs' ++ rest),
              altStack := altF, controlStack := .loop 228 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
          apply Exists.intro
          apply rt_swap hactL (ip93 229 (by decide)) (by rw [fn93_op_c5 29 (by decide)]; rfl)
          apply rt_drop hactL (ip93 230 (by decide)) (by rw [fn93_op_c5 30 (by decide)]; rfl)
          apply rt_1sub hcfg hactL (ip93 231 (by decide)) (by rw [fn93_op_c5 31 (by decide)]; rfl)
            (fitsNum_small (m + 1) (by omega))
            (by rw [t0_ofNat_1sub]; exact fitsNum_small m (by omega))
          rw [t0_ofNat_1sub]
          apply rt_dup hactL (ip93 232 (by decide)) (by rw [fn93_op_c5 32 (by decide)]; rfl)
          apply rt_not hcfg hactL (ip93 233 (by decide)) (by rw [fn93_op_c5 33 (by decide)]; rfl) (fitsNum_small m (by omega))
          exact runsTo_refl _
        obtain ⟨c1, h1⟩ := hOne
        cases m with
        | zero =>
          cases xs' with
          | nil =>
            rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = Int.ofNat 1 by decide] at h1
            apply Exists.intro
            apply runsTo_trans h1
            apply t0_rt_until_exit hact (ip93 234 (by decide)) (by rw [fn93_op_c5 34 (by decide)]; rfl) toBool_one_true
            exact runsTo_refl _
          | cons _ _ => simp at hxsLen
        | succ m' =>
          have hne : (Int.ofNat (m' + 1) == 0) = false := beq_false_of_ne (by simp; omega)
          rw [hne] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
          obtain ⟨c2, h2⟩ := ih xs' rest (by omega) (by omega) (by simp at hxsLen; omega)
          apply Exists.intro
          apply runsTo_trans h1
          apply t0_rt_until_cont hact (ip93 234 (by decide)) (by rw [fn93_op_c5 34 (by decide)]; rfl)
            (htb := (by decide : toBool (encodeScriptNum 0) = false))
          exact h2
  have hPopAlt : ∀ (items acc : List ByteArray),
      (∀ b ∈ items, ∃ e : EF3, e.canonical ∧ b = encodeScriptNum (pack17 e)) →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 237, codeSep := cs,
          stack := acc,
          altStack := items ++ (ByteArray.mk #[0x81] :: alt),
          controlStack := .loop 236 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 242, codeSep := cs,
          stack := ByteArray.mk #[0x81] :: (items.reverse ++ acc),
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro items
    induction items with
    | nil =>
      intro acc _
      have hactL : executionIsActive (.loop 236 false :: ctrl) = true := by simp [executionIsActive, hact]
      apply Exists.intro
      apply rt_fromAlt hactL (ip93 237 (by decide)) (by rw [fn93_op_c5 37 (by decide)]; rfl)
      apply rt_dup hactL (ip93 238 (by decide)) (by rw [fn93_op_c5 38 (by decide)]; rfl)
      apply rt_push .op0 ByteArray.empty hcfg hactL (ip93 239 (by decide)) (by rw [fn93_op_c5 39 (by decide)]; rfl) (by decide) (by decide)
      rw [t0_enc_0, t0_enc_neg1]
      apply rt_lt hcfg hactL (ip93 240 (by decide)) (by rw [fn93_op_c6 0 (by decide)]; rfl)
        (fitsNum_of_natAbs_lt (-1) 1 (by decide) (by decide)) (fitsNum_small 0 (by decide))
      rw [show decide ((-1 : Int) < Int.ofNat 0) = true by decide]
      apply t0_rt_until_exit hact (ip93 241 (by decide)) (by rw [fn93_op_c6 1 (by decide)]; rfl) rfl
      exact runsTo_refl _
    | cons b bs ih =>
      intro acc hItems
      rcases hItems b (by simp) with ⟨e, heC, rfl⟩
      have hactL : executionIsActive (.loop 236 false :: ctrl) = true := by simp [executionIsActive, hact]
      have hOne : ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 237, codeSep := cs,
            stack := acc,
            altStack := encodeScriptNum (pack17 e) :: (bs ++ (ByteArray.mk #[0x81] :: alt)),
            controlStack := .loop 236 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 237, codeSep := cs,
            stack := encodeScriptNum (pack17 e) :: acc,
            altStack := bs ++ (ByteArray.mk #[0x81] :: alt),
            controlStack := .loop 236 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply Exists.intro
        apply rt_fromAlt hactL (ip93 237 (by decide)) (by rw [fn93_op_c5 37 (by decide)]; rfl)
        apply rt_dup hactL (ip93 238 (by decide)) (by rw [fn93_op_c5 38 (by decide)]; rfl)
        apply rt_push .op0 ByteArray.empty hcfg hactL (ip93 239 (by decide)) (by rw [fn93_op_c5 39 (by decide)]; rfl) (by decide) (by decide)
        rw [t0_enc_0]
        apply rt_lt hcfg hactL (ip93 240 (by decide)) (by rw [fn93_op_c6 0 (by decide)]; rfl)
          (t0_pack17_fits e heC) (fitsNum_small 0 (by decide))
        have hGe0 := t0_pack17_nonneg e heC
        rw [show decide (pack17 e < Int.ofNat 0) = false from decide_eq_false (by change ¬ (pack17 e < 0); omega)]
        apply t0_rt_until_cont hact (ip93 241 (by decide)) (by rw [fn93_op_c6 1 (by decide)]; rfl) rfl
        exact runsTo_refl _
      obtain ⟨c1, h1⟩ := hOne
      obtain ⟨c2, h2⟩ := ih (encodeScriptNum (pack17 e) :: acc) (fun x hx => hItems x (by simp [hx]))
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ⟨c1 + c2, runsTo_trans h1 h2⟩
  -- Stitch Phase 2 together!
  obtain ⟨cy, hy⟩ := hYbiStep nA 0 (ByteArray.mk #[0x81] :: alt) hnALo (by omega)
  rw [Nat.mul_zero, ← hQASz, t0_ba_extract_full] at hy
  simp only [Nat.zero_add] at hy
  obtain ⟨cu, hu⟩ := hUStep nA 0 ByteArray.empty (((List.range nA).map (fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qA (4 * j))))).reverse ++ (ByteArray.mk #[0x81] :: alt))
    hnALo (by omega) rfl
  rw [Nat.mul_zero, ← hQASz, t0_ba_extract_full, t0_ba_empty_append] at hu
  simp only [Nat.zero_add] at hu
  obtain ⟨cp, hp⟩ := hPairLoop nA postPairTail hnALo (Nat.le_refl _)
  rw [← hLvSz, t0_ba_extract_full] at hp
  obtain ⟨ch, hh⟩ := hHoist
  obtain ⟨cf, hf⟩ := hFoldLoop nA 0 (ByteArray.mk #[0x81] :: alt) hnALo (by omega)
  simp only [Nat.zero_add] at hf
  obtain ⟨cd, hd⟩ := hDrop15 15 (hoisted ++ [ByteArray.empty]) [uBuf, encodeScriptNum (Int.ofNat nA), mults, shared, out4]
    (by decide) (by decide) rfl
  obtain ⟨cpop, hpop⟩ := hPopAlt
    (((List.range nA).map (fun j => encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5
      (leavesAct.extract (528 * j) (528 * j + 512)) (m2v2T0Ybi (readU32LE qA (4 * j))))))).reverse)
    [uBuf, encodeScriptNum (Int.ofNat nA), mults, shared, out4]
    (by
      intro b hb
      rw [List.mem_reverse, List.mem_map] at hb
      rcases hb with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      refine ⟨_, ?_, rfl⟩
      rw [← unpack17_foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 (leavesAct.extract (528 * j) (528 * j + 512)) (m2v2T0Ybi (readU32LE qA (4 * j)))
        (hAlpCan 2 (by decide)) (hAlpCan 3 (by decide)) (hAlpCan 4 (by decide)) (hAlpCan 5 (by decide))
        (by rw [ba_size_extract _ (528 * j) (528 * j + 512) (by omega), hLvSz]; omega) (hLeafCan j hj)]
      unfold unpack17; exact ⟨t0_fpCanon_mod _, t0_fpCanon_mod _, t0_fpCanon_mod _⟩)
  rw [List.reverse_reverse] at hpop
  apply Exists.intro
  apply rt_push (.direct 1) _ hcfg hact (ip93 92 (by decide)) (by rw [fn93_op_c2 12 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn6_INIT_POW_TABLE hact (ip93 93 (by decide)) (by rw [fn93_op_c2 13 (by decide)]; rfl) hlk9A decode_m2v2FnBody_6
    ⟨hcfg, htbl, rfl, rfl, leavesAct, qA, [encodeScriptNum (Int.ofNat nA), mults, shared, out4], rfl, rfl, rfl⟩
  rw [hW24Eq]
  apply t0_rt_begin hact (ip93 94 (by decide)) (by rw [fn93_op_c2 14 (by decide)]; rfl)
  apply runsTo_trans hy
  apply rt_drop hact (ip93 113 (by decide)) (by rw [fn93_op_c2 33 (by decide)]; rfl)
  apply rt_push .op0 ByteArray.empty hcfg hact (ip93 114 (by decide)) (by rw [fn93_op_c2 34 (by decide)]; rfl) (by decide) (by decide)
  apply rt_toAlt hact (ip93 115 (by decide)) (by rw [fn93_op_c2 35 (by decide)]; rfl)
  apply rt_smallInt 7 hact (ip93 116 (by decide)) (by rw [fn93_op_c2 36 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip93 117 (by decide)) (by rw [fn93_op_c2 37 (by decide)]; rfl) (fitsNum_small 7 (by decide)) rfl
  apply t0_rt_begin hact (ip93 118 (by decide)) (by rw [fn93_op_c2 38 (by decide)]; rfl)
  apply runsTo_trans hu
  apply rt_drop hact (ip93 171 (by decide)) (by rw [fn93_op_c4 11 (by decide)]; rfl)
  apply rt_2drop hact (ip93 172 (by decide)) (by rw [fn93_op_c4 12 (by decide)]; rfl)
  apply rt_2drop hact (ip93 173 (by decide)) (by rw [fn93_op_c4 13 (by decide)]; rfl)
  apply rt_2drop hact (ip93 174 (by decide)) (by rw [fn93_op_c4 14 (by decide)]; rfl)
  apply rt_fromAlt hact (ip93 175 (by decide)) (by rw [fn93_op_c4 15 (by decide)]; rfl)
  apply rt_rot hact (ip93 176 (by decide)) (by rw [fn93_op_c4 16 (by decide)]; rfl)
  apply rt_drop hact (ip93 177 (by decide)) (by rw [fn93_op_c4 17 (by decide)]; rfl)
  apply rt_swap hact (ip93 178 (by decide)) (by rw [fn93_op_c4 18 (by decide)]; rfl)
  apply rt_push .op0 ByteArray.empty hcfg hact (ip93 179 (by decide)) (by rw [fn93_op_c4 19 (by decide)]; rfl) (by decide) (by decide)
  apply rt_swap hact (ip93 180 (by decide)) (by rw [fn93_op_c4 20 (by decide)]; rfl)
  apply t0_rt_begin hact (ip93 181 (by decide)) (by rw [fn93_op_c4 21 (by decide)]; rfl)
  apply runsTo_trans hp
  apply runsTo_trans hh
  apply rt_op1Negate hact (ip93 209 (by decide)) (by rw [fn93_op_c5 9 (by decide)]; rfl)
  apply rt_toAlt hact (ip93 210 (by decide)) (by rw [fn93_op_c5 10 (by decide)]; rfl)
  apply t0_rt_begin hact (ip93 211 (by decide)) (by rw [fn93_op_c5 11 (by decide)]; rfl)
  have hf' : RunsTo cf
      { ops := m2v2FnOps_93, ip := 212, codeSep := cs,
        stack := hoisted ++ pairsStack,
        altStack := ByteArray.mk #[0x81] :: alt, controlStack := .loop 211 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 227, codeSep := cs,
        stack := hoisted ++ postPairTail,
        altStack := ((List.range nA).map (fun j => encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5
          (leavesAct.extract (528 * j) (528 * j + 512)) (m2v2T0Ybi (readU32LE qA (4 * j))))))).reverse ++ (ByteArray.mk #[0x81] :: alt),
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    simpa [pairsStack] using hf
  apply runsTo_trans hf'
  apply rt_smallInt 15 hact (ip93 227 (by decide)) (by rw [fn93_op_c5 27 (by decide)]; rfl)
  apply t0_rt_begin hact (ip93 228 (by decide)) (by rw [fn93_op_c5 28 (by decide)]; rfl)
  have hd' : RunsTo cd
      { ops := m2v2FnOps_93, ip := 229, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 15) :: (hoisted ++ postPairTail),
        altStack := altF, controlStack := .loop 228 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 235, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 0) :: [uBuf, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
        altStack := altF, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    simpa [postPairTail, List.append_assoc] using hd
  apply runsTo_trans hd'
  apply rt_drop hact (ip93 235 (by decide)) (by rw [fn93_op_c5 35 (by decide)]; rfl)
  apply t0_rt_begin hact (ip93 236 (by decide)) (by rw [fn93_op_c5 36 (by decide)]; rfl)
  apply runsTo_trans hpop
  apply rt_drop hact (ip93 242 (by decide)) (by rw [fn93_op_c6 2 (by decide)]; rfl)
  exact runsTo_refl _

/-- Phase 3 of IN 4 (`ip = 243..293`): `EQ2_QUAD_TABLE`, `EQ_POW_QUAD_LOOP` over `uBuf`,
    drop 24 table items, and pop `[pk(w_0), ..., pk(w_{nA-1})]` from `altStack`. -/
theorem fn93_t0a_phase3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (nA : Nat) (qA mults shared out4 : ByteArray) (fs alt : List ByteArray)
    (hnALo : 1 ≤ nA) (hnAHi : nA ≤ 11) (hFsLen : fs.length = nA)
    (hSharedSz : shared.size = 1151)
    (hZsCan : ∀ i < 6, (decodeEF3_24 ((shared.extract 288 576).extract (48 * i) (48 * i + 24))).canonical ∧
                       (decodeEF3_24 ((shared.extract 288 576).extract (48 * i + 24) (48 * i + 48))).canonical) :
    let uBuf := concatBytes ((List.range nA).map (fun i =>
      ByteArray.mk (encodeNatFixed 9 (m2v2T0U (readU32LE qA (4 * i))).toNat).toArray))
    let entries := quadTableEntries (shared.extract 288 576) 6
    let ws := (List.range nA).map (fun i =>
      encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U (readU32LE qA (4 * i))))))
    ∃ c, RunsTo c
      { ops := m2v2FnOps_93, ip := 243, codeSep := cs,
        stack := fs ++ [uBuf, encodeScriptNum (Int.ofNat nA), mults, shared, out4],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 293, codeSep := cs,
        stack := ws ++ (fs ++ [uBuf, encodeScriptNum (Int.ofNat nA), mults, shared, out4]),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let uBuf := concatBytes ((List.range nA).map (fun i =>
    ByteArray.mk (encodeNatFixed 9 (m2v2T0U (readU32LE qA (4 * i))).toNat).toArray))
  let tail5 := [uBuf, encodeScriptNum (Int.ofNat nA), mults, shared, out4]
  let entries := quadTableEntries (shared.extract 288 576) 6
  have hlk9E := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_10
  have hlk28 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_77
  have hlk2C := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_79
  have hEntLen : entries.length = 6 := by simp [entries, quadTableEntries]
  have hEntCan : ∀ e ∈ entries, e.1.canonical ∧ e.2.1.canonical ∧ e.2.2.1.canonical ∧ e.2.2.2.canonical := by
    intro e he
    simp only [entries, quadTableEntries, List.mem_reverse, List.mem_map] at he
    rcases he with ⟨i, _, rfl⟩; exact quadEqCoeffs_canonical _ _
  have hQtsLen : (quadTableStack entries).length = 24 := by
    have h : ∀ l, (quadTableStack l).length = 4 * l.length := fun l => by
      induction l with | nil => rfl | cons e r ih => rcases e with ⟨c0,c1,c2,c3⟩; simp [quadTableStack, ih]; omega
    rw [h, hEntLen]
  have hUBufChunk : ∀ (k off : Nat), off + k = nA →
      (concatBytes ((List.range k).map (fun j =>
        ByteArray.mk (encodeNatFixed 9 (m2v2T0U (readU32LE qA (4 * (off + j)))).toNat).toArray))).size = 9 * k := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro off hoff
      rw [show List.range (m + 1) = 0 :: (List.range m).map Nat.succ from List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, concatBytes, t0_ba_size_append, Nat.add_zero]
      have h0 : (ByteArray.mk (encodeNatFixed 9 (m2v2T0U (readU32LE qA (4 * off))).toNat).toArray).size = 9 := by
        change (encodeNatFixed 9 _).toArray.size = 9; rw [List.size_toArray, encodeNatFixed_length]
      have h1 := ih (off + 1) (by omega)
      have heq : (List.map ((fun j => ByteArray.mk (encodeNatFixed 9 (m2v2T0U (readU32LE qA (4 * (off + j)))).toNat).toArray) ∘ Nat.succ) (List.range m)) =
          (List.range m).map (fun j => ByteArray.mk (encodeNatFixed 9 (m2v2T0U (readU32LE qA (4 * (off + 1 + j)))).toNat).toArray) := by
        apply List.map_congr_left; intro j _; simp only [Function.comp]; rw [show off + j.succ = off + 1 + j by omega]
      rw [heq]
      omega
  have hEqLoop : ∀ (k off : Nat) (accW : List ByteArray),
      1 ≤ k → off + k = nA →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 259, codeSep := cs,
          stack := concatBytes ((List.range k).map (fun j =>
            ByteArray.mk (encodeNatFixed 9 (m2v2T0U (readU32LE qA (4 * (off + j)))).toNat).toArray)) ::
            (quadTableStack entries ++ (fs ++ tail5)),
          altStack := accW, controlStack := .loop 258 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 273, codeSep := cs,
          stack := ByteArray.empty :: (quadTableStack entries ++ (fs ++ tail5)),
          altStack := ((List.range k).map (fun j =>
            encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U (readU32LE qA (4 * (off + j)))))))).reverse ++ accW,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ m ih =>
      intro off accW _ hoff
      have hactL : executionIsActive (.loop 258 false :: ctrl) = true := by simp [executionIsActive, hact]
      let ui := m2v2T0U (readU32LE qA (4 * off))
      let hd9 := ByteArray.mk (encodeNatFixed 9 ui.toNat).toArray
      let tlU := concatBytes ((List.range m).map (fun j =>
        ByteArray.mk (encodeNatFixed 9 (m2v2T0U (readU32LE qA (4 * (off + 1 + j)))).toNat).toArray))
      have hHdSz : hd9.size = 9 := by
        change (encodeNatFixed 9 _).toArray.size = 9; rw [List.size_toArray, encodeNatFixed_length]
      have hTlSz : tlU.size = 9 * m := hUBufChunk m (off + 1) (by omega)
      have hBufSplit : concatBytes ((List.range (m + 1)).map (fun j =>
          ByteArray.mk (encodeNatFixed 9 (m2v2T0U (readU32LE qA (4 * (off + j)))).toNat).toArray)) = hd9 ++ tlU := by
        rw [show List.range (m + 1) = 0 :: (List.range m).map Nat.succ from List.range_succ_eq_map]
        simp only [List.map_cons, List.map_map, concatBytes, Nat.add_zero]
        have hmap : List.map ((fun j => ByteArray.mk (encodeNatFixed 9 (m2v2T0U (readU32LE qA (4 * (off + j)))).toNat).toArray) ∘ Nat.succ) (List.range m) =
            List.map (fun j => ByteArray.mk (encodeNatFixed 9 (m2v2T0U (readU32LE qA (4 * (off + 1 + j)))).toNat).toArray) (List.range m) := by
          apply List.map_congr_left; intro j _; simp only [Function.comp]; rw [show off + j.succ = off + 1 + j by omega]
        rw [hmap]
      rw [hBufSplit]
      have hOne : ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 259, codeSep := cs,
            stack := (hd9 ++ tlU) :: (quadTableStack entries ++ (fs ++ tail5)),
            altStack := accW, controlStack := .loop 258 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 272, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (9 * m) == 0) = true then 1 else 0) ::
                     tlU :: (quadTableStack entries ++ (fs ++ tail5)),
            altStack := encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 ui)) :: accW,
            controlStack := .loop 258 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply Exists.intro
        apply rt_smallInt 9 hactL (ip93 259 (by decide)) (by rw [fn93_op_c6 19 (by decide)]; rfl)
        apply rt_split hcfg hactL (ip93 260 (by decide)) (by rw [fn93_op_c6 20 (by decide)]; rfl)
          (fitsNum_small 9 (by decide)) (by rw [t0_ba_size_append, hHdSz]; omega)
        rw [← hHdSz, t0_ba_extract_append_left, t0_ba_extract_append_right]
        apply rt_toAlt hactL (ip93 261 (by decide)) (by rw [fn93_op_c6 21 (by decide)]; rfl)
        have hDecU : decodeScriptNum hd9 = ui := t0_decodeNum_natFixed9 (t0_fpCanon_mod _)
        apply rt_bin2num hcfg hactL (ip93 262 (by decide)) (by rw [fn93_op_c6 22 (by decide)]; rfl)
          (by change hd9.size ≤ 10000; omega)
          (by rw [hDecU]; exact t0_fitsNum_canon (t0_fpCanon_mod _))
        rw [hDecU]
        apply rt_smallInt 6 hactL (ip93 263 (by decide)) (by rw [fn93_op_c6 23 (by decide)]; rfl)
        apply rt_swap hactL (ip93 264 (by decide)) (by rw [fn93_op_c6 24 (by decide)]; rfl)
        apply rt_push (.direct 1) _ hcfg hactL (ip93 265 (by decide)) (by rw [fn93_op_c6 25 (by decide)]; rfl) (by decide) (by decide)
        apply rt_invoke cert_m2v2_fn79_EQ_POW_QUAD_LOOP hactL (ip93 266 (by decide)) (by rw [fn93_op_c6 26 (by decide)]; rfl) hlk2C decode_m2v2FnBody_79
          ⟨hcfg, htbl, rfl, rfl, ui, 6, entries, fs ++ tail5, t0_fpCanon_mod _, by decide, by omega, by omega, hEntCan, rfl, rfl, rfl⟩
        apply rt_fromAlt hactL (ip93 267 (by decide)) (by rw [fn93_op_c6 27 (by decide)]; rfl)
        apply rt_swap hactL (ip93 268 (by decide)) (by rw [fn93_op_c6 28 (by decide)]; rfl)
        apply rt_toAlt hactL (ip93 269 (by decide)) (by rw [fn93_op_c6 29 (by decide)]; rfl)
        apply rt_size hactL (ip93 270 (by decide)) (by rw [fn93_op_c6 30 (by decide)]; rfl)
        rw [show tlU.data.size = 9 * m from hTlSz]
        apply rt_not hcfg hactL (ip93 271 (by decide)) (by rw [fn93_op_c6 31 (by decide)]; rfl)
          (fitsNum_small (9 * m) (by omega))
        exact runsTo_refl _
      obtain ⟨c1, h1⟩ := hOne
      cases m with
      | zero =>
        rw [show (if (Int.ofNat (9 * 0) == 0) = true then (1 : Int) else 0) = Int.ofNat 1 by decide] at h1
        have hTlEmpty : tlU = ByteArray.empty := rfl
        rw [hTlEmpty] at h1
        apply Exists.intro
        apply runsTo_trans h1
        apply t0_rt_until_exit hact (ip93 272 (by decide)) (by rw [fn93_op_c6 32 (by decide)]; rfl) toBool_one_true
        simpa [List.range_succ] using runsTo_refl _
      | succ m' =>
        have hne : (Int.ofNat (9 * (m' + 1)) == 0) = false := beq_false_of_ne (by simp; omega)
        rw [hne] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨c2, h2⟩ := ih (off + 1) (encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 ui)) :: accW) (by omega) (by omega)
        have hRev : ((List.range (m' + 1)).map (fun j => encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U (readU32LE qA (4 * (off + 1 + j)))))))).reverse ++
            encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 ui)) :: accW =
            ((List.range (m' + 2)).map (fun j => encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U (readU32LE qA (4 * (off + j)))))))).reverse ++ accW := by
          rw [show List.range (m' + 2) = 0 :: (List.range (m' + 1)).map Nat.succ from List.range_succ_eq_map]
          simp only [List.map_cons, List.map_map, List.reverse_cons, List.append_assoc, List.singleton_append, Nat.add_zero]
          have hmap : List.map (fun j => encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U (readU32LE qA (4 * (off + 1 + j))))))) (List.range (m' + 1)) =
              List.map ((fun j => encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U (readU32LE qA (4 * (off + j))))))) ∘ Nat.succ) (List.range (m' + 1)) := by
            apply List.map_congr_left; intro j _; simp only [Function.comp]; rw [show off + j.succ = off + 1 + j by omega]
          rw [hmap]
        rw [hRev] at h2
        apply Exists.intro
        apply runsTo_trans h1
        apply t0_rt_until_cont hact (ip93 272 (by decide)) (by rw [fn93_op_c6 32 (by decide)]; rfl)
          (htb := (by decide : toBool (encodeScriptNum 0) = false))
        exact h2
  have hPopW : ∀ (items acc : List ByteArray),
      (∀ b ∈ items, ∃ e : EF3, e.canonical ∧ b = encodeScriptNum (pack17 e)) →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 287, codeSep := cs,
          stack := acc, altStack := items ++ (ByteArray.mk #[0x81] :: alt),
          controlStack := .loop 286 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 292, codeSep := cs,
          stack := ByteArray.mk #[0x81] :: (items.reverse ++ acc),
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro items
    induction items with
    | nil =>
      intro acc _
      have hactL : executionIsActive (.loop 286 false :: ctrl) = true := by simp [executionIsActive, hact]
      apply Exists.intro
      apply rt_fromAlt hactL (ip93 287 (by decide)) (by rw [fn93_op_c7 7 (by decide)]; rfl)
      apply rt_dup hactL (ip93 288 (by decide)) (by rw [fn93_op_c7 8 (by decide)]; rfl)
      apply rt_push .op0 ByteArray.empty hcfg hactL (ip93 289 (by decide)) (by rw [fn93_op_c7 9 (by decide)]; rfl) (by decide) (by decide)
      rw [t0_enc_0, t0_enc_neg1]
      apply rt_lt hcfg hactL (ip93 290 (by decide)) (by rw [fn93_op_c7 10 (by decide)]; rfl)
        (fitsNum_of_natAbs_lt (-1) 1 (by decide) (by decide)) (fitsNum_small 0 (by decide))
      rw [show decide ((-1 : Int) < Int.ofNat 0) = true by decide]
      apply t0_rt_until_exit hact (ip93 291 (by decide)) (by rw [fn93_op_c7 11 (by decide)]; rfl) rfl
      exact runsTo_refl _
    | cons b bs ih =>
      intro acc hItems
      rcases hItems b (by simp) with ⟨e, heC, rfl⟩
      have hactL : executionIsActive (.loop 286 false :: ctrl) = true := by simp [executionIsActive, hact]
      have hOne : ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 287, codeSep := cs,
            stack := acc, altStack := encodeScriptNum (pack17 e) :: (bs ++ (ByteArray.mk #[0x81] :: alt)),
            controlStack := .loop 286 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 287, codeSep := cs,
            stack := encodeScriptNum (pack17 e) :: acc, altStack := bs ++ (ByteArray.mk #[0x81] :: alt),
            controlStack := .loop 286 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply Exists.intro
        apply rt_fromAlt hactL (ip93 287 (by decide)) (by rw [fn93_op_c7 7 (by decide)]; rfl)
        apply rt_dup hactL (ip93 288 (by decide)) (by rw [fn93_op_c7 8 (by decide)]; rfl)
        apply rt_push .op0 ByteArray.empty hcfg hactL (ip93 289 (by decide)) (by rw [fn93_op_c7 9 (by decide)]; rfl) (by decide) (by decide)
        rw [t0_enc_0]
        apply rt_lt hcfg hactL (ip93 290 (by decide)) (by rw [fn93_op_c7 10 (by decide)]; rfl)
          (t0_pack17_fits e heC) (fitsNum_small 0 (by decide))
        have hGe0 := t0_pack17_nonneg e heC
        rw [show decide (pack17 e < Int.ofNat 0) = false from decide_eq_false (by change ¬ (pack17 e < 0); omega)]
        apply t0_rt_until_cont hact (ip93 291 (by decide)) (by rw [fn93_op_c7 11 (by decide)]; rfl) rfl
        exact runsTo_refl _
      obtain ⟨c1, h1⟩ := hOne
      obtain ⟨c2, h2⟩ := ih (encodeScriptNum (pack17 e) :: acc) (fun x hx => hItems x (by simp [hx]))
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ⟨c1 + c2, runsTo_trans h1 h2⟩
  have hDrop24 : ∀ (qts rest : List ByteArray) (alt0 : List ByteArray),
      qts.length = 24 →
      RunsTo 12
        { ops := m2v2FnOps_93, ip := 274, codeSep := cs,
          stack := qts ++ rest, altStack := alt0, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 286, codeSep := cs,
          stack := rest, altStack := alt0, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro qts rest alt0 hqLen
    rcases qts with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7,
      _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | ⟨x12, _ | ⟨x13, _ | ⟨x14, _ | ⟨x15,
      _ | ⟨x16, _ | ⟨x17, _ | ⟨x18, _ | ⟨x19, _ | ⟨x20, _ | ⟨x21, _ | ⟨x22, _ | ⟨x23, r⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      <;> try (simp at hqLen; done)
    cases r with
    | cons _ _ => simp at hqLen
    | nil =>
      apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))))) (by decide)
      apply rt_2drop hact (ip93 274 (by decide)) (by rw [fn93_op_c6 34 (by decide)]; rfl)
      apply rt_2drop hact (ip93 275 (by decide)) (by rw [fn93_op_c6 35 (by decide)]; rfl)
      apply rt_2drop hact (ip93 276 (by decide)) (by rw [fn93_op_c6 36 (by decide)]; rfl)
      apply rt_2drop hact (ip93 277 (by decide)) (by rw [fn93_op_c6 37 (by decide)]; rfl)
      apply rt_2drop hact (ip93 278 (by decide)) (by rw [fn93_op_c6 38 (by decide)]; rfl)
      apply rt_2drop hact (ip93 279 (by decide)) (by rw [fn93_op_c6 39 (by decide)]; rfl)
      apply rt_2drop hact (ip93 280 (by decide)) (by rw [fn93_op_c7 0 (by decide)]; rfl)
      apply rt_2drop hact (ip93 281 (by decide)) (by rw [fn93_op_c7 1 (by decide)]; rfl)
      apply rt_2drop hact (ip93 282 (by decide)) (by rw [fn93_op_c7 2 (by decide)]; rfl)
      apply rt_2drop hact (ip93 283 (by decide)) (by rw [fn93_op_c7 3 (by decide)]; rfl)
      apply rt_2drop hact (ip93 284 (by decide)) (by rw [fn93_op_c7 4 (by decide)]; rfl)
      apply rt_2drop hact (ip93 285 (by decide)) (by rw [fn93_op_c7 5 (by decide)]; rfl)
      exact runsTo_refl _
  obtain ⟨ce, he⟩ := hEqLoop nA 0 (ByteArray.mk #[0x81] :: alt) hnALo (by omega)
  obtain ⟨cp, hp⟩ := hPopW
    (((List.range nA).map (fun j => encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U (readU32LE qA (4 * j))))))).reverse)
    (fs ++ tail5)
    (by
      intro b hb; rw [List.mem_reverse, List.mem_map] at hb
      rcases hb with ⟨j, _, rfl⟩
      refine ⟨_, ?_, rfl⟩
      have hAccC : ∀ k u acc, acc.canonical → (m2v2EqPowQuadLoopAcc entries k u acc).canonical := fun k => by
        induction k with
        | zero => intro _ _ h; exact h
        | succ r ihr => intro _ _ _; exact ihr _ _ (t0_ef3_mul_canon _ _)
      unfold m2v2EqPowQuadLoopSpec; exact hAccC 5 _ _ (quadEqEval_canonical _ _))
  rw [List.reverse_reverse] at hp
  have hLenF : (fs ++ tail5).length = nA + 5 := by simp [tail5, hFsLen]
  have hPickU : (fs ++ tail5)[nA]? = some uBuf := by
    rw [List.getElem?_append_right (by omega), hFsLen]; simp [tail5]
  have hPickSh : (fs ++ tail5)[nA + 3]? = some shared := by
    rw [List.getElem?_append_right (by omega), hFsLen]; simp [tail5]
  apply Exists.intro
  apply rt_depth hact (ip93 243 (by decide)) (by rw [fn93_op_c6 3 (by decide)]; rfl)
  rw [hLenF]
  apply rt_smallInt 5 hact (ip93 244 (by decide)) (by rw [fn93_op_c6 4 (by decide)]; rfl)
  apply rt_sub hcfg hact (ip93 245 (by decide)) (by rw [fn93_op_c6 5 (by decide)]; rfl)
    (fitsNum_small (nA + 5) (by omega)) (fitsNum_small 5 (by decide))
    (by rw [t0_ofNat_sub (by omega), show nA + 5 - 5 = nA by omega]; exact fitsNum_small nA (by omega))
  rw [t0_ofNat_sub (by omega), show nA + 5 - 5 = nA by omega]
  apply rt_pick hcfg hact (ip93 246 (by decide)) (by rw [fn93_op_c6 6 (by decide)]; rfl) (fitsNum_small nA (by omega)) hPickU
  apply rt_toAlt hact (ip93 247 (by decide)) (by rw [fn93_op_c6 7 (by decide)]; rfl)
  apply rt_depth hact (ip93 248 (by decide)) (by rw [fn93_op_c6 8 (by decide)]; rfl)
  rw [hLenF]
  apply rt_smallInt 2 hact (ip93 249 (by decide)) (by rw [fn93_op_c6 9 (by decide)]; rfl)
  apply rt_sub hcfg hact (ip93 250 (by decide)) (by rw [fn93_op_c6 10 (by decide)]; rfl)
    (fitsNum_small (nA + 5) (by omega)) (fitsNum_small 2 (by decide))
    (by rw [t0_ofNat_sub (by omega), show nA + 5 - 2 = nA + 3 by omega]; exact fitsNum_small (nA + 3) (by omega))
  rw [t0_ofNat_sub (by omega), show nA + 5 - 2 = nA + 3 by omega]
  apply rt_push (.direct 1) _ hcfg hact (ip93 251 (by decide)) (by rw [fn93_op_c6 11 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn10_PICK_SLICE_288_288 hact (ip93 252 (by decide)) (by rw [fn93_op_c6 12 (by decide)]; rfl) hlk9E decode_m2v2FnBody_10
    ⟨hcfg, rfl, rfl, rfl, nA + 3, shared, fs ++ tail5, fitsNum_small (nA + 3) (by omega), hPickSh, by omega, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (ip93 253 (by decide)) (by rw [fn93_op_c6 13 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn77_EQ2_QUAD_TABLE hact (ip93 254 (by decide)) (by rw [fn93_op_c6 14 (by decide)]; rfl) hlk28 decode_m2v2FnBody_77
    ⟨hcfg, htbl, rfl, rfl, 6, shared.extract 288 576, fs ++ tail5, by decide,
     by rw [ba_size_extract _ 288 576 (by omega), hSharedSz]; omega,
     by rw [ba_size_extract _ 288 576 (by omega), hSharedSz]; omega, hZsCan, rfl, rfl, rfl⟩
  apply rt_fromAlt hact (ip93 255 (by decide)) (by rw [fn93_op_c6 15 (by decide)]; rfl)
  apply rt_op1Negate hact (ip93 256 (by decide)) (by rw [fn93_op_c6 16 (by decide)]; rfl)
  apply rt_toAlt hact (ip93 257 (by decide)) (by rw [fn93_op_c6 17 (by decide)]; rfl)
  apply t0_rt_begin hact (ip93 258 (by decide)) (by rw [fn93_op_c6 18 (by decide)]; rfl)
  have he' : RunsTo ce
      { ops := m2v2FnOps_93, ip := 259, codeSep := cs,
        stack := uBuf :: (quadTableStack entries ++ (fs ++ tail5)),
        altStack := ByteArray.mk #[0x81] :: alt, controlStack := .loop 258 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 273, codeSep := cs,
        stack := ByteArray.empty :: (quadTableStack entries ++ (fs ++ tail5)),
        altStack := ((List.range nA).map (fun j => encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U (readU32LE qA (4 * j))))))).reverse ++ (ByteArray.mk #[0x81] :: alt),
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    simpa [uBuf] using he
  apply runsTo_trans he'
  apply rt_drop hact (ip93 273 (by decide)) (by rw [fn93_op_c6 33 (by decide)]; rfl)
  apply runsTo_trans (hDrop24 (quadTableStack entries) (fs ++ tail5) _ hQtsLen)
  apply t0_rt_begin hact (ip93 286 (by decide)) (by rw [fn93_op_c7 6 (by decide)]; rfl)
  apply runsTo_trans hp
  apply rt_drop hact (ip93 292 (by decide)) (by rw [fn93_op_c7 12 (by decide)]; rfl)
  exact runsTo_refl _

/-- Phase 4 of IN 4 (`ip = 293..414`): `LOAD_SHARED_960_PK`, 19-iteration `gamma1`-power
    accumulation loop over `mults`, drop `2 * nA` items, verify `out4[24..48)` (`sumW`) and
    `out4[0..24)` (`sumS · 64^{-1}`), drain stack, push `1`. -/
theorem fn93_t0a_phase4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (nA : Nat) (uBuf mults shared out4 : ByteArray) (wsE fsE : List EF3) (alt : List ByteArray)
    (hnALo : 1 ≤ nA) (hnAHi : nA ≤ 11) (hWsLen : wsE.length = nA) (hFsLen : fsE.length = nA)
    (hWsCan : ∀ e ∈ wsE, e.canonical) (hFsCan : ∀ e ∈ fsE, e.canonical)
    (hMultsSz : mults.size = 19) (hSharedSz : shared.size = 1151) (hOutSz : out4.size = 400)
    (hGam1Can : (decodeEF3_24 (shared.extract 960 984)).canonical)
    (hSumWEq :
      let gam1 := decodeEF3_24 (shared.extract 960 984)
      encodeEF3_24 (m2v2T0AGamAccum mults nA gam1 wsE fsE 0 19 (EF3.mul gam1 gam1) EF3.zero EF3.zero).1 = out4.extract 24 48)
    (hSumSEq :
      let gam1 := decodeEF3_24 (shared.extract 960 984)
      encodeEF3_24 (EF3.scale (m2v2T0AGamAccum mults nA gam1 wsE fsE 0 19 (EF3.mul gam1 gam1) EF3.zero EF3.zero).2 M2V2_INV_64) = out4.extract 0 24) :
    let ws := wsE.map (fun e => encodeScriptNum (pack17 e))
    let fs := fsE.map (fun e => encodeScriptNum (pack17 e))
    ∃ c, RunsTo c
      { ops := m2v2FnOps_93, ip := 293, codeSep := cs,
        stack := ws ++ (fs ++ [uBuf, encodeScriptNum (Int.ofNat nA), mults, shared, out4]),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 414, codeSep := cs,
        stack := [encodeScriptNum (Int.ofNat 1)],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let ws := wsE.map (fun e => encodeScriptNum (pack17 e))
  let fs := fsE.map (fun e => encodeScriptNum (pack17 e))
  let tail5 := [uBuf, encodeScriptNum (Int.ofNat nA), mults, shared, out4]
  let wfStack := ws ++ (fs ++ tail5)
  let gam1 := decodeEF3_24 (shared.extract 960 984)
  have hlk9D := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_9
  have hlk00 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_46
  have hlk01 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_47
  have hlk03 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_49
  have hlk05 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_51
  have hlkB5 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_33
  have hWsSLen : ws.length = nA := by simp [ws, hWsLen]
  have hFsSLen : fs.length = nA := by simp [fs, hFsLen]
  have hWfLen : wfStack.length = 2 * nA + 5 := by simp [wfStack, tail5, hWsSLen, hFsSLen]; omega
  -- 1) 19-iteration gamma1 accumulation loop (312..370)
  have hGamLoop : ∀ (k off : Nat) (gPow sumW sumS : EF3),
      1 ≤ k → off + k = 19 → gPow.canonical → sumW.canonical → sumS.canonical →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 312, codeSep := cs,
          stack := encodeScriptNum (pack17 sumW) :: encodeScriptNum (pack17 sumS) ::
                   encodeScriptNum (pack17 gPow) :: encodeScriptNum (pack17 gam1) ::
                   encodeScriptNum (Int.ofNat nA) :: wfStack,
          altStack := mults.extract off 19 :: alt,
          controlStack := .loop 311 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 370, codeSep := cs,
          stack := encodeScriptNum (pack17 (m2v2T0AGamAccum mults nA gam1 wsE fsE off k gPow sumW sumS).1) ::
                   encodeScriptNum (pack17 (m2v2T0AGamAccum mults nA gam1 wsE fsE off k gPow sumW sumS).2) ::
                   encodeScriptNum (pack17 (t0MulPow gam1 k gPow)) ::
                   encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat nA) :: wfStack,
          altStack := ByteArray.empty :: alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ _ _ _ hk; omega
    | succ m ih =>
      intro off gPow sumW sumS _ hoff hgC hwC hsC
      have hactL : executionIsActive (.loop 311 false :: ctrl) = true := by simp [executionIsActive, hact]
      let remM := mults.extract off 19
      have hRemSz : remM.size = m + 1 := by
        rw [ba_size_extract _ off 19 (by omega), hMultsSz]; omega
      let u := decodeNatLE (mults.extract off (off + 1)).data.toList
      have huLt256 : u < 256 := by
        have h1 : (mults.extract off (off + 1)).data.toList.length = 1 := by
          change (mults.extract off (off + 1)).size = 1
          rw [ba_size_extract _ off (off + 1) (by omega), hMultsSz]; omega
        cases hL : (mults.extract off (off + 1)).data.toList with
        | nil => rw [hL] at h1; simp at h1
        | cons b bs =>
          cases bs with
          | cons _ _ => rw [hL] at h1; simp at h1
          | nil =>
            dsimp [u]; rw [hL]; simp [decodeNatLE]; exact b.toNat_lt
      have hHd : remM.extract 0 1 = mults.extract off (off + 1) := by
        have h := ba_extract_extract mults off 19 0 1 (by omega) (by omega)
        rw [Nat.zero_add, Nat.add_zero] at h; exact h
      have hTl : remM.extract 1 remM.size = mults.extract (off + 1) 19 := by
        rw [hRemSz]
        have h := ba_extract_extract mults off 19 1 m (by omega) (by omega)
        rw [show 1 + m = m + 1 by omega, show off + 1 + m = 19 by omega] at h; exact h
      have hDecU : decodeScriptNum (mults.extract off (off + 1) ++ ByteArray.mk #[0x00]) = Int.ofNat u := by
        change decodeScriptNum (mults.extract off (off + 1) ++ zeroByte) = Int.ofNat u
        rw [decodeScriptNum_append_zero]
      let res1 := if u < nA then (EF3.add sumW (EF3.mul (wsE.getD u EF3.zero) gPow),
                                  EF3.add sumS (EF3.mul (fsE.getD u EF3.zero) gPow))
                  else (sumW, sumS)
      let base5 := [encodeScriptNum (pack17 sumW), encodeScriptNum (pack17 sumS),
                    encodeScriptNum (pack17 gPow), encodeScriptNum (pack17 gam1), encodeScriptNum (Int.ofNat nA)] ++ wfStack
      -- 312..323: pop u, test u < nA
      have hHead : ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 312, codeSep := cs,
            stack := base5, altStack := remM :: alt,
            controlStack := .loop 311 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 323, codeSep := cs,
            stack := encodeBool (decide (Int.ofNat u < Int.ofNat nA)) :: encodeScriptNum (Int.ofNat u) :: base5,
            altStack := mults.extract (off + 1) 19 :: alt,
            controlStack := .loop 311 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply Exists.intro
        apply rt_fromAlt hactL (ip93 312 (by decide)) (by rw [fn93_op_c7 32 (by decide)]; rfl)
        apply rt_smallInt 1 hactL (ip93 313 (by decide)) (by rw [fn93_op_c7 33 (by decide)]; rfl)
        apply rt_split hcfg hactL (ip93 314 (by decide)) (by rw [fn93_op_c7 34 (by decide)]; rfl)
          (fitsNum_small 1 (by decide)) (by omega)
        rw [hHd, hTl]
        apply rt_toAlt hactL (ip93 315 (by decide)) (by rw [fn93_op_c7 35 (by decide)]; rfl)
        apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hactL (ip93 316 (by decide)) (by rw [fn93_op_c7 36 (by decide)]; rfl) (by decide) (by decide)
        apply rt_cat hcfg hactL (ip93 317 (by decide)) (by rw [fn93_op_c7 37 (by decide)]; rfl)
          (by rw [t0_ba_data_size_append, ba_size_extract _ off (off + 1) (by omega), hMultsSz]; change min (off + 1) 19 - off + 1 ≤ 10000; omega)
        apply rt_bin2num hcfg hactL (ip93 318 (by decide)) (by rw [fn93_op_c7 38 (by decide)]; rfl)
          (by rw [t0_ba_data_size_append, ba_size_extract _ off (off + 1) (by omega), hMultsSz]; change min (off + 1) 19 - off + 1 ≤ 10000; omega)
          (by rw [hDecU]; exact fitsNum_small u (by omega))
        rw [hDecU]
        apply rt_dup hactL (ip93 319 (by decide)) (by rw [fn93_op_c7 39 (by decide)]; rfl)
        apply rt_smallInt 6 hactL (ip93 320 (by decide)) (by rw [fn93_op_c8 0 (by decide)]; rfl)
        apply rt_pick hcfg hactL (ip93 321 (by decide)) (by rw [fn93_op_c8 1 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
        apply rt_lt hcfg hactL (ip93 322 (by decide)) (by rw [fn93_op_c8 2 (by decide)]; rfl)
          (fitsNum_small u (by omega)) (fitsNum_small nA (by omega))
        exact runsTo_refl _
      -- 323..355: IF (u < nA) update (sumW, sumS) ELSE DROP ENDIF
      have hBranch : ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 323, codeSep := cs,
            stack := encodeBool (decide (Int.ofNat u < Int.ofNat nA)) :: encodeScriptNum (Int.ofNat u) :: base5,
            altStack := mults.extract (off + 1) 19 :: alt,
            controlStack := .loop 311 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 355, codeSep := cs,
            stack := encodeScriptNum (pack17 res1.1) :: encodeScriptNum (pack17 res1.2) ::
                     encodeScriptNum (pack17 gPow) :: encodeScriptNum (pack17 gam1) ::
                     encodeScriptNum (Int.ofNat nA) :: wfStack,
            altStack := mults.extract (off + 1) 19 :: alt,
            controlStack := .loop 311 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        by_cases hu : u < nA
        · have hdec : decide (Int.ofNat u < Int.ofNat nA) = true :=
            decide_eq_true (Int.ofNat_lt.mpr hu)
          have hres1 : res1 = (EF3.add sumW (EF3.mul (wsE.getD u EF3.zero) gPow),
                               EF3.add sumS (EF3.mul (fsE.getD u EF3.zero) gPow)) := ite_eq_left hu
          rw [hdec, hres1]
          have hactT : executionIsActive (.cond true :: .loop 311 false :: ctrl) = true := by simp [executionIsActive, hact]
          let wu := wsE.getD u EF3.zero
          let fu := fsE.getD u EF3.zero
          have hwuC : wu.canonical := by
            have hmem : wsE[u]'(by omega) ∈ wsE := List.getElem_mem _
            have hget : wu = wsE[u]'(by omega) := by simp [wu, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show u < wsE.length by omega)]
            rw [hget]; exact hWsCan _ hmem
          have hfuC : fu.canonical := by
            have hmem : fsE[u]'(by omega) ∈ fsE := List.getElem_mem _
            have hget : fu = fsE[u]'(by omega) := by simp [fu, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show u < fsE.length by omega)]
            rw [hget]; exact hFsCan _ hmem
          have hPickW : (encodeScriptNum (Int.ofNat u) :: base5)[u + 6]? = some (encodeScriptNum (pack17 wu)) := by
            change (encodeScriptNum (Int.ofNat u) :: encodeScriptNum (pack17 sumW) :: encodeScriptNum (pack17 sumS) ::
                    encodeScriptNum (pack17 gPow) :: encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat nA) ::
                    (ws ++ (fs ++ tail5)))[u + 6]? = _
            have hsub : (encodeScriptNum (Int.ofNat u) :: encodeScriptNum (pack17 sumW) :: encodeScriptNum (pack17 sumS) ::
                    encodeScriptNum (pack17 gPow) :: encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat nA) ::
                    (ws ++ (fs ++ tail5)))[u + 6]? = (ws ++ (fs ++ tail5))[u]? := rfl
            rw [hsub, List.getElem?_append_left (show u < ws.length by omega)]
            simp [ws, wu, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show u < wsE.length by omega)]
          have hPickF : (encodeScriptNum (pack17 (EF3.add sumW (EF3.mul wu gPow))) :: encodeScriptNum (pack17 sumS) ::
                         encodeScriptNum (pack17 gPow) :: encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat nA) :: wfStack)[u + nA + 5]? =
                         some (encodeScriptNum (pack17 fu)) := by
            have hsub : (encodeScriptNum (pack17 (EF3.add sumW (EF3.mul wu gPow))) :: encodeScriptNum (pack17 sumS) ::
                         encodeScriptNum (pack17 gPow) :: encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat nA) ::
                         (ws ++ (fs ++ tail5)))[u + nA + 5]? = (ws ++ (fs ++ tail5))[u + nA]? := rfl
            rw [hsub, List.getElem?_append_right (show ws.length ≤ u + nA by omega), hWsSLen, show u + nA - nA = u by omega,
                List.getElem?_append_left (show u < fs.length by omega)]
            simp [fs, fu, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show u < fsE.length by omega)]
          have ⟨hpbW, hunpW⟩ := t0_add_mulUnredPk_spec sumW wu gPow hwC hwuC hgC
          have ⟨hpbF, hunpF⟩ := t0_add_mulUnredPk_spec sumS fu gPow hsC hfuC hgC
          have hpbMulW : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 wu) (pack17 gPow)) :=
            m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound wu hwuC) (by simpa only [Nat.one_mul] using pack17_packedBound gPow hgC)
          have hpbMulF : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 fu) (pack17 gPow)) :=
            m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound fu hfuC) (by simpa only [Nat.one_mul] using pack17_packedBound gPow hgC)
          apply Exists.intro
          apply t0_rt_if hactL (ip93 323 (by decide)) (by rw [fn93_op_c8 3 (by decide)]; rfl)
          rw [show toBool (encodeBool true) = true by decide]
          apply rt_dup hactT (ip93 324 (by decide)) (by rw [fn93_op_c8 4 (by decide)]; rfl)
          apply rt_smallInt 6 hactT (ip93 325 (by decide)) (by rw [fn93_op_c8 5 (by decide)]; rfl)
          apply rt_add hcfg hactT (ip93 326 (by decide)) (by rw [fn93_op_c8 6 (by decide)]; rfl)
            (fitsNum_small u (by omega)) (fitsNum_small 6 (by decide))
            (by rw [t0_ofNat_add]; exact fitsNum_small (u + 6) (by omega))
          rw [t0_ofNat_add]
          apply rt_pick hcfg hactT (ip93 327 (by decide)) (by rw [fn93_op_c8 7 (by decide)]; rfl) (fitsNum_small (u + 6) (by omega)) hPickW
          apply rt_smallInt 4 hactT (ip93 328 (by decide)) (by rw [fn93_op_c8 8 (by decide)]; rfl)
          apply rt_pick hcfg hactT (ip93 329 (by decide)) (by rw [fn93_op_c8 9 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
          apply rt_smallInt 3 hactT (ip93 330 (by decide)) (by rw [fn93_op_c8 10 (by decide)]; rfl)
          rw [t0_enc_small3]
          apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hactT (ip93 331 (by decide)) (by rw [fn93_op_c8 11 (by decide)]; rfl) hlk03 decode_m2v2FnBody_49
            ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 wu, pack17 gPow, _, by decide, by decide, by decide,
             by simpa only [Nat.one_mul] using pack17_packedBound wu hwuC, by simpa only [Nat.one_mul] using pack17_packedBound gPow hgC, rfl, rfl⟩
          apply rt_rot hactT (ip93 332 (by decide)) (by rw [fn93_op_c8 12 (by decide)]; rfl)
          apply rt_add hcfg hactT (ip93 333 (by decide)) (by rw [fn93_op_c8 13 (by decide)]; rfl)
            (packedBound_fitsNum (by unfold PNat; decide) hpbMulW) (t0_pack17_fits sumW hwC)
            (by rw [Int.add_comm]; exact packedBound_fitsNum (Nat.le_refl _) hpbW)
          rw [Int.add_comm (m2v2MulUnredPk (pack17 wu) (pack17 gPow)) (pack17 sumW)]
          apply rt_smallInt 1 hactT (ip93 334 (by decide)) (by rw [fn93_op_c8 14 (by decide)]; rfl)
          rw [t0_enc_small1]
          apply rt_invoke cert_m2v2_fn47_CANON17_pb hactT (ip93 335 (by decide)) (by rw [fn93_op_c8 15 (by decide)]; rfl) hlk01 decode_m2v2FnBody_47
            ⟨hcfg, rfl, rfl, rfl, _, _, hpbW, rfl, rfl⟩
          rw [hunpW]
          apply rt_swap hactT (ip93 336 (by decide)) (by rw [fn93_op_c8 16 (by decide)]; rfl)
          apply rt_smallInt 5 hactT (ip93 337 (by decide)) (by rw [fn93_op_c8 17 (by decide)]; rfl)
          apply rt_pick hcfg hactT (ip93 338 (by decide)) (by rw [fn93_op_c8 18 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
          apply rt_add hcfg hactT (ip93 339 (by decide)) (by rw [fn93_op_c8 19 (by decide)]; rfl)
            (fitsNum_small u (by omega)) (fitsNum_small nA (by omega))
            (by rw [t0_ofNat_add]; exact fitsNum_small (u + nA) (by omega))
          rw [t0_ofNat_add]
          apply rt_smallInt 5 hactT (ip93 340 (by decide)) (by rw [fn93_op_c8 20 (by decide)]; rfl)
          apply rt_add hcfg hactT (ip93 341 (by decide)) (by rw [fn93_op_c8 21 (by decide)]; rfl)
            (fitsNum_small (u + nA) (by omega)) (fitsNum_small 5 (by decide))
            (by rw [t0_ofNat_add]; exact fitsNum_small (u + nA + 5) (by omega))
          rw [t0_ofNat_add]
          apply rt_pick hcfg hactT (ip93 342 (by decide)) (by rw [fn93_op_c8 22 (by decide)]; rfl) (fitsNum_small (u + nA + 5) (by omega)) hPickF
          apply rt_smallInt 3 hactT (ip93 343 (by decide)) (by rw [fn93_op_c8 23 (by decide)]; rfl)
          apply rt_pick hcfg hactT (ip93 344 (by decide)) (by rw [fn93_op_c8 24 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
          apply rt_smallInt 3 hactT (ip93 345 (by decide)) (by rw [fn93_op_c8 25 (by decide)]; rfl)
          rw [t0_enc_small3]
          apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hactT (ip93 346 (by decide)) (by rw [fn93_op_c8 26 (by decide)]; rfl) hlk03 decode_m2v2FnBody_49
            ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 fu, pack17 gPow, _, by decide, by decide, by decide,
             by simpa only [Nat.one_mul] using pack17_packedBound fu hfuC, by simpa only [Nat.one_mul] using pack17_packedBound gPow hgC, rfl, rfl⟩
          apply rt_rot hactT (ip93 347 (by decide)) (by rw [fn93_op_c8 27 (by decide)]; rfl)
          apply rt_add hcfg hactT (ip93 348 (by decide)) (by rw [fn93_op_c8 28 (by decide)]; rfl)
            (packedBound_fitsNum (by unfold PNat; decide) hpbMulF) (t0_pack17_fits sumS hsC)
            (by rw [Int.add_comm]; exact packedBound_fitsNum (Nat.le_refl _) hpbF)
          rw [Int.add_comm (m2v2MulUnredPk (pack17 fu) (pack17 gPow)) (pack17 sumS)]
          apply rt_smallInt 1 hactT (ip93 349 (by decide)) (by rw [fn93_op_c8 29 (by decide)]; rfl)
          rw [t0_enc_small1]
          apply rt_invoke cert_m2v2_fn47_CANON17_pb hactT (ip93 350 (by decide)) (by rw [fn93_op_c8 30 (by decide)]; rfl) hlk01 decode_m2v2FnBody_47
            ⟨hcfg, rfl, rfl, rfl, _, _, hpbF, rfl, rfl⟩
          rw [hunpF]
          apply rt_swap hactT (ip93 351 (by decide)) (by rw [fn93_op_c8 31 (by decide)]; rfl)
          apply t0_rt_else (ip93 352 (by decide)) (by rw [fn93_op_c8 32 (by decide)]; rfl)
          apply runsTo_trans (t0_step_inactive_nonCtrl _ rfl rfl (ip93 353 (by decide)) (by rw [fn93_op_c8 33 (by decide)]; rfl))
          apply t0_rt_endif (ip93 354 (by decide)) (by rw [fn93_op_c8 34 (by decide)]; rfl)
          exact runsTo_refl _
        · have hdec : decide (Int.ofNat u < Int.ofNat nA) = false :=
            decide_eq_false (fun h => hu (Int.ofNat_lt.mp h))
          have hres1 : res1 = (sumW, sumS) := ite_eq_right hu
          rw [hdec, hres1]
          have hinact : executionIsActive (.cond false :: .loop 311 false :: ctrl) = false := rfl
          have hSkip : RunsTo 28
              { ops := m2v2FnOps_93, ip := 324, codeSep := cs,
                stack := encodeScriptNum (Int.ofNat u) :: base5, altStack := mults.extract (off + 1) 19 :: alt,
                controlStack := .cond false :: .loop 311 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              { ops := m2v2FnOps_93, ip := 352, codeSep := cs,
                stack := encodeScriptNum (Int.ofNat u) :: base5, altStack := mults.extract (off + 1) 19 :: alt,
                controlStack := .cond false :: .loop 311 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
            have hRun : ∀ k : Nat, k ≤ 28 →
                RunsTo k
                  { ops := m2v2FnOps_93, ip := 320 + 4, codeSep := cs,
                    stack := encodeScriptNum (Int.ofNat u) :: base5, altStack := mults.extract (off + 1) 19 :: alt,
                    controlStack := .cond false :: .loop 311 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
                  { ops := m2v2FnOps_93, ip := 320 + (4 + k), codeSep := cs,
                    stack := encodeScriptNum (Int.ofNat u) :: base5, altStack := mults.extract (off + 1) 19 :: alt,
                    controlStack := .cond false :: .loop 311 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := fun k => by
              induction k with
              | zero => intro _; exact runsTo_refl _
              | succ r ihr =>
                intro hr
                have hnc := fn93_c8_nonCtrl ⟨r, by omega⟩
                have hstep : RunsTo 1
                    { ops := m2v2FnOps_93, ip := 320 + (4 + r), codeSep := cs,
                      stack := encodeScriptNum (Int.ofNat u) :: base5, altStack := mults.extract (off + 1) 19 :: alt,
                      controlStack := .cond false :: .loop 311 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
                    { ops := m2v2FnOps_93, ip := 320 + (4 + (r + 1)), codeSep := cs,
                      stack := encodeScriptNum (Int.ofNat u) :: base5, altStack := mults.extract (off + 1) 19 :: alt,
                      controlStack := .cond false :: .loop 311 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
                  have hop := fn93_op_c8 (4 + r) (by omega)
                  have h1 := t0_step_inactive_nonCtrl
                    { ops := m2v2FnOps_93, ip := 320 + (4 + r), codeSep := cs,
                      stack := encodeScriptNum (Int.ofNat u) :: base5, altStack := mults.extract (off + 1) 19 :: alt,
                      controlStack := .cond false :: .loop 311 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
                    rfl hinact (ip93 (320 + (4 + r)) (by omega)) (by rw [hop]; exact hnc)
                  simpa only [Nat.add_assoc] using h1
                exact runsTo_trans (ihr (by omega)) hstep
            exact hRun 28 (Nat.le_refl _)
          apply Exists.intro
          apply t0_rt_if hactL (ip93 323 (by decide)) (by rw [fn93_op_c8 3 (by decide)]; rfl)
          rw [show toBool (encodeBool false) = false by decide]
          apply runsTo_trans hSkip
          apply t0_rt_else (ip93 352 (by decide)) (by rw [fn93_op_c8 32 (by decide)]; rfl)
          have hactT : executionIsActive (.cond (!false) :: .loop 311 false :: ctrl) = true := by simp [executionIsActive, hact]
          apply rt_drop hactT (ip93 353 (by decide)) (by rw [fn93_op_c8 33 (by decide)]; rfl)
          apply t0_rt_endif (ip93 354 (by decide)) (by rw [fn93_op_c8 34 (by decide)]; rfl)
          exact runsTo_refl _
      -- 355..369: gPow := gPow * gam1, check remaining mults size
      have hTail : ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 355, codeSep := cs,
            stack := encodeScriptNum (pack17 res1.1) :: encodeScriptNum (pack17 res1.2) ::
                     encodeScriptNum (pack17 gPow) :: encodeScriptNum (pack17 gam1) ::
                     encodeScriptNum (Int.ofNat nA) :: wfStack,
            altStack := mults.extract (off + 1) 19 :: alt,
            controlStack := .loop 311 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 369, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat m == 0) = true then 1 else 0) ::
                     encodeScriptNum (pack17 res1.1) :: encodeScriptNum (pack17 res1.2) ::
                     encodeScriptNum (pack17 (EF3.mul gPow gam1)) :: encodeScriptNum (pack17 gam1) ::
                     encodeScriptNum (Int.ofNat nA) :: wfStack,
            altStack := mults.extract (off + 1) 19 :: alt,
            controlStack := .loop 311 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply Exists.intro
        apply rt_rot hactL (ip93 355 (by decide)) (by rw [fn93_op_c8 35 (by decide)]; rfl)
        apply rt_smallInt 3 hactL (ip93 356 (by decide)) (by rw [fn93_op_c8 36 (by decide)]; rfl)
        apply rt_pick hcfg hactL (ip93 357 (by decide)) (by rw [fn93_op_c8 37 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
        apply rt_push .op0 ByteArray.empty hcfg hactL (ip93 358 (by decide)) (by rw [fn93_op_c8 38 (by decide)]; rfl) (by decide) (by decide)
        apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hactL (ip93 359 (by decide)) (by rw [fn93_op_c8 39 (by decide)]; rfl) hlk00 decode_m2v2FnBody_46
          ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 gPow, pack17 gam1, _, by decide, by decide, by decide,
           by simpa only [Nat.one_mul] using pack17_packedBound gPow hgC, by simpa only [Nat.one_mul] using pack17_packedBound gam1 hGam1Can, rfl, rfl⟩
        rw [unpack17_pack17 gPow hgC, unpack17_pack17 gam1 hGam1Can]
        apply rt_rot hactL (ip93 360 (by decide)) (by rw [fn93_op_c9 0 (by decide)]; rfl)
        apply rt_rot hactL (ip93 361 (by decide)) (by rw [fn93_op_c9 1 (by decide)]; rfl)
        apply rt_fromAlt hactL (ip93 362 (by decide)) (by rw [fn93_op_c9 2 (by decide)]; rfl)
        apply rt_dup hactL (ip93 363 (by decide)) (by rw [fn93_op_c9 3 (by decide)]; rfl)
        apply rt_size hactL (ip93 364 (by decide)) (by rw [fn93_op_c9 4 (by decide)]; rfl)
        have hMSz : (mults.extract (off + 1) 19).data.size = m := by
          change (mults.extract (off + 1) 19).size = m
          rw [ba_size_extract _ (off + 1) 19 (by omega), hMultsSz]; omega
        rw [hMSz]
        apply rt_nip hactL (ip93 365 (by decide)) (by rw [fn93_op_c9 5 (by decide)]; rfl)
        apply rt_not hcfg hactL (ip93 366 (by decide)) (by rw [fn93_op_c9 6 (by decide)]; rfl) (fitsNum_small m (by omega))
        apply rt_swap hactL (ip93 367 (by decide)) (by rw [fn93_op_c9 7 (by decide)]; rfl)
        apply rt_toAlt hactL (ip93 368 (by decide)) (by rw [fn93_op_c9 8 (by decide)]; rfl)
        exact runsTo_refl _
      obtain ⟨c1, h1⟩ := hHead; obtain ⟨c2, h2⟩ := hBranch; obtain ⟨c3, h3⟩ := hTail
      have hStep := runsTo_trans (runsTo_trans h1 h2) h3
      cases m with
      | zero =>
        rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = Int.ofNat 1 by decide,
            show off + 1 = 19 by omega, t0_ba_extract_zero] at hStep
        apply Exists.intro
        apply runsTo_trans hStep
        apply t0_rt_until_exit hact (ip93 369 (by decide)) (by rw [fn93_op_c9 9 (by decide)]; rfl) toBool_one_true
        exact runsTo_refl _
      | succ m' =>
        have hne : (Int.ofNat (m' + 1) == 0) = false := beq_false_of_ne (by simp; omega)
        rw [hne] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep
        have hRes1C : res1.1.canonical ∧ res1.2.canonical := by
          dsimp [res1]; split
          · exact ⟨t0_ef3_add_canon _ _, t0_ef3_add_canon _ _⟩
          · exact ⟨hwC, hsC⟩
        obtain ⟨c4, h4⟩ := ih (off + 1) (EF3.mul gPow gam1) res1.1 res1.2 (by omega) (by omega)
          (t0_ef3_mul_canon _ _) hRes1C.1 hRes1C.2
        have hAccEq : m2v2T0AGamAccum mults nA gam1 wsE fsE (off + 1) (m' + 1) (EF3.mul gPow gam1) res1.1 res1.2 =
            m2v2T0AGamAccum mults nA gam1 wsE fsE off (m' + 2) gPow sumW sumS := rfl
        rw [hAccEq] at h4
        apply Exists.intro
        apply runsTo_trans hStep
        apply t0_rt_until_cont hact (ip93 369 (by decide)) (by rw [fn93_op_c9 9 (by decide)]; rfl)
          (htb := (by decide : toBool (encodeScriptNum 0) = false))
        exact h4
  -- 2) Drop 2*nA loop (378..384)
  have hDrop2n : ∀ (k : Nat) (xs rest alt0 : List ByteArray),
      1 ≤ k → k ≤ 22 → xs.length = k →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 378, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat k) :: (xs ++ rest),
          altStack := alt0, controlStack := .loop 377 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 384, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 0) :: rest,
          altStack := alt0, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ _ _ hk; omega
    | succ m ih =>
      intro xs rest alt0 _ hmLe hxsLen
      cases xs with
      | nil => simp at hxsLen
      | cons x xs' =>
        have hactL : executionIsActive (.loop 377 false :: ctrl) = true := by simp [executionIsActive, hact]
        have hOne : ∃ c, RunsTo c
            { ops := m2v2FnOps_93, ip := 378, codeSep := cs,
              stack := encodeScriptNum (Int.ofNat (m + 1)) :: x :: (xs' ++ rest),
              altStack := alt0, controlStack := .loop 377 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := m2v2FnOps_93, ip := 383, codeSep := cs,
              stack := encodeScriptNum (if (Int.ofNat m == 0) = true then 1 else 0) :: encodeScriptNum (Int.ofNat m) :: (xs' ++ rest),
              altStack := alt0, controlStack := .loop 377 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
          apply Exists.intro
          apply rt_swap hactL (ip93 378 (by decide)) (by rw [fn93_op_c9 18 (by decide)]; rfl)
          apply rt_drop hactL (ip93 379 (by decide)) (by rw [fn93_op_c9 19 (by decide)]; rfl)
          apply rt_1sub hcfg hactL (ip93 380 (by decide)) (by rw [fn93_op_c9 20 (by decide)]; rfl)
            (fitsNum_small (m + 1) (by omega))
            (by rw [t0_ofNat_1sub]; exact fitsNum_small m (by omega))
          rw [t0_ofNat_1sub]
          apply rt_dup hactL (ip93 381 (by decide)) (by rw [fn93_op_c9 21 (by decide)]; rfl)
          apply rt_not hcfg hactL (ip93 382 (by decide)) (by rw [fn93_op_c9 22 (by decide)]; rfl) (fitsNum_small m (by omega))
          exact runsTo_refl _
        obtain ⟨c1, h1⟩ := hOne
        cases m with
        | zero =>
          cases xs' with
          | nil =>
            rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = Int.ofNat 1 by decide] at h1
            apply Exists.intro
            apply runsTo_trans h1
            apply t0_rt_until_exit hact (ip93 383 (by decide)) (by rw [fn93_op_c9 23 (by decide)]; rfl) toBool_one_true
            exact runsTo_refl _
          | cons _ _ => simp at hxsLen
        | succ m' =>
          have hne : (Int.ofNat (m' + 1) == 0) = false := beq_false_of_ne (by simp; omega)
          rw [hne] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
          obtain ⟨c2, h2⟩ := ih xs' rest alt0 (by omega) (by omega) (by simp at hxsLen; omega)
          apply Exists.intro
          apply runsTo_trans h1
          apply t0_rt_until_cont hact (ip93 383 (by decide)) (by rw [fn93_op_c9 23 (by decide)]; rfl)
            (htb := (by decide : toBool (encodeScriptNum 0) = false))
          exact h2
  -- Stitch Phase 4 together!
  have hPickNA : wfStack[2 * nA + 1]? = some (encodeScriptNum (Int.ofNat nA)) := by
    simp only [wfStack]
    rw [List.getElem?_append_right (by omega), hWsSLen, List.getElem?_append_right (by omega), hFsSLen]
    simp [tail5, show 2 * nA + 1 - nA - nA = 1 by omega]
  have hPickSh : (encodeScriptNum (Int.ofNat nA) :: wfStack)[2 * nA + 4]? = some shared := by
    have hsub : (encodeScriptNum (Int.ofNat nA) :: wfStack)[2 * nA + 4]? = wfStack[2 * nA + 3]? := rfl
    rw [hsub]; simp only [wfStack]
    rw [List.getElem?_append_right (by omega), hWsSLen, List.getElem?_append_right (by omega), hFsSLen]
    simp [tail5, show 2 * nA + 3 - nA - nA = 3 by omega]
  have hPickMults : (encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat nA) :: wfStack)[2 * nA + 4]? = some mults := by
    have hsub : (encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat nA) :: wfStack)[2 * nA + 4]? = wfStack[2 * nA + 2]? := rfl
    rw [hsub]; simp only [wfStack]
    rw [List.getElem?_append_right (by omega), hWsSLen, List.getElem?_append_right (by omega), hFsSLen]
    simp [tail5, show 2 * nA + 2 - nA - nA = 2 by omega]
  have hZeroPk : ByteArray.empty = encodeScriptNum (pack17 EF3.zero) := rfl
  let accRes := m2v2T0AGamAccum mults nA gam1 wsE fsE 0 19 (EF3.mul gam1 gam1) EF3.zero EF3.zero
  have ⟨hSumWC, hSumSC⟩ := t0_gam1_accum_canon mults nA gam1 wsE fsE 0 19 (EF3.mul gam1 gam1) EF3.zero EF3.zero t0_ef3_zero_canon t0_ef3_zero_canon
  have ⟨hScaleFits, hScalePb, hScaleUnp⟩ := t0_scale_inv64_spec accRes.2 hSumSC
  obtain ⟨cg, hg⟩ := hGamLoop 19 0 (EF3.mul gam1 gam1) EF3.zero EF3.zero (by decide) rfl (t0_ef3_mul_canon _ _) t0_ef3_zero_canon t0_ef3_zero_canon
  rw [show mults.extract 0 19 = mults by rw [← hMultsSz, t0_ba_extract_full]] at hg
  obtain ⟨cd, hd⟩ := hDrop2n (2 * nA) (ws ++ fs) tail5 (encodeScriptNum (pack17 accRes.2) :: encodeScriptNum (pack17 accRes.1) :: alt)
    (by omega) (by omega) (by simp [hWsSLen, hFsSLen]; omega)
  apply Exists.intro
  apply rt_depth hact (ip93 293 (by decide)) (by rw [fn93_op_c7 13 (by decide)]; rfl)
  rw [hWfLen]
  apply rt_smallInt 4 hact (ip93 294 (by decide)) (by rw [fn93_op_c7 14 (by decide)]; rfl)
  apply rt_sub hcfg hact (ip93 295 (by decide)) (by rw [fn93_op_c7 15 (by decide)]; rfl)
    (fitsNum_small (2 * nA + 5) (by omega)) (fitsNum_small 4 (by decide))
    (by rw [t0_ofNat_sub (by omega), show 2 * nA + 5 - 4 = 2 * nA + 1 by omega]; exact fitsNum_small (2 * nA + 1) (by omega))
  rw [t0_ofNat_sub (by omega), show 2 * nA + 5 - 4 = 2 * nA + 1 by omega]
  apply rt_pick hcfg hact (ip93 296 (by decide)) (by rw [fn93_op_c7 16 (by decide)]; rfl) (fitsNum_small (2 * nA + 1) (by omega)) hPickNA
  apply rt_depth hact (ip93 297 (by decide)) (by rw [fn93_op_c7 17 (by decide)]; rfl)
  rw [show (encodeScriptNum (Int.ofNat nA) :: wfStack).length = 2 * nA + 6 by simp [hWfLen]]
  apply rt_smallInt 2 hact (ip93 298 (by decide)) (by rw [fn93_op_c7 18 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip93 299 (by decide)) (by rw [fn93_op_c7 19 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn9_LOAD_SHARED_960_PK hact (ip93 300 (by decide)) (by rw [fn93_op_c7 20 (by decide)]; rfl) hlk9D decode_m2v2FnBody_9
    ⟨hcfg, htbl, rfl, rfl, rfl, 2 * nA + 6, 2, shared, encodeScriptNum (Int.ofNat nA) :: wfStack,
     by omega, by omega, by simp [hWfLen]; omega, by rw [show 2 * nA + 6 - 2 = 2 * nA + 4 by omega]; exact hPickSh,
     by omega, hGam1Can, rfl, rfl⟩
  rw [show (encodeScriptNum (Int.ofNat nA) :: wfStack).length + 1 = 2 * nA + 7 by simp [hWfLen]]
  apply rt_smallInt 3 hact (ip93 301 (by decide)) (by rw [fn93_op_c7 21 (by decide)]; rfl)
  apply rt_sub hcfg hact (ip93 302 (by decide)) (by rw [fn93_op_c7 22 (by decide)]; rfl)
    (fitsNum_small (2 * nA + 7) (by omega)) (fitsNum_small 3 (by decide))
    (by rw [t0_ofNat_sub (by omega), show 2 * nA + 7 - 3 = 2 * nA + 4 by omega]; exact fitsNum_small (2 * nA + 4) (by omega))
  rw [t0_ofNat_sub (by omega), show 2 * nA + 7 - 3 = 2 * nA + 4 by omega]
  apply rt_pick hcfg hact (ip93 303 (by decide)) (by rw [fn93_op_c7 23 (by decide)]; rfl) (fitsNum_small (2 * nA + 4) (by omega)) hPickMults
  apply rt_toAlt hact (ip93 304 (by decide)) (by rw [fn93_op_c7 24 (by decide)]; rfl)
  apply rt_dup hact (ip93 305 (by decide)) (by rw [fn93_op_c7 25 (by decide)]; rfl)
  apply rt_dup hact (ip93 306 (by decide)) (by rw [fn93_op_c7 26 (by decide)]; rfl)
  apply rt_push .op0 ByteArray.empty hcfg hact (ip93 307 (by decide)) (by rw [fn93_op_c7 27 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (ip93 308 (by decide)) (by rw [fn93_op_c7 28 (by decide)]; rfl) hlk00 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 gam1, pack17 gam1, _, by decide, by decide, by decide,
     by simpa only [Nat.one_mul] using pack17_packedBound gam1 hGam1Can, by simpa only [Nat.one_mul] using pack17_packedBound gam1 hGam1Can, rfl, rfl⟩
  rw [unpack17_pack17 gam1 hGam1Can]
  apply rt_push .op0 ByteArray.empty hcfg hact (ip93 309 (by decide)) (by rw [fn93_op_c7 29 (by decide)]; rfl) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (ip93 310 (by decide)) (by rw [fn93_op_c7 30 (by decide)]; rfl) (by decide) (by decide)
  rw [hZeroPk]
  apply t0_rt_begin hact (ip93 311 (by decide)) (by rw [fn93_op_c7 31 (by decide)]; rfl)
  apply runsTo_trans hg
  apply rt_fromAlt hact (ip93 370 (by decide)) (by rw [fn93_op_c9 10 (by decide)]; rfl)
  apply rt_drop hact (ip93 371 (by decide)) (by rw [fn93_op_c9 11 (by decide)]; rfl)
  apply rt_toAlt hact (ip93 372 (by decide)) (by rw [fn93_op_c9 12 (by decide)]; rfl)
  apply rt_toAlt hact (ip93 373 (by decide)) (by rw [fn93_op_c9 13 (by decide)]; rfl)
  apply rt_2drop hact (ip93 374 (by decide)) (by rw [fn93_op_c9 14 (by decide)]; rfl)
  apply rt_dup hact (ip93 375 (by decide)) (by rw [fn93_op_c9 15 (by decide)]; rfl)
  apply rt_add hcfg hact (ip93 376 (by decide)) (by rw [fn93_op_c9 16 (by decide)]; rfl)
    (fitsNum_small nA (by omega)) (fitsNum_small nA (by omega))
    (by rw [t0_ofNat_add, show nA + nA = 2 * nA by omega]; exact fitsNum_small (2 * nA) (by omega))
  rw [t0_ofNat_add, show nA + nA = 2 * nA by omega]
  apply t0_rt_begin hact (ip93 377 (by decide)) (by rw [fn93_op_c9 17 (by decide)]; rfl)
  have hd' : RunsTo cd
      { ops := m2v2FnOps_93, ip := 378, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (2 * nA)) :: wfStack,
        altStack := encodeScriptNum (pack17 accRes.2) :: encodeScriptNum (pack17 accRes.1) :: alt,
        controlStack := .loop 377 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 384, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 0) :: tail5,
        altStack := encodeScriptNum (pack17 accRes.2) :: encodeScriptNum (pack17 accRes.1) :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    simpa [wfStack, List.append_assoc] using hd
  apply runsTo_trans hd'
  apply rt_drop hact (ip93 384 (by decide)) (by rw [fn93_op_c9 24 (by decide)]; rfl)
  apply rt_fromAlt hact (ip93 385 (by decide)) (by rw [fn93_op_c9 25 (by decide)]; rfl)
  apply rt_fromAlt hact (ip93 386 (by decide)) (by rw [fn93_op_c9 26 (by decide)]; rfl)
  apply rt_smallInt 5 hact (ip93 387 (by decide)) (by rw [fn93_op_c9 27 (by decide)]; rfl)
  rw [t0_enc_small5]
  apply rt_invoke cert_m2v2_fn51_PK_EF17 hact (ip93 388 (by decide)) (by rw [fn93_op_c9 28 (by decide)]; rfl) hlk05 decode_m2v2FnBody_51
    ⟨hcfg, rfl, rfl, rfl, accRes.1, _, hSumWC, rfl, rfl⟩
  apply rt_smallInt 6 hact (ip93 389 (by decide)) (by rw [fn93_op_c9 29 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip93 390 (by decide)) (by rw [fn93_op_c9 30 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip93 391 (by decide)) (by rw [fn93_op_c9 31 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_24]
  apply rt_push (.direct 1) _ hcfg hact (ip93 392 (by decide)) (by rw [fn93_op_c9 32 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (ip93 393 (by decide)) (by rw [fn93_op_c9 33 (by decide)]; rfl) hlkB5 decode_m2v2FnBody_33
    ⟨hcfg, rfl, rfl, rfl, 24, out4, _, fitsNum_small 24 (by decide), by omega, rfl, rfl⟩
  apply rt_eqVerify hact (ip93 394 (by decide)) (by rw [fn93_op_c9 34 (by decide)]; rfl) hSumWEq
  apply rt_push (.direct 9) _ hcfg hact (ip93 395 (by decide)) (by rw [fn93_op_c9 35 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_inv64]
  apply rt_mul hcfg hact (ip93 396 (by decide)) (by rw [fn93_op_c9 36 (by decide)]; rfl)
    (t0_pack17_fits accRes.2 hSumSC) (t0_fitsNum_canon ⟨by decide, by unfold M2V2_INV_64 P pGoldilocks; decide⟩) hScaleFits
  apply rt_smallInt 1 hact (ip93 397 (by decide)) (by rw [fn93_op_c9 37 (by decide)]; rfl)
  rw [t0_enc_small1]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (ip93 398 (by decide)) (by rw [fn93_op_c9 38 (by decide)]; rfl) hlk01 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, _, _, hScalePb, rfl, rfl⟩
  rw [hScaleUnp]
  apply rt_smallInt 5 hact (ip93 399 (by decide)) (by rw [fn93_op_c9 39 (by decide)]; rfl)
  rw [t0_enc_small5]
  apply rt_invoke cert_m2v2_fn51_PK_EF17 hact (ip93 400 (by decide)) (by rw [fn93_op_c10 0 (by decide)]; rfl) hlk05 decode_m2v2FnBody_51
    ⟨hcfg, rfl, rfl, rfl, EF3.scale accRes.2 M2V2_INV_64, _, t0_ef3_scale_canon _ _, rfl, rfl⟩
  apply rt_smallInt 5 hact (ip93 401 (by decide)) (by rw [fn93_op_c10 1 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip93 402 (by decide)) (by rw [fn93_op_c10 2 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip93 403 (by decide)) (by rw [fn93_op_c10 3 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_24]
  apply rt_split hcfg hact (ip93 404 (by decide)) (by rw [fn93_op_c10 4 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by omega)
  apply rt_drop hact (ip93 405 (by decide)) (by rw [fn93_op_c10 5 (by decide)]; rfl)
  apply rt_eqVerify hact (ip93 406 (by decide)) (by rw [fn93_op_c10 6 (by decide)]; rfl) hSumSEq
  apply rt_2drop hact (ip93 407 (by decide)) (by rw [fn93_op_c10 7 (by decide)]; rfl)
  apply rt_2drop hact (ip93 408 (by decide)) (by rw [fn93_op_c10 8 (by decide)]; rfl)
  apply rt_drop hact (ip93 409 (by decide)) (by rw [fn93_op_c10 9 (by decide)]; rfl)
  apply rt_depth hact (ip93 410 (by decide)) (by rw [fn93_op_c10 10 (by decide)]; rfl)
  apply rt_not hcfg hact (ip93 411 (by decide)) (by rw [fn93_op_c10 11 (by decide)]; rfl) (fitsNum_small 0 (by decide))
  apply rt_verify hact (ip93 412 (by decide)) (by rw [fn93_op_c10 12 (by decide)]; rfl)
    (by rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = Int.ofNat 1 by decide]; exact toBool_one_true)
  apply rt_smallInt 1 hact (ip93 413 (by decide)) (by rw [fn93_op_c10 13 (by decide)]; rfl)
  rw [t0_enc_small1]; exact runsTo_refl _

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- **Complete IN 4 (`T0-A`, `ip = 4..414`) Certification:**
    composes Phases 1–4 under `WhirM2V2RoleT0AValid tx mk0Shard1 leavesA out4`. -/
theorem fn93_branch_T0A (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (mk0Shard1 leavesA out4 : ByteArray) (alt : List ByteArray)
    (hValid : WhirM2V2RoleT0AValid tx mk0Shard1 leavesA out4) :
    ∃ c, RunsTo c
      { ops := m2v2FnOps_93, ip := 4, codeSep := cs,
        stack := [mk0Shard1, leavesA, out4],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 414, codeSep := cs,
        stack := [encodeScriptNum (Int.ofNat 1)],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  rcases hValid with ⟨hSh1Sz, hLvSz, hOutSz, inp0, m0, hIn0, hIn0Lo, hIn0Hi, hIn0Pref,
    hm0Lo, hm0Hi, hm0Dec, hm0Pad, hLvPad, hHashEq, hQLt, hAlpCan, hZsCan, hGam1Can, hLeafCan, hSumWEq, hSumSEq⟩
  let shared := inp0.unlockingBytecode.extract 8122 9273
  let q0Blob := shared.extract 985 (985 + 4 * m0)
  let mults := shared.extract 1061 1080
  let nA := min m0 11
  let leavesAct := leavesA.extract 0 (528 * nA)
  let qA := q0Blob.extract 0 (4 * nA)
  have hSharedSz : shared.size = 1151 := by rw [ba_size_extract _ 8122 9273 (by omega)]; omega
  have hMultsSz : mults.size = 19 := by rw [ba_size_extract _ 1061 1080 (by omega), hSharedSz]; omega
  have hQ0Sz : q0Blob.size = 4 * m0 := by rw [ba_size_extract _ 985 (985 + 4 * m0) (by omega), hSharedSz]; omega
  have hQASz : qA.size = 4 * nA := by rw [ba_size_extract _ 0 (4 * nA) (Nat.zero_le _), hQ0Sz]; omega
  have hLvActSz : leavesAct.size = 528 * nA := by rw [ba_size_extract _ 0 (528 * nA) (Nat.zero_le _), hLvSz]; omega
  have hLeafEq : ∀ i < nA, leavesAct.extract (528 * i) (528 * i + 512) = leavesA.extract (528 * i) (528 * i + 512) := by
    intro i hi
    have h := ba_extract_extract leavesA 0 (528 * nA) (528 * i) 512 (Nat.zero_le _) (by omega)
    rw [Nat.zero_add] at h; exact h
  have hLeafCan' : ∀ i < nA, ∀ j < 64, FpCanon (readU64LE (leavesAct.extract (528 * i) (528 * i + 512)) (8 * j)) := by
    intro i hi; rw [hLeafEq i hi]; exact hLeafCan i hi
  obtain ⟨c1, h1⟩ := fn93_t0a_phase1 tx idx cfg fn hcfg htbl cs ctrl hact inp0 m0 mk0Shard1 leavesA out4 alt
    hSh1Sz hLvSz hOutSz hIn0 ⟨hIn0Lo, hIn0Hi⟩ hIn0Pref hm0Lo hm0Hi hm0Dec hm0Pad hLvPad hHashEq
  obtain ⟨c2, h2⟩ := fn93_t0a_phase2 tx idx cfg fn hcfg htbl cs ctrl hact nA leavesAct qA mults shared out4 alt
    (by omega) (by omega) hLvActSz hQASz hSharedSz hQLt hAlpCan hLeafCan'
  let a0 := decodeEF3_24 (shared.extract 144 168)
  let a1 := decodeEF3_24 (shared.extract 168 192)
  let a2 := decodeEF3_24 (shared.extract 192 216)
  let a3 := decodeEF3_24 (shared.extract 216 240)
  let a4 := decodeEF3_24 (shared.extract 240 264)
  let a5 := decodeEF3_24 (shared.extract 264 288)
  let fsE := (List.range nA).map (fun i =>
    foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 (leavesA.extract (528 * i) (528 * i + 512)) (m2v2T0Ybi (readU32LE qA (4 * i))))
  let entries := quadTableEntries (shared.extract 288 576) 6
  let wsE := (List.range nA).map (fun i =>
    m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U (readU32LE qA (4 * i))))
  have hFsMap : (List.range nA).map (fun i => encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5
      (leavesAct.extract (528 * i) (528 * i + 512)) (m2v2T0Ybi (readU32LE qA (4 * i)))))) =
      fsE.map (fun e => encodeScriptNum (pack17 e)) := by
    simp only [fsE, List.map_map]; apply List.map_congr_left
    intro i hi; rw [List.mem_range] at hi; simp only [Function.comp, hLeafEq i hi]
  rw [hFsMap] at h2
  obtain ⟨c3, h3⟩ := fn93_t0a_phase3 tx idx cfg fn hcfg htbl cs ctrl hact nA qA mults shared out4
    (fsE.map (fun e => encodeScriptNum (pack17 e))) alt (by omega) (by omega) (by simp [fsE]) hSharedSz hZsCan
  have hWsMap : (List.range nA).map (fun i => encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U (readU32LE qA (4 * i)))))) =
      wsE.map (fun e => encodeScriptNum (pack17 e)) := by simp [wsE, List.map_map, Function.comp]
  rw [hWsMap] at h3
  have hWsCan : ∀ e ∈ wsE, e.canonical := by
    intro e he; simp only [wsE, List.mem_map] at he; rcases he with ⟨i, _, rfl⟩
    have hAccC : ∀ k u acc, acc.canonical → (m2v2EqPowQuadLoopAcc entries k u acc).canonical := fun k => by
      induction k with | zero => intro _ _ h; exact h | succ r ihr => intro _ _ _; exact ihr _ _ (t0_ef3_mul_canon _ _)
    unfold m2v2EqPowQuadLoopSpec; exact hAccC 5 _ _ (quadEqEval_canonical _ _)
  have hFsCan : ∀ e ∈ fsE, e.canonical := by
    intro e he; simp only [fsE, List.mem_map] at he; rcases he with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    rw [← unpack17_foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 (leavesA.extract (528 * i) (528 * i + 512)) (m2v2T0Ybi (readU32LE qA (4 * i)))
      (hAlpCan 2 (by decide)) (hAlpCan 3 (by decide)) (hAlpCan 4 (by decide)) (hAlpCan 5 (by decide))
      (by rw [ba_size_extract _ (528 * i) (528 * i + 512) (by omega), hLvSz]; omega) (hLeafCan i hi)]
    unfold unpack17; exact ⟨t0_fpCanon_mod _, t0_fpCanon_mod _, t0_fpCanon_mod _⟩
  obtain ⟨c4, h4⟩ := fn93_t0a_phase4 tx idx cfg fn hcfg htbl cs ctrl hact nA
    (concatBytes ((List.range nA).map (fun i => ByteArray.mk (encodeNatFixed 9 (m2v2T0U (readU32LE qA (4 * i))).toNat).toArray)))
    mults shared out4 wsE fsE alt (by omega) (by omega) (by simp [wsE]) (by simp [fsE])
    hWsCan hFsCan hMultsSz hSharedSz hOutSz hGam1Can hSumWEq hSumSEq
  exact ⟨c1 + c2 + c3 + c4, runsTo_trans (runsTo_trans (runsTo_trans h1 h2) h3) h4⟩

end CashVM.WhirM2Blake3V2Cert
