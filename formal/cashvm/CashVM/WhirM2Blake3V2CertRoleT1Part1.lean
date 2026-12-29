import CashVM.WhirM2Blake3V2CertRoleT0
import CashVM.WhirM2Blake3V2CertBlob4
import CashVM.WhirM2Blake3V2CertLift

/-!
# Certified `whir-m2-blake3-v2` `ROLE_T1` (`fn94`, `id=0x3a`, 679 ops) — Specs & Shared Epilogue

Part 1 of the 100% separate-specification CashVM certification of `m2v2FnOps_94` (`ROLE_T1`,
handling both **IN 6 `T1-A+CODE_FIN`** and **IN 7 `T1-B+MK1`**):

1. O(log N) chunk accessors `fn94_op_c0..c16` (`m2v2FnOps_94_size = 679`).
2. `fnSpec_lift_blob4` lifting every `blob1` callee `FnSpec` to `HasWhirM2V2Blob4Table fn4`.
3. Pure separate mathematical specifications:
   - `WhirM2V2RoleT1EpilogueValid`: 4-level extension-field WHIR leaf fold (`m2v2FoldExtK4EF3`)
     scaled by `u^255 · 16⁻¹ mod P` matching degree-255 univariate final polynomial evaluation
     (`m2v2EvalFinalPoly256Spec`) for every Tree-1 query in the shard.
   - `WhirM2V2RoleT1AValid` (**IN 6** `T1-A+CODE_FIN`): witness framing, `SHA256(blob4)` lock,
     Tree-0B `gamma1`-weighted `eq`-power sum `out6[0..24)`, Tree-1A non-malleable zero-padded
     leaf commitments `out6[24..248)`, and Tree-1A epilogue verification.
   - `WhirM2V2RoleT1BValid` (**IN 7** `T1-B+MK1`): witness framing, cross-input `blob4` load from
     IN 6, 2-shard Tree-1 Merkle sibling reassembly (`IN7/IN6`), Tree-1B leaf hashing + IN 6
     `hashes1A` merge, height-23 `MERKLE_PRUNED_N` against `shared[32..64)`, and Tree-1B epilogue.
4. Pure-kernel CashVM Hoare proof of the shared epilogue `fn94_epilogue` (`ip = 505..678`, both
   `n1 = 0` and `1 ≤ n1 ≤ 7`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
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

/-! ## Section 1: O(log N) Chunk Indexers for `m2v2FnOps_94` (`679` ops, 17 chunks) -/

theorem fn94_op_c0 (k : Nat) (hk : k < 40) : m2v2FnOps_94[k]'(by rw [m2v2FnOps_94_size]; omega) = m2v2Fn_94__c0[k]'(by rw [m2v2Fn_94__sz_c0]; omega) := by
  unfold m2v2FnOps_94; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t3_0]; omega)]
  unfold m2v2Fn_94__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t2_0]; omega)]
  unfold m2v2Fn_94__t2_0; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t1_0]; omega)]
  unfold m2v2Fn_94__t1_0; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t0_0]; omega)]
  unfold m2v2Fn_94__t0_0; exact Array.getElem_append_left (by rw [m2v2Fn_94__sz_c0]; omega)

theorem fn94_op_c1 (k : Nat) (hk : k < 40) : m2v2FnOps_94[40 + k]'(by rw [m2v2FnOps_94_size]; omega) = m2v2Fn_94__c1[k]'(by rw [m2v2Fn_94__sz_c1]; omega) := by
  unfold m2v2FnOps_94; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t3_0]; omega)]
  unfold m2v2Fn_94__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t2_0]; omega)]
  unfold m2v2Fn_94__t2_0; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t1_0]; omega)]
  unfold m2v2Fn_94__t1_0; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t0_0]; omega)]
  unfold m2v2Fn_94__t0_0; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_c0]; omega)]
  simp only [m2v2Fn_94__sz_c0, show 40 + k - 40 = k by omega]

theorem fn94_op_c2 (k : Nat) (hk : k < 40) : m2v2FnOps_94[80 + k]'(by rw [m2v2FnOps_94_size]; omega) = m2v2Fn_94__c2[k]'(by rw [m2v2Fn_94__sz_c2]; omega) := by
  unfold m2v2FnOps_94; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t3_0]; omega)]
  unfold m2v2Fn_94__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t2_0]; omega)]
  unfold m2v2Fn_94__t2_0; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t1_0]; omega)]
  unfold m2v2Fn_94__t1_0; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t0_0]; omega)]
  simp only [m2v2Fn_94__sz_t0_0, show 80 + k - 80 = k by omega]
  unfold m2v2Fn_94__t0_1; exact Array.getElem_append_left (by rw [m2v2Fn_94__sz_c2]; omega)

theorem fn94_op_c3 (k : Nat) (hk : k < 40) : m2v2FnOps_94[120 + k]'(by rw [m2v2FnOps_94_size]; omega) = m2v2Fn_94__c3[k]'(by rw [m2v2Fn_94__sz_c3]; omega) := by
  unfold m2v2FnOps_94; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t3_0]; omega)]
  unfold m2v2Fn_94__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t2_0]; omega)]
  unfold m2v2Fn_94__t2_0; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t1_0]; omega)]
  unfold m2v2Fn_94__t1_0; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t0_0]; omega)]
  simp only [m2v2Fn_94__sz_t0_0, show 120 + k - 80 = 40 + k by omega]
  unfold m2v2Fn_94__t0_1; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_c2]; omega)]
  simp only [m2v2Fn_94__sz_c2, show 40 + k - 40 = k by omega]

theorem fn94_op_c4 (k : Nat) (hk : k < 40) : m2v2FnOps_94[160 + k]'(by rw [m2v2FnOps_94_size]; omega) = m2v2Fn_94__c4[k]'(by rw [m2v2Fn_94__sz_c4]; omega) := by
  unfold m2v2FnOps_94; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t3_0]; omega)]
  unfold m2v2Fn_94__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t2_0]; omega)]
  unfold m2v2Fn_94__t2_0; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t1_0]; omega)]
  simp only [m2v2Fn_94__sz_t1_0, show 160 + k - 160 = k by omega]
  unfold m2v2Fn_94__t1_1; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t0_2]; omega)]
  unfold m2v2Fn_94__t0_2; exact Array.getElem_append_left (by rw [m2v2Fn_94__sz_c4]; omega)

theorem fn94_op_c5 (k : Nat) (hk : k < 40) : m2v2FnOps_94[200 + k]'(by rw [m2v2FnOps_94_size]; omega) = m2v2Fn_94__c5[k]'(by rw [m2v2Fn_94__sz_c5]; omega) := by
  unfold m2v2FnOps_94; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t3_0]; omega)]
  unfold m2v2Fn_94__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t2_0]; omega)]
  unfold m2v2Fn_94__t2_0; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t1_0]; omega)]
  simp only [m2v2Fn_94__sz_t1_0, show 200 + k - 160 = 40 + k by omega]
  unfold m2v2Fn_94__t1_1; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t0_2]; omega)]
  unfold m2v2Fn_94__t0_2; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_c4]; omega)]
  simp only [m2v2Fn_94__sz_c4, show 40 + k - 40 = k by omega]

theorem fn94_op_c6 (k : Nat) (hk : k < 40) : m2v2FnOps_94[240 + k]'(by rw [m2v2FnOps_94_size]; omega) = m2v2Fn_94__c6[k]'(by rw [m2v2Fn_94__sz_c6]; omega) := by
  unfold m2v2FnOps_94; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t3_0]; omega)]
  unfold m2v2Fn_94__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t2_0]; omega)]
  unfold m2v2Fn_94__t2_0; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t1_0]; omega)]
  simp only [m2v2Fn_94__sz_t1_0, show 240 + k - 160 = 80 + k by omega]
  unfold m2v2Fn_94__t1_1; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t0_2]; omega)]
  simp only [m2v2Fn_94__sz_t0_2, show 80 + k - 80 = k by omega]
  unfold m2v2Fn_94__t0_3; exact Array.getElem_append_left (by rw [m2v2Fn_94__sz_c6]; omega)

theorem fn94_op_c7 (k : Nat) (hk : k < 40) : m2v2FnOps_94[280 + k]'(by rw [m2v2FnOps_94_size]; omega) = m2v2Fn_94__c7[k]'(by rw [m2v2Fn_94__sz_c7]; omega) := by
  unfold m2v2FnOps_94; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t3_0]; omega)]
  unfold m2v2Fn_94__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t2_0]; omega)]
  unfold m2v2Fn_94__t2_0; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t1_0]; omega)]
  simp only [m2v2Fn_94__sz_t1_0, show 280 + k - 160 = 120 + k by omega]
  unfold m2v2Fn_94__t1_1; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t0_2]; omega)]
  simp only [m2v2Fn_94__sz_t0_2, show 120 + k - 80 = 40 + k by omega]
  unfold m2v2Fn_94__t0_3; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_c6]; omega)]
  simp only [m2v2Fn_94__sz_c6, show 40 + k - 40 = k by omega]

theorem fn94_op_c8 (k : Nat) (hk : k < 40) : m2v2FnOps_94[320 + k]'(by rw [m2v2FnOps_94_size]; omega) = m2v2Fn_94__c8[k]'(by rw [m2v2Fn_94__sz_c8]; omega) := by
  unfold m2v2FnOps_94; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t3_0]; omega)]
  unfold m2v2Fn_94__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t2_0]; omega)]
  simp only [m2v2Fn_94__sz_t2_0, show 320 + k - 320 = k by omega]
  unfold m2v2Fn_94__t2_1; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t1_2]; omega)]
  unfold m2v2Fn_94__t1_2; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t0_4]; omega)]
  unfold m2v2Fn_94__t0_4; exact Array.getElem_append_left (by rw [m2v2Fn_94__sz_c8]; omega)

theorem fn94_op_c9 (k : Nat) (hk : k < 40) : m2v2FnOps_94[360 + k]'(by rw [m2v2FnOps_94_size]; omega) = m2v2Fn_94__c9[k]'(by rw [m2v2Fn_94__sz_c9]; omega) := by
  unfold m2v2FnOps_94; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t3_0]; omega)]
  unfold m2v2Fn_94__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t2_0]; omega)]
  simp only [m2v2Fn_94__sz_t2_0, show 360 + k - 320 = 40 + k by omega]
  unfold m2v2Fn_94__t2_1; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t1_2]; omega)]
  unfold m2v2Fn_94__t1_2; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t0_4]; omega)]
  unfold m2v2Fn_94__t0_4; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_c8]; omega)]
  simp only [m2v2Fn_94__sz_c8, show 40 + k - 40 = k by omega]

theorem fn94_op_c10 (k : Nat) (hk : k < 40) : m2v2FnOps_94[400 + k]'(by rw [m2v2FnOps_94_size]; omega) = m2v2Fn_94__c10[k]'(by rw [m2v2Fn_94__sz_c10]; omega) := by
  unfold m2v2FnOps_94; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t3_0]; omega)]
  unfold m2v2Fn_94__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t2_0]; omega)]
  simp only [m2v2Fn_94__sz_t2_0, show 400 + k - 320 = 80 + k by omega]
  unfold m2v2Fn_94__t2_1; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t1_2]; omega)]
  unfold m2v2Fn_94__t1_2; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t0_4]; omega)]
  simp only [m2v2Fn_94__sz_t0_4, show 80 + k - 80 = k by omega]
  unfold m2v2Fn_94__t0_5; exact Array.getElem_append_left (by rw [m2v2Fn_94__sz_c10]; omega)

theorem fn94_op_c11 (k : Nat) (hk : k < 40) : m2v2FnOps_94[440 + k]'(by rw [m2v2FnOps_94_size]; omega) = m2v2Fn_94__c11[k]'(by rw [m2v2Fn_94__sz_c11]; omega) := by
  unfold m2v2FnOps_94; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t3_0]; omega)]
  unfold m2v2Fn_94__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t2_0]; omega)]
  simp only [m2v2Fn_94__sz_t2_0, show 440 + k - 320 = 120 + k by omega]
  unfold m2v2Fn_94__t2_1; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t1_2]; omega)]
  unfold m2v2Fn_94__t1_2; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t0_4]; omega)]
  simp only [m2v2Fn_94__sz_t0_4, show 120 + k - 80 = 40 + k by omega]
  unfold m2v2Fn_94__t0_5; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_c10]; omega)]
  simp only [m2v2Fn_94__sz_c10, show 40 + k - 40 = k by omega]

theorem fn94_op_c12 (k : Nat) (hk : k < 40) : m2v2FnOps_94[480 + k]'(by rw [m2v2FnOps_94_size]; omega) = m2v2Fn_94__c12[k]'(by rw [m2v2Fn_94__sz_c12]; omega) := by
  unfold m2v2FnOps_94; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t3_0]; omega)]
  unfold m2v2Fn_94__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t2_0]; omega)]
  simp only [m2v2Fn_94__sz_t2_0, show 480 + k - 320 = 160 + k by omega]
  unfold m2v2Fn_94__t2_1; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t1_2]; omega)]
  simp only [m2v2Fn_94__sz_t1_2, show 160 + k - 160 = k by omega]
  unfold m2v2Fn_94__t1_3; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t0_6]; omega)]
  unfold m2v2Fn_94__t0_6; exact Array.getElem_append_left (by rw [m2v2Fn_94__sz_c12]; omega)

theorem fn94_op_c13 (k : Nat) (hk : k < 40) : m2v2FnOps_94[520 + k]'(by rw [m2v2FnOps_94_size]; omega) = m2v2Fn_94__c13[k]'(by rw [m2v2Fn_94__sz_c13]; omega) := by
  unfold m2v2FnOps_94; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t3_0]; omega)]
  unfold m2v2Fn_94__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t2_0]; omega)]
  simp only [m2v2Fn_94__sz_t2_0, show 520 + k - 320 = 200 + k by omega]
  unfold m2v2Fn_94__t2_1; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t1_2]; omega)]
  simp only [m2v2Fn_94__sz_t1_2, show 200 + k - 160 = 40 + k by omega]
  unfold m2v2Fn_94__t1_3; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t0_6]; omega)]
  unfold m2v2Fn_94__t0_6; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_c12]; omega)]
  simp only [m2v2Fn_94__sz_c12, show 40 + k - 40 = k by omega]

theorem fn94_op_c14 (k : Nat) (hk : k < 40) : m2v2FnOps_94[560 + k]'(by rw [m2v2FnOps_94_size]; omega) = m2v2Fn_94__c14[k]'(by rw [m2v2Fn_94__sz_c14]; omega) := by
  unfold m2v2FnOps_94; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t3_0]; omega)]
  unfold m2v2Fn_94__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t2_0]; omega)]
  simp only [m2v2Fn_94__sz_t2_0, show 560 + k - 320 = 240 + k by omega]
  unfold m2v2Fn_94__t2_1; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t1_2]; omega)]
  simp only [m2v2Fn_94__sz_t1_2, show 240 + k - 160 = 80 + k by omega]
  unfold m2v2Fn_94__t1_3; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t0_6]; omega)]
  simp only [m2v2Fn_94__sz_t0_6, show 80 + k - 80 = k by omega]
  unfold m2v2Fn_94__t0_7; exact Array.getElem_append_left (by rw [m2v2Fn_94__sz_c14]; omega)

theorem fn94_op_c15 (k : Nat) (hk : k < 40) : m2v2FnOps_94[600 + k]'(by rw [m2v2FnOps_94_size]; omega) = m2v2Fn_94__c15[k]'(by rw [m2v2Fn_94__sz_c15]; omega) := by
  unfold m2v2FnOps_94; rw [Array.getElem_append_left (by rw [m2v2Fn_94__sz_t3_0]; omega)]
  unfold m2v2Fn_94__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t2_0]; omega)]
  simp only [m2v2Fn_94__sz_t2_0, show 600 + k - 320 = 280 + k by omega]
  unfold m2v2Fn_94__t2_1; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t1_2]; omega)]
  simp only [m2v2Fn_94__sz_t1_2, show 280 + k - 160 = 120 + k by omega]
  unfold m2v2Fn_94__t1_3; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t0_6]; omega)]
  simp only [m2v2Fn_94__sz_t0_6, show 120 + k - 80 = 40 + k by omega]
  unfold m2v2Fn_94__t0_7; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_c14]; omega)]
  simp only [m2v2Fn_94__sz_c14, show 40 + k - 40 = k by omega]

theorem fn94_op_c16 (k : Nat) (hk : k < 39) : m2v2FnOps_94[640 + k]'(by rw [m2v2FnOps_94_size]; omega) = m2v2Fn_94__c16[k]'(by rw [m2v2Fn_94__sz_c16]; omega) := by
  unfold m2v2FnOps_94; rw [Array.getElem_append_right (by rw [m2v2Fn_94__sz_t3_0]; omega)]
  simp only [m2v2Fn_94__sz_t3_0, show 640 + k - 640 = k by omega]

/-! ## Section 2: `blob4` Lifting & Installation Helpers -/

/-- Lift any `blob1` `FnSpec` to an arbitrary `HasWhirM2V2Blob4Table fn4`. -/
theorem fnSpec_lift_blob4 {bodyOps : Array Opcode} {spec : _} (hspec : FnSpec bodyOps spec) :
    FnSpec bodyOps (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
      HasWhirM2V2Blob4Table fn ∧ fnOut = fn ∧
      spec tx idx cfg whirM2V2_fnTable sin alt cost sout altOut whirM2V2_fnTable) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨htbl4, rfl, hpre⟩ cs ctrl hact
  exact fnSpec_lift_to_ext hspec hpre (fnTableExtends_blob4 htbl4) cs ctrl hact

private theorem t1_fnLookup_none_of_keys {tbl : List (ByteArray × ByteArray)} {k : ByteArray}
    (hall : (tbl.map Prod.fst).all (fun x => !(x == k)) = true) :
    fnLookup tbl k = none := by
  induction tbl with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hall
    simp only [fnLookup, hall.1]
    exact ih hall.2

private theorem t1_fnLookup_append_none {a b : List (ByteArray × ByteArray)} {k : ByteArray}
    (ha : fnLookup a k = none) : fnLookup (a ++ b) k = fnLookup b k := by
  induction a with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.cons_append, fnLookup] at ha ⊢
    cases h : (hd.1 == k)
    · rw [h] at ha; exact ih ha
    · rw [h] at ha; cases ha

theorem t1_fnLookup_82_none (tail : List (ByteArray × ByteArray))
    (hdisj82 : fnLookup tail (ByteArray.mk #[0x82]) = none) :
    fnLookup (whirM2V2_fnTable ++ tail) (ByteArray.mk #[0x82]) = none := by
  have hbase : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x82]) = none := by
    have hall : (whirM2V2_fnTable.map Prod.fst).all (fun x => !(x == ByteArray.mk #[0x82])) = true := by
      simp only [whirM2V2_fnTable, List.map_cons, List.map_nil]; decide
    exact t1_fnLookup_none_of_keys hall
  rw [t1_fnLookup_append_none hbase]; exact hdisj82

theorem t1_blob4_disj (tail : List (ByteArray × ByteArray))
    (hdisjB4 : ∀ id ∈ whirM2V2_blob4_defPairs.map Prod.fst, fnLookup tail id = none) :
    ∀ id ∈ whirM2V2_blob4_defPairs.map Prod.fst,
      fnLookup ((ByteArray.mk #[0x82], whirM2V2_blob4) :: whirM2V2_fnTable ++ tail) id = none := by
  have hbase : ∀ id ∈ whirM2V2_blob4_defPairs.map Prod.fst,
      fnLookup ((ByteArray.mk #[0x82], whirM2V2_blob4) :: whirM2V2_fnTable) id = none := by
    have hall : (whirM2V2_blob4_defPairs.map Prod.fst).all
        (fun id => (ByteArray.mk #[0x82] :: whirM2V2_fnTable.map Prod.fst).all (fun x => !(x == id))) = true := by
      simp only [whirM2V2_blob4_defPairs, whirM2V2_fnTable, List.map_cons, List.map_nil]; decide
    intro id hid
    have h := List.all_eq_true.mp hall id hid
    exact t1_fnLookup_none_of_keys (tbl := (ByteArray.mk #[0x82], whirM2V2_blob4) :: whirM2V2_fnTable) h
  intro id hid
  change fnLookup (((ByteArray.mk #[0x82], whirM2V2_blob4) :: whirM2V2_fnTable) ++ tail) id = none
  rw [t1_fnLookup_append_none (hbase id hid)]
  exact hdisjB4 id hid

/-- Generic `OP_DEFINE` Hoare step combinator. -/
theorem t1_rt_define {ops ip cs fnId body rest alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opDefine)
    (hlen : fnId.size ≤ 7) (hfresh : fnLookup fn fnId = none)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := rest, altStack := alt,
                        controlStack := ctrl, fnTable := (fnId, body) :: fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := fnId :: body :: rest, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd := by
  have h1 : RunsTo 1 { ops, ip, codeSep := cs, stack := fnId :: body :: rest, altStack := alt,
                        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := ip + 1, codeSep := cs, stack := rest, altStack := alt,
        controlStack := ctrl, fnTable := (fnId, body) :: fn, tx, inputIndex := idx, cfg, error := none } := by
    apply runsTo_step_eq _ _ .opDefine rfl hip hop
    have hle : fnId.data.size ≤ 7 := hlen
    have hle2 : fnId.data.size ≤ cfg.maxFunctionIdLength := Nat.le_trans hle hcfg.2.2.2
    have hnot : ¬ (cfg.maxFunctionIdLength < fnId.data.size) := Nat.not_lt.mpr hle2
    simp [stepOne, stepActive, hact, hcfg.1, hcfg.2.1, hcfg.2.2.1, hnot, hfresh, ByteArray.size]
  exact runsTo_trans h1 hnext

/-- Certified `FnSpec` wrapper for invoking `whirM2V2_blob4_ops` (`9` ops installing `blob4`'s 3 defs). -/
theorem cert_m2v2_blob4_install_fnSpec :
    FnSpec whirM2V2_blob4_ops (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 9 ∧ sout = sin ∧ altOut = alt ∧
      ∃ tail,
        (∀ id ∈ whirM2V2_blob4_defPairs.map Prod.fst, fnLookup tail id = none) ∧
        fn = (ByteArray.mk #[0x82], whirM2V2_blob4) :: whirM2V2_fnTable ++ tail ∧
        fnOut = whirM2V2_blob4_fnTable ++ (ByteArray.mk #[0x82], whirM2V2_blob4) :: whirM2V2_fnTable ++ tail) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, hcost, hsout, halt, tail, hdisj, hfn, hfnOut⟩
  subst hcost; subst hsout; subst halt; subst hfn; subst hfnOut
  have hd := t1_blob4_disj tail hdisj
  have hmem24 : ByteArray.mk #[0x24] ∈ whirM2V2_blob4_defPairs.map Prod.fst := by
    simp only [whirM2V2_blob4_defPairs, whirM2V2_blob4_fnTable, List.reverse_cons, List.reverse_nil,
               List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.mem_cons, true_or, or_true]
  have hmem25 : ByteArray.mk #[0x25] ∈ whirM2V2_blob4_defPairs.map Prod.fst := by
    simp only [whirM2V2_blob4_defPairs, whirM2V2_blob4_fnTable, List.reverse_cons, List.reverse_nil,
               List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.mem_cons, true_or, or_true]
  have hmem26 : ByteArray.mk #[0x26] ∈ whirM2V2_blob4_defPairs.map Prod.fst := by
    simp only [whirM2V2_blob4_defPairs, whirM2V2_blob4_fnTable, List.reverse_cons, List.reverse_nil,
               List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.mem_cons, true_or, or_true]
  have hd24 : fnLookup ((ByteArray.mk #[0x82], whirM2V2_blob4) :: whirM2V2_fnTable ++ tail) (ByteArray.mk #[0x24]) = none :=
    hd _ hmem24
  have hd25 : fnLookup ((ByteArray.mk #[0x24], m2v2B4FnBody_0) :: (ByteArray.mk #[0x82], whirM2V2_blob4) :: whirM2V2_fnTable ++ tail) (ByteArray.mk #[0x25]) = none := by
    change (if (ByteArray.mk #[0x24] == ByteArray.mk #[0x25]) then some m2v2B4FnBody_0 else fnLookup ((ByteArray.mk #[0x82], whirM2V2_blob4) :: whirM2V2_fnTable ++ tail) (ByteArray.mk #[0x25])) = none
    rw [show (ByteArray.mk #[0x24] == ByteArray.mk #[0x25]) = false by decide, if_neg (by decide)]
    exact hd _ hmem25
  have hd26 : fnLookup ((ByteArray.mk #[0x25], m2v2B4FnBody_1) :: (ByteArray.mk #[0x24], m2v2B4FnBody_0) :: (ByteArray.mk #[0x82], whirM2V2_blob4) :: whirM2V2_fnTable ++ tail) (ByteArray.mk #[0x26]) = none := by
    change (if (ByteArray.mk #[0x25] == ByteArray.mk #[0x26]) then some m2v2B4FnBody_1
      else if (ByteArray.mk #[0x24] == ByteArray.mk #[0x26]) then some m2v2B4FnBody_0
      else fnLookup ((ByteArray.mk #[0x82], whirM2V2_blob4) :: whirM2V2_fnTable ++ tail) (ByteArray.mk #[0x26])) = none
    rw [show (ByteArray.mk #[0x25] == ByteArray.mk #[0x26]) = false by decide,
        show (ByteArray.mk #[0x24] == ByteArray.mk #[0x26]) = false by decide,
        if_neg (by decide), if_neg (by decide)]
    exact hd _ hmem26
  have h1data : m2v2B4FnBody_1.data.size = 30 := m2v2B4FnBody_1_size
  rw [whirM2V2_blob4_ops_size]
  apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))) = 9)
  apply rt_push .pushData2 m2v2B4FnBody_0 hcfg hact (by decide) rfl
    (by simp only [isMinimalPush, ByteArray.size, m2v2B4FnBody_0_data_size]; decide) (by rw [m2v2B4FnBody_0_data_size]; decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x24]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply t1_rt_define hcfg hact (by decide) rfl (by decide) hd24
  apply rt_push (.direct 30) m2v2B4FnBody_1 hcfg hact (by decide) rfl
    (by simp only [isMinimalPush, ByteArray.size, h1data]; decide)
    (by rw [h1data]; decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x25]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply t1_rt_define hcfg hact (by decide) rfl (by decide) hd25
  apply rt_push .pushData2 m2v2B4FnBody_2 hcfg hact (by decide) rfl
    (by simp only [isMinimalPush, ByteArray.size, m2v2B4FnBody_2_data_size]; decide) (by rw [m2v2B4FnBody_2_data_size]; decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x26]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply t1_rt_define hcfg hact (by decide) rfl (by decide) hd26
  exact runsTo_refl _

/-! ## Section 3: Constants, Algebraic Helpers & Pure Separate Specifications -/

def M2V2_W24_64 : Int := 16905767614792059275
def M2V2_W23_INV : Int := 10516896061424301529
def M2V2_T1_COSET_INV : Int := 11143297345130450484
def M2V2_INV_16 : Int := 17293822565076172801

theorem t1_w24_64_canon : FpCanon M2V2_W24_64 := by unfold M2V2_W24_64 FpCanon P pGoldilocks; decide
theorem t1_w23_inv_canon : FpCanon M2V2_W23_INV := by unfold M2V2_W23_INV FpCanon P pGoldilocks; decide
theorem t1_coset_inv_canon : FpCanon M2V2_T1_COSET_INV := by unfold M2V2_T1_COSET_INV FpCanon P pGoldilocks; decide
theorem t1_inv_16_canon : FpCanon M2V2_INV_16 := by unfold M2V2_INV_16 FpCanon P pGoldilocks; decide

theorem t1_mul_fits {a b : Int} (ha : FpCanon a) (hb : FpCanon b) : FitsNum (a * b) := by
  have hP8 : P < Int.ofNat (256 ^ 8) := by unfold P pGoldilocks; decide
  have ha8 : a < Int.ofNat (256 ^ 8) := Int.lt_trans ha.2 hP8
  have hb8 : b < Int.ofNat (256 ^ 8) := Int.lt_trans hb.2 hP8
  have hmul : a * b < Int.ofNat (256 ^ 16) := by
    have h1 : a * b ≤ a * Int.ofNat (256 ^ 8) := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hb8) ha.1
    have h2 : a * Int.ofNat (256 ^ 8) < Int.ofNat (256 ^ 8) * Int.ofNat (256 ^ 8) :=
      Int.mul_lt_mul_of_pos_right ha8 (by decide)
    have h3 : Int.ofNat (256 ^ 8) * Int.ofNat (256 ^ 8) = Int.ofNat (256 ^ 16) := by decide
    rw [← h3]; exact Int.lt_of_le_of_lt h1 h2
  have hnn : 0 ≤ a * b := Int.mul_nonneg ha.1 hb.1
  exact fitsNum_of_natAbs_lt (a * b) 16 (by decide)
    (Int.ofNat_lt.mp (by rw [Int.natAbs_of_nonneg hnn]; exact hmul))

theorem t1_enc_w24_64 :
    ByteArray.mk #[0x8b, 0xc9, 0xfb, 0x36, 0x13, 0x5a, 0x9d, 0xea, 0x00] = encodeScriptNum M2V2_W24_64 :=
  (encodeScriptNum_of_pos_bytes 16905767614792059275 [0x8b, 0xc9, 0xfb, 0x36, 0x13, 0x5a, 0x9d, 0xea]
    (ByteArray.mk #[0x8b, 0xc9, 0xfb, 0x36, 0x13, 0x5a, 0x9d, 0xea, 0x00])
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t1_enc_w23_inv :
    ByteArray.mk #[0xd9, 0x75, 0xe6, 0x38, 0x3f, 0x85, 0xf3, 0x91, 0x00] = encodeScriptNum M2V2_W23_INV :=
  (encodeScriptNum_of_pos_bytes 10516896061424301529 [0xd9, 0x75, 0xe6, 0x38, 0x3f, 0x85, 0xf3, 0x91]
    (ByteArray.mk #[0xd9, 0x75, 0xe6, 0x38, 0x3f, 0x85, 0xf3, 0x91, 0x00])
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t1_enc_coset_inv :
    ByteArray.mk #[0x34, 0xce, 0x0d, 0x4b, 0xe5, 0xf1, 0xa4, 0x9a, 0x00] = encodeScriptNum M2V2_T1_COSET_INV :=
  (encodeScriptNum_of_pos_bytes 11143297345130450484 [0x34, 0xce, 0x0d, 0x4b, 0xe5, 0xf1, 0xa4, 0x9a]
    (ByteArray.mk #[0x34, 0xce, 0x0d, 0x4b, 0xe5, 0xf1, 0xa4, 0x9a, 0x00])
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t1_enc_inv_16 :
    ByteArray.mk #[0x01, 0x00, 0x00, 0x10, 0xff, 0xff, 0xff, 0xef, 0x00] = encodeScriptNum M2V2_INV_16 :=
  (encodeScriptNum_of_pos_bytes 17293822565076172801 [0x01, 0x00, 0x00, 0x10, 0xff, 0xff, 0xff, 0xef]
    (ByteArray.mk #[0x01, 0x00, 0x00, 0x10, 0xff, 0xff, 0xff, 0xef, 0x00])
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t1_enc_288 : ByteArray.mk #[0x20, 0x01] = encodeScriptNum (Int.ofNat 288) :=
  (encodeScriptNum_of_pos_bytes 288 [0x20, 0x01] (ByteArray.mk #[0x20, 0x01])
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t1_enc_96 : ByteArray.mk #[0x60] = encodeScriptNum (Int.ofNat 96) :=
  (encodeScriptNum_of_pos_bytes 96 [0x60] (ByteArray.mk #[0x60])
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t1_enc_400 : ByteArray.mk #[0x90, 0x01] = encodeScriptNum (Int.ofNat 400) :=
  (encodeScriptNum_of_pos_bytes 400 [0x90, 0x01] (ByteArray.mk #[0x90, 0x01])
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t1_enc_384 : ByteArray.mk #[0x80, 0x01] = encodeScriptNum (Int.ofNat 384) :=
  (encodeScriptNum_of_pos_bytes 384 [0x80, 0x01] (ByteArray.mk #[0x80, 0x01])
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t1_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] (ByteArray.mk #[0x18])
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t1_enc_128 : ByteArray.mk #[0x80, 0x00] = encodeScriptNum (Int.ofNat 128) :=
  (encodeScriptNum_of_pos_bytes 128 [0x80] (ByteArray.mk #[0x80, 0x00])
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t1_enc_5529 : ByteArray.mk #[0x99, 0x15] = encodeScriptNum (Int.ofNat 5529) :=
  (encodeScriptNum_of_pos_bytes 5529 [0x99, 0x15] (ByteArray.mk #[0x99, 0x15])
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem t1_enc_5044 : ByteArray.mk #[0xb4, 0x13] = encodeScriptNum (Int.ofNat 5044) :=
  (encodeScriptNum_of_pos_bytes 5044 [0xb4, 0x13] (ByteArray.mk #[0xb4, 0x13])
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

/-- Tree-0B folded evaluation point `u64(q) = ((W24_64^q mod P) * COSET_64) mod P`. -/
def m2v2T0U64 (q : Nat) : Int :=
  (((M2V2_W24_64 ^ q) % P) * M2V2_COSET_64) % P

/-- Tree-1 inverse evaluation point `ybi1(q) = ((W23_INV^q mod P) * T1_COSET_INV) mod P`. -/
def m2v2T1Ybi (q : Nat) : Int :=
  (((M2V2_W23_INV ^ q) % P) * M2V2_T1_COSET_INV) % P

theorem m2v2T1Ybi_canon (q : Nat) : FpCanon (m2v2T1Ybi q) :=
  ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩

theorem m2v2T0U64_canon (q : Nat) : FpCanon (m2v2T0U64 q) :=
  ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩

private theorem t1_mul4_rearr (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a b (c * d), ← Int.mul_assoc b c d, Int.mul_comm b c,
      Int.mul_assoc c b d, ← Int.mul_assoc a c (b * d)]

/-- Every Tree-1 inverse point `m2v2T1Ybi q` is strictly positive (`≠ 0 mod P`, since both
    `M2V2_W23_INV` and `M2V2_T1_COSET_INV` are units modulo `P`). -/
theorem m2v2T1Ybi_pos (q : Nat) : 0 < m2v2T1Ybi q := by
  have hge := (m2v2T1Ybi_canon q).1
  suffices hne : m2v2T1Ybi q ≠ 0 by omega
  intro h0
  let wInv : Int := 1213594585890690845
  have hw1 : (M2V2_W23_INV * wInv) % P = 1 := by unfold M2V2_W23_INV wInv P pGoldilocks; decide
  have hc1 : (M2V2_T1_COSET_INV * M2V2_COSET_64) % P = 1 := by
    unfold M2V2_T1_COSET_INV M2V2_COSET_64 P pGoldilocks; decide
  have hpow : ∀ n : Nat, ((M2V2_W23_INV ^ n) * (wInv ^ n)) % P = 1 := by
    intro n; induction n with
    | zero => unfold P pGoldilocks; decide
    | succ k ih =>
      have hre : (M2V2_W23_INV ^ (k + 1)) * (wInv ^ (k + 1)) =
          (M2V2_W23_INV ^ k * wInv ^ k) * (M2V2_W23_INV * wInv) := by
        simp only [Int.pow_succ]; exact t1_mul4_rearr _ _ _ _
      rw [hre, Int.mul_emod, ih, hw1]; unfold P pGoldilocks; decide
  have h1 : (((M2V2_W23_INV ^ q) % P) * M2V2_T1_COSET_INV) % P = ((M2V2_W23_INV ^ q) * M2V2_T1_COSET_INV) % P := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have hprod : (m2v2T1Ybi q * (wInv ^ q * M2V2_COSET_64)) % P = 1 := by
    unfold m2v2T1Ybi
    rw [h1, Int.mul_emod, Int.emod_emod, ← Int.mul_emod,
        t1_mul4_rearr (M2V2_W23_INV ^ q) M2V2_T1_COSET_INV (wInv ^ q) M2V2_COSET_64,
        Int.mul_emod, hpow q, hc1]
    unfold P pGoldilocks; decide
  rw [h0, Int.zero_mul, Int.zero_emod] at hprod
  cases hprod

/-- Pure mathematical 4-level extension-field WHIR leaf fold (`FOLD_EXT_K4`, no `pack17`). -/
def m2v2FoldExtK4EF3 (a2 a3 a4 a5 : EF3) (leaf384 : ByteArray) (ybi : Int) : EF3 × Int :=
  let y2 := (ybi * ybi) % P
  let y4 := (y2 * y2) % P
  let y8 := (y4 * y4) % P
  let y16 := (y8 * y8) % P
  (t0Fold4EF3 a2 a3 a4 a5 ybi y2 y4 y8 (m2v2DecodeEF3Slice leaf384 0 16).reverse, y16)

theorem foldExtK4Spec_packedBound (a2 a3 a4 a5 : EF3) (leaf384 : ByteArray) (ybi : Int)
    (ha2 : a2.canonical) (ha3 : a3.canonical) (ha4 : a4.canonical) (ha5 : a5.canonical)
    (hCan : ∀ j < 16, (decodeEF3_24 (leaf384.extract (24 * j) (24 * (j + 1)))).canonical)
    (hybi : FpCanon ybi) :
    PackedBound (109 * PNat ^ 2) (foldExtK4Spec a2 a3 a4 a5 leaf384 ybi).1 := by
  unfold foldExtK4Spec; dsimp only
  have hy : ∀ x : Int, FpCanon ((x * x) % P) := fun x =>
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hlen : ((m2v2DecodeEF3Slice leaf384 0 16).reverse.map pack17).length = 16 := by
    simp [m2v2DecodeEF3Slice]
  have hws : ∀ w ∈ (m2v2DecodeEF3Slice leaf384 0 16).reverse.map pack17, PackedBound (4 * PNat ^ 2) w := by
    intro w hw
    simp only [m2v2DecodeEF3Slice, List.mem_map, List.mem_reverse, List.mem_range] at hw
    rcases hw with ⟨e, ⟨i, hi, rfl⟩, rfl⟩
    have h1 : PNat ≤ 4 * PNat ^ 2 := by unfold PNat; decide
    exact packedBound_mono h1 (pack17_packedBound _ (by simpa [Nat.zero_add, Nat.mul_add] using hCan i hi))
  exact t0Fold4Spec_packedBound a2 a3 a4 a5 _ _ _ _ _ ha2 ha3 ha4 ha5 hybi (hy _) (hy _) (hy _) hlen hws

theorem unpack17_foldExtK4Spec (a2 a3 a4 a5 : EF3) (leaf384 : ByteArray) (ybi : Int)
    (ha2 : a2.canonical) (ha3 : a3.canonical) (ha4 : a4.canonical) (ha5 : a5.canonical)
    (hCan : ∀ j < 16, (decodeEF3_24 (leaf384.extract (24 * j) (24 * (j + 1)))).canonical)
    (hybi : FpCanon ybi) :
    unpack17 (foldExtK4Spec a2 a3 a4 a5 leaf384 ybi).1 =
      (m2v2FoldExtK4EF3 a2 a3 a4 a5 leaf384 ybi).1 := by
  unfold foldExtK4Spec m2v2FoldExtK4EF3; dsimp only
  have hy : ∀ x : Int, FpCanon ((x * x) % P) := fun x =>
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hlen : ((m2v2DecodeEF3Slice leaf384 0 16).reverse.map pack17).length = 16 := by
    simp [m2v2DecodeEF3Slice]
  have hws : ∀ w ∈ (m2v2DecodeEF3Slice leaf384 0 16).reverse.map pack17, PackedBound (4 * PNat ^ 2) w := by
    intro w hw
    simp only [m2v2DecodeEF3Slice, List.mem_map, List.mem_reverse, List.mem_range] at hw
    rcases hw with ⟨e, ⟨i, hi, rfl⟩, rfl⟩
    have h1 : PNat ≤ 4 * PNat ^ 2 := by unfold PNat; decide
    exact packedBound_mono h1 (pack17_packedBound _ (by simpa [Nat.zero_add, Nat.mul_add] using hCan i hi))
  rw [unpack17_t0Fold4Spec a2 a3 a4 a5 _ _ _ _ _ ha2 ha3 ha4 ha5 hybi (hy _) (hy _) (hy _) hlen hws]
  apply congrArg (t0Fold4EF3 a2 a3 a4 a5 ybi _ _ _)
  have hmap : ((m2v2DecodeEF3Slice leaf384 0 16).reverse.map pack17).map unpack17 =
      (m2v2DecodeEF3Slice leaf384 0 16).reverse.map id := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e he
    simp only [m2v2DecodeEF3Slice, List.mem_reverse, List.mem_map, List.mem_range] at he
    rcases he with ⟨i, hi, rfl⟩
    exact unpack17_pack17 _ (by simpa [Nat.zero_add, Nat.mul_add] using hCan i hi)
  rw [hmap, List.map_id]

theorem foldExtK4Spec_snd_canon (a2 a3 a4 a5 : EF3) (leaf384 : ByteArray) (ybi : Int) :
    FpCanon (foldExtK4Spec a2 a3 a4 a5 leaf384 ybi).2 :=
  ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩

/-- **Separate Mathematical Specification of the Shared Tree-1 Epilogue (`ip = 505..678`):**
    When `n1 = 0`, trivially valid; when `1 ≤ n1 ≤ 7`, reads the 256-coefficient final univariate
    polynomial `fp6144 = inp2[5532..8604) ++ inp0[5047..8119)` and `alphas1 = shared[288..384)`
    (`a2..a5`), and asserts that for every Tree-1 query `i < n1`, the 4-level WHIR extension-field
    fold `m2v2FoldExtK4EF3 a2 a3 a4 a5 leaf384_i (m2v2T1Ybi q_i)` scaled by `u^255 · 16⁻¹ mod P`
    equals the degree-255 univariate polynomial evaluation `m2v2EvalFinalPoly256Spec coeffs.reverse u`. -/
def WhirM2V2RoleT1EpilogueValid (tx : Tx) (shared qList leavesAct : ByteArray) (n1 : Nat) : Prop :=
  shared.size = 1151 ∧ n1 ≤ 7 ∧ qList.size = 4 * n1 ∧ leavesAct.size = 400 * n1 ∧
  (n1 = 0 ∨
    ∃ (inp0 inp2 : TxInput),
      tx.inputs[0]? = some inp0 ∧
      8119 ≤ inp0.unlockingBytecode.size ∧ inp0.unlockingBytecode.size ≤ 10000 ∧
      inp0.unlockingBytecode.extract 5044 5047 = ByteArray.mk #[0x4d, 0x00, 0x0c] ∧
      tx.inputs[2]? = some inp2 ∧
      8604 ≤ inp2.unlockingBytecode.size ∧ inp2.unlockingBytecode.size ≤ 10000 ∧
      inp2.unlockingBytecode.extract 5529 5532 = ByteArray.mk #[0x4d, 0x00, 0x0c] ∧
      let fp6144 := inp2.unlockingBytecode.extract 5532 8604 ++ inp0.unlockingBytecode.extract 5047 8119
      let coeffs := m2v2DecodeEF3Slice fp6144 0 256
      (∀ i < 256, (coeffs.getD i EF3.zero).canonical) ∧
      let a2 := decodeEF3_24 (shared.extract 288 312)
      let a3 := decodeEF3_24 (shared.extract 312 336)
      let a4 := decodeEF3_24 (shared.extract 336 360)
      let a5 := decodeEF3_24 (shared.extract 360 384)
      a2.canonical ∧ a3.canonical ∧ a4.canonical ∧ a5.canonical ∧
      ∀ i < n1,
        let q := readU32LE qList (4 * i)
        let leaf384 := leavesAct.extract (400 * i) (400 * i + 384)
        q < 2 ^ 24 ∧
        (∀ j < 16, (decodeEF3_24 (leaf384.extract (24 * j) (24 * (j + 1)))).canonical) ∧
        let (folded, u) := m2v2FoldExtK4EF3 a2 a3 a4 a5 leaf384 (m2v2T1Ybi q)
        EF3.scale folded ((b4Pow u 255 * M2V2_INV_16) % P) =
          m2v2EvalFinalPoly256Spec coeffs.reverse u)

/-- **Complete Separate Mathematical Specification of IN 6 (`T1-A+CODE_FIN`, `ROLE_T1` `idx = 6`):**
    Verifies witness framing (`mk0Shard3: 2016 B`, `mk1Shard1: 1472 B`, `blob4 = whirM2V2_blob4`,
    `leaves1A: 2800 B`, `out6: 248 B`), Tree-0B `gamma1`-weighted `eq`-power sum matching
    `out6[0..24)` (zero when `m0 ≤ 11`), Tree-1A non-malleable zero-padding (`n1A = min(m1, 7)`),
    400 B SHA-256 leaf commitments zero-padded to 224 B matching `out6[24..248)`, and the shared
    Tree-1 WHIR fold + degree-255 final-polynomial verification (`WhirM2V2RoleT1EpilogueValid`). -/
def WhirM2V2RoleT1AValid (tx : Tx) (mk0Shard3 mk1Shard1 blob4 leaves1A out6 : ByteArray) : Prop :=
  mk0Shard3.size = 2016 ∧ mk1Shard1.size = 1472 ∧
  blob4 = whirM2V2_blob4 ∧
  leaves1A.size = 2800 ∧ out6.size = 248 ∧
  ∃ (inp0 : TxInput) (m0 m1 : Nat),
    tx.inputs[0]? = some inp0 ∧
    9273 ≤ inp0.unlockingBytecode.size ∧ inp0.unlockingBytecode.size ≤ 10000 ∧
    inp0.unlockingBytecode.extract 8119 8122 = ByteArray.mk #[0x4d, 0x7f, 0x04] ∧
    let shared := inp0.unlockingBytecode.extract 8122 9273
    -- Tree-0 query list (`1 ≤ m0 ≤ 19`) + Tree-0B `eq`-power `gamma1` sum in `out6[0..24)`
    1 ≤ m0 ∧ m0 ≤ 19 ∧
    decodeNatLE (shared.extract 984 985).data.toList = m0 ∧
    shared.extract (985 + 4 * m0) 1061 = m2v2ZeroBytes (76 - 4 * m0) ∧
    (let n0B := m0 - 11
     if n0B = 0 then
       out6.extract 0 24 = m2v2ZeroBytes 24
     else
       let q0B := shared.extract (985 + 4 * (m0 - n0B)) (985 + 4 * m0)
       (∀ i < n0B, readU32LE q0B (4 * i) < 2 ^ 24) ∧
       (∀ j < 12, (decodeEF3_24 (shared.extract (288 + 24 * j) (288 + 24 * (j + 1)))).canonical) ∧
       let gam1 := decodeEF3_24 (shared.extract 960 984)
       gam1.canonical ∧
       let entries := quadTableEntries (shared.extract 288 576) 6
       let wsB := (List.range n0B).map (fun i =>
         m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U64 (readU32LE q0B (4 * i))))
       let mults := shared.extract 1061 1080
       let sumWB := m2v2T0BGamAccum mults 11 (11 + n0B) gam1 wsB 0 19 (EF3.mul gam1 gam1) EF3.zero
       out6.extract 0 24 = encodeEF3_24 sumWB) ∧
    -- Tree-1 query list (`1 ≤ m1 ≤ 14`) + Tree-1A leaf commitments in `out6[24..248)`
    1 ≤ m1 ∧ m1 ≤ 14 ∧
    decodeNatLE (shared.extract 1080 1081).data.toList = m1 ∧
    shared.extract (1081 + 4 * m1) 1137 = m2v2ZeroBytes (56 - 4 * m1) ∧
    let n1A := min m1 7
    let q1A := shared.extract 1081 (1081 + 4 * n1A)
    let leaves1AAct := leaves1A.extract 0 (400 * n1A)
    leaves1A.extract (400 * n1A) 2800 = m2v2ZeroBytes (2800 - 400 * n1A) ∧
    out6.extract 24 248 = m2v2HashChunks 400 leaves1AAct 0 n1A ++ m2v2ZeroBytes ((7 - n1A) * 32) ∧
    WhirM2V2RoleT1EpilogueValid tx shared q1A leaves1AAct n1A

/-- **Complete Separate Mathematical Specification of IN 7 (`T1-B+MK1`, `ROLE_T1` `idx = 7`):**
    Verifies witness framing (`leaves1B: 2800 B`, `s1Count2: 2 B`), cross-input `blob4` load from
    IN 6 (`3053..6400`), 2-shard Tree-1 Merkle sibling reassembly (`mk1Shard0: 7104 B` +
    IN 6 `mk1Shard1: 1472 B`) with non-malleable zero-padding, Tree-1B leaf hashing + IN 6
    `out6[24..24+32*n1A)` merge, height-23 `MERKLE_PRUNED_N` (`m2v2MerklePrunedNSpec`) against
    `shared[32..64)`, and the shared Tree-1 WHIR fold + degree-255 final-polynomial verification. -/
def WhirM2V2RoleT1BValid (tx : Tx) (mk1Shard0 s1Count2 leaves1B : ByteArray) : Prop :=
  leaves1B.size = 2800 ∧ s1Count2.size = 2 ∧ mk1Shard0.size = 7104 ∧
  ∃ (inp0 inp6 : TxInput) (m1 : Nat),
    tx.inputs[0]? = some inp0 ∧
    9273 ≤ inp0.unlockingBytecode.size ∧ inp0.unlockingBytecode.size ≤ 10000 ∧
    inp0.unlockingBytecode.extract 8119 8122 = ByteArray.mk #[0x4d, 0x7f, 0x04] ∧
    tx.inputs[6]? = some inp6 ∧
    7875 ≤ inp6.unlockingBytecode.size ∧ inp6.unlockingBytecode.size ≤ 10000 ∧
    inp6.unlockingBytecode.extract 0 2 = ByteArray.mk #[0x4c, 0xf8] ∧
    inp6.unlockingBytecode.extract 3053 3056 = ByteArray.mk #[0x4d, 0x10, 0x0d] ∧
    inp6.unlockingBytecode.extract 3056 6400 = whirM2V2_blob4 ∧
    inp6.unlockingBytecode.extract 6400 6403 = ByteArray.mk #[0x4d, 0xc0, 0x05] ∧
    let shared := inp0.unlockingBytecode.extract 8122 9273
    let tot1 := decodeNatLE s1Count2.data.toList * 32
    let t0 := min tot1 7104
    let rem1 := tot1 - t0
    rem1 ≤ 1472 ∧
    let mk1Shard1 := inp6.unlockingBytecode.extract 6403 7875
    mk1Shard0.extract t0 7104 = m2v2ZeroBytes (7104 - t0) ∧
    mk1Shard1.extract rem1 1472 = m2v2ZeroBytes (1472 - rem1) ∧
    let sh0Act := mk1Shard0.extract 0 t0
    let sh1Act := mk1Shard1.extract 0 rem1
    1 ≤ m1 ∧ m1 ≤ 14 ∧
    decodeNatLE (shared.extract 1080 1081).data.toList = m1 ∧
    shared.extract (1081 + 4 * m1) 1137 = m2v2ZeroBytes (56 - 4 * m1) ∧
    let q1Blob := shared.extract 1081 (1081 + 4 * m1)
    let n1A := min m1 7
    let n1B := m1 - 7
    let leaves1BAct := leaves1B.extract 0 (400 * n1B)
    leaves1B.extract (400 * n1B) 2800 = m2v2ZeroBytes (2800 - 400 * n1B) ∧
    let hashes1A := (inp6.unlockingBytecode.extract 26 250).extract 0 (32 * n1A)
    let hashes1B := m2v2HashChunks 400 leaves1BAct 0 n1B
    let allHashes := hashes1A ++ hashes1B
    let leavesZipped := m2v2ZipMerkleLeaves q1Blob allHashes 0 m1
    (∀ i < m1, readU32LE q1Blob (4 * i) < 8388608) ∧
    merkleDfsAux 23 leavesZipped (concatBytes [sh0Act, sh1Act]) [] = some (shared.extract 32 64) ∧
    let q1B := q1Blob.extract (4 * (m1 - n1B)) (4 * m1)
    WhirM2V2RoleT1EpilogueValid tx shared q1B leaves1BAct n1B

/-! ## Section 4: Inactive Branch Skippers for Epilogue (`509..511` & `513..677`) -/

private theorem ip94 (n : Nat) (h : n < 679) : n < m2v2FnOps_94.size := by
  rw [m2v2FnOps_94_size]; exact h

theorem fn94_skip_509_511 : t0SkipCtrlRun m2v2FnOps_94 509 3 [] = some [] := by
  have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c12 480 29 3 [] (by rw [m2v2Fn_94__sz_c12]; decide)
    (fun j hj => ⟨ip94 (480 + j) (by rw [m2v2Fn_94__sz_c12] at hj; omega), fn94_op_c12 j (by rw [m2v2Fn_94__sz_c12] at hj; exact hj)⟩)
  rw [hc]; rfl

theorem fn94_skip_513_677 : t0SkipCtrlRun m2v2FnOps_94 513 165 [] = some [] := by
  have h12 : t0SkipCtrlRun m2v2FnOps_94 513 7 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c12 480 33 7 [] (by rw [m2v2Fn_94__sz_c12]; decide)
      (fun j hj => ⟨ip94 (480 + j) (by rw [m2v2Fn_94__sz_c12] at hj; omega), fn94_op_c12 j (by rw [m2v2Fn_94__sz_c12] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h13 : t0SkipCtrlRun m2v2FnOps_94 520 40 [] = some [.loop 0 true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c13 520 0 40 [] (by rw [m2v2Fn_94__sz_c13]; decide)
      (fun j hj => ⟨ip94 (520 + j) (by rw [m2v2Fn_94__sz_c13] at hj; omega), fn94_op_c13 j (by rw [m2v2Fn_94__sz_c13] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h14 : t0SkipCtrlRun m2v2FnOps_94 560 40 [.loop 0 true] = some [.loop 0 true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c14 560 0 40 [.loop 0 true] (by rw [m2v2Fn_94__sz_c14]; decide)
      (fun j hj => ⟨ip94 (560 + j) (by rw [m2v2Fn_94__sz_c14] at hj; omega), fn94_op_c14 j (by rw [m2v2Fn_94__sz_c14] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h15 : t0SkipCtrlRun m2v2FnOps_94 600 40 [.loop 0 true] = some [.loop 0 true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c15 600 0 40 [.loop 0 true] (by rw [m2v2Fn_94__sz_c15]; decide)
      (fun j hj => ⟨ip94 (600 + j) (by rw [m2v2Fn_94__sz_c15] at hj; omega), fn94_op_c15 j (by rw [m2v2Fn_94__sz_c15] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h16 : t0SkipCtrlRun m2v2FnOps_94 640 38 [.loop 0 true] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c16 640 0 38 [.loop 0 true] (by rw [m2v2Fn_94__sz_c16]; decide)
      (fun j hj => ⟨ip94 (640 + j) (by rw [m2v2Fn_94__sz_c16] at hj; omega), fn94_op_c16 j (by rw [m2v2Fn_94__sz_c16] at hj; exact hj)⟩)
    rw [hc]; rfl
  exact t0SkipCtrlRun_add _ 513 7 158 _ _ _ h12
    (t0SkipCtrlRun_add _ 520 40 118 _ _ _ h13
      (t0SkipCtrlRun_add _ 560 40 78 _ _ _ h14
        (t0SkipCtrlRun_add _ 600 40 38 _ _ _ h15 h16)))

/-! ## Section 5: Pure-Kernel CashVM Proof of Shared Epilogue (`ip = 505..678`) -/

private theorem t1_toBool_one : toBool (encodeScriptNum 1) = true :=
  (toBool_encode_iff 1).mpr (by decide)

private theorem t1_toBool_zero : toBool (encodeScriptNum 0) = false :=
  Bool.eq_false_iff.mpr (fun h => by have := (toBool_encode_iff 0).mp h; omega)

private theorem t1_enc_6 : encodeScriptNum (Int.ofNat 6) = ByteArray.mk #[0x06] :=
  encodeScriptNum_of_pos_bytes 6 [0x06] (ByteArray.mk #[0x06])
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem t1_enc_7 : encodeScriptNum (Int.ofNat 7) = ByteArray.mk #[0x07] :=
  encodeScriptNum_of_pos_bytes 7 [0x07] (ByteArray.mk #[0x07])
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem t1_fits_neg1 : FitsNum (-1) := by
  unfold FitsNum; rw [← t0_enc_neg1]; decide

private theorem t1_flatMap_congr {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.flatMap_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem t1_flatMap_eq_flatten_map {α β : Type} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]

private theorem t1_ofNat_beq_zero (n : Nat) (h : n ≠ 0) : (Int.ofNat n == 0) = false := by
  cases n with
  | zero => exact absurd rfl h
  | succ m => rfl

/-- Loop 1 (`533..551`): compute `ybi1(q)` for each 4B query in `qList[4*off..4*(off+k))` and push onto `alt`. -/
private theorem fn94_ep_ybi_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn4 : List (ByteArray × ByteArray)) (htbl4 : HasWhirM2V2Blob4Table fn4)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (t5 t4 t3 t2 t1 t0 : ByteArray)
    (ht5 : IsPowTable16 t5 (fun k => (M2V2_W23_INV ^ (k * 2 ^ 20)) % P))
    (ht4 : IsPowTable16 t4 (fun k => (M2V2_W23_INV ^ (k * 2 ^ 16)) % P))
    (ht3 : IsPowTable16 t3 (fun k => (M2V2_W23_INV ^ (k * 2 ^ 12)) % P))
    (ht2 : IsPowTable16 t2 (fun k => (M2V2_W23_INV ^ (k * 2 ^ 8)) % P))
    (ht1 : IsPowTable16 t1 (fun k => (M2V2_W23_INV ^ (k * 2 ^ 4)) % P))
    (ht0 : IsPowTable16 t0 (fun k => (M2V2_W23_INV ^ k) % P))
    (qList : ByteArray) (n1 : Nat) (hn1Le : n1 ≤ 7) (hqSz : qList.size = 4 * n1)
    (hqLt : ∀ i < n1, readU32LE qList (4 * i) < 2 ^ 24)
    (stkTail : List ByteArray)
    (k off : Nat) (hk1 : 1 ≤ k) (hbound : off + k = n1) (altAcc : List ByteArray) :
    let newAlts := ((List.range k).map (fun j => encodeScriptNum (m2v2T1Ybi (readU32LE qList (4 * (off + j)))))).reverse
    ∃ cost, RunsTo cost
      { ops := m2v2FnOps_94, ip := 534, codeSep := cs,
        stack := qList.extract (4 * off) (4 * n1) :: t5 :: t4 :: t3 :: t2 :: t1 :: t0 :: stkTail,
        altStack := altAcc, controlStack := .loop 533 false :: ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 552, codeSep := cs,
        stack := ByteArray.empty :: t5 :: t4 :: t3 :: t2 :: t1 :: t0 :: stkTail,
        altStack := newAlts ++ altAcc, controlStack := ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  induction k generalizing off altAcc with
  | zero => omega
  | succ k' ih =>
    intro newAlts
    have hactL : executionIsActive (.loop 533 false :: ctrl) = true := by simp [executionIsActive, hact]
    have hlk1b := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_67
    have hremSz : (qList.extract (4 * off) (4 * n1)).size = 4 * (n1 - off) := by
      rw [ba_size_extract _ (4 * off) (4 * n1) (by omega)]; omega
    have h4le : 4 ≤ (qList.extract (4 * off) (4 * n1)).size := by omega
    have hq4Eq : (qList.extract (4 * off) (4 * n1)).extract 0 4 = qList.extract (4 * off) (4 * off + 4) := by
      have h := ba_extract_extract qList (4 * off) (4 * n1) 0 4 (by omega) (by omega)
      simpa [Nat.add_zero] using h
    have hqTailEq : (qList.extract (4 * off) (4 * n1)).extract 4 (qList.extract (4 * off) (4 * n1)).size =
        qList.extract (4 * (off + 1)) (4 * n1) := by
      rw [hremSz]
      have h := ba_extract_extract qList (4 * off) (4 * n1) 4 (4 * (n1 - off) - 4) (by omega) (by omega)
      simpa [show 4 + (4 * (n1 - off) - 4) = 4 * (n1 - off) by omega,
             show 4 * off + 4 = 4 * (off + 1) by omega,
             show 4 * (off + 1) + (4 * (n1 - off) - 4) = 4 * n1 by omega] using h
    have hq4Sz : (qList.extract (4 * off) (4 * off + 4)).size = 4 := by
      rw [ba_size_extract _ (4 * off) (4 * off + 4) (by omega)]; omega
    let q := readU32LE qList (4 * off)
    have hqLt' : q < 2 ^ 24 := hqLt off (by omega)
    have hqCatSz : ((qList.extract (4 * off) (4 * off + 4)) ++ ByteArray.mk #[0x00]).data.size = 5 := by
      rw [t0_ba_data_size_append]; change (qList.extract (4 * off) (4 * off + 4)).size + 1 = 5; omega
    have hqDec : decodeScriptNum ((qList.extract (4 * off) (4 * off + 4)) ++ ByteArray.mk #[0x00]) = Int.ofNat q := by
      have h := decodeScriptNum_append_zero (qList.extract (4 * off) (4 * off + 4))
      simpa [q, readU32LE, zeroByte] using h
    have hqFit : FitsNum (Int.ofNat q) := fitsNum_of_natAbs_lt (Int.ofNat q) 4 (by decide) (by
      change q < 256 ^ 4; omega)
    have hPowCanon : FpCanon ((M2V2_W23_INV ^ q) % P) :=
      ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
    have hMulFit : FitsNum (((M2V2_W23_INV ^ q) % P) * M2V2_T1_COSET_INV) :=
      t1_mul_fits hPowCanon t1_coset_inv_canon
    have hTm : Int.tmod (((M2V2_W23_INV ^ q) % P) * M2V2_T1_COSET_INV) P = m2v2T1Ybi q :=
      Int.tmod_eq_emod_of_nonneg (Int.mul_nonneg hPowCanon.1 t1_coset_inv_canon.1)
    have hPowRecomb := t0_pow6_recombine M2V2_W23_INV q hqLt'
    have hRemNextSz : (qList.extract (4 * (off + 1)) (4 * n1)).size = 4 * k' := by
      rw [ba_size_extract _ (4 * (off + 1)) (4 * n1) (by omega)]; omega
    have hStep : ∃ c1, RunsTo c1
        { ops := m2v2FnOps_94, ip := 534, codeSep := cs,
          stack := qList.extract (4 * off) (4 * n1) :: t5 :: t4 :: t3 :: t2 :: t1 :: t0 :: stkTail,
          altStack := altAcc, controlStack := .loop 533 false :: ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_94, ip := 551, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (4 * k') == 0) = true then 1 else 0) ::
                   qList.extract (4 * (off + 1)) (4 * n1) :: t5 :: t4 :: t3 :: t2 :: t1 :: t0 :: stkTail,
          altStack := encodeScriptNum (m2v2T1Ybi q) :: altAcc, controlStack := .loop 533 false :: ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply Exists.intro
      apply rt_smallInt 4 hactL (ip94 534 (by decide)) (by rw [fn94_op_c13 14 (by decide)]; rfl)
      apply rt_split hcfg hactL (ip94 535 (by decide)) (by rw [fn94_op_c13 15 (by decide)]; rfl) (fitsNum_small 4 (by decide)) h4le
      rw [hq4Eq, hqTailEq]
      apply rt_toAlt hactL (ip94 536 (by decide)) (by rw [fn94_op_c13 16 (by decide)]; rfl)
      apply rt_push (.direct 1) _ hcfg hactL (ip94 537 (by decide)) (by rw [fn94_op_c13 17 (by decide)]; rfl) (by decide) (by decide)
      apply rt_cat hcfg hactL (ip94 538 (by decide)) (by rw [fn94_op_c13 18 (by decide)]; rfl) (by rw [hqCatSz]; decide)
      apply rt_bin2num hcfg hactL (ip94 539 (by decide)) (by rw [fn94_op_c13 19 (by decide)]; rfl) (by rw [hqCatSz]; decide) (by rw [hqDec]; exact hqFit)
      rw [hqDec]
      apply rt_push (.direct 1) _ hcfg hactL (ip94 540 (by decide)) (by rw [fn94_op_c13 20 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn67_POW_LOOKUP_24) hactL (ip94 541 (by decide)) (by rw [fn94_op_c13 21 (by decide)]; rfl) hlk1b decode_m2v2FnBody_67
        ⟨htbl4, rfl, hcfg, rfl, rfl, rfl, q, t5, t4, t3, t2, t1, t0,
         (fun k => (M2V2_W23_INV ^ (k * 2 ^ 20)) % P),
         (fun k => (M2V2_W23_INV ^ (k * 2 ^ 16)) % P),
         (fun k => (M2V2_W23_INV ^ (k * 2 ^ 12)) % P),
         (fun k => (M2V2_W23_INV ^ (k * 2 ^ 8)) % P),
         (fun k => (M2V2_W23_INV ^ (k * 2 ^ 4)) % P),
         (fun k => (M2V2_W23_INV ^ k) % P),
         stkTail, hqLt', ht5, ht4, ht3, ht2, ht1, ht0, rfl, rfl⟩
      rw [hPowRecomb]
      apply rt_push (.direct 9) _ hcfg hactL (ip94 542 (by decide)) (by rw [fn94_op_c13 22 (by decide)]; rfl) (by decide) (by decide)
      rw [t1_enc_coset_inv]
      apply rt_mul hcfg hactL (ip94 543 (by decide)) (by rw [fn94_op_c13 23 (by decide)]; rfl) (m2v2_fitsNum_canon hPowCanon) (m2v2_fitsNum_canon t1_coset_inv_canon) hMulFit
      apply rt_push (.direct 9) _ hcfg hactL (ip94 544 (by decide)) (by rw [fn94_op_c13 24 (by decide)]; rfl) (by decide) (by decide)
      rw [m2v2_enc_P]
      apply rt_mod hcfg hactL (ip94 545 (by decide)) (by rw [fn94_op_c13 25 (by decide)]; rfl) hMulFit m2v2_fitsNum_P (by decide)
        (by rw [hTm]; exact m2v2_fitsNum_canon (m2v2T1Ybi_canon q))
      rw [hTm]
      apply rt_fromAlt hactL (ip94 546 (by decide)) (by rw [fn94_op_c13 26 (by decide)]; rfl)
      apply rt_swap hactL (ip94 547 (by decide)) (by rw [fn94_op_c13 27 (by decide)]; rfl)
      apply rt_toAlt hactL (ip94 548 (by decide)) (by rw [fn94_op_c13 28 (by decide)]; rfl)
      apply rt_size hactL (ip94 549 (by decide)) (by rw [fn94_op_c13 29 (by decide)]; rfl)
      rw [show (qList.extract (4 * (off + 1)) (4 * n1)).data.size = 4 * k' from hRemNextSz]
      apply rt_not hcfg hactL (ip94 550 (by decide)) (by rw [fn94_op_c13 30 (by decide)]; rfl) (fitsNum_small _ (by omega))
      exact runsTo_refl _
    obtain ⟨c1, hS1⟩ := hStep
    cases k' with
    | zero =>
      have hn1Eq : off + 1 = n1 := by omega
      have hEmp : qList.extract (4 * (off + 1)) (4 * n1) = ByteArray.empty := by
        rw [hn1Eq]; exact t0_ba_extract_zero qList (4 * n1)
      have hNew : newAlts = [encodeScriptNum (m2v2T1Ybi q)] := by
        dsimp only [newAlts, q]; simp [List.range_succ]
      rw [hEmp, show (Int.ofNat (4 * 0) == 0) = true by decide] at hS1
      rw [hNew, List.singleton_append]
      apply Exists.intro
      apply runsTo_trans hS1
      exact runsTo_until_exit _ 533 ctrl (encodeScriptNum 1) _ rfl hact (ip94 551 (by decide))
        (by rw [fn94_op_c13 31 (by decide)]; rfl) rfl rfl t1_toBool_one
    | succ k'' =>
      have hNz : (Int.ofNat (4 * (k'' + 1)) == 0) = false := t1_ofNat_beq_zero _ (by omega)
      rw [hNz] at hS1
      obtain ⟨cRest, hRest⟩ := ih (off + 1) (by omega) (by omega) (encodeScriptNum (m2v2T1Ybi q) :: altAcc)
      have hNewEq : ((List.range (k'' + 1)).map (fun j => encodeScriptNum (m2v2T1Ybi (readU32LE qList (4 * (off + 1 + j)))))).reverse ++
          (encodeScriptNum (m2v2T1Ybi q) :: altAcc) = newAlts ++ altAcc := by
        dsimp only [newAlts, q]
        rw [show ((List.range (k'' + 1)).map (fun j => encodeScriptNum (m2v2T1Ybi (readU32LE qList (4 * (off + 1 + j)))))).reverse ++
                 (encodeScriptNum (m2v2T1Ybi (readU32LE qList (4 * off))) :: altAcc) =
                 (((List.range (k'' + 1)).map (fun j => encodeScriptNum (m2v2T1Ybi (readU32LE qList (4 * (off + 1 + j)))))).reverse ++
                  [encodeScriptNum (m2v2T1Ybi (readU32LE qList (4 * off)))]) ++ altAcc by simp [List.append_assoc]]
        apply congrArg (· ++ altAcc)
        have hR : ((List.range (k'' + 1 + 1)).map (fun j => encodeScriptNum (m2v2T1Ybi (readU32LE qList (4 * (off + j)))))).reverse =
            ((List.range (k'' + 1)).map (fun j => encodeScriptNum (m2v2T1Ybi (readU32LE qList (4 * (off + 1 + j)))))).reverse ++
            [encodeScriptNum (m2v2T1Ybi (readU32LE qList (4 * off)))] := by
          rw [show k'' + 1 + 1 = (k'' + 1) + 1 from rfl, List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons]
          simp only [Nat.add_zero, Function.comp]
          apply congrArg (· ++ [encodeScriptNum (m2v2T1Ybi (readU32LE qList (4 * off)))])
          apply congrArg List.reverse; apply List.map_congr_left; intro j _
          dsimp only [Function.comp]
          rw [show off + j.succ = off + 1 + j by omega]
        exact hR.symm
      rw [hNewEq] at hRest
      apply Exists.intro
      apply runsTo_trans hS1
      apply runsTo_trans (runsTo_until_continue _ 533 ctrl (encodeScriptNum 0) _ rfl hact (ip94 551 (by decide))
        (by rw [fn94_op_c13 31 (by decide)]; rfl) rfl rfl t1_toBool_zero)
      exact hRest

/-- Loop 2 (`559..571`): peel `k` 400B leaves from the back of `leavesAct[0..400*k)`, truncate each
    to 384B, and pair each with its `ybi` popped from `alt`. -/
private theorem fn94_ep_leaf_pair_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn4 : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (leavesAct : ByteArray) (n1 : Nat) (hn1Le : n1 ≤ 7) (hLsz : leavesAct.size = 400 * n1)
    (ybis : Nat → Int) (k : Nat) (hk1 : 1 ≤ k) (hkLe : k ≤ n1)
    (stkTail altTail : List ByteArray) :
    let ybiStack := ((List.range k).map (fun i => encodeScriptNum (ybis i))).reverse
    let pairs := (List.range k).flatMap (fun i => [encodeScriptNum (ybis i), leavesAct.extract (400 * i) (400 * i + 384)])
    ∃ cost, RunsTo cost
      { ops := m2v2FnOps_94, ip := 560, codeSep := cs,
        stack := leavesAct.extract 0 (400 * k) :: stkTail,
        altStack := ybiStack ++ altTail, controlStack := .loop 559 false :: ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 572, codeSep := cs,
        stack := ByteArray.empty :: (pairs ++ stkTail),
        altStack := altTail, controlStack := ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  induction k generalizing stkTail with
  | zero => omega
  | succ k' ih =>
    intro ybiStack pairs
    have hactL : executionIsActive (.loop 559 false :: ctrl) = true := by simp [executionIsActive, hact]
    have hCurSz : (leavesAct.extract 0 (400 * (k' + 1))).size = 400 * (k' + 1) := by
      rw [ba_size_extract _ 0 (400 * (k' + 1)) (by omega)]; omega
    have hYbiSplit : ybiStack = encodeScriptNum (ybis k') :: ((List.range k').map (fun i => encodeScriptNum (ybis i))).reverse := by
      dsimp only [ybiStack]; rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append]; rfl
    have hPrefEq : (leavesAct.extract 0 (400 * (k' + 1))).extract 0 (400 * k') = leavesAct.extract 0 (400 * k') := by
      have h := ba_extract_extract leavesAct 0 (400 * (k' + 1)) 0 (400 * k') (by omega) (by omega)
      simpa [Nat.zero_add] using h
    have hLast400 : (leavesAct.extract 0 (400 * (k' + 1))).extract (400 * k') (400 * (k' + 1)) =
        leavesAct.extract (400 * k') (400 * (k' + 1)) := by
      have h := ba_extract_extract leavesAct 0 (400 * (k' + 1)) (400 * k') 400 (by omega) (by omega)
      rw [Nat.zero_add, show 400 * k' + 400 = 400 * (k' + 1) by omega] at h; exact h
    have hLast384 : (leavesAct.extract (400 * k') (400 * (k' + 1))).extract 0 384 =
        leavesAct.extract (400 * k') (400 * k' + 384) := by
      have h := ba_extract_extract leavesAct (400 * k') (400 * (k' + 1)) 0 384 (by omega) (by omega)
      rw [Nat.add_zero, Nat.zero_add] at h; exact h
    have hLast400Sz : (leavesAct.extract (400 * k') (400 * (k' + 1))).size = 400 := by
      rw [ba_size_extract _ (400 * k') (400 * (k' + 1)) (by omega)]; omega
    have hPrefSz : (leavesAct.extract 0 (400 * k')).size = 400 * k' := by
      rw [ba_size_extract _ 0 (400 * k') (by omega), hLsz]; omega
    have hSub : Int.ofNat (400 * (k' + 1)) - Int.ofNat 400 = Int.ofNat (400 * k') := by
      rw [t0_ofNat_sub (by omega)]; exact congrArg Int.ofNat (by omega)
    have hStep : ∃ c1, RunsTo c1
        { ops := m2v2FnOps_94, ip := 560, codeSep := cs,
          stack := leavesAct.extract 0 (400 * (k' + 1)) :: stkTail,
          altStack := ybiStack ++ altTail, controlStack := .loop 559 false :: ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_94, ip := 571, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (400 * k') == 0) = true then 1 else 0) ::
                   leavesAct.extract 0 (400 * k') ::
                   encodeScriptNum (ybis k') :: leavesAct.extract (400 * k') (400 * k' + 384) :: stkTail,
          altStack := ((List.range k').map (fun i => encodeScriptNum (ybis i))).reverse ++ altTail,
          controlStack := .loop 559 false :: ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      rw [hYbiSplit, List.cons_append]
      apply Exists.intro
      apply rt_size hactL (ip94 560 (by decide)) (by rw [fn94_op_c14 0 (by decide)]; rfl)
      rw [show (leavesAct.extract 0 (400 * (k' + 1))).data.size = 400 * (k' + 1) from hCurSz]
      apply rt_push (.direct 2) _ hcfg hactL (ip94 561 (by decide)) (by rw [fn94_op_c14 1 (by decide)]; rfl) (by decide) (by decide)
      rw [t1_enc_400]
      apply rt_sub hcfg hactL (ip94 562 (by decide)) (by rw [fn94_op_c14 2 (by decide)]; rfl)
        (fitsNum_small _ (by omega)) (fitsNum_small 400 (by decide)) (by rw [hSub]; exact fitsNum_small _ (by omega))
      rw [hSub]
      apply rt_split hcfg hactL (ip94 563 (by decide)) (by rw [fn94_op_c14 3 (by decide)]; rfl)
        (fitsNum_small _ (by omega)) (by rw [hCurSz]; omega)
      rw [hPrefEq]
      have hLast400' : (leavesAct.extract 0 (400 * (k' + 1))).extract (400 * k') (leavesAct.extract 0 (400 * (k' + 1))).size =
          leavesAct.extract (400 * k') (400 * (k' + 1)) := by rw [hCurSz]; exact hLast400
      rw [hLast400']
      apply rt_push (.direct 2) _ hcfg hactL (ip94 564 (by decide)) (by rw [fn94_op_c14 4 (by decide)]; rfl) (by decide) (by decide)
      rw [t1_enc_384]
      apply rt_split hcfg hactL (ip94 565 (by decide)) (by rw [fn94_op_c14 5 (by decide)]; rfl)
        (fitsNum_small 384 (by decide)) (by rw [hLast400Sz]; decide)
      rw [hLast384]
      apply rt_drop hactL (ip94 566 (by decide)) (by rw [fn94_op_c14 6 (by decide)]; rfl)
      apply rt_fromAlt hactL (ip94 567 (by decide)) (by rw [fn94_op_c14 7 (by decide)]; rfl)
      apply rt_rot hactL (ip94 568 (by decide)) (by rw [fn94_op_c14 8 (by decide)]; rfl)
      apply rt_size hactL (ip94 569 (by decide)) (by rw [fn94_op_c14 9 (by decide)]; rfl)
      rw [show (leavesAct.extract 0 (400 * k')).data.size = 400 * k' from hPrefSz]
      apply rt_not hcfg hactL (ip94 570 (by decide)) (by rw [fn94_op_c14 10 (by decide)]; rfl) (fitsNum_small _ (by omega))
      exact runsTo_refl _
    obtain ⟨c1, hS1⟩ := hStep
    cases k' with
    | zero =>
      have hEmp : leavesAct.extract 0 (400 * 0) = ByteArray.empty := t0_ba_extract_zero leavesAct 0
      have hPairs0 : pairs = [encodeScriptNum (ybis 0), leavesAct.extract (400 * 0) (400 * 0 + 384)] := by
        dsimp only [pairs]; simp [List.range_succ]
      rw [hEmp, show (Int.ofNat (400 * 0) == 0) = true by decide] at hS1
      rw [hPairs0]; simp only [List.cons_append, List.nil_append]
      apply Exists.intro
      apply runsTo_trans hS1
      exact runsTo_until_exit _ 559 ctrl (encodeScriptNum 1) _ rfl hact (ip94 571 (by decide))
        (by rw [fn94_op_c14 11 (by decide)]; rfl) rfl rfl t1_toBool_one
    | succ k'' =>
      have hNz : (Int.ofNat (400 * (k'' + 1)) == 0) = false := t1_ofNat_beq_zero _ (by omega)
      rw [hNz] at hS1
      obtain ⟨cRest, hRest⟩ := ih (by omega) (by omega)
        (encodeScriptNum (ybis (k'' + 1)) :: leavesAct.extract (400 * (k'' + 1)) (400 * (k'' + 1) + 384) :: stkTail)
      have hPairsEq : (List.range (k'' + 1)).flatMap (fun i => [encodeScriptNum (ybis i), leavesAct.extract (400 * i) (400 * i + 384)]) ++
          (encodeScriptNum (ybis (k'' + 1)) :: leavesAct.extract (400 * (k'' + 1)) (400 * (k'' + 1) + 384) :: stkTail) =
          pairs ++ stkTail := by
        dsimp only [pairs]
        rw [List.range_succ (n := k'' + 1), List.flatMap_append, List.flatMap_singleton, List.append_assoc]; rfl
      rw [hPairsEq] at hRest
      apply Exists.intro
      apply runsTo_trans hS1
      apply runsTo_trans (runsTo_until_continue _ 559 ctrl (encodeScriptNum 0) _ rfl hact (ip94 571 (by decide))
        (by rw [fn94_op_c14 11 (by decide)]; rfl) rfl rfl t1_toBool_zero)
      exact hRest

/-- Loop 3 (`576..587`): unpack & `COLSK` the 4 `EF3` challenges `a2, a3, a4, a5` from `shared[288..384)`. -/
private theorem fn94_ep_colsk_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn4 : List (ByteArray × ByteArray)) (htbl4 : HasWhirM2V2Blob4Table fn4)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (shared : ByteArray) (hShSz : shared.size = 1151)
    (hCan : ∀ j < 4, (decodeEF3_24 (shared.extract (288 + 24 * j) (288 + 24 * (j + 1)))).canonical)
    (stkTail : List ByteArray) :
    let a2 := decodeEF3_24 (shared.extract 288 312)
    let a3 := decodeEF3_24 (shared.extract 312 336)
    let a4 := decodeEF3_24 (shared.extract 336 360)
    let a5 := decodeEF3_24 (shared.extract 360 384)
    let hoisted :=
      [encodeScriptNum (colsk a5).2.2, encodeScriptNum (colsk a5).2.1, encodeScriptNum (colsk a5).1,
       encodeScriptNum (colsk a4).2.2, encodeScriptNum (colsk a4).2.1, encodeScriptNum (colsk a4).1,
       encodeScriptNum (colsk a3).2.2, encodeScriptNum (colsk a3).2.1, encodeScriptNum (colsk a3).1,
       encodeScriptNum (colsk a2).2.2, encodeScriptNum (colsk a2).2.1, encodeScriptNum (colsk a2).1]
    ∃ cost, RunsTo cost
      { ops := m2v2FnOps_94, ip := 577, codeSep := cs,
        stack := shared.extract 288 384 :: stkTail,
        altStack := [], controlStack := .loop 576 false :: ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 588, codeSep := cs,
        stack := ByteArray.empty :: (hoisted ++ stkTail),
        altStack := [], controlStack := ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 576 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk16 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_61
  have hlk07 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_53
  have hIter : ∀ (j : Nat) (hj : j < 4) (acc : List ByteArray),
      let a := decodeEF3_24 (shared.extract (288 + 24 * j) (288 + 24 * (j + 1)))
      ∃ c, RunsTo c
        { ops := m2v2FnOps_94, ip := 577, codeSep := cs,
          stack := shared.extract (288 + 24 * j) 384 :: acc,
          altStack := [], controlStack := .loop 576 false :: ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_94, ip := 587, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (24 * (3 - j)) == 0) = true then 1 else 0) ::
                   shared.extract (288 + 24 * (j + 1)) 384 ::
                   encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: acc,
          altStack := [], controlStack := .loop 576 false :: ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro j hj acc a
    have hSzCur : (shared.extract (288 + 24 * j) 384).size = 24 * (4 - j) := by
      rw [ba_size_extract _ (288 + 24 * j) 384 (by omega)]; omega
    have hHd : (shared.extract (288 + 24 * j) 384).extract 0 24 = shared.extract (288 + 24 * j) (288 + 24 * (j + 1)) := by
      have h := ba_extract_extract shared (288 + 24 * j) 384 0 24 (by omega) (by omega)
      rw [Nat.zero_add, Nat.add_zero, show 288 + 24 * j + 24 = 288 + 24 * (j + 1) by omega] at h; exact h
    have hTl : (shared.extract (288 + 24 * j) 384).extract 24 (24 * (4 - j)) = shared.extract (288 + 24 * (j + 1)) 384 := by
      have h := ba_extract_extract shared (288 + 24 * j) 384 24 (24 * (3 - j)) (by omega) (by omega)
      rw [show 288 + 24 * j + 24 = 288 + 24 * (j + 1) by omega,
          show 24 + 24 * (3 - j) = 24 * (4 - j) by omega,
          show 288 + 24 * (j + 1) + 24 * (3 - j) = 384 by omega] at h; exact h
    have hHdSz : (shared.extract (288 + 24 * j) (288 + 24 * (j + 1))).size = 24 := by
      rw [ba_size_extract _ (288 + 24 * j) (288 + 24 * (j + 1)) (by omega)]; omega
    have hTlSz : (shared.extract (288 + 24 * (j + 1)) 384).size = 24 * (3 - j) := by
      rw [ba_size_extract _ (288 + 24 * (j + 1)) 384 (by omega)]; omega
    apply Exists.intro
    apply rt_push (.direct 1) _ hcfg hactL (ip94 577 (by decide)) (by rw [fn94_op_c14 17 (by decide)]; rfl) (by decide) (by decide)
    rw [t1_enc_24]
    apply rt_split hcfg hactL (ip94 578 (by decide)) (by rw [fn94_op_c14 18 (by decide)]; rfl)
      (fitsNum_small 24 (by decide)) (by rw [hSzCur]; omega)
    rw [hHd, show (shared.extract (288 + 24 * j) 384).extract 24 (shared.extract (288 + 24 * j) 384).size =
        shared.extract (288 + 24 * (j + 1)) 384 by rw [hSzCur]; exact hTl]
    apply rt_toAlt hactL (ip94 579 (by decide)) (by rw [fn94_op_c14 19 (by decide)]; rfl)
    apply rt_push (.direct 1) _ hcfg hactL (ip94 580 (by decide)) (by rw [fn94_op_c14 20 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn61_UNP_EF) hactL (ip94 581 (by decide)) (by rw [fn94_op_c14 21 (by decide)]; rfl) hlk16 decode_m2v2FnBody_61
      ⟨htbl4, rfl, hcfg, rfl, rfl, rfl, _, _, hHdSz, hCan j hj, rfl, rfl⟩
    apply rt_smallInt 7 hactL (ip94 582 (by decide)) (by rw [fn94_op_c14 22 (by decide)]; rfl)
    rw [t1_enc_7]
    apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn53_COLSK) hactL (ip94 583 (by decide)) (by rw [fn94_op_c14 23 (by decide)]; rfl) hlk07 decode_m2v2FnBody_53
      ⟨htbl4, rfl, hcfg, rfl, rfl, rfl, a, acc, hCan j hj, rfl, rfl⟩
    apply rt_fromAlt hactL (ip94 584 (by decide)) (by rw [fn94_op_c14 24 (by decide)]; rfl)
    apply rt_size hactL (ip94 585 (by decide)) (by rw [fn94_op_c14 25 (by decide)]; rfl)
    rw [show (shared.extract (288 + 24 * (j + 1)) 384).data.size = 24 * (3 - j) from hTlSz]
    apply rt_not hcfg hactL (ip94 586 (by decide)) (by rw [fn94_op_c14 26 (by decide)]; rfl) (fitsNum_small _ (by omega))
    exact runsTo_refl _
  obtain ⟨c0, h0⟩ := hIter 0 (by decide) stkTail
  obtain ⟨c1, h1⟩ := hIter 1 (by decide) _
  obtain ⟨c2, h2⟩ := hIter 2 (by decide) _
  obtain ⟨c3, h3⟩ := hIter 3 (by decide) _
  have hEmp : shared.extract 384 384 = ByteArray.empty := t0_ba_extract_zero shared 384
  rw [show 288 + 24 * 4 = 384 by omega, hEmp] at h3
  apply Exists.intro
  apply runsTo_trans h0
  apply runsTo_trans (runsTo_until_continue _ 576 ctrl (encodeScriptNum 0) _ rfl hact (ip94 587 (by decide)) (by rw [fn94_op_c14 27 (by decide)]; rfl) rfl rfl t1_toBool_zero)
  apply runsTo_trans h1
  apply runsTo_trans (runsTo_until_continue _ 576 ctrl (encodeScriptNum 0) _ rfl hact (ip94 587 (by decide)) (by rw [fn94_op_c14 27 (by decide)]; rfl) rfl rfl t1_toBool_zero)
  apply runsTo_trans h2
  apply runsTo_trans (runsTo_until_continue _ 576 ctrl (encodeScriptNum 0) _ rfl hact (ip94 587 (by decide)) (by rw [fn94_op_c14 27 (by decide)]; rfl) rfl rfl t1_toBool_zero)
  apply runsTo_trans h3
  exact runsTo_until_exit _ 576 ctrl (encodeScriptNum 1) _ rfl hact (ip94 587 (by decide)) (by rw [fn94_op_c14 27 (by decide)]; rfl) rfl rfl t1_toBool_one

/-- Loop 4 (`591..614`): fold each `(ybi_i, leaf384_i)` via `FOLD_EXT_K4` + `UNPK_SK` and push
    `[u_i, c0_i, c1_i, c2_i]` onto `altStack`. -/
private theorem fn94_ep_fold_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn4 : List (ByteArray × ByteArray)) (htbl4 : HasWhirM2V2Blob4Table fn4)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (a2 a3 a4 a5 : EF3) (ha2 : a2.canonical) (ha3 : a3.canonical) (ha4 : a4.canonical) (ha5 : a5.canonical)
    (leavesAct : ByteArray) (n1 : Nat) (hLsz : leavesAct.size = 400 * n1)
    (ybis : Nat → Int) (hYbiCan : ∀ i < n1, FpCanon (ybis i)) (hYbiPos : ∀ i < n1, 0 < ybis i)
    (hLeafCan : ∀ i < n1, ∀ j < 16,
      (decodeEF3_24 ((leavesAct.extract (400 * i) (400 * i + 384)).extract (24 * j) (24 * (j + 1)))).canonical)
    (k off : Nat) (hk1 : 1 ≤ k) (hbound : off + k ≤ n1) (altAcc : List ByteArray) :
    let hoisted :=
      [encodeScriptNum (colsk a5).2.2, encodeScriptNum (colsk a5).2.1, encodeScriptNum (colsk a5).1,
       encodeScriptNum (colsk a4).2.2, encodeScriptNum (colsk a4).2.1, encodeScriptNum (colsk a4).1,
       encodeScriptNum (colsk a3).2.2, encodeScriptNum (colsk a3).2.1, encodeScriptNum (colsk a3).1,
       encodeScriptNum (colsk a2).2.2, encodeScriptNum (colsk a2).2.1, encodeScriptNum (colsk a2).1]
    let pairs := (List.range k).flatMap (fun j =>
      [encodeScriptNum (ybis (off + j)), leavesAct.extract (400 * (off + j)) (400 * (off + j) + 384)])
    let outAlts := ((List.range k).map (fun j =>
      let (f, u) := m2v2FoldExtK4EF3 a2 a3 a4 a5 (leavesAct.extract (400 * (off + j)) (400 * (off + j) + 384)) (ybis (off + j))
      [encodeScriptNum u, encodeScriptNum f.c0, encodeScriptNum f.c1, encodeScriptNum f.c2])).reverse.flatten
    ∃ cost, RunsTo cost
      { ops := m2v2FnOps_94, ip := 592, codeSep := cs,
        stack := hoisted ++ pairs ++ [ByteArray.empty],
        altStack := altAcc, controlStack := .loop 591 false :: ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 615, codeSep := cs,
        stack := hoisted ++ [ByteArray.empty],
        altStack := outAlts ++ altAcc, controlStack := ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  induction k generalizing off altAcc with
  | zero => omega
  | succ k' ih =>
    intro hoisted pairs outAlts
    have hactL : executionIsActive (.loop 591 false :: ctrl) = true := by simp [executionIsActive, hact]
    have hlk30 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_83
    have hlk06 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_52
    let leaf := leavesAct.extract (400 * off) (400 * off + 384)
    let ybi := ybis off
    have hLeafSz : leaf.size = 384 := by
      rw [ba_size_extract _ (400 * off) (400 * off + 384) (by omega)]; omega
    have hPairsSplit : pairs = encodeScriptNum ybi :: leaf ::
        (List.range k').flatMap (fun j =>
          [encodeScriptNum (ybis (off + 1 + j)), leavesAct.extract (400 * (off + 1 + j)) (400 * (off + 1 + j) + 384)]) := by
      dsimp only [pairs, leaf, ybi]
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [Nat.add_zero, List.cons_append, List.nil_append, Function.comp]
      congr 2; apply t1_flatMap_congr; intro j _
      rw [show off + (j + 1) = off + 1 + j by omega]
    let restPairs := (List.range k').flatMap (fun j =>
      [encodeScriptNum (ybis (off + 1 + j)), leavesAct.extract (400 * (off + 1 + j)) (400 * (off + 1 + j) + 384)])
    let nextTop := (restPairs ++ [ByteArray.empty]).headD ByteArray.empty
    let pk := (foldExtK4Spec a2 a3 a4 a5 leaf ybi).1
    let u := (foldExtK4Spec a2 a3 a4 a5 leaf ybi).2
    let folded := (m2v2FoldExtK4EF3 a2 a3 a4 a5 leaf ybi).1
    have hPkBnd := foldExtK4Spec_packedBound a2 a3 a4 a5 leaf ybi ha2 ha3 ha4 ha5 (hLeafCan off (by omega)) (hYbiCan off (by omega))
    have hUnpkEq := unpack17_foldExtK4Spec a2 a3 a4 a5 leaf ybi ha2 ha3 ha4 ha5 (hLeafCan off (by omega)) (hYbiCan off (by omega))
    obtain ⟨x0, x1, x2, hx0, hx1, hx2, hPkForm⟩ := hPkBnd
    have h109 : 109 * PNat ^ 2 < 128 * 256 ^ 16 := by unfold PNat; decide
    have hUnpkVal : unpack17 pk = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
      have h0 : x0 < 256 ^ 17 := by omega
      have h1 : x1 < 256 ^ 17 := by omega
      have h2 : x2 < 256 ^ 17 := by omega
      unfold unpack17
      dsimp only [pk]
      rw [hPkForm]
      have hB17 : B136 = Int.ofNat (256 ^ 17) := by decide
      have hd0 : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) % Int.ofNat (256 ^ 17) = Int.ofNat x0 := by
        change Int.ofNat ((x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) % 256 ^ 17) = Int.ofNat x0
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
      have hq1 : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) / Int.ofNat (256 ^ 17) = Int.ofNat (x1 + 256 ^ 17 * x2) := by
        change Int.ofNat ((x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) / 256 ^ 17) = Int.ofNat (x1 + 256 ^ 17 * x2)
        rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h0, Nat.zero_add]
      have hd1 : Int.ofNat (x1 + 256 ^ 17 * x2) % Int.ofNat (256 ^ 17) = Int.ofNat x1 := by
        change Int.ofNat ((x1 + 256 ^ 17 * x2) % 256 ^ 17) = Int.ofNat x1
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
      have hq2 : Int.ofNat (x1 + 256 ^ 17 * x2) / Int.ofNat (256 ^ 17) = Int.ofNat x2 := by
        change Int.ofNat ((x1 + 256 ^ 17 * x2) / 256 ^ 17) = Int.ofNat x2
        rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h1, Nat.zero_add]
      simp only [hB17, hd0, hq1, hd1, hq2]
    have hc0Eq : Int.ofNat x0 % P = folded.c0 := congrArg EF3.c0 (hUnpkVal.symm.trans hUnpkEq)
    have hc1Eq : Int.ofNat x1 % P = folded.c1 := congrArg EF3.c1 (hUnpkVal.symm.trans hUnpkEq)
    have hc2Eq : Int.ofNat x2 % P = folded.c2 := congrArg EF3.c2 (hUnpkVal.symm.trans hUnpkEq)
    have huEq : u = (m2v2FoldExtK4EF3 a2 a3 a4 a5 leaf ybi).2 := rfl
    have hPickNext : (hoisted ++ (restPairs ++ [ByteArray.empty]))[12]? = some nextTop := by
      dsimp only [hoisted, nextTop]
      cases restPairs <;> rfl
    have hNextSzFit : FitsNum (Int.ofNat nextTop.size) := by
      dsimp only [nextTop, restPairs]
      cases k' with
      | zero => exact fitsNum_small 0 (by decide)
      | succ k'' =>
        rw [List.range_succ_eq_map, List.flatMap_cons]; dsimp only [List.cons_append, List.headD]
        exact t0_fpCanon_encSize_fits _ (hYbiCan (off + 1 + 0) (by omega))
    have hStep : ∃ c1, RunsTo c1
        { ops := m2v2FnOps_94, ip := 592, codeSep := cs,
          stack := hoisted ++ pairs ++ [ByteArray.empty],
          altStack := altAcc, controlStack := .loop 591 false :: ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_94, ip := 614, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat nextTop.size == 0) = true then 1 else 0) ::
                   (hoisted ++ (restPairs ++ [ByteArray.empty])),
          altStack := encodeScriptNum u :: encodeScriptNum folded.c0 :: encodeScriptNum folded.c1 :: encodeScriptNum folded.c2 :: altAcc,
          controlStack := .loop 591 false :: ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      rw [hPairsSplit, List.append_assoc]
      apply Exists.intro
      apply rt_smallInt 13 hactL (ip94 592 (by decide)) (by rw [fn94_op_c14 32 (by decide)]; rfl)
      apply rt_roll hcfg hactL (ip94 593 (by decide)) (by rw [fn94_op_c14 33 (by decide)]; rfl) (fitsNum_small 13 (by decide)) rfl
      apply rt_smallInt 13 hactL (ip94 594 (by decide)) (by rw [fn94_op_c14 34 (by decide)]; rfl)
      apply rt_roll hcfg hactL (ip94 595 (by decide)) (by rw [fn94_op_c14 35 (by decide)]; rfl) (fitsNum_small 13 (by decide)) rfl
      apply rt_push (.direct 1) _ hcfg hactL (ip94 596 (by decide)) (by rw [fn94_op_c14 36 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn83_FOLD_EXT_K4) hactL (ip94 597 (by decide)) (by rw [fn94_op_c14 37 (by decide)]; rfl) hlk30 decode_m2v2FnBody_83
        ⟨htbl4, rfl, hcfg, hasWhirM2V2Table_self, rfl, rfl, rfl, a2, a3, a4, a5, leaf, ybi, restPairs ++ [ByteArray.empty],
         ha2, ha3, ha4, ha5, hLeafSz, hLeafCan off (by omega), hYbiCan off (by omega), rfl, rfl⟩
      apply rt_toAlt hactL (ip94 598 (by decide)) (by rw [fn94_op_c14 38 (by decide)]; rfl)
      apply rt_smallInt 6 hactL (ip94 599 (by decide)) (by rw [fn94_op_c14 39 (by decide)]; rfl)
      rw [t1_enc_6]
      apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn52_UNPK_SK) hactL (ip94 600 (by decide)) (by rw [fn94_op_c15 0 (by decide)]; rfl) hlk06 decode_m2v2FnBody_52
        ⟨htbl4, rfl, hcfg, rfl, rfl, rfl, x0, x1, x2, hoisted ++ (restPairs ++ [ByteArray.empty]),
         by omega, by omega, by omega, by rw [← hPkForm]; rfl, rfl⟩
      rw [hc0Eq, hc1Eq, hc2Eq]
      apply rt_fromAlt hactL (ip94 601 (by decide)) (by rw [fn94_op_c15 1 (by decide)]; rfl)
      apply rt_swap hactL (ip94 602 (by decide)) (by rw [fn94_op_c15 2 (by decide)]; rfl)
      apply rt_toAlt hactL (ip94 603 (by decide)) (by rw [fn94_op_c15 3 (by decide)]; rfl)
      apply rt_swap hactL (ip94 604 (by decide)) (by rw [fn94_op_c15 4 (by decide)]; rfl)
      apply rt_toAlt hactL (ip94 605 (by decide)) (by rw [fn94_op_c15 5 (by decide)]; rfl)
      apply rt_swap hactL (ip94 606 (by decide)) (by rw [fn94_op_c15 6 (by decide)]; rfl)
      apply rt_toAlt hactL (ip94 607 (by decide)) (by rw [fn94_op_c15 7 (by decide)]; rfl)
      apply rt_toAlt hactL (ip94 608 (by decide)) (by rw [fn94_op_c15 8 (by decide)]; rfl)
      apply rt_smallInt 12 hactL (ip94 609 (by decide)) (by rw [fn94_op_c15 9 (by decide)]; rfl)
      apply rt_pick hcfg hactL (ip94 610 (by decide)) (by rw [fn94_op_c15 10 (by decide)]; rfl) (fitsNum_small 12 (by decide)) hPickNext
      apply rt_size hactL (ip94 611 (by decide)) (by rw [fn94_op_c15 11 (by decide)]; rfl)
      apply rt_nip hactL (ip94 612 (by decide)) (by rw [fn94_op_c15 12 (by decide)]; rfl)
      apply rt_not hcfg hactL (ip94 613 (by decide)) (by rw [fn94_op_c15 13 (by decide)]; rfl) hNextSzFit
      exact runsTo_refl _
    obtain ⟨c1, hS1⟩ := hStep
    cases k' with
    | zero =>
      have hRestNil : restPairs = [] := rfl
      have hNext0 : (Int.ofNat nextTop.size == 0) = true := by
        have hEq : nextTop = ByteArray.empty := rfl
        rw [hEq]; decide
      have hOut0 : outAlts = [encodeScriptNum u, encodeScriptNum folded.c0, encodeScriptNum folded.c1, encodeScriptNum folded.c2] := by
        dsimp only [outAlts, u, folded, leaf, ybi]
        rw [show (1 : Nat) = 0 + 1 from rfl, List.range_succ, List.range_zero, List.nil_append,
            List.map_singleton, List.reverse_cons, List.reverse_nil, List.nil_append, List.flatten_singleton, Nat.add_zero]
        rfl
      rw [hNext0, hRestNil, List.nil_append] at hS1
      rw [hOut0]; simp only [List.cons_append, List.nil_append]
      apply Exists.intro
      apply runsTo_trans hS1
      exact runsTo_until_exit _ 591 ctrl (encodeScriptNum 1) _ rfl hact (ip94 614 (by decide))
        (by rw [fn94_op_c15 14 (by decide)]; rfl) rfl rfl t1_toBool_one
    | succ k'' =>
      have hNextPos : (Int.ofNat nextTop.size == 0) = false := by
        have hEq : nextTop = encodeScriptNum (ybis (off + 1)) := by
          dsimp only [nextTop, restPairs]; rw [List.range_succ_eq_map, List.flatMap_cons]; rfl
        rw [hEq]
        have hpos : (encodeScriptNum (ybis (off + 1))).size ≠ 0 :=
          t0_pos_size_ne_zero (ybis (off + 1)) (hYbiPos (off + 1) (by omega))
        exact t1_ofNat_beq_zero _ hpos
      rw [hNextPos] at hS1
      obtain ⟨cRest, hRest⟩ := ih (off + 1) (by omega) (by omega)
        (encodeScriptNum u :: encodeScriptNum folded.c0 :: encodeScriptNum folded.c1 :: encodeScriptNum folded.c2 :: altAcc)
      have hOutEq :
          ((List.range (k'' + 1)).map (fun j =>
            let (f, u') := m2v2FoldExtK4EF3 a2 a3 a4 a5 (leavesAct.extract (400 * (off + 1 + j)) (400 * (off + 1 + j) + 384)) (ybis (off + 1 + j))
            [encodeScriptNum u', encodeScriptNum f.c0, encodeScriptNum f.c1, encodeScriptNum f.c2])).reverse.flatten ++
          (encodeScriptNum u :: encodeScriptNum folded.c0 :: encodeScriptNum folded.c1 :: encodeScriptNum folded.c2 :: altAcc) =
          outAlts ++ altAcc := by
        dsimp only [outAlts]
        have hAssoc : ∀ (xs : List ByteArray),
            xs ++ (encodeScriptNum u :: encodeScriptNum folded.c0 :: encodeScriptNum folded.c1 :: encodeScriptNum folded.c2 :: altAcc) =
            (xs ++ [encodeScriptNum u, encodeScriptNum folded.c0, encodeScriptNum folded.c1, encodeScriptNum folded.c2]) ++ altAcc :=
          fun xs => by simp [List.append_assoc]
        rw [hAssoc]
        apply congrArg (· ++ altAcc)
        have hR : ((List.range (k'' + 1 + 1)).map (fun j =>
            let (f, u') := m2v2FoldExtK4EF3 a2 a3 a4 a5 (leavesAct.extract (400 * (off + j)) (400 * (off + j) + 384)) (ybis (off + j))
            [encodeScriptNum u', encodeScriptNum f.c0, encodeScriptNum f.c1, encodeScriptNum f.c2])).reverse.flatten =
            ((List.range (k'' + 1)).map (fun j =>
              let (f, u') := m2v2FoldExtK4EF3 a2 a3 a4 a5 (leavesAct.extract (400 * (off + 1 + j)) (400 * (off + 1 + j) + 384)) (ybis (off + 1 + j))
              [encodeScriptNum u', encodeScriptNum f.c0, encodeScriptNum f.c1, encodeScriptNum f.c2])).reverse.flatten ++
            [encodeScriptNum u, encodeScriptNum folded.c0, encodeScriptNum folded.c1, encodeScriptNum folded.c2] := by
          rw [show k'' + 1 + 1 = (k'' + 1) + 1 from rfl, List.range_succ_eq_map, List.map_cons, List.map_map,
              List.reverse_cons, List.flatten_append, List.flatten_singleton]
          simp only [Nat.add_zero]
          apply congrArg (· ++ [encodeScriptNum u, encodeScriptNum folded.c0, encodeScriptNum folded.c1, encodeScriptNum folded.c2])
          apply congrArg List.flatten; apply congrArg List.reverse; apply List.map_congr_left; intro j _
          dsimp only [Function.comp]
          rw [show off + j.succ = off + 1 + j by omega]
        exact hR.symm
      rw [hOutEq] at hRest
      apply Exists.intro
      apply runsTo_trans hS1
      apply runsTo_trans (runsTo_until_continue _ 591 ctrl (encodeScriptNum 0) _ rfl hact (ip94 614 (by decide))
        (by rw [fn94_op_c15 14 (by decide)]; rfl) rfl rfl t1_toBool_zero)
      rw [List.append_assoc] at hRest
      exact hRest

/-- Loop 5 (`615..619`): drain all `n ≥ 1` items from main stack (`BEGIN DROP DEPTH NOT UNTIL`). -/
private theorem fn94_ep_drain_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn4 : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt : List ByteArray) (stk : List ByteArray) (hne : stk ≠ []) (hSmall : stk.length ≤ 20) :
    ∃ cost, RunsTo cost
      { ops := m2v2FnOps_94, ip := 616, codeSep := cs,
        stack := stk, altStack := alt, controlStack := .loop 615 false :: ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 620, codeSep := cs,
        stack := [], altStack := alt, controlStack := ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  induction stk with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    have hactL : executionIsActive (.loop 615 false :: ctrl) = true := by simp [executionIsActive, hact]
    have hLenFit : FitsNum (Int.ofNat xs.length) := fitsNum_small xs.length (by simp at hSmall; omega)
    have hStep : RunsTo 3
        { ops := m2v2FnOps_94, ip := 616, codeSep := cs,
          stack := x :: xs, altStack := alt, controlStack := .loop 615 false :: ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_94, ip := 619, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat xs.length == 0) = true then 1 else 0) :: xs,
          altStack := alt, controlStack := .loop 615 false :: ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by decide : 1 + (1 + (1 + 0)) = 3)
      apply rt_drop hactL (ip94 616 (by decide)) (by rw [fn94_op_c15 16 (by decide)]; rfl)
      apply rt_depth hactL (ip94 617 (by decide)) (by rw [fn94_op_c15 17 (by decide)]; rfl)
      apply rt_not hcfg hactL (ip94 618 (by decide)) (by rw [fn94_op_c15 18 (by decide)]; rfl) hLenFit
      exact runsTo_refl _
    cases xs with
    | nil =>
      apply Exists.intro
      apply runsTo_trans hStep
      exact runsTo_until_exit _ 615 ctrl (encodeScriptNum 1) _ rfl hact (ip94 619 (by decide))
        (by rw [fn94_op_c15 19 (by decide)]; rfl) rfl rfl t1_toBool_one
    | cons y ys =>
      have hNz : (Int.ofNat (y :: ys).length == 0) = false := t1_ofNat_beq_zero _ (by simp)
      rw [hNz] at hStep
      obtain ⟨cRest, hRest⟩ := ih (by simp) (by simp at hSmall ⊢; omega)
      apply Exists.intro
      apply runsTo_trans hStep
      apply runsTo_trans (runsTo_until_continue _ 615 ctrl (encodeScriptNum 0) _ rfl hact (ip94 619 (by decide))
        (by rw [fn94_op_c15 19 (by decide)]; rfl) rfl rfl t1_toBool_zero)
      exact hRest

/-- Loop 6 (`633..660`): evaluate `EVAL_FINAL_POLY_256` at each `u` popped from `alt` and verify
    `EF3.scale folded ((b4Pow u 255 * M2V2_INV_16) % P) = m2v2EvalFinalPoly256Spec coeffs.reverse u`. -/
private theorem fn94_ep_eval_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn4 : List (ByteArray × ByteArray)) (htbl4 : HasWhirM2V2Blob4Table fn4)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (coeffs : List EF3) (h256 : coeffs.length = 256)
    (hCoeffsCan : ∀ i < 256, (coeffs.getD i EF3.zero).canonical)
    (items : List (Int × EF3)) (hne : items ≠ [])
    (hItems : ∀ it ∈ items, FpCanon it.1 ∧ it.2.canonical ∧
      EF3.scale it.2 ((b4Pow it.1 255 * M2V2_INV_16) % P) = m2v2EvalFinalPoly256Spec coeffs.reverse it.1) :
    let altItems := items.flatMap (fun it =>
      [encodeScriptNum it.1, encodeScriptNum it.2.c0, encodeScriptNum it.2.c1, encodeScriptNum it.2.c2])
    ∃ cost, RunsTo cost
      { ops := m2v2FnOps_94, ip := 634, codeSep := cs,
        stack := b4CoeffStack coeffs,
        altStack := altItems ++ [encodeScriptNum (-1)], controlStack := .loop 633 false :: ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 661, codeSep := cs,
        stack := b4CoeffStack coeffs,
        altStack := [encodeScriptNum (-1)], controlStack := ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  induction items with
  | nil => exact absurd rfl hne
  | cons hd tl ih =>
    intro altItems
    have hactL : executionIsActive (.loop 633 false :: ctrl) = true := by simp [executionIsActive, hact]
    have hlk26 := m2v2B4FnLookup_of_hasBlob4Table htbl4 m2v2B4FnLookup_2
    have hlk14 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_59
    rcases hItems hd (List.mem_cons_self ..) with ⟨huCan, hfCan, hEq⟩
    let u := hd.1
    let f := hd.2
    let u255 := b4Pow u 255
    let s := (u255 * M2V2_INV_16) % P
    let val := m2v2EvalFinalPoly256Spec coeffs.reverse u
    have hu255Can : FpCanon u255 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
    have hsCan : FpCanon s := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
    have hMulFit : FitsNum (u255 * M2V2_INV_16) := t1_mul_fits hu255Can t1_inv_16_canon
    have hTm : Int.tmod (u255 * M2V2_INV_16) P = s :=
      Int.tmod_eq_emod_of_nonneg (Int.mul_nonneg hu255Can.1 t1_inv_16_canon.1)
    have hValC0 : (EF3.scale f s).c0 = val.c0 := congrArg EF3.c0 hEq
    have hValC1 : (EF3.scale f s).c1 = val.c1 := congrArg EF3.c1 hEq
    have hValC2 : (EF3.scale f s).c2 = val.c2 := congrArg EF3.c2 hEq
    have hValCan : val.canonical := by
      dsimp only [val]; rw [← hEq]
      exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
             ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
             ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
    let tlAlt := tl.flatMap (fun it =>
      [encodeScriptNum it.1, encodeScriptNum it.2.c0, encodeScriptNum it.2.c1, encodeScriptNum it.2.c2]) ++ [encodeScriptNum (-1)]
    have hAltSplit : altItems ++ [encodeScriptNum (-1)] =
        encodeScriptNum u :: encodeScriptNum f.c0 :: encodeScriptNum f.c1 :: encodeScriptNum f.c2 :: tlAlt := by
      dsimp only [altItems, tlAlt, u, f]; simp [List.flatMap_cons]
    have hBody : ∃ c1, RunsTo c1
        { ops := m2v2FnOps_94, ip := 634, codeSep := cs,
          stack := b4CoeffStack coeffs,
          altStack := altItems ++ [encodeScriptNum (-1)], controlStack := .loop 633 false :: ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_94, ip := 654, codeSep := cs,
          stack := b4CoeffStack coeffs,
          altStack := tlAlt, controlStack := .loop 633 false :: ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      rw [hAltSplit]
      apply Exists.intro
      apply rt_fromAlt hactL (ip94 634 (by decide)) (by rw [fn94_op_c15 34 (by decide)]; rfl)
      apply rt_push (.direct 1) _ hcfg hactL (ip94 635 (by decide)) (by rw [fn94_op_c15 35 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_m2v2_b4Fn2_EVAL_FINAL_POLY_256 hactL (ip94 636 (by decide)) (by rw [fn94_op_c15 36 (by decide)]; rfl) hlk26 decode_m2v2B4FnBody_2
        ⟨hcfg, htbl4, rfl, rfl, rfl, coeffs, u, [], h256, hCoeffsCan, huCan,
         by simp only [List.append_nil], rfl⟩
      rw [List.append_nil]
      apply rt_fromAlt hactL (ip94 637 (by decide)) (by rw [fn94_op_c15 37 (by decide)]; rfl)
      apply rt_fromAlt hactL (ip94 638 (by decide)) (by rw [fn94_op_c15 38 (by decide)]; rfl)
      apply rt_fromAlt hactL (ip94 639 (by decide)) (by rw [fn94_op_c15 39 (by decide)]; rfl)
      apply rt_smallInt 6 hactL (ip94 640 (by decide)) (by rw [fn94_op_c16 0 (by decide)]; rfl)
      apply rt_roll hcfg hactL (ip94 641 (by decide)) (by rw [fn94_op_c16 1 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
      apply rt_push (.direct 9) _ hcfg hactL (ip94 642 (by decide)) (by rw [fn94_op_c16 2 (by decide)]; rfl) (by decide) (by decide)
      rw [t1_enc_inv_16]
      apply rt_mul hcfg hactL (ip94 643 (by decide)) (by rw [fn94_op_c16 3 (by decide)]; rfl)
        (m2v2_fitsNum_canon hu255Can) (m2v2_fitsNum_canon t1_inv_16_canon) hMulFit
      apply rt_push (.direct 9) _ hcfg hactL (ip94 644 (by decide)) (by rw [fn94_op_c16 4 (by decide)]; rfl) (by decide) (by decide)
      rw [m2v2_enc_P]
      apply rt_mod hcfg hactL (ip94 645 (by decide)) (by rw [fn94_op_c16 5 (by decide)]; rfl)
        hMulFit m2v2_fitsNum_P (by decide) (by rw [hTm]; exact m2v2_fitsNum_canon hsCan)
      rw [hTm]
      apply rt_push (.direct 1) _ hcfg hactL (ip94 646 (by decide)) (by rw [fn94_op_c16 6 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn59_MULF) hactL (ip94 647 (by decide)) (by rw [fn94_op_c16 7 (by decide)]; rfl) hlk14 decode_m2v2FnBody_59
        ⟨htbl4, rfl, hcfg, rfl, rfl, rfl, f, s, _, hfCan, hsCan, rfl, rfl⟩
      rw [hValC0, hValC1, hValC2]
      apply rt_smallInt 3 hactL (ip94 648 (by decide)) (by rw [fn94_op_c16 8 (by decide)]; rfl)
      apply rt_roll hcfg hactL (ip94 649 (by decide)) (by rw [fn94_op_c16 9 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
      apply rt_numEqVerify hcfg hactL (ip94 650 (by decide)) (by rw [fn94_op_c16 10 (by decide)]; rfl)
        (m2v2_fitsNum_canon hValCan.2.2) (m2v2_fitsNum_canon hValCan.2.2) rfl
      apply rt_rot hactL (ip94 651 (by decide)) (by rw [fn94_op_c16 11 (by decide)]; rfl)
      apply rt_numEqVerify hcfg hactL (ip94 652 (by decide)) (by rw [fn94_op_c16 12 (by decide)]; rfl)
        (m2v2_fitsNum_canon hValCan.2.1) (m2v2_fitsNum_canon hValCan.2.1) rfl
      apply rt_numEqVerify hcfg hactL (ip94 653 (by decide)) (by rw [fn94_op_c16 13 (by decide)]; rfl)
        (m2v2_fitsNum_canon hValCan.1) (m2v2_fitsNum_canon hValCan.1) rfl
      exact runsTo_refl _
    obtain ⟨c1, hB1⟩ := hBody
    cases tl with
    | nil =>
      have hTlEq : tlAlt = [encodeScriptNum (-1)] := rfl
      rw [hTlEq] at hB1
      apply Exists.intro
      apply runsTo_trans hB1
      apply rt_fromAlt hactL (ip94 654 (by decide)) (by rw [fn94_op_c16 14 (by decide)]; rfl)
      apply rt_dup hactL (ip94 655 (by decide)) (by rw [fn94_op_c16 15 (by decide)]; rfl)
      apply rt_push .op0 _ hcfg hactL (ip94 656 (by decide)) (by rw [fn94_op_c16 16 (by decide)]; rfl) (by decide) (by decide)
      rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
      apply rt_lt hcfg hactL (ip94 657 (by decide)) (by rw [fn94_op_c16 17 (by decide)]; rfl)
        t1_fits_neg1 (fitsNum_small 0 (by decide))
      rw [show decide ((-1 : Int) < Int.ofNat 0) = true by decide]
      apply rt_swap hactL (ip94 658 (by decide)) (by rw [fn94_op_c16 18 (by decide)]; rfl)
      apply rt_toAlt hactL (ip94 659 (by decide)) (by rw [fn94_op_c16 19 (by decide)]; rfl)
      exact runsTo_until_exit _ 633 ctrl (encodeBool true) _ rfl hact (ip94 660 (by decide))
        (by rw [fn94_op_c16 20 (by decide)]; rfl) rfl rfl (by decide)
    | cons nxt rest =>
      have hNxtCan := (hItems nxt (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
      have hNxtNotLt : decide (nxt.1 < Int.ofNat 0) = false := decide_eq_false (by have := hNxtCan.1; change ¬ (nxt.1 < 0); omega)
      have hTlSplit : tlAlt = encodeScriptNum nxt.1 ::
          (encodeScriptNum nxt.2.c0 :: encodeScriptNum nxt.2.c1 :: encodeScriptNum nxt.2.c2 ::
           rest.flatMap (fun it => [encodeScriptNum it.1, encodeScriptNum it.2.c0, encodeScriptNum it.2.c1, encodeScriptNum it.2.c2]) ++
           [encodeScriptNum (-1)]) := by
        dsimp only [tlAlt]; simp [List.flatMap_cons]
      obtain ⟨cRest, hRest⟩ := ih (by simp) (fun it hit => hItems it (List.mem_cons_of_mem _ hit))
      apply Exists.intro
      apply runsTo_trans hB1
      rw [hTlSplit]
      apply rt_fromAlt hactL (ip94 654 (by decide)) (by rw [fn94_op_c16 14 (by decide)]; rfl)
      apply rt_dup hactL (ip94 655 (by decide)) (by rw [fn94_op_c16 15 (by decide)]; rfl)
      apply rt_push .op0 _ hcfg hactL (ip94 656 (by decide)) (by rw [fn94_op_c16 16 (by decide)]; rfl) (by decide) (by decide)
      rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
      apply rt_lt hcfg hactL (ip94 657 (by decide)) (by rw [fn94_op_c16 17 (by decide)]; rfl)
        (m2v2_fitsNum_canon hNxtCan) (fitsNum_small 0 (by decide))
      rw [hNxtNotLt]
      apply rt_swap hactL (ip94 658 (by decide)) (by rw [fn94_op_c16 18 (by decide)]; rfl)
      apply rt_toAlt hactL (ip94 659 (by decide)) (by rw [fn94_op_c16 19 (by decide)]; rfl)
      apply runsTo_trans (runsTo_until_continue _ 633 ctrl (encodeBool false) _ rfl hact (ip94 660 (by decide))
        (by rw [fn94_op_c16 20 (by decide)]; rfl) rfl rfl (by decide))
      rw [← hTlSplit]
      exact hRest

/-- Loop 7 (`664..672`): drop `2 * k` elements from main stack below counter `k`. -/
private theorem fn94_ep_drop2_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn4 : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (k : Nat) (hk1 : 1 ≤ k) (hkLe : k ≤ 128) (xs rest : List ByteArray) (hxs : xs.length = 2 * k) :
    ∃ cost, RunsTo cost
      { ops := m2v2FnOps_94, ip := 665, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat k) :: (xs ++ rest),
        altStack := [], controlStack := .loop 664 false :: ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 673, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 0) :: rest,
        altStack := [], controlStack := ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  induction k generalizing xs with
  | zero => omega
  | succ k' ih =>
    have hactL : executionIsActive (.loop 664 false :: ctrl) = true := by simp [executionIsActive, hact]
    cases xs with
    | nil => simp at hxs; omega
    | cons a xs1 =>
      cases xs1 with
      | nil => simp at hxs; omega
      | cons b tl =>
        have htl : tl.length = 2 * k' := by simp at hxs; omega
        have hStep : RunsTo 7
            { ops := m2v2FnOps_94, ip := 665, codeSep := cs,
              stack := encodeScriptNum (Int.ofNat (k' + 1)) :: a :: b :: (tl ++ rest),
              altStack := [], controlStack := .loop 664 false :: ctrl,
              fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := m2v2FnOps_94, ip := 672, codeSep := cs,
              stack := encodeScriptNum (if (Int.ofNat k' == 0) = true then 1 else 0) ::
                       encodeScriptNum (Int.ofNat k') :: (tl ++ rest),
              altStack := [], controlStack := .loop 664 false :: ctrl,
              fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
          apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+0)))))) = 7)
          apply rt_rot hactL (ip94 665 (by decide)) (by rw [fn94_op_c16 25 (by decide)]; rfl)
          apply rt_drop hactL (ip94 666 (by decide)) (by rw [fn94_op_c16 26 (by decide)]; rfl)
          apply rt_swap hactL (ip94 667 (by decide)) (by rw [fn94_op_c16 27 (by decide)]; rfl)
          apply rt_drop hactL (ip94 668 (by decide)) (by rw [fn94_op_c16 28 (by decide)]; rfl)
          apply rt_1sub hcfg hactL (ip94 669 (by decide)) (by rw [fn94_op_c16 29 (by decide)]; rfl)
            (fitsNum_small (k' + 1) (by omega)) (by rw [t0_ofNat_1sub]; exact fitsNum_small k' (by omega))
          rw [t0_ofNat_1sub]
          apply rt_dup hactL (ip94 670 (by decide)) (by rw [fn94_op_c16 30 (by decide)]; rfl)
          apply rt_not hcfg hactL (ip94 671 (by decide)) (by rw [fn94_op_c16 31 (by decide)]; rfl)
            (fitsNum_small k' (by omega))
          exact runsTo_refl _
        cases k' with
        | zero =>
          have htlNil : tl = [] := List.eq_nil_of_length_eq_zero htl
          rw [htlNil, List.nil_append] at hStep
          rw [htlNil, List.cons_append, List.cons_append, List.nil_append]
          apply Exists.intro
          apply runsTo_trans hStep
          exact runsTo_until_exit _ 664 ctrl (encodeScriptNum 1) _ rfl hact (ip94 672 (by decide))
            (by rw [fn94_op_c16 32 (by decide)]; rfl) rfl rfl t1_toBool_one
        | succ k'' =>
          have hNz : (Int.ofNat (k'' + 1) == 0) = false := t1_ofNat_beq_zero _ (by omega)
          rw [hNz] at hStep
          obtain ⟨cRest, hRest⟩ := ih (by omega) (by omega) tl htl
          apply Exists.intro
          apply runsTo_trans hStep
          apply runsTo_trans (runsTo_until_continue _ 664 ctrl (encodeScriptNum 0) _ rfl hact (ip94 672 (by decide))
            (by rw [fn94_op_c16 32 (by decide)]; rfl) rfl rfl t1_toBool_zero)
          exact hRest

/-- **Certified Shared Epilogue (`fn94`, `ip = 505..679`):**
    Under `HasWhirM2V2Blob4Table fn4` and `WhirM2V2RoleT1EpilogueValid tx shared qList leavesAct n1`,
    runs cleanly from `ip = 505` to `ip = 679`, leaving `[1]` on stack and `[]` on altStack. -/
theorem fn94_epilogue (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn4 : List (ByteArray × ByteArray)) (htbl4 : HasWhirM2V2Blob4Table fn4)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (shared qList leavesAct : ByteArray) (n1 : Nat)
    (hVal : WhirM2V2RoleT1EpilogueValid tx shared qList leavesAct n1) :
    ∃ cost, RunsTo cost
      { ops := m2v2FnOps_94, ip := 505, codeSep := cs,
        stack := [leavesAct, qList, encodeScriptNum (Int.ofNat n1), shared],
        altStack := [], controlStack := ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 679, codeSep := cs,
        stack := [encodeScriptNum (Int.ofNat 1)],
        altStack := [], controlStack := ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  rcases hVal with ⟨hShSz, hn1Le, hqSz, hLSz, hCase⟩
  have hZeroCase : n1 = 0 →
      ∃ cost, RunsTo cost
        { ops := m2v2FnOps_94, ip := 505, codeSep := cs,
          stack := [leavesAct, qList, encodeScriptNum (Int.ofNat n1), shared],
          altStack := [], controlStack := ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_94, ip := 679, codeSep := cs,
          stack := [encodeScriptNum (Int.ofNat 1)],
          altStack := [], controlStack := ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro hn0; subst hn0
    have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
    have hinactF : executionIsActive (.cond false :: ctrl) = false := by simp [executionIsActive]
    apply Exists.intro
    apply rt_smallInt 2 hact (ip94 505 (by decide)) (by rw [fn94_op_c12 25 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip94 506 (by decide)) (by rw [fn94_op_c12 26 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
    apply rt_not hcfg hact (ip94 507 (by decide)) (by rw [fn94_op_c12 27 (by decide)]; rfl) (fitsNum_small 0 (by decide))
    apply t0_rt_if hact (ip94 508 (by decide)) (by rw [fn94_op_c12 28 (by decide)]; rfl)
    rw [show (Int.ofNat 0 == 0) = true by decide, if_pos rfl, t1_toBool_one]
    apply rt_2drop hactT (ip94 509 (by decide)) (by rw [fn94_op_c12 29 (by decide)]; rfl)
    apply rt_2drop hactT (ip94 510 (by decide)) (by rw [fn94_op_c12 30 (by decide)]; rfl)
    apply rt_smallInt 1 hactT (ip94 511 (by decide)) (by rw [fn94_op_c12 31 (by decide)]; rfl)
    apply t0_rt_else (ip94 512 (by decide)) (by rw [fn94_op_c12 32 (by decide)]; rfl)
    apply t0_rt_skip_inactive hinactF fn94_skip_513_677
    apply t0_rt_endif (ip94 678 (by decide)) (by rw [fn94_op_c16 38 (by decide)]; rfl)
    exact runsTo_refl _
  rcases hCase with hn0 | ⟨inp0, inp2, hIn0, hIn0Sz, hIn0Max, hIn0Pref, hIn2, hIn2Sz, hIn2Max, hIn2Pref,
      hCoeffsCan, ha2, ha3, ha4, ha5, hQueries⟩
  · exact hZeroCase hn0
  · by_cases hn0 : n1 = 0
    · exact hZeroCase hn0
    · have hn1Pos : 1 ≤ n1 := by omega
      have hnNz : (Int.ofNat n1 == 0) = false := t1_ofNat_beq_zero n1 hn0
      have hactE : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      have hinactF : executionIsActive (.cond false :: ctrl) = false := by simp [executionIsActive]
      have hlk1a := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_66
      have hlkA7 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_19
      have hlk25 := m2v2B4FnLookup_of_hasBlob4Table htbl4 m2v2B4FnLookup_1
      let a2 := decodeEF3_24 (shared.extract 288 312)
      let a3 := decodeEF3_24 (shared.extract 312 336)
      let a4 := decodeEF3_24 (shared.extract 336 360)
      let a5 := decodeEF3_24 (shared.extract 360 384)
      let ybis : Nat → Int := fun i => m2v2T1Ybi (readU32LE qList (4 * i))
      let fpLo := inp2.unlockingBytecode.extract 5532 8604
      let fpHi := inp0.unlockingBytecode.extract 5047 8119
      let fp6144 := fpLo ++ fpHi
      let coeffs := m2v2DecodeEF3Slice fp6144 0 256
      have hFpLoSz : fpLo.size = 3072 := by rw [ba_size_extract _ 5532 8604 (by omega)]; omega
      have hFpHiSz : fpHi.size = 3072 := by rw [ba_size_extract _ 5047 8119 (by omega)]; omega
      have hFp6144Sz : fp6144.size = 6144 := by
        change fp6144.data.size = 6144; rw [t0_ba_data_size_append]; change fpLo.size + fpHi.size = 6144; omega
      have hAlphasEq : (shared.extract 288 shared.size).extract 0 96 = shared.extract 288 384 := by
        have h := ba_extract_extract shared 288 shared.size 0 96 (by omega) (by omega)
        simpa [Nat.add_zero] using h
      have hSh288Sz : (shared.extract 288 shared.size).size = 863 := by
        rw [ba_size_extract _ 288 shared.size (by omega), hShSz]; omega
      obtain ⟨t5, t4, t3, t2, t1, t0, hTabs6, ht5, ht4, ht3, ht2, ht1, ht0⟩ :=
        t0_mkPowTablesSpec_6 M2V2_W23_INV t1_w23_inv_canon
      have hQ0Eq : qList.extract (4 * 0) (4 * n1) = qList := by
        rw [Nat.mul_zero, ← hqSz]; exact t0_ba_extract_full qList
      have hL0Eq : leavesAct.extract 0 (400 * n1) = leavesAct := by
        rw [← hLSz]; exact t0_ba_extract_full leavesAct
      have hCanAlphas : ∀ j < 4, (decodeEF3_24 (shared.extract (288 + 24 * j) (288 + 24 * (j + 1)))).canonical := by
        intro j hj
        match j with
        | 0 => exact ha2
        | 1 => exact ha3
        | 2 => exact ha4
        | 3 => exact ha5
        | j + 4 => omega
      obtain ⟨cYbi, hYbi⟩ := fn94_ep_ybi_loop tx idx cfg hcfg fn4 htbl4 cs (.cond true :: ctrl) hactE
        t5 t4 t3 t2 t1 t0 ht5 ht4 ht3 ht2 ht1 ht0
        qList n1 hn1Le hqSz (fun i hi => (hQueries i hi).1) [leavesAct, qList] n1 0 hn1Pos (by omega)
        [encodeScriptNum (-1), shared.extract 288 384]
      rw [hQ0Eq] at hYbi
      obtain ⟨cPair, hPair⟩ := fn94_ep_leaf_pair_loop tx idx cfg hcfg fn4 cs (.cond true :: ctrl) hactE
        leavesAct n1 hn1Le hLSz ybis n1 hn1Pos (Nat.le_refl n1) [ByteArray.empty]
        [encodeScriptNum (-1), shared.extract 288 384]
      rw [hL0Eq] at hPair
      have hYbiListEq :
          ((List.range n1).map (fun j => encodeScriptNum (m2v2T1Ybi (readU32LE qList (4 * (0 + j)))))).reverse =
          ((List.range n1).map (fun i => encodeScriptNum (ybis i))).reverse := by
        apply congrArg List.reverse; apply List.map_congr_left; intro j _; simp [ybis]
      rw [hYbiListEq] at hYbi
      obtain ⟨cCol, hCol⟩ := fn94_ep_colsk_loop tx idx cfg hcfg fn4 htbl4 cs (.cond true :: ctrl) hactE
        shared hShSz hCanAlphas
        ((List.range n1).flatMap (fun i => [encodeScriptNum (ybis i), leavesAct.extract (400 * i) (400 * i + 384)]) ++ [ByteArray.empty])
      obtain ⟨cFold, hFold⟩ := fn94_ep_fold_loop tx idx cfg hcfg fn4 htbl4 cs (.cond true :: ctrl) hactE
        a2 a3 a4 a5 ha2 ha3 ha4 ha5 leavesAct n1 hLSz ybis
        (fun i _ => m2v2T1Ybi_canon _) (fun i _ => m2v2T1Ybi_pos _)
        (fun i hi => (hQueries i hi).2.1) n1 0 hn1Pos (by omega) [encodeScriptNum (-1)]
      have hPairs0Eq : (List.range n1).flatMap (fun j =>
          [encodeScriptNum (ybis (0 + j)), leavesAct.extract (400 * (0 + j)) (400 * (0 + j) + 384)]) =
          (List.range n1).flatMap (fun i => [encodeScriptNum (ybis i), leavesAct.extract (400 * i) (400 * i + 384)]) := by
        apply t1_flatMap_congr; intro j _; simp
      rw [hPairs0Eq] at hFold
      let hoisted :=
        [encodeScriptNum (colsk a5).2.2, encodeScriptNum (colsk a5).2.1, encodeScriptNum (colsk a5).1,
         encodeScriptNum (colsk a4).2.2, encodeScriptNum (colsk a4).2.1, encodeScriptNum (colsk a4).1,
         encodeScriptNum (colsk a3).2.2, encodeScriptNum (colsk a3).2.1, encodeScriptNum (colsk a3).1,
         encodeScriptNum (colsk a2).2.2, encodeScriptNum (colsk a2).2.1, encodeScriptNum (colsk a2).1]
      let evalItems : List (Int × EF3) := ((List.range n1).map (fun j =>
        let (f, u) := m2v2FoldExtK4EF3 a2 a3 a4 a5 (leavesAct.extract (400 * j) (400 * j + 384)) (ybis j)
        (u, f))).reverse
      have hEvalNe : evalItems ≠ [] := by
        dsimp only [evalItems]
        intro h
        have hlen := congrArg List.length h
        simp at hlen; omega
      have hEvalAltEq :
          ((List.range n1).map (fun j =>
            let (f, u) := m2v2FoldExtK4EF3 a2 a3 a4 a5 (leavesAct.extract (400 * (0 + j)) (400 * (0 + j) + 384)) (ybis (0 + j))
            [encodeScriptNum u, encodeScriptNum f.c0, encodeScriptNum f.c1, encodeScriptNum f.c2])).reverse.flatten =
          evalItems.flatMap (fun it =>
            [encodeScriptNum it.1, encodeScriptNum it.2.c0, encodeScriptNum it.2.c1, encodeScriptNum it.2.c2]) := by
        dsimp only [evalItems]
        rw [t1_flatMap_eq_flatten_map, List.map_reverse, List.map_map]
        apply congrArg List.flatten; apply congrArg List.reverse; apply List.map_congr_left; intro j _
        simp only [Nat.zero_add, Function.comp]
      rw [hEvalAltEq] at hFold
      have hEvalProps : ∀ it ∈ evalItems, FpCanon it.1 ∧ it.2.canonical ∧
          EF3.scale it.2 ((b4Pow it.1 255 * M2V2_INV_16) % P) = m2v2EvalFinalPoly256Spec coeffs.reverse it.1 := by
        intro it hit
        simp only [evalItems, List.mem_reverse, List.mem_map, List.mem_range] at hit
        rcases hit with ⟨j, hj, rfl⟩
        have hq := hQueries j hj
        have hfEq := (unpack17_foldExtK4Spec a2 a3 a4 a5 (leavesAct.extract (400 * j) (400 * j + 384)) (ybis j)
          ha2 ha3 ha4 ha5 hq.2.1 (m2v2T1Ybi_canon _)).symm
        have hfCan : (m2v2FoldExtK4EF3 a2 a3 a4 a5 (leavesAct.extract (400 * j) (400 * j + 384)) (ybis j)).1.canonical := by
          rw [hfEq]
          exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
                 ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
                 ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
        exact ⟨foldExtK4Spec_snd_canon a2 a3 a4 a5 (leavesAct.extract (400 * j) (400 * j + 384)) (ybis j), hfCan, hq.2.2⟩
      obtain ⟨cDrain, hDrain⟩ := fn94_ep_drain_loop tx idx cfg hcfg fn4 cs (.cond true :: ctrl) hactE
        (evalItems.flatMap (fun it =>
          [encodeScriptNum it.1, encodeScriptNum it.2.c0, encodeScriptNum it.2.c1, encodeScriptNum it.2.c2]) ++ [encodeScriptNum (-1)])
        (hoisted ++ [ByteArray.empty]) (by simp [hoisted]) (by simp [hoisted])
      obtain ⟨cEval, hEval⟩ := fn94_ep_eval_loop tx idx cfg hcfg fn4 htbl4 cs (.cond true :: ctrl) hactE
        coeffs (by simp [coeffs, m2v2DecodeEF3Slice]) hCoeffsCan evalItems hEvalNe hEvalProps
      obtain ⟨cDrop2, hDrop2⟩ := fn94_ep_drop2_loop tx idx cfg hcfg fn4 cs (.cond true :: ctrl) hactE
        128 (by decide) (by decide) (b4CoeffStack coeffs) [] (by simp [b4CoeffStack, coeffs, m2v2DecodeEF3Slice])
      have hPackedEq : b4PackedSlice fp6144 0 256 = b4CoeffStack coeffs := rfl
      apply Exists.intro
      -- `505..512`: `n1 ≠ 0` takes `ELSE` branch
      apply rt_smallInt 2 hact (ip94 505 (by decide)) (by rw [fn94_op_c12 25 (by decide)]; rfl)
      apply rt_pick hcfg hact (ip94 506 (by decide)) (by rw [fn94_op_c12 26 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
      apply rt_not hcfg hact (ip94 507 (by decide)) (by rw [fn94_op_c12 27 (by decide)]; rfl) (fitsNum_small n1 (by omega))
      rw [hnNz]
      apply t0_rt_if hact (ip94 508 (by decide)) (by rw [fn94_op_c12 28 (by decide)]; rfl)
      rw [if_neg (by decide : ¬ (false = true)), t1_toBool_zero]
      apply t0_rt_skip_inactive hinactF fn94_skip_509_511
      apply t0_rt_else (ip94 512 (by decide)) (by rw [fn94_op_c12 32 (by decide)]; rfl)
      -- `513..533`: drop `n1`, slice `alphas1 = shared[288..384)`, `MK_POW 6 M2V2_W23_INV`, pick `qList`
      apply rt_smallInt 2 hactE (ip94 513 (by decide)) (by rw [fn94_op_c12 33 (by decide)]; rfl)
      apply rt_roll hcfg hactE (ip94 514 (by decide)) (by rw [fn94_op_c12 34 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
      apply rt_drop hactE (ip94 515 (by decide)) (by rw [fn94_op_c12 35 (by decide)]; rfl)
      apply rt_smallInt 2 hactE (ip94 516 (by decide)) (by rw [fn94_op_c12 36 (by decide)]; rfl)
      apply rt_roll hcfg hactE (ip94 517 (by decide)) (by rw [fn94_op_c12 37 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
      apply rt_push (.direct 2) _ hcfg hactE (ip94 518 (by decide)) (by rw [fn94_op_c12 38 (by decide)]; rfl) (by decide) (by decide)
      rw [t1_enc_288]
      apply rt_split hcfg hactE (ip94 519 (by decide)) (by rw [fn94_op_c12 39 (by decide)]; rfl) (fitsNum_small 288 (by decide)) (by omega)
      apply rt_nip hactE (ip94 520 (by decide)) (by rw [fn94_op_c13 0 (by decide)]; rfl)
      apply rt_push (.direct 1) _ hcfg hactE (ip94 521 (by decide)) (by rw [fn94_op_c13 1 (by decide)]; rfl) (by decide) (by decide)
      rw [t1_enc_96]
      apply rt_split hcfg hactE (ip94 522 (by decide)) (by rw [fn94_op_c13 2 (by decide)]; rfl) (fitsNum_small 96 (by decide)) (by rw [hSh288Sz]; decide)
      rw [hAlphasEq]
      apply rt_drop hactE (ip94 523 (by decide)) (by rw [fn94_op_c13 3 (by decide)]; rfl)
      apply rt_toAlt hactE (ip94 524 (by decide)) (by rw [fn94_op_c13 4 (by decide)]; rfl)
      apply rt_op1Negate hactE (ip94 525 (by decide)) (by rw [fn94_op_c13 5 (by decide)]; rfl)
      rw [t0_enc_neg1]
      apply rt_toAlt hactE (ip94 526 (by decide)) (by rw [fn94_op_c13 6 (by decide)]; rfl)
      apply rt_push (.direct 9) _ hcfg hactE (ip94 527 (by decide)) (by rw [fn94_op_c13 7 (by decide)]; rfl) (by decide) (by decide)
      rw [t1_enc_w23_inv]
      apply rt_smallInt 6 hactE (ip94 528 (by decide)) (by rw [fn94_op_c13 8 (by decide)]; rfl)
      apply rt_push (.direct 1) _ hcfg hactE (ip94 529 (by decide)) (by rw [fn94_op_c13 9 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn66_MK_POW) hactE (ip94 530 (by decide)) (by rw [fn94_op_c13 10 (by decide)]; rfl) hlk1a decode_m2v2FnBody_66
        ⟨htbl4, rfl, hcfg, rfl, rfl, 6, M2V2_W23_INV, [leavesAct, qList], by decide, by decide, t1_w23_inv_canon, rfl, rfl, rfl⟩
      rw [hTabs6]; simp only [List.cons_append, List.nil_append]
      apply rt_smallInt 7 hactE (ip94 531 (by decide)) (by rw [fn94_op_c13 11 (by decide)]; rfl)
      apply rt_pick hcfg hactE (ip94 532 (by decide)) (by rw [fn94_op_c13 12 (by decide)]; rfl) (fitsNum_small 7 (by decide)) rfl
      apply t0_rt_begin hactE (ip94 533 (by decide)) (by rw [fn94_op_c13 13 (by decide)]; rfl)
      -- Loop 1 (`534..552`)
      apply runsTo_trans hYbi
      -- `552..559`: drop empty, drop 6 tables, nip `qList`, push `0` sentinel, swap, begin Loop 2
      apply rt_drop hactE (ip94 552 (by decide)) (by rw [fn94_op_c13 32 (by decide)]; rfl)
      apply rt_2drop hactE (ip94 553 (by decide)) (by rw [fn94_op_c13 33 (by decide)]; rfl)
      apply rt_2drop hactE (ip94 554 (by decide)) (by rw [fn94_op_c13 34 (by decide)]; rfl)
      apply rt_2drop hactE (ip94 555 (by decide)) (by rw [fn94_op_c13 35 (by decide)]; rfl)
      apply rt_nip hactE (ip94 556 (by decide)) (by rw [fn94_op_c13 36 (by decide)]; rfl)
      apply rt_push .op0 _ hcfg hactE (ip94 557 (by decide)) (by rw [fn94_op_c13 37 (by decide)]; rfl) (by decide) (by decide)
      apply rt_swap hactE (ip94 558 (by decide)) (by rw [fn94_op_c13 38 (by decide)]; rfl)
      apply t0_rt_begin hactE (ip94 559 (by decide)) (by rw [fn94_op_c13 39 (by decide)]; rfl)
      -- Loop 2 (`560..572`)
      apply runsTo_trans hPair
      -- `572..576`: drop empty, drop `-1` from alt, pop `alphas1`, begin Loop 3
      apply rt_drop hactE (ip94 572 (by decide)) (by rw [fn94_op_c14 12 (by decide)]; rfl)
      apply rt_fromAlt hactE (ip94 573 (by decide)) (by rw [fn94_op_c14 13 (by decide)]; rfl)
      apply rt_drop hactE (ip94 574 (by decide)) (by rw [fn94_op_c14 14 (by decide)]; rfl)
      apply rt_fromAlt hactE (ip94 575 (by decide)) (by rw [fn94_op_c14 15 (by decide)]; rfl)
      apply t0_rt_begin hactE (ip94 576 (by decide)) (by rw [fn94_op_c14 16 (by decide)]; rfl)
      -- Loop 3 (`577..588`)
      apply runsTo_trans hCol
      -- `588..591`: drop empty, push `-1` sentinel to alt, begin Loop 4
      apply rt_drop hactE (ip94 588 (by decide)) (by rw [fn94_op_c14 28 (by decide)]; rfl)
      apply rt_op1Negate hactE (ip94 589 (by decide)) (by rw [fn94_op_c14 29 (by decide)]; rfl)
      rw [t0_enc_neg1]
      apply rt_toAlt hactE (ip94 590 (by decide)) (by rw [fn94_op_c14 30 (by decide)]; rfl)
      apply t0_rt_begin hactE (ip94 591 (by decide)) (by rw [fn94_op_c14 31 (by decide)]; rfl)
      -- Loop 4 (`592..615`)
      rw [← List.append_assoc]
      apply runsTo_trans hFold
      -- Loop 5 (`615..620`): drain stack
      apply t0_rt_begin hactE (ip94 615 (by decide)) (by rw [fn94_op_c15 15 (by decide)]; rfl)
      apply runsTo_trans hDrain
      -- `620..633`: read `fpLo` (IN 2) & `fpHi` (IN 0), `CAT`, `UNPACK_FP256`, begin Loop 6
      apply rt_smallInt 2 hactE (ip94 620 (by decide)) (by rw [fn94_op_c15 20 (by decide)]; rfl)
      apply rt_inputBytecode hcfg hactE (ip94 621 (by decide)) (by rw [fn94_op_c15 21 (by decide)]; rfl) (fitsNum_small 2 (by decide)) hIn2 hIn2Max
      apply rt_push (.direct 2) _ hcfg hactE (ip94 622 (by decide)) (by rw [fn94_op_c15 22 (by decide)]; rfl) (by decide) (by decide)
      rw [t1_enc_5529]
      apply rt_push (.direct 1) _ hcfg hactE (ip94 623 (by decide)) (by rw [fn94_op_c15 23 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn19_READ_FP_3072) hactE (ip94 624 (by decide)) (by rw [fn94_op_c15 24 (by decide)]; rfl) hlkA7 decode_m2v2FnBody_19
        ⟨htbl4, rfl, hcfg, rfl, rfl, rfl, inp2.unlockingBytecode, 5529, [], fitsNum_small 5529 (by decide), by omega, hIn2Pref, rfl, rfl⟩
      apply rt_push .op0 _ hcfg hactE (ip94 625 (by decide)) (by rw [fn94_op_c15 25 (by decide)]; rfl) (by decide) (by decide)
      rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
      apply rt_inputBytecode hcfg hactE (ip94 626 (by decide)) (by rw [fn94_op_c15 26 (by decide)]; rfl) (fitsNum_small 0 (by decide)) hIn0 hIn0Max
      apply rt_push (.direct 2) _ hcfg hactE (ip94 627 (by decide)) (by rw [fn94_op_c15 27 (by decide)]; rfl) (by decide) (by decide)
      rw [t1_enc_5044]
      apply rt_push (.direct 1) _ hcfg hactE (ip94 628 (by decide)) (by rw [fn94_op_c15 28 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn19_READ_FP_3072) hactE (ip94 629 (by decide)) (by rw [fn94_op_c15 29 (by decide)]; rfl) hlkA7 decode_m2v2FnBody_19
        ⟨htbl4, rfl, hcfg, rfl, rfl, rfl, inp0.unlockingBytecode, 5044, _, fitsNum_small 5044 (by decide), by omega, hIn0Pref, rfl, rfl⟩
      apply rt_cat hcfg hactE (ip94 630 (by decide)) (by rw [fn94_op_c15 30 (by decide)]; rfl)
        (by rw [t0_ba_data_size_append]; change fpLo.size + fpHi.size ≤ 10000; omega)
      apply rt_push (.direct 1) _ hcfg hactE (ip94 631 (by decide)) (by rw [fn94_op_c15 31 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_m2v2_b4Fn1_UNPACK_FP256 hactE (ip94 632 (by decide)) (by rw [fn94_op_c15 32 (by decide)]; rfl) hlk25 decode_m2v2B4FnBody_1
        ⟨hcfg, htbl4, rfl, rfl, rfl, fp6144, [], hFp6144Sz, rfl, rfl⟩
      rw [List.append_nil, hPackedEq]
      apply t0_rt_begin hactE (ip94 633 (by decide)) (by rw [fn94_op_c15 33 (by decide)]; rfl)
      -- Loop 6 (`634..661`)
      apply runsTo_trans hEval
      -- `661..678`: drop `-1` from alt, drop 256 coeffs in 128 pairs, verify empty stack, push `1`, `ENDIF`
      apply rt_fromAlt hactE (ip94 661 (by decide)) (by rw [fn94_op_c16 21 (by decide)]; rfl)
      apply rt_drop hactE (ip94 662 (by decide)) (by rw [fn94_op_c16 22 (by decide)]; rfl)
      apply rt_push (.direct 2) _ hcfg hactE (ip94 663 (by decide)) (by rw [fn94_op_c16 23 (by decide)]; rfl) (by decide) (by decide)
      rw [t1_enc_128]
      apply t0_rt_begin hactE (ip94 664 (by decide)) (by rw [fn94_op_c16 24 (by decide)]; rfl)
      rw [show b4CoeffStack coeffs = b4CoeffStack coeffs ++ [] from (List.append_nil _).symm]
      apply runsTo_trans hDrop2
      apply rt_drop hactE (ip94 673 (by decide)) (by rw [fn94_op_c16 33 (by decide)]; rfl)
      apply rt_depth hactE (ip94 674 (by decide)) (by rw [fn94_op_c16 34 (by decide)]; rfl)
      apply rt_not hcfg hactE (ip94 675 (by decide)) (by rw [fn94_op_c16 35 (by decide)]; rfl) (fitsNum_small 0 (by decide))
      rw [show (Int.ofNat 0 == 0) = true by decide, if_pos rfl]
      apply rt_verify hactE (ip94 676 (by decide)) (by rw [fn94_op_c16 36 (by decide)]; rfl) t1_toBool_one
      apply rt_smallInt 1 hactE (ip94 677 (by decide)) (by rw [fn94_op_c16 37 (by decide)]; rfl)
      apply t0_rt_endif (ip94 678 (by decide)) (by rw [fn94_op_c16 38 (by decide)]; rfl)
      exact runsTo_refl _

end CashVM.WhirM2Blake3V2Cert
