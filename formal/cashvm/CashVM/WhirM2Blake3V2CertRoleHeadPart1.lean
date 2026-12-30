import CashVM.WhirM2Blake3V2CertSumcheck
import CashVM.WhirM2Blake3V2CertSqzQ
import CashVM.WhirM2Blake3V2CertEqQuad
import CashVM.WhirM2Blake3V2CertMle64

/-!
# CashVM.WhirM2Blake3V2CertRoleHeadPart1

Part 1 of the 100% separate-specification Lean 4 CashVM bytecode certification of
shipped **`m2v2FnBody_89`** (`id = 0x35`, `ROLE_HEAD`, Input 0 `HEAD+FP1`,
678 ops, 2 loops, 0 ifs) from `whir-m2-blake3-v2/code/blob1.hex`:

1. O(log N) chunk indexing `fn89_op_c0 .. fn89_op_c16` for `m2v2FnOps_89`.
2. Complete independent mathematical specification (`M2V2RoleHeadWitness`,
   `m2v2RoleHeadPhead`, `m2v2RoleHeadInitSt`, `M2V2RoleHeadValid`, `m2v2RoleHeadCost`)
   covering every single cryptographic check in `ROLE_HEAD` + exact bridge to
   `WhirM2V2RoleHeadValid` (`WhirM2Blake3V2Spec`).
3. Pure-kernel CashVM Hoare proofs for Phases 0–5 (`ip = 0..242`):
   - `fn89_phase0` (`0..40`): header validation (`DEPTH = 4`, `nf = 32 B`, `phead = 5008 B`,
     `fpHi = 3072 B`, `shared = 1151 B`), domain prefix `INIT_ST || 0x00 || ROOT || nf`,
     and `TXOUTPUTCOUNT` setup.
   - `fn89_phase1` (`40..87`): BCH-2026 `CTX` output serialization loop (`43 * nOut + 4` steps).
   - `fn89_phase2` (`87..115`): 4×56-bit `ctxHashToLanes32` packing & initial state `st0`.
   - `fn89_phase3` (`115..153`): `rt0` binding (`shared[0..32)`), `OBS(st0, rt0)`,
     `gammaLu` (`shared[96..120)`), `betaLu` (`shared[120..144)`), `stBeforeGkr` (`shared[64..96)`).
   - `fn89_phase4` (`153..195`): `READ_IN3_GKR_AUX` (`handoff`), `alphaAir` (`shared[840..864)`),
     and 11-iteration `SQZ_EF` loop generating `rZc264` (`11 × 24 B`).
   - `fn89_phase5` (`195..242`): `betaZc` (`shared[864..888)`), `g0` observation,
     initial zerocheck claim `sLeafHat * betaZc + g0`, 11-round degree-9 sumcheck (`SC_DEG9`),
     and `chals9 == shared[576..840)` binding.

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

/-! ## Section 1: O(log N) Chunk Indexing for `m2v2FnOps_89` (678 ops) -/

theorem fn89_op_c16 (i : Nat) (hi : i < 38) :
    m2v2FnOps_89[640 + i]'(by rw [m2v2FnOps_89_size]; omega) = m2v2Fn_89__c16[i]'hi := by
  unfold m2v2FnOps_89; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t3_0]; omega)]
  simp only [m2v2Fn_89__sz_t3_0, show 640 + i - 640 = i by omega]; rfl

theorem fn89_op_c0 (i : Nat) (hi : i < 40) :
    m2v2FnOps_89[0 + i]'(by rw [m2v2FnOps_89_size]; omega) = m2v2Fn_89__c0[i]'hi := by
  unfold m2v2FnOps_89; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t3_0]; omega)]
  unfold m2v2Fn_89__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t2_0]; omega)]
  unfold m2v2Fn_89__t2_0; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t1_0]; omega)]
  unfold m2v2Fn_89__t1_0; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t0_0]; omega)]
  unfold m2v2Fn_89__t0_0; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_c0]; omega)]
  simp only [Nat.zero_add]; rfl

theorem fn89_op_c1 (i : Nat) (hi : i < 40) :
    m2v2FnOps_89[40 + i]'(by rw [m2v2FnOps_89_size]; omega) = m2v2Fn_89__c1[i]'hi := by
  unfold m2v2FnOps_89; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t3_0]; omega)]
  unfold m2v2Fn_89__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t2_0]; omega)]
  unfold m2v2Fn_89__t2_0; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t1_0]; omega)]
  unfold m2v2Fn_89__t1_0; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t0_0]; omega)]
  unfold m2v2Fn_89__t0_0; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_c0]; omega)]
  simp only [m2v2Fn_89__sz_c0, show 40 + i - 40 = i by omega]; rfl

theorem fn89_op_c2 (i : Nat) (hi : i < 40) :
    m2v2FnOps_89[80 + i]'(by rw [m2v2FnOps_89_size]; omega) = m2v2Fn_89__c2[i]'hi := by
  unfold m2v2FnOps_89; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t3_0]; omega)]
  unfold m2v2Fn_89__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t2_0]; omega)]
  unfold m2v2Fn_89__t2_0; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t1_0]; omega)]
  unfold m2v2Fn_89__t1_0; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t0_0]; omega)]
  simp only [m2v2Fn_89__sz_t0_0, show 80 + i - 80 = 0 + i by omega]
  unfold m2v2Fn_89__t0_1; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_c2]; omega)]
  simp only [Nat.zero_add]; rfl

theorem fn89_op_c3 (i : Nat) (hi : i < 40) :
    m2v2FnOps_89[120 + i]'(by rw [m2v2FnOps_89_size]; omega) = m2v2Fn_89__c3[i]'hi := by
  unfold m2v2FnOps_89; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t3_0]; omega)]
  unfold m2v2Fn_89__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t2_0]; omega)]
  unfold m2v2Fn_89__t2_0; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t1_0]; omega)]
  unfold m2v2Fn_89__t1_0; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t0_0]; omega)]
  simp only [m2v2Fn_89__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold m2v2Fn_89__t0_1; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_c2]; omega)]
  simp only [m2v2Fn_89__sz_c2, show 40 + i - 40 = i by omega]; rfl

theorem fn89_op_c4 (i : Nat) (hi : i < 40) :
    m2v2FnOps_89[160 + i]'(by rw [m2v2FnOps_89_size]; omega) = m2v2Fn_89__c4[i]'hi := by
  unfold m2v2FnOps_89; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t3_0]; omega)]
  unfold m2v2Fn_89__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t2_0]; omega)]
  unfold m2v2Fn_89__t2_0; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t1_0]; omega)]
  simp only [m2v2Fn_89__sz_t1_0, show 160 + i - 160 = 0 + i by omega]
  unfold m2v2Fn_89__t1_1; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t0_2]; omega)]
  unfold m2v2Fn_89__t0_2; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_c4]; omega)]
  simp only [Nat.zero_add]; rfl

theorem fn89_op_c5 (i : Nat) (hi : i < 40) :
    m2v2FnOps_89[200 + i]'(by rw [m2v2FnOps_89_size]; omega) = m2v2Fn_89__c5[i]'hi := by
  unfold m2v2FnOps_89; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t3_0]; omega)]
  unfold m2v2Fn_89__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t2_0]; omega)]
  unfold m2v2Fn_89__t2_0; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t1_0]; omega)]
  simp only [m2v2Fn_89__sz_t1_0, show 200 + i - 160 = 40 + i by omega]
  unfold m2v2Fn_89__t1_1; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t0_2]; omega)]
  unfold m2v2Fn_89__t0_2; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_c4]; omega)]
  simp only [m2v2Fn_89__sz_c4, show 40 + i - 40 = i by omega]; rfl

theorem fn89_op_c6 (i : Nat) (hi : i < 40) :
    m2v2FnOps_89[240 + i]'(by rw [m2v2FnOps_89_size]; omega) = m2v2Fn_89__c6[i]'hi := by
  unfold m2v2FnOps_89; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t3_0]; omega)]
  unfold m2v2Fn_89__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t2_0]; omega)]
  unfold m2v2Fn_89__t2_0; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t1_0]; omega)]
  simp only [m2v2Fn_89__sz_t1_0, show 240 + i - 160 = 80 + i by omega]
  unfold m2v2Fn_89__t1_1; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t0_2]; omega)]
  simp only [m2v2Fn_89__sz_t0_2, show 80 + i - 80 = 0 + i by omega]
  unfold m2v2Fn_89__t0_3; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_c6]; omega)]
  simp only [Nat.zero_add]; rfl

theorem fn89_op_c7 (i : Nat) (hi : i < 40) :
    m2v2FnOps_89[280 + i]'(by rw [m2v2FnOps_89_size]; omega) = m2v2Fn_89__c7[i]'hi := by
  unfold m2v2FnOps_89; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t3_0]; omega)]
  unfold m2v2Fn_89__t3_0; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t2_0]; omega)]
  unfold m2v2Fn_89__t2_0; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t1_0]; omega)]
  simp only [m2v2Fn_89__sz_t1_0, show 280 + i - 160 = 120 + i by omega]
  unfold m2v2Fn_89__t1_1; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t0_2]; omega)]
  simp only [m2v2Fn_89__sz_t0_2, show 120 + i - 80 = 40 + i by omega]
  unfold m2v2Fn_89__t0_3; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_c6]; omega)]
  simp only [m2v2Fn_89__sz_c6, show 40 + i - 40 = i by omega]; rfl

theorem fn89_op_c8 (i : Nat) (hi : i < 40) :
    m2v2FnOps_89[320 + i]'(by rw [m2v2FnOps_89_size]; omega) = m2v2Fn_89__c8[i]'hi := by
  unfold m2v2FnOps_89; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t3_0]; omega)]
  unfold m2v2Fn_89__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t2_0]; omega)]
  simp only [m2v2Fn_89__sz_t2_0, show 320 + i - 320 = 0 + i by omega]
  unfold m2v2Fn_89__t2_1; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t1_2]; omega)]
  unfold m2v2Fn_89__t1_2; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t0_4]; omega)]
  unfold m2v2Fn_89__t0_4; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_c8]; omega)]
  simp only [Nat.zero_add]; rfl

theorem fn89_op_c9 (i : Nat) (hi : i < 40) :
    m2v2FnOps_89[360 + i]'(by rw [m2v2FnOps_89_size]; omega) = m2v2Fn_89__c9[i]'hi := by
  unfold m2v2FnOps_89; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t3_0]; omega)]
  unfold m2v2Fn_89__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t2_0]; omega)]
  simp only [m2v2Fn_89__sz_t2_0, show 360 + i - 320 = 40 + i by omega]
  unfold m2v2Fn_89__t2_1; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t1_2]; omega)]
  unfold m2v2Fn_89__t1_2; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t0_4]; omega)]
  unfold m2v2Fn_89__t0_4; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_c8]; omega)]
  simp only [m2v2Fn_89__sz_c8, show 40 + i - 40 = i by omega]; rfl

theorem fn89_op_c10 (i : Nat) (hi : i < 40) :
    m2v2FnOps_89[400 + i]'(by rw [m2v2FnOps_89_size]; omega) = m2v2Fn_89__c10[i]'hi := by
  unfold m2v2FnOps_89; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t3_0]; omega)]
  unfold m2v2Fn_89__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t2_0]; omega)]
  simp only [m2v2Fn_89__sz_t2_0, show 400 + i - 320 = 80 + i by omega]
  unfold m2v2Fn_89__t2_1; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t1_2]; omega)]
  unfold m2v2Fn_89__t1_2; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t0_4]; omega)]
  simp only [m2v2Fn_89__sz_t0_4, show 80 + i - 80 = 0 + i by omega]
  unfold m2v2Fn_89__t0_5; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_c10]; omega)]
  simp only [Nat.zero_add]; rfl

theorem fn89_op_c11 (i : Nat) (hi : i < 40) :
    m2v2FnOps_89[440 + i]'(by rw [m2v2FnOps_89_size]; omega) = m2v2Fn_89__c11[i]'hi := by
  unfold m2v2FnOps_89; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t3_0]; omega)]
  unfold m2v2Fn_89__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t2_0]; omega)]
  simp only [m2v2Fn_89__sz_t2_0, show 440 + i - 320 = 120 + i by omega]
  unfold m2v2Fn_89__t2_1; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t1_2]; omega)]
  unfold m2v2Fn_89__t1_2; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t0_4]; omega)]
  simp only [m2v2Fn_89__sz_t0_4, show 120 + i - 80 = 40 + i by omega]
  unfold m2v2Fn_89__t0_5; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_c10]; omega)]
  simp only [m2v2Fn_89__sz_c10, show 40 + i - 40 = i by omega]; rfl

theorem fn89_op_c12 (i : Nat) (hi : i < 40) :
    m2v2FnOps_89[480 + i]'(by rw [m2v2FnOps_89_size]; omega) = m2v2Fn_89__c12[i]'hi := by
  unfold m2v2FnOps_89; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t3_0]; omega)]
  unfold m2v2Fn_89__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t2_0]; omega)]
  simp only [m2v2Fn_89__sz_t2_0, show 480 + i - 320 = 160 + i by omega]
  unfold m2v2Fn_89__t2_1; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t1_2]; omega)]
  simp only [m2v2Fn_89__sz_t1_2, show 160 + i - 160 = 0 + i by omega]
  unfold m2v2Fn_89__t1_3; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t0_6]; omega)]
  unfold m2v2Fn_89__t0_6; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_c12]; omega)]
  simp only [Nat.zero_add]; rfl

theorem fn89_op_c13 (i : Nat) (hi : i < 40) :
    m2v2FnOps_89[520 + i]'(by rw [m2v2FnOps_89_size]; omega) = m2v2Fn_89__c13[i]'hi := by
  unfold m2v2FnOps_89; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t3_0]; omega)]
  unfold m2v2Fn_89__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t2_0]; omega)]
  simp only [m2v2Fn_89__sz_t2_0, show 520 + i - 320 = 200 + i by omega]
  unfold m2v2Fn_89__t2_1; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t1_2]; omega)]
  simp only [m2v2Fn_89__sz_t1_2, show 200 + i - 160 = 40 + i by omega]
  unfold m2v2Fn_89__t1_3; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t0_6]; omega)]
  unfold m2v2Fn_89__t0_6; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_c12]; omega)]
  simp only [m2v2Fn_89__sz_c12, show 40 + i - 40 = i by omega]; rfl

theorem fn89_op_c14 (i : Nat) (hi : i < 40) :
    m2v2FnOps_89[560 + i]'(by rw [m2v2FnOps_89_size]; omega) = m2v2Fn_89__c14[i]'hi := by
  unfold m2v2FnOps_89; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t3_0]; omega)]
  unfold m2v2Fn_89__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t2_0]; omega)]
  simp only [m2v2Fn_89__sz_t2_0, show 560 + i - 320 = 240 + i by omega]
  unfold m2v2Fn_89__t2_1; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t1_2]; omega)]
  simp only [m2v2Fn_89__sz_t1_2, show 240 + i - 160 = 80 + i by omega]
  unfold m2v2Fn_89__t1_3; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t0_6]; omega)]
  simp only [m2v2Fn_89__sz_t0_6, show 80 + i - 80 = 0 + i by omega]
  unfold m2v2Fn_89__t0_7; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_c14]; omega)]
  simp only [Nat.zero_add]; rfl

theorem fn89_op_c15 (i : Nat) (hi : i < 40) :
    m2v2FnOps_89[600 + i]'(by rw [m2v2FnOps_89_size]; omega) = m2v2Fn_89__c15[i]'hi := by
  unfold m2v2FnOps_89; rw [Array.getElem_append_left (by rw [m2v2Fn_89__sz_t3_0]; omega)]
  unfold m2v2Fn_89__t3_0; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t2_0]; omega)]
  simp only [m2v2Fn_89__sz_t2_0, show 600 + i - 320 = 280 + i by omega]
  unfold m2v2Fn_89__t2_1; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t1_2]; omega)]
  simp only [m2v2Fn_89__sz_t1_2, show 280 + i - 160 = 120 + i by omega]
  unfold m2v2Fn_89__t1_3; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_t0_6]; omega)]
  simp only [m2v2Fn_89__sz_t0_6, show 120 + i - 80 = 40 + i by omega]
  unfold m2v2Fn_89__t0_7; rw [Array.getElem_append_right (by rw [m2v2Fn_89__sz_c14]; omega)]
  simp only [m2v2Fn_89__sz_c14, show 40 + i - 40 = i by omega]; rfl

theorem ip89 (k : Nat) (hk : k < 678) : k < m2v2FnOps_89.size := by
  rw [m2v2FnOps_89_size]; exact hk

/-! ## Section 2: Independent Mathematical Specification of `ROLE_HEAD` (`fn89`) -/

/-- Exact 32-byte domain-separated SHA-256 initial state (`sha256("whir-m2-b3v2" || ...)`) in `m2v2FnBody_89`. -/
def m2v2InitStBytes : ByteArray := ByteArray.mk #[
  0x1f, 0xaf, 0x10, 0x9a, 0x9e, 0xd8, 0xba, 0x3f, 0xb6, 0xcf, 0xb1, 0x49, 0x65, 0x6a, 0xb3, 0x4b,
  0xb2, 0xae, 0xf4, 0x90, 0x11, 0x36, 0x4f, 0x9d, 0xe7, 0x4f, 0x9b, 0x3f, 0xb6, 0xfb, 0xc6, 0xfa
]

/-- Exact 32-byte committed BLAKE3 Merkle root (`ROOT_BYTES`) embedded in `m2v2FnBody_89`. -/
def m2v2RootBytes : ByteArray := ByteArray.mk #[
  0x35, 0x06, 0x84, 0x24, 0x22, 0xd8, 0xf3, 0x7e, 0xa2, 0x22, 0x99, 0x70, 0xa8, 0x40, 0x51, 0x94,
  0x23, 0x16, 0x82, 0x51, 0x63, 0x66, 0xb5, 0xa7, 0xcd, 0x42, 0xfa, 0x87, 0xa6, 0xff, 0x29, 0xab
]

/-- Pack 32-byte `ctxHash` into 4 canonical 56-bit Goldilocks limbs (`7 B || 0x00` × 4). -/
def m2v2CtxHashToLanes32 (h : ByteArray) : ByteArray :=
  (h.extract 0 7 ++ ByteArray.mk #[0x00]) ++
  ((h.extract 7 14 ++ ByteArray.mk #[0x00]) ++
   ((h.extract 14 21 ++ ByteArray.mk #[0x00]) ++
    (h.extract 21 28 ++ ByteArray.mk #[0x00])))

/-- Initial Fiat-Shamir state `st0` bound to `INIT_ST`, `ROOT_BYTES`, `nfBytes`, and `tx.outputs`. -/
def m2v2RoleHeadInitSt (tx : Tx) (nfBytes : ByteArray) : ByteArray :=
  let ctxLanes := m2v2CtxHashToLanes32 (Sha256.sha256 (serializeOutputsVm tx.outputs))
  Sha256.sha256 ((((m2v2InitStBytes ++ ByteArray.mk #[0x00]) ++ m2v2RootBytes) ++ nfBytes) ++ ctxLanes)

/-- Squeeze a vector of `EF3` challenges from Fiat-Shamir state `st`, accumulating packed 24B encodings. -/
def m2v2SqzEfVec : List Nat → ByteArray → ByteArray → Prop × (ByteArray × ByteArray) × Nat
  | [], st, acc => (True, (st, acc), 0)
  | k :: ks, st, acc =>
    let (st1, r) := sqzEfIter k st
    let acc1 := acc ++ encodeEF3_24 r
    let (okRest, res, cRest) := m2v2SqzEfVec ks st1 acc1
    (SqzAcceptsAt k st ∧ acc1.size ≤ 10000 ∧ okRest, res, (35 + 39 * (k + 1)) + cRest)

/-- Witness bundle for a valid `whir-m2-blake3-v2` `ROLE_HEAD` (`fn89`, IN 0) transcript. -/
structure M2V2RoleHeadWitness where
  rt0 : ByteArray
  g0 : ByteArray
  wsDeg9 : List M2V2ScDeg9Witness
  colBytes : ByteArray
  g0Eval : ByteArray
  wsWhir0 : List M2V2ScDeg2Witness
  rt1 : ByteArray
  oodY : ByteArray
  q0Nonce8 : ByteArray
  wsWhir1 : List M2V2ScDeg2Witness
  wsWhirFin : List M2V2ScDeg2Witness
  q1Nonce8 : ByteArray
  kGamLu : Nat
  kBetLu : Nat
  kAlpAir : Nat
  ksRzc : List Nat
  kBetZc : Nat
  kGamCol : Nat
  kEta : Nat
  kOodZ : Nat
  kGam1 : Nat
  m0 : Nat
  m1 : Nat
  inp1 : TxInput
  inp2 : TxInput
  inp3 : TxInput
  inp4 : TxInput
  inp5 : TxInput
  inp6 : TxInput
  mleHi : EF3

/-- Reconstructed `5,008`-byte `proofHead` stream consumed sequentially by `ROLE_HEAD` (`fn89`). -/
def m2v2RoleHeadPhead (w : M2V2RoleHeadWitness) : ByteArray :=
  w.rt0 ++ w.g0 ++ m2v2ScDeg9Stream w.wsDeg9 ++ w.colBytes ++ w.g0Eval ++
  m2v2ScDeg2Stream 64 w.wsWhir0 ++ w.rt1 ++ w.oodY ++ w.q0Nonce8 ++
  m2v2ScDeg2Stream 64 w.wsWhir1 ++ m2v2ScDeg2Stream 0 w.wsWhirFin ++ w.q1Nonce8

/-- Complete mathematical validity predicate capturing EVERY cryptographic check enforced by `fn89`. -/
def M2V2RoleHeadValid (tx : Tx) (nfBytes proofHead fpHi shared : ByteArray) (w : M2V2RoleHeadWitness) : Prop :=
  -- 1. Container & proof stream sizes
  nfBytes.size = 32 ∧ proofHead.size = 5008 ∧ fpHi.size = 3072 ∧ shared.size = 1151 ∧
  proofHead = m2v2RoleHeadPhead w ∧
  w.rt0.size = 32 ∧ w.g0.size = 24 ∧ w.colBytes.size = 1536 ∧ w.g0Eval.size = 24 ∧
  w.rt1.size = 32 ∧ w.oodY.size = 24 ∧ w.q0Nonce8.size = 8 ∧ w.q1Nonce8.size = 8 ∧
  w.ksRzc.length = 11 ∧ w.wsDeg9.length = 11 ∧
  w.wsWhir0.length = 6 ∧ w.wsWhir1.length = 4 ∧ w.wsWhirFin.length = 8 ∧
  -- 2. Transaction outputs & cross-input commitments (IN 1..IN 6)
  1 ≤ tx.outputs.size ∧ tx.outputs.size < 100000 ∧
  (∀ k : Nat, (hk : k < tx.outputs.size) → OkCtxOutput (tx.outputs[k]'hk)) ∧
  (serializeOutputsVm tx.outputs).size ≤ 10000 ∧
  tx.inputs[1]? = some w.inp1 ∧ 8932 ≤ w.inp1.unlockingBytecode.size ∧ w.inp1.unlockingBytecode.size ≤ 10000 ∧
  w.inp1.unlockingBytecode.extract 8907 8908 = ByteArray.mk #[0x18] ∧
  tx.inputs[2]? = some w.inp2 ∧ 8604 ≤ w.inp2.unlockingBytecode.size ∧ w.inp2.unlockingBytecode.size ≤ 10000 ∧
  w.inp2.unlockingBytecode.extract 5431 5433 = ByteArray.mk #[0x4c, 0x60] ∧
  w.inp2.unlockingBytecode.extract 5529 5532 = ByteArray.mk #[0x4d, 0x00, 0x0c] ∧
  tx.inputs[3]? = some w.inp3 ∧ 1523 ≤ w.inp3.unlockingBytecode.size ∧ w.inp3.unlockingBytecode.size ≤ 10000 ∧
  w.inp3.unlockingBytecode.extract 0 3 = ByteArray.mk #[0x4d, 0xf0, 0x05] ∧
  tx.inputs[4]? = some w.inp4 ∧ 403 ≤ w.inp4.unlockingBytecode.size ∧ w.inp4.unlockingBytecode.size ≤ 10000 ∧
  w.inp4.unlockingBytecode.extract 0 3 = ByteArray.mk #[0x4d, 0x90, 0x01] ∧
  tx.inputs[5]? = some w.inp5 ∧ 25 ≤ w.inp5.unlockingBytecode.size ∧ w.inp5.unlockingBytecode.size ≤ 10000 ∧
  w.inp5.unlockingBytecode.extract 0 1 = ByteArray.mk #[0x18] ∧
  tx.inputs[6]? = some w.inp6 ∧ 250 ≤ w.inp6.unlockingBytecode.size ∧ w.inp6.unlockingBytecode.size ≤ 10000 ∧
  w.inp6.unlockingBytecode.extract 0 2 = ByteArray.mk #[0x4c, 0xf8] ∧
  -- 3. Transcript & GKR handoff bindings
  let st0 := m2v2RoleHeadInitSt tx nfBytes
  let st1 := obsSpec st0 w.rt0
  let (st2, gamLu) := sqzEfIter w.kGamLu st1
  let (st3, betLu) := sqzEfIter w.kBetLu st2
  let handoff := w.inp3.unlockingBytecode.extract 3 1523
  let stAfterGkr := handoff.extract 0 32
  let rLeaf11 := handoff.extract 32 296
  let sLeafHat := handoff.extract 368 392
  let gkrBat := handoff.extract 416 440
  let (st4, alpAir) := sqzEfIter w.kAlpAir stAfterGkr
  let (okRzc, (st5, rZc264), _) := m2v2SqzEfVec w.ksRzc st4 ByteArray.empty
  let (st6, betZc) := sqzEfIter w.kBetZc st5
  let st7 := obsSpec st6 w.g0
  let clZc0 := EF3.add (EF3.mul (decodeEF3_24 sLeafHat) betZc) (decodeEF3_24 w.g0)
  let (okDeg9, (st8, cl9, chals9), _) := m2v2ScDeg9Spec w.wsDeg9 st7 clZc0 ByteArray.empty
  -- 4. Zerocheck terminal equation with IN 2 aux96
  let st9 := obsSpec (obsSpec st8 w.colBytes) w.g0Eval
  let aux96 := w.inp2.unlockingBytecode.extract 5433 5529
  let airV := decodeEF3_24 (aux96.extract 0 24)
  let leafV := decodeEF3_24 (aux96.extract 24 48)
  let lo128 := decodeEF3_24 (aux96.extract 48 72)
  let witPart := decodeEF3_24 (aux96.extract 72 96)
  let eqZc := m2v2EvalEqList (decodeEF3List rZc264 11) (decodeEF3List chals9 11)
  let eqLf := m2v2EvalEqList (decodeEF3List rLeaf11 11) (decodeEF3List chals9 11)
  let zcLhs := EF3.add (EF3.add (EF3.mul eqZc airV) (EF3.mul (EF3.mul eqLf leafV) betZc)) (decodeEF3_24 w.g0Eval)
  -- 5. WHIR Round 0
  let (st10, gamCol) := sqzEfIter w.kGamCol st9
  let (st11, eta) := sqzEfIter w.kEta st10
  let hCol := hornerEF3 gamCol (decodeEF3List w.colBytes 64)
  let clW0 := EF3.add (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (decodeEF3_24 gkrBat) eta) (decodeEF3_24 w.g0Eval)) eta) (decodeEF3_24 w.g0)) eta) hCol
  let (okW0, (st12, cl2_1, chals2_1), _) := m2v2ScDeg2Spec 64 w.wsWhir0 st11 clW0 ByteArray.empty
  -- 6. Round 0 -> Round 1: rt1, oodZ, oodY, 28-bit PoW, Tree-0 queries, gamma1
  let st13 := obsSpec st12 w.rt1
  let (st14, oodZ) := sqzEfIter w.kOodZ st13
  let st15 := obsSpec st14 w.oodY
  let st16 := chkPowNext st15 w.q0Nonce8
  let q0Blob := shared.extract 985 (985 + 4 * w.m0)
  let pos0Blob := shared.extract 1061 1080
  let st17 := sqzQBlockHash st16 ((19 + 7) / 8 - 1)
  let (st18, gam1) := sqzEfIter w.kGam1 st17
  let outT0A := w.inp4.unlockingBytecode.extract 3 403
  let sumSA := decodeEF3_24 (outT0A.extract 0 24)
  let sumWA := decodeEF3_24 (outT0A.extract 24 48)
  let sumSB := decodeEF3_24 (w.inp5.unlockingBytecode.extract 1 25)
  let clW1 := EF3.add (EF3.add (EF3.add cl2_1 (EF3.mul (decodeEF3_24 w.oodY) gam1)) sumSA) sumSB
  let (okW1, (st19, cl2_2, chals2_2), _) := m2v2ScDeg2Spec 64 w.wsWhir1 st18 clW1 ByteArray.empty
  -- 7. WHIR Final sumcheck, 27-bit PoW, Tree-1 queries, terminal equation
  let fpLo := w.inp2.unlockingBytecode.extract 5532 8604
  let st20 := obsSpec st19 (fpLo ++ fpHi)
  let (okWFin, (st21, cl2_3, chals2_3), _) := m2v2ScDeg2Spec 0 w.wsWhirFin st20 cl2_2 ByteArray.empty
  let st22 := chkPowNext st21 w.q1Nonce8
  let q1Blob := shared.extract 1081 (1081 + 4 * w.m1)
  let pos1Blob := shared.extract 1137 1151
  let aux24Mask := decodeEF3_24 (w.inp1.unlockingBytecode.extract 8908 8932)
  let sumWB := decodeEF3_24 (w.inp6.unlockingBytecode.extract 2 26)
  let eqPow := m2v2EqPowSpec oodZ (m2v2DecodeEF3Slice (shared.extract 288 576) 0 12)
  let wTotal := EF3.add (EF3.add (EF3.add (EF3.add witPart aux24Mask) (EF3.mul eqPow gam1)) sumWA) sumWB
  let alpFin7 := decodeEF3_24 (shared.extract 552 576)
  let fFin := EF3.add (EF3.mul w.mleHi alpFin7) lo128
  -- All cryptographic checks & shared bindings
  w.rt0 = shared.extract 0 32 ∧
  SqzAcceptsAt w.kGamLu st1 ∧ encodeEF3_24 gamLu = shared.extract 96 120 ∧
  SqzAcceptsAt w.kBetLu st2 ∧ encodeEF3_24 betLu = shared.extract 120 144 ∧
  st3 = shared.extract 64 96 ∧
  SqzAcceptsAt w.kAlpAir stAfterGkr ∧ encodeEF3_24 alpAir = shared.extract 840 864 ∧
  okRzc ∧
  SqzAcceptsAt w.kBetZc st5 ∧ encodeEF3_24 betZc = shared.extract 864 888 ∧
  (decodeEF3_24 sLeafHat).canonical ∧ (decodeEF3_24 w.g0).canonical ∧
  okDeg9 ∧ chals9 = shared.extract 576 840 ∧
  (∀ i < 11, (decodeEF3_24 (rLeaf11.extract (24 * i) (24 * (i + 1)))).canonical) ∧
  (∀ i < 11, (decodeEF3_24 (chals9.extract (24 * i) (24 * (i + 1)))).canonical) ∧
  airV.canonical ∧ leafV.canonical ∧ (decodeEF3_24 w.g0Eval).canonical ∧
  zcLhs = cl9 ∧
  SqzAcceptsAt w.kGamCol st9 ∧ encodeEF3_24 gamCol = shared.extract 888 912 ∧
  SqzAcceptsAt w.kEta st10 ∧ encodeEF3_24 eta = shared.extract 912 936 ∧
  (∀ i < 64, (decodeEF3_24 (w.colBytes.extract (24 * i) (24 * (i + 1)))).canonical) ∧
  (decodeEF3_24 gkrBat).canonical ∧
  okW0 ∧ chals2_1 = shared.extract 144 288 ∧
  w.rt1 = shared.extract 32 64 ∧
  SqzAcceptsAt w.kOodZ st13 ∧ encodeEF3_24 oodZ = shared.extract 936 960 ∧
  chkPowValid st15 w.q0Nonce8 16 ∧
  1 ≤ w.m0 ∧ w.m0 ≤ 19 ∧
  decodeNatLE (shared.extract 984 985).data.toList = w.m0 ∧
  shared.extract (985 + 4 * w.m0) 1061 = m2v2ZeroBytes (76 - 4 * w.m0) ∧
  sqzQVerifySpec st16 19 8388608 q0Blob pos0Blob ∧
  SqzAcceptsAt w.kGam1 st17 ∧ encodeEF3_24 gam1 = shared.extract 960 984 ∧
  (decodeEF3_24 w.oodY).canonical ∧ sumSA.canonical ∧ sumSB.canonical ∧
  okW1 ∧ chals2_2 = shared.extract 288 384 ∧
  okWFin ∧ chals2_3 = shared.extract 384 576 ∧
  chkPowValid st21 w.q1Nonce8 32 ∧
  1 ≤ w.m1 ∧ w.m1 ≤ 14 ∧
  decodeNatLE (shared.extract 1080 1081).data.toList = w.m1 ∧
  shared.extract (1081 + 4 * w.m1) 1137 = m2v2ZeroBytes (56 - 4 * w.m1) ∧
  sqzQVerifySpec st22 14 8388608 q1Blob pos1Blob ∧
  witPart.canonical ∧ aux24Mask.canonical ∧
  (∀ i < 12, (decodeEF3_24 ((shared.extract 288 576).extract (24 * i) (24 * (i + 1)))).canonical) ∧
  sumWA.canonical ∧ sumWB.canonical ∧ lo128.canonical ∧
  (∀ i < 128, (decodeEF3_24 (fpHi.extract (24 * i) (24 * (i + 1)))).canonical) ∧
  evalMleEF3 (decodeEF3List (shared.extract 384 552) 7) (decodeEF3List fpHi 128) = [w.mleHi] ∧
  w.mleHi.canonical ∧
  EF3.mul wTotal fFin = cl2_3

/-! ## Section 3: Helper Lemmas & `OkCtxOutput → m2v2CtxOutputsHash` Bridge -/

theorem rh89_ba_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  change (a ++ b).data.size = a.data.size + b.data.size
  rw [ba_data_append, Array.size_append]

theorem rh89_ba_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ba_ext; simp only [ba_data_append, Array.append_assoc]

theorem rh89_ba_extract_left (a b : ByteArray) : (a ++ b).extract 0 a.size = a := by
  apply ba_ext; rw [ba_data_extract _ 0 a.size (Nat.zero_le _)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append,
             List.drop_zero, Nat.sub_zero]
  have hlen : a.size = a.data.toList.length := rfl; rw [hlen, List.take_left]

theorem rh89_ba_extract_right (a b : ByteArray) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  have hle : a.size ≤ (a ++ b).size := by
    change a.data.size ≤ (a ++ b).data.size; rw [ba_data_append, Array.size_append]; omega
  apply ba_ext; rw [ba_data_extract _ a.size (a ++ b).size hle]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append]
  have hlen : a.size = a.data.toList.length := rfl; rw [hlen, List.drop_left]
  apply List.take_of_length_le
  have htot : (a ++ b).size = a.data.toList.length + b.data.toList.length := by
    change (a ++ b).data.size = _; rw [ba_data_append, Array.size_append]; rfl
  omega

theorem rh89_sqzEfIter_st_size : ∀ (k : Nat) (st : ByteArray), (sqzEfIter k st).1.size = 32
  | 0, _ => by unfold sqzEfIter sqzEfStep; exact sha256_size _
  | k + 1, st => by unfold sqzEfIter; exact rh89_sqzEfIter_st_size k (sqzEfStep st).1

theorem rh89_sqzEfIter_canon : ∀ (k : Nat) (st : ByteArray), SqzAcceptsAt k st → (sqzEfIter k st).2.canonical
  | 0, st, h => by exact h
  | k + 1, st, h => rh89_sqzEfIter_canon k (sqzEfStep st).1 h.2

theorem rh89_encodeEF3_24_size (a : EF3) : (encodeEF3_24 a).size = 24 := by
  unfold encodeEF3_24 encodeFp8
  have h8 : ∀ x : Int, (ByteArray.mk (encodeNatFixed 8 x.toNat).toArray).size = 8 := fun x => by
    change (encodeNatFixed 8 x.toNat).toArray.size = 8
    simp [encodeNatFixed]
  rw [rh89_ba_size_append, rh89_ba_size_append, h8, h8, h8]

theorem rh89_padScriptNum_some_of_isSome (bs : ByteArray) (len : Nat)
    (h : (padScriptNum bs len).isSome = true) :
    padScriptNum bs len = some (match padScriptNum bs len with | some b => b | none => ByteArray.empty) := by
  cases hp : padScriptNum bs len with
  | none => rw [hp] at h; exact Bool.noConfusion h
  | some b => rfl

theorem rh89_padScriptNum_nat_u32 (n : Nat) (h : n < 100000) :
    (padScriptNum (encodeScriptNum (Int.ofNat n)) 4).isSome = true := by
  have hlen : (encodeScriptNum (Int.ofNat n)).data.toList.length ≤ 4 := by
    have hnat : (encodeNatLE n).length ≤ 3 := encodeNatLE_length_le 3 n (by omega)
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

theorem m2v2CtxOutputSer_of_ok (o : TxOutput) (hok : OkCtxOutput o) :
    m2v2CtxOutputSer o = some (serializeOutputVm o) := by
  rcases hok with ⟨_, hpVal, _, hpCat, _, hpCom, _, hpAmt, _, hpLb⟩
  have hAmtDec : decodeScriptNum (encodeTokenAmount o.token) = outputTokenAmount o := by
    cases ht : o.token with
    | none => simp only [encodeTokenAmount, outputTokenAmount, ht]; rfl
    | some t => simp only [encodeTokenAmount, outputTokenAmount, ht]; exact decode_encode_id t.amount
  unfold m2v2CtxOutputSer serializeOutputVm uLeBytes
  dsimp only
  rw [hAmtDec,
      rh89_padScriptNum_some_of_isSome _ 8 hpVal,
      rh89_padScriptNum_some_of_isSome _ 1 hpCat,
      rh89_padScriptNum_some_of_isSome _ 2 hpCom,
      rh89_padScriptNum_some_of_isSome _ 8 hpAmt,
      rh89_padScriptNum_some_of_isSome _ 4 hpLb]
  simp only [Bind.bind, Option.bind, Pure.pure, Int.ofNat_eq_natCast, rh89_ba_append_assoc]
  rfl

theorem m2v2CtxOutputsHash_of_ok (tx : Tx) (hltN : tx.outputs.size < 100000)
    (hokAll : ∀ k : Nat, (hk : k < tx.outputs.size) → OkCtxOutput (tx.outputs[k]'hk)) :
    m2v2CtxOutputsHash tx = some (Sha256.sha256 (serializeOutputsVm tx.outputs)) := by
  unfold m2v2CtxOutputsHash
  have hpadN : padScriptNum (encodeScriptNum (Int.ofNat tx.outputs.size)) 4 =
      some (uLeBytes (Int.ofNat tx.outputs.size) 4) :=
    rh89_padScriptNum_some_of_isSome _ 4 (rh89_padScriptNum_nat_u32 tx.outputs.size hltN)
  have hFold : ∀ m : Nat, m ≤ tx.outputs.size →
      (tx.outputs.toList.take m).foldlM (fun acc out => do
        let s ← m2v2CtxOutputSer out
        pure (acc ++ s)) (uLeBytes (Int.ofNat tx.outputs.size) 4) =
      some (serializeOutputsVmPrefix tx.outputs m) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [List.take_zero, List.foldlM_nil, Pure.pure, serializeOutputsVmPrefix]
      rfl
    | succ k ih =>
      intro hle
      have hk : k < tx.outputs.size := by omega
      have hlen : k < tx.outputs.toList.length := by simpa using hk
      have htake : tx.outputs.toList.take (k + 1) =
          tx.outputs.toList.take k ++ [tx.outputs[k]'hk] := by
        rw [List.take_succ_eq_append_getElem hlen]; rfl
      rw [htake, List.foldlM_append, ih (by omega)]
      simp only [Bind.bind, Option.bind, List.foldlM_cons, List.foldlM_nil, Pure.pure]
      rw [m2v2CtxOutputSer_of_ok (tx.outputs[k]'hk) (hokAll k hk)]
      simp only [Option.bind]
      show some (serializeOutputsVmPrefix tx.outputs k ++ serializeOutputVm (tx.outputs[k]'hk)) =
           some (match tx.outputs[k]? with
                 | some o => serializeOutputsVmPrefix tx.outputs k ++ serializeOutputVm o
                 | none => serializeOutputsVmPrefix tx.outputs k)
      rw [Array.getElem?_eq_getElem hk]
  have hAll := hFold tx.outputs.size (Nat.le_refl _)
  rw [show tx.outputs.toList.take tx.outputs.size = tx.outputs.toList by
      rw [List.take_of_length_le]; simp] at hAll
  rw [hpadN]
  change (Option.bind (some (uLeBytes (Int.ofNat tx.outputs.size) 4)) (fun hdr =>
    Option.bind (tx.outputs.toList.foldlM (fun acc out => do let s ← m2v2CtxOutputSer out; pure (acc ++ s)) hdr)
      (fun body => some (Sha256.sha256 body)))) = some (Sha256.sha256 (serializeOutputsVm tx.outputs))
  simp only [Option.bind]
  rw [hAll]
  rfl

theorem rh89_rt_begin {ops ip cs sk alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opBegin)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := sk, altStack := alt,
                        controlStack := .loop ip false :: ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := sk, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd :=
  runsTo_trans (runsTo_begin _ rfl hact hip hop) hnext

theorem rh89_rt_until_exit {ops ip loopIp cs top rest alt ctrl fn tx idx cfg}
    (hact : executionIsActive (.loop loopIp false :: ctrl) = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opUntil)
    (htr : toBool top = true) :
    RunsTo 1
      { ops, ip, codeSep := cs, stack := top :: rest, altStack := alt,
        controlStack := .loop loopIp false :: ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := ip + 1, codeSep := cs, stack := rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  apply runsTo_step_eq _ _ .opUntil rfl hip hop
  simp [stepOne, hact, htr]

theorem rh89_rt_until_cont {ops ip loopIp cs top rest alt ctrl fn tx idx cfg}
    (hact : executionIsActive (.loop loopIp false :: ctrl) = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opUntil)
    (hfa : toBool top = false) :
    RunsTo 1
      { ops, ip, codeSep := cs, stack := top :: rest, altStack := alt,
        controlStack := .loop loopIp false :: ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := loopIp + 1, codeSep := cs, stack := rest, altStack := alt,
        controlStack := .loop loopIp false :: ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  apply runsTo_step_eq _ _ .opUntil rfl hip hop
  simp [stepOne, hact, hfa]

theorem rh89_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_32 : ByteArray.mk #[0x20] = encodeScriptNum (Int.ofNat 32) :=
  (encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_64 : ByteArray.mk #[0x40] = encodeScriptNum (Int.ofNat 64) :=
  (encodeScriptNum_of_pos_bytes 64 [0x40] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_72 : ByteArray.mk #[0x48] = encodeScriptNum (Int.ofNat 72) :=
  (encodeScriptNum_of_pos_bytes 72 [0x48] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_96 : ByteArray.mk #[0x60] = encodeScriptNum (Int.ofNat 96) :=
  (encodeScriptNum_of_pos_bytes 96 [0x60] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_120 : ByteArray.mk #[0x78] = encodeScriptNum (Int.ofNat 120) :=
  (encodeScriptNum_of_pos_bytes 120 [0x78] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_144 : ByteArray.mk #[0x90, 0x00] = encodeScriptNum (Int.ofNat 144) :=
  (encodeScriptNum_of_pos_bytes 144 [0x90] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_168 : ByteArray.mk #[0xa8, 0x00] = encodeScriptNum (Int.ofNat 168) :=
  (encodeScriptNum_of_pos_bytes 168 [0xa8] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_192 : ByteArray.mk #[0xc0, 0x00] = encodeScriptNum (Int.ofNat 192) :=
  (encodeScriptNum_of_pos_bytes 192 [0xc0] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_264 : ByteArray.mk #[0x08, 0x01] = encodeScriptNum (Int.ofNat 264) :=
  (encodeScriptNum_of_pos_bytes 264 [0x08, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_288 : ByteArray.mk #[0x20, 0x01] = encodeScriptNum (Int.ofNat 288) :=
  (encodeScriptNum_of_pos_bytes 288 [0x20, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_384 : ByteArray.mk #[0x80, 0x01] = encodeScriptNum (Int.ofNat 384) :=
  (encodeScriptNum_of_pos_bytes 384 [0x80, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_552 : ByteArray.mk #[0x28, 0x02] = encodeScriptNum (Int.ofNat 552) :=
  (encodeScriptNum_of_pos_bytes 552 [0x28, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_840 : ByteArray.mk #[0x48, 0x03] = encodeScriptNum (Int.ofNat 840) :=
  (encodeScriptNum_of_pos_bytes 840 [0x48, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_864 : ByteArray.mk #[0x60, 0x03] = encodeScriptNum (Int.ofNat 864) :=
  (encodeScriptNum_of_pos_bytes 864 [0x60, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_888 : ByteArray.mk #[0x78, 0x03] = encodeScriptNum (Int.ofNat 888) :=
  (encodeScriptNum_of_pos_bytes 888 [0x78, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_912 : ByteArray.mk #[0x90, 0x03] = encodeScriptNum (Int.ofNat 912) :=
  (encodeScriptNum_of_pos_bytes 912 [0x90, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_936 : ByteArray.mk #[0xa8, 0x03] = encodeScriptNum (Int.ofNat 936) :=
  (encodeScriptNum_of_pos_bytes 936 [0xa8, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_960 : ByteArray.mk #[0xc0, 0x03] = encodeScriptNum (Int.ofNat 960) :=
  (encodeScriptNum_of_pos_bytes 960 [0xc0, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_1151 : ByteArray.mk #[0x7f, 0x04] = encodeScriptNum (Int.ofNat 1151) :=
  (encodeScriptNum_of_pos_bytes 1151 [0x7f, 0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_1536 : ByteArray.mk #[0x00, 0x06] = encodeScriptNum (Int.ofNat 1536) :=
  (encodeScriptNum_of_pos_bytes 1536 [0x00, 0x06] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_3072 : ByteArray.mk #[0x00, 0x0c] = encodeScriptNum (Int.ofNat 3072) :=
  (encodeScriptNum_of_pos_bytes 3072 [0x00, 0x0c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_5008 : ByteArray.mk #[0x90, 0x13] = encodeScriptNum (Int.ofNat 5008) :=
  (encodeScriptNum_of_pos_bytes 5008 [0x90, 0x13] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_5529 : ByteArray.mk #[0x99, 0x15] = encodeScriptNum (Int.ofNat 5529) :=
  (encodeScriptNum_of_pos_bytes 5529 [0x99, 0x15] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_8907 : ByteArray.mk #[0xcb, 0x22] = encodeScriptNum (Int.ofNat 8907) :=
  (encodeScriptNum_of_pos_bytes 8907 [0xcb, 0x22] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_19 : ByteArray.mk #[0x13] = encodeScriptNum (Int.ofNat 19) :=
  (encodeScriptNum_of_pos_bytes 19 [0x13] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_17 : ByteArray.mk #[0x11] = encodeScriptNum (Int.ofNat 17) :=
  (encodeScriptNum_of_pos_bytes 17 [0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem rh89_enc_8388608 : ByteArray.mk #[0x00, 0x00, 0x80, 0x00] = encodeScriptNum (Int.ofNat 8388608) :=
  (encodeScriptNum_of_pos_bytes 8388608 [0x00, 0x00, 0x80] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

/-! ## Section 4: Phases 0–5 (`ip = 0..242`) -/

theorem fn89_phase0 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (shared fpHi phead nf : ByteArray) (alt : List ByteArray)
    (hNfSz : nf.size = 32) (hPheadSz : phead.size = 5008)
    (hFpHiSz : fpHi.size = 3072) (hSharedSz : shared.size = 1151)
    (hltN : tx.outputs.size < 100000) :
    let n := tx.outputs.size
    let pref := (((m2v2InitStBytes ++ ByteArray.mk #[0x00]) ++ m2v2RootBytes) ++ nf)
    RunsTo 40
      { ops := m2v2FnOps_89, ip := 0, codeSep := cs,
        stack := [shared, fpHi, phead, nf], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 40, codeSep := cs,
        stack := [encodeScriptNum (Int.ofNat 0), encodeScriptNum (Int.ofNat n),
                  uLeBytes (Int.ofNat n) 4, pref, shared, fpHi, phead],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx,
        cfg := cfg, error := none } := by
  intro n pref
  have hpadN : padScriptNum (encodeScriptNum (Int.ofNat n)) 4 = some (uLeBytes (Int.ofNat n) 4) :=
    rh89_padScriptNum_some_of_isSome _ 4 (rh89_padScriptNum_nat_u32 n hltN)
  have hf1 := fitsNum_small 1 (by decide)
  have hf2 := fitsNum_small 2 (by decide)
  have hf3 := fitsNum_small 3 (by decide)
  have hf4 := fitsNum_small 4 (by decide)
  have hfn := fitsNum_small n (by omega)
  have hInitSz : m2v2InitStBytes.size = 32 := rfl
  have hRootSz : m2v2RootBytes.size = 32 := rfl
  have hZSz : (ByteArray.mk #[0x00]).size = 1 := rfl
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))))))))))))))))))))))))))))))))) (by decide)
  -- 0..2: DEPTH 4 NUMEQUALVERIFY
  apply rt_depth hact (ip89 0 (by decide)) (by rw [fn89_op_c0 0 (by decide)]; rfl)
  apply rt_smallInt 4 hact (ip89 1 (by decide)) (by rw [fn89_op_c0 1 (by decide)]; rfl)
  apply rt_numEqVerify hcfg hact (ip89 2 (by decide)) (by rw [fn89_op_c0 2 (by decide)]; rfl) hf4 hf4 rfl
  -- 3..8: 3 PICK SIZE NIP 32 NUMEQUALVERIFY
  apply rt_smallInt 3 hact (ip89 3 (by decide)) (by rw [fn89_op_c0 3 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 4 (by decide)) (by rw [fn89_op_c0 4 (by decide)]; rfl) hf3 rfl
  apply rt_size hact (ip89 5 (by decide)) (by rw [fn89_op_c0 5 (by decide)]; rfl)
  rw [show nf.data.size = 32 from hNfSz]
  apply rt_nip hact (ip89 6 (by decide)) (by rw [fn89_op_c0 6 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip89 7 (by decide)) (by rw [fn89_op_c0 7 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_32]
  apply rt_numEqVerify hcfg hact (ip89 8 (by decide)) (by rw [fn89_op_c0 8 (by decide)]; rfl) (fitsNum_small 32 (by decide)) (fitsNum_small 32 (by decide)) rfl
  -- 9..14: 2 PICK SIZE NIP 5008 NUMEQUALVERIFY
  apply rt_smallInt 2 hact (ip89 9 (by decide)) (by rw [fn89_op_c0 9 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 10 (by decide)) (by rw [fn89_op_c0 10 (by decide)]; rfl) hf2 rfl
  apply rt_size hact (ip89 11 (by decide)) (by rw [fn89_op_c0 11 (by decide)]; rfl)
  rw [show phead.data.size = 5008 from hPheadSz]
  apply rt_nip hact (ip89 12 (by decide)) (by rw [fn89_op_c0 12 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip89 13 (by decide)) (by rw [fn89_op_c0 13 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_5008]
  apply rt_numEqVerify hcfg hact (ip89 14 (by decide)) (by rw [fn89_op_c0 14 (by decide)]; rfl) (fitsNum_small 5008 (by decide)) (fitsNum_small 5008 (by decide)) rfl
  -- 15..20: 1 PICK SIZE NIP 3072 NUMEQUALVERIFY
  apply rt_smallInt 1 hact (ip89 15 (by decide)) (by rw [fn89_op_c0 15 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 16 (by decide)) (by rw [fn89_op_c0 16 (by decide)]; rfl) hf1 rfl
  apply rt_size hact (ip89 17 (by decide)) (by rw [fn89_op_c0 17 (by decide)]; rfl)
  rw [show fpHi.data.size = 3072 from hFpHiSz]
  apply rt_nip hact (ip89 18 (by decide)) (by rw [fn89_op_c0 18 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip89 19 (by decide)) (by rw [fn89_op_c0 19 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_3072]
  apply rt_numEqVerify hcfg hact (ip89 20 (by decide)) (by rw [fn89_op_c0 20 (by decide)]; rfl) (fitsNum_small 3072 (by decide)) (fitsNum_small 3072 (by decide)) rfl
  -- 21..25: DUP SIZE NIP 1151 NUMEQUALVERIFY
  apply rt_dup hact (ip89 21 (by decide)) (by rw [fn89_op_c0 21 (by decide)]; rfl)
  apply rt_size hact (ip89 22 (by decide)) (by rw [fn89_op_c0 22 (by decide)]; rfl)
  rw [show shared.data.size = 1151 from hSharedSz]
  apply rt_nip hact (ip89 23 (by decide)) (by rw [fn89_op_c0 23 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip89 24 (by decide)) (by rw [fn89_op_c0 24 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_1151]
  apply rt_numEqVerify hcfg hact (ip89 25 (by decide)) (by rw [fn89_op_c0 25 (by decide)]; rfl) (fitsNum_small 1151 (by decide)) (fitsNum_small 1151 (by decide)) rfl
  -- 26..33: INIT_ST 00 CAT ROOT CAT 4 ROLL CAT
  apply rt_push (.direct 32) m2v2InitStBytes hcfg hact (ip89 26 (by decide)) (by rw [fn89_op_c0 26 (by decide)]; rfl) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip89 27 (by decide)) (by rw [fn89_op_c0 27 (by decide)]; rfl) (by decide) (by decide)
  apply rt_cat hcfg hact (ip89 28 (by decide)) (by rw [fn89_op_c0 28 (by decide)]; rfl)
    (by change (m2v2InitStBytes ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [rh89_ba_size_append, hInitSz, hZSz]; decide)
  apply rt_push (.direct 32) m2v2RootBytes hcfg hact (ip89 29 (by decide)) (by rw [fn89_op_c0 29 (by decide)]; rfl) (by decide) (by decide)
  apply rt_cat hcfg hact (ip89 30 (by decide)) (by rw [fn89_op_c0 30 (by decide)]; rfl)
    (by change ((m2v2InitStBytes ++ ByteArray.mk #[0x00]) ++ m2v2RootBytes).size ≤ 10000; simp only [rh89_ba_size_append, hInitSz, hRootSz, hZSz]; decide)
  apply rt_smallInt 4 hact (ip89 31 (by decide)) (by rw [fn89_op_c0 31 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 32 (by decide)) (by rw [fn89_op_c0 32 (by decide)]; rfl) hf4 rfl
  apply rt_cat hcfg hact (ip89 33 (by decide)) (by rw [fn89_op_c0 33 (by decide)]; rfl)
    (by change pref.size ≤ 10000; dsimp only [pref]; simp only [rh89_ba_size_append, hInitSz, hRootSz, hNfSz, hZSz]; decide)
  -- 34..39: TXOUTPUTCOUNT DUP 4 NUM2BIN SWAP 0
  refine runsTo_trans (step1_txOutputCount _ rfl hact (ip89 34 (by decide)) (by rw [fn89_op_c0 34 (by decide)]; rfl)) ?_
  apply rt_dup hact (ip89 35 (by decide)) (by rw [fn89_op_c0 35 (by decide)]; rfl)
  apply rt_smallInt 4 hact (ip89 36 (by decide)) (by rw [fn89_op_c0 36 (by decide)]; rfl)
  apply rt_num2bin hcfg hact (ip89 37 (by decide)) (by rw [fn89_op_c0 37 (by decide)]; rfl) hf4 (by decide) hfn hpadN
  apply rt_swap hact (ip89 38 (by decide)) (by rw [fn89_op_c0 38 (by decide)]; rfl)
  apply rt_push .op0 ByteArray.empty hcfg hact (ip89 39 (by decide)) (by rw [fn89_op_c0 39 (by decide)]; rfl) (by decide) (by decide)
  exact runsTo_refl _

private theorem fn89_ctx_body (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (k : Nat) (hk : k < tx.outputs.size) (hltN : tx.outputs.size < 100000)
    (hok : OkCtxOutput (tx.outputs[k]'hk))
    (acc : ByteArray) (haccSz : (acc ++ serializeOutputVm (tx.outputs[k]'hk)).size ≤ 10000)
    (rest alt : List ByteArray) :
    let n := tx.outputs.size
    let acc' := acc ++ serializeOutputVm (tx.outputs[k]'hk)
    RunsTo 43
      { ops := m2v2FnOps_89, ip := 41, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat n) :: acc :: rest,
        altStack := alt, controlStack := .loop 40 false :: ctrl, fnTable := fn,
        tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (if k + 1 = n then
        { ops := m2v2FnOps_89, ip := 84, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) :: acc' :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none }
       else
        { ops := m2v2FnOps_89, ip := 41, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) :: acc' :: rest,
          altStack := alt, controlStack := .loop 40 false :: ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none }) := by
  intro n acc'
  have hactL : executionIsActive (.loop 40 false :: ctrl) = true := by simp [executionIsActive, hact]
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
  have hpadVal : padScriptNum (encodeScriptNum o.valueSatoshis) 8 = some v8 := rh89_padScriptNum_some_of_isSome _ 8 hpVal
  have hpadCat : padScriptNum (encodeScriptNum (Int.ofNat cat.size)) 1 = some c1 := rh89_padScriptNum_some_of_isSome _ 1 hpCat
  have hpadCom : padScriptNum (encodeScriptNum (Int.ofNat com.size)) 2 = some m2 := rh89_padScriptNum_some_of_isSome _ 2 hpCom
  have hpadAmt : padScriptNum (encodeScriptNum (outputTokenAmount o)) 8 = some a8 := rh89_padScriptNum_some_of_isSome _ 8 hpAmt
  have hpadLb  : padScriptNum (encodeScriptNum (Int.ofNat lb.size)) 4 = some l4 := rh89_padScriptNum_some_of_isSome _ 4 hpLb
  have hserDef : serializeOutputVm o = ((((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) ++ a8) ++ (l4 ++ lb)) := by
    unfold serializeOutputVm; dsimp only [v8, c1, m2, a8, l4, cat, com, lb]
    simp only [rh89_ba_append_assoc, Int.ofNat_eq_natCast]
  have hserSz : ((((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) ++ a8) ++ (l4 ++ lb)).size ≤ 10000 := by
    rw [← hserDef]
    have hle : (serializeOutputVm o).size ≤ (acc ++ serializeOutputVm o).size := by rw [rh89_ba_size_append]; omega
    have hacc' : (acc ++ serializeOutputVm o).size ≤ 10000 := haccSz
    omega
  have hserSum : v8.size + c1.size + cat.size + m2.size + com.size + a8.size + l4.size + lb.size ≤ 10000 := by
    simp only [rh89_ba_size_append] at hserSz; omega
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
    ops := m2v2FnOps_89, ip := 41, codeSep := cs, stack := tail, altStack := alt,
    controlStack := .loop 40 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hBody : RunsTo 42 s0
      { s0 with stack := encodeBool (decide (Int.ofNat n = Int.ofNat (k + 1))) ::
                         encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) :: acc' :: rest, ip := 83 } := by
    dsimp only [s0]
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_dup hactL (ip89 41 (by decide)) (by rw [fn89_op_c1 1 (by decide)]; rfl)
    refine runsTo_trans (step1_outputValue _ k o tail rfl hcfg hactL (ip89 42 (by decide)) (by rw [fn89_op_c1 2 (by decide)]; rfl) hfk rfl hget) ?_
    apply rt_smallInt 8 hactL (ip89 43 (by decide)) (by rw [fn89_op_c1 3 (by decide)]; rfl)
    apply rt_num2bin hcfg hactL (ip89 44 (by decide)) (by rw [fn89_op_c1 4 (by decide)]; rfl) hf8 (by decide) hfVal hpadVal
    apply rt_over hactL (ip89 45 (by decide)) (by rw [fn89_op_c1 5 (by decide)]; rfl)
    refine runsTo_trans (step1_outputTokenCategory _ k o (v8 :: tail) rfl hcfg hactL (ip89 46 (by decide)) (by rw [fn89_op_c1 6 (by decide)]; rfl) hfk rfl hget) ?_
    apply rt_size hactL (ip89 47 (by decide)) (by rw [fn89_op_c1 7 (by decide)]; rfl)
    apply rt_smallInt 1 hactL (ip89 48 (by decide)) (by rw [fn89_op_c1 8 (by decide)]; rfl)
    apply rt_num2bin hcfg hactL (ip89 49 (by decide)) (by rw [fn89_op_c1 9 (by decide)]; rfl) hf1 (by decide) (fitsNum_small cat.data.size (by omega)) hpadCat
    apply rt_swap hactL (ip89 50 (by decide)) (by rw [fn89_op_c1 10 (by decide)]; rfl)
    apply rt_cat hcfg hactL (ip89 51 (by decide)) (by rw [fn89_op_c1 11 (by decide)]; rfl) (by change (c1 ++ cat).size ≤ 10000; rw [rh89_ba_size_append]; omega)
    apply rt_cat hcfg hactL (ip89 52 (by decide)) (by rw [fn89_op_c1 12 (by decide)]; rfl) (by change (v8 ++ (c1 ++ cat)).size ≤ 10000; simp only [rh89_ba_size_append]; omega)
    apply rt_over hactL (ip89 53 (by decide)) (by rw [fn89_op_c1 13 (by decide)]; rfl)
    refine runsTo_trans (step1_outputTokenCommitment _ k o ((v8 ++ (c1 ++ cat)) :: tail) rfl hcfg hactL (ip89 54 (by decide)) (by rw [fn89_op_c1 14 (by decide)]; rfl) hfk rfl hget (by change com.size ≤ 10000; omega)) ?_
    apply rt_size hactL (ip89 55 (by decide)) (by rw [fn89_op_c1 15 (by decide)]; rfl)
    apply rt_smallInt 2 hactL (ip89 56 (by decide)) (by rw [fn89_op_c1 16 (by decide)]; rfl)
    apply rt_num2bin hcfg hactL (ip89 57 (by decide)) (by rw [fn89_op_c1 17 (by decide)]; rfl) hf2 (by decide) (fitsNum_small com.data.size (by omega)) hpadCom
    apply rt_swap hactL (ip89 58 (by decide)) (by rw [fn89_op_c1 18 (by decide)]; rfl)
    apply rt_cat hcfg hactL (ip89 59 (by decide)) (by rw [fn89_op_c1 19 (by decide)]; rfl) (by change (m2 ++ com).size ≤ 10000; rw [rh89_ba_size_append]; omega)
    apply rt_cat hcfg hactL (ip89 60 (by decide)) (by rw [fn89_op_c1 20 (by decide)]; rfl) (by change ((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)).size ≤ 10000; simp only [rh89_ba_size_append]; omega)
    apply rt_over hactL (ip89 61 (by decide)) (by rw [fn89_op_c1 21 (by decide)]; rfl)
    refine runsTo_trans (step1_outputTokenAmount _ k o (((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) :: tail) rfl hcfg hactL (ip89 62 (by decide)) (by rw [fn89_op_c1 22 (by decide)]; rfl) hfk rfl hget) ?_
    rw [hAmtEnc]
    apply rt_smallInt 8 hactL (ip89 63 (by decide)) (by rw [fn89_op_c1 23 (by decide)]; rfl)
    apply rt_num2bin hcfg hactL (ip89 64 (by decide)) (by rw [fn89_op_c1 24 (by decide)]; rfl) hf8 (by decide) hfAmt hpadAmt
    apply rt_cat hcfg hactL (ip89 65 (by decide)) (by rw [fn89_op_c1 25 (by decide)]; rfl) (by change (((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) ++ a8).size ≤ 10000; simp only [rh89_ba_size_append]; omega)
    apply rt_over hactL (ip89 66 (by decide)) (by rw [fn89_op_c1 26 (by decide)]; rfl)
    refine runsTo_trans (step1_outputBytecode _ k o ((((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) ++ a8) :: tail) rfl hcfg hactL (ip89 67 (by decide)) (by rw [fn89_op_c1 27 (by decide)]; rfl) hfk rfl hget (by change lb.size ≤ 10000; omega)) ?_
    apply rt_size hactL (ip89 68 (by decide)) (by rw [fn89_op_c1 28 (by decide)]; rfl)
    apply rt_smallInt 4 hactL (ip89 69 (by decide)) (by rw [fn89_op_c1 29 (by decide)]; rfl)
    apply rt_num2bin hcfg hactL (ip89 70 (by decide)) (by rw [fn89_op_c1 30 (by decide)]; rfl) hf4 (by decide) (fitsNum_small lb.data.size (by omega)) hpadLb
    apply rt_swap hactL (ip89 71 (by decide)) (by rw [fn89_op_c1 31 (by decide)]; rfl)
    apply rt_cat hcfg hactL (ip89 72 (by decide)) (by rw [fn89_op_c1 32 (by decide)]; rfl) (by change (l4 ++ lb).size ≤ 10000; rw [rh89_ba_size_append]; omega)
    apply rt_cat hcfg hactL (ip89 73 (by decide)) (by rw [fn89_op_c1 33 (by decide)]; rfl) hserSz
    rw [← hserDef]
    apply rt_smallInt 3 hactL (ip89 74 (by decide)) (by rw [fn89_op_c1 34 (by decide)]; rfl)
    apply rt_roll hcfg hactL (ip89 75 (by decide)) (by rw [fn89_op_c1 35 (by decide)]; rfl) hf3 rfl
    apply rt_swap hactL (ip89 76 (by decide)) (by rw [fn89_op_c1 36 (by decide)]; rfl)
    apply rt_cat hcfg hactL (ip89 77 (by decide)) (by rw [fn89_op_c1 37 (by decide)]; rfl) haccSz
    apply rt_rot hactL (ip89 78 (by decide)) (by rw [fn89_op_c1 38 (by decide)]; rfl)
    apply rt_rot hactL (ip89 79 (by decide)) (by rw [fn89_op_c1 39 (by decide)]; rfl)
    apply rt_1add hcfg hactL (ip89 80 (by decide)) (by rw [fn89_op_c2 0 (by decide)]; rfl) hfk hfk1
    apply rt_2dup hactL (ip89 81 (by decide)) (by rw [fn89_op_c2 1 (by decide)]; rfl)
    apply rt_numEq hcfg hactL (ip89 82 (by decide)) (by rw [fn89_op_c2 2 (by decide)]; rfl) hfn hfk1
    exact runsTo_refl _
  by_cases heq : k + 1 = n
  · rw [ite_eq_left heq]
    have hbT : decide (Int.ofNat n = Int.ofNat (k + 1)) = true := decide_eq_true (by simp only [Int.ofNat_eq_natCast]; omega)
    rw [hbT] at hBody
    exact rt_cast_cost (by decide) (runsTo_trans hBody (rh89_rt_until_exit hactL (ip89 83 (by decide)) (by rw [fn89_op_c2 3 (by decide)]; rfl) (by decide)))
  · rw [ite_eq_right heq]
    have hbF : decide (Int.ofNat n = Int.ofNat (k + 1)) = false := decide_eq_false (by simp only [Int.ofNat_eq_natCast]; omega)
    rw [hbF] at hBody
    exact rt_cast_cost (by decide) (runsTo_trans hBody (rh89_rt_until_cont hactL (ip89 83 (by decide)) (by rw [fn89_op_c2 3 (by decide)]; rfl) (by decide)))

theorem fn89_phase1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (rest alt : List ByteArray)
    (hpos : 1 ≤ tx.outputs.size) (hltN : tx.outputs.size < 100000)
    (hokAll : ∀ k : Nat, (hk : k < tx.outputs.size) → OkCtxOutput (tx.outputs[k]'hk))
    (htotSz : (serializeOutputsVm tx.outputs).size ≤ 10000) :
    let n := tx.outputs.size
    RunsTo (4 + 43 * n)
      { ops := m2v2FnOps_89, ip := 40, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (Int.ofNat n) :: uLeBytes (Int.ofNat n) 4 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 87, codeSep := cs,
        stack := Sha256.sha256 (serializeOutputsVm tx.outputs) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro n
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
      | some o => rw [rh89_ba_size_append]; omega
    have hdiff : ∀ d : Nat, (serializeOutputsVmPrefix tx.outputs m).size ≤ (serializeOutputsVmPrefix tx.outputs (m + d)).size := by
      intro d; induction d with | zero => exact Nat.le_refl _ | succ d' ih => exact Nat.le_trans ih (hstepLe (m + d'))
    have h := hdiff (n - m); rw [Nat.add_sub_of_le hm] at h; exact h
  have hLoop : ∀ rem : Nat, rem ≤ n → 1 ≤ rem →
      let k := n - rem
      RunsTo (43 * rem)
        { ops := m2v2FnOps_89, ip := 41, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat n) :: serializeOutputsVmPrefix tx.outputs k :: rest,
          altStack := alt, controlStack := .loop 40 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_89, ip := 84, codeSep := cs,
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
        rw [hpreEq]; exact Nat.le_trans (hprefLe (k + 1) (by omega)) htotSz
      have h1 := fn89_ctx_body tx idx cfg fn hcfg cs ctrl hact k hk hltN (hokAll k hk)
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
  have hEnd : RunsTo 3
      { ops := m2v2FnOps_89, ip := 84, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat n) :: serializeOutputsVm tx.outputs :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 87, codeSep := cs,
        stack := Sha256.sha256 (serializeOutputsVm tx.outputs) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+0))) (by decide)
    apply rt_drop hact (ip89 84 (by decide)) (by rw [fn89_op_c2 4 (by decide)]; rfl)
    apply rt_drop hact (ip89 85 (by decide)) (by rw [fn89_op_c2 5 (by decide)]; rfl)
    apply rt_sha256 hact (ip89 86 (by decide)) (by rw [fn89_op_c2 6 (by decide)]; rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by omega)
    (rh89_rt_begin hact (ip89 40 (by decide)) (by rw [fn89_op_c1 0 (by decide)]; rfl)
      (runsTo_trans hLoop0 hEnd))

theorem fn89_phase2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (h pref : ByteArray) (rest alt : List ByteArray)
    (hhSz : h.size = 32) (hPrefSz : pref.size = 97) :
    RunsTo 28
      { ops := m2v2FnOps_89, ip := 87, codeSep := cs,
        stack := h :: pref :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 115, codeSep := cs,
        stack := Sha256.sha256 (pref ++ m2v2CtxHashToLanes32 h) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hf7 := fitsNum_small 7 (by decide)
  have hs1 : (h.extract 7 h.size).size = 25 := by rw [ba_size_extract h 7 h.size (by omega), hhSz]; decide
  have he1 : (h.extract 7 h.size).extract 0 7 = h.extract 7 14 :=
    ba_extract_extract h 7 h.size 0 7 (by omega) (by omega)
  have hr1 : (h.extract 7 h.size).extract 7 (h.extract 7 h.size).size = h.extract 14 32 := by
    rw [hs1]; have := ba_extract_extract h 7 h.size 7 18 (by omega) (by omega); simpa only [hhSz] using this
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
  have hzeroSz : (ByteArray.mk #[0x00]).size = 1 := rfl
  have hctSz : (m2v2CtxHashToLanes32 h).size = 32 := by
    unfold m2v2CtxHashToLanes32; simp only [rh89_ba_size_append, hl0Sz, hl1Sz, hl2Sz, hl3Sz, hzeroSz]
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))))))))))))))))))))) (by decide)
  apply rt_smallInt 7 hact (ip89 87 (by decide)) (by rw [fn89_op_c2 7 (by decide)]; rfl)
  apply rt_split hcfg hact (ip89 88 (by decide)) (by rw [fn89_op_c2 8 (by decide)]; rfl) hf7 (by rw [hhSz]; decide)
  apply rt_smallInt 7 hact (ip89 89 (by decide)) (by rw [fn89_op_c2 9 (by decide)]; rfl)
  apply rt_split hcfg hact (ip89 90 (by decide)) (by rw [fn89_op_c2 10 (by decide)]; rfl) hf7 (by rw [hs1]; decide)
  rw [he1, hr1]
  apply rt_smallInt 7 hact (ip89 91 (by decide)) (by rw [fn89_op_c2 11 (by decide)]; rfl)
  apply rt_split hcfg hact (ip89 92 (by decide)) (by rw [fn89_op_c2 12 (by decide)]; rfl) hf7 (by rw [ba_size_extract h 14 32 (by decide), hhSz]; decide)
  rw [he2, hr2]
  apply rt_smallInt 7 hact (ip89 93 (by decide)) (by rw [fn89_op_c2 13 (by decide)]; rfl)
  apply rt_split hcfg hact (ip89 94 (by decide)) (by rw [fn89_op_c2 14 (by decide)]; rfl) hf7 (by rw [ba_size_extract h 21 32 (by decide), hhSz]; decide)
  rw [he3]
  apply rt_drop hact (ip89 95 (by decide)) (by rw [fn89_op_c2 15 (by decide)]; rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip89 96 (by decide)) (by rw [fn89_op_c2 16 (by decide)]; rfl) (by decide) (by decide)
  apply rt_cat hcfg hact (ip89 97 (by decide)) (by rw [fn89_op_c2 17 (by decide)]; rfl) (by change (h.extract 21 28 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [rh89_ba_size_append, hl3Sz, hzeroSz]; decide)
  apply rt_swap hact (ip89 98 (by decide)) (by rw [fn89_op_c2 18 (by decide)]; rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip89 99 (by decide)) (by rw [fn89_op_c2 19 (by decide)]; rfl) (by decide) (by decide)
  apply rt_cat hcfg hact (ip89 100 (by decide)) (by rw [fn89_op_c2 20 (by decide)]; rfl) (by change (h.extract 14 21 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [rh89_ba_size_append, hl2Sz, hzeroSz]; decide)
  apply rt_swap hact (ip89 101 (by decide)) (by rw [fn89_op_c2 21 (by decide)]; rfl)
  apply rt_cat hcfg hact (ip89 102 (by decide)) (by rw [fn89_op_c2 22 (by decide)]; rfl) (by change ((h.extract 14 21 ++ ByteArray.mk #[0x00]) ++ (h.extract 21 28 ++ ByteArray.mk #[0x00])).size ≤ 10000; simp only [rh89_ba_size_append, hl2Sz, hl3Sz, hzeroSz]; decide)
  apply rt_swap hact (ip89 103 (by decide)) (by rw [fn89_op_c2 23 (by decide)]; rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip89 104 (by decide)) (by rw [fn89_op_c2 24 (by decide)]; rfl) (by decide) (by decide)
  apply rt_cat hcfg hact (ip89 105 (by decide)) (by rw [fn89_op_c2 25 (by decide)]; rfl) (by change (h.extract 7 14 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [rh89_ba_size_append, hl1Sz, hzeroSz]; decide)
  apply rt_swap hact (ip89 106 (by decide)) (by rw [fn89_op_c2 26 (by decide)]; rfl)
  apply rt_cat hcfg hact (ip89 107 (by decide)) (by rw [fn89_op_c2 27 (by decide)]; rfl) (by change ((h.extract 7 14 ++ ByteArray.mk #[0x00]) ++ ((h.extract 14 21 ++ ByteArray.mk #[0x00]) ++ (h.extract 21 28 ++ ByteArray.mk #[0x00]))).size ≤ 10000; simp only [rh89_ba_size_append, hl1Sz, hl2Sz, hl3Sz, hzeroSz]; decide)
  apply rt_swap hact (ip89 108 (by decide)) (by rw [fn89_op_c2 28 (by decide)]; rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip89 109 (by decide)) (by rw [fn89_op_c2 29 (by decide)]; rfl) (by decide) (by decide)
  apply rt_cat hcfg hact (ip89 110 (by decide)) (by rw [fn89_op_c2 30 (by decide)]; rfl) (by change (h.extract 0 7 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [rh89_ba_size_append, hl0Sz, hzeroSz]; decide)
  apply rt_swap hact (ip89 111 (by decide)) (by rw [fn89_op_c2 31 (by decide)]; rfl)
  apply rt_cat hcfg hact (ip89 112 (by decide)) (by rw [fn89_op_c2 32 (by decide)]; rfl) (by change (m2v2CtxHashToLanes32 h).size ≤ 10000; rw [hctSz]; decide)
  apply rt_cat hcfg hact (ip89 113 (by decide)) (by rw [fn89_op_c2 33 (by decide)]; rfl) (by change (pref ++ m2v2CtxHashToLanes32 h).size ≤ 10000; rw [rh89_ba_size_append, hPrefSz, hctSz]; decide)
  apply rt_sha256 hact (ip89 114 (by decide)) (by rw [fn89_op_c2 34 (by decide)]; rfl)
  exact runsTo_refl _

private theorem rh89_cost_ph3 (kGamLu kBetLu : Nat) :
    1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+5)+(1+(1+(1+(1+((1+6)+(1+((1+(4+(1+39*(kGamLu+1))+20))+
    (1+(1+(1+(1+((1+5)+(1+(1+((1+(4+(1+39*(kBetLu+1))+20))+
    (1+(1+(1+(1+((1+5)+(1+(1+(1+(1+(1+((1+5)+(1+0))))))))))))))))))))))))))))))))))))) =
    114 + 39 * (kGamLu + 1) + 39 * (kBetLu + 1) := by
  simp only [Nat.add_zero, Nat.add_assoc]; omega

private theorem rh89_cost_ph4 (kAlpAir : Nat) :
    1+((1+10)+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+5)+(1+(1+(1+((1+(4+(1+39*(kAlpAir+1))+20))+
    (1+(1+(1+(1+((1+5)+(1+(1+(1+(1+0)))))))))))))))))))))))))) =
    72 + 39 * (kAlpAir + 1) := by
  simp only [Nat.add_zero, Nat.add_assoc]; omega

private theorem rh89_cost_ph5 (kBetZc c9 : Nat) :
    1+(1+((1+(4+(1+39*(kBetZc+1))+20))+(1+(1+(1+(1+(1+(1+((1+5)+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+
    ((1+6)+(1+(1+(1+((1+24)+(1+(1+(1+((1+24)+(1+((1+52)+(1+(1+(1+((1+44)+(1+(1+((1+10)+(1+
    ((1+(36+c9))+
    (1+(1+(1+(1+(1+((1+6)+(1+0)))))))))))))))))))))))))))))))))))))))))))))) =
    279 + 39 * (kBetZc + 1) + c9 := by
  simp only [Nat.add_zero, Nat.add_assoc]; omega

theorem fn89_phase3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (st0 shared fpHi rt0 pheadRest : ByteArray) (kGamLu kBetLu : Nat) (alt : List ByteArray)
    (hSt0Sz : st0.size = 32) (hSharedSz : shared.size = 1151) (hRt0Sz : rt0.size = 32)
    (hRt0Eq : rt0 = shared.extract 0 32)
    (hSqzGam : SqzAcceptsAt kGamLu (obsSpec st0 rt0))
    (hGamEq : encodeEF3_24 (sqzEfIter kGamLu (obsSpec st0 rt0)).2 = shared.extract 96 120)
    (hSqzBet : SqzAcceptsAt kBetLu (sqzEfIter kGamLu (obsSpec st0 rt0)).1)
    (hBetEq : encodeEF3_24 (sqzEfIter kBetLu (sqzEfIter kGamLu (obsSpec st0 rt0)).1).2 = shared.extract 120 144)
    (hSt3Eq : (sqzEfIter kBetLu (sqzEfIter kGamLu (obsSpec st0 rt0)).1).1 = shared.extract 64 96) :
    RunsTo (114 + 39 * (kGamLu + 1) + 39 * (kBetLu + 1))
      { ops := m2v2FnOps_89, ip := 115, codeSep := cs,
        stack := [st0, shared, fpHi, rt0 ++ pheadRest], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 153, codeSep := cs,
        stack := [pheadRest, shared, fpHi], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk95 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_1
  have hlk09 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_55
  have hlkA1 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_13
  have hlkB5 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_33
  have hSt1Sz : (obsSpec st0 rt0).size = 32 := by unfold obsSpec; exact sha256_size _
  have hSt2Sz : (sqzEfIter kGamLu (obsSpec st0 rt0)).1.size = 32 := rh89_sqzEfIter_st_size kGamLu _
  have hEnc9 : encodeScriptNum (Int.ofNat 9) = ByteArray.mk #[9] :=
    encodeScriptNum_of_pos_bytes 9 [9] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  apply rt_cast_cost (rh89_cost_ph3 kGamLu kBetLu)
  -- 115..126: 3 ROLL 32 SPLIT 1 PICK 4 PICK 0 0x95 INVOKE EQUALVERIFY
  apply rt_smallInt 3 hact (ip89 115 (by decide)) (by rw [fn89_op_c2 35 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 116 (by decide)) (by rw [fn89_op_c2 36 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 117 (by decide)) (by rw [fn89_op_c2 37 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_32]
  apply rt_split hcfg hact (ip89 118 (by decide)) (by rw [fn89_op_c2 38 (by decide)]; rfl) (fitsNum_small 32 (by decide)) (by rw [rh89_ba_size_append, hRt0Sz]; omega)
  rw [show (rt0 ++ pheadRest).extract 0 32 = rt0 by rw [← hRt0Sz]; exact rh89_ba_extract_left rt0 pheadRest,
      show (rt0 ++ pheadRest).extract 32 (rt0 ++ pheadRest).size = pheadRest by rw [← hRt0Sz]; exact rh89_ba_extract_right rt0 pheadRest]
  apply rt_smallInt 1 hact (ip89 119 (by decide)) (by rw [fn89_op_c2 39 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 120 (by decide)) (by rw [fn89_op_c3 0 (by decide)]; rfl) (fitsNum_small 1 (by decide)) rfl
  apply rt_smallInt 4 hact (ip89 121 (by decide)) (by rw [fn89_op_c3 1 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 122 (by decide)) (by rw [fn89_op_c3 2 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (ip89 123 (by decide)) (by rw [fn89_op_c3 3 (by decide)]; rfl) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_push (.direct 1) _ hcfg hact (ip89 124 (by decide)) (by rw [fn89_op_c3 4 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn1_SLICE_32 hact (ip89 125 (by decide)) (by rw [fn89_op_c3 5 (by decide)]; rfl) hlk95 decode_m2v2FnBody_1
    ⟨hcfg, rfl, rfl, rfl, shared, 0, _, by omega, fitsNum_small 0 (by decide), rfl, rfl⟩
  apply rt_eqVerify hact (ip89 126 (by decide)) (by rw [fn89_op_c3 6 (by decide)]; rfl) hRt0Eq
  -- 127..138: ROT ROT 9 INVOKE (OBS) 0xa1 INVOKE (SQZ_PK24) 3 PICK 96 0xb5 INVOKE EQUALVERIFY
  apply rt_rot hact (ip89 127 (by decide)) (by rw [fn89_op_c3 7 (by decide)]; rfl)
  apply rt_rot hact (ip89 128 (by decide)) (by rw [fn89_op_c3 8 (by decide)]; rfl)
  apply rt_smallInt 9 hact (ip89 129 (by decide)) (by rw [fn89_op_c3 9 (by decide)]; rfl); rw [hEnc9]
  apply rt_invoke cert_m2v2_fn55_OBS hact (ip89 130 (by decide)) (by rw [fn89_op_c3 10 (by decide)]; rfl) hlk09 decode_m2v2FnBody_55
    ⟨hcfg, rfl, rfl, rfl, rt0, st0, _, by omega, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (ip89 131 (by decide)) (by rw [fn89_op_c3 11 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn13_SQZ_EF_PK24 hact (ip89 132 (by decide)) (by rw [fn89_op_c3 12 (by decide)]; rfl) hlkA1 decode_m2v2FnBody_13
    ⟨hcfg, htbl, rfl, rfl, kGamLu, obsSpec st0 rt0, _, by omega, hSqzGam, rfl, rfl, rfl⟩
  apply rt_smallInt 3 hact (ip89 133 (by decide)) (by rw [fn89_op_c3 13 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 134 (by decide)) (by rw [fn89_op_c3 14 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 135 (by decide)) (by rw [fn89_op_c3 15 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_96]
  apply rt_push (.direct 1) _ hcfg hact (ip89 136 (by decide)) (by rw [fn89_op_c3 16 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (ip89 137 (by decide)) (by rw [fn89_op_c3 17 (by decide)]; rfl) hlkB5 decode_m2v2FnBody_33
    ⟨hcfg, rfl, rfl, rfl, 96, shared, _, fitsNum_small 96 (by decide), by omega, rfl, rfl⟩
  apply rt_eqVerify hact (ip89 138 (by decide)) (by rw [fn89_op_c3 18 (by decide)]; rfl) hGamEq
  -- 139..152: 0xa1 INVOKE (betLu) 3 PICK 120 0xb5 INVOKE EQUALVERIFY 2 PICK 64 0x95 INVOKE EQUALVERIFY
  apply rt_push (.direct 1) _ hcfg hact (ip89 139 (by decide)) (by rw [fn89_op_c3 19 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn13_SQZ_EF_PK24 hact (ip89 140 (by decide)) (by rw [fn89_op_c3 20 (by decide)]; rfl) hlkA1 decode_m2v2FnBody_13
    ⟨hcfg, htbl, rfl, rfl, kBetLu, (sqzEfIter kGamLu (obsSpec st0 rt0)).1, _, by omega, hSqzBet, rfl, rfl, rfl⟩
  apply rt_smallInt 3 hact (ip89 141 (by decide)) (by rw [fn89_op_c3 21 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 142 (by decide)) (by rw [fn89_op_c3 22 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 143 (by decide)) (by rw [fn89_op_c3 23 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_120]
  apply rt_push (.direct 1) _ hcfg hact (ip89 144 (by decide)) (by rw [fn89_op_c3 24 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (ip89 145 (by decide)) (by rw [fn89_op_c3 25 (by decide)]; rfl) hlkB5 decode_m2v2FnBody_33
    ⟨hcfg, rfl, rfl, rfl, 120, shared, _, fitsNum_small 120 (by decide), by omega, rfl, rfl⟩
  apply rt_eqVerify hact (ip89 146 (by decide)) (by rw [fn89_op_c3 26 (by decide)]; rfl) hBetEq
  apply rt_smallInt 2 hact (ip89 147 (by decide)) (by rw [fn89_op_c3 27 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 148 (by decide)) (by rw [fn89_op_c3 28 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 149 (by decide)) (by rw [fn89_op_c3 29 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_64]
  apply rt_push (.direct 1) _ hcfg hact (ip89 150 (by decide)) (by rw [fn89_op_c3 30 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn1_SLICE_32 hact (ip89 151 (by decide)) (by rw [fn89_op_c3 31 (by decide)]; rfl) hlk95 decode_m2v2FnBody_1
    ⟨hcfg, rfl, rfl, rfl, shared, 64, _, by omega, fitsNum_small 64 (by decide), rfl, rfl⟩
  apply rt_eqVerify hact (ip89 152 (by decide)) (by rw [fn89_op_c3 32 (by decide)]; rfl) hSt3Eq
  exact runsTo_refl _

private theorem fn89_sqz11_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (rest alt : List ByteArray) :
    ∀ (ks : List Nat) (st acc : ByteArray),
      1 ≤ ks.length → ks.length ≤ 16 → st.size = 32 →
      let (ok, (stEnd, accEnd), cLoop) := m2v2SqzEfVec ks st acc
      ok →
      RunsTo cLoop
        { ops := m2v2FnOps_89, ip := 180, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat ks.length) :: acc :: st :: rest,
          altStack := alt, controlStack := .loop 179 false :: ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_89, ip := 194, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 0) :: accEnd :: stEnd :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro ks
  induction ks with
  | nil => intro _ _ h1; simp at h1
  | cons k ks' ih =>
    intro st acc _ hle hStSz
    dsimp only [m2v2SqzEfVec]
    intro hOk
    rcases hOk with ⟨hSqz, hAcc1Sz, hOkRest⟩
    have hactL : executionIsActive (.loop 179 false :: ctrl) = true := by simp [executionIsActive, hact]
    have hlk18 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_63
    have hlk17 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_62
    let r := sqzEfIter k st
    have hSt1Sz : r.1.size = 32 := rh89_sqzEfIter_st_size k st
    have hRCan : r.2.canonical := rh89_sqzEfIter_canon k st hSqz
    have hfk : FitsNum (Int.ofNat (ks'.length + 1)) := fitsNum_small (ks'.length + 1) (by simp at hle; omega)
    have hSubEq : Int.ofNat (ks'.length + 1) - 1 = Int.ofNat ks'.length := by
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_one]; omega
    have hfk' : FitsNum (Int.ofNat (ks'.length + 1) - 1) := by
      rw [hSubEq]; exact fitsNum_small ks'.length (by simp at hle; omega)
    have hStep : RunsTo (34 + 39 * (k + 1))
        { ops := m2v2FnOps_89, ip := 180, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (ks'.length + 1)) :: acc :: st :: rest,
          altStack := alt, controlStack := .loop 179 false :: ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_89, ip := 193, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat ks'.length == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat ks'.length) :: (acc ++ encodeEF3_24 r.2) :: r.1 :: rest,
          altStack := alt, controlStack := .loop 179 false :: ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1+(1+((1+(1+39*(k+1)))+(1+((1+20)+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))) (by omega)
      apply rt_rot hactL (ip89 180 (by decide)) (by rw [fn89_op_c4 20 (by decide)]; rfl)
      apply rt_push (.direct 1) _ hcfg hactL (ip89 181 (by decide)) (by rw [fn89_op_c4 21 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn63_SQZ_EF hactL (ip89 182 (by decide)) (by rw [fn89_op_c4 22 (by decide)]; rfl) hlk18 decode_m2v2FnBody_63
        ⟨hcfg, rfl, rfl, k, st, _, by omega, hSqz, rfl, rfl, rfl⟩
      apply rt_push (.direct 1) _ hcfg hactL (ip89 183 (by decide)) (by rw [fn89_op_c4 23 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn62_PK_EF hactL (ip89 184 (by decide)) (by rw [fn89_op_c4 24 (by decide)]; rfl) hlk17 decode_m2v2FnBody_62
        ⟨hcfg, rfl, rfl, rfl, r.2, _, hRCan, rfl, rfl⟩
      apply rt_smallInt 3 hactL (ip89 185 (by decide)) (by rw [fn89_op_c4 25 (by decide)]; rfl)
      apply rt_roll hcfg hactL (ip89 186 (by decide)) (by rw [fn89_op_c4 26 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
      apply rt_swap hactL (ip89 187 (by decide)) (by rw [fn89_op_c4 27 (by decide)]; rfl)
      apply rt_cat hcfg hactL (ip89 188 (by decide)) (by rw [fn89_op_c4 28 (by decide)]; rfl) hAcc1Sz
      apply rt_rot hactL (ip89 189 (by decide)) (by rw [fn89_op_c4 29 (by decide)]; rfl)
      apply rt_1sub hcfg hactL (ip89 190 (by decide)) (by rw [fn89_op_c4 30 (by decide)]; rfl) hfk hfk'
      rw [hSubEq]
      apply rt_dup hactL (ip89 191 (by decide)) (by rw [fn89_op_c4 31 (by decide)]; rfl)
      apply rt_not hcfg hactL (ip89 192 (by decide)) (by rw [fn89_op_c4 32 (by decide)]; rfl) (fitsNum_small ks'.length (by simp at hle; omega))
      exact runsTo_refl _
    cases ks' with
    | nil =>
      simp only [List.length_nil, m2v2SqzEfVec] at hStep ⊢
      have hT : toBool (encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0)) = true := by
        rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = Int.ofNat 1 by decide]
        exact toBool_one_true
      exact rt_cast_cost (by omega)
        (runsTo_trans hStep (rh89_rt_until_exit hactL (ip89 193 (by decide)) (by rw [fn89_op_c4 33 (by decide)]; rfl) hT))
    | cons k2 ks2 =>
      have hF : toBool (encodeScriptNum (if (Int.ofNat (k2 :: ks2).length == 0) = true then 1 else 0)) = false := by
        have hne : (Int.ofNat (k2 :: ks2).length == 0) = false := by
          simp only [List.length_cons, beq_eq_false_iff_ne, ne_eq, Int.ofNat_eq_natCast]; omega
        rw [hne]; exact toBool_zero_false
      have hRest := ih r.1 (acc ++ encodeEF3_24 r.2) (by simp) (by simp at hle ⊢; omega) hSt1Sz hOkRest
      exact rt_cast_cost (by
          change (34 + 39 * (k + 1)) + 1 + (m2v2SqzEfVec (k2 :: ks2) r.1 (acc ++ encodeEF3_24 r.2)).2.2 =
            35 + 39 * (k + 1) + (m2v2SqzEfVec (k2 :: ks2) r.1 (acc ++ encodeEF3_24 r.2)).2.2
          omega)
        (runsTo_trans (runsTo_trans hStep (rh89_rt_until_cont hactL (ip89 193 (by decide)) (by rw [fn89_op_c4 33 (by decide)]; rfl) hF)) hRest)

theorem fn89_phase4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (inp3 : TxInput) (pheadRest shared fpHi : ByteArray) (kAlpAir : Nat) (ksRzc : List Nat)
    (alt : List ByteArray)
    (hIn3 : tx.inputs[3]? = some inp3)
    (hIn3Sz : 1523 ≤ inp3.unlockingBytecode.size ∧ inp3.unlockingBytecode.size ≤ 10000)
    (hIn3Pref : inp3.unlockingBytecode.extract 0 3 = ByteArray.mk #[0x4d, 0xf0, 0x05])
    (hSharedSz : shared.size = 1151)
    (hKsLen : ksRzc.length = 11)
    (hSqzAlp : SqzAcceptsAt kAlpAir ((inp3.unlockingBytecode.extract 3 1523).extract 0 32))
    (hAlpEq : encodeEF3_24 (sqzEfIter kAlpAir ((inp3.unlockingBytecode.extract 3 1523).extract 0 32)).2 = shared.extract 840 864)
    (hOkRzc : (m2v2SqzEfVec ksRzc (sqzEfIter kAlpAir ((inp3.unlockingBytecode.extract 3 1523).extract 0 32)).1 ByteArray.empty).1) :
    let handoff := inp3.unlockingBytecode.extract 3 1523
    let stAfterGkr := handoff.extract 0 32
    let rLeaf11 := handoff.extract 32 296
    let sLeafHat := handoff.extract 368 392
    let gkrBat := handoff.extract 416 440
    let st4 := (sqzEfIter kAlpAir stAfterGkr).1
    let (_, (st5, rZc264), cRzc) := m2v2SqzEfVec ksRzc st4 ByteArray.empty
    RunsTo (73 + 39 * (kAlpAir + 1) + cRzc)
      { ops := m2v2FnOps_89, ip := 153, codeSep := cs,
        stack := [pheadRest, shared, fpHi], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 195, codeSep := cs,
        stack := [rZc264, st5, gkrBat, sLeafHat, rLeaf11, pheadRest, shared, fpHi],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro handoff stAfterGkr rLeaf11 sLeafHat gkrBat st4
  have hlkA9 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_21
  have hlkB5 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_33
  have hlkA1 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_13
  have hHandSz : handoff.size = 1520 := by
    dsimp only [handoff]; rw [ba_size_extract _ 3 1523 (by decide)]; omega
  have hS1 : (handoff.extract 32 handoff.size).size = 1488 := by
    rw [ba_size_extract _ 32 _ (by omega), hHandSz]; decide
  have hE1 : (handoff.extract 32 handoff.size).extract 0 264 = rLeaf11 := by
    have := ba_extract_extract handoff 32 handoff.size 0 264 (by omega) (by omega)
    simpa only [rLeaf11, Nat.add_zero] using this
  have hR1 : (handoff.extract 32 handoff.size).extract 264 (handoff.extract 32 handoff.size).size = handoff.extract 296 1520 := by
    rw [hS1]; have := ba_extract_extract handoff 32 handoff.size 264 1224 (by omega) (by omega)
    simpa only [hHandSz] using this
  have hS2 : (handoff.extract 296 1520).size = 1224 := by
    rw [ba_size_extract _ 296 1520 (by decide), hHandSz]; decide
  have hR2 : (handoff.extract 296 1520).extract 72 (handoff.extract 296 1520).size = handoff.extract 368 1520 := by
    rw [hS2]; exact ba_extract_extract handoff 296 1520 72 1152 (by omega) (by omega)
  have hS3 : (handoff.extract 368 1520).size = 1152 := by
    rw [ba_size_extract _ 368 1520 (by decide), hHandSz]; decide
  have hE3 : (handoff.extract 368 1520).extract 0 24 = sLeafHat := by
    have := ba_extract_extract handoff 368 1520 0 24 (by omega) (by omega)
    simpa only [sLeafHat, Nat.add_zero] using this
  have hR3 : (handoff.extract 368 1520).extract 24 (handoff.extract 368 1520).size = handoff.extract 392 1520 := by
    rw [hS3]; exact ba_extract_extract handoff 368 1520 24 1128 (by omega) (by omega)
  have hS4 : (handoff.extract 392 1520).size = 1128 := by
    rw [ba_size_extract _ 392 1520 (by decide), hHandSz]; decide
  have hE4 : (handoff.extract 392 1520).extract 24 48 = gkrBat := by
    exact ba_extract_extract handoff 392 1520 24 24 (by omega) (by omega)
  have hStAfterSz : stAfterGkr.size = 32 := by
    dsimp only [stAfterGkr]; rw [ba_size_extract _ 0 32 (by decide), hHandSz]; decide
  have hSt4Sz : st4.size = 32 := rh89_sqzEfIter_st_size kAlpAir stAfterGkr
  have hPre : RunsTo (72 + 39 * (kAlpAir + 1))
      { ops := m2v2FnOps_89, ip := 153, codeSep := cs,
        stack := [pheadRest, shared, fpHi], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 180, codeSep := cs,
        stack := [encodeScriptNum (Int.ofNat ksRzc.length), ByteArray.empty, st4,
                  gkrBat, sLeafHat, rLeaf11, pheadRest, shared, fpHi],
        altStack := alt, controlStack := .loop 179 false :: ctrl, fnTable := fn,
        tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rh89_cost_ph4 kAlpAir)
    apply rt_push (.direct 1) _ hcfg hact (ip89 153 (by decide)) (by rw [fn89_op_c3 33 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn21_READ_IN3_GKR_AUX hact (ip89 154 (by decide)) (by rw [fn89_op_c3 34 (by decide)]; rfl) hlkA9 decode_m2v2FnBody_21
      ⟨hcfg, rfl, rfl, rfl, inp3, _, hIn3, hIn3Sz.1, hIn3Sz.2, hIn3Pref, rfl, rfl⟩
    apply rt_push (.direct 1) _ hcfg hact (ip89 155 (by decide)) (by rw [fn89_op_c3 35 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_32]
    apply rt_split hcfg hact (ip89 156 (by decide)) (by rw [fn89_op_c3 36 (by decide)]; rfl) (fitsNum_small 32 (by decide)) (by rw [hHandSz]; decide)
    apply rt_push (.direct 2) _ hcfg hact (ip89 157 (by decide)) (by rw [fn89_op_c3 37 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_264]
    apply rt_split hcfg hact (ip89 158 (by decide)) (by rw [fn89_op_c3 38 (by decide)]; rfl) (fitsNum_small 264 (by decide)) (by rw [hS1]; decide)
    rw [hE1, hR1]
    apply rt_push (.direct 1) _ hcfg hact (ip89 159 (by decide)) (by rw [fn89_op_c3 39 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_72]
    apply rt_split hcfg hact (ip89 160 (by decide)) (by rw [fn89_op_c4 0 (by decide)]; rfl) (fitsNum_small 72 (by decide)) (by rw [hS2]; decide)
    rw [hR2]
    apply rt_nip hact (ip89 161 (by decide)) (by rw [fn89_op_c4 1 (by decide)]; rfl)
    apply rt_push (.direct 1) _ hcfg hact (ip89 162 (by decide)) (by rw [fn89_op_c4 2 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_24]
    apply rt_split hcfg hact (ip89 163 (by decide)) (by rw [fn89_op_c4 3 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by rw [hS3]; decide)
    rw [hE3, hR3]
    apply rt_push (.direct 1) _ hcfg hact (ip89 164 (by decide)) (by rw [fn89_op_c4 4 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_24]
    apply rt_push (.direct 1) _ hcfg hact (ip89 165 (by decide)) (by rw [fn89_op_c4 5 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (ip89 166 (by decide)) (by rw [fn89_op_c4 6 (by decide)]; rfl) hlkB5 decode_m2v2FnBody_33
      ⟨hcfg, rfl, rfl, rfl, 24, handoff.extract 392 1520, _, fitsNum_small 24 (by decide), by rw [hS4]; decide, rfl, rfl⟩
    rw [hE4]
    apply rt_smallInt 3 hact (ip89 167 (by decide)) (by rw [fn89_op_c4 7 (by decide)]; rfl)
    apply rt_roll hcfg hact (ip89 168 (by decide)) (by rw [fn89_op_c4 8 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (ip89 169 (by decide)) (by rw [fn89_op_c4 9 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn13_SQZ_EF_PK24 hact (ip89 170 (by decide)) (by rw [fn89_op_c4 10 (by decide)]; rfl) hlkA1 decode_m2v2FnBody_13
      ⟨hcfg, htbl, rfl, rfl, kAlpAir, stAfterGkr, _, by omega, hSqzAlp, rfl, rfl, rfl⟩
    apply rt_smallInt 6 hact (ip89 171 (by decide)) (by rw [fn89_op_c4 11 (by decide)]; rfl)
    apply rt_pick hcfg hact (ip89 172 (by decide)) (by rw [fn89_op_c4 12 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (ip89 173 (by decide)) (by rw [fn89_op_c4 13 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_840]
    apply rt_push (.direct 1) _ hcfg hact (ip89 174 (by decide)) (by rw [fn89_op_c4 14 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (ip89 175 (by decide)) (by rw [fn89_op_c4 15 (by decide)]; rfl) hlkB5 decode_m2v2FnBody_33
      ⟨hcfg, rfl, rfl, rfl, 840, shared, _, fitsNum_small 840 (by decide), by omega, rfl, rfl⟩
    apply rt_eqVerify hact (ip89 176 (by decide)) (by rw [fn89_op_c4 16 (by decide)]; rfl) hAlpEq
    apply rt_push .op0 ByteArray.empty hcfg hact (ip89 177 (by decide)) (by rw [fn89_op_c4 17 (by decide)]; rfl) (by decide) (by decide)
    apply rt_smallInt 11 hact (ip89 178 (by decide)) (by rw [fn89_op_c4 18 (by decide)]; rfl)
    rw [← hKsLen]
    apply rh89_rt_begin hact (ip89 179 (by decide)) (by rw [fn89_op_c4 19 (by decide)]; rfl)
    exact runsTo_refl _
  have hLoop := fn89_sqz11_loop tx idx cfg fn hcfg htbl cs ctrl hact
    [gkrBat, sLeafHat, rLeaf11, pheadRest, shared, fpHi] alt ksRzc st4 ByteArray.empty
    (by omega) (by omega) hSt4Sz hOkRzc
  have hDrop : RunsTo 1
      { ops := m2v2FnOps_89, ip := 194, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 0) :: (m2v2SqzEfVec ksRzc st4 ByteArray.empty).2.1.2 ::
                 (m2v2SqzEfVec ksRzc st4 ByteArray.empty).2.1.1 :: gkrBat :: sLeafHat :: rLeaf11 :: pheadRest :: shared :: fpHi :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 195, codeSep := cs,
        stack := (m2v2SqzEfVec ksRzc st4 ByteArray.empty).2.1.2 ::
                 (m2v2SqzEfVec ksRzc st4 ByteArray.empty).2.1.1 :: gkrBat :: sLeafHat :: rLeaf11 :: pheadRest :: shared :: fpHi :: [],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+0) (by decide)
    apply rt_drop hact (ip89 194 (by decide)) (by rw [fn89_op_c4 34 (by decide)]; rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hLoop) hDrop)

theorem fn89_phase5 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (rZc264 st5 gkrBat sLeafHat rLeaf11 g0 tail9 shared fpHi : ByteArray)
    (kBetZc : Nat) (wsDeg9 : List M2V2ScDeg9Witness) (alt : List ByteArray)
    (hSt5Sz : st5.size = 32) (hSharedSz : shared.size = 1151)
    (hG0Sz : g0.size = 24) (hSLeafSz : sLeafHat.size = 24)
    (hSLeafCan : (decodeEF3_24 sLeafHat).canonical) (hG0Can : (decodeEF3_24 g0).canonical)
    (hSqzBet : SqzAcceptsAt kBetZc st5)
    (hBetEq : encodeEF3_24 (sqzEfIter kBetZc st5).2 = shared.extract 864 888)
    (hWsLen : wsDeg9.length = 11)
    (hOkDeg9 : (m2v2ScDeg9Spec wsDeg9 (obsSpec (sqzEfIter kBetZc st5).1 g0)
      (EF3.add (EF3.mul (decodeEF3_24 sLeafHat) (sqzEfIter kBetZc st5).2) (decodeEF3_24 g0)) ByteArray.empty).1)
    (hChals9Eq : (m2v2ScDeg9Spec wsDeg9 (obsSpec (sqzEfIter kBetZc st5).1 g0)
      (EF3.add (EF3.mul (decodeEF3_24 sLeafHat) (sqzEfIter kBetZc st5).2) (decodeEF3_24 g0)) ByteArray.empty).2.1.2.2 =
      shared.extract 576 840) :
    let (st6, betZc) := sqzEfIter kBetZc st5
    let st7 := obsSpec st6 g0
    let cl0 := EF3.add (EF3.mul (decodeEF3_24 sLeafHat) betZc) (decodeEF3_24 g0)
    let (_, (st9, cl9, chals9), cDeg9) := m2v2ScDeg9Spec wsDeg9 st7 cl0 ByteArray.empty
    RunsTo (279 + 39 * (kBetZc + 1) + cDeg9)
      { ops := m2v2FnOps_89, ip := 195, codeSep := cs,
        stack := [rZc264, st5, gkrBat, sLeafHat, rLeaf11, g0 ++ (m2v2ScDeg9Stream wsDeg9 ++ tail9), shared, fpHi],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_89, ip := 242, codeSep := cs,
        stack := [chals9, encodeScriptNum cl9.c2, encodeScriptNum cl9.c1, encodeScriptNum cl9.c0,
                  st9, tail9, g0, encodeEF3_24 betZc, rZc264, gkrBat, rLeaf11, shared, fpHi],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let st6 := (sqzEfIter kBetZc st5).1
  let betZc := (sqzEfIter kBetZc st5).2
  let st7 := obsSpec st6 g0
  let cl0 := EF3.add (EF3.mul (decodeEF3_24 sLeafHat) betZc) (decodeEF3_24 g0)
  have hlkA1 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_13
  have hlkB5 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_33
  have hlk09 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_55
  have hlk16 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_61
  have hlk11 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_56
  have hlkAB := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_23
  have hlk96 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_2
  have hlk1D := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_70
  have hlkA5 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_17
  have hBetCan : betZc.canonical := rh89_sqzEfIter_canon kBetZc st5 hSqzBet
  have hBet24Sz : (encodeEF3_24 betZc).size = 24 := rh89_encodeEF3_24_size betZc
  have hBetDec : decodeEF3_24 (encodeEF3_24 betZc) = betZc := decodeEF3_24_encodeEF3_24 betZc hBetCan
  have hSt6Sz : st6.size = 32 := rh89_sqzEfIter_st_size kBetZc st5
  have hSt7Sz : st7.size = 32 := by unfold st7 obsSpec; exact sha256_size _
  have hEnc9 : encodeScriptNum (Int.ofNat 9) = ByteArray.mk #[9] :=
    encodeScriptNum_of_pos_bytes 9 [9] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hMulCan : (EF3.mul (decodeEF3_24 sLeafHat) betZc).canonical :=
    ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have hCl0Can : cl0.canonical :=
    ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  apply rt_cast_cost (rh89_cost_ph5 kBetZc (m2v2ScDeg9Spec wsDeg9 st7 cl0 ByteArray.empty).2.2)
  -- 195..205: SWAP 0xa1 INVOKE 0 PICK 8 PICK 864 0xb5 INVOKE EQUALVERIFY
  apply rt_swap hact (ip89 195 (by decide)) (by rw [fn89_op_c4 35 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip89 196 (by decide)) (by rw [fn89_op_c4 36 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn13_SQZ_EF_PK24 hact (ip89 197 (by decide)) (by rw [fn89_op_c4 37 (by decide)]; rfl) hlkA1 decode_m2v2FnBody_13
    ⟨hcfg, htbl, rfl, rfl, kBetZc, st5, _, by omega, hSqzBet, rfl, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (ip89 198 (by decide)) (by rw [fn89_op_c4 38 (by decide)]; rfl) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_pick hcfg hact (ip89 199 (by decide)) (by rw [fn89_op_c4 39 (by decide)]; rfl) (fitsNum_small 0 (by decide)) rfl
  apply rt_smallInt 8 hact (ip89 200 (by decide)) (by rw [fn89_op_c5 0 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 201 (by decide)) (by rw [fn89_op_c5 1 (by decide)]; rfl) (fitsNum_small 8 (by decide)) rfl
  apply rt_push (.direct 2) _ hcfg hact (ip89 202 (by decide)) (by rw [fn89_op_c5 2 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_864]
  apply rt_push (.direct 1) _ hcfg hact (ip89 203 (by decide)) (by rw [fn89_op_c5 3 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (ip89 204 (by decide)) (by rw [fn89_op_c5 4 (by decide)]; rfl) hlkB5 decode_m2v2FnBody_33
    ⟨hcfg, rfl, rfl, rfl, 864, shared, _, fitsNum_small 864 (by decide), by omega, rfl, rfl⟩
  apply rt_eqVerify hact (ip89 205 (by decide)) (by rw [fn89_op_c5 5 (by decide)]; rfl) hBetEq
  -- 206..215: 6 ROLL 24 SPLIT 3 ROLL 2 PICK 9 INVOKE (OBS g0)
  apply rt_smallInt 6 hact (ip89 206 (by decide)) (by rw [fn89_op_c5 6 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 207 (by decide)) (by rw [fn89_op_c5 7 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 208 (by decide)) (by rw [fn89_op_c5 8 (by decide)]; rfl) (by decide) (by decide); rw [rh89_enc_24]
  apply rt_split hcfg hact (ip89 209 (by decide)) (by rw [fn89_op_c5 9 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by rw [rh89_ba_size_append, hG0Sz]; omega)
  rw [show (g0 ++ (m2v2ScDeg9Stream wsDeg9 ++ tail9)).extract 0 24 = g0 by rw [← hG0Sz]; exact rh89_ba_extract_left g0 _,
      show (g0 ++ (m2v2ScDeg9Stream wsDeg9 ++ tail9)).extract 24 (g0 ++ (m2v2ScDeg9Stream wsDeg9 ++ tail9)).size = m2v2ScDeg9Stream wsDeg9 ++ tail9 by rw [← hG0Sz]; exact rh89_ba_extract_right g0 _]
  apply rt_smallInt 3 hact (ip89 210 (by decide)) (by rw [fn89_op_c5 10 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 211 (by decide)) (by rw [fn89_op_c5 11 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 2 hact (ip89 212 (by decide)) (by rw [fn89_op_c5 12 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 213 (by decide)) (by rw [fn89_op_c5 13 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
  apply rt_smallInt 9 hact (ip89 214 (by decide)) (by rw [fn89_op_c5 14 (by decide)]; rfl); rw [hEnc9]
  apply rt_invoke cert_m2v2_fn55_OBS hact (ip89 215 (by decide)) (by rw [fn89_op_c5 15 (by decide)]; rfl) hlk09 decode_m2v2FnBody_55
    ⟨hcfg, rfl, rfl, rfl, g0, st6, _, by omega, rfl, rfl⟩
  -- 216..229: 6 ROLL 0x16 INVOKE (sLeafHat) 6 PICK 0x16 INVOKE (betZc) 0x11 INVOKE (MULE) 5 PICK 0xab INVOKE (UNP_ADDE g0)
  apply rt_smallInt 6 hact (ip89 216 (by decide)) (by rw [fn89_op_c5 16 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip89 217 (by decide)) (by rw [fn89_op_c5 17 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 218 (by decide)) (by rw [fn89_op_c5 18 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn61_UNP_EF hact (ip89 219 (by decide)) (by rw [fn89_op_c5 19 (by decide)]; rfl) hlk16 decode_m2v2FnBody_61
    ⟨hcfg, rfl, rfl, rfl, sLeafHat, _, hSLeafSz, hSLeafCan, rfl, rfl⟩
  apply rt_smallInt 6 hact (ip89 220 (by decide)) (by rw [fn89_op_c5 20 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 221 (by decide)) (by rw [fn89_op_c5 21 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 222 (by decide)) (by rw [fn89_op_c5 22 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn61_UNP_EF hact (ip89 223 (by decide)) (by rw [fn89_op_c5 23 (by decide)]; rfl) hlk16 decode_m2v2FnBody_61
    ⟨hcfg, rfl, rfl, rfl, encodeEF3_24 betZc, _, hBet24Sz, by rw [hBetDec]; exact hBetCan, rfl, rfl⟩
  rw [hBetDec]
  apply rt_push (.direct 1) _ hcfg hact (ip89 224 (by decide)) (by rw [fn89_op_c5 24 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn56_MULE hact (ip89 225 (by decide)) (by rw [fn89_op_c5 25 (by decide)]; rfl) hlk11 decode_m2v2FnBody_56
    ⟨hcfg, htbl, rfl, rfl, rfl, decodeEF3_24 sLeafHat, betZc, _, hSLeafCan, hBetCan, rfl, rfl⟩
  apply rt_smallInt 5 hact (ip89 226 (by decide)) (by rw [fn89_op_c5 26 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 227 (by decide)) (by rw [fn89_op_c5 27 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 228 (by decide)) (by rw [fn89_op_c5 28 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn23_UNP_ADDE hact (ip89 229 (by decide)) (by rw [fn89_op_c5 29 (by decide)]; rfl) hlkAB decode_m2v2FnBody_23
    ⟨hcfg, htbl, rfl, rfl, rfl, g0, EF3.mul (decodeEF3_24 sLeafHat) betZc, _, hG0Sz, hG0Can, hMulCan, rfl, rfl⟩
  -- 230..241: 11 0x96 INVOKE (ROLL5_5X) 0x1d INVOKE (SC_DEG9) 0 PICK 12 PICK 0xa5 INVOKE EQUALVERIFY
  apply rt_smallInt 11 hact (ip89 230 (by decide)) (by rw [fn89_op_c5 30 (by decide)]; rfl)
  rw [← hWsLen]
  apply rt_push (.direct 1) _ hcfg hact (ip89 231 (by decide)) (by rw [fn89_op_c5 31 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn2_ROLL5_5X hact (ip89 232 (by decide)) (by rw [fn89_op_c5 32 (by decide)]; rfl) hlk96 decode_m2v2FnBody_2
    ⟨hcfg, rfl, rfl, rfl, _, _, _, _, _, _, _, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (ip89 233 (by decide)) (by rw [fn89_op_c5 33 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn70_SC_DEG9 hact (ip89 234 (by decide)) (by rw [fn89_op_c5 34 (by decide)]; rfl) hlk1D decode_m2v2FnBody_70
    ⟨hcfg, htbl, rfl, rfl, wsDeg9, st7, tail9, cl0, _, by omega, by omega, by omega, hCl0Can, hOkDeg9, rfl, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (ip89 235 (by decide)) (by rw [fn89_op_c5 35 (by decide)]; rfl) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_pick hcfg hact (ip89 236 (by decide)) (by rw [fn89_op_c5 36 (by decide)]; rfl) (fitsNum_small 0 (by decide)) rfl
  apply rt_smallInt 12 hact (ip89 237 (by decide)) (by rw [fn89_op_c5 37 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip89 238 (by decide)) (by rw [fn89_op_c5 38 (by decide)]; rfl) (fitsNum_small 12 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip89 239 (by decide)) (by rw [fn89_op_c5 39 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn17_SLICE_576_264 hact (ip89 240 (by decide)) (by rw [fn89_op_c6 0 (by decide)]; rfl) hlkA5 decode_m2v2FnBody_17
    ⟨hcfg, rfl, rfl, rfl, shared, _, by omega, rfl, rfl⟩
  apply rt_eqVerify hact (ip89 241 (by decide)) (by rw [fn89_op_c6 1 (by decide)]; rfl) hChals9Eq
  exact runsTo_refl _

end CashVM.WhirM2Blake3V2Cert
