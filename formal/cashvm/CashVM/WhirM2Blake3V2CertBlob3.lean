import CashVM.WhirM2Blake3V2CertBlob3Macros
import CashVM.WhirM2Blake3V2CertLift
import CashVM.WhirM2Blake3V2CertReaders
import CashVM.WhirM2Blake3V2CertMacros
import CashVM.WhirM2Blake3V2ShaBlob34

/-!
# CashVM.WhirM2Blake3V2CertBlob3

Complete 100% separate-specification Lean 4 CashVM certification of:
1. **`cert_m2v2_b3Fn19_EVAL_GKR4_ZK`** (`id = 0x62`, 228 ops, 0 loops, 0 ifs):
   the final `20/20` function of `blob3.hex`, verifying the full 6-layer Libra §4.3 ZK-GKR4
   proof (`7,272 B`) and assembling the `1,520 B` `handoffGkr` payload.
2. **`whirM2V2_blob3_e2e`**: end-to-end execution of the entire shipped `blob3.hex`
   (`1,096 B`, 62 ops = 60-step table installation of all 20 defs + `OP_INVOKE 0x62`).
3. **`cert_m2v2_fn92_ROLE_GKR4`** (`id = 0x38`, 101 ops, Input 3 `GKR4-ZK+CODE_GKR4`):
   verifies `SHA256(blob3)` hash pin, invokes `blob3.hex` to check `handoffGkr`, and proves
   `aux96[72..96) = encodeEF3_24 (m2v2EvalWitPartV2Spec z rZc gammaCol)` (`WhirM2V2RoleGkr4Valid`).

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**,
**ZERO oracle placeholders**.
-/

namespace CashVM.WhirM2Blake3V2Cert

set_option maxRecDepth 4000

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

/-! ## Section 1: O(log N) Chunk Indexing for `m2v2B3FnOps_19` (228 ops) & `m2v2FnOps_92` (101 ops) -/

private theorem b3_arr_idx_left {a b : Array Opcode} {i : Nat} (hi : i < a.size) :
    (a ++ b)[i]'(by rw [Array.size_append]; omega) = a[i]'hi := Array.getElem_append_left hi

private theorem b3_arr_idx_right {a b : Array Opcode} {i : Nat} (hge : a.size ≤ i) (hlt : i < a.size + b.size) :
    (a ++ b)[i]'(by rw [Array.size_append]; omega) = b[i - a.size]'(by omega) := Array.getElem_append_right hge

private theorem b3Fn19_op_c0 (i : Nat) (hi : i < 40) :
    m2v2B3FnOps_19[i]'(by rw [m2v2B3FnOps_19_size]; omega) = m2v2B3Fn_19__c0[i]'(by rw [m2v2B3Fn_19__sz_c0]; omega) := by
  unfold m2v2B3FnOps_19 m2v2B3Fn_19__t1_0 m2v2B3Fn_19__t0_0
  rw [b3_arr_idx_left (by simp [m2v2B3Fn_19__sz_c0, m2v2B3Fn_19__sz_c1, m2v2B3Fn_19__sz_t0_1]; omega),
      b3_arr_idx_left (by simp [m2v2B3Fn_19__sz_c0, m2v2B3Fn_19__sz_c1]; omega),
      b3_arr_idx_left (by rw [m2v2B3Fn_19__sz_c0]; omega)]

private theorem b3Fn19_op_c1 (i : Nat) (h1 : 40 ≤ i) (h2 : i < 80) :
    m2v2B3FnOps_19[i]'(by rw [m2v2B3FnOps_19_size]; omega) = m2v2B3Fn_19__c1[i - 40]'(by rw [m2v2B3Fn_19__sz_c1]; omega) := by
  unfold m2v2B3FnOps_19 m2v2B3Fn_19__t1_0 m2v2B3Fn_19__t0_0
  rw [b3_arr_idx_left (by simp [m2v2B3Fn_19__sz_c0, m2v2B3Fn_19__sz_c1, m2v2B3Fn_19__sz_t0_1]; omega),
      b3_arr_idx_left (by simp [m2v2B3Fn_19__sz_c0, m2v2B3Fn_19__sz_c1]; omega),
      b3_arr_idx_right (by rw [m2v2B3Fn_19__sz_c0]; omega) (by rw [m2v2B3Fn_19__sz_c0, m2v2B3Fn_19__sz_c1]; omega)]
  simp only [m2v2B3Fn_19__sz_c0]

private theorem b3Fn19_op_c2 (i : Nat) (h1 : 80 ≤ i) (h2 : i < 120) :
    m2v2B3FnOps_19[i]'(by rw [m2v2B3FnOps_19_size]; omega) = m2v2B3Fn_19__c2[i - 80]'(by rw [m2v2B3Fn_19__sz_c2]; omega) := by
  unfold m2v2B3FnOps_19 m2v2B3Fn_19__t1_0 m2v2B3Fn_19__t0_1
  rw [b3_arr_idx_left (by simp [m2v2B3Fn_19__sz_t0_0, m2v2B3Fn_19__sz_c2, m2v2B3Fn_19__sz_c3]; omega),
      b3_arr_idx_right (by rw [m2v2B3Fn_19__sz_t0_0]; omega) (by simp [m2v2B3Fn_19__sz_t0_0, m2v2B3Fn_19__sz_c2, m2v2B3Fn_19__sz_c3]; omega),
      b3_arr_idx_left (by rw [m2v2B3Fn_19__sz_t0_0, m2v2B3Fn_19__sz_c2]; omega)]
  simp only [m2v2B3Fn_19__sz_t0_0]

private theorem b3Fn19_op_c3 (i : Nat) (h1 : 120 ≤ i) (h2 : i < 160) :
    m2v2B3FnOps_19[i]'(by rw [m2v2B3FnOps_19_size]; omega) = m2v2B3Fn_19__c3[i - 120]'(by rw [m2v2B3Fn_19__sz_c3]; omega) := by
  unfold m2v2B3FnOps_19 m2v2B3Fn_19__t1_0 m2v2B3Fn_19__t0_1
  rw [b3_arr_idx_left (by simp [m2v2B3Fn_19__sz_t0_0, m2v2B3Fn_19__sz_c2, m2v2B3Fn_19__sz_c3]; omega),
      b3_arr_idx_right (by rw [m2v2B3Fn_19__sz_t0_0]; omega) (by simp [m2v2B3Fn_19__sz_t0_0, m2v2B3Fn_19__sz_c2, m2v2B3Fn_19__sz_c3]; omega),
      b3_arr_idx_right (by rw [m2v2B3Fn_19__sz_t0_0, m2v2B3Fn_19__sz_c2]; omega) (by rw [m2v2B3Fn_19__sz_t0_0, m2v2B3Fn_19__sz_c2, m2v2B3Fn_19__sz_c3]; omega)]
  simp only [m2v2B3Fn_19__sz_t0_0, m2v2B3Fn_19__sz_c2, Nat.sub_sub]

private theorem b3Fn19_op_c4 (i : Nat) (h1 : 160 ≤ i) (h2 : i < 200) :
    m2v2B3FnOps_19[i]'(by rw [m2v2B3FnOps_19_size]; omega) = m2v2B3Fn_19__c4[i - 160]'(by rw [m2v2B3Fn_19__sz_c4]; omega) := by
  unfold m2v2B3FnOps_19 m2v2B3Fn_19__t0_2
  rw [b3_arr_idx_right (by rw [m2v2B3Fn_19__sz_t1_0]; omega) (by simp [m2v2B3Fn_19__sz_t1_0, m2v2B3Fn_19__sz_c4, m2v2B3Fn_19__sz_c5]; omega),
      b3_arr_idx_left (by rw [m2v2B3Fn_19__sz_t1_0, m2v2B3Fn_19__sz_c4]; omega)]
  simp only [m2v2B3Fn_19__sz_t1_0]

private theorem b3Fn19_op_c5 (i : Nat) (h1 : 200 ≤ i) (h2 : i < 228) :
    m2v2B3FnOps_19[i]'(by rw [m2v2B3FnOps_19_size]; omega) = m2v2B3Fn_19__c5[i - 200]'(by rw [m2v2B3Fn_19__sz_c5]; omega) := by
  unfold m2v2B3FnOps_19 m2v2B3Fn_19__t0_2
  rw [b3_arr_idx_right (by rw [m2v2B3Fn_19__sz_t1_0]; omega) (by simp [m2v2B3Fn_19__sz_t1_0, m2v2B3Fn_19__sz_c4, m2v2B3Fn_19__sz_c5]; omega),
      b3_arr_idx_right (by rw [m2v2B3Fn_19__sz_t1_0, m2v2B3Fn_19__sz_c4]; omega) (by rw [m2v2B3Fn_19__sz_t1_0, m2v2B3Fn_19__sz_c4, m2v2B3Fn_19__sz_c5]; omega)]
  simp only [m2v2B3Fn_19__sz_t1_0, m2v2B3Fn_19__sz_c4, Nat.sub_sub]

private theorem fn92_op_c0 (i : Nat) (hi : i < 40) :
    m2v2FnOps_92[i]'(by rw [m2v2FnOps_92_size]; omega) = m2v2Fn_92__c0[i]'(by rw [m2v2Fn_92__sz_c0]; omega) := by
  unfold m2v2FnOps_92 m2v2Fn_92__t0_0
  rw [b3_arr_idx_left (by simp [m2v2Fn_92__sz_c0, m2v2Fn_92__sz_c1]; omega),
      b3_arr_idx_left (by rw [m2v2Fn_92__sz_c0]; omega)]

private theorem fn92_op_c1 (i : Nat) (h1 : 40 ≤ i) (h2 : i < 80) :
    m2v2FnOps_92[i]'(by rw [m2v2FnOps_92_size]; omega) = m2v2Fn_92__c1[i - 40]'(by rw [m2v2Fn_92__sz_c1]; omega) := by
  unfold m2v2FnOps_92 m2v2Fn_92__t0_0
  rw [b3_arr_idx_left (by simp [m2v2Fn_92__sz_c0, m2v2Fn_92__sz_c1]; omega),
      b3_arr_idx_right (by rw [m2v2Fn_92__sz_c0]; omega) (by rw [m2v2Fn_92__sz_c0, m2v2Fn_92__sz_c1]; omega)]
  simp only [m2v2Fn_92__sz_c0]

private theorem fn92_op_c2 (i : Nat) (h1 : 80 ≤ i) (h2 : i < 101) :
    m2v2FnOps_92[i]'(by rw [m2v2FnOps_92_size]; omega) = m2v2Fn_92__c2[i - 80]'(by rw [m2v2Fn_92__sz_c2]; omega) := by
  unfold m2v2FnOps_92
  rw [b3_arr_idx_right (by rw [m2v2Fn_92__sz_t0_0]; omega) (by rw [m2v2Fn_92__sz_t0_0, m2v2Fn_92__sz_c2]; omega)]
  simp only [m2v2Fn_92__sz_t0_0]

/-! ## Section 2: Constant Encodings & Small Algebraic Helpers -/

private theorem b3_enc_7272 : ByteArray.mk #[0x68, 0x1c] = encodeScriptNum 7272 :=
  (encodeScriptNum_of_pos_bytes 7272 [0x68, 0x1c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_192 : ByteArray.mk #[0xc0, 0x00] = encodeScriptNum 192 :=
  (encodeScriptNum_of_pos_bytes 192 [0xc0] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum 24 :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_216' : ByteArray.mk #[0xd8, 0x00] = encodeScriptNum 216 :=
  (encodeScriptNum_of_pos_bytes 216 [0xd8] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_17' : ByteArray.mk #[0x11] = encodeScriptNum 17 :=
  (encodeScriptNum_of_pos_bytes 17 [0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_21' : ByteArray.mk #[0x15] = encodeScriptNum 21 :=
  (encodeScriptNum_of_pos_bytes 21 [0x15] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_360 : ByteArray.mk #[0x68, 0x01] = encodeScriptNum 360 :=
  (encodeScriptNum_of_pos_bytes 360 [0x68, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_600 : ByteArray.mk #[0x58, 0x02] = encodeScriptNum 600 :=
  (encodeScriptNum_of_pos_bytes 600 [0x58, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_840 : ByteArray.mk #[0x48, 0x03] = encodeScriptNum 840 :=
  (encodeScriptNum_of_pos_bytes 840 [0x48, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_1080 : ByteArray.mk #[0x38, 0x04] = encodeScriptNum 1080 :=
  (encodeScriptNum_of_pos_bytes 1080 [0x38, 0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_1320 : ByteArray.mk #[0x28, 0x05] = encodeScriptNum 1320 :=
  (encodeScriptNum_of_pos_bytes 1320 [0x28, 0x05] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_64 : ByteArray.mk #[0x40] = encodeScriptNum 64 :=
  (encodeScriptNum_of_pos_bytes 64 [0x40] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_72 : ByteArray.mk #[0x48] = encodeScriptNum 72 :=
  (encodeScriptNum_of_pos_bytes 72 [0x48] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_144 : ByteArray.mk #[0x90, 0x00] = encodeScriptNum 144 :=
  (encodeScriptNum_of_pos_bytes 144 [0x90] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_264 : ByteArray.mk #[0x08, 0x01] = encodeScriptNum 264 :=
  (encodeScriptNum_of_pos_bytes 264 [0x08, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_288 : ByteArray.mk #[0x20, 0x01] = encodeScriptNum 288 :=
  (encodeScriptNum_of_pos_bytes 288 [0x20, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_312 : ByteArray.mk #[0x38, 0x01] = encodeScriptNum 312 :=
  (encodeScriptNum_of_pos_bytes 312 [0x38, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_336 : ByteArray.mk #[0x50, 0x01] = encodeScriptNum 336 :=
  (encodeScriptNum_of_pos_bytes 336 [0x50, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_384 : ByteArray.mk #[0x80, 0x01] = encodeScriptNum 384 :=
  (encodeScriptNum_of_pos_bytes 384 [0x80, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_408 : ByteArray.mk #[0x98, 0x01] = encodeScriptNum 408 :=
  (encodeScriptNum_of_pos_bytes 408 [0x98, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_432 : ByteArray.mk #[0xb0, 0x01] = encodeScriptNum 432 :=
  (encodeScriptNum_of_pos_bytes 432 [0xb0, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_888 : ByteArray.mk #[0x78, 0x03] = encodeScriptNum 888 :=
  (encodeScriptNum_of_pos_bytes 888 [0x78, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem b3_enc_912 : ByteArray.mk #[0x90, 0x03] = encodeScriptNum 912 :=
  (encodeScriptNum_of_pos_bytes 912 [0x90, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem b3_ef3_zero_canon : EF3.zero.canonical :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

private theorem b3_ef3_one_canon : EF3.one.canonical :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

private theorem b3_ef3_zero_add {x : EF3} (hx : x.canonical) : EF3.add EF3.zero x = x := by
  unfold EF3.add EF3.zero fAdd; cases x with | mk c0 c1 c2 =>
    simp only [EF3.mk.injEq, Int.zero_add]
    exact ⟨Int.emod_eq_of_lt hx.1.1 hx.1.2, Int.emod_eq_of_lt hx.2.1.1 hx.2.1.2, Int.emod_eq_of_lt hx.2.2.1 hx.2.2.2⟩

private theorem b3_ef3_mul_one {x : EF3} (hx : x.canonical) : EF3.mul x EF3.one = x := by
  rw [m2v2_ef3_mul_comm]; exact b3_ef3_one_mul hx

private theorem b3_pack17_zero : pack17 EF3.zero = 0 := by unfold pack17 EF3.zero; decide
private theorem b3_pack17_one : pack17 EF3.one = 1 := by unfold pack17 EF3.one; decide

private theorem b3_decode_ef3_slice_getD (buf : ByteArray) (n i : Nat) (hi : i < n) :
    (m2v2DecodeEF3Slice buf 0 n).getD i EF3.zero = decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1))) := by
  unfold m2v2DecodeEF3Slice
  simp only [List.getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some, Nat.zero_add]

private theorem b3_deg5_polys_size (st : ByteArray) (rs : List (ByteArray × Nat))
    (h : m2v2Gkr4Deg5Valid st rs) : (m2v2Gkr4Deg5Polys rs).size = 120 * rs.length := by
  induction rs generalizing st with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, k⟩; rcases h with ⟨hp, _, _, ht⟩
    simp only [m2v2Gkr4Deg5Polys, m2v2_ba_size_append, List.length_cons]
    rw [hp, ih _ ht]; omega

private theorem b3_deg5_rounds_props (rs : List (ByteArray × Nat)) (s : ByteArray) (cl : EF3)
    (hs : s.size = 32) (hcl : cl.canonical) (hv : m2v2Gkr4Deg5Valid s rs) :
    (m2v2Gkr4Deg5RoundsSpec s cl rs).1.size = 32 ∧
    (m2v2Gkr4Deg5RoundsSpec s cl rs).2.1.canonical ∧
    (m2v2Gkr4Deg5RoundsSpec s cl rs).2.2.1.length = rs.length ∧
    (∀ e ∈ (m2v2Gkr4Deg5RoundsSpec s cl rs).2.2.1, e.canonical) := by
  induction rs generalizing s cl with
  | nil => exact ⟨hs, hcl, rfl, fun _ h => by simp [m2v2Gkr4Deg5RoundsSpec] at h⟩
  | cons hd tl ih =>
    rcases hd with ⟨p, k⟩; rcases hv with ⟨_, _, hsq, hvt⟩
    have hrec := ih (sqzEfIter k (Sha256.sha256 (s ++ ByteArray.mk #[0x00] ++ p))).1
      (m2v2Gkr4Deg5Eval cl (decodeEF3_24 (p.extract 0 24)) (decodeEF3_24 (p.extract 24 48))
        (decodeEF3_24 (p.extract 48 72)) (decodeEF3_24 (p.extract 72 96)) (decodeEF3_24 (p.extract 96 120))
        (sqzEfIter k (Sha256.sha256 (s ++ ByteArray.mk #[0x00] ++ p))).2)
      (b3_sqzEfIter_size k _) (sc_ef3_add_canon _ _) hvt
    unfold m2v2Gkr4Deg5RoundsSpec; dsimp only
    refine ⟨hrec.1, hrec.2.1, by rw [List.length_cons, List.length_cons, hrec.2.2.1], fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he'
    · exact sqzEfIter_canonical k _ hsq
    · exact hrec.2.2.2 e he'

/-! ## Section 3: Pure Separate Mathematical Specification of 6-Layer Libra §4.3 ZK-GKR4 (`7,272 B` → `1,520 B`) -/

/-- One GKR4 layer's proof data (`deg5Cnt` deg-5 rounds: `1, 3, 5, 7, 9, 11` for layers `0..5`). -/
structure WhirM2V2Gkr4Layer (deg5Cnt : Nat) where
  u24 : ByteArray
  deg9Poly : ByteArray
  k9 : Nat
  deg5Rounds : List (ByteArray × Nat)
  bnd : ByteArray
  k0 : Nat
  k1 : Nat
  k2 : Nat

/-- Complete structured 6-layer Libra §4.3 ZK-GKR4 proof (`7,272 B`). -/
structure WhirM2V2Gkr4Proof where
  w0 : ByteArray
  invDen0 : ByteArray
  k0_0 : Nat
  k0_1 : Nat
  k0_2 : Nat
  L0 : WhirM2V2Gkr4Layer 1
  L1 : WhirM2V2Gkr4Layer 3
  L2 : WhirM2V2Gkr4Layer 5
  L3 : WhirM2V2Gkr4Layer 7
  L4 : WhirM2V2Gkr4Layer 9
  L5 : WhirM2V2Gkr4Layer 11

def m2v2Gkr4LayerBytes {m : Nat} (L : WhirM2V2Gkr4Layer m) : ByteArray :=
  L.u24 ++ L.deg9Poly ++ m2v2Gkr4Deg5Polys L.deg5Rounds ++ L.bnd

/-- Canonical 7,272-byte serialization of a structured `WhirM2V2Gkr4Proof`:
    `192 + 24 + 576 + 816 + 1056 + 1296 + 1536 + 1776 = 7,272 B`. -/
def m2v2Gkr4ProofBytes (P : WhirM2V2Gkr4Proof) : ByteArray :=
  P.w0 ++ P.invDen0 ++
  m2v2Gkr4LayerBytes P.L0 ++ m2v2Gkr4LayerBytes P.L1 ++ m2v2Gkr4LayerBytes P.L2 ++
  m2v2Gkr4LayerBytes P.L3 ++ m2v2Gkr4LayerBytes P.L4 ++ m2v2Gkr4LayerBytes P.L5

/-- Pure accumulator state carried across GKR4 layers `0..5`. -/
structure WhirM2V2Gkr4State where
  st : ByteArray
  rCur : List EF3
  muCur : EF3
  sHat : EF3
  etaPow : EF3
  gkrAcc : EF3
  rPr : List EF3
  sPa : List EF3
  muN : List EF3
  cost : Nat

/-- Pure mathematical transition for one GKR4 layer `L` (`m` deg-5 rounds, `nVars = m + 1`).
    Returns `(validProp, nextState, lastBndP, lastBndQ, lastS0, lastS1, lastMu, lastRSc, stAfter, accAfter, epAfter)`. -/
def m2v2Gkr4LayerEval {m : Nat} (eta : EF3) (S : WhirM2V2Gkr4State) (L : WhirM2V2Gkr4Layer m) :
    Prop × WhirM2V2Gkr4State × (List EF3 × List EF3 × EF3 × EF3 × EF3 × List EF3 × ByteArray × EF3 × EF3 × Nat) :=
  let u := decodeEF3_24 L.u24
  let stU := obsSpec S.st L.u24
  let acc1 := EF3.add S.gkrAcc (EF3.mul u S.etaPow)
  let ep1 := EF3.mul S.etaPow eta
  let stObs9 := Sha256.sha256 (stU ++ ByteArray.mk #[0x00] ++ L.deg9Poly)
  let st9 := (sqzEfIter L.k9 stObs9).1
  let r9 := (sqzEfIter L.k9 stObs9).2
  let cl9 := m2v2Gkr4Deg9Eval (EF3.add S.sHat u) (m2v2DecodeEF3Slice L.deg9Poly 0 9) r9
  let d5 := m2v2Gkr4Deg5RoundsSpec st9 cl9 L.deg5Rounds
  let stF := d5.1; let clF := d5.2.1; let rs := d5.2.2.1; let cDeg5 := d5.2.2.2
  let bs := m2v2DecodeEF3Slice L.bnd 0 9
  let bp := [bs.getD 0 EF3.zero, bs.getD 2 EF3.zero, bs.getD 4 EF3.zero, bs.getD 6 EF3.zero]
  let bq := [bs.getD 1 EF3.zero, bs.getD 3 EF3.zero, bs.getD 5 EF3.zero, bs.getD 7 EF3.zero]
  let vg := bs.getD 8 EF3.zero
  let pComb := (m2v2Combine4Frac bp bq).1
  let qComb := (m2v2Combine4Frac bp bq).2
  let rSc := r9 :: rs
  let stB := obsSpec stF L.bnd
  let stS0 := (sqzEfIter L.k0 stB).1; let s0 := (sqzEfIter L.k0 stB).2
  let stS1 := (sqzEfIter L.k1 stS0).1; let s1 := (sqzEfIter L.k1 stS0).2
  let stMu := (sqzEfIter L.k2 stS1).1; let mu' := (sqzEfIter L.k2 stS1).2
  let acc2 := EF3.add acc1 (EF3.mul vg ep1)
  let ep2 := EF3.mul ep1 eta
  let w := m2v2EvalEq2 s0 s1
  let sHat' := EF3.add (m2v2Dot4 w bp) (EF3.mul (m2v2Dot4 w bq) mu')
  let valid : Prop :=
    L.u24.size = 24 ∧ L.deg9Poly.size = 216 ∧ L.deg5Rounds.length = m ∧ L.bnd.size = 216 ∧
    u.canonical ∧
    (∀ i < 9, (decodeEF3_24 (L.deg9Poly.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    SqzAcceptsAt L.k9 stObs9 ∧
    m2v2Gkr4Deg5Valid st9 L.deg5Rounds ∧
    (∀ i < 9, (decodeEF3_24 (L.bnd.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    EF3.add (EF3.mul (m2v2EvalEqList S.rCur rSc) (EF3.add pComb (EF3.mul qComb S.muCur))) vg = clF ∧
    SqzAcceptsAt L.k0 stB ∧ SqzAcceptsAt L.k1 stS0 ∧ SqzAcceptsAt L.k2 stS1
  let nextS : WhirM2V2Gkr4State := {
    st := stMu, rCur := s0 :: s1 :: rSc, muCur := mu', sHat := sHat',
    etaPow := ep2, gkrAcc := acc2,
    rPr := S.rPr ++ rSc, sPa := S.sPa ++ [s0, s1], muN := S.muN ++ [mu'],
    cost := S.cost + cDeg5 + 47 * (L.k9 + L.k0 + L.k1 + L.k2 + 4)
  }
  (valid, nextS, (bp, bq, s0, s1, mu', rSc, stMu, acc2, ep2, cDeg5))

/-- Pure mathematical specification of the entire 6-layer Libra §4.3 ZK-GKR4 verifier
    (`blob3` `fn19`, `EVAL_GKR4_ZK`): returns `(validProp, handoffGkr1520, exactCashVmCost)`. -/
def m2v2Gkr4ZkSpec (stIn eta24 : ByteArray) (P : WhirM2V2Gkr4Proof) : Prop × ByteArray × Nat :=
  let eta := decodeEF3_24 eta24
  let st0 := obsSpec stIn P.w0
  let w0s := m2v2DecodeEF3Slice P.w0 0 8
  let w0p := [w0s.getD 0 EF3.zero, w0s.getD 2 EF3.zero, w0s.getD 4 EF3.zero, w0s.getD 6 EF3.zero]
  let w0q := [w0s.getD 1 EF3.zero, w0s.getD 3 EF3.zero, w0s.getD 5 EF3.zero, w0s.getD 7 EF3.zero]
  let c4P := (m2v2Combine4Frac w0p w0q).1
  let c4Q := (m2v2Combine4Frac w0p w0q).2
  let invD := decodeEF3_24 P.invDen0
  let stR0 := (sqzEfIter P.k0_0 st0).1; let r00 := (sqzEfIter P.k0_0 st0).2
  let stR1 := (sqzEfIter P.k0_1 stR0).1; let r01 := (sqzEfIter P.k0_1 stR0).2
  let stMu0 := (sqzEfIter P.k0_2 stR1).1; let mu0 := (sqzEfIter P.k0_2 stR1).2
  let w0Eq := m2v2EvalEq2 r00 r01
  let sHat0 := EF3.add (m2v2Dot4 w0Eq w0p) (EF3.mul (m2v2Dot4 w0Eq w0q) mu0)
  let S0 : WhirM2V2Gkr4State := {
    st := stMu0, rCur := [r00, r01], muCur := mu0, sHat := sHat0,
    etaPow := EF3.one, gkrAcc := EF3.zero, rPr := [], sPa := [], muN := [], cost := 0
  }
  let L0R := m2v2Gkr4LayerEval eta S0 P.L0; let v0 := L0R.1; let S1 := L0R.2.1
  let L1R := m2v2Gkr4LayerEval eta S1 P.L1; let v1 := L1R.1; let S2 := L1R.2.1
  let L2R := m2v2Gkr4LayerEval eta S2 P.L2; let v2 := L2R.1; let S3 := L2R.2.1
  let L3R := m2v2Gkr4LayerEval eta S3 P.L3; let v3 := L3R.1; let S4 := L3R.2.1
  let L4R := m2v2Gkr4LayerEval eta S4 P.L4; let v4 := L4R.1; let S5 := L4R.2.1
  let L5R := m2v2Gkr4LayerEval eta S5 P.L5; let v5 := L5R.1; let S6 := L5R.2.1
  let bp5 := L5R.2.2.1
  let bq5 := L5R.2.2.2.1
  let s50 := L5R.2.2.2.2.1
  let s51 := L5R.2.2.2.2.2.1
  let lamLu := L5R.2.2.2.2.2.2.1
  let rSc5 := L5R.2.2.2.2.2.2.2.1
  let stAfter := L5R.2.2.2.2.2.2.2.2.1
  let accF := L5R.2.2.2.2.2.2.2.2.2.1
  let w5 := m2v2EvalEq2 s50 s51
  let sLeafHat := EF3.add (m2v2Dot4 w5 bp5) (EF3.mul (m2v2Dot4 w5 bq5) lamLu)
  let rLeaf := s50 :: s51 :: rSc5
  let handoff :=
    stAfter ++
    m2v2Encode24List rLeaf ++
    encodeEF3_24 sLeafHat ++
    encodeEF3_24 lamLu ++
    encodeEF3_24 accF ++
    m2v2Encode24List S5.rPr ++
    m2v2Encode24List S5.sPa ++
    m2v2Encode24List S5.muN
  let valid : Prop :=
    stIn.size = 32 ∧ eta24.size = 24 ∧ eta.canonical ∧
    P.w0.size = 192 ∧ P.invDen0.size = 24 ∧
    (∀ i < 8, (decodeEF3_24 (P.w0.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    invD.canonical ∧
    c4P = EF3.zero ∧ EF3.mul c4Q invD = EF3.one ∧
    SqzAcceptsAt P.k0_0 st0 ∧ SqzAcceptsAt P.k0_1 stR0 ∧ SqzAcceptsAt P.k0_2 stR1 ∧
    v0 ∧ v1 ∧ v2 ∧ v3 ∧ v4 ∧ v5
  let cost : Nat :=
    22502 + 47 * (P.k0_0 + P.k0_1 + P.k0_2 + 3) + S6.cost
  (valid, handoff, cost)

private theorem b3_layerEval_cost {m : Nat} (eta : EF3) (S : WhirM2V2Gkr4State) (L : WhirM2V2Gkr4Layer m) :
    (m2v2Gkr4LayerEval eta S L).2.1.cost =
    S.cost + (m2v2Gkr4LayerEval eta S L).2.2.2.2.2.2.2.2.2.2.2 + 47 * (L.k9 + L.k0 + L.k1 + L.k2 + 4) :=
  rfl

private theorem b3_layerEval_out {m : Nat} (eta : EF3) (S : WhirM2V2Gkr4State) (L : WhirM2V2Gkr4Layer m) :
    let u := decodeEF3_24 L.u24
    let stU := obsSpec S.st L.u24
    let acc1 := EF3.add S.gkrAcc (EF3.mul u S.etaPow)
    let ep1 := EF3.mul S.etaPow eta
    let stObs9 := Sha256.sha256 (stU ++ ByteArray.mk #[0x00] ++ L.deg9Poly)
    let st9 := (sqzEfIter L.k9 stObs9).1
    let r9 := (sqzEfIter L.k9 stObs9).2
    let cl9 := m2v2Gkr4Deg9Eval (EF3.add S.sHat u) (m2v2DecodeEF3Slice L.deg9Poly 0 9) r9
    let d5 := m2v2Gkr4Deg5RoundsSpec st9 cl9 L.deg5Rounds
    let bs := m2v2DecodeEF3Slice L.bnd 0 9
    let stB := obsSpec d5.1 L.bnd
    let stS0 := (sqzEfIter L.k0 stB).1; let s0 := (sqzEfIter L.k0 stB).2
    let stS1 := (sqzEfIter L.k1 stS0).1; let s1 := (sqzEfIter L.k1 stS0).2
    let stMu := (sqzEfIter L.k2 stS1).1; let mu' := (sqzEfIter L.k2 stS1).2
    let R := m2v2Gkr4LayerEval eta S L
    R.2.2.1 = [bs.getD 0 EF3.zero, bs.getD 2 EF3.zero, bs.getD 4 EF3.zero, bs.getD 6 EF3.zero] ∧
    R.2.2.2.1 = [bs.getD 1 EF3.zero, bs.getD 3 EF3.zero, bs.getD 5 EF3.zero, bs.getD 7 EF3.zero] ∧
    R.2.2.2.2.1 = s0 ∧ R.2.2.2.2.2.1 = s1 ∧ R.2.2.2.2.2.2.1 = mu' ∧
    R.2.2.2.2.2.2.2.1 = r9 :: d5.2.2.1 ∧ R.2.2.2.2.2.2.2.2.1 = stMu ∧
    R.2.2.2.2.2.2.2.2.2.1 = EF3.add acc1 (EF3.mul (bs.getD 8 EF3.zero) ep1) ∧
    R.2.2.2.2.2.2.2.2.2.2.1 = EF3.mul ep1 eta :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b3_layerBytes_size {m : Nat} (st9 : ByteArray) (L : WhirM2V2Gkr4Layer m)
    (hu : L.u24.size = 24) (hd9 : L.deg9Poly.size = 216) (hl : L.deg5Rounds.length = m)
    (hb : L.bnd.size = 216) (hv : m2v2Gkr4Deg5Valid st9 L.deg5Rounds) :
    (m2v2Gkr4LayerBytes L).size = 456 + 120 * m := by
  unfold m2v2Gkr4LayerBytes
  rw [m2v2_ba_size_append, m2v2_ba_size_append, m2v2_ba_size_append,
      hu, hd9, hb, b3_deg5_polys_size st9 L.deg5Rounds hv, hl]
  omega

private theorem runsTo_refl_eq {st1 st2 : VmState} (h : st1 = st2) : RunsTo 0 st1 st2 :=
  h ▸ runsTo_refl _

private theorem b3_pack51_concat_2 (a b : EF3) :
    m2v2Pack51EF3 a ++ m2v2Pack51EF3 b = m2v2Pack51EF3List [a, b] := by
  simp only [m2v2Pack51EF3List, b3_ba_append_empty]

private theorem b3_pack51_prepend2 (a b : EF3) (xs : List EF3) :
    m2v2Pack51EF3 a ++ m2v2Pack51EF3 b ++ m2v2Pack51EF3List xs = m2v2Pack51EF3List (a :: b :: xs) := by
  simp only [m2v2Pack51EF3List, b3_ba_append_assoc]

/-! ## Section 4: Modular Certification of `b3Fn19` (`id = 0x62`, 228 ops) -/

private theorem b3_cost_p1 (a b c d : Nat) :
    1+(1+(1+(1+(1+(1+(1+((1+30)+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+6)+
    (1+(1+(1+((1+(2+39*8))+(1+((1+317)+(1+(1+(1+(1+(1+(1+((1+30)+(1+((1+34)+(1+(1+(1+(1+(1+
    ((1+(1+47*(a+1)))+(1+(1+(1+(1+(1+(1+((1+(1+47*(b+1)))+(1+(1+(1+(1+(1+(1+(1+(1+(1+
    (1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+348)+(1+(1+(1+
    ((1+(1+47*(c+1)))+(1+(1+(1+(1+(1+(1+((1+40)+(1+(1+(1+(1+(1+(1+((1+131)+(1+(1+(1+(1+(1+
    (1+((1+23)+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+(948+47*(d+1)))+0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    = 2344 + 47 * (a + b + c + d + 4) := by
  simp only [← Nat.add_assoc, Nat.add_zero, Nat.reduceAdd, Nat.reduceMul]; omega

private theorem b3_cost_p2 (d0 d1 d2 d3 d4 d5 k00 k01 k02 k19 k10 k11 k12 k29 k20 k21 k22 k39 k30 k31 k32 k49 k40 k41 k42 k59 k50 k51 k52 k09 c1 c2 c3 c4 c5 c6 : Nat)
    (h1 : c1 = d0 + 47 * (k09 + k00 + k01 + k02 + 4))
    (h2 : c2 = c1 + d1 + 47 * (k19 + k10 + k11 + k12 + 4))
    (h3 : c3 = c2 + d2 + 47 * (k29 + k20 + k21 + k22 + 4))
    (h4 : c4 = c3 + d3 + 47 * (k39 + k30 + k31 + k32 + 4))
    (h5 : c5 = c4 + d4 + 47 * (k49 + k40 + k41 + k42 + 4))
    (h6 : c6 = c5 + d5 + 47 * (k59 + k50 + k51 + k52 + 4)) :
    (1+(1+(1+(1+((1+(703+d0))+(1+(1+((1+(1801+101*2+47*(k00+k01+k02+k19+4)))+
      ((2512+d1+101*4+47*(k10+k11+k12+k29+4))+
      ((2512+d2+101*6+47*(k20+k21+k22+k39+4))+
      ((2512+d3+101*8+47*(k30+k31+k32+k49+4))+
      ((2512+d4+101*10+47*(k40+k41+k42+k59+4))+
      (1+(1+((1+(703+d5))+(1+(1+((1+(210+101*12+47*(k50+k51+k52+3)))+0)))))))))))))))))) =
      17721 + c6 - 47 * (k09 + 1) := by
  subst h1 h2 h3 h4 h5 h6; simp only [← Nat.add_assoc, Nat.add_zero, Nat.reduceAdd, Nat.reduceMul]; omega

private theorem b3_cost_role (cSpec : Nat) :
    1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+13)+(1+(1+(1+(1+(1+((1+5)+(1+(1+(1+(1+(1+((1+5)+(1+
    ((1+(62+cSpec))+2941)))))))))))))))))))))))) = 3051 + cSpec := by
  simp only [← Nat.add_assoc, Nat.add_zero, Nat.reduceAdd]; omega

set_option maxHeartbeats 800000 in
/-- Phase 1 of `b3Fn19` (`ops 0..120`, exact cost `2344 + 47*(k0_0+k0_1+k0_2+k9_0+4)`):
    checks `gkrProof.size = 7272`, unpacks `eta`, observes `w0`, verifies root sum `c4P = 0` &
    `c4Q * invDen0 = 1`, squeezes `(r00, r01, mu0)`, evaluates `sHat0`, runs `b3Fn3` (`u0`) and
    Layer 0 deg-9 round (`b3Fn17`). -/
private theorem b3Fn19_phase1 (tx : Tx) (idx cs : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Blob3Table fn)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt rest : List ByteArray) (stIn eta24 : ByteArray) (P : WhirM2V2Gkr4Proof)
    (hstInSz : stIn.size = 32) (heta24Sz : eta24.size = 24) (hetaC : (decodeEF3_24 eta24).canonical)
    (hw0Sz : P.w0.size = 192) (hinvSz : P.invDen0.size = 24)
    (hw0Can : ∀ i < 8, (decodeEF3_24 (P.w0.extract (24 * i) (24 * (i + 1)))).canonical)
    (hinvC : (decodeEF3_24 P.invDen0).canonical)
    (hc4P : (m2v2Combine4Frac
      [(m2v2DecodeEF3Slice P.w0 0 8).getD 0 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 2 EF3.zero,
       (m2v2DecodeEF3Slice P.w0 0 8).getD 4 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 6 EF3.zero]
      [(m2v2DecodeEF3Slice P.w0 0 8).getD 1 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 3 EF3.zero,
       (m2v2DecodeEF3Slice P.w0 0 8).getD 5 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 7 EF3.zero]).1 = EF3.zero)
    (hc4Q : EF3.mul (m2v2Combine4Frac
      [(m2v2DecodeEF3Slice P.w0 0 8).getD 0 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 2 EF3.zero,
       (m2v2DecodeEF3Slice P.w0 0 8).getD 4 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 6 EF3.zero]
      [(m2v2DecodeEF3Slice P.w0 0 8).getD 1 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 3 EF3.zero,
       (m2v2DecodeEF3Slice P.w0 0 8).getD 5 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 7 EF3.zero]).2
      (decodeEF3_24 P.invDen0) = EF3.one)
    (hSqz00 : SqzAcceptsAt P.k0_0 (obsSpec stIn P.w0))
    (hSqz01 : SqzAcceptsAt P.k0_1 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).1)
    (hSqz02 : SqzAcceptsAt P.k0_2 (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).1).1)
    (hProofSz : (m2v2Gkr4ProofBytes P).size = 7272)
    (hu0Sz : P.L0.u24.size = 24) (hd90Sz : P.L0.deg9Poly.size = 216)
    (hu0C : (decodeEF3_24 P.L0.u24).canonical)
    (hd90Can : ∀ i < 9, (decodeEF3_24 (P.L0.deg9Poly.extract (24 * i) (24 * (i + 1)))).canonical)
    (hSqz90 : SqzAcceptsAt P.L0.k9
      (Sha256.sha256 (obsSpec (sqzEfIter P.k0_2 (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).1).1).1 P.L0.u24 ++
        ByteArray.mk #[0x00] ++ P.L0.deg9Poly))) :
    let eta := decodeEF3_24 eta24
    let st0 := obsSpec stIn P.w0
    let w0s := m2v2DecodeEF3Slice P.w0 0 8
    let w0p := [w0s.getD 0 EF3.zero, w0s.getD 2 EF3.zero, w0s.getD 4 EF3.zero, w0s.getD 6 EF3.zero]
    let w0q := [w0s.getD 1 EF3.zero, w0s.getD 3 EF3.zero, w0s.getD 5 EF3.zero, w0s.getD 7 EF3.zero]
    let stR0 := (sqzEfIter P.k0_0 st0).1; let r00 := (sqzEfIter P.k0_0 st0).2
    let stR1 := (sqzEfIter P.k0_1 stR0).1; let r01 := (sqzEfIter P.k0_1 stR0).2
    let stMu0 := (sqzEfIter P.k0_2 stR1).1; let mu0 := (sqzEfIter P.k0_2 stR1).2
    let w0Eq := m2v2EvalEq2 r00 r01
    let sHat0 := EF3.add (m2v2Dot4 w0Eq w0p) (EF3.mul (m2v2Dot4 w0Eq w0q) mu0)
    let u0 := decodeEF3_24 P.L0.u24
    let stU0 := obsSpec stMu0 P.L0.u24
    let stObs9 := Sha256.sha256 (stU0 ++ ByteArray.mk #[0x00] ++ P.L0.deg9Poly)
    let st9 := (sqzEfIter P.L0.k9 stObs9).1; let r9 := (sqzEfIter P.L0.k9 stObs9).2
    let cl9 := m2v2Gkr4Deg9Eval (EF3.add sHat0 u0) (m2v2DecodeEF3Slice P.L0.deg9Poly 0 9) r9
    let remAfterDeg9 := m2v2Gkr4Deg5Polys P.L0.deg5Rounds ++ P.L0.bnd ++
      m2v2Gkr4LayerBytes P.L1 ++ m2v2Gkr4LayerBytes P.L2 ++ m2v2Gkr4LayerBytes P.L3 ++
      m2v2Gkr4LayerBytes P.L4 ++ m2v2Gkr4LayerBytes P.L5
    RunsTo (2344 + 47 * (P.k0_0 + P.k0_1 + P.k0_2 + P.L0.k9 + 4))
      { ops := m2v2B3FnOps_19, ip := 0, codeSep := cs,
        stack := eta24 :: m2v2Gkr4ProofBytes P :: stIn :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B3FnOps_19, ip := 120, codeSep := cs,
        stack := encodeScriptNum (pack17 r9) :: encodeScriptNum (pack17 cl9) :: st9 :: remAfterDeg9 ::
                 encodeScriptNum (pack17 eta) :: encodeScriptNum (pack17 u0) ::
                 encodeScriptNum (pack17 mu0) :: m2v2Pack51EF3List [r00, r01] ::
                 ByteArray.empty :: ByteArray.empty :: ByteArray.empty ::
                 encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  -- Function lookups
  have hlk0 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_46
  have hlk1 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_47
  have hlk4 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_50
  have hlk9 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_55
  have hlk32 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_64
  have hlk11 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_0
  have hlk15 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_14
  have hlk3b := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_11
  have hlk3c := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_13
  have hlk3d := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_17
  have hlk3e := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_3
  -- Named slices of `m2v2Gkr4ProofBytes P`
  let restL15 := m2v2Gkr4LayerBytes P.L1 ++ m2v2Gkr4LayerBytes P.L2 ++ m2v2Gkr4LayerBytes P.L3 ++
    m2v2Gkr4LayerBytes P.L4 ++ m2v2Gkr4LayerBytes P.L5
  let tailDeg5 := m2v2Gkr4Deg5Polys P.L0.deg5Rounds ++ P.L0.bnd ++ restL15
  let tailAfterU0 := P.L0.deg9Poly ++ tailDeg5
  let tailAfterInv := P.L0.u24 ++ tailAfterU0
  let tailAfterW0 := P.invDen0 ++ tailAfterInv
  have hProofEq : m2v2Gkr4ProofBytes P = P.w0 ++ tailAfterW0 := by
    simp only [m2v2Gkr4ProofBytes, m2v2Gkr4LayerBytes, tailAfterW0, tailAfterInv, tailAfterU0, tailDeg5, restL15, b3_ba_append_assoc]
  have hSpW0L : (m2v2Gkr4ProofBytes P).extract 0 192 = P.w0 := by
    rw [hProofEq, ← hw0Sz]; exact m2v2_ba_extract_append_left _ _
  have hSpW0R : (m2v2Gkr4ProofBytes P).extract 192 (m2v2Gkr4ProofBytes P).size = tailAfterW0 := by
    rw [hProofEq, ← hw0Sz]; exact m2v2_ba_extract_append_right _ _
  have hSpInvL : tailAfterW0.extract 0 24 = P.invDen0 := by
    change (P.invDen0 ++ tailAfterInv).extract 0 24 = P.invDen0
    rw [← hinvSz]; exact m2v2_ba_extract_append_left _ _
  have hSpInvR : tailAfterW0.extract 24 tailAfterW0.size = tailAfterInv := by
    change (P.invDen0 ++ tailAfterInv).extract 24 (P.invDen0 ++ tailAfterInv).size = tailAfterInv
    rw [← hinvSz]; exact m2v2_ba_extract_append_right _ _
  have hSpU0L : tailAfterInv.extract 0 24 = P.L0.u24 := by
    change (P.L0.u24 ++ tailAfterU0).extract 0 24 = P.L0.u24
    rw [← hu0Sz]; exact m2v2_ba_extract_append_left _ _
  have hSpU0R : tailAfterInv.extract 24 tailAfterInv.size = tailAfterU0 := by
    change (P.L0.u24 ++ tailAfterU0).extract 24 (P.L0.u24 ++ tailAfterU0).size = tailAfterU0
    rw [← hu0Sz]; exact m2v2_ba_extract_append_right _ _
  have hSpD9L : tailAfterU0.extract 0 216 = P.L0.deg9Poly := by
    change (P.L0.deg9Poly ++ tailDeg5).extract 0 216 = P.L0.deg9Poly
    rw [← hd90Sz]; exact m2v2_ba_extract_append_left _ _
  have hSpD9R : tailAfterU0.extract 216 tailAfterU0.size = tailDeg5 := by
    change (P.L0.deg9Poly ++ tailDeg5).extract 216 (P.L0.deg9Poly ++ tailDeg5).size = tailDeg5
    rw [← hd90Sz]; exact m2v2_ba_extract_append_right _ _
  -- w0 unpacking list equality
  have hW0Can : ∀ i < 8, ((m2v2DecodeEF3Slice P.w0 0 8).getD i EF3.zero).canonical := fun i hi => by
    rw [b3_decode_ef3_slice_getD P.w0 8 i hi]; exact hw0Can i hi
  have hW0List : (m2v2DecodeEF3Slice P.w0 0 8).reverse.map (fun e => encodeScriptNum (pack17 e)) =
      [encodeScriptNum (pack17 ((m2v2DecodeEF3Slice P.w0 0 8).getD 7 EF3.zero)),
       encodeScriptNum (pack17 ((m2v2DecodeEF3Slice P.w0 0 8).getD 6 EF3.zero)),
       encodeScriptNum (pack17 ((m2v2DecodeEF3Slice P.w0 0 8).getD 5 EF3.zero)),
       encodeScriptNum (pack17 ((m2v2DecodeEF3Slice P.w0 0 8).getD 4 EF3.zero)),
       encodeScriptNum (pack17 ((m2v2DecodeEF3Slice P.w0 0 8).getD 3 EF3.zero)),
       encodeScriptNum (pack17 ((m2v2DecodeEF3Slice P.w0 0 8).getD 2 EF3.zero)),
       encodeScriptNum (pack17 ((m2v2DecodeEF3Slice P.w0 0 8).getD 1 EF3.zero)),
       encodeScriptNum (pack17 ((m2v2DecodeEF3Slice P.w0 0 8).getD 0 EF3.zero))] := by
    have hGen : ∀ (f : EF3 → ByteArray) (xs : List EF3), xs.length = 8 →
        xs.reverse.map f = [f (xs.getD 7 EF3.zero), f (xs.getD 6 EF3.zero), f (xs.getD 5 EF3.zero),
          f (xs.getD 4 EF3.zero), f (xs.getD 3 EF3.zero), f (xs.getD 2 EF3.zero),
          f (xs.getD 1 EF3.zero), f (xs.getD 0 EF3.zero)] := by
      intro f xs hl
      rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals first | rfl | simp at hl
    exact hGen _ _ (by unfold m2v2DecodeEF3Slice; simp)
  -- Local abbreviations for squeezed elements
  let st0 := obsSpec stIn P.w0
  let r00 := (sqzEfIter P.k0_0 st0).2; let stR0 := (sqzEfIter P.k0_0 st0).1
  let r01 := (sqzEfIter P.k0_1 stR0).2; let stR1 := (sqzEfIter P.k0_1 stR0).1
  let mu0 := (sqzEfIter P.k0_2 stR1).2; let stMu0 := (sqzEfIter P.k0_2 stR1).1
  have hr00C : r00.canonical := sqzEfIter_canonical P.k0_0 st0 hSqz00
  have hr01C : r01.canonical := sqzEfIter_canonical P.k0_1 stR0 hSqz01
  have hmu0C : mu0.canonical := sqzEfIter_canonical P.k0_2 stR1 hSqz02
  have hr00_51 := b3_pack17_fits51 r00 hr00C
  have hr01_51 := b3_pack17_fits51 r01 hr01C
  let w0s := m2v2DecodeEF3Slice P.w0 0 8
  let w0p := [w0s.getD 0 EF3.zero, w0s.getD 2 EF3.zero, w0s.getD 4 EF3.zero, w0s.getD 6 EF3.zero]
  let w0q := [w0s.getD 1 EF3.zero, w0s.getD 3 EF3.zero, w0s.getD 5 EF3.zero, w0s.getD 7 EF3.zero]
  let sHat0 := EF3.add (m2v2Dot4 (m2v2EvalEq2 r00 r01) w0p) (EF3.mul (m2v2Dot4 (m2v2EvalEq2 r00 r01) w0q) mu0)
  let u0 := decodeEF3_24 P.L0.u24
  have hsHat0C : sHat0.canonical := sc_ef3_add_canon _ _
  have hSumB := sc_packedBound_add (pack17_packedBound sHat0 hsHat0C) (pack17_packedBound u0 hu0C)
  have h2le : PNat + PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have hfSum : FitsNum (pack17 sHat0 + pack17 u0) := packedBound_fitsNum h2le hSumB
  have hSumU : unpack17 (pack17 sHat0 + pack17 u0) = EF3.add sHat0 u0 := by
    rw [m2v2_unpack17_add (pack17_packedBound sHat0 hsHat0C) (pack17_packedBound u0 hu0C) (by unfold PNat; decide),
        sc_unpack17_pack17 hsHat0C, sc_unpack17_pack17 hu0C]
  have hSZ : m2v2B3FnOps_19.size = 228 := m2v2B3FnOps_19_size
  -- Ops 0..120
  apply rt_cast_cost (b3_cost_p1 P.k0_0 P.k0_1 P.k0_2 P.L0.k9)
  -- 0..5: 1 PICK SIZE NIP 7272 NUMEQUALVERIFY
  apply rt_smallInt 1 hact (by rw [hSZ]; decide) (b3Fn19_op_c0 0 (by decide))
  apply rt_pick hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 1 (by decide)) (fitsNum_small 1 (by decide)) rfl
  apply rt_size hact (by rw [hSZ]; decide) (b3Fn19_op_c0 2 (by decide))
  apply rt_nip hact (by rw [hSZ]; decide) (b3Fn19_op_c0 3 (by decide))
  apply rt_push (.direct 2) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 4 (by decide)) (by decide) (by decide); rw [b3_enc_7272]
  have hProofDataSz : (m2v2Gkr4ProofBytes P).data.size = 7272 := hProofSz
  apply rt_numEqVerify hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 5 (by decide))
    (fitsNum_small _ (by rw [hProofDataSz]; decide)) (fitsNum_small 7272 (by decide)) (by rw [hProofDataSz])
  -- 6..7: 4 INVOKE (UNP_EF_PK17 eta24)
  apply rt_smallInt 4 hact (by rw [hSZ]; decide) (b3Fn19_op_c0 6 (by decide))
  rw [m2v2_enc_small 4 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hact (by rw [hSZ]; decide) (b3Fn19_op_c0 7 (by decide)) hlk4 decode_m2v2FnBody_50
    ⟨hcfg, rfl, rfl, rfl, eta24, _, heta24Sz, hetaC, rfl, rfl⟩
  -- 8..12: 0, 1, 0, 0, 0
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 8 (by decide)) (by decide) (by decide)
  apply rt_smallInt 1 hact (by rw [hSZ]; decide) (b3Fn19_op_c0 9 (by decide))
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 10 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 11 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 12 (by decide)) (by decide) (by decide)
  -- 13..18: 6 ROLL 192 SPLIT 24 SPLIT
  apply rt_smallInt 6 hact (by rw [hSZ]; decide) (b3Fn19_op_c0 13 (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 14 (by decide)) (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 2) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 15 (by decide)) (by decide) (by decide); rw [b3_enc_192]
  apply rt_split hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 16 (by decide)) (fitsNum_small 192 (by decide)) (by rw [hProofSz]; decide)
  rw [hSpW0L, hSpW0R]
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 17 (by decide)) (by decide) (by decide); rw [b3_enc_24]
  apply rt_split hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 18 (by decide)) (fitsNum_small 24 (by decide))
    (by change (P.invDen0 ++ tailAfterInv).size ≥ 24; rw [m2v2_ba_size_append, hinvSz]; omega)
  rw [hSpInvL, hSpInvR]
  -- 19..24: 9 ROLL 3 PICK 9 INVOKE (OBS stIn w0)
  apply rt_smallInt 9 hact (by rw [hSZ]; decide) (b3Fn19_op_c0 19 (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 20 (by decide)) (fitsNum_small 9 (by decide)) rfl
  apply rt_smallInt 3 hact (by rw [hSZ]; decide) (b3Fn19_op_c0 21 (by decide))
  apply rt_pick hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 22 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 9 hact (by rw [hSZ]; decide) (b3Fn19_op_c0 23 (by decide))
  rw [m2v2_enc_small 9 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn55_OBS hact (by rw [hSZ]; decide) (b3Fn19_op_c0 24 (by decide)) hlk9 decode_m2v2FnBody_55
    ⟨hcfg, rfl, rfl, rfl, P.w0, stIn, _, by rw [hw0Sz, hstInSz]; decide, rfl, rfl⟩
  -- 25..30: 3 ROLL 0x3c INVOKE (UNPACK_24_LIST 8 w0) 0x3b INVOKE (COMBINE_4FRAC)
  apply rt_smallInt 3 hact (by rw [hSZ]; decide) (b3Fn19_op_c0 25 (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 26 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 27 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b3Fn13_UNPACK_24_LIST hact (by rw [hSZ]; decide) (b3Fn19_op_c0 28 (by decide)) hlk3c decode_m2v2B3FnBody_13
    ⟨hcfg, htbl, rfl, rfl, 8, P.w0, _, by decide, hw0Sz, by rw [hw0Sz]; decide, rfl, hw0Can, rfl, rfl⟩
  rw [hW0List]; simp only [List.cons_append, List.nil_append]
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 29 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b3Fn11_COMBINE_4FRAC hact (by rw [hSZ]; decide) (b3Fn19_op_c0 30 (by decide)) hlk3b decode_m2v2B3FnBody_11
    ⟨hcfg, htbl, rfl, rfl, rfl,
     w0s.getD 0 EF3.zero, w0s.getD 1 EF3.zero, w0s.getD 2 EF3.zero, w0s.getD 3 EF3.zero,
     w0s.getD 4 EF3.zero, w0s.getD 5 EF3.zero, w0s.getD 6 EF3.zero, w0s.getD 7 EF3.zero, _,
     hW0Can 0 (by decide), hW0Can 1 (by decide), hW0Can 2 (by decide), hW0Can 3 (by decide),
     hW0Can 4 (by decide), hW0Can 5 (by decide), hW0Can 6 (by decide), hW0Can 7 (by decide), rfl, rfl⟩
  -- 31..33: SWAP 0 NUMEQUALVERIFY (c4P = 0)
  apply rt_swap hact (by rw [hSZ]; decide) (b3Fn19_op_c0 31 (by decide))
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 32 (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_numEqVerify hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 33 (by decide))
    (b3_pack17_fits _ (sc_ef3_add_canon _ _)) (fitsNum_small 0 (by decide))
    ((congrArg pack17 hc4P).trans b3_pack17_zero)
  -- 34..41: 11 ROLL 4 INVOKE 0 INVOKE 1 NUMEQUALVERIFY (c4Q * invDen0 = 1)
  apply rt_smallInt 11 hact (by rw [hSZ]; decide) (b3Fn19_op_c0 34 (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 35 (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 4 hact (by rw [hSZ]; decide) (b3Fn19_op_c0 36 (by decide))
  rw [m2v2_enc_small 4 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hact (by rw [hSZ]; decide) (b3Fn19_op_c0 37 (by decide)) hlk4 decode_m2v2FnBody_50
    ⟨hcfg, rfl, rfl, rfl, P.invDen0, _, hinvSz, hinvC, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c0 38 (by decide)) (by decide) (by decide)
  have hc4qC : (m2v2Combine4Frac w0p w0q).2.canonical := sc_ef3_mul_canon _ _
  apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by rw [hSZ]; decide) (b3Fn19_op_c0 39 (by decide)) hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 (m2v2Combine4Frac w0p w0q).2, pack17 (decodeEF3_24 P.invDen0), _,
     by decide, by decide, by decide, pack17_packedBound _ hc4qC, pack17_packedBound _ hinvC, rfl,
     by rw [sc_unpack17_pack17 hc4qC, sc_unpack17_pack17 hinvC]⟩
  apply rt_smallInt 1 hact (by rw [hSZ]; decide) (b3Fn19_op_c1 40 (by decide) (by decide))
  apply rt_numEqVerify hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 41 (by decide) (by decide))
    (b3_pack17_fits _ (sc_ef3_mul_canon _ _)) (fitsNum_small 1 (by decide))
    ((congrArg pack17 hc4Q).trans b3_pack17_one)
  -- 42..60: 8 ROLL SQZ(r00) 0 PICK 51 NUM2BIN ROT SQZ(r01) 0 PICK 51 NUM2BIN 3 ROLL SWAP CAT
  apply rt_smallInt 8 hact (by rw [hSZ]; decide) (b3Fn19_op_c1 42 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 43 (by decide) (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 44 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn64_SQZ_EF_PK17 hact (by rw [hSZ]; decide) (b3Fn19_op_c1 45 (by decide) (by decide)) hlk32 decode_m2v2FnBody_64
    ⟨hcfg, rfl, rfl, P.k0_0, st0, _, sha256_size _, hSqz00, rfl, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 46 (by decide) (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_pick hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 47 (by decide) (by decide)) (fitsNum_small 0 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 48 (by decide) (by decide)) (by decide) (by decide); rw [b3_enc_51]
  apply rt_num2bin hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 49 (by decide) (by decide)) (fitsNum_small 51 (by decide)) (by decide) (b3_pack17_fits r00 hr00C) hr00_51.2.1
  apply rt_rot hact (by rw [hSZ]; decide) (b3Fn19_op_c1 50 (by decide) (by decide))
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 51 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn64_SQZ_EF_PK17 hact (by rw [hSZ]; decide) (b3Fn19_op_c1 52 (by decide) (by decide)) hlk32 decode_m2v2FnBody_64
    ⟨hcfg, rfl, rfl, P.k0_1, stR0, _, b3_sqzEfIter_size _ _, hSqz01, rfl, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 53 (by decide) (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_pick hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 54 (by decide) (by decide)) (fitsNum_small 0 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 55 (by decide) (by decide)) (by decide) (by decide); rw [b3_enc_51]
  apply rt_num2bin hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 56 (by decide) (by decide)) (fitsNum_small 51 (by decide)) (by decide) (b3_pack17_fits r01 hr01C) hr01_51.2.1
  apply rt_smallInt 3 hact (by rw [hSZ]; decide) (b3Fn19_op_c1 57 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 58 (by decide) (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_swap hact (by rw [hSZ]; decide) (b3Fn19_op_c1 59 (by decide) (by decide))
  apply rt_cat hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 60 (by decide) (by decide))
    (by change (m2v2Pack51EF3 r00 ++ m2v2Pack51EF3 r01).size ≤ 10000; rw [m2v2_ba_size_append, hr00_51.2.2.1, hr01_51.2.2.1]; decide)
  rw [b3_pack51_concat_2 r00 r01]
  -- 61..82: 11 ROLL x 9, 10 ROLL, 15 INVOKE (DOT4_PQ)
  apply rt_smallInt 11 hact (by rw [hSZ]; decide) (b3Fn19_op_c1 61 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 62 (by decide) (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 11 hact (by rw [hSZ]; decide) (b3Fn19_op_c1 63 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 64 (by decide) (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 11 hact (by rw [hSZ]; decide) (b3Fn19_op_c1 65 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 66 (by decide) (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 11 hact (by rw [hSZ]; decide) (b3Fn19_op_c1 67 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 68 (by decide) (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 11 hact (by rw [hSZ]; decide) (b3Fn19_op_c1 69 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 70 (by decide) (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 11 hact (by rw [hSZ]; decide) (b3Fn19_op_c1 71 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 72 (by decide) (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 11 hact (by rw [hSZ]; decide) (b3Fn19_op_c1 73 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 74 (by decide) (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 11 hact (by rw [hSZ]; decide) (b3Fn19_op_c1 75 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 76 (by decide) (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 11 hact (by rw [hSZ]; decide) (b3Fn19_op_c1 77 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c1 78 (by decide) (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 10 hact (by rw [hSZ]; decide) (b3Fn19_op_c1 79 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c2 80 (by decide) (by decide)) (fitsNum_small 10 (by decide)) rfl
  apply rt_smallInt 15 hact (by rw [hSZ]; decide) (b3Fn19_op_c2 81 (by decide) (by decide))
  rw [m2v2_enc_small 15 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn14_DOT4_PQ hact (by rw [hSZ]; decide) (b3Fn19_op_c2 82 (by decide) (by decide)) hlk15 decode_m2v2B3FnBody_14
    ⟨hcfg, htbl, rfl, rfl, rfl,
     w0s.getD 0 EF3.zero, w0s.getD 1 EF3.zero, w0s.getD 2 EF3.zero, w0s.getD 3 EF3.zero,
     w0s.getD 4 EF3.zero, w0s.getD 5 EF3.zero, w0s.getD 6 EF3.zero, w0s.getD 7 EF3.zero,
     r00, r01, _,
     hW0Can 0 (by decide), hW0Can 1 (by decide), hW0Can 2 (by decide), hW0Can 3 (by decide),
     hW0Can 4 (by decide), hW0Can 5 (by decide), hW0Can 6 (by decide), hW0Can 7 (by decide),
     hr00C, hr01C, rfl, rfl⟩
  -- 83..93: 3 ROLL SQZ(mu0) 3 ROLL 3 ROLL 2 11 INVOKE (FMA_PICK -> sHat0)
  apply rt_smallInt 3 hact (by rw [hSZ]; decide) (b3Fn19_op_c2 83 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c2 84 (by decide) (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c2 85 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn64_SQZ_EF_PK17 hact (by rw [hSZ]; decide) (b3Fn19_op_c2 86 (by decide) (by decide)) hlk32 decode_m2v2FnBody_64
    ⟨hcfg, rfl, rfl, P.k0_2, stR1, _, b3_sqzEfIter_size _ _, hSqz02, rfl, rfl, rfl⟩
  apply rt_smallInt 3 hact (by rw [hSZ]; decide) (b3Fn19_op_c2 87 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c2 88 (by decide) (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 3 hact (by rw [hSZ]; decide) (b3Fn19_op_c2 89 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c2 90 (by decide) (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 2 hact (by rw [hSZ]; decide) (b3Fn19_op_c2 91 (by decide) (by decide))
  apply rt_smallInt 11 hact (by rw [hSZ]; decide) (b3Fn19_op_c2 92 (by decide) (by decide))
  rw [m2v2_enc_small 11 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn0_FMA_PICK hact (by rw [hSZ]; decide) (b3Fn19_op_c2 93 (by decide) (by decide)) hlk11 decode_m2v2B3FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, 2, m2v2Dot4 (m2v2EvalEq2 r00 r01) w0q, m2v2Dot4 (m2v2EvalEq2 r00 r01) w0p, mu0, _,
     fitsNum_small 2 (by decide), sc_ef3_add_canon _ _, sc_ef3_add_canon _ _, hmu0C, rfl, rfl, rfl⟩
  -- 94..100: 4 ROLL 24 SPLIT 4 0x3e INVOKE (LAYER_U u0)
  apply rt_smallInt 4 hact (by rw [hSZ]; decide) (b3Fn19_op_c2 94 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c2 95 (by decide) (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c2 96 (by decide) (by decide)) (by decide) (by decide); rw [b3_enc_24]
  apply rt_split hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c2 97 (by decide) (by decide)) (fitsNum_small 24 (by decide))
    (by change (P.L0.u24 ++ tailAfterU0).size ≥ 24; rw [m2v2_ba_size_append, hu0Sz]; omega)
  rw [hSpU0L, hSpU0R]
  apply rt_smallInt 4 hact (by rw [hSZ]; decide) (b3Fn19_op_c2 98 (by decide) (by decide))
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c2 99 (by decide) (by decide)) (by decide) (by decide)
  rw [show encodeScriptNum (Int.ofNat 1) = encodeScriptNum (pack17 EF3.one) from by rw [b3_pack17_one]; rfl,
      show encodeScriptNum 0 :: encodeScriptNum (pack17 (decodeEF3_24 eta24)) :: rest =
           encodeScriptNum (pack17 EF3.zero) :: encodeScriptNum (pack17 (decodeEF3_24 eta24)) :: rest from by rw [b3_pack17_zero]]
  apply rt_invoke cert_m2v2_b3Fn3_LAYER_U hact (by rw [hSZ]; decide) (b3Fn19_op_c2 100 (by decide) (by decide)) hlk3e decode_m2v2B3FnBody_3
    ⟨hcfg, htbl, rfl, rfl, rfl, 4, stMu0, tailAfterU0, P.L0.u24,
     encodeScriptNum (pack17 sHat0), encodeScriptNum (pack17 mu0), m2v2Pack51EF3List [r00, r01],
     encodeScriptNum 0, encodeScriptNum 0, encodeScriptNum 0, EF3.one, EF3.zero, decodeEF3_24 eta24, _, rest,
     by decide, b3_sqzEfIter_size _ _, hu0Sz, hu0C, b3_ef3_one_canon, b3_ef3_zero_canon, hetaC, rfl, rfl, rfl⟩
  rw [b3_ef3_one_mul hetaC, b3_ef3_mul_one hu0C, b3_ef3_zero_add hu0C]
  -- 101..107: 5 ROLL 3 ROLL ADD 1 INVOKE (sHat0 + u0)
  apply rt_smallInt 5 hact (by rw [hSZ]; decide) (b3Fn19_op_c2 101 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c2 102 (by decide) (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 3 hact (by rw [hSZ]; decide) (b3Fn19_op_c2 103 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c2 104 (by decide) (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_add hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c2 105 (by decide) (by decide))
    (b3_pack17_fits sHat0 hsHat0C) (b3_pack17_fits u0 hu0C) hfSum
  apply rt_smallInt 1 hact (by rw [hSZ]; decide) (b3Fn19_op_c2 106 (by decide) (by decide))
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by rw [hSZ]; decide) (b3Fn19_op_c2 107 (by decide) (by decide)) hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, pack17 sHat0 + pack17 u0, _, sc_packedBound_mono h2le hSumB, rfl, by rw [hSumU]⟩
  -- 108..119: 4 ROLL 216 SPLIT 5 ROLL 3 ROLL 3 ROLL 0x3d INVOKE (SC_DEG9_ROUND Layer 0)
  apply rt_smallInt 4 hact (by rw [hSZ]; decide) (b3Fn19_op_c2 108 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c2 109 (by decide) (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_push (.direct 2) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c2 110 (by decide) (by decide)) (by decide) (by decide); rw [b3_enc_216']
  apply rt_split hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c2 111 (by decide) (by decide)) (fitsNum_small 216 (by decide))
    (by change (P.L0.deg9Poly ++ tailDeg5).size ≥ 216; rw [m2v2_ba_size_append, hd90Sz]; omega)
  rw [hSpD9L, hSpD9R]
  apply rt_smallInt 5 hact (by rw [hSZ]; decide) (b3Fn19_op_c2 112 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c2 113 (by decide) (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 3 hact (by rw [hSZ]; decide) (b3Fn19_op_c2 114 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c2 115 (by decide) (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 3 hact (by rw [hSZ]; decide) (b3Fn19_op_c2 116 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c2 117 (by decide) (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c2 118 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b3Fn17_SC_DEG9_ROUND hact (by rw [hSZ]; decide) (b3Fn19_op_c2 119 (by decide) (by decide)) hlk3d decode_m2v2B3FnBody_17
    ⟨hcfg, htbl, rfl, rfl, P.L0.k9, P.L0.deg9Poly, obsSpec stMu0 P.L0.u24, EF3.add sHat0 u0, _,
     sha256_size _, hd90Sz, sc_ef3_add_canon _ _, hd90Can, hSqz90, rfl, rfl, rfl⟩
  have hTailEq : tailDeg5 = m2v2Gkr4Deg5Polys P.L0.deg5Rounds ++ P.L0.bnd ++ m2v2Gkr4LayerBytes P.L1 ++
      m2v2Gkr4LayerBytes P.L2 ++ m2v2Gkr4LayerBytes P.L3 ++ m2v2Gkr4LayerBytes P.L4 ++ m2v2Gkr4LayerBytes P.L5 := by
    simp only [tailDeg5, restL15, b3_ba_append_assoc]
  rw [hTailEq, show encodeScriptNum 0 = ByteArray.empty from rfl]
  exact runsTo_refl _

/-- Helper for one middle-layer `b3Fn2` (`0x0d`, 3 ops in `b3Fn19`: `PUSH(len), OP_13, OP_INVOKE`). -/
private theorem b3Fn19_middle_layer {m mNext : Nat} (tx : Tx) (idx cs ip0 : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Blob3Table fn)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt rest : List ByteArray) (eta : EF3) (hetaC : eta.canonical)
    (S : WhirM2V2Gkr4State) (L : WhirM2V2Gkr4Layer m) (Lnext : WhirM2V2Gkr4Layer mNext) (afterNext : ByteArray)
    (lenBytes : ByteArray) (hlenBytes : lenBytes = encodeScriptNum (Int.ofNat (120 * m)))
    (hip0 : ip0 < m2v2B3FnOps_19.size) (hop0 : m2v2B3FnOps_19[ip0]'hip0 = .push (.direct 2) lenBytes)
    (hip1 : ip0 + 1 < m2v2B3FnOps_19.size) (hop1 : m2v2B3FnOps_19[ip0 + 1]'hip1 = .opSmallInt 13)
    (hip2 : ip0 + 2 < m2v2B3FnOps_19.size) (hop2 : m2v2B3FnOps_19[ip0 + 2]'hip2 = .opInvoke)
    (hLenSz : lenBytes.size = 2) (hMinPush : isMinimalPush (.direct 2) lenBytes = true)
    (hm1 : m ≥ 1) (hmMax : m ≤ 10)
    (hSCan : S.st.size = 32 ∧ S.rCur.length = m + 1 ∧ (∀ e ∈ S.rCur, e.canonical) ∧
             S.muCur.canonical ∧ S.sHat.canonical ∧ S.etaPow.canonical ∧ S.gkrAcc.canonical ∧
             (∀ e ∈ S.rPr, e.canonical) ∧ (∀ e ∈ S.sPa, e.canonical) ∧ (∀ e ∈ S.muN, e.canonical) ∧
             S.rPr.length ≤ 30 ∧ S.sPa.length ≤ 10 ∧ S.muN.length ≤ 5)
    (hValL : (m2v2Gkr4LayerEval eta S L).1)
    (hValNext : (m2v2Gkr4LayerEval eta (m2v2Gkr4LayerEval eta S L).2.1 Lnext).1) :
    let u := decodeEF3_24 L.u24
    let stU := obsSpec S.st L.u24
    let stObs9 := Sha256.sha256 (stU ++ ByteArray.mk #[0x00] ++ L.deg9Poly)
    let st9 := (sqzEfIter L.k9 stObs9).1; let r9 := (sqzEfIter L.k9 stObs9).2
    let cl9 := m2v2Gkr4Deg9Eval (EF3.add S.sHat u) (m2v2DecodeEF3Slice L.deg9Poly 0 9) r9
    let S' := (m2v2Gkr4LayerEval eta S L).2.1
    let uN := decodeEF3_24 Lnext.u24
    let stUN := obsSpec S'.st Lnext.u24
    let stObs9N := Sha256.sha256 (stUN ++ ByteArray.mk #[0x00] ++ Lnext.deg9Poly)
    let st9N := (sqzEfIter Lnext.k9 stObs9N).1; let r9N := (sqzEfIter Lnext.k9 stObs9N).2
    let cl9N := m2v2Gkr4Deg9Eval (EF3.add S'.sHat uN) (m2v2DecodeEF3Slice Lnext.deg9Poly 0 9) r9N
    let cDeg5 := (m2v2Gkr4LayerEval eta S L).2.2.2.2.2.2.2.2.2.2.2
    let proofIn := m2v2Gkr4Deg5Polys L.deg5Rounds ++ L.bnd ++ m2v2Gkr4LayerBytes Lnext ++ afterNext
    let proofOut := m2v2Gkr4Deg5Polys Lnext.deg5Rounds ++ Lnext.bnd ++ afterNext
    RunsTo (2512 + cDeg5 + 101 * (m + 1) + 47 * (L.k0 + L.k1 + L.k2 + Lnext.k9 + 4))
      { ops := m2v2B3FnOps_19, ip := ip0, codeSep := cs,
        stack := proofIn :: encodeScriptNum (pack17 r9) :: encodeScriptNum (pack17 cl9) :: st9 ::
                 encodeScriptNum (pack17 (EF3.mul S.etaPow eta)) ::
                 encodeScriptNum (pack17 (EF3.add S.gkrAcc (EF3.mul u S.etaPow))) ::
                 m2v2Pack51EF3List S.rCur :: m2v2Pack51EF3List S.muN :: m2v2Pack51EF3List S.sPa ::
                 m2v2Pack51EF3List S.rPr :: encodeScriptNum (pack17 S.muCur) :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B3FnOps_19, ip := ip0 + 3, codeSep := cs,
        stack := proofOut :: encodeScriptNum (pack17 r9N) :: encodeScriptNum (pack17 cl9N) :: st9N ::
                 encodeScriptNum (pack17 (EF3.mul S'.etaPow eta)) ::
                 encodeScriptNum (pack17 (EF3.add S'.gkrAcc (EF3.mul uN S'.etaPow))) ::
                 m2v2Pack51EF3List S'.rCur :: m2v2Pack51EF3List S'.muN :: m2v2Pack51EF3List S'.sPa ::
                 m2v2Pack51EF3List S'.rPr :: encodeScriptNum (pack17 S'.muCur) :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  rcases hSCan with ⟨hStSz, hrCurLen, hrCurC, hmuCurC, _, hepC, haccC, hrPrC, hsPaC, hmuNC, hrPrL, hsPaL, hmuNL⟩
  rcases hValL with ⟨_, _, hLlen, hLbndSz, _, _, hSqz9, hValDeg5, hLbndCan, hChkL, hS0, hS1, hS2⟩
  rcases hValNext with ⟨huNSz, hd9NSz, _, _, huNC, hd9NCan, hSqz9N, _, _, _, _, _, _⟩
  have hlk0d := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_2
  let proofTail := m2v2Gkr4LayerBytes Lnext ++ afterNext
  have hTailEq : proofTail = Lnext.u24 ++ Lnext.deg9Poly ++ (m2v2Gkr4Deg5Polys Lnext.deg5Rounds ++ Lnext.bnd ++ afterNext) := by
    unfold proofTail m2v2Gkr4LayerBytes; repeat rw [b3_ba_append_assoc]
  have hTailSz : 240 ≤ proofTail.size := by
    rw [hTailEq, m2v2_ba_size_append, m2v2_ba_size_append, huNSz, hd9NSz]; omega
  have hExU : proofTail.extract 0 24 = Lnext.u24 := by
    rw [hTailEq, b3_ba_append_assoc, ← huNSz]; exact m2v2_ba_extract_append_left _ _
  have hExD9 : proofTail.extract 24 240 = Lnext.deg9Poly := by
    let pRest := m2v2Gkr4Deg5Polys Lnext.deg5Rounds ++ Lnext.bnd ++ afterNext
    have hTailEq' : proofTail = Lnext.u24 ++ (Lnext.deg9Poly ++ pRest) := by
      rw [hTailEq, b3_ba_append_assoc]
    have h1 := m2v2_ba_extract_shift proofTail 24 (proofTail.size - 24) 0 216 (by omega) (by omega) (by omega)
    have hr : proofTail.extract 24 (24 + (proofTail.size - 24)) = Lnext.deg9Poly ++ pRest := by
      rw [show 24 + (proofTail.size - 24) = proofTail.size by omega, hTailEq', ← huNSz]
      exact m2v2_ba_extract_append_right _ _
    rw [hr] at h1
    have h2 : (Lnext.deg9Poly ++ pRest).extract 0 216 = Lnext.deg9Poly := by
      rw [← hd9NSz]; exact m2v2_ba_extract_append_left _ _
    rw [h2] at h1
    exact h1.symm
  have hExRem : proofTail.extract 240 proofTail.size = m2v2Gkr4Deg5Polys Lnext.deg5Rounds ++ Lnext.bnd ++ afterNext := by
    have h240 : (Lnext.u24 ++ Lnext.deg9Poly).size = 240 := by rw [m2v2_ba_size_append, huNSz, hd9NSz]
    rw [hTailEq, ← h240]; exact m2v2_ba_extract_append_right _ _
  have hrPrSz := m2v2Pack51EF3List_size S.rPr hrPrC
  have hsPaSz := m2v2Pack51EF3List_size S.sPa hsPaC
  have hmuNSz := m2v2Pack51EF3List_size S.muN hmuNC
  have hProofAssoc : m2v2Gkr4Deg5Polys L.deg5Rounds ++ L.bnd ++ m2v2Gkr4LayerBytes Lnext ++ afterNext =
      m2v2Gkr4Deg5Polys L.deg5Rounds ++ L.bnd ++ proofTail := by
    unfold proofTail; rw [b3_ba_append_assoc]
  apply rt_cast_cost (by omega :
    1+(1+((1+(2509 + (m2v2Gkr4LayerEval eta S L).2.2.2.2.2.2.2.2.2.2.2 + 101 * S.rCur.length +
      47 * (L.k0 + L.k1 + L.k2 + Lnext.k9 + 4)))+0)) =
    2512 + (m2v2Gkr4LayerEval eta S L).2.2.2.2.2.2.2.2.2.2.2 + 101 * (m + 1) + 47 * (L.k0 + L.k1 + L.k2 + Lnext.k9 + 4))
  apply rt_push (.direct 2) _ hcfg hact hip0 hop0 hMinPush
    (by change lenBytes.size ≤ 10000; rw [hLenSz]; decide)
  rw [hlenBytes]
  apply rt_smallInt 13 hact hip1 hop1
  rw [m2v2_enc_small 13 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn2_LAYER_FULL hact hip2 hop2 hlk0d decode_m2v2B3FnBody_2
    ⟨hcfg, htbl, rfl, rfl, L.k0, L.k1, L.k2, Lnext.k9, L.deg5Rounds,
     m2v2Gkr4Deg5Polys L.deg5Rounds ++ L.bnd ++ m2v2Gkr4LayerBytes Lnext ++ afterNext, L.bnd, proofTail,
     (sqzEfIter L.k9 (Sha256.sha256 (obsSpec S.st L.u24 ++ ByteArray.mk #[0x00] ++ L.deg9Poly))).1,
     m2v2Pack51EF3List S.rPr, m2v2Pack51EF3List S.sPa, m2v2Pack51EF3List S.muN,
     (sqzEfIter L.k9 (Sha256.sha256 (obsSpec S.st L.u24 ++ ByteArray.mk #[0x00] ++ L.deg9Poly))).2,
     m2v2Gkr4Deg9Eval (EF3.add S.sHat (decodeEF3_24 L.u24)) (m2v2DecodeEF3Slice L.deg9Poly 0 9)
       (sqzEfIter L.k9 (Sha256.sha256 (obsSpec S.st L.u24 ++ ByteArray.mk #[0x00] ++ L.deg9Poly))).2,
     EF3.mul S.etaPow eta, EF3.add S.gkrAcc (EF3.mul (decodeEF3_24 L.u24) S.etaPow), S.muCur, eta, S.rCur, rest,
     by omega, by omega, by omega, by omega, by rw [hrPrSz]; omega, by rw [hsPaSz]; omega, by rw [hmuNSz]; omega,
     by omega, hTailSz, b3_sqzEfIter_size _ _, hLbndSz, hProofAssoc,
     sqzEfIter_canonical _ _ hSqz9, sc_ef3_add_canon _ _, sc_ef3_mul_canon _ _, sc_ef3_add_canon _ _, hmuCurC, hetaC,
     hrCurC, hValDeg5, hLbndCan, hChkL, hS0, hS1, hS2, by rw [hExU]; exact huNC,
     by rw [hExD9]; exact hd9NCan, by rw [hExU, hExD9]; exact hSqz9N, rfl,
     by rw [hLlen], rfl⟩
  have hApp1 : ∀ (xs : List EF3) (a : EF3), m2v2Pack51EF3List (xs ++ [a]) = m2v2Pack51EF3List xs ++ m2v2Pack51EF3 a := fun xs a => by
    rw [m2v2Pack51EF3List_append]; simp only [m2v2Pack51EF3List, b3_ba_append_empty]
  have hApp2 : ∀ (xs : List EF3) (a b : EF3), m2v2Pack51EF3List (xs ++ [a, b]) = m2v2Pack51EF3List xs ++ m2v2Pack51EF3 a ++ m2v2Pack51EF3 b := fun xs a b => by
    rw [m2v2Pack51EF3List_append, ← b3_pack51_concat_2, ← b3_ba_append_assoc]
  simp only [hExU, hExD9, hExRem, m2v2Gkr4LayerEval, hApp1, hApp2, m2v2Pack51EF3List_append, b3_pack51_prepend2]
  exact runsTo_refl _

/-- Helper proving canonical invariants propagate across `m2v2Gkr4LayerEval`. -/
private theorem b3_layer_step_canon {m : Nat} (eta : EF3)
    (S : WhirM2V2Gkr4State) (L : WhirM2V2Gkr4Layer m)
    (hrPrC : ∀ e ∈ S.rPr, e.canonical) (hsPaC : ∀ e ∈ S.sPa, e.canonical) (hmuNC : ∀ e ∈ S.muN, e.canonical)
    (hVal : (m2v2Gkr4LayerEval eta S L).1) :
    let S' := (m2v2Gkr4LayerEval eta S L).2.1
    S'.st.size = 32 ∧ S'.rCur.length = m + 3 ∧ (∀ e ∈ S'.rCur, e.canonical) ∧
    S'.muCur.canonical ∧ S'.sHat.canonical ∧ S'.etaPow.canonical ∧ S'.gkrAcc.canonical ∧
    (∀ e ∈ S'.rPr, e.canonical) ∧ (∀ e ∈ S'.sPa, e.canonical) ∧ (∀ e ∈ S'.muN, e.canonical) ∧
    S'.rPr.length = S.rPr.length + (m + 1) ∧ S'.sPa.length = S.sPa.length + 2 ∧ S'.muN.length = S.muN.length + 1 := by
  rcases hVal with ⟨_, _, hLlen, _, _, _, hSqz9, hVal5, _, _, hS0, hS1, hS2⟩
  have hr9C := sqzEfIter_canonical _ _ hSqz9
  have hD5 := b3_deg5_rounds_props L.deg5Rounds
    (sqzEfIter L.k9 (Sha256.sha256 (obsSpec S.st L.u24 ++ ByteArray.mk #[0x00] ++ L.deg9Poly))).1
    (m2v2Gkr4Deg9Eval (EF3.add S.sHat (decodeEF3_24 L.u24)) (m2v2DecodeEF3Slice L.deg9Poly 0 9)
      (sqzEfIter L.k9 (Sha256.sha256 (obsSpec S.st L.u24 ++ ByteArray.mk #[0x00] ++ L.deg9Poly))).2)
    (b3_sqzEfIter_size L.k9 _) (sc_ef3_add_canon _ _) hVal5
  have hs0C := sqzEfIter_canonical _ _ hS0
  have hs1C := sqzEfIter_canonical _ _ hS1
  have hmuC := sqzEfIter_canonical _ _ hS2
  have hrScC : ∀ e ∈ (sqzEfIter L.k9 _).2 :: (m2v2Gkr4Deg5RoundsSpec _ _ L.deg5Rounds).2.2.1, e.canonical := fun e he => by
    rcases List.mem_cons.mp he with h | he'
    · rw [h]; exact hr9C
    · exact hD5.2.2.2 e he'
  dsimp only [m2v2Gkr4LayerEval]
  refine ⟨b3_sqzEfIter_size _ _, by simp [hD5.2.2.1, hLlen], ?_, hmuC, sc_ef3_add_canon _ _,
    sc_ef3_mul_canon _ _, sc_ef3_add_canon _ _, ?_, ?_, ?_,
    by simp [hD5.2.2.1, hLlen], by simp, by simp⟩
  · intro e he; rcases List.mem_cons.mp he with h | he1
    · rw [h]; exact hs0C
    · rcases List.mem_cons.mp he1 with h | he2
      · rw [h]; exact hs1C
      · exact hrScC e he2
  · intro e he; rcases List.mem_append.mp he with h1 | h2
    · exact hrPrC e h1
    · exact hrScC e h2
  · intro e he; rcases List.mem_append.mp he with h1 | h2
    · exact hsPaC e h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h | h <;> (rw [h]; assumption)
  · intro e he; rcases List.mem_append.mp he with h1 | h2
    · exact hmuNC e h1
    · simp only [List.mem_singleton] at h2; rw [h2]; exact hmuC

set_option maxHeartbeats 800000 in
/-- Phase 2 of `b3Fn19` (`ops 120..146`): executes all 6 GKR4 sumcheck layers (`L0..L5`)
    using `b3Fn5` + `b3Fn4` (L0), `b3Fn2` × 4 (L1..L4), and `b3Fn5` + `b3Fn1` (L5),
    parameterized over abstract intermediate states `S1..S5` to keep unification strictly linear! -/
private theorem b3Fn19_phase2 (tx : Tx) (idx cs : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Blob3Table fn)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt rest : List ByteArray) (eta : EF3) (hetaC : eta.canonical)
    (stMu0 : ByteArray) (r00 r01 mu0 sHat0 : EF3)
    (hr00C : r00.canonical) (hr01C : r01.canonical) (hmu0C : mu0.canonical)
    (P : WhirM2V2Gkr4Proof)
    (S1 S2 S3 S4 S5 : WhirM2V2Gkr4State)
    (hS1 : S1 = (m2v2Gkr4LayerEval eta { st := stMu0, rCur := [r00, r01], muCur := mu0, sHat := sHat0,
                                         etaPow := EF3.one, gkrAcc := EF3.zero, rPr := [], sPa := [], muN := [], cost := 0 } P.L0).2.1)
    (hS2 : S2 = (m2v2Gkr4LayerEval eta S1 P.L1).2.1)
    (hS3 : S3 = (m2v2Gkr4LayerEval eta S2 P.L2).2.1)
    (hS4 : S4 = (m2v2Gkr4LayerEval eta S3 P.L3).2.1)
    (hS5 : S5 = (m2v2Gkr4LayerEval eta S4 P.L4).2.1)
    (hv0 : (m2v2Gkr4LayerEval eta { st := stMu0, rCur := [r00, r01], muCur := mu0, sHat := sHat0,
                                    etaPow := EF3.one, gkrAcc := EF3.zero, rPr := [], sPa := [], muN := [], cost := 0 } P.L0).1)
    (hv1 : (m2v2Gkr4LayerEval eta S1 P.L1).1)
    (hv2 : (m2v2Gkr4LayerEval eta S2 P.L2).1)
    (hv3 : (m2v2Gkr4LayerEval eta S3 P.L3).1)
    (hv4 : (m2v2Gkr4LayerEval eta S4 P.L4).1)
    (hv5 : (m2v2Gkr4LayerEval eta S5 P.L5).1)
    (L5R : Prop × WhirM2V2Gkr4State × (List EF3 × List EF3 × EF3 × EF3 × EF3 × List EF3 × ByteArray × EF3 × EF3 × Nat))
    (hL5R : L5R = m2v2Gkr4LayerEval eta S5 P.L5) :
    let S6 := L5R.2.1
    let bp5 := L5R.2.2.1; let bq5 := L5R.2.2.2.1
    let s50 := L5R.2.2.2.2.1; let s51 := L5R.2.2.2.2.2.1
    let lamLu := L5R.2.2.2.2.2.2.1; let rSc5 := L5R.2.2.2.2.2.2.2.1
    let stAfter := L5R.2.2.2.2.2.2.2.2.1; let accF := L5R.2.2.2.2.2.2.2.2.2.1
    let epF := L5R.2.2.2.2.2.2.2.2.2.2.1
    let u0 := decodeEF3_24 P.L0.u24
    let stU0 := obsSpec stMu0 P.L0.u24
    let stObs9 := Sha256.sha256 (stU0 ++ ByteArray.mk #[0x00] ++ P.L0.deg9Poly)
    let st9 := (sqzEfIter P.L0.k9 stObs9).1; let r9 := (sqzEfIter P.L0.k9 stObs9).2
    let cl9 := m2v2Gkr4Deg9Eval (EF3.add sHat0 u0) (m2v2DecodeEF3Slice P.L0.deg9Poly 0 9) r9
    let remAfterDeg9 := m2v2Gkr4Deg5Polys P.L0.deg5Rounds ++ P.L0.bnd ++
      m2v2Gkr4LayerBytes P.L1 ++ m2v2Gkr4LayerBytes P.L2 ++ m2v2Gkr4LayerBytes P.L3 ++
      m2v2Gkr4LayerBytes P.L4 ++ m2v2Gkr4LayerBytes P.L5
    RunsTo (17721 + S6.cost - 47 * (P.L0.k9 + 1))
      { ops := m2v2B3FnOps_19, ip := 120, codeSep := cs,
        stack := encodeScriptNum (pack17 r9) :: encodeScriptNum (pack17 cl9) :: st9 :: remAfterDeg9 ::
                 encodeScriptNum (pack17 eta) :: encodeScriptNum (pack17 u0) ::
                 encodeScriptNum (pack17 mu0) :: m2v2Pack51EF3List [r00, r01] ::
                 ByteArray.empty :: ByteArray.empty :: ByteArray.empty ::
                 encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B3FnOps_19, ip := 146, codeSep := cs,
        stack := encodeScriptNum (pack17 lamLu) :: stAfter ::
                 encodeScriptNum (pack17 s51) :: encodeScriptNum (pack17 s50) ::
                 encodeScriptNum (pack17 epF) :: encodeScriptNum (pack17 accF) ::
                 encodeScriptNum (pack17 (bq5.getD 3 EF3.zero)) :: encodeScriptNum (pack17 (bp5.getD 3 EF3.zero)) ::
                 encodeScriptNum (pack17 (bq5.getD 2 EF3.zero)) :: encodeScriptNum (pack17 (bp5.getD 2 EF3.zero)) ::
                 encodeScriptNum (pack17 (bq5.getD 1 EF3.zero)) :: encodeScriptNum (pack17 (bp5.getD 1 EF3.zero)) ::
                 encodeScriptNum (pack17 (bq5.getD 0 EF3.zero)) :: encodeScriptNum (pack17 (bp5.getD 0 EF3.zero)) ::
                 ByteArray.empty :: m2v2Pack51EF3List rSc5 ::
                 m2v2Pack51EF3List S5.muN :: m2v2Pack51EF3List S5.sPa :: m2v2Pack51EF3List S5.rPr ::
                 encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let S0 : WhirM2V2Gkr4State := {
    st := stMu0, rCur := [r00, r01], muCur := mu0, sHat := sHat0,
    etaPow := EF3.one, gkrAcc := EF3.zero, rPr := [], sPa := [], muN := [], cost := 0
  }
  have hS1C0 := b3_layer_step_canon eta S0 P.L0 (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) hv0
  have hS1C := hS1 ▸ hS1C0
  have hS2C0 := b3_layer_step_canon eta S1 P.L1 hS1C.2.2.2.2.2.2.2.1 hS1C.2.2.2.2.2.2.2.2.1 hS1C.2.2.2.2.2.2.2.2.2.1 hv1
  have hS2C := hS2 ▸ hS2C0
  have hS3C0 := b3_layer_step_canon eta S2 P.L2 hS2C.2.2.2.2.2.2.2.1 hS2C.2.2.2.2.2.2.2.2.1 hS2C.2.2.2.2.2.2.2.2.2.1 hv2
  have hS3C := hS3 ▸ hS3C0
  have hS4C0 := b3_layer_step_canon eta S3 P.L3 hS3C.2.2.2.2.2.2.2.1 hS3C.2.2.2.2.2.2.2.2.1 hS3C.2.2.2.2.2.2.2.2.2.1 hv3
  have hS4C := hS4 ▸ hS4C0
  have hS5C0 := b3_layer_step_canon eta S4 P.L4 hS4C.2.2.2.2.2.2.2.1 hS4C.2.2.2.2.2.2.2.2.1 hS4C.2.2.2.2.2.2.2.2.2.1 hv4
  have hS5C := hS5 ▸ hS5C0
  have hlk10 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_5
  have hlk40 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_4
  have hlk3f := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_1
  have hSZ : m2v2B3FnOps_19.size = 228 := m2v2B3FnOps_19_size
  have hv1' := hv1; have hv2' := hv2; have hv3' := hv3; have hv4' := hv4; have hv5' := hv5
  -- Unpack L0 and L1 / L5 fields needed for L0 (ops 120..128) and L5 (ops 140..146)
  rcases hv0 with ⟨_, _, hL0len, hL0bndSz, hu0C, _, hSqz90, hValD0, hL0bndCan, hChk0, hS00, hS01, hS02⟩
  rcases hv1 with ⟨hu1Sz, hd91Sz, _, _, hu1C, hd91Can, hSqz91, _, _, _, _, _, _⟩
  rcases hv5 with ⟨_, _, hL5len, hL5bndSz, _, _, hSqz95, hValD5, hL5bndCan, hChk5, hS50, hS51, hS52⟩
  -- L0 proofTail slices
  let restL25 := m2v2Gkr4LayerBytes P.L2 ++ m2v2Gkr4LayerBytes P.L3 ++ m2v2Gkr4LayerBytes P.L4 ++ m2v2Gkr4LayerBytes P.L5
  let tailL0 := m2v2Gkr4LayerBytes P.L1 ++ restL25
  have hTailL0Eq : tailL0 = P.L1.u24 ++ P.L1.deg9Poly ++ (m2v2Gkr4Deg5Polys P.L1.deg5Rounds ++ P.L1.bnd ++ restL25) := by
    unfold tailL0 m2v2Gkr4LayerBytes; repeat rw [b3_ba_append_assoc]
  have hTailL0Sz : 240 ≤ tailL0.size := by rw [hTailL0Eq, m2v2_ba_size_append, m2v2_ba_size_append, hu1Sz, hd91Sz]; omega
  have hL0ExU : tailL0.extract 0 24 = P.L1.u24 := by
    rw [hTailL0Eq, b3_ba_append_assoc, ← hu1Sz]; exact m2v2_ba_extract_append_left _ _
  have hL0ExD9 : tailL0.extract 24 240 = P.L1.deg9Poly := by
    let pRest := m2v2Gkr4Deg5Polys P.L1.deg5Rounds ++ P.L1.bnd ++ restL25
    have hTailL0Eq' : tailL0 = P.L1.u24 ++ (P.L1.deg9Poly ++ pRest) := by
      rw [hTailL0Eq, b3_ba_append_assoc]
    have h1 := m2v2_ba_extract_shift tailL0 24 (tailL0.size - 24) 0 216 (by omega) (by omega) (by omega)
    have hr : tailL0.extract 24 (24 + (tailL0.size - 24)) = P.L1.deg9Poly ++ pRest := by
      rw [show 24 + (tailL0.size - 24) = tailL0.size by omega, hTailL0Eq', ← hu1Sz]
      exact m2v2_ba_extract_append_right _ _
    rw [hr] at h1
    have h2 : (P.L1.deg9Poly ++ pRest).extract 0 216 = P.L1.deg9Poly := by
      rw [← hd91Sz]; exact m2v2_ba_extract_append_left _ _
    rw [h2] at h1
    exact h1.symm
  have hL0ExRem : tailL0.extract 240 tailL0.size = m2v2Gkr4Deg5Polys P.L1.deg5Rounds ++ P.L1.bnd ++ restL25 := by
    have h240 : (P.L1.u24 ++ P.L1.deg9Poly).size = 240 := by rw [m2v2_ba_size_append, hu1Sz, hd91Sz]
    rw [hTailL0Eq, ← h240]; exact m2v2_ba_extract_append_right _ _
  have hD0 := b3_deg5_rounds_props P.L0.deg5Rounds
    (sqzEfIter P.L0.k9 (Sha256.sha256 (obsSpec stMu0 P.L0.u24 ++ ByteArray.mk #[0x00] ++ P.L0.deg9Poly))).1
    (m2v2Gkr4Deg9Eval (EF3.add sHat0 (decodeEF3_24 P.L0.u24)) (m2v2DecodeEF3Slice P.L0.deg9Poly 0 9)
      (sqzEfIter P.L0.k9 (Sha256.sha256 (obsSpec stMu0 P.L0.u24 ++ ByteArray.mk #[0x00] ++ P.L0.deg9Poly))).2)
    (b3_sqzEfIter_size P.L0.k9 _) (sc_ef3_add_canon _ _) hValD0
  have hD5 := b3_deg5_rounds_props P.L5.deg5Rounds
    (sqzEfIter P.L5.k9 (Sha256.sha256 (obsSpec S5.st P.L5.u24 ++ ByteArray.mk #[0x00] ++ P.L5.deg9Poly))).1
    (m2v2Gkr4Deg9Eval (EF3.add S5.sHat (decodeEF3_24 P.L5.u24)) (m2v2DecodeEF3Slice P.L5.deg9Poly 0 9)
      (sqzEfIter P.L5.k9 (Sha256.sha256 (obsSpec S5.st P.L5.u24 ++ ByteArray.mk #[0x00] ++ P.L5.deg9Poly))).2)
    (b3_sqzEfIter_size P.L5.k9 _) (sc_ef3_add_canon _ _) hValD5
  have hBs0Can : ∀ i < 9, ((m2v2DecodeEF3Slice P.L0.bnd 0 9).getD i EF3.zero).canonical := fun i hi => by
    rw [b3_decode_ef3_slice_getD P.L0.bnd 9 i hi]; exact hL0bndCan i hi
  have hBs5Can : ∀ i < 9, ((m2v2DecodeEF3Slice P.L5.bnd 0 9).getD i EF3.zero).canonical := fun i hi => by
    rw [b3_decode_ef3_slice_getD P.L5.bnd 9 i hi]; exact hL5bndCan i hi
  -- Cost accounting (sum of L0..L5)
  have hC1 : S1.cost = (m2v2Gkr4LayerEval eta S0 P.L0).2.2.2.2.2.2.2.2.2.2.2 + 47 * (P.L0.k9 + P.L0.k0 + P.L0.k1 + P.L0.k2 + 4) := by
    rw [hS1, b3_layerEval_cost]; exact congrArg (· + _) (Nat.zero_add _)
  have hC2 : S2.cost = S1.cost + (m2v2Gkr4LayerEval eta S1 P.L1).2.2.2.2.2.2.2.2.2.2.2 + 47 * (P.L1.k9 + P.L1.k0 + P.L1.k1 + P.L1.k2 + 4) := by
    rw [hS2]; exact b3_layerEval_cost eta S1 P.L1
  have hC3 : S3.cost = S2.cost + (m2v2Gkr4LayerEval eta S2 P.L2).2.2.2.2.2.2.2.2.2.2.2 + 47 * (P.L2.k9 + P.L2.k0 + P.L2.k1 + P.L2.k2 + 4) := by
    rw [hS3]; exact b3_layerEval_cost eta S2 P.L2
  have hC4 : S4.cost = S3.cost + (m2v2Gkr4LayerEval eta S3 P.L3).2.2.2.2.2.2.2.2.2.2.2 + 47 * (P.L3.k9 + P.L3.k0 + P.L3.k1 + P.L3.k2 + 4) := by
    rw [hS4]; exact b3_layerEval_cost eta S3 P.L3
  have hC5 : S5.cost = S4.cost + (m2v2Gkr4LayerEval eta S4 P.L4).2.2.2.2.2.2.2.2.2.2.2 + 47 * (P.L4.k9 + P.L4.k0 + P.L4.k1 + P.L4.k2 + 4) := by
    rw [hS5]; exact b3_layerEval_cost eta S4 P.L4
  have hC6 : L5R.2.1.cost = S5.cost + (m2v2Gkr4LayerEval eta S5 P.L5).2.2.2.2.2.2.2.2.2.2.2 + 47 * (P.L5.k9 + P.L5.k0 + P.L5.k1 + P.L5.k2 + 4) := by
    rw [hL5R]; exact b3_layerEval_cost eta S5 P.L5
  apply rt_cast_cost (b3_cost_p2
    (m2v2Gkr4LayerEval eta S0 P.L0).2.2.2.2.2.2.2.2.2.2.2
    (m2v2Gkr4LayerEval eta S1 P.L1).2.2.2.2.2.2.2.2.2.2.2
    (m2v2Gkr4LayerEval eta S2 P.L2).2.2.2.2.2.2.2.2.2.2.2
    (m2v2Gkr4LayerEval eta S3 P.L3).2.2.2.2.2.2.2.2.2.2.2
    (m2v2Gkr4LayerEval eta S4 P.L4).2.2.2.2.2.2.2.2.2.2.2
    (m2v2Gkr4LayerEval eta S5 P.L5).2.2.2.2.2.2.2.2.2.2.2
    P.L0.k0 P.L0.k1 P.L0.k2 P.L1.k9 P.L1.k0 P.L1.k1 P.L1.k2 P.L2.k9 P.L2.k0 P.L2.k1 P.L2.k2
    P.L3.k9 P.L3.k0 P.L3.k1 P.L3.k2 P.L4.k9 P.L4.k0 P.L4.k1 P.L4.k2 P.L5.k9 P.L5.k0 P.L5.k1 P.L5.k2
    P.L0.k9 S1.cost S2.cost S3.cost S4.cost S5.cost L5R.2.1.cost hC1 hC2 hC3 hC4 hC5 hC6)
  -- Ops 120..124: 3 ROLL 120 16 INVOKE (L0 LAYER_DEG5_BND)
  apply rt_smallInt 3 hact (by rw [hSZ]; decide) (b3Fn19_op_c3 120 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c3 121 (by decide) (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c3 122 (by decide) (by decide)) (by decide) (by decide); rw [b3_enc_120]
  apply rt_smallInt 16 hact (by rw [hSZ]; decide) (b3Fn19_op_c3 123 (by decide) (by decide))
  rw [m2v2_enc_small 16 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn5_LAYER_DEG5_BND hact (by rw [hSZ]; decide) (b3Fn19_op_c3 124 (by decide) (by decide)) hlk10 decode_m2v2B3FnBody_5
    ⟨hcfg, htbl, rfl, P.L0.deg5Rounds,
     m2v2Gkr4Deg5Polys P.L0.deg5Rounds ++ P.L0.bnd ++ m2v2Gkr4LayerBytes P.L1 ++ m2v2Gkr4LayerBytes P.L2 ++
       m2v2Gkr4LayerBytes P.L3 ++ m2v2Gkr4LayerBytes P.L4 ++ m2v2Gkr4LayerBytes P.L5,
     P.L0.bnd, tailL0,
     (sqzEfIter P.L0.k9 _).1, (sqzEfIter P.L0.k9 _).2,
     m2v2Gkr4Deg9Eval (EF3.add sHat0 (decodeEF3_24 P.L0.u24)) (m2v2DecodeEF3Slice P.L0.deg9Poly 0 9) (sqzEfIter P.L0.k9 _).2, _,
     by omega, by omega, by omega, b3_sqzEfIter_size _ _, sqzEfIter_canonical _ _ hSqz90, sc_ef3_add_canon _ _, hL0bndSz,
     by simp only [tailL0, restL25, b3_ba_append_assoc],
     hValD0, hL0bndCan, rfl, by rw [hL0len], rfl, rfl⟩
  -- Ops 125..127: 17 0x40 INVOKE (L0->L1 LAYER_TRANSITION)
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c3 125 (by decide) (by decide)) (by decide) (by decide); rw [b3_enc_17']
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c3 126 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b3Fn4_LAYER_TRANSITION hact (by rw [hSZ]; decide) (b3Fn19_op_c3 127 (by decide) (by decide)) hlk40 decode_m2v2B3FnBody_4
    ⟨hcfg, htbl, rfl, 17, P.L0.k0, P.L0.k1, P.L0.k2, P.L1.k9,
     (m2v2Combine4Frac
       [(m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 0 EF3.zero, (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 2 EF3.zero,
        (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 4 EF3.zero, (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 6 EF3.zero]
       [(m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 1 EF3.zero, (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 3 EF3.zero,
        (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 5 EF3.zero, (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 7 EF3.zero]).1,
     (m2v2Combine4Frac
       [(m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 0 EF3.zero, (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 2 EF3.zero,
        (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 4 EF3.zero, (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 6 EF3.zero]
       [(m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 1 EF3.zero, (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 3 EF3.zero,
        (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 5 EF3.zero, (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 7 EF3.zero]).2,
     mu0, (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 8 EF3.zero,
     (m2v2Gkr4Deg5RoundsSpec _ _ P.L0.deg5Rounds).2.1, eta, decodeEF3_24 P.L0.u24, eta,
     (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 0 EF3.zero, (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 1 EF3.zero,
     (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 2 EF3.zero, (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 3 EF3.zero,
     (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 4 EF3.zero, (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 5 EF3.zero,
     (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 6 EF3.zero, (m2v2DecodeEF3Slice P.L0.bnd 0 9).getD 7 EF3.zero,
     [r00, r01], (sqzEfIter P.L0.k9 _).2 :: (m2v2Gkr4Deg5RoundsSpec _ _ P.L0.deg5Rounds).2.2.1,
     tailL0, P.L0.bnd, (m2v2Gkr4Deg5RoundsSpec _ _ P.L0.deg5Rounds).1,
     ByteArray.empty, ByteArray.empty, ByteArray.empty, _, rest, alt,
     by decide, by simp, by simp [hD0.2.2.1, hL0len], by simp, by simp [hD0.2.2.1, hL0len],
     by decide, by decide, by simp [hD0.2.2.1, hL0len], hTailL0Sz,
     fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hr00C) (fun h => (List.mem_singleton.mp h) ▸ hr01C),
     fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ sqzEfIter_canonical _ _ hSqz90) (hD0.2.2.2 e),
     sc_ef3_add_canon _ _, sc_ef3_mul_canon _ _, hmu0C, hBs0Can 8 (by decide),
     hD0.2.1, hetaC, hu0C, hetaC,
     hBs0Can 0 (by decide), hBs0Can 1 (by decide), hBs0Can 2 (by decide), hBs0Can 3 (by decide),
     hBs0Can 4 (by decide), hBs0Can 5 (by decide), hBs0Can 6 (by decide), hBs0Can 7 (by decide),
     hD0.1, hL0bndSz, hChk0, hS00, hS01, hS02, by rw [hL0ExU]; exact hu1C,
     by rw [hL0ExD9]; exact hd91Can, by rw [hL0ExU, hL0ExD9, show (sqzEfIter P.L0.k2 _).1 = S1.st from by rw [hS1]; rfl]; exact hSqz91,
     rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- Rewrite L0 outputs to match S1 state cleanly
  have hS1Bridge :
      tailL0.extract 240 tailL0.size = m2v2Gkr4Deg5Polys P.L1.deg5Rounds ++ P.L1.bnd ++ restL25 ∧
      tailL0.extract 0 24 = P.L1.u24 ∧ tailL0.extract 24 240 = P.L1.deg9Poly := ⟨hL0ExRem, hL0ExU, hL0ExD9⟩
  rw [hS1Bridge.1, hS1Bridge.2.1, hS1Bridge.2.2]
  let stObs90 := Sha256.sha256 (obsSpec stMu0 P.L0.u24 ++ ByteArray.mk #[0x00] ++ P.L0.deg9Poly)
  let st90 := (sqzEfIter P.L0.k9 stObs90).1
  let r90 := (sqzEfIter P.L0.k9 stObs90).2
  let cl90 := m2v2Gkr4Deg9Eval (EF3.add sHat0 (decodeEF3_24 P.L0.u24)) (m2v2DecodeEF3Slice P.L0.deg9Poly 0 9) r90
  let d5_0 := m2v2Gkr4Deg5RoundsSpec st90 cl90 P.L0.deg5Rounds
  let stB0 := obsSpec d5_0.1 P.L0.bnd
  let stS0_0 := (sqzEfIter P.L0.k0 stB0).1
  let stS1_0 := (sqzEfIter P.L0.k1 stS0_0).1
  let b0s := m2v2DecodeEF3Slice P.L0.bnd 0 9
  have hS1Acc : EF3.add (EF3.add (decodeEF3_24 P.L0.u24) (EF3.mul (b0s.getD 8 EF3.zero) eta))
      (EF3.mul (decodeEF3_24 P.L1.u24) (EF3.mul eta eta)) =
      EF3.add S1.gkrAcc (EF3.mul (decodeEF3_24 P.L1.u24) S1.etaPow) := by
    rw [hS1]; dsimp only [S0, m2v2Gkr4LayerEval]; rw [b3_ef3_one_mul hetaC, b3_ef3_mul_one hu0C, b3_ef3_zero_add hu0C]
  have hS1Ep : EF3.mul (EF3.mul eta eta) eta = EF3.mul S1.etaPow eta := by
    rw [hS1]; dsimp only [S0, m2v2Gkr4LayerEval]; rw [b3_ef3_one_mul hetaC]
  have hS1rCur : m2v2Pack51EF3 (sqzEfIter P.L0.k0 stB0).2 ++ m2v2Pack51EF3 (sqzEfIter P.L0.k1 stS0_0).2 ++
      m2v2Pack51EF3List (r90 :: d5_0.2.2.1) =
      m2v2Pack51EF3List S1.rCur := by rw [hS1]; dsimp only [m2v2Gkr4LayerEval, S0]; exact b3_pack51_prepend2 _ _ _
  have hS1muN : ByteArray.empty ++ m2v2Pack51EF3 (sqzEfIter P.L0.k2 stS1_0).2 = m2v2Pack51EF3List S1.muN := by
    rw [hS1]; dsimp only [S0, m2v2Gkr4LayerEval]
    rw [List.nil_append]; simp only [m2v2Pack51EF3List, b3_ba_empty_append, b3_ba_append_empty]; rfl
  have hS1sPa : ByteArray.empty ++ m2v2Pack51EF3 (sqzEfIter P.L0.k0 stB0).2 ++ m2v2Pack51EF3 (sqzEfIter P.L0.k1 stS0_0).2 =
      m2v2Pack51EF3List S1.sPa := by
    rw [hS1]; dsimp only [S0, m2v2Gkr4LayerEval]
    rw [List.nil_append]; simp only [m2v2Pack51EF3List, b3_ba_empty_append, b3_ba_append_empty]; rfl
  have hS1rPr : ByteArray.empty ++ m2v2Pack51EF3List (r90 :: d5_0.2.2.1) =
      m2v2Pack51EF3List S1.rPr := by
    rw [hS1]; dsimp only [S0, m2v2Gkr4LayerEval]; rw [List.nil_append, b3_ba_empty_append]
  have hS1st : (sqzEfIter P.L0.k2 stS1_0).1 = S1.st := by rw [hS1]; rfl
  have hS1sHat : EF3.add
      (m2v2Dot4 (m2v2EvalEq2 (sqzEfIter P.L0.k0 stB0).2 (sqzEfIter P.L0.k1 stS0_0).2)
        [b0s.getD 0 EF3.zero, b0s.getD 2 EF3.zero, b0s.getD 4 EF3.zero, b0s.getD 6 EF3.zero])
      (EF3.mul (m2v2Dot4 (m2v2EvalEq2 (sqzEfIter P.L0.k0 stB0).2 (sqzEfIter P.L0.k1 stS0_0).2)
        [b0s.getD 1 EF3.zero, b0s.getD 3 EF3.zero, b0s.getD 5 EF3.zero, b0s.getD 7 EF3.zero])
        (sqzEfIter P.L0.k2 stS1_0).2) = S1.sHat := by
    rw [hS1]; rfl
  have hS1mu : (sqzEfIter P.L0.k2 stS1_0).2 = S1.muCur := by rw [hS1]; rfl
  rw [hS1Acc, hS1Ep, hS1rCur, hS1muN, hS1sPa, hS1rPr, hS1st, hS1sHat, hS1mu]
  -- Ops 128..139: 4 middle layers (L1, L2, L3, L4) via `b3Fn19_middle_layer`
  have hMid1 := b3Fn19_middle_layer tx idx cs 128 cfg hcfg fn htbl ctrl hact alt rest eta hetaC S1 P.L1 P.L2
    (m2v2Gkr4LayerBytes P.L3 ++ m2v2Gkr4LayerBytes P.L4 ++ m2v2Gkr4LayerBytes P.L5)
    (ByteArray.mk #[0x68, 0x01]) b3_enc_360
    (by rw [hSZ]; decide) (b3Fn19_op_c3 128 (by decide) (by decide))
    (by rw [hSZ]; decide) (b3Fn19_op_c3 129 (by decide) (by decide))
    (by rw [hSZ]; decide) (b3Fn19_op_c3 130 (by decide) (by decide))
    rfl (by decide) (by decide) (by decide)
    ⟨hS1C.1, hS1C.2.1, hS1C.2.2.1, hS1C.2.2.2.1, hS1C.2.2.2.2.1, hS1C.2.2.2.2.2.1, hS1C.2.2.2.2.2.2.1,
     hS1C.2.2.2.2.2.2.2.1, hS1C.2.2.2.2.2.2.2.2.1, hS1C.2.2.2.2.2.2.2.2.2.1,
     by rw [hS1C.2.2.2.2.2.2.2.2.2.2.1]; dsimp only [S0]; decide,
     by rw [hS1C.2.2.2.2.2.2.2.2.2.2.2.1]; dsimp only [S0]; decide,
     by rw [hS1C.2.2.2.2.2.2.2.2.2.2.2.2]; dsimp only [S0]; decide⟩ hv1' (hS2 ▸ hv2')
  have hMid2 := b3Fn19_middle_layer tx idx cs 131 cfg hcfg fn htbl ctrl hact alt rest eta hetaC S2 P.L2 P.L3
    (m2v2Gkr4LayerBytes P.L4 ++ m2v2Gkr4LayerBytes P.L5)
    (ByteArray.mk #[0x58, 0x02]) b3_enc_600
    (by rw [hSZ]; decide) (b3Fn19_op_c3 131 (by decide) (by decide))
    (by rw [hSZ]; decide) (b3Fn19_op_c3 132 (by decide) (by decide))
    (by rw [hSZ]; decide) (b3Fn19_op_c3 133 (by decide) (by decide))
    rfl (by decide) (by decide) (by decide)
    ⟨hS2C.1, hS2C.2.1, hS2C.2.2.1, hS2C.2.2.2.1, hS2C.2.2.2.2.1, hS2C.2.2.2.2.2.1, hS2C.2.2.2.2.2.2.1,
     hS2C.2.2.2.2.2.2.2.1, hS2C.2.2.2.2.2.2.2.2.1, hS2C.2.2.2.2.2.2.2.2.2.1,
     by rw [hS2C.2.2.2.2.2.2.2.2.2.2.1, hS1C.2.2.2.2.2.2.2.2.2.2.1]; dsimp only [S0]; decide,
     by rw [hS2C.2.2.2.2.2.2.2.2.2.2.2.1, hS1C.2.2.2.2.2.2.2.2.2.2.2.1]; dsimp only [S0]; decide,
     by rw [hS2C.2.2.2.2.2.2.2.2.2.2.2.2, hS1C.2.2.2.2.2.2.2.2.2.2.2.2]; dsimp only [S0]; decide⟩ hv2' (hS3 ▸ hv3')
  have hMid3 := b3Fn19_middle_layer tx idx cs 134 cfg hcfg fn htbl ctrl hact alt rest eta hetaC S3 P.L3 P.L4
    (m2v2Gkr4LayerBytes P.L5)
    (ByteArray.mk #[0x48, 0x03]) b3_enc_840
    (by rw [hSZ]; decide) (b3Fn19_op_c3 134 (by decide) (by decide))
    (by rw [hSZ]; decide) (b3Fn19_op_c3 135 (by decide) (by decide))
    (by rw [hSZ]; decide) (b3Fn19_op_c3 136 (by decide) (by decide))
    rfl (by decide) (by decide) (by decide)
    ⟨hS3C.1, hS3C.2.1, hS3C.2.2.1, hS3C.2.2.2.1, hS3C.2.2.2.2.1, hS3C.2.2.2.2.2.1, hS3C.2.2.2.2.2.2.1,
     hS3C.2.2.2.2.2.2.2.1, hS3C.2.2.2.2.2.2.2.2.1, hS3C.2.2.2.2.2.2.2.2.2.1,
     by rw [hS3C.2.2.2.2.2.2.2.2.2.2.1, hS2C.2.2.2.2.2.2.2.2.2.2.1, hS1C.2.2.2.2.2.2.2.2.2.2.1]; dsimp only [S0]; decide,
     by rw [hS3C.2.2.2.2.2.2.2.2.2.2.2.1, hS2C.2.2.2.2.2.2.2.2.2.2.2.1, hS1C.2.2.2.2.2.2.2.2.2.2.2.1]; dsimp only [S0]; decide,
     by rw [hS3C.2.2.2.2.2.2.2.2.2.2.2.2, hS2C.2.2.2.2.2.2.2.2.2.2.2.2, hS1C.2.2.2.2.2.2.2.2.2.2.2.2]; dsimp only [S0]; decide⟩ hv3' (hS4 ▸ hv4')
  have hMid4 := b3Fn19_middle_layer tx idx cs 137 cfg hcfg fn htbl ctrl hact alt rest eta hetaC S4 P.L4 P.L5
    ByteArray.empty
    (ByteArray.mk #[0x38, 0x04]) b3_enc_1080
    (by rw [hSZ]; decide) (b3Fn19_op_c3 137 (by decide) (by decide))
    (by rw [hSZ]; decide) (b3Fn19_op_c3 138 (by decide) (by decide))
    (by rw [hSZ]; decide) (b3Fn19_op_c3 139 (by decide) (by decide))
    rfl (by decide) (by decide) (by decide)
    ⟨hS4C.1, hS4C.2.1, hS4C.2.2.1, hS4C.2.2.2.1, hS4C.2.2.2.2.1, hS4C.2.2.2.2.2.1, hS4C.2.2.2.2.2.2.1,
     hS4C.2.2.2.2.2.2.2.1, hS4C.2.2.2.2.2.2.2.2.1, hS4C.2.2.2.2.2.2.2.2.2.1,
     by rw [hS4C.2.2.2.2.2.2.2.2.2.2.1, hS3C.2.2.2.2.2.2.2.2.2.2.1, hS2C.2.2.2.2.2.2.2.2.2.2.1, hS1C.2.2.2.2.2.2.2.2.2.2.1]; dsimp only [S0]; decide,
     by rw [hS4C.2.2.2.2.2.2.2.2.2.2.2.1, hS3C.2.2.2.2.2.2.2.2.2.2.2.1, hS2C.2.2.2.2.2.2.2.2.2.2.2.1, hS1C.2.2.2.2.2.2.2.2.2.2.2.1]; dsimp only [S0]; decide,
     by rw [hS4C.2.2.2.2.2.2.2.2.2.2.2.2, hS3C.2.2.2.2.2.2.2.2.2.2.2.2, hS2C.2.2.2.2.2.2.2.2.2.2.2.2, hS1C.2.2.2.2.2.2.2.2.2.2.2.2]; dsimp only [S0]; decide⟩ hv4' (hS5 ▸ hv5')
  dsimp only at hMid1 hMid2 hMid3 hMid4
  rw [← hS2] at hMid1; rw [← hS3] at hMid2; rw [← hS4] at hMid3; rw [← hS5] at hMid4
  have hMid1In : m2v2Gkr4Deg5Polys P.L1.deg5Rounds ++ P.L1.bnd ++ m2v2Gkr4LayerBytes P.L2 ++
      (m2v2Gkr4LayerBytes P.L3 ++ m2v2Gkr4LayerBytes P.L4 ++ m2v2Gkr4LayerBytes P.L5) =
      m2v2Gkr4Deg5Polys P.L1.deg5Rounds ++ P.L1.bnd ++ restL25 := by
    simp only [restL25, b3_ba_append_assoc]
  have hMid2In : m2v2Gkr4Deg5Polys P.L2.deg5Rounds ++ P.L2.bnd ++ m2v2Gkr4LayerBytes P.L3 ++
      (m2v2Gkr4LayerBytes P.L4 ++ m2v2Gkr4LayerBytes P.L5) =
      m2v2Gkr4Deg5Polys P.L2.deg5Rounds ++ P.L2.bnd ++
      (m2v2Gkr4LayerBytes P.L3 ++ m2v2Gkr4LayerBytes P.L4 ++ m2v2Gkr4LayerBytes P.L5) := by
    simp only [b3_ba_append_assoc]
  have hMid3In : m2v2Gkr4Deg5Polys P.L3.deg5Rounds ++ P.L3.bnd ++ m2v2Gkr4LayerBytes P.L4 ++
      m2v2Gkr4LayerBytes P.L5 =
      m2v2Gkr4Deg5Polys P.L3.deg5Rounds ++ P.L3.bnd ++
      (m2v2Gkr4LayerBytes P.L4 ++ m2v2Gkr4LayerBytes P.L5) := by
    simp only [b3_ba_append_assoc]
  have hMid4In : m2v2Gkr4Deg5Polys P.L4.deg5Rounds ++ P.L4.bnd ++ m2v2Gkr4LayerBytes P.L5 ++
      ByteArray.empty =
      m2v2Gkr4Deg5Polys P.L4.deg5Rounds ++ P.L4.bnd ++ m2v2Gkr4LayerBytes P.L5 :=
    b3_ba_append_empty _
  rw [hMid1In] at hMid1; rw [hMid2In] at hMid2; rw [hMid3In] at hMid3; rw [hMid4In] at hMid4
  apply runsTo_trans hMid1
  apply runsTo_trans hMid2
  apply runsTo_trans hMid3
  apply runsTo_trans hMid4
  -- Ops 140..145: 1320 16 INVOKE (L5 LAYER_DEG5_BND) 21 0x3f INVOKE (L5 LAYER_VERIFY)
  apply rt_push (.direct 2) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c3 140 (by decide) (by decide)) (by decide) (by decide); rw [b3_enc_1320]
  apply rt_smallInt 16 hact (by rw [hSZ]; decide) (b3Fn19_op_c3 141 (by decide) (by decide))
  rw [m2v2_enc_small 16 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn5_LAYER_DEG5_BND hact (by rw [hSZ]; decide) (b3Fn19_op_c3 142 (by decide) (by decide)) hlk10 decode_m2v2B3FnBody_5
    ⟨hcfg, htbl, rfl, P.L5.deg5Rounds, _, P.L5.bnd, ByteArray.empty,
     (sqzEfIter P.L5.k9 _).1, (sqzEfIter P.L5.k9 _).2,
     m2v2Gkr4Deg9Eval (EF3.add S5.sHat (decodeEF3_24 P.L5.u24)) (m2v2DecodeEF3Slice P.L5.deg9Poly 0 9) (sqzEfIter P.L5.k9 _).2, _,
     by omega, by omega, by omega, b3_sqzEfIter_size _ _, sqzEfIter_canonical _ _ hSqz95, sc_ef3_add_canon _ _, hL5bndSz,
     rfl, hValD5, hL5bndCan, rfl, by rw [hL5len]; rfl, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c3 143 (by decide) (by decide)) (by decide) (by decide); rw [b3_enc_21']
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c3 144 (by decide) (by decide)) (by decide) (by decide)
  rw [show (12 : Nat) = S5.rCur.length from (by rw [hS5C.2.1])]
  apply rt_invoke cert_m2v2_b3Fn1_LAYER_VERIFY hact (by rw [hSZ]; decide) (b3Fn19_op_c3 145 (by decide) (by decide)) hlk3f decode_m2v2B3FnBody_1
    ⟨hcfg, htbl, rfl, 21, P.L5.k0, P.L5.k1, P.L5.k2,
     (m2v2Combine4Frac
       [(m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 0 EF3.zero, (m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 2 EF3.zero,
        (m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 4 EF3.zero, (m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 6 EF3.zero]
       [(m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 1 EF3.zero, (m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 3 EF3.zero,
        (m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 5 EF3.zero, (m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 7 EF3.zero]).1,
     (m2v2Combine4Frac
       [(m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 0 EF3.zero, (m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 2 EF3.zero,
        (m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 4 EF3.zero, (m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 6 EF3.zero]
       [(m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 1 EF3.zero, (m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 3 EF3.zero,
        (m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 5 EF3.zero, (m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 7 EF3.zero]).2,
     S5.muCur, (m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 8 EF3.zero,
     (m2v2Gkr4Deg5RoundsSpec _ _ P.L5.deg5Rounds).2.1,
     EF3.mul S5.etaPow eta, EF3.add S5.gkrAcc (EF3.mul (decodeEF3_24 P.L5.u24) S5.etaPow), eta,
     S5.rCur, (sqzEfIter P.L5.k9 _).2 :: (m2v2Gkr4Deg5RoundsSpec _ _ P.L5.deg5Rounds).2.2.1,
     encodeScriptNum (pack17 ((m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 7 EF3.zero)),
     encodeScriptNum (pack17 ((m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 6 EF3.zero)),
     encodeScriptNum (pack17 ((m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 5 EF3.zero)),
     encodeScriptNum (pack17 ((m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 4 EF3.zero)),
     encodeScriptNum (pack17 ((m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 3 EF3.zero)),
     encodeScriptNum (pack17 ((m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 2 EF3.zero)),
     encodeScriptNum (pack17 ((m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 1 EF3.zero)),
     encodeScriptNum (pack17 ((m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 0 EF3.zero)),
     ByteArray.empty, P.L5.bnd, (m2v2Gkr4Deg5RoundsSpec _ _ P.L5.deg5Rounds).1,
     m2v2Pack51EF3List S5.rPr, m2v2Pack51EF3List S5.sPa, m2v2Pack51EF3List S5.muN, _, rest, alt,
     by decide, by rw [hS5C.2.1]; decide, by rw [hS5C.2.1]; simp [hD5.2.2.1, hL5len], by rw [hS5C.2.1]; decide,
     hS5C.2.2.1,
     fun e he => by rcases List.mem_cons.mp he with rfl | h' ; exact sqzEfIter_canonical _ _ hSqz95; exact hD5.2.2.2 e h',
     sc_ef3_add_canon _ _, sc_ef3_mul_canon _ _, hS5C.2.2.2.1, hBs5Can 8 (by decide),
     hD5.2.1, sc_ef3_mul_canon _ _, sc_ef3_add_canon _ _, hetaC,
     hD5.1, hL5bndSz, hChk5, hS50, hS51, hS52, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hOut5 := hL5R ▸ b3_layerEval_out eta S5 P.L5
  rw [hOut5.1, hOut5.2.1, hOut5.2.2.1, hOut5.2.2.2.1, hOut5.2.2.2.2.1, hOut5.2.2.2.2.2.1,
      hOut5.2.2.2.2.2.2.1, hOut5.2.2.2.2.2.2.2.1, hOut5.2.2.2.2.2.2.2.2]
  dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  exact runsTo_refl _

/-- Phase 3 of `b3Fn19` (`ops 146..228`, exact cost `846`):
    computes `sLeafHat`, builds `rLeaf`, checks `proofTail.size = 0`, and assembles exact `1,520 B` `handoffGkr`. -/
private theorem b3Fn19_phase3 (tx : Tx) (idx cs : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Blob3Table fn)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt rest : List ByteArray)
    (stAfter : ByteArray) (hstAfterSz : stAfter.size = 32)
    (s50 s51 lamLu epF accF eta : EF3)
    (hs50C : s50.canonical) (hs51C : s51.canonical) (hlamC : lamLu.canonical) (haccC : accF.canonical)
    (p0 q0 p1 q1 p2 q2 p3 q3 : EF3)
    (hp0 : p0.canonical) (hq0 : q0.canonical) (hp1 : p1.canonical) (hq1 : q1.canonical)
    (hp2 : p2.canonical) (hq2 : q2.canonical) (hp3 : p3.canonical) (hq3 : q3.canonical)
    (rSc5 rPr5 sPa5 muN5 : List EF3)
    (hrSc5Len : rSc5.length = 12) (hrPr5Len : rPr5.length = 30) (hsPa5Len : sPa5.length = 10) (hmuN5Len : muN5.length = 5)
    (hrSc5C : ∀ e ∈ rSc5, e.canonical) (hrPr5C : ∀ e ∈ rPr5, e.canonical)
    (hsPa5C : ∀ e ∈ sPa5, e.canonical) (hmuN5C : ∀ e ∈ muN5, e.canonical) :
    let w5 := m2v2EvalEq2 s50 s51
    let sLeafHat := EF3.add (m2v2Dot4 w5 [p0, p1, p2, p3]) (EF3.mul (m2v2Dot4 w5 [q0, q1, q2, q3]) lamLu)
    let handoff :=
      stAfter ++ m2v2Encode24List (s50 :: s51 :: rSc5) ++
      encodeEF3_24 sLeafHat ++ encodeEF3_24 lamLu ++ encodeEF3_24 accF ++
      m2v2Encode24List rPr5 ++ m2v2Encode24List sPa5 ++ m2v2Encode24List muN5
    RunsTo 2437
      { ops := m2v2B3FnOps_19, ip := 146, codeSep := cs,
        stack := encodeScriptNum (pack17 lamLu) :: stAfter ::
                 encodeScriptNum (pack17 s51) :: encodeScriptNum (pack17 s50) ::
                 encodeScriptNum (pack17 epF) :: encodeScriptNum (pack17 accF) ::
                 encodeScriptNum (pack17 q3) :: encodeScriptNum (pack17 p3) ::
                 encodeScriptNum (pack17 q2) :: encodeScriptNum (pack17 p2) ::
                 encodeScriptNum (pack17 q1) :: encodeScriptNum (pack17 p1) ::
                 encodeScriptNum (pack17 q0) :: encodeScriptNum (pack17 p0) ::
                 ByteArray.empty :: m2v2Pack51EF3List rSc5 ::
                 m2v2Pack51EF3List muN5 :: m2v2Pack51EF3List sPa5 :: m2v2Pack51EF3List rPr5 ::
                 encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B3FnOps_19, ip := 228, codeSep := cs,
        stack := handoff :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk5 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_51
  have hlk11 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_0
  have hlk12 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_16
  have hlk15 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_14
  have hSZ : m2v2B3FnOps_19.size = 228 := m2v2B3FnOps_19_size
  have hs50_51 := b3_pack17_fits51 s50 hs50C
  have hs51_51 := b3_pack17_fits51 s51 hs51C
  have hrSc5Sz := m2v2Pack51EF3List_size rSc5 hrSc5C
  have hrLeafC : ∀ e ∈ (s50 :: s51 :: rSc5), e.canonical := fun e he => by
    rcases List.mem_cons.mp he with rfl | h1; exact hs50C
    rcases List.mem_cons.mp h1 with rfl | h2; exact hs51C; exact hrSc5C e h2
  have hPk24Sz : ∀ e : EF3, (encodeEF3_24 e).size = 24 := fun e => by
    unfold encodeEF3_24; rw [m2v2_ba_size_append, m2v2_ba_size_append, encodeFp8_size, encodeFp8_size, encodeFp8_size]
  have hEnc24Sz : ∀ xs : List EF3, (m2v2Encode24List xs).size = 24 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons hd tl ih =>
      simp only [m2v2Encode24List, m2v2_ba_size_append, List.length_cons, ih, hPk24Sz]; omega
  apply rt_cast_cost (show
    1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+348)+(1+(1+(1+(1+((1+40)+
    (1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+(4+32*14))+(1+(1+(1+
    ((1+21)+(1+(1+(1+((1+21)+(1+(1+(1+((1+21)+(1+(1+(1+(1+((1+(4+32*30))+(1+(1+(1+(1+((1+(4+32*10))+
    (1+(1+(1+((1+(4+32*5))+(1+(1+(1+(1+0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    = 2437 by decide)
  -- 146..167: 13 ROLL x 8, 11 PICK, 11 PICK, 15 INVOKE (DOT4_PQ)
  apply rt_smallInt 13 hact (by rw [hSZ]; decide) (b3Fn19_op_c3 146 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c3 147 (by decide) (by decide)) (fitsNum_small 13 (by decide)) rfl
  apply rt_smallInt 13 hact (by rw [hSZ]; decide) (b3Fn19_op_c3 148 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c3 149 (by decide) (by decide)) (fitsNum_small 13 (by decide)) rfl
  apply rt_smallInt 13 hact (by rw [hSZ]; decide) (b3Fn19_op_c3 150 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c3 151 (by decide) (by decide)) (fitsNum_small 13 (by decide)) rfl
  apply rt_smallInt 13 hact (by rw [hSZ]; decide) (b3Fn19_op_c3 152 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c3 153 (by decide) (by decide)) (fitsNum_small 13 (by decide)) rfl
  apply rt_smallInt 13 hact (by rw [hSZ]; decide) (b3Fn19_op_c3 154 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c3 155 (by decide) (by decide)) (fitsNum_small 13 (by decide)) rfl
  apply rt_smallInt 13 hact (by rw [hSZ]; decide) (b3Fn19_op_c3 156 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c3 157 (by decide) (by decide)) (fitsNum_small 13 (by decide)) rfl
  apply rt_smallInt 13 hact (by rw [hSZ]; decide) (b3Fn19_op_c3 158 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c3 159 (by decide) (by decide)) (fitsNum_small 13 (by decide)) rfl
  apply rt_smallInt 13 hact (by rw [hSZ]; decide) (b3Fn19_op_c4 160 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c4 161 (by decide) (by decide)) (fitsNum_small 13 (by decide)) rfl
  apply rt_smallInt 11 hact (by rw [hSZ]; decide) (b3Fn19_op_c4 162 (by decide) (by decide))
  apply rt_pick hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c4 163 (by decide) (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 11 hact (by rw [hSZ]; decide) (b3Fn19_op_c4 164 (by decide) (by decide))
  apply rt_pick hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c4 165 (by decide) (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 15 hact (by rw [hSZ]; decide) (b3Fn19_op_c4 166 (by decide) (by decide))
  rw [m2v2_enc_small 15 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn14_DOT4_PQ hact (by rw [hSZ]; decide) (b3Fn19_op_c4 167 (by decide) (by decide)) hlk15 decode_m2v2B3FnBody_14
    ⟨hcfg, htbl, rfl, rfl, rfl, p0, q0, p1, q1, p2, q2, p3, q3, s50, s51, _,
     hp0, hq0, hp1, hq1, hp2, hq2, hp3, hq3, hs50C, hs51C, rfl, rfl⟩
  -- 168..172: SWAP SWAP 2 11 INVOKE (FMA_PICK -> sLeafHat)
  apply rt_swap hact (by rw [hSZ]; decide) (b3Fn19_op_c4 168 (by decide) (by decide))
  apply rt_swap hact (by rw [hSZ]; decide) (b3Fn19_op_c4 169 (by decide) (by decide))
  apply rt_smallInt 2 hact (by rw [hSZ]; decide) (b3Fn19_op_c4 170 (by decide) (by decide))
  apply rt_smallInt 11 hact (by rw [hSZ]; decide) (b3Fn19_op_c4 171 (by decide) (by decide))
  rw [m2v2_enc_small 11 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn0_FMA_PICK hact (by rw [hSZ]; decide) (b3Fn19_op_c4 172 (by decide) (by decide)) hlk11 decode_m2v2B3FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, 2, m2v2Dot4 (m2v2EvalEq2 s50 s51) [q0, q1, q2, q3],
     m2v2Dot4 (m2v2EvalEq2 s50 s51) [p0, p1, p2, p3], lamLu, _,
     fitsNum_small 2 (by decide), sc_ef3_add_canon _ _, sc_ef3_add_canon _ _, hlamC, rfl, rfl, rfl⟩
  -- 173..186: 4 ROLL 51 NUM2BIN 4 ROLL 51 NUM2BIN SWAP SWAP CAT 7 ROLL CAT (-> m2v2Pack51EF3List (s50::s51::rSc5))
  apply rt_smallInt 4 hact (by rw [hSZ]; decide) (b3Fn19_op_c4 173 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c4 174 (by decide) (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c4 175 (by decide) (by decide)) (by decide) (by decide); rw [b3_enc_51]
  apply rt_num2bin hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c4 176 (by decide) (by decide)) (fitsNum_small 51 (by decide)) (by decide) (b3_pack17_fits s50 hs50C) hs50_51.2.1
  apply rt_smallInt 4 hact (by rw [hSZ]; decide) (b3Fn19_op_c4 177 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c4 178 (by decide) (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c4 179 (by decide) (by decide)) (by decide) (by decide); rw [b3_enc_51]
  apply rt_num2bin hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c4 180 (by decide) (by decide)) (fitsNum_small 51 (by decide)) (by decide) (b3_pack17_fits s51 hs51C) hs51_51.2.1
  apply rt_swap hact (by rw [hSZ]; decide) (b3Fn19_op_c4 181 (by decide) (by decide))
  apply rt_swap hact (by rw [hSZ]; decide) (b3Fn19_op_c4 182 (by decide) (by decide))
  apply rt_cat hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c4 183 (by decide) (by decide))
    (by change (m2v2Pack51EF3 s50 ++ m2v2Pack51EF3 s51).size ≤ 10000; rw [m2v2_ba_size_append, hs50_51.2.2.1, hs51_51.2.2.1]; decide)
  apply rt_smallInt 7 hact (by rw [hSZ]; decide) (b3Fn19_op_c4 184 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c4 185 (by decide) (by decide)) (fitsNum_small 7 (by decide)) rfl
  apply rt_cat hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c4 186 (by decide) (by decide))
    (by change ((m2v2Pack51EF3 s50 ++ m2v2Pack51EF3 s51) ++ m2v2Pack51EF3List rSc5).size ≤ 10000
        rw [m2v2_ba_size_append, m2v2_ba_size_append, hs50_51.2.2.1, hs51_51.2.2.1, hrSc5Sz, hrSc5Len]; decide)
  rw [b3_pack51_prepend2 s50 s51 rSc5]
  -- 187..192: 6 ROLL SIZE NIP NOT VERIFY (proofTail = empty)
  apply rt_smallInt 6 hact (by rw [hSZ]; decide) (b3Fn19_op_c4 187 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c4 188 (by decide) (by decide)) (fitsNum_small 6 (by decide)) rfl
  apply rt_size hact (by rw [hSZ]; decide) (b3Fn19_op_c4 189 (by decide) (by decide))
  apply rt_nip hact (by rw [hSZ]; decide) (b3Fn19_op_c4 190 (by decide) (by decide))
  apply rt_not hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c4 191 (by decide) (by decide)) (fitsNum_small 0 (by decide))
  let sLeafHat := EF3.add (m2v2Dot4 (m2v2EvalEq2 s50 s51) [p0, p1, p2, p3])
                          (EF3.mul (m2v2Dot4 (m2v2EvalEq2 s50 s51) [q0, q1, q2, q3]) lamLu)
  apply rt_verify hact (by rw [hSZ]; decide) (b3Fn19_op_c4 192 (by decide) (by decide))
    (by rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = Int.ofNat 1 by decide, m2v2_enc_small 1 (by decide) (by decide)]; decide)
  -- 193..198: 3 ROLL SWAP 12 INVOKE CAT (stAfter ++ enc24 rLeaf)
  apply rt_smallInt 3 hact (by rw [hSZ]; decide) (b3Fn19_op_c4 193 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c4 194 (by decide) (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_swap hact (by rw [hSZ]; decide) (b3Fn19_op_c4 195 (by decide) (by decide))
  apply rt_smallInt 12 hact (by rw [hSZ]; decide) (b3Fn19_op_c4 196 (by decide) (by decide))
  rw [m2v2_enc_small 12 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn16_PACK51_TO_PACK24 hact (by rw [hSZ]; decide) (b3Fn19_op_c4 197 (by decide) (by decide)) hlk12 decode_m2v2B3FnBody_16
    ⟨hcfg, htbl, rfl, rfl, s50 :: s51 :: rSc5, _, by simp [hrSc5Len], by simp [hrSc5Len], by simp [hrSc5Len], hrLeafC, rfl, rfl⟩
  apply rt_cat hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c4 198 (by decide) (by decide))
    (by change (stAfter ++ m2v2Encode24List (s50 :: s51 :: rSc5)).size ≤ 10000
        rw [m2v2_ba_size_append, hstAfterSz, hEnc24Sz]; simp [hrSc5Len])
  -- 199..202: SWAP 5 INVOKE CAT (++ enc24 sLeafHat)
  apply rt_swap hact (by rw [hSZ]; decide) (b3Fn19_op_c4 199 (by decide) (by decide))
  apply rt_smallInt 5 hact (by rw [hSZ]; decide) (b3Fn19_op_c5 200 (by decide) (by decide))
  rw [m2v2_enc_small 5 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn51_PK_EF17 hact (by rw [hSZ]; decide) (b3Fn19_op_c5 201 (by decide) (by decide)) hlk5 decode_m2v2FnBody_51
    ⟨hcfg, rfl, rfl, rfl, sLeafHat, _, sc_ef3_add_canon _ _, rfl, rfl⟩
  apply rt_cat hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c5 202 (by decide) (by decide))
    (by change ((stAfter ++ m2v2Encode24List (s50 :: s51 :: rSc5)) ++ encodeEF3_24 sLeafHat).size ≤ 10000
        repeat rw [m2v2_ba_size_append]
        rw [hstAfterSz, hEnc24Sz, hPk24Sz]; simp [hrSc5Len])
  -- 203..206: SWAP 5 INVOKE CAT (++ enc24 lamLu)
  apply rt_swap hact (by rw [hSZ]; decide) (b3Fn19_op_c5 203 (by decide) (by decide))
  apply rt_smallInt 5 hact (by rw [hSZ]; decide) (b3Fn19_op_c5 204 (by decide) (by decide))
  rw [m2v2_enc_small 5 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn51_PK_EF17 hact (by rw [hSZ]; decide) (b3Fn19_op_c5 205 (by decide) (by decide)) hlk5 decode_m2v2FnBody_51
    ⟨hcfg, rfl, rfl, rfl, lamLu, _, hlamC, rfl, rfl⟩
  apply rt_cat hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c5 206 (by decide) (by decide))
    (by change (((stAfter ++ m2v2Encode24List (s50 :: s51 :: rSc5)) ++ encodeEF3_24 sLeafHat) ++ encodeEF3_24 lamLu).size ≤ 10000
        repeat rw [m2v2_ba_size_append]
        rw [hstAfterSz, hEnc24Sz, hPk24Sz, hPk24Sz]; simp [hrSc5Len])
  -- 207..210: ROT 5 INVOKE CAT (++ enc24 accF)
  apply rt_rot hact (by rw [hSZ]; decide) (b3Fn19_op_c5 207 (by decide) (by decide))
  apply rt_smallInt 5 hact (by rw [hSZ]; decide) (b3Fn19_op_c5 208 (by decide) (by decide))
  rw [m2v2_enc_small 5 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn51_PK_EF17 hact (by rw [hSZ]; decide) (b3Fn19_op_c5 209 (by decide) (by decide)) hlk5 decode_m2v2FnBody_51
    ⟨hcfg, rfl, rfl, rfl, accF, _, haccC, rfl, rfl⟩
  apply rt_cat hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c5 210 (by decide) (by decide))
    (by change ((((stAfter ++ m2v2Encode24List (s50 :: s51 :: rSc5)) ++ encodeEF3_24 sLeafHat) ++ encodeEF3_24 lamLu) ++ encodeEF3_24 accF).size ≤ 10000
        repeat rw [m2v2_ba_size_append]
        rw [hstAfterSz, hEnc24Sz, hPk24Sz, hPk24Sz, hPk24Sz]; simp [hrSc5Len])
  -- 211..215: 4 ROLL 12 INVOKE CAT (++ enc24 rPr5)
  apply rt_smallInt 4 hact (by rw [hSZ]; decide) (b3Fn19_op_c5 211 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c5 212 (by decide) (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_smallInt 12 hact (by rw [hSZ]; decide) (b3Fn19_op_c5 213 (by decide) (by decide))
  rw [m2v2_enc_small 12 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn16_PACK51_TO_PACK24 hact (by rw [hSZ]; decide) (b3Fn19_op_c5 214 (by decide) (by decide)) hlk12 decode_m2v2B3FnBody_16
    ⟨hcfg, htbl, rfl, rfl, rPr5, _, by omega, by omega, by rw [hrPr5Len], hrPr5C, rfl, rfl⟩
  apply rt_cat hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c5 215 (by decide) (by decide))
    (by change (((((stAfter ++ m2v2Encode24List (s50 :: s51 :: rSc5)) ++ encodeEF3_24 sLeafHat) ++ encodeEF3_24 lamLu) ++ encodeEF3_24 accF) ++ m2v2Encode24List rPr5).size ≤ 10000
        repeat rw [m2v2_ba_size_append]
        rw [hstAfterSz, hEnc24Sz, hEnc24Sz, hPk24Sz, hPk24Sz, hPk24Sz]; simp [hrSc5Len, hrPr5Len])
  -- 216..220: 3 ROLL 12 INVOKE CAT (++ enc24 sPa5)
  apply rt_smallInt 3 hact (by rw [hSZ]; decide) (b3Fn19_op_c5 216 (by decide) (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c5 217 (by decide) (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 12 hact (by rw [hSZ]; decide) (b3Fn19_op_c5 218 (by decide) (by decide))
  rw [m2v2_enc_small 12 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn16_PACK51_TO_PACK24 hact (by rw [hSZ]; decide) (b3Fn19_op_c5 219 (by decide) (by decide)) hlk12 decode_m2v2B3FnBody_16
    ⟨hcfg, htbl, rfl, rfl, sPa5, _, by omega, by omega, by rw [hsPa5Len], hsPa5C, rfl, rfl⟩
  apply rt_cat hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c5 220 (by decide) (by decide))
    (by change ((((((stAfter ++ m2v2Encode24List (s50 :: s51 :: rSc5)) ++ encodeEF3_24 sLeafHat) ++ encodeEF3_24 lamLu) ++ encodeEF3_24 accF) ++ m2v2Encode24List rPr5) ++ m2v2Encode24List sPa5).size ≤ 10000
        repeat rw [m2v2_ba_size_append]
        rw [hstAfterSz, hEnc24Sz, hEnc24Sz, hEnc24Sz, hPk24Sz, hPk24Sz, hPk24Sz]; simp [hrSc5Len, hrPr5Len, hsPa5Len])
  -- 221..224: ROT 12 INVOKE CAT (++ enc24 muN5)
  apply rt_rot hact (by rw [hSZ]; decide) (b3Fn19_op_c5 221 (by decide) (by decide))
  apply rt_smallInt 12 hact (by rw [hSZ]; decide) (b3Fn19_op_c5 222 (by decide) (by decide))
  rw [m2v2_enc_small 12 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn16_PACK51_TO_PACK24 hact (by rw [hSZ]; decide) (b3Fn19_op_c5 223 (by decide) (by decide)) hlk12 decode_m2v2B3FnBody_16
    ⟨hcfg, htbl, rfl, rfl, muN5, _, by omega, by omega, by rw [hmuN5Len], hmuN5C, rfl, rfl⟩
  apply rt_cat hcfg hact (by rw [hSZ]; decide) (b3Fn19_op_c5 224 (by decide) (by decide))
    (by change (((((((stAfter ++ m2v2Encode24List (s50 :: s51 :: rSc5)) ++ encodeEF3_24 sLeafHat) ++ encodeEF3_24 lamLu) ++ encodeEF3_24 accF) ++ m2v2Encode24List rPr5) ++ m2v2Encode24List sPa5) ++ m2v2Encode24List muN5).size ≤ 10000
        repeat rw [m2v2_ba_size_append]
        rw [hstAfterSz, hEnc24Sz, hEnc24Sz, hEnc24Sz, hEnc24Sz, hPk24Sz, hPk24Sz, hPk24Sz]; simp [hrSc5Len, hrPr5Len, hsPa5Len, hmuN5Len])
  -- 225..227: TOALT 2DROP FROMALT
  apply rt_toAlt hact (by rw [hSZ]; decide) (b3Fn19_op_c5 225 (by decide) (by decide))
  apply rt_2drop hact (by rw [hSZ]; decide) (b3Fn19_op_c5 226 (by decide) (by decide))
  apply rt_fromAlt hact (by rw [hSZ]; decide) (b3Fn19_op_c5 227 (by decide) (by decide))
  exact runsTo_refl _

set_option maxHeartbeats 800000 in
/-- Composition helper for `b3Fn19` parameterized over abstract intermediate states `S1..S5`,
    avoiding exponential `let`-expansion in `whnf`. -/
private theorem b3Fn19_of_states (tx : Tx) (idx cs : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Blob3Table fn)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt rest : List ByteArray) (stIn eta24 : ByteArray) (P : WhirM2V2Gkr4Proof)
    (hstInSz : stIn.size = 32) (heta24Sz : eta24.size = 24) (hetaC : (decodeEF3_24 eta24).canonical)
    (hw0Sz : P.w0.size = 192) (hinvSz : P.invDen0.size = 24)
    (hw0Can : ∀ i < 8, (decodeEF3_24 (P.w0.extract (24 * i) (24 * (i + 1)))).canonical)
    (hinvC : (decodeEF3_24 P.invDen0).canonical)
    (hc4P : (m2v2Combine4Frac
      [(m2v2DecodeEF3Slice P.w0 0 8).getD 0 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 2 EF3.zero,
       (m2v2DecodeEF3Slice P.w0 0 8).getD 4 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 6 EF3.zero]
      [(m2v2DecodeEF3Slice P.w0 0 8).getD 1 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 3 EF3.zero,
       (m2v2DecodeEF3Slice P.w0 0 8).getD 5 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 7 EF3.zero]).1 = EF3.zero)
    (hc4Q : EF3.mul (m2v2Combine4Frac
      [(m2v2DecodeEF3Slice P.w0 0 8).getD 0 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 2 EF3.zero,
       (m2v2DecodeEF3Slice P.w0 0 8).getD 4 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 6 EF3.zero]
      [(m2v2DecodeEF3Slice P.w0 0 8).getD 1 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 3 EF3.zero,
       (m2v2DecodeEF3Slice P.w0 0 8).getD 5 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 7 EF3.zero]).2
      (decodeEF3_24 P.invDen0) = EF3.one)
    (hSqz00 : SqzAcceptsAt P.k0_0 (obsSpec stIn P.w0))
    (hSqz01 : SqzAcceptsAt P.k0_1 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).1)
    (hSqz02 : SqzAcceptsAt P.k0_2 (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).1).1)
    (S1 S2 S3 S4 S5 : WhirM2V2Gkr4State)
    (hS1 : S1 = (m2v2Gkr4LayerEval (decodeEF3_24 eta24)
      { st := (sqzEfIter P.k0_2 (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).1).1).1,
        rCur := [(sqzEfIter P.k0_0 (obsSpec stIn P.w0)).2, (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).1).2],
        muCur := (sqzEfIter P.k0_2 (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).1).1).2,
        sHat := EF3.add
          (m2v2Dot4 (m2v2EvalEq2 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).2 (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).1).2)
            [(m2v2DecodeEF3Slice P.w0 0 8).getD 0 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 2 EF3.zero,
             (m2v2DecodeEF3Slice P.w0 0 8).getD 4 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 6 EF3.zero])
          (EF3.mul (m2v2Dot4 (m2v2EvalEq2 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).2 (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).1).2)
            [(m2v2DecodeEF3Slice P.w0 0 8).getD 1 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 3 EF3.zero,
             (m2v2DecodeEF3Slice P.w0 0 8).getD 5 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 7 EF3.zero])
            (sqzEfIter P.k0_2 (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).1).1).2),
        etaPow := EF3.one, gkrAcc := EF3.zero, rPr := [], sPa := [], muN := [], cost := 0 } P.L0).2.1)
    (hS2 : S2 = (m2v2Gkr4LayerEval (decodeEF3_24 eta24) S1 P.L1).2.1)
    (hS3 : S3 = (m2v2Gkr4LayerEval (decodeEF3_24 eta24) S2 P.L2).2.1)
    (hS4 : S4 = (m2v2Gkr4LayerEval (decodeEF3_24 eta24) S3 P.L3).2.1)
    (hS5 : S5 = (m2v2Gkr4LayerEval (decodeEF3_24 eta24) S4 P.L4).2.1)
    (hv0 : (m2v2Gkr4LayerEval (decodeEF3_24 eta24)
      { st := (sqzEfIter P.k0_2 (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).1).1).1,
        rCur := [(sqzEfIter P.k0_0 (obsSpec stIn P.w0)).2, (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).1).2],
        muCur := (sqzEfIter P.k0_2 (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).1).1).2,
        sHat := EF3.add
          (m2v2Dot4 (m2v2EvalEq2 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).2 (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).1).2)
            [(m2v2DecodeEF3Slice P.w0 0 8).getD 0 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 2 EF3.zero,
             (m2v2DecodeEF3Slice P.w0 0 8).getD 4 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 6 EF3.zero])
          (EF3.mul (m2v2Dot4 (m2v2EvalEq2 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).2 (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).1).2)
            [(m2v2DecodeEF3Slice P.w0 0 8).getD 1 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 3 EF3.zero,
             (m2v2DecodeEF3Slice P.w0 0 8).getD 5 EF3.zero, (m2v2DecodeEF3Slice P.w0 0 8).getD 7 EF3.zero])
            (sqzEfIter P.k0_2 (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 (obsSpec stIn P.w0)).1).1).2),
        etaPow := EF3.one, gkrAcc := EF3.zero, rPr := [], sPa := [], muN := [], cost := 0 } P.L0).1)
    (hv1 : (m2v2Gkr4LayerEval (decodeEF3_24 eta24) S1 P.L1).1)
    (hv2 : (m2v2Gkr4LayerEval (decodeEF3_24 eta24) S2 P.L2).1)
    (hv3 : (m2v2Gkr4LayerEval (decodeEF3_24 eta24) S3 P.L3).1)
    (hv4 : (m2v2Gkr4LayerEval (decodeEF3_24 eta24) S4 P.L4).1)
    (hv5 : (m2v2Gkr4LayerEval (decodeEF3_24 eta24) S5 P.L5).1)
    (L5R : Prop × WhirM2V2Gkr4State × (List EF3 × List EF3 × EF3 × EF3 × EF3 × List EF3 × ByteArray × EF3 × EF3 × Nat))
    (hL5R : L5R = m2v2Gkr4LayerEval (decodeEF3_24 eta24) S5 P.L5) :
    let S6 := L5R.2.1
    let bp5 := L5R.2.2.1; let bq5 := L5R.2.2.2.1
    let s50 := L5R.2.2.2.2.1; let s51 := L5R.2.2.2.2.2.1
    let lamLu := L5R.2.2.2.2.2.2.1; let rSc5 := L5R.2.2.2.2.2.2.2.1
    let stAfter := L5R.2.2.2.2.2.2.2.2.1; let accF := L5R.2.2.2.2.2.2.2.2.2.1
    let w5 := m2v2EvalEq2 s50 s51
    let sLeafHat := EF3.add (m2v2Dot4 w5 bp5) (EF3.mul (m2v2Dot4 w5 bq5) lamLu)
    let handoff :=
      stAfter ++ m2v2Encode24List (s50 :: s51 :: rSc5) ++
      encodeEF3_24 sLeafHat ++ encodeEF3_24 lamLu ++ encodeEF3_24 accF ++
      m2v2Encode24List S5.rPr ++ m2v2Encode24List S5.sPa ++ m2v2Encode24List S5.muN
    RunsTo (22502 + 47 * (P.k0_0 + P.k0_1 + P.k0_2 + 3) + S6.cost)
      { ops := m2v2B3FnOps_19, ip := 0, codeSep := cs,
        stack := eta24 :: m2v2Gkr4ProofBytes P :: stIn :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B3FnOps_19, ip := m2v2B3FnOps_19.size, codeSep := cs,
        stack := handoff :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let eta := decodeEF3_24 eta24
  let st0 := obsSpec stIn P.w0
  let w0s := m2v2DecodeEF3Slice P.w0 0 8
  let w0p := [w0s.getD 0 EF3.zero, w0s.getD 2 EF3.zero, w0s.getD 4 EF3.zero, w0s.getD 6 EF3.zero]
  let w0q := [w0s.getD 1 EF3.zero, w0s.getD 3 EF3.zero, w0s.getD 5 EF3.zero, w0s.getD 7 EF3.zero]
  let stR0 := (sqzEfIter P.k0_0 st0).1; let r00 := (sqzEfIter P.k0_0 st0).2
  let stR1 := (sqzEfIter P.k0_1 stR0).1; let r01 := (sqzEfIter P.k0_1 stR0).2
  let stMu0 := (sqzEfIter P.k0_2 stR1).1; let mu0 := (sqzEfIter P.k0_2 stR1).2
  let w0Eq := m2v2EvalEq2 r00 r01
  let sHat0 := EF3.add (m2v2Dot4 w0Eq w0p) (EF3.mul (m2v2Dot4 w0Eq w0q) mu0)
  let S0 : WhirM2V2Gkr4State := {
    st := stMu0, rCur := [r00, r01], muCur := mu0, sHat := sHat0,
    etaPow := EF3.one, gkrAcc := EF3.zero, rPr := [], sPa := [], muN := [], cost := 0
  }
  have hS1C := hS1 ▸ b3_layer_step_canon eta S0 P.L0 (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) hv0
  have hS2C := hS2 ▸ b3_layer_step_canon eta S1 P.L1 hS1C.2.2.2.2.2.2.2.1 hS1C.2.2.2.2.2.2.2.2.1 hS1C.2.2.2.2.2.2.2.2.2.1 hv1
  have hS3C := hS3 ▸ b3_layer_step_canon eta S2 P.L2 hS2C.2.2.2.2.2.2.2.1 hS2C.2.2.2.2.2.2.2.2.1 hS2C.2.2.2.2.2.2.2.2.2.1 hv2
  have hS4C := hS4 ▸ b3_layer_step_canon eta S3 P.L3 hS3C.2.2.2.2.2.2.2.1 hS3C.2.2.2.2.2.2.2.2.1 hS3C.2.2.2.2.2.2.2.2.2.1 hv3
  have hS5C := hS5 ▸ b3_layer_step_canon eta S4 P.L4 hS4C.2.2.2.2.2.2.2.1 hS4C.2.2.2.2.2.2.2.2.1 hS4C.2.2.2.2.2.2.2.2.2.1 hv4
  have hv0' := hv0; have hv1' := hv1; have hv2' := hv2; have hv3' := hv3; have hv4' := hv4; have hv5' := hv5
  rcases hv0 with ⟨hu0Sz, hd90Sz, hl0, hb0Sz, hu0C, hd90Can, hSqz90, hVal0, _, _, _, _, _⟩
  rcases hv1 with ⟨hu1Sz, hd91Sz, hl1, hb1Sz, _, _, _, hVal1, _, _, _, _, _⟩
  rcases hv2 with ⟨hu2Sz, hd92Sz, hl2, hb2Sz, _, _, _, hVal2, _, _, _, _, _⟩
  rcases hv3 with ⟨hu3Sz, hd93Sz, hl3, hb3Sz, _, _, _, hVal3, _, _, _, _, _⟩
  rcases hv4 with ⟨hu4Sz, hd94Sz, hl4, hb4Sz, _, _, _, hVal4, _, _, _, _, _⟩
  rcases hv5 with ⟨hu5Sz, hd95Sz, hL5len, hb5Sz, _, _, hSqz95, hValD5, hL5bndCan, _, hS50, hS51, hS52⟩
  have hProofSz : (m2v2Gkr4ProofBytes P).size = 7272 := by
    unfold m2v2Gkr4ProofBytes; repeat rw [m2v2_ba_size_append]
    rw [hw0Sz, hinvSz,
        b3_layerBytes_size _ P.L0 hu0Sz hd90Sz hl0 hb0Sz hVal0,
        b3_layerBytes_size _ P.L1 hu1Sz hd91Sz hl1 hb1Sz hVal1,
        b3_layerBytes_size _ P.L2 hu2Sz hd92Sz hl2 hb2Sz hVal2,
        b3_layerBytes_size _ P.L3 hu3Sz hd93Sz hl3 hb3Sz hVal3,
        b3_layerBytes_size _ P.L4 hu4Sz hd94Sz hl4 hb4Sz hVal4,
        b3_layerBytes_size _ P.L5 hu5Sz hd95Sz hL5len hb5Sz hValD5]
  have hD5 := b3_deg5_rounds_props P.L5.deg5Rounds
    (sqzEfIter P.L5.k9 (Sha256.sha256 (obsSpec S5.st P.L5.u24 ++ ByteArray.mk #[0x00] ++ P.L5.deg9Poly))).1
    (m2v2Gkr4Deg9Eval (EF3.add S5.sHat (decodeEF3_24 P.L5.u24)) (m2v2DecodeEF3Slice P.L5.deg9Poly 0 9)
      (sqzEfIter P.L5.k9 (Sha256.sha256 (obsSpec S5.st P.L5.u24 ++ ByteArray.mk #[0x00] ++ P.L5.deg9Poly))).2)
    (b3_sqzEfIter_size P.L5.k9 _) (sc_ef3_add_canon _ _) hValD5
  have hBs5Can : ∀ i < 9, ((m2v2DecodeEF3Slice P.L5.bnd 0 9).getD i EF3.zero).canonical := fun i hi => by
    rw [b3_decode_ef3_slice_getD P.L5.bnd 9 i hi]; exact hL5bndCan i hi
  have hC1 : 47 * (P.L0.k9 + 1) ≤ S1.cost := by rw [hS1, b3_layerEval_cost]; omega
  have hC2 : S1.cost ≤ S2.cost := by rw [hS2, b3_layerEval_cost]; omega
  have hC3 : S2.cost ≤ S3.cost := by rw [hS3, b3_layerEval_cost]; omega
  have hC4 : S3.cost ≤ S4.cost := by rw [hS4, b3_layerEval_cost]; omega
  have hC5 : S4.cost ≤ S5.cost := by rw [hS5, b3_layerEval_cost]; omega
  have hC6 : S5.cost ≤ L5R.2.1.cost := by rw [hL5R, b3_layerEval_cost]; omega
  have hCostTotal :
      (2344 + 47 * (P.k0_0 + P.k0_1 + P.k0_2 + P.L0.k9 + 4)) +
      ((17721 + L5R.2.1.cost - 47 * (P.L0.k9 + 1)) + 2437) =
      22502 + 47 * (P.k0_0 + P.k0_1 + P.k0_2 + 3) + L5R.2.1.cost := by omega
  rw [m2v2B3FnOps_19_size]
  apply rt_cast_cost hCostTotal
  have hP1 := b3Fn19_phase1 tx idx cs cfg hcfg fn htbl ctrl hact alt rest stIn eta24 P
    hstInSz heta24Sz hetaC hw0Sz hinvSz hw0Can hinvC hc4P hc4Q hSqz00 hSqz01 hSqz02 hProofSz hu0Sz hd90Sz hu0C hd90Can hSqz90
  have hP2 := b3Fn19_phase2 tx idx cs cfg hcfg fn htbl ctrl hact alt rest eta hetaC
    stMu0 r00 r01 mu0 sHat0 (sqzEfIter_canonical _ _ hSqz00) (sqzEfIter_canonical _ _ hSqz01) (sqzEfIter_canonical _ _ hSqz02)
    P S1 S2 S3 S4 S5 hS1 hS2 hS3 hS4 hS5 hv0' hv1' hv2' hv3' hv4' hv5' L5R hL5R
  have hOut5 := hL5R ▸ b3_layerEval_out eta S5 P.L5
  have hBp5 : L5R.2.2.1 =
      [(m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 0 EF3.zero, (m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 2 EF3.zero,
       (m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 4 EF3.zero, (m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 6 EF3.zero] := hOut5.1
  have hBq5 : L5R.2.2.2.1 =
      [(m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 1 EF3.zero, (m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 3 EF3.zero,
       (m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 5 EF3.zero, (m2v2DecodeEF3Slice P.L5.bnd 0 9).getD 7 EF3.zero] := hOut5.2.1
  have hSt5Sz : L5R.2.2.2.2.2.2.2.2.1.size = 32 := by rw [hOut5.2.2.2.2.2.2.1]; exact b3_sqzEfIter_size _ _
  have hs50C : L5R.2.2.2.2.1.canonical := by rw [hOut5.2.2.1]; exact sqzEfIter_canonical _ _ hS50
  have hs51C : L5R.2.2.2.2.2.1.canonical := by rw [hOut5.2.2.2.1]; exact sqzEfIter_canonical _ _ hS51
  have hlamC : L5R.2.2.2.2.2.2.1.canonical := by rw [hOut5.2.2.2.2.1]; exact sqzEfIter_canonical _ _ hS52
  have haccC : L5R.2.2.2.2.2.2.2.2.2.1.canonical := by rw [hOut5.2.2.2.2.2.2.2.1]; exact sc_ef3_add_canon _ _
  have hp0C : (L5R.2.2.1.getD 0 EF3.zero).canonical := by
    rw [hBp5]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hBs5Can 0 (by decide)
  have hq0C : (L5R.2.2.2.1.getD 0 EF3.zero).canonical := by
    rw [hBq5]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hBs5Can 1 (by decide)
  have hp1C : (L5R.2.2.1.getD 1 EF3.zero).canonical := by
    rw [hBp5]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hBs5Can 2 (by decide)
  have hq1C : (L5R.2.2.2.1.getD 1 EF3.zero).canonical := by
    rw [hBq5]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hBs5Can 3 (by decide)
  have hp2C : (L5R.2.2.1.getD 2 EF3.zero).canonical := by
    rw [hBp5]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hBs5Can 4 (by decide)
  have hq2C : (L5R.2.2.2.1.getD 2 EF3.zero).canonical := by
    rw [hBq5]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hBs5Can 5 (by decide)
  have hp3C : (L5R.2.2.1.getD 3 EF3.zero).canonical := by
    rw [hBp5]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hBs5Can 6 (by decide)
  have hq3C : (L5R.2.2.2.1.getD 3 EF3.zero).canonical := by
    rw [hBq5]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hBs5Can 7 (by decide)
  have hrSc5L : L5R.2.2.2.2.2.2.2.1.length = 12 := by rw [hOut5.2.2.2.2.2.1]; simp [hD5.2.2.1, hL5len]
  have hrPr5L : S5.rPr.length = 30 := by
    rw [hS5C.2.2.2.2.2.2.2.2.2.2.1, hS4C.2.2.2.2.2.2.2.2.2.2.1, hS3C.2.2.2.2.2.2.2.2.2.2.1,
        hS2C.2.2.2.2.2.2.2.2.2.2.1, hS1C.2.2.2.2.2.2.2.2.2.2.1]; rfl
  have hsPa5L : S5.sPa.length = 10 := by
    rw [hS5C.2.2.2.2.2.2.2.2.2.2.2.1, hS4C.2.2.2.2.2.2.2.2.2.2.2.1, hS3C.2.2.2.2.2.2.2.2.2.2.2.1,
        hS2C.2.2.2.2.2.2.2.2.2.2.2.1, hS1C.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
  have hmuN5L : S5.muN.length = 5 := by
    rw [hS5C.2.2.2.2.2.2.2.2.2.2.2.2, hS4C.2.2.2.2.2.2.2.2.2.2.2.2, hS3C.2.2.2.2.2.2.2.2.2.2.2.2,
        hS2C.2.2.2.2.2.2.2.2.2.2.2.2, hS1C.2.2.2.2.2.2.2.2.2.2.2.2]; rfl
  have hrSc5C : ∀ e ∈ L5R.2.2.2.2.2.2.2.1, e.canonical := fun e he => by
    rw [hOut5.2.2.2.2.2.1] at he
    exact (List.mem_cons.mp he).elim (fun h => h ▸ sqzEfIter_canonical _ _ hSqz95) (hD5.2.2.2 e)
  have hP3 := b3Fn19_phase3 tx idx cs cfg hcfg fn htbl ctrl hact alt rest
    L5R.2.2.2.2.2.2.2.2.1 hSt5Sz
    L5R.2.2.2.2.1 L5R.2.2.2.2.2.1 L5R.2.2.2.2.2.2.1 L5R.2.2.2.2.2.2.2.2.2.2.1 L5R.2.2.2.2.2.2.2.2.2.1 eta
    hs50C hs51C hlamC haccC
    (L5R.2.2.1.getD 0 EF3.zero) (L5R.2.2.2.1.getD 0 EF3.zero)
    (L5R.2.2.1.getD 1 EF3.zero) (L5R.2.2.2.1.getD 1 EF3.zero)
    (L5R.2.2.1.getD 2 EF3.zero) (L5R.2.2.2.1.getD 2 EF3.zero)
    (L5R.2.2.1.getD 3 EF3.zero) (L5R.2.2.2.1.getD 3 EF3.zero)
    hp0C hq0C hp1C hq1C hp2C hq2C hp3C hq3C
    L5R.2.2.2.2.2.2.2.1 S5.rPr S5.sPa S5.muN hrSc5L hrPr5L hsPa5L hmuN5L hrSc5C
    hS5C.2.2.2.2.2.2.2.1 hS5C.2.2.2.2.2.2.2.2.1 hS5C.2.2.2.2.2.2.2.2.2.1
  have hBpList : [L5R.2.2.1.getD 0 EF3.zero, L5R.2.2.1.getD 1 EF3.zero, L5R.2.2.1.getD 2 EF3.zero, L5R.2.2.1.getD 3 EF3.zero] = L5R.2.2.1 := by
    rw [hBp5]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  have hBqList : [L5R.2.2.2.1.getD 0 EF3.zero, L5R.2.2.2.1.getD 1 EF3.zero, L5R.2.2.2.1.getD 2 EF3.zero, L5R.2.2.2.1.getD 3 EF3.zero] = L5R.2.2.2.1 := by
    rw [hBq5]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  have hP3' := hP3
  rw [hBpList, hBqList] at hP3'
  exact runsTo_trans hP1 (runsTo_trans hP2 hP3')

/-- **Certified `m2v2B3FnOps_19` (`id = 0x62`, `EVAL_GKR4_ZK`, 228 ops, 20/20 `blob3` DONE!):**
    Full separate-specification certification of the 6-layer Libra §4.3 ZK-GKR4 verifier:
    takes `(eta24 :: m2v2Gkr4ProofBytes P :: stIn :: rest)` and produces `(handoff :: rest)`
    matching `m2v2Gkr4ZkSpec stIn eta24 P`. -/
theorem cert_m2v2_b3Fn19_EVAL_GKR4_ZK :
    FnSpec m2v2B3FnOps_19 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (stIn eta24 : ByteArray) (P : WhirM2V2Gkr4Proof) (rest : List ByteArray),
        (m2v2Gkr4ZkSpec stIn eta24 P).1 ∧
        cost = (m2v2Gkr4ZkSpec stIn eta24 P).2.2 ∧
        sin = eta24 :: m2v2Gkr4ProofBytes P :: stIn :: rest ∧
        sout = (m2v2Gkr4ZkSpec stIn eta24 P).2.1 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, hAlt, hFn, stIn, eta24, P, rest, hVal, rfl, rfl, rfl⟩
  subst altOut; subst fnOut
  rcases hVal with ⟨hstInSz, heta24Sz, hetaC, hw0Sz, hinvSz, hw0Can, hinvC, hc4P, hc4Q,
    hSqz00, hSqz01, hSqz02, hv0, hv1, hv2, hv3, hv4, hv5⟩
  exact b3Fn19_of_states tx idx cs cfg hcfg fn htbl ctrl hact alt rest stIn eta24 P
    hstInSz heta24Sz hetaC hw0Sz hinvSz hw0Can hinvC hc4P hc4Q hSqz00 hSqz01 hSqz02
    _ _ _ _ _ rfl rfl rfl rfl rfl hv0 hv1 hv2 hv3 hv4 hv5 _ rfl

/-! ## Section 5: End-to-End `blob3.hex` Execution (`whirM2V2_blob3_e2e`) -/

private theorem b3_fnLookup_none_of_keys {tbl : List (ByteArray × ByteArray)} {k : ByteArray}
    (h : (tbl.map Prod.fst).all (fun x => !(x == k)) = true) : fnLookup tbl k = none := by
  induction tbl with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k1, v1⟩
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [fnLookup, h.1]; exact ih h.2

private theorem b3_fnLookup_append_none {a b : List (ByteArray × ByteArray)} {k : ByteArray}
    (h1 : fnLookup a k = none) : fnLookup (a ++ b) k = fnLookup b k := by
  induction a with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k1, v1⟩
    simp only [fnLookup] at h1
    cases hk : (k1 == k)
    · rw [hk] at h1; simp only [List.cons_append, fnLookup, hk]; exact ih h1
    · rw [hk] at h1; simp at h1

private theorem b3_blob3_op60 : whirM2V2_blob3_ops[60]'(by rw [whirM2V2_blob3_ops_size]; decide) = .push (.direct 1) (ByteArray.mk #[0x62]) := rfl
private theorem b3_blob3_op61 : whirM2V2_blob3_ops[61]'(by rw [whirM2V2_blob3_ops_size]; decide) = .opInvoke := rfl

/-- **100% Certified End-to-End `blob3.hex` Execution (`1,096 B`, 62 ops):**
    installs all 20 `blob3` functions onto `fnTable` (60 steps), pushes `0x62`, and invokes
    `EVAL_GKR4_ZK` (`b3Fn19`), returning `(m2v2Gkr4ZkSpec stIn eta24 P).2.1`! -/
theorem whirM2V2_blob3_e2e (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (tail : List (ByteArray × ByteArray))
    (hdisjTail : ∀ id ∈ whirM2V2_blob3_defPairs.map Prod.fst, fnLookup tail id = none)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt rest : List ByteArray) (stIn eta24 : ByteArray) (P : WhirM2V2Gkr4Proof)
    (hVal : (m2v2Gkr4ZkSpec stIn eta24 P).1) :
    let fnIn := (ByteArray.mk #[0x63], whirM2V2_blob3) :: whirM2V2_fnTable ++ tail
    let fnOut := whirM2V2_blob3_fnTable ++ fnIn
    RunsTo (62 + (m2v2Gkr4ZkSpec stIn eta24 P).2.2)
      { ops := whirM2V2_blob3_ops, ip := 0, codeSep := 0,
        stack := eta24 :: m2v2Gkr4ProofBytes P :: stIn :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fnIn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := whirM2V2_blob3_ops, ip := whirM2V2_blob3_ops.size, codeSep := 0,
        stack := (m2v2Gkr4ZkSpec stIn eta24 P).2.1 :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hdisjBase : ∀ id ∈ whirM2V2_blob3_defPairs.map Prod.fst,
      fnLookup ((ByteArray.mk #[0x63], whirM2V2_blob3) :: whirM2V2_fnTable) id = none := by
    have hAll : (whirM2V2_blob3_defPairs.map Prod.fst).all
        (fun id => (ByteArray.mk #[0x63] :: whirM2V2_fnTable.map Prod.fst).all (fun x => !(x == id))) = true := by
      simp only [whirM2V2_blob3_defPairs, whirM2V2_fnTable, List.map_cons, List.map_nil]; decide
    intro id hid
    have h := List.all_eq_true.mp hAll id hid
    exact b3_fnLookup_none_of_keys (tbl := (ByteArray.mk #[0x63], whirM2V2_blob3) :: whirM2V2_fnTable) h
  have hdisj : ∀ id ∈ whirM2V2_blob3_defPairs.map Prod.fst,
      fnLookup ((ByteArray.mk #[0x63], whirM2V2_blob3) :: whirM2V2_fnTable ++ tail) id = none := by
    intro id hid
    change fnLookup (((ByteArray.mk #[0x63], whirM2V2_blob3) :: whirM2V2_fnTable) ++ tail) id = none
    rw [b3_fnLookup_append_none (hdisjBase id hid)]
    exact hdisjTail id hid
  have htbl3 : HasWhirM2V2Blob3Table (whirM2V2_blob3_fnTable ++ (ByteArray.mk #[0x63], whirM2V2_blob3) :: whirM2V2_fnTable ++ tail) :=
    ⟨tail, rfl⟩
  have hlk62 := m2v2B3FnLookup_of_hasBlob3Table htbl3 m2v2B3FnLookup_19
  rw [whirM2V2_blob3_ops_size]
  apply rt_cast_cost (by omega : 60 + (1 + ((1 + (m2v2Gkr4ZkSpec stIn eta24 P).2.2) + 0)) = 62 + (m2v2Gkr4ZkSpec stIn eta24 P).2.2)
  apply runsTo_trans (whirM2V2_blob3_install_table tx idx cfg hcfg _ alt ctrl hact _ hdisj)
  apply rt_push (.direct 1) _ hcfg hact (by decide) b3_blob3_op60 (by decide) (by decide)
  apply rt_invoke cert_m2v2_b3Fn19_EVAL_GKR4_ZK hact (by decide) b3_blob3_op61 hlk62 decode_m2v2B3FnBody_19
    ⟨hcfg, htbl3, rfl, rfl, stIn, eta24, P, rest, hVal, rfl, rfl, rfl⟩
  exact runsTo_refl _

/-! ## Section 6: Input 3 (`GKR4-ZK+CODE_GKR4`, `blob1` `fn92`, `id = 0x38`, 101 ops) -/

/-- Pure algebraic bridge: the 6 unrolled `WITPART_STEP` iterations + `EQ_POLY_LOOP` + `1 - z0`
    in `fn92` compute exact `m2v2EvalWitPartV2Spec z rZc gammaCol`. -/
private theorem fn92_witPart_eq_spec (shared : ByteArray) (hSz : shared.size = 1151) :
    let zBytes := shared.extract 144 576
    let z := m2v2DecodeEF3Slice shared 144 18
    let rZc := m2v2DecodeEF3Slice shared 576 11
    let g0 := decodeEF3_24 (shared.extract 888 912)
    let f (acc g : EF3) (off : Nat) : EF3 :=
      let zb := decodeEF3_24 (zBytes.extract off (off + 24))
      EF3.mul acc (EF3.add (EF3.oneMinus zb) (EF3.mul g zb))
    let a1 := f EF3.one g0 288; let g1 := EF3.mul g0 g0
    let a2 := f a1 g1 312; let g2 := EF3.mul g1 g1
    let a3 := f a2 g2 336; let g3 := EF3.mul g2 g2
    let a4 := f a3 g3 360; let g4 := EF3.mul g3 g3
    let a5 := f a4 g4 384; let g5 := EF3.mul g4 g4
    let colW := f a5 g5 408
    let eqV := m2v2EvalEqList (decodeEF3List (shared.extract 576 840) 11)
                              (decodeEF3List (zBytes.extract 24 288) 11)
    let z0 := decodeEF3_24 (zBytes.extract 0 24)
    EF3.mul (EF3.mul (EF3.oneMinus z0) eqV) colW = m2v2EvalWitPartV2Spec z rZc g0 := by
  have hZEx : ∀ i < 18, (shared.extract 144 576).extract (24 * i) (24 * i + 24) =
      shared.extract (144 + 24 * i) (144 + 24 * (i + 1)) := fun i hi => by
    have h := m2v2_ba_extract_shift shared 144 432 (24 * i) (24 * i + 24) (by omega) (by omega) (by omega)
    simpa [Nat.mul_add, Nat.add_assoc] using h
  have hZGet : ∀ i < 18, (m2v2DecodeEF3Slice shared 144 18).getD i EF3.zero =
      decodeEF3_24 ((shared.extract 144 576).extract (24 * i) (24 * i + 24)) := fun i hi => by
    unfold m2v2DecodeEF3Slice
    simp only [List.getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    rw [hZEx i hi]
  have hDecEq : ∀ (b : ByteArray) (n : Nat), decodeEF3List b n = m2v2DecodeEF3Slice b 0 n := by
    intro b n; induction n with
    | zero => rfl
    | succ k ih =>
      unfold m2v2DecodeEF3Slice at ih ⊢
      simp only [decodeEF3List, List.range_succ, List.map_append, List.map_cons, List.map_nil, Nat.zero_add] at ih ⊢
      rw [ih]
  have hEqRzc : decodeEF3List (shared.extract 576 840) 11 = m2v2DecodeEF3Slice shared 576 11 := by
    rw [hDecEq]; unfold m2v2DecodeEF3Slice
    apply List.map_congr_left; intro i hi
    have hlt : i < 11 := List.mem_range.mp hi
    have h := m2v2_ba_extract_shift shared 576 264 (24 * i) (24 * (i + 1)) (by omega) (by omega) (by omega)
    rw [show 576 + 264 = 840 by decide] at h
    rw [Nat.zero_add, Nat.zero_add, h]
  have hEqZ11 : decodeEF3List ((shared.extract 144 576).extract 24 288) 11 =
      ((m2v2DecodeEF3Slice shared 144 18).drop 1).take 11 := by
    rw [hDecEq]
    apply List.ext_getElem
    · simp [m2v2DecodeEF3Slice]
    · intro i h1 h2
      have hlt : i < 11 := by simp [m2v2DecodeEF3Slice] at h1; exact h1
      simp only [m2v2DecodeEF3Slice, List.getElem_map, List.getElem_range,
                 List.getElem_take, List.getElem_drop, Nat.zero_add]
      let zB := shared.extract 144 576
      have hSz1 : zB.size = 432 := by
        dsimp only [zB]; rw [ba_size_extract shared 144 576 (by omega)]; omega
      have h1a := m2v2_ba_extract_shift zB 24 264 (24 * i) (24 * (i + 1)) (by omega) (by omega) (by omega)
      rw [show 24 + 264 = 288 by decide] at h1a
      have h1b := m2v2_ba_extract_shift shared 144 432 (24 + 24 * i) (24 + 24 * (i + 1)) (by omega) (by omega) (by omega)
      rw [show 144 + 432 = 576 by decide] at h1b
      change decodeEF3_24 ((zB.extract 24 288).extract (24 * i) (24 * (i + 1))) =
             decodeEF3_24 (shared.extract (144 + 24 * (1 + i)) (144 + 24 * (1 + i + 1)))
      rw [h1a]; dsimp only [zB]; rw [h1b]
      rw [show 144 + (24 + 24 * i) = 144 + 24 * (1 + i) by omega,
          show 144 + (24 + 24 * (i + 1)) = 144 + 24 * (1 + i + 1) by omega]
  unfold m2v2EvalWitPartV2Spec
  rw [show List.range 6 = [0, 1, 2, 3, 4, 5] by decide]
  simp only [List.foldl_cons, List.foldl_nil, EF3.sq, ef3OneMinus, EF3.oneMinus]
  rw [hEqRzc, hEqZ11,
      hZGet 0 (by decide), hZGet 12 (by decide), hZGet 13 (by decide),
      hZGet 14 (by decide), hZGet 15 (by decide), hZGet 16 (by decide), hZGet 17 (by decide)]

private theorem b3_rt_define {ops : Array Opcode} {tx : Tx} {idx cs ip c : Nat} {cfg : VmConfig}
    {fn : List (ByteArray × ByteArray)} {fnId fnBody : ByteArray}
    {rest alt : List ByteArray} {stEnd : VmState} {ctrl : List ControlEntry}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opDefine)
    (hlen : fnId.size ≤ 7) (hfresh : fnLookup fn fnId = none)
    (hcont : RunsTo c
      { ops := ops, ip := ip + 1, codeSep := cs, stack := rest, altStack := alt,
        controlStack := ctrl, fnTable := (fnId, fnBody) :: fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      stEnd) :
    RunsTo (1 + c)
      { ops := ops, ip := ip, codeSep := cs, stack := fnId :: fnBody :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      stEnd :=
  runsTo_trans (define_spec _ fnId fnBody rest rfl hact hip hop rfl (Nat.le_trans hlen hcfg.2.2.2) hfresh) hcont

private theorem b3_whirM2V2_no_63 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x63]) = none := by
  apply b3_fnLookup_none_of_keys
  simp only [whirM2V2_fnTable, List.map_cons, List.map_nil]
  decide

private theorem rt_invoke_runs {ops bodyOps : Array Opcode} {tx : Tx} {idx cs ip c1 c2 : Nat} {cfg : VmConfig}
    {fn fnOut : List (ByteArray × ByteArray)} {fnId bodyBytes : ByteArray}
    {sin alt sout altOut : List ByteArray} {stEnd : VmState} {ctrl : List ControlEntry}
    (hact : executionIsActive ctrl = true) (hip : ip < ops.size) (hop : ops[ip]'hip = .opInvoke)
    (hlk : fnLookup fn fnId = some bodyBytes) (hdec : decodeBytecode bodyBytes = some bodyOps)
    (hbody : RunsTo c1
      { ops := bodyOps, ip := 0, codeSep := cs, stack := sin, altStack := alt,
        controlStack := .callFrame ops (ip + 1) cs :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := bodyOps, ip := bodyOps.size, codeSep := cs, stack := sout, altStack := altOut,
        controlStack := .callFrame ops (ip + 1) cs :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none })
    (hcont : RunsTo c2
      { ops := ops, ip := ip + 1, codeSep := cs, stack := sout, altStack := altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      stEnd) :
    RunsTo ((1 + c1) + c2)
      { ops := ops, ip := ip, codeSep := cs, stack := fnId :: sin, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      stEnd := by
  apply runsTo_trans (runsTo_trans (step1_invoke _ fnId bodyBytes bodyOps sin rfl hact hip hop rfl hlk hdec) hbody)
  rw [← Nat.zero_add c2]
  exact runsTo_trans (runsTo_unwind
    { ops := bodyOps, ip := bodyOps.size, codeSep := cs, stack := sout, altStack := altOut,
      controlStack := .callFrame ops (ip + 1) cs :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    ops (ip + 1) cs ctrl rfl (Nat.le_refl _) rfl) hcont

private theorem b3_gkr4_handoff_and_proof_size (stIn eta24 : ByteArray) (P : WhirM2V2Gkr4Proof)
    (hGkrVal : (m2v2Gkr4ZkSpec stIn eta24 P).1) :
    (m2v2Gkr4ZkSpec stIn eta24 P).2.1.size = 1520 ∧ (m2v2Gkr4ProofBytes P).size = M2V2_GKR4_PROOF_BYTES := by
  rcases hGkrVal with ⟨_, _, hetaC, hw0Sz, hinvSz, _, _, _, _, _, _, _, hv0, hv1, hv2, hv3, hv4, hv5⟩
  let eta := decodeEF3_24 eta24
  let st0 := obsSpec stIn P.w0
  let w0s := m2v2DecodeEF3Slice P.w0 0 8
  let w0p := [w0s.getD 0 EF3.zero, w0s.getD 2 EF3.zero, w0s.getD 4 EF3.zero, w0s.getD 6 EF3.zero]
  let w0q := [w0s.getD 1 EF3.zero, w0s.getD 3 EF3.zero, w0s.getD 5 EF3.zero, w0s.getD 7 EF3.zero]
  let S0 : WhirM2V2Gkr4State := {
    st := (sqzEfIter P.k0_2 (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 st0).1).1).1,
    rCur := [(sqzEfIter P.k0_0 st0).2, (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 st0).1).2],
    muCur := (sqzEfIter P.k0_2 (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 st0).1).1).2,
    sHat := EF3.add (m2v2Dot4 (m2v2EvalEq2 (sqzEfIter P.k0_0 st0).2 (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 st0).1).2) w0p)
      (EF3.mul (m2v2Dot4 (m2v2EvalEq2 (sqzEfIter P.k0_0 st0).2 (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 st0).1).2) w0q)
        (sqzEfIter P.k0_2 (sqzEfIter P.k0_1 (sqzEfIter P.k0_0 st0).1).1).2),
    etaPow := EF3.one, gkrAcc := EF3.zero, rPr := [], sPa := [], muN := [], cost := 0
  }
  let S1 := (m2v2Gkr4LayerEval eta S0 P.L0).2.1
  let S2 := (m2v2Gkr4LayerEval eta S1 P.L1).2.1
  let S3 := (m2v2Gkr4LayerEval eta S2 P.L2).2.1
  let S4 := (m2v2Gkr4LayerEval eta S3 P.L3).2.1
  let S5 := (m2v2Gkr4LayerEval eta S4 P.L4).2.1
  have hS1C := b3_layer_step_canon eta S0 P.L0 (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) hv0
  have hS2C := b3_layer_step_canon eta S1 P.L1 hS1C.2.2.2.2.2.2.2.1 hS1C.2.2.2.2.2.2.2.2.1 hS1C.2.2.2.2.2.2.2.2.2.1 hv1
  have hS3C := b3_layer_step_canon eta S2 P.L2 hS2C.2.2.2.2.2.2.2.1 hS2C.2.2.2.2.2.2.2.2.1 hS2C.2.2.2.2.2.2.2.2.2.1 hv2
  have hS4C := b3_layer_step_canon eta S3 P.L3 hS3C.2.2.2.2.2.2.2.1 hS3C.2.2.2.2.2.2.2.2.1 hS3C.2.2.2.2.2.2.2.2.2.1 hv3
  have hS5C := b3_layer_step_canon eta S4 P.L4 hS4C.2.2.2.2.2.2.2.1 hS4C.2.2.2.2.2.2.2.2.1 hS4C.2.2.2.2.2.2.2.2.2.1 hv4
  rcases hv0 with ⟨hu0Sz, hd90Sz, hl0, hb0Sz, _, _, _, hVal0, _, _, _, _, _⟩
  rcases hv1 with ⟨hu1Sz, hd91Sz, hl1, hb1Sz, _, _, _, hVal1, _, _, _, _, _⟩
  rcases hv2 with ⟨hu2Sz, hd92Sz, hl2, hb2Sz, _, _, _, hVal2, _, _, _, _, _⟩
  rcases hv3 with ⟨hu3Sz, hd93Sz, hl3, hb3Sz, _, _, _, hVal3, _, _, _, _, _⟩
  rcases hv4 with ⟨hu4Sz, hd94Sz, hl4, hb4Sz, _, _, _, hVal4, _, _, _, _, _⟩
  rcases hv5 with ⟨hu5Sz, hd95Sz, hl5, hb5Sz, _, _, _, hVal5, _, _, _, _, _⟩
  have hD5 := b3_deg5_rounds_props P.L5.deg5Rounds
    (sqzEfIter P.L5.k9 (Sha256.sha256 (obsSpec S5.st P.L5.u24 ++ ByteArray.mk #[0x00] ++ P.L5.deg9Poly))).1
    (m2v2Gkr4Deg9Eval (EF3.add S5.sHat (decodeEF3_24 P.L5.u24)) (m2v2DecodeEF3Slice P.L5.deg9Poly 0 9)
      (sqzEfIter P.L5.k9 (Sha256.sha256 (obsSpec S5.st P.L5.u24 ++ ByteArray.mk #[0x00] ++ P.L5.deg9Poly))).2)
    (b3_sqzEfIter_size P.L5.k9 _) (sc_ef3_add_canon _ _) hVal5
  have hPk24Sz : ∀ e : EF3, (encodeEF3_24 e).size = 24 := fun e => by
    unfold encodeEF3_24; rw [m2v2_ba_size_append, m2v2_ba_size_append, encodeFp8_size, encodeFp8_size, encodeFp8_size]
  have hEnc24Sz : ∀ xs : List EF3, (m2v2Encode24List xs).size = 24 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons hd tl ih => simp only [m2v2Encode24List, m2v2_ba_size_append, List.length_cons, ih, hPk24Sz]; omega
  constructor
  · have h1 : (m2v2Gkr4Deg5RoundsSpec
        (sqzEfIter P.L5.k9 (Sha256.sha256 (obsSpec S5.st P.L5.u24 ++ ByteArray.mk #[0x00] ++ P.L5.deg9Poly))).1
        (m2v2Gkr4Deg9Eval (EF3.add S5.sHat (decodeEF3_24 P.L5.u24)) (m2v2DecodeEF3Slice P.L5.deg9Poly 0 9)
          (sqzEfIter P.L5.k9 (Sha256.sha256 (obsSpec S5.st P.L5.u24 ++ ByteArray.mk #[0x00] ++ P.L5.deg9Poly))).2)
        P.L5.deg5Rounds).2.2.1.length = 11 := hD5.2.2.1.trans hl5
    have h2 : S5.rPr.length = 30 := by
      rw [hS5C.2.2.2.2.2.2.2.2.2.2.1, hS4C.2.2.2.2.2.2.2.2.2.2.1, hS3C.2.2.2.2.2.2.2.2.2.2.1,
          hS2C.2.2.2.2.2.2.2.2.2.2.1, hS1C.2.2.2.2.2.2.2.2.2.2.1]; rfl
    have h3 : S5.sPa.length = 10 := by
      rw [hS5C.2.2.2.2.2.2.2.2.2.2.2.1, hS4C.2.2.2.2.2.2.2.2.2.2.2.1, hS3C.2.2.2.2.2.2.2.2.2.2.2.1,
          hS2C.2.2.2.2.2.2.2.2.2.2.2.1, hS1C.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
    have h4 : S5.muN.length = 5 := by
      rw [hS5C.2.2.2.2.2.2.2.2.2.2.2.2, hS4C.2.2.2.2.2.2.2.2.2.2.2.2, hS3C.2.2.2.2.2.2.2.2.2.2.2.2,
          hS2C.2.2.2.2.2.2.2.2.2.2.2.2, hS1C.2.2.2.2.2.2.2.2.2.2.2.2]; rfl
    unfold m2v2Gkr4ZkSpec; dsimp only
    repeat rw [m2v2_ba_size_append]
    rw [hEnc24Sz, hEnc24Sz, hEnc24Sz, hEnc24Sz, hPk24Sz, hPk24Sz, hPk24Sz]
    have hStA : (m2v2Gkr4LayerEval eta S5 P.L5).2.2.2.2.2.2.2.2.1.size = 32 := b3_sqzEfIter_size _ _
    have hRscL : (m2v2Gkr4LayerEval eta S5 P.L5).2.2.2.2.2.2.2.1.length = 12 := by
      dsimp only [m2v2Gkr4LayerEval]; rw [List.length_cons, h1]
    change (m2v2Gkr4LayerEval eta S5 P.L5).2.2.2.2.2.2.2.2.1.size +
      24 * ((m2v2Gkr4LayerEval eta S5 P.L5).2.2.2.2.2.2.2.1.length + 1 + 1) + 24 + 24 + 24 +
      24 * S5.rPr.length + 24 * S5.sPa.length + 24 * S5.muN.length = 1520
    rw [hStA, hRscL, h2, h3, h4]
  · unfold m2v2Gkr4ProofBytes M2V2_GKR4_PROOF_BYTES
    repeat rw [m2v2_ba_size_append]
    rw [hw0Sz, hinvSz,
        b3_layerBytes_size _ P.L0 hu0Sz hd90Sz hl0 hb0Sz hVal0,
        b3_layerBytes_size _ P.L1 hu1Sz hd91Sz hl1 hb1Sz hVal1,
        b3_layerBytes_size _ P.L2 hu2Sz hd92Sz hl2 hb2Sz hVal2,
        b3_layerBytes_size _ P.L3 hu3Sz hd93Sz hl3 hb3Sz hVal3,
        b3_layerBytes_size _ P.L4 hu4Sz hd94Sz hl4 hb4Sz hVal4,
        b3_layerBytes_size _ P.L5 hu5Sz hd95Sz hl5 hb5Sz hVal5]

/-- Phase 2a of `fn92` (`ops 25..64`, exact cost `947`):
    verifies `handoffOut = handoffGkr`, slices `zBytes = shared[144..576)`, unpacks `gammaCol`,
    and runs the 6 `WITPART_STEP` iterations producing `colW`. -/
private theorem fn92_phase2a (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fnOut : List (ByteArray × ByteArray)) (hextOut : FnTableExtends whirM2V2_fnTable fnOut)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt : List ByteArray) (shared handoffGkr : ByteArray)
    (hSharedSz : shared.size = 1151)
    (hZCan : ∀ i < 18, (decodeEF3_24 (shared.extract (144 + 24 * i) (144 + 24 * (i + 1)))).canonical)
    (hGammaCan : (decodeEF3_24 (shared.extract 888 912)).canonical) :
    let zBytes := shared.extract 144 576
    let g0 := decodeEF3_24 (shared.extract 888 912)
    let fStep (acc g : EF3) (off : Nat) : EF3 :=
      let zb := decodeEF3_24 (zBytes.extract off (off + 24))
      EF3.mul acc (EF3.add (EF3.oneMinus zb) (EF3.mul g zb))
    let a1 := fStep EF3.one g0 288; let g1 := EF3.mul g0 g0
    let a2 := fStep a1 g1 312; let g2 := EF3.mul g1 g1
    let a3 := fStep a2 g2 336; let g3 := EF3.mul g2 g2
    let a4 := fStep a3 g3 360; let g4 := EF3.mul g3 g3
    let a5 := fStep a4 g4 384; let g5 := EF3.mul g4 g4
    let colW := fStep a5 g5 408
    RunsTo 945
      { ops := m2v2FnOps_92, ip := 25, codeSep := 0,
        stack := [handoffGkr, handoffGkr], altStack := shared :: alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_92, ip := 64, codeSep := 0,
        stack := [encodeScriptNum (pack17 colW), zBytes, shared], altStack := alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let zBytes := shared.extract 144 576
  let g0 := decodeEF3_24 (shared.extract 888 912)
  have hZBytesSz : zBytes.size = 432 := by
    unfold zBytes; rw [ba_size_extract _ 144 576 (by decide), hSharedSz]; rfl
  have hlkB5Out : fnLookup fnOut (ByteArray.mk #[0xb5]) = some m2v2FnBody_33 := hextOut _ _ m2v2FnLookup_33
  have hlk04Out : fnLookup fnOut (ByteArray.mk #[0x04]) = some m2v2FnBody_50 := hextOut _ _ m2v2FnLookup_50
  have hlkB8Out : fnLookup fnOut (ByteArray.mk #[0xb8]) = some m2v2FnBody_36 := hextOut _ _ m2v2FnLookup_36
  have hlk98Out : fnLookup fnOut (ByteArray.mk #[0x98]) = some m2v2FnBody_4 := hextOut _ _ m2v2FnLookup_4
  have hZShift : ∀ i < 18, (decodeEF3_24 (zBytes.extract (24 * i) (24 * i + 24))).canonical := fun i hi => by
    have h := m2v2_ba_extract_shift shared 144 432 (24 * i) (24 * i + 24) (by omega) (by omega) (by omega)
    rw [show 144 + 432 = 576 by decide] at h
    change (decodeEF3_24 ((shared.extract 144 576).extract (24 * i) (24 * i + 24))).canonical
    rw [h, show 144 + (24 * i + 24) = 144 + 24 * (i + 1) by omega]
    exact hZCan i hi
  have hSplitZ1 : (shared.extract 144 shared.size).extract 0 432 = zBytes := by
    rw [hSharedSz]
    have h := m2v2_ba_extract_shift shared 144 (1151 - 144) 0 432 (by omega) (by omega) (by omega)
    rw [show 144 + (1151 - 144) = 1151 by decide, show 144 + 0 = 144 by decide, show 144 + 432 = 576 by decide] at h
    exact h
  have hSZ : m2v2FnOps_92.size = 101 := m2v2FnOps_92_size
  let fStep (acc g : EF3) (off : Nat) : EF3 :=
    let zb := decodeEF3_24 (zBytes.extract off (off + 24))
    EF3.mul acc (EF3.add (EF3.oneMinus zb) (EF3.mul g zb))
  let a1 := fStep EF3.one g0 288; let g1 := EF3.mul g0 g0
  let a2 := fStep a1 g1 312; let g2 := EF3.mul g1 g1
  let a3 := fStep a2 g2 336; let g3 := EF3.mul g2 g2
  let a4 := fStep a3 g3 360; let g4 := EF3.mul g3 g3
  let a5 := fStep a4 g4 384; let g5 := EF3.mul g4 g4
  apply rt_cast_cost (show
    1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+
    ((1+5)+(1+((1+30)+(1+(1+(1+(1+((1+152)+(1+(1+((1+152)+(1+(1+((1+152)+(1+(1+((1+152)+(1+(1+((1+152)+
    (1+(1+((1+111)+(1+0)))))))))))))))))))))))))))))))))))))) = 945 by decide)
  apply rt_eqVerify hact (by rw [hSZ]; decide) (fn92_op_c0 25 (by decide)) rfl
  -- 26..34: FROMALT 0 PICK 144 SPLIT NIP 432 SPLIT DROP (-> zBytes :: shared)
  apply rt_fromAlt hact (by rw [hSZ]; decide) (fn92_op_c0 26 (by decide))
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [hSZ]; decide) (fn92_op_c0 27 (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_pick hcfg hact (by rw [hSZ]; decide) (fn92_op_c0 28 (by decide)) (fitsNum_small 0 (by decide)) rfl
  apply rt_push (.direct 2) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c0 29 (by decide)) (by decide) (by decide); rw [b3_enc_144]
  apply rt_split hcfg hact (by rw [hSZ]; decide) (fn92_op_c0 30 (by decide)) (fitsNum_small 144 (by decide)) (by omega)
  apply rt_nip hact (by rw [hSZ]; decide) (fn92_op_c0 31 (by decide))
  apply rt_push (.direct 2) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c0 32 (by decide)) (by decide) (by decide); rw [b3_enc_432]
  apply rt_split hcfg hact (by rw [hSZ]; decide) (fn92_op_c0 33 (by decide)) (fitsNum_small 432 (by decide))
    (by rw [hSharedSz, ba_size_extract shared 144 1151 (by decide), hSharedSz]; decide)
  apply rt_drop hact (by rw [hSZ]; decide) (fn92_op_c0 34 (by decide))
  rw [hSplitZ1]
  -- 35..42: 1, 2 PICK 888 0xb5 INVOKE (gammaCol24), 4 INVOKE (UNP_EF_PK17 -> g0)
  apply rt_smallInt 1 hact (by rw [hSZ]; decide) (fn92_op_c0 35 (by decide))
  rw [show encodeScriptNum (Int.ofNat 1) = encodeScriptNum (pack17 EF3.one) from by rw [b3_pack17_one]; rfl]
  apply rt_smallInt 2 hact (by rw [hSZ]; decide) (fn92_op_c0 36 (by decide))
  apply rt_pick hcfg hact (by rw [hSZ]; decide) (fn92_op_c0 37 (by decide)) (fitsNum_small 2 (by decide)) rfl
  apply rt_push (.direct 2) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c0 38 (by decide)) (by decide) (by decide); rw [b3_enc_888]
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c0 39 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (by rw [hSZ]; decide) (fn92_op_c1 40 (by decide) (by decide)) hlkB5Out decode_m2v2FnBody_33
    ⟨hcfg, rfl, rfl, rfl, 888, shared, _, fitsNum_small 888 (by decide), by omega, rfl, rfl⟩
  apply rt_smallInt 4 hact (by rw [hSZ]; decide) (fn92_op_c1 41 (by decide) (by decide))
  rw [m2v2_enc_small 4 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hact (by rw [hSZ]; decide) (fn92_op_c1 42 (by decide) (by decide)) hlk04Out decode_m2v2FnBody_50
    ⟨hcfg, rfl, rfl, rfl, shared.extract 888 912, _, by rw [ba_size_extract shared 888 912 (by decide), hSharedSz]; rfl, hGammaCan, rfl, rfl⟩
  -- 43..63: 2 PICK, 5× fn36 (WITPART_STEP_SQ at 288,312,336,360,384), 1× fn4 (WITPART_STEP at 408), DROP
  apply rt_smallInt 2 hact (by rw [hSZ]; decide) (fn92_op_c1 43 (by decide) (by decide))
  apply rt_pick hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 44 (by decide) (by decide)) (fitsNum_small 2 (by decide)) rfl
  apply rt_push (.direct 2) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 45 (by decide) (by decide)) (by decide) (by decide); rw [b3_enc_288]
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 46 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke_runs hact (by rw [hSZ]; decide) (fn92_op_c1 47 (by decide) (by decide)) hlkB8Out decode_m2v2FnBody_36
    (fnSpec_lift_to_ext cert_m2v2_fn36_WITPART_STEP_SQ
      ⟨hcfg, hasWhirM2V2Table_self, rfl, rfl, rfl, zBytes, zBytes, 288, g0, EF3.one, [shared],
       by omega, by omega, fitsNum_small 288 (by decide), hZShift 12 (by decide), hGammaCan, b3_ef3_one_canon, rfl, rfl⟩
      hextOut 0 _ (by simpa [executionIsActive] using hact))
  apply rt_push (.direct 2) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 48 (by decide) (by decide)) (by decide) (by decide); rw [b3_enc_312]
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 49 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke_runs hact (by rw [hSZ]; decide) (fn92_op_c1 50 (by decide) (by decide)) hlkB8Out decode_m2v2FnBody_36
    (fnSpec_lift_to_ext cert_m2v2_fn36_WITPART_STEP_SQ
      ⟨hcfg, hasWhirM2V2Table_self, rfl, rfl, rfl, zBytes, zBytes, 312, g1, a1, [shared],
       by omega, by omega, fitsNum_small 312 (by decide), hZShift 13 (by decide), sc_ef3_mul_canon _ _, sc_ef3_mul_canon _ _, rfl, rfl⟩
      hextOut 0 _ (by simpa [executionIsActive] using hact))
  apply rt_push (.direct 2) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 51 (by decide) (by decide)) (by decide) (by decide); rw [b3_enc_336]
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 52 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke_runs hact (by rw [hSZ]; decide) (fn92_op_c1 53 (by decide) (by decide)) hlkB8Out decode_m2v2FnBody_36
    (fnSpec_lift_to_ext cert_m2v2_fn36_WITPART_STEP_SQ
      ⟨hcfg, hasWhirM2V2Table_self, rfl, rfl, rfl, zBytes, zBytes, 336, g2, a2, [shared],
       by omega, by omega, fitsNum_small 336 (by decide), hZShift 14 (by decide), sc_ef3_mul_canon _ _, sc_ef3_mul_canon _ _, rfl, rfl⟩
      hextOut 0 _ (by simpa [executionIsActive] using hact))
  apply rt_push (.direct 2) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 54 (by decide) (by decide)) (by decide) (by decide); rw [b3_enc_360]
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 55 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke_runs hact (by rw [hSZ]; decide) (fn92_op_c1 56 (by decide) (by decide)) hlkB8Out decode_m2v2FnBody_36
    (fnSpec_lift_to_ext cert_m2v2_fn36_WITPART_STEP_SQ
      ⟨hcfg, hasWhirM2V2Table_self, rfl, rfl, rfl, zBytes, zBytes, 360, g3, a3, [shared],
       by omega, by omega, fitsNum_small 360 (by decide), hZShift 15 (by decide), sc_ef3_mul_canon _ _, sc_ef3_mul_canon _ _, rfl, rfl⟩
      hextOut 0 _ (by simpa [executionIsActive] using hact))
  apply rt_push (.direct 2) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 57 (by decide) (by decide)) (by decide) (by decide); rw [b3_enc_384]
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 58 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke_runs hact (by rw [hSZ]; decide) (fn92_op_c1 59 (by decide) (by decide)) hlkB8Out decode_m2v2FnBody_36
    (fnSpec_lift_to_ext cert_m2v2_fn36_WITPART_STEP_SQ
      ⟨hcfg, hasWhirM2V2Table_self, rfl, rfl, rfl, zBytes, zBytes, 384, g4, a4, [shared],
       by omega, by omega, fitsNum_small 384 (by decide), hZShift 16 (by decide), sc_ef3_mul_canon _ _, sc_ef3_mul_canon _ _, rfl, rfl⟩
      hextOut 0 _ (by simpa [executionIsActive] using hact))
  apply rt_push (.direct 2) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 60 (by decide) (by decide)) (by decide) (by decide); rw [b3_enc_408]
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 61 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke_runs hact (by rw [hSZ]; decide) (fn92_op_c1 62 (by decide) (by decide)) hlk98Out decode_m2v2FnBody_4
    (fnSpec_lift_to_ext cert_m2v2_fn4_WITPART_STEP
      ⟨hcfg, hasWhirM2V2Table_self, rfl, rfl, rfl, zBytes, 408, g5, a5, zBytes :: [shared],
       by omega, by omega, fitsNum_small 408 (by decide), hZShift 17 (by decide), sc_ef3_mul_canon _ _, sc_ef3_mul_canon _ _, rfl, rfl⟩
      hextOut 0 _ (by simpa [executionIsActive] using hact))
  apply rt_drop hact (by rw [hSZ]; decide) (fn92_op_c1 63 (by decide) (by decide))
  exact runsTo_refl _

/-- Phase 2b of `fn92` (`ops 64..101`, exact cost `1994`, parameterized over abstract `colW`):
    runs `EQ_POLY_LOOP` on `(rZc, z[1..12))`, multiplies by `(1 - z_0)` and `colW`,
    checks `in2.aux96Alfw[72..96)`, verifies empty stack, and returns `[1]`. -/
private theorem fn92_phase2b (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fnOut : List (ByteArray × ByteArray)) (hextOut : FnTableExtends whirM2V2_fnTable fnOut)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt : List ByteArray) (inp2 : TxInput) (shared : ByteArray) (colW eqV : EF3)
    (hIn2 : tx.inputs[2]? = some inp2)
    (hSharedSz : shared.size = 1151)
    (hIn2Sz : 5529 ≤ inp2.unlockingBytecode.size ∧ inp2.unlockingBytecode.size ≤ 10000)
    (hIn2Pref : inp2.unlockingBytecode.extract 5431 5433 = ByteArray.mk #[0x4c, 0x60])
    (hZCan : ∀ i < 18, (decodeEF3_24 (shared.extract (144 + 24 * i) (144 + 24 * (i + 1)))).canonical)
    (hRzcCan : ∀ i < 11, (decodeEF3_24 (shared.extract (576 + 24 * i) (576 + 24 * (i + 1)))).canonical)
    (hColWC : colW.canonical)
    (hEqV : eqV = m2v2EvalEqList (decodeEF3List (shared.extract 576 840) 11)
                                 (decodeEF3List ((shared.extract 144 576).extract 24 288) 11))
    (hWitEq : (inp2.unlockingBytecode.extract 5433 5529).extract 72 96 =
      encodeEF3_24 (EF3.mul (EF3.mul (EF3.oneMinus (decodeEF3_24 ((shared.extract 144 576).extract 0 24))) eqV) colW)) :
    RunsTo 1996
      { ops := m2v2FnOps_92, ip := 64, codeSep := 0,
        stack := [encodeScriptNum (pack17 colW), shared.extract 144 576, shared], altStack := alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_92, ip := m2v2FnOps_92.size, codeSep := 0,
        stack := [encodeScriptNum 1], altStack := alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let zBytes := shared.extract 144 576
  have hZBytesSz : zBytes.size = 432 := by
    unfold zBytes; rw [ba_size_extract _ 144 576 (by decide), hSharedSz]; rfl
  have hAux96Sz : (inp2.unlockingBytecode.extract 5433 5529).size = 96 := by
    rw [ba_size_extract _ 5433 5529 (by decide)]; omega
  have hlkA5Out : fnLookup fnOut (ByteArray.mk #[0xa5]) = some m2v2FnBody_17 := hextOut _ _ m2v2FnLookup_17
  have hlk1EOut : fnLookup fnOut (ByteArray.mk #[0x1e]) = some m2v2FnBody_71 := hextOut _ _ m2v2FnLookup_71
  have hlk08Out : fnLookup fnOut (ByteArray.mk #[0x08]) = some m2v2FnBody_54 := hextOut _ _ m2v2FnLookup_54
  have hlk99Out : fnLookup fnOut (ByteArray.mk #[0x99]) = some m2v2FnBody_5 := hextOut _ _ m2v2FnLookup_5
  have hlk00Out : fnLookup fnOut ByteArray.empty = some m2v2FnBody_46 := hextOut _ _ m2v2FnLookup_46
  have hlk05Out : fnLookup fnOut (ByteArray.mk #[0x05]) = some m2v2FnBody_51 := hextOut _ _ m2v2FnLookup_51
  have hlk9BOut : fnLookup fnOut (ByteArray.mk #[0x9b]) = some m2v2FnBody_7 := hextOut _ _ m2v2FnLookup_7
  have hZShift : ∀ i < 18, (decodeEF3_24 (zBytes.extract (24 * i) (24 * i + 24))).canonical := fun i hi => by
    have h := m2v2_ba_extract_shift shared 144 432 (24 * i) (24 * i + 24) (by omega) (by omega) (by omega)
    rw [show 144 + 432 = 576 by decide] at h
    change (decodeEF3_24 ((shared.extract 144 576).extract (24 * i) (24 * i + 24))).canonical
    rw [h, show 144 + (24 * i + 24) = 144 + 24 * (i + 1) by omega]
    exact hZCan i hi
  have hZ11Sz : (zBytes.extract 24 288).size = 264 := by
    rw [ba_size_extract zBytes 24 288 (by decide), hZBytesSz]; rfl
  have hRzcSz : (shared.extract 576 840).size = 264 := by
    rw [ba_size_extract shared 576 840 (by decide), hSharedSz]; rfl
  have hZ11Can : ∀ i < 11, (decodeEF3_24 ((zBytes.extract 24 288).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    have h := m2v2_ba_extract_shift zBytes 24 264 (24 * i) (24 * (i + 1)) (by omega) (by omega) (by omega)
    rw [show 24 + 264 = 288 by decide] at h
    rw [h, show 24 + 24 * i = 24 * (i + 1) by omega, show 24 + 24 * (i + 1) = 24 * (i + 1) + 24 by omega]
    exact hZShift (i + 1) (by omega)
  have hRzcCan' : ∀ i < 11, (decodeEF3_24 ((shared.extract 576 840).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    have h := m2v2_ba_extract_shift shared 576 264 (24 * i) (24 * (i + 1)) (by omega) (by omega) (by omega)
    rw [show 576 + 264 = 840 by decide] at h
    rw [h]
    exact hRzcCan i hi
  have hSplitZ11 : (zBytes.extract 24 zBytes.size).extract 0 264 = zBytes.extract 24 288 := by
    rw [hZBytesSz]
    have h := m2v2_ba_extract_shift zBytes 24 (432 - 24) 0 264 (by omega) (by omega) (by omega)
    rw [show 24 + (432 - 24) = 432 by decide, show 24 + 0 = 24 by decide, show 24 + 264 = 288 by decide] at h
    exact h
  have hSZ : m2v2FnOps_92.size = 101 := m2v2FnOps_92_size
  let z0 := decodeEF3_24 (zBytes.extract 0 24)
  have hZ0C : z0.canonical := hZShift 0 (by decide)
  have homZ0C : (EF3.oneMinus z0).canonical := by
    unfold EF3.oneMinus EF3.sub EF3.one fSub EF3.canonical FpCanon
    exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have hEqVC : eqV.canonical := by
    rw [hEqV]
    have hGo : ∀ xs ys : List EF3, (m2v2EvalEqList xs ys).canonical := fun xs ys => by
      unfold m2v2EvalEqList
      have hFold : ∀ (l : List (EF3 × EF3)) (acc : EF3), acc.canonical →
          (l.foldl (fun a p => EF3.mul a (EF3.add (EF3.mul p.1 p.2) (EF3.mul (ef3OneMinus p.1) (ef3OneMinus p.2)))) acc).canonical := by
        intro l; induction l with
        | nil => intro acc ha; exact ha
        | cons hd tl ih => intro acc _; exact ih _ (sc_ef3_mul_canon _ _)
      exact hFold _ EF3.one b3_ef3_one_canon
    exact hGo _ _
  rw [hSZ]
  apply rt_cast_cost (show
    1+(1+((1+6)+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+(5+163*11))+(1+(1+(1+((1+22)+
    (1+((1+31)+(1+(1+((1+34)+(1+(1+((1+34)+(1+((1+21)+(1+((1+13)+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))))))))))))))))))))))))
    = 1996 by decide)
  -- 64..76: ROT 0xa5 INVOKE (rZcBytes), 2 PICK 24 SPLIT NIP 264 SPLIT DROP (z[1..12)), 0x1e INVOKE (EQ_POLY_LOOP)
  apply rt_rot hact (by rw [hSZ]; decide) (fn92_op_c1 64 (by decide) (by decide))
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 65 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn17_SLICE_576_264 hact (by rw [hSZ]; decide) (fn92_op_c1 66 (by decide) (by decide)) hlkA5Out decode_m2v2FnBody_17
    ⟨hcfg, rfl, rfl, rfl, shared, _, by omega, rfl, rfl⟩
  apply rt_smallInt 2 hact (by rw [hSZ]; decide) (fn92_op_c1 67 (by decide) (by decide))
  apply rt_pick hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 68 (by decide) (by decide)) (fitsNum_small 2 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 69 (by decide) (by decide)) (by decide) (by decide); rw [b3_enc_24]
  apply rt_split hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 70 (by decide) (by decide)) (fitsNum_small 24 (by decide)) (by rw [show (shared.extract 144 576).size = 432 from hZBytesSz]; decide)
  apply rt_nip hact (by rw [hSZ]; decide) (fn92_op_c1 71 (by decide) (by decide))
  apply rt_push (.direct 2) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 72 (by decide) (by decide)) (by decide) (by decide); rw [b3_enc_264]
  apply rt_split hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 73 (by decide) (by decide)) (fitsNum_small 264 (by decide))
    (by rw [show (shared.extract 144 576).size = 432 from hZBytesSz, ba_size_extract zBytes 24 432 (by decide), hZBytesSz]; decide)
  apply rt_drop hact (by rw [hSZ]; decide) (fn92_op_c1 74 (by decide) (by decide))
  rw [hSplitZ11]
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 75 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke_runs hact (by rw [hSZ]; decide) (fn92_op_c1 76 (by decide) (by decide)) hlk1EOut decode_m2v2FnBody_71
    (fnSpec_lift_to_ext cert_m2v2_fn71_EQ_POLY_LOOP
      ⟨hcfg, hasWhirM2V2Table_self, rfl, rfl, 11, shared.extract 576 840, zBytes.extract 24 288, _,
       by decide, by decide, hRzcSz, hZ11Sz, hRzcCan', hZ11Can, rfl, rfl, rfl⟩
      hextOut 0 _ (by simpa [executionIsActive] using hact))
  rw [← hEqV]
  -- 77..90: ROT 0 8 INVOKE (z0), 0x99 INVOKE (1-z0), SWAP 0 INVOKE ((1-z0)*eq), SWAP 0 INVOKE (*colW), 5 INVOKE (enc24)
  apply rt_rot hact (by rw [hSZ]; decide) (fn92_op_c1 77 (by decide) (by decide))
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [hSZ]; decide) (fn92_op_c1 78 (by decide) (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_smallInt 8 hact (by rw [hSZ]; decide) (fn92_op_c1 79 (by decide) (by decide))
  rw [m2v2_enc_small 8 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by rw [hSZ]; decide) (fn92_op_c2 80 (by decide) (by decide)) hlk08Out decode_m2v2FnBody_54
    ⟨hcfg, rfl, rfl, rfl, zBytes, 0, _, by omega, fitsNum_small 0 (by decide), rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c2 81 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke_runs hact (by rw [hSZ]; decide) (fn92_op_c2 82 (by decide) (by decide)) hlk99Out decode_m2v2FnBody_5
    (fnSpec_lift_to_ext cert_m2v2_fn5_ONE_MINUS_PK
      ⟨hcfg, hasWhirM2V2Table_self, rfl, rfl, rfl, z0, _, hZ0C, rfl, rfl⟩
      hextOut 0 _ (by simpa [executionIsActive] using hact))
  apply rt_swap hact (by rw [hSZ]; decide) (fn92_op_c2 83 (by decide) (by decide))
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [hSZ]; decide) (fn92_op_c2 84 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by rw [hSZ]; decide) (fn92_op_c2 85 (by decide) (by decide)) hlk00Out decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 (EF3.oneMinus z0), pack17 eqV, _, by decide, by decide, by decide,
     pack17_packedBound _ homZ0C, pack17_packedBound _ hEqVC, rfl,
     by rw [sc_unpack17_pack17 homZ0C, sc_unpack17_pack17 hEqVC]⟩
  apply rt_swap hact (by rw [hSZ]; decide) (fn92_op_c2 86 (by decide) (by decide))
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [hSZ]; decide) (fn92_op_c2 87 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by rw [hSZ]; decide) (fn92_op_c2 88 (by decide) (by decide)) hlk00Out decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 (EF3.mul (EF3.oneMinus z0) eqV), pack17 colW, _, by decide, by decide, by decide,
     pack17_packedBound _ (sc_ef3_mul_canon _ _), pack17_packedBound _ hColWC, rfl,
     by rw [sc_unpack17_pack17 (sc_ef3_mul_canon _ _), sc_unpack17_pack17 hColWC]⟩
  apply rt_smallInt 5 hact (by rw [hSZ]; decide) (fn92_op_c2 89 (by decide) (by decide))
  rw [m2v2_enc_small 5 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn51_PK_EF17 hact (by rw [hSZ]; decide) (fn92_op_c2 90 (by decide) (by decide)) hlk05Out decode_m2v2FnBody_51
    ⟨hcfg, rfl, rfl, rfl, _, _, sc_ef3_mul_canon _ _, rfl, rfl⟩
  -- 91..100: 0x9b INVOKE (READ_IN2_AUX96), 72 SPLIT NIP, EQUALVERIFY, DEPTH NOT VERIFY 1
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c2 91 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn7_READ_IN2_AUX96 hact (by rw [hSZ]; decide) (fn92_op_c2 92 (by decide) (by decide)) hlk9BOut decode_m2v2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, inp2, _, hIn2, hIn2Sz.1, hIn2Sz.2, hIn2Pref, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c2 93 (by decide) (by decide)) (by decide) (by decide); rw [b3_enc_72]
  apply rt_split hcfg hact (by rw [hSZ]; decide) (fn92_op_c2 94 (by decide) (by decide)) (fitsNum_small 72 (by decide)) (by omega)
  apply rt_nip hact (by rw [hSZ]; decide) (fn92_op_c2 95 (by decide) (by decide))
  apply rt_eqVerify hact (by rw [hSZ]; decide) (fn92_op_c2 96 (by decide) (by decide))
    (by rw [hAux96Sz]; exact hWitEq.symm)
  apply rt_depth hact (by rw [hSZ]; decide) (fn92_op_c2 97 (by decide) (by decide))
  apply rt_not hcfg hact (by rw [hSZ]; decide) (fn92_op_c2 98 (by decide) (by decide)) (fitsNum_small 0 (by decide))
  apply rt_verify hact (by rw [hSZ]; decide) (fn92_op_c2 99 (by decide) (by decide))
    (by rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = Int.ofNat 1 by decide, m2v2_enc_small 1 (by decide) (by decide)]; decide)
  apply rt_smallInt 1 hact (by rw [hSZ]; decide) (fn92_op_c2 100 (by decide) (by decide))
  apply runsTo_refl_eq; congr 1

/-- Phase 2 of `fn92` (`ops 25..101`, exact cost `2941`): composition of `fn92_phase2a` and `fn92_phase2b`. -/
private theorem fn92_phase2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fnOut : List (ByteArray × ByteArray)) (hextOut : FnTableExtends whirM2V2_fnTable fnOut)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt : List ByteArray) (inp2 : TxInput) (shared handoffGkr : ByteArray)
    (hIn2 : tx.inputs[2]? = some inp2)
    (hSharedSz : shared.size = 1151)
    (hIn2Sz : 5529 ≤ inp2.unlockingBytecode.size ∧ inp2.unlockingBytecode.size ≤ 10000)
    (hIn2Pref : inp2.unlockingBytecode.extract 5431 5433 = ByteArray.mk #[0x4c, 0x60])
    (hZCan : ∀ i < 18, (decodeEF3_24 (shared.extract (144 + 24 * i) (144 + 24 * (i + 1)))).canonical)
    (hRzcCan : ∀ i < 11, (decodeEF3_24 (shared.extract (576 + 24 * i) (576 + 24 * (i + 1)))).canonical)
    (hGammaCan : (decodeEF3_24 (shared.extract 888 912)).canonical)
    (hWitEq : (inp2.unlockingBytecode.extract 5433 5529).extract 72 96 =
      encodeEF3_24 (m2v2EvalWitPartV2Spec
        (m2v2DecodeEF3Slice shared 144 18)
        (m2v2DecodeEF3Slice shared 576 11)
        (decodeEF3_24 (shared.extract 888 912)))) :
    RunsTo 2941
      { ops := m2v2FnOps_92, ip := 25, codeSep := 0,
        stack := [handoffGkr, handoffGkr], altStack := shared :: alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_92, ip := m2v2FnOps_92.size, codeSep := 0,
        stack := [encodeScriptNum 1], altStack := alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hWitBridge := fn92_witPart_eq_spec shared hSharedSz
  apply rt_cast_cost (show 945 + 1996 = 2941 by decide)
  apply runsTo_trans (fn92_phase2a tx idx cfg hcfg fnOut hextOut ctrl hact alt shared handoffGkr hSharedSz hZCan hGammaCan)
  exact fn92_phase2b tx idx cfg hcfg fnOut hextOut ctrl hact alt inp2 shared _ _
    hIn2 hSharedSz hIn2Sz hIn2Pref hZCan hRzcCan (sc_ef3_mul_canon _ _) rfl (by rw [hWitBridge]; exact hWitEq)

/-- **100% Certified Input 3 (`GKR4-ZK+CODE_GKR4`, `blob1` `fn92`, `id = 0x38`, 101 ops):**
    Verifies `SHA256(codeBlob3) = whirM2V2_blob3Hash`, installs & executes `blob3.hex` (`20` defs +
    6-layer Libra §4.3 ZK-GKR4 proof `7,272 B` → `1,520 B` `handoffGkr`), verifies `handoffGkr`,
    evaluates the 64-column witness weight `m2v2EvalWitPartV2Spec z rZc gammaCol` against
    `in2.aux96Alfw[72..96)`, and returns clean `1` — proving `WhirM2V2RoleGkr4Valid`! -/
theorem cert_m2v2_fn92_ROLE_GKR4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (tail : List (ByteArray × ByteArray))
    (hdisj63 : fnLookup tail (ByteArray.mk #[0x63]) = none)
    (hdisjB3 : ∀ id ∈ whirM2V2_blob3_defPairs.map Prod.fst, fnLookup tail id = none)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt : List ByteArray) (inp0 inp2 : TxInput) (P : WhirM2V2Gkr4Proof)
    (hIn0 : tx.inputs[0]? = some inp0)
    (hIn2 : tx.inputs[2]? = some inp2)
    (hIn0Sz : 9273 ≤ inp0.unlockingBytecode.size ∧ inp0.unlockingBytecode.size ≤ 10000)
    (hIn0Pref : inp0.unlockingBytecode.extract 8119 8122 = ByteArray.mk #[0x4d, 0x7f, 0x04])
    (hIn2Sz : 5529 ≤ inp2.unlockingBytecode.size ∧ inp2.unlockingBytecode.size ≤ 10000)
    (hIn2Pref : inp2.unlockingBytecode.extract 5431 5433 = ByteArray.mk #[0x4c, 0x60])
    (hZCan : ∀ i < 18, (decodeEF3_24 ((inp0.unlockingBytecode.extract 8122 9273).extract (144 + 24 * i) (144 + 24 * (i + 1)))).canonical)
    (hRzcCan : ∀ i < 11, (decodeEF3_24 ((inp0.unlockingBytecode.extract 8122 9273).extract (576 + 24 * i) (576 + 24 * (i + 1)))).canonical)
    (hGammaCan : (decodeEF3_24 ((inp0.unlockingBytecode.extract 8122 9273).extract 888 912)).canonical)
    (hGkrVal : (m2v2Gkr4ZkSpec
      ((inp0.unlockingBytecode.extract 8122 9273).extract 64 96)
      ((inp0.unlockingBytecode.extract 8122 9273).extract 912 936) P).1)
    (hWitEq : (inp2.unlockingBytecode.extract 5433 5529).extract 72 96 =
      encodeEF3_24 (m2v2EvalWitPartV2Spec
        (m2v2DecodeEF3Slice (inp0.unlockingBytecode.extract 8122 9273) 144 18)
        (m2v2DecodeEF3Slice (inp0.unlockingBytecode.extract 8122 9273) 576 11)
        (decodeEF3_24 ((inp0.unlockingBytecode.extract 8122 9273).extract 888 912)))) :
    let shared := inp0.unlockingBytecode.extract 8122 9273
    let stBeforeGkr := shared.extract 64 96
    let eta24 := shared.extract 912 936
    let handoffGkr := (m2v2Gkr4ZkSpec stBeforeGkr eta24 P).2.1
    let fnIn := whirM2V2_fnTable ++ tail
    let fnOut := whirM2V2_blob3_fnTable ++ (ByteArray.mk #[0x63], whirM2V2_blob3) :: whirM2V2_fnTable ++ tail
    RunsTo (3051 + (m2v2Gkr4ZkSpec stBeforeGkr eta24 P).2.2)
      { ops := m2v2FnOps_92, ip := 0, codeSep := 0,
        stack := [whirM2V2_blob3, m2v2Gkr4ProofBytes P, handoffGkr], altStack := alt,
        controlStack := ctrl, fnTable := fnIn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_92, ip := m2v2FnOps_92.size, codeSep := 0,
        stack := [encodeScriptNum 1], altStack := alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } ∧
    WhirM2V2RoleGkr4Valid tx handoffGkr (m2v2Gkr4ProofBytes P) whirM2V2_blob3 := by
  let shared := inp0.unlockingBytecode.extract 8122 9273
  let stBeforeGkr := shared.extract 64 96
  let eta24 := shared.extract 912 936
  let handoffGkr := (m2v2Gkr4ZkSpec stBeforeGkr eta24 P).2.1
  have hSharedSz : shared.size = 1151 := by
    unfold shared; rw [ba_size_extract _ 8122 9273 (by decide)]; omega
  have hAux96Sz : (inp2.unlockingBytecode.extract 5433 5529).size = 96 := by
    rw [ba_size_extract _ 5433 5529 (by decide)]; omega
  have hProofAndHandoffSz := b3_gkr4_handoff_and_proof_size stBeforeGkr eta24 P hGkrVal
  refine ⟨?_, ⟨whirM2V2_sha256_blob3, hProofAndHandoffSz.1, hProofAndHandoffSz.2,
    inp0, inp2, hIn0, hIn2, hSharedSz, hAux96Sz, hWitEq⟩⟩
  let fnIn := whirM2V2_fnTable ++ tail
  let fnMid := (ByteArray.mk #[0x63], whirM2V2_blob3) :: fnIn
  let fnOut := whirM2V2_blob3_fnTable ++ fnMid
  have htblIn : HasWhirM2V2Table fnIn := ⟨tail, rfl⟩
  have htblOut : HasWhirM2V2Blob3Table fnOut := ⟨tail, rfl⟩
  have hextMid : FnTableExtends whirM2V2_fnTable fnMid := fnTableExtends_cons_63 htblIn
  have hextOut : FnTableExtends whirM2V2_fnTable fnOut := fnTableExtends_blob3 htblOut
  have hNo63 : fnLookup fnIn (ByteArray.mk #[0x63]) = none :=
    (b3_fnLookup_append_none b3_whirM2V2_no_63).trans hdisj63
  have hlk63Mid : fnLookup fnMid (ByteArray.mk #[0x63]) = some whirM2V2_blob3 := by simp [fnMid, fnLookup]
  have hlkB9Mid : fnLookup fnMid (ByteArray.mk #[0xb9]) = some m2v2FnBody_37 := hextMid _ _ m2v2FnLookup_37
  have hlk95Mid : fnLookup fnMid (ByteArray.mk #[0x95]) = some m2v2FnBody_1 := hextMid _ _ m2v2FnLookup_1
  have hlkB5Mid : fnLookup fnMid (ByteArray.mk #[0xb5]) = some m2v2FnBody_33 := hextMid _ _ m2v2FnLookup_33
  have hSZ : m2v2FnOps_92.size = 101 := m2v2FnOps_92_size
  apply rt_cast_cost (b3_cost_role (m2v2Gkr4ZkSpec stBeforeGkr eta24 P).2.2)
  -- 0..6: DEPTH 3 NUMEQUALVERIFY DUP SHA256 PUSH(blob3Hash) EQUALVERIFY
  apply rt_depth hact (by rw [hSZ]; decide) (fn92_op_c0 0 (by decide))
  apply rt_smallInt 3 hact (by rw [hSZ]; decide) (fn92_op_c0 1 (by decide))
  apply rt_numEqVerify hcfg hact (by rw [hSZ]; decide) (fn92_op_c0 2 (by decide)) (fitsNum_small 3 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_dup hact (by rw [hSZ]; decide) (fn92_op_c0 3 (by decide))
  apply rt_sha256 hact (by rw [hSZ]; decide) (fn92_op_c0 4 (by decide))
  apply rt_push (.direct 32) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c0 5 (by decide)) (by decide) (by decide)
  apply rt_eqVerify hact (by rw [hSZ]; decide) (fn92_op_c0 6 (by decide)) whirM2V2_sha256_blob3
  -- 7..8: PUSH(0x63) DEFINE
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c0 7 (by decide)) (by decide) (by decide)
  apply b3_rt_define hcfg hact (by rw [hSZ]; decide) (fn92_op_c0 8 (by decide)) (by decide) hNo63
  -- 9..16: 0xb9 INVOKE (READ_HEAD_SHARED), DUP TOALT, DUP 64 0x95 INVOKE (SLICE_32 -> stBeforeGkr)
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c0 9 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn37_READ_HEAD_SHARED hact (by rw [hSZ]; decide) (fn92_op_c0 10 (by decide)) hlkB9Mid decode_m2v2FnBody_37
    ⟨hcfg, rfl, rfl, rfl, inp0, _, hIn0, hIn0Sz.1, hIn0Sz.2, hIn0Pref, rfl, rfl⟩
  apply rt_dup hact (by rw [hSZ]; decide) (fn92_op_c0 11 (by decide))
  apply rt_toAlt hact (by rw [hSZ]; decide) (fn92_op_c0 12 (by decide))
  apply rt_dup hact (by rw [hSZ]; decide) (fn92_op_c0 13 (by decide))
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c0 14 (by decide)) (by decide) (by decide); rw [b3_enc_64]
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c0 15 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn1_SLICE_32 hact (by rw [hSZ]; decide) (fn92_op_c0 16 (by decide)) hlk95Mid decode_m2v2FnBody_1
    ⟨hcfg, rfl, rfl, rfl, shared, 64, _, by omega, fitsNum_small 64 (by decide), rfl, rfl⟩
  -- 17..24: ROT 2 ROLL 912 0xb5 INVOKE (eta24), 0x63 INVOKE (blob3_e2e)
  apply rt_rot hact (by rw [hSZ]; decide) (fn92_op_c0 17 (by decide))
  apply rt_smallInt 2 hact (by rw [hSZ]; decide) (fn92_op_c0 18 (by decide))
  apply rt_roll hcfg hact (by rw [hSZ]; decide) (fn92_op_c0 19 (by decide)) (fitsNum_small 2 (by decide)) rfl
  apply rt_push (.direct 2) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c0 20 (by decide)) (by decide) (by decide); rw [b3_enc_912]
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c0 21 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (by rw [hSZ]; decide) (fn92_op_c0 22 (by decide)) hlkB5Mid decode_m2v2FnBody_33
    ⟨hcfg, rfl, rfl, rfl, 912, shared, _, fitsNum_small 912 (by decide), by omega, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by rw [hSZ]; decide) (fn92_op_c0 23 (by decide)) (by decide) (by decide)
  apply rt_invoke_runs hact (by rw [hSZ]; decide) (fn92_op_c0 24 (by decide)) hlk63Mid whirM2V2_blob3_decode
    (whirM2V2_blob3_e2e tx idx cfg hcfg tail hdisjB3 _ (by simpa [executionIsActive] using hact) (shared :: alt) [handoffGkr] stBeforeGkr eta24 P hGkrVal)
  exact fn92_phase2 tx idx cfg hcfg fnOut hextOut ctrl hact alt inp2 shared handoffGkr
    hIn2 hSharedSz hIn2Sz hIn2Pref hZCan hRzcCan hGammaCan hWitEq

end CashVM.WhirM2Blake3V2Cert

