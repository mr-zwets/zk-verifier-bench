import CashVM.WhirM2Blake3V2CertRoleT1Part1
import CashVM.WhirM2Blake3V2ShaBlob34

/-!
# Certified `whir-m2-blake3-v2` `ROLE_T1` (`fn94`, `id=0x3a`, 679 ops) — IN 6, IN 7 & Unified Theorem

Completes **190 / 190 functions** (`18,842 / 18,842 B`, 100% separate-specification CashVM
certification) for `whir-m2-blake3-v2`:

1. Chunked inactive control-stack skippers (`fn94_skip_4_316`, `fn94_skip_318_503`,
   `fn94_skip_51_61`, `fn94_skip_63_247`, and inner loop branch skippers).
2. **`fn94_branch_T1A`** (**IN 6 `T1-A+CODE_FIN`**, `ip = 4..317`): witness framing (`2016 B`,
   `1472 B`, `2800 B`, `248 B`), `SHA256(blob4)` hash lock (`whirM2V2_sha256_blob4`) + `blob4`
   installation (`HasWhirM2V2Blob4Table fn4`), `READ_HEAD_SHARED`, `PARSE_T0_QLIST`, Tree-0B
   `gamma1`-weighted `eq`-power sum verification against `out6[0..24)` (both `n0B = 0` and
   `n0B > 0`), `PARSE_T1_QLIST`, `CHECK_ZEROPAD` on `leaves1A`, 400 B SHA-256 leaf hashing +
   zero-pad matching `out6[24..248)`.
3. **`fn94_branch_T1B`** (**IN 7 `T1-B+MK1`**, `ip = 318..504`): witness framing (`2800 B`, `2 B`),
   cross-input `blob4` load from IN 6 (`3053..6400`) + installation, 2-shard Tree-1 Merkle sibling
   reassembly (`IN7` `7104 B` + `IN6` `1472 B`) via `SPLIT_CHECK_ZEROPAD`, `PARSE_T1_QLIST`,
   `CHECK_ZEROPAD` on `leaves1B`, 400 B SHA-256 leaf hashing + `READ_IN6_T1A_OUT` merge,
   `(q1_i, h1_i)` interleaving, height-23 `MERKLE_PRUNED_N` (`fn84`) against `shared[32..64)`.
4. **`cert_m2v2_fn94_ROLE_T1`**: unified theorem covering BOTH IN 6 (`idx = 6`,
   `WhirM2V2RoleT1AValid`) and IN 7 (`idx = 7`, `WhirM2V2RoleT1BValid`), dispatching `0..3`,
   running the selected branch, and concluding with `fn94_epilogue` (`505..679`).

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

/-! ## Section 1: Chunked Inactive Skippers & Constants for `fn94` -/

private theorem ip94 (n : Nat) (h : n < 679) : n < m2v2FnOps_94.size := by
  rw [m2v2FnOps_94_size]; exact h

private theorem t1_toBool_one' : toBool (encodeScriptNum 1) = true :=
  (toBool_encode_iff 1).mpr (by decide)

private theorem t1_toBool_zero' : toBool (encodeScriptNum 0) = false :=
  Bool.eq_false_iff.mpr (fun h => by have := (toBool_encode_iff 0).mp h; omega)

private theorem t1_ofNat_beq0 (n : Nat) (h : n ≠ 0) : (Int.ofNat n == 0) = false := by
  cases n with
  | zero => exact absurd rfl h
  | succ _ => rfl

private theorem t1_enc_1472 : ByteArray.mk #[0xc0, 0x05] = encodeScriptNum (Int.ofNat 1472) :=
  (encodeScriptNum_of_pos_bytes 1472 [0xc0, 0x05] (ByteArray.mk #[0xc0, 0x05])
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem t1_enc_2800 : ByteArray.mk #[0xf0, 0x0a] = encodeScriptNum (Int.ofNat 2800) :=
  (encodeScriptNum_of_pos_bytes 2800 [0xf0, 0x0a] (ByteArray.mk #[0xf0, 0x0a])
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem t1_enc_248 : ByteArray.mk #[0xf8, 0x00] = encodeScriptNum (Int.ofNat 248) :=
  (encodeScriptNum_of_pos_bytes 248 [0xf8] (ByteArray.mk #[0xf8, 0x00])
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem t1_enc_3053 : ByteArray.mk #[0xed, 0x0b] = encodeScriptNum (Int.ofNat 3053) :=
  (encodeScriptNum_of_pos_bytes 3053 [0xed, 0x0b] (ByteArray.mk #[0xed, 0x0b])
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem t1_enc_3344 : ByteArray.mk #[0x10, 0x0d] = encodeScriptNum (Int.ofNat 3344) :=
  (encodeScriptNum_of_pos_bytes 3344 [0x10, 0x0d] (ByteArray.mk #[0x10, 0x0d])
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem t1_enc_7104 : ByteArray.mk #[0xc0, 0x1b] = encodeScriptNum (Int.ofNat 7104) :=
  (encodeScriptNum_of_pos_bytes 7104 [0xc0, 0x1b] (ByteArray.mk #[0xc0, 0x1b])
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem t1_enc_6400 : ByteArray.mk #[0x00, 0x19] = encodeScriptNum (Int.ofNat 6400) :=
  (encodeScriptNum_of_pos_bytes 6400 [0x00, 0x19] (ByteArray.mk #[0x00, 0x19])
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem t1_coset64_canon : FpCanon M2V2_COSET_64 := by
  unfold M2V2_COSET_64 FpCanon P pGoldilocks; decide

private theorem t1_num2bin_zero (n : Nat) :
    padScriptNum (encodeScriptNum 0) n = some (m2v2ZeroBytes n) :=
  padScriptNum_zero n

private theorem t1_num2bin9_canon (x : Int) (hx : FpCanon x) :
    padScriptNum (encodeScriptNum x) 9 = some (ByteArray.mk (encodeNatFixed 9 x.toNat).toArray) := by
  have hP8 : P < Int.ofNat (256 ^ 8) := by unfold P pGoldilocks; decide
  have hx8 : x.toNat < 256 ^ 8 := by
    have h1 := Int.lt_trans hx.2 hP8
    have h2 : Int.ofNat x.toNat = x := Int.toNat_of_nonneg hx.1
    rw [← h2] at h1; exact Int.ofNat_lt.mp h1
  have h256 : 256 ^ 8 ≤ 128 * 256 ^ 8 := by decide
  have h1 := padScriptNum_ofNat_lt_fixed 8 x.toNat (by omega)
  have h2 : Int.ofNat x.toNat = x := Int.toNat_of_nonneg hx.1
  rw [h2] at h1; exact h1

private theorem t1_decode_encodeNatFixed9 (x : Int) (hx : FpCanon x) :
    decodeScriptNum (ByteArray.mk (encodeNatFixed 9 x.toNat).toArray) = x := by
  have hP8 : P < Int.ofNat (256 ^ 8) := by unfold P pGoldilocks; decide
  have hx8 : x.toNat < 256 ^ 8 := by
    have h1 := Int.lt_trans hx.2 hP8
    have h2 : Int.ofNat x.toNat = x := Int.toNat_of_nonneg hx.1
    rw [← h2] at h1; exact Int.ofNat_lt.mp h1
  have h256 : 256 ^ 8 ≤ 128 * 256 ^ 8 := by decide
  have h1 : decodeScriptNum (ByteArray.mk (encodeNatFixed 9 x.toNat).toArray) = Int.ofNat x.toNat := by
    simpa [decodeScriptNum] using decodeScriptNumBytes_encodeNatFixed 8 x.toNat (by omega)
  rw [h1]; exact Int.toNat_of_nonneg hx.1

private theorem t1_quadTableEntries_length (buf : ByteArray) (m : Nat) :
    (quadTableEntries buf m).length = m := by
  unfold quadTableEntries; simp

private theorem t1_quadTableEntries_canon (buf : ByteArray) (m : Nat) :
    ∀ e ∈ quadTableEntries buf m, e.1.canonical ∧ e.2.1.canonical ∧ e.2.2.1.canonical ∧ e.2.2.2.canonical := by
  intro e he
  simp only [quadTableEntries, List.mem_reverse, List.mem_map, List.mem_range] at he
  rcases he with ⟨i, _, rfl⟩
  exact quadEqCoeffs_canonical _ _

private theorem t1_quadTableStack_length (entries : List (EF3 × EF3 × EF3 × EF3)) :
    (quadTableStack entries).length = 4 * entries.length := by
  induction entries with
  | nil => rfl
  | cons _ es ih => simp only [quadTableStack, List.length_cons, ih]; omega

private theorem t1_eqPowQuadLoopSpec_canon (entries : List (EF3 × EF3 × EF3 × EF3)) (m : Nat) (u : Int) :
    (m2v2EqPowQuadLoopSpec entries m u).canonical := by
  have hgen : ∀ k u0 acc, acc.canonical → (m2v2EqPowQuadLoopAcc entries k u0 acc).canonical := by
    intro k; induction k with
    | zero => intro _ _ ha; exact ha
    | succ k' ih =>
      intro u0 acc ha
      unfold m2v2EqPowQuadLoopAcc
      exact ih _ _ (t0_ef3_mul_canon _ _)
  cases m with
  | zero =>
    simp [m2v2EqPowQuadLoopSpec, EF3.one, EF3.canonical, FpCanon, P, pGoldilocks]
  | succ k =>
    unfold m2v2EqPowQuadLoopSpec
    exact hgen k _ _ (quadEqEval_canonical _ _)

private theorem fn94_skip_4_316 : t0SkipCtrlRun m2v2FnOps_94 4 313 [] = some [] := by
  have h0 : t0SkipCtrlRun m2v2FnOps_94 4 36 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c0 0 4 36 [] (by rw [m2v2Fn_94__sz_c0]; decide)
      (fun j hj => ⟨ip94 (0 + j) (by rw [m2v2Fn_94__sz_c0] at hj; omega),
        by simpa only [Nat.zero_add] using fn94_op_c0 j (by rw [m2v2Fn_94__sz_c0] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h1 : t0SkipCtrlRun m2v2FnOps_94 40 40 [] = some [.cond true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c1 40 0 40 [] (by rw [m2v2Fn_94__sz_c1]; decide)
      (fun j hj => ⟨ip94 (40 + j) (by rw [m2v2Fn_94__sz_c1] at hj; omega), fn94_op_c1 j (by rw [m2v2Fn_94__sz_c1] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h2 : t0SkipCtrlRun m2v2FnOps_94 80 40 [.cond true] = some [.loop 0 true, .cond true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c2 80 0 40 [.cond true] (by rw [m2v2Fn_94__sz_c2]; decide)
      (fun j hj => ⟨ip94 (80 + j) (by rw [m2v2Fn_94__sz_c2] at hj; omega), fn94_op_c2 j (by rw [m2v2Fn_94__sz_c2] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h3 : t0SkipCtrlRun m2v2FnOps_94 120 40 [.loop 0 true, .cond true] = some [.cond true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c3 120 0 40 [.loop 0 true, .cond true] (by rw [m2v2Fn_94__sz_c3]; decide)
      (fun j hj => ⟨ip94 (120 + j) (by rw [m2v2Fn_94__sz_c3] at hj; omega), fn94_op_c3 j (by rw [m2v2Fn_94__sz_c3] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h4 : t0SkipCtrlRun m2v2FnOps_94 160 40 [.cond true] = some [.cond false, .loop 0 true, .cond true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c4 160 0 40 [.cond true] (by rw [m2v2Fn_94__sz_c4]; decide)
      (fun j hj => ⟨ip94 (160 + j) (by rw [m2v2Fn_94__sz_c4] at hj; omega), fn94_op_c4 j (by rw [m2v2Fn_94__sz_c4] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h5 : t0SkipCtrlRun m2v2FnOps_94 200 40 [.cond false, .loop 0 true, .cond true] = some [.cond true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c5 200 0 40 [.cond false, .loop 0 true, .cond true] (by rw [m2v2Fn_94__sz_c5]; decide)
      (fun j hj => ⟨ip94 (200 + j) (by rw [m2v2Fn_94__sz_c5] at hj; omega), fn94_op_c5 j (by rw [m2v2Fn_94__sz_c5] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h6 : t0SkipCtrlRun m2v2FnOps_94 240 40 [.cond true] = some [.loop 0 true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c6 240 0 40 [.cond true] (by rw [m2v2Fn_94__sz_c6]; decide)
      (fun j hj => ⟨ip94 (240 + j) (by rw [m2v2Fn_94__sz_c6] at hj; omega), fn94_op_c6 j (by rw [m2v2Fn_94__sz_c6] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h7 : t0SkipCtrlRun m2v2FnOps_94 280 37 [.loop 0 true] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c7 280 0 37 [.loop 0 true] (by rw [m2v2Fn_94__sz_c7]; decide)
      (fun j hj => ⟨ip94 (280 + j) (by rw [m2v2Fn_94__sz_c7] at hj; omega), fn94_op_c7 j (by rw [m2v2Fn_94__sz_c7] at hj; exact hj)⟩)
    rw [hc]; rfl
  exact t0SkipCtrlRun_add _ 4 36 277 _ _ _ h0
    (t0SkipCtrlRun_add _ 40 40 237 _ _ _ h1
      (t0SkipCtrlRun_add _ 80 40 197 _ _ _ h2
        (t0SkipCtrlRun_add _ 120 40 157 _ _ _ h3
          (t0SkipCtrlRun_add _ 160 40 117 _ _ _ h4
            (t0SkipCtrlRun_add _ 200 40 77 _ _ _ h5
              (t0SkipCtrlRun_add _ 240 40 37 _ _ _ h6 h7))))))

private theorem fn94_skip_318_503 : t0SkipCtrlRun m2v2FnOps_94 318 186 [] = some [] := by
  have h7 : t0SkipCtrlRun m2v2FnOps_94 318 2 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c7 280 38 2 [] (by rw [m2v2Fn_94__sz_c7]; decide)
      (fun j hj => ⟨ip94 (280 + j) (by rw [m2v2Fn_94__sz_c7] at hj; omega), fn94_op_c7 j (by rw [m2v2Fn_94__sz_c7] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h8 : t0SkipCtrlRun m2v2FnOps_94 320 40 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c8 320 0 40 [] (by rw [m2v2Fn_94__sz_c8]; decide)
      (fun j hj => ⟨ip94 (320 + j) (by rw [m2v2Fn_94__sz_c8] at hj; omega), fn94_op_c8 j (by rw [m2v2Fn_94__sz_c8] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h9 : t0SkipCtrlRun m2v2FnOps_94 360 40 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c9 360 0 40 [] (by rw [m2v2Fn_94__sz_c9]; decide)
      (fun j hj => ⟨ip94 (360 + j) (by rw [m2v2Fn_94__sz_c9] at hj; omega), fn94_op_c9 j (by rw [m2v2Fn_94__sz_c9] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h10 : t0SkipCtrlRun m2v2FnOps_94 400 40 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c10 400 0 40 [] (by rw [m2v2Fn_94__sz_c10]; decide)
      (fun j hj => ⟨ip94 (400 + j) (by rw [m2v2Fn_94__sz_c10] at hj; omega), fn94_op_c10 j (by rw [m2v2Fn_94__sz_c10] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h11 : t0SkipCtrlRun m2v2FnOps_94 440 40 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c11 440 0 40 [] (by rw [m2v2Fn_94__sz_c11]; decide)
      (fun j hj => ⟨ip94 (440 + j) (by rw [m2v2Fn_94__sz_c11] at hj; omega), fn94_op_c11 j (by rw [m2v2Fn_94__sz_c11] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h12 : t0SkipCtrlRun m2v2FnOps_94 480 24 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c12 480 0 24 [] (by rw [m2v2Fn_94__sz_c12]; decide)
      (fun j hj => ⟨ip94 (480 + j) (by rw [m2v2Fn_94__sz_c12] at hj; omega), fn94_op_c12 j (by rw [m2v2Fn_94__sz_c12] at hj; exact hj)⟩)
    rw [hc]; rfl
  exact t0SkipCtrlRun_add _ 318 2 184 _ _ _ h7
    (t0SkipCtrlRun_add _ 320 40 144 _ _ _ h8
      (t0SkipCtrlRun_add _ 360 40 104 _ _ _ h9
        (t0SkipCtrlRun_add _ 400 40 64 _ _ _ h10
          (t0SkipCtrlRun_add _ 440 40 24 _ _ _ h11 h12))))

private theorem fn94_skip_51_61 : t0SkipCtrlRun m2v2FnOps_94 51 11 [] = some [] := by
  have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c1 40 11 11 [] (by rw [m2v2Fn_94__sz_c1]; decide)
    (fun j hj => ⟨ip94 (40 + j) (by rw [m2v2Fn_94__sz_c1] at hj; omega), fn94_op_c1 j (by rw [m2v2Fn_94__sz_c1] at hj; exact hj)⟩)
  rw [hc]; rfl

private theorem fn94_skip_63_247 : t0SkipCtrlRun m2v2FnOps_94 63 185 [] = some [] := by
  have h1 : t0SkipCtrlRun m2v2FnOps_94 63 17 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c1 40 23 17 [] (by rw [m2v2Fn_94__sz_c1]; decide)
      (fun j hj => ⟨ip94 (40 + j) (by rw [m2v2Fn_94__sz_c1] at hj; omega), fn94_op_c1 j (by rw [m2v2Fn_94__sz_c1] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h2 : t0SkipCtrlRun m2v2FnOps_94 80 40 [] = some [.loop 0 true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c2 80 0 40 [] (by rw [m2v2Fn_94__sz_c2]; decide)
      (fun j hj => ⟨ip94 (80 + j) (by rw [m2v2Fn_94__sz_c2] at hj; omega), fn94_op_c2 j (by rw [m2v2Fn_94__sz_c2] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h3 : t0SkipCtrlRun m2v2FnOps_94 120 40 [.loop 0 true] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c3 120 0 40 [.loop 0 true] (by rw [m2v2Fn_94__sz_c3]; decide)
      (fun j hj => ⟨ip94 (120 + j) (by rw [m2v2Fn_94__sz_c3] at hj; omega), fn94_op_c3 j (by rw [m2v2Fn_94__sz_c3] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h4 : t0SkipCtrlRun m2v2FnOps_94 160 40 [] = some [.cond false, .loop 0 true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c4 160 0 40 [] (by rw [m2v2Fn_94__sz_c4]; decide)
      (fun j hj => ⟨ip94 (160 + j) (by rw [m2v2Fn_94__sz_c4] at hj; omega), fn94_op_c4 j (by rw [m2v2Fn_94__sz_c4] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h5 : t0SkipCtrlRun m2v2FnOps_94 200 40 [.cond false, .loop 0 true] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c5 200 0 40 [.cond false, .loop 0 true] (by rw [m2v2Fn_94__sz_c5]; decide)
      (fun j hj => ⟨ip94 (200 + j) (by rw [m2v2Fn_94__sz_c5] at hj; omega), fn94_op_c5 j (by rw [m2v2Fn_94__sz_c5] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h6 : t0SkipCtrlRun m2v2FnOps_94 240 8 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c6 240 0 8 [] (by rw [m2v2Fn_94__sz_c6]; decide)
      (fun j hj => ⟨ip94 (240 + j) (by rw [m2v2Fn_94__sz_c6] at hj; omega), fn94_op_c6 j (by rw [m2v2Fn_94__sz_c6] at hj; exact hj)⟩)
    rw [hc]; rfl
  exact t0SkipCtrlRun_add _ 63 17 168 _ _ _ h1
    (t0SkipCtrlRun_add _ 80 40 128 _ _ _ h2
      (t0SkipCtrlRun_add _ 120 40 88 _ _ _ h3
        (t0SkipCtrlRun_add _ 160 40 48 _ _ _ h4
          (t0SkipCtrlRun_add _ 200 40 8 _ _ _ h5 h6))))

private theorem fn94_skip_195_207 : t0SkipCtrlRun m2v2FnOps_94 195 13 [] = some [] := by
  have ha : t0SkipCtrlRun m2v2FnOps_94 195 5 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c4 160 35 5 [] (by rw [m2v2Fn_94__sz_c4]; decide)
      (fun j hj => ⟨ip94 (160 + j) (by rw [m2v2Fn_94__sz_c4] at hj; omega), fn94_op_c4 j (by rw [m2v2Fn_94__sz_c4] at hj; exact hj)⟩)
    rw [hc]; rfl
  have hb : t0SkipCtrlRun m2v2FnOps_94 200 8 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c5 200 0 8 [] (by rw [m2v2Fn_94__sz_c5]; decide)
      (fun j hj => ⟨ip94 (200 + j) (by rw [m2v2Fn_94__sz_c5] at hj; omega), fn94_op_c5 j (by rw [m2v2Fn_94__sz_c5] at hj; exact hj)⟩)
    rw [hc]; rfl
  exact t0SkipCtrlRun_add _ 195 5 8 _ _ _ ha hb

private theorem fn94_skip_209_209 : t0SkipCtrlRun m2v2FnOps_94 209 1 [] = some [] := by
  have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c5 200 9 1 [] (by rw [m2v2Fn_94__sz_c5]; decide)
    (fun j hj => ⟨ip94 (200 + j) (by rw [m2v2Fn_94__sz_c5] at hj; omega), fn94_op_c5 j (by rw [m2v2Fn_94__sz_c5] at hj; exact hj)⟩)
  rw [hc]; rfl

private theorem fn94_skip_282_290 : t0SkipCtrlRun m2v2FnOps_94 282 9 [] = some [] := by
  have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c7 280 2 9 [] (by rw [m2v2Fn_94__sz_c7]; decide)
    (fun j hj => ⟨ip94 (280 + j) (by rw [m2v2Fn_94__sz_c7] at hj; omega), fn94_op_c7 j (by rw [m2v2Fn_94__sz_c7] at hj; exact hj)⟩)
  rw [hc]; rfl

private theorem fn94_skip_292_292 : t0SkipCtrlRun m2v2FnOps_94 292 1 [] = some [] := by
  have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c7 280 12 1 [] (by rw [m2v2Fn_94__sz_c7]; decide)
    (fun j hj => ⟨ip94 (280 + j) (by rw [m2v2Fn_94__sz_c7] at hj; omega), fn94_op_c7 j (by rw [m2v2Fn_94__sz_c7] at hj; exact hj)⟩)
  rw [hc]; rfl

private theorem fn94_skip_304_307 : t0SkipCtrlRun m2v2FnOps_94 304 4 [] = some [] := by
  have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c7 280 24 4 [] (by rw [m2v2Fn_94__sz_c7]; decide)
    (fun j hj => ⟨ip94 (280 + j) (by rw [m2v2Fn_94__sz_c7] at hj; omega), fn94_op_c7 j (by rw [m2v2Fn_94__sz_c7] at hj; exact hj)⟩)
  rw [hc]; rfl

private theorem fn94_skip_309_309 : t0SkipCtrlRun m2v2FnOps_94 309 1 [] = some [] := by
  have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c7 280 29 1 [] (by rw [m2v2Fn_94__sz_c7]; decide)
    (fun j hj => ⟨ip94 (280 + j) (by rw [m2v2Fn_94__sz_c7] at hj; omega), fn94_op_c7 j (by rw [m2v2Fn_94__sz_c7] at hj; exact hj)⟩)
  rw [hc]; rfl

private theorem fn94_skip_427_435 : t0SkipCtrlRun m2v2FnOps_94 427 9 [] = some [] := by
  have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c10 400 27 9 [] (by rw [m2v2Fn_94__sz_c10]; decide)
    (fun j hj => ⟨ip94 (400 + j) (by rw [m2v2Fn_94__sz_c10] at hj; omega), fn94_op_c10 j (by rw [m2v2Fn_94__sz_c10] at hj; exact hj)⟩)
  rw [hc]; rfl

private theorem fn94_skip_437_437 : t0SkipCtrlRun m2v2FnOps_94 437 1 [] = some [] := by
  have hc := t0SkipCtrlRun_chunk m2v2FnOps_94 m2v2Fn_94__c10 400 37 1 [] (by rw [m2v2Fn_94__sz_c10]; decide)
    (fun j hj => ⟨ip94 (400 + j) (by rw [m2v2Fn_94__sz_c10] at hj; omega), fn94_op_c10 j (by rw [m2v2Fn_94__sz_c10] at hj; exact hj)⟩)
  rw [hc]; rfl

/-! ## Section 2: IN 6 (`T1-A+CODE_FIN`, `ip = 4..317`) -/

/-- Packed 9B-LE concatenation of `m2v2T0U64 (readU32LE q0B (4 * i))` for `off ≤ i < off + k`. -/
private def t1PackU64 (q0B : ByteArray) : Nat → Nat → ByteArray
  | _, 0 => ByteArray.empty
  | off, k + 1 =>
    ByteArray.mk (encodeNatFixed 9 (m2v2T0U64 (readU32LE q0B (4 * off))).toNat).toArray ++
    t1PackU64 q0B (off + 1) k

private theorem t1PackU64_size (q0B : ByteArray) (off k : Nat) :
    (t1PackU64 q0B off k).size = 9 * k := by
  induction k generalizing off with
  | zero => rfl
  | succ k' ih =>
    unfold t1PackU64
    rw [t0_ba_size_append]
    have h1 : (ByteArray.mk (encodeNatFixed 9 (m2v2T0U64 (readU32LE q0B (4 * off))).toNat).toArray).size = 9 := by
      simp [ByteArray.size, encodeNatFixed_length]
    rw [h1, ih]; omega

private theorem t1_ba_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ba_ext; simp only [ba_data_append, Array.append_assoc]

private theorem t1_ba_empty_append (a : ByteArray) : ByteArray.empty ++ a = a := by
  apply ba_ext; rw [ba_data_append]; change #[] ++ a.data = a.data; exact Array.empty_append

private theorem t1_ba_append_empty (a : ByteArray) : a ++ ByteArray.empty = a := by
  apply ba_ext; rw [ba_data_append]; change a.data ++ #[] = a.data; exact Array.append_empty

/-- IN 6 `u64` loop (`82..104`): computes `9B` LE `m2v2T0U64 q` for each query in `q0B`. -/
private theorem fn94_t1a_u64_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn4 : List (ByteArray × ByteArray)) (htbl4 : HasWhirM2V2Blob4Table fn4)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (t5 t4 t3 t2 t1 t0 : ByteArray)
    (ht5 : IsPowTable16 t5 (fun k => (M2V2_W24_64 ^ (k * 2 ^ 20)) % P))
    (ht4 : IsPowTable16 t4 (fun k => (M2V2_W24_64 ^ (k * 2 ^ 16)) % P))
    (ht3 : IsPowTable16 t3 (fun k => (M2V2_W24_64 ^ (k * 2 ^ 12)) % P))
    (ht2 : IsPowTable16 t2 (fun k => (M2V2_W24_64 ^ (k * 2 ^ 8)) % P))
    (ht1 : IsPowTable16 t1 (fun k => (M2V2_W24_64 ^ (k * 2 ^ 4)) % P))
    (ht0 : IsPowTable16 t0 (fun k => (M2V2_W24_64 ^ k) % P))
    (q0B : ByteArray) (n0B : Nat) (hnLe : n0B ≤ 8) (hqSz : q0B.size = 4 * n0B)
    (hqLt : ∀ i < n0B, readU32LE q0B (4 * i) < 2 ^ 24)
    (stkTail : List ByteArray)
    (k off : Nat) (hk1 : 1 ≤ k) (hbound : off + k = n0B) (acc : ByteArray) (hAccSz : acc.size = 9 * off) :
    ∃ cost, RunsTo cost
      { ops := m2v2FnOps_94, ip := 83, codeSep := cs,
        stack := q0B.extract (4 * off) (4 * n0B) :: t5 :: t4 :: t3 :: t2 :: t1 :: t0 :: stkTail,
        altStack := [acc], controlStack := .loop 82 false :: ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 105, codeSep := cs,
        stack := ByteArray.empty :: t5 :: t4 :: t3 :: t2 :: t1 :: t0 :: stkTail,
        altStack := [acc ++ t1PackU64 q0B off k], controlStack := ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  induction k generalizing off acc with
  | zero => omega
  | succ k' ih =>
    have hactL : executionIsActive (.loop 82 false :: ctrl) = true := by simp [executionIsActive, hact]
    have hlk1b := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_67
    have hremSz : (q0B.extract (4 * off) (4 * n0B)).size = 4 * (n0B - off) := by
      rw [ba_size_extract _ (4 * off) (4 * n0B) (by omega)]; omega
    have hq4Eq : (q0B.extract (4 * off) (4 * n0B)).extract 0 4 = q0B.extract (4 * off) (4 * off + 4) := by
      have h := ba_extract_extract q0B (4 * off) (4 * n0B) 0 4 (by omega) (by omega)
      simpa [Nat.add_zero] using h
    have hqTailEq : (q0B.extract (4 * off) (4 * n0B)).extract 4 (q0B.extract (4 * off) (4 * n0B)).size =
        q0B.extract (4 * (off + 1)) (4 * n0B) := by
      rw [hremSz]
      have h := ba_extract_extract q0B (4 * off) (4 * n0B) 4 (4 * (n0B - off) - 4) (by omega) (by omega)
      simpa [show 4 + (4 * (n0B - off) - 4) = 4 * (n0B - off) by omega,
             show 4 * off + 4 = 4 * (off + 1) by omega,
             show 4 * (off + 1) + (4 * (n0B - off) - 4) = 4 * n0B by omega] using h
    have hq4Sz : (q0B.extract (4 * off) (4 * off + 4)).size = 4 := by
      rw [ba_size_extract _ (4 * off) (4 * off + 4) (by omega)]; omega
    let q := readU32LE q0B (4 * off)
    have hqLt' : q < 2 ^ 24 := hqLt off (by omega)
    have hqCatSz : ((q0B.extract (4 * off) (4 * off + 4)) ++ ByteArray.mk #[0x00]).data.size = 5 := by
      rw [t0_ba_data_size_append]; change (q0B.extract (4 * off) (4 * off + 4)).size + 1 = 5; omega
    have hqDec : decodeScriptNum ((q0B.extract (4 * off) (4 * off + 4)) ++ ByteArray.mk #[0x00]) = Int.ofNat q := by
      have h := decodeScriptNum_append_zero (q0B.extract (4 * off) (4 * off + 4))
      simpa [q, readU32LE, zeroByte] using h
    have hqFit : FitsNum (Int.ofNat q) := fitsNum_of_natAbs_lt (Int.ofNat q) 4 (by decide) (by change q < 256 ^ 4; omega)
    have hPowCanon : FpCanon ((M2V2_W24_64 ^ q) % P) :=
      ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
    have hMulFit : FitsNum (((M2V2_W24_64 ^ q) % P) * M2V2_COSET_64) :=
      t1_mul_fits hPowCanon t1_coset64_canon
    have hTm : Int.tmod (((M2V2_W24_64 ^ q) % P) * M2V2_COSET_64) P = m2v2T0U64 q :=
      Int.tmod_eq_emod_of_nonneg (Int.mul_nonneg hPowCanon.1 t1_coset64_canon.1)
    let u9 := ByteArray.mk (encodeNatFixed 9 (m2v2T0U64 q).toNat).toArray
    have hu9Sz : u9.size = 9 := by dsimp only [u9]; simp [ByteArray.size, encodeNatFixed_length]
    have hRemNextSz : (q0B.extract (4 * (off + 1)) (4 * n0B)).size = 4 * k' := by
      rw [ba_size_extract _ (4 * (off + 1)) (4 * n0B) (by omega)]; omega
    have hStep : ∃ c1, RunsTo c1
        { ops := m2v2FnOps_94, ip := 83, codeSep := cs,
          stack := q0B.extract (4 * off) (4 * n0B) :: t5 :: t4 :: t3 :: t2 :: t1 :: t0 :: stkTail,
          altStack := [acc], controlStack := .loop 82 false :: ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_94, ip := 104, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (4 * k') == 0) = true then 1 else 0) ::
                   q0B.extract (4 * (off + 1)) (4 * n0B) :: t5 :: t4 :: t3 :: t2 :: t1 :: t0 :: stkTail,
          altStack := [acc ++ u9], controlStack := .loop 82 false :: ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply Exists.intro
      apply rt_smallInt 4 hactL (ip94 83 (by decide)) (by rw [fn94_op_c2 3 (by decide)]; rfl)
      apply rt_split hcfg hactL (ip94 84 (by decide)) (by rw [fn94_op_c2 4 (by decide)]; rfl) (fitsNum_small 4 (by decide)) (by omega)
      rw [hq4Eq, hqTailEq]
      apply rt_toAlt hactL (ip94 85 (by decide)) (by rw [fn94_op_c2 5 (by decide)]; rfl)
      apply rt_push (.direct 1) _ hcfg hactL (ip94 86 (by decide)) (by rw [fn94_op_c2 6 (by decide)]; rfl) (by decide) (by decide)
      apply rt_cat hcfg hactL (ip94 87 (by decide)) (by rw [fn94_op_c2 7 (by decide)]; rfl) (by rw [hqCatSz]; decide)
      apply rt_bin2num hcfg hactL (ip94 88 (by decide)) (by rw [fn94_op_c2 8 (by decide)]; rfl) (by rw [hqCatSz]; decide) (by rw [hqDec]; exact hqFit)
      rw [hqDec]
      apply rt_push (.direct 1) _ hcfg hactL (ip94 89 (by decide)) (by rw [fn94_op_c2 9 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn67_POW_LOOKUP_24) hactL (ip94 90 (by decide)) (by rw [fn94_op_c2 10 (by decide)]; rfl) hlk1b decode_m2v2FnBody_67
        ⟨htbl4, rfl, hcfg, rfl, rfl, rfl, q, t5, t4, t3, t2, t1, t0,
         (fun k => (M2V2_W24_64 ^ (k * 2 ^ 20)) % P),
         (fun k => (M2V2_W24_64 ^ (k * 2 ^ 16)) % P),
         (fun k => (M2V2_W24_64 ^ (k * 2 ^ 12)) % P),
         (fun k => (M2V2_W24_64 ^ (k * 2 ^ 8)) % P),
         (fun k => (M2V2_W24_64 ^ (k * 2 ^ 4)) % P),
         (fun k => (M2V2_W24_64 ^ k) % P),
         stkTail, hqLt', ht5, ht4, ht3, ht2, ht1, ht0, rfl, rfl⟩
      rw [t0_pow6_recombine M2V2_W24_64 q hqLt']
      apply rt_push (.direct 9) _ hcfg hactL (ip94 91 (by decide)) (by rw [fn94_op_c2 11 (by decide)]; rfl) (by decide) (by decide)
      rw [t0_enc_coset64]
      apply rt_mul hcfg hactL (ip94 92 (by decide)) (by rw [fn94_op_c2 12 (by decide)]; rfl) (m2v2_fitsNum_canon hPowCanon) (m2v2_fitsNum_canon t1_coset64_canon) hMulFit
      apply rt_push (.direct 9) _ hcfg hactL (ip94 93 (by decide)) (by rw [fn94_op_c2 13 (by decide)]; rfl) (by decide) (by decide)
      rw [m2v2_enc_P]
      apply rt_mod hcfg hactL (ip94 94 (by decide)) (by rw [fn94_op_c2 14 (by decide)]; rfl) hMulFit m2v2_fitsNum_P (by decide)
        (by rw [hTm]; exact m2v2_fitsNum_canon (m2v2T0U64_canon q))
      rw [hTm]
      apply rt_smallInt 9 hactL (ip94 95 (by decide)) (by rw [fn94_op_c2 15 (by decide)]; rfl)
      apply rt_num2bin hcfg hactL (ip94 96 (by decide)) (by rw [fn94_op_c2 16 (by decide)]; rfl) (fitsNum_small 9 (by decide)) (by decide)
        (m2v2_fitsNum_canon (m2v2T0U64_canon q)) (t1_num2bin9_canon (m2v2T0U64 q) (m2v2T0U64_canon q))
      apply rt_fromAlt hactL (ip94 97 (by decide)) (by rw [fn94_op_c2 17 (by decide)]; rfl)
      apply rt_fromAlt hactL (ip94 98 (by decide)) (by rw [fn94_op_c2 18 (by decide)]; rfl)
      apply rt_rot hactL (ip94 99 (by decide)) (by rw [fn94_op_c2 19 (by decide)]; rfl)
      apply rt_cat hcfg hactL (ip94 100 (by decide)) (by rw [fn94_op_c2 20 (by decide)]; rfl)
        (by rw [t0_ba_data_size_append]; change acc.size + u9.size ≤ 10000; omega)
      apply rt_toAlt hactL (ip94 101 (by decide)) (by rw [fn94_op_c2 21 (by decide)]; rfl)
      apply rt_size hactL (ip94 102 (by decide)) (by rw [fn94_op_c2 22 (by decide)]; rfl)
      rw [show (q0B.extract (4 * (off + 1)) (4 * n0B)).data.size = 4 * k' from hRemNextSz]
      apply rt_not hcfg hactL (ip94 103 (by decide)) (by rw [fn94_op_c2 23 (by decide)]; rfl) (fitsNum_small _ (by omega))
      exact runsTo_refl _
    obtain ⟨c1, hS1⟩ := hStep
    cases k' with
    | zero =>
      have hEmp : q0B.extract (4 * (off + 1)) (4 * n0B) = ByteArray.empty := by
        rw [show off + 1 = n0B by omega]; exact t0_ba_extract_zero q0B (4 * n0B)
      have hPack1 : t1PackU64 q0B off 1 = u9 := by
        unfold t1PackU64; exact t1_ba_append_empty u9
      rw [hEmp, show (Int.ofNat (4 * 0) == 0) = true by decide] at hS1
      rw [hPack1]
      apply Exists.intro
      apply runsTo_trans hS1
      exact runsTo_until_exit _ 82 ctrl (encodeScriptNum 1) _ rfl hact (ip94 104 (by decide))
        (by rw [fn94_op_c2 24 (by decide)]; rfl) rfl rfl t1_toBool_one'
    | succ k'' =>
      have hNz : (Int.ofNat (4 * (k'' + 1)) == 0) = false := t1_ofNat_beq0 _ (by omega)
      rw [hNz] at hS1
      have hAccNext : (acc ++ u9).size = 9 * (off + 1) := by
        change (acc ++ u9).data.size = 9 * (off + 1); rw [t0_ba_data_size_append]; change acc.size + u9.size = _; omega
      obtain ⟨cRest, hRest⟩ := ih (off + 1) (by omega) (by omega) (acc ++ u9) hAccNext
      rw [t1_ba_append_assoc] at hRest
      apply Exists.intro
      apply runsTo_trans hS1
      apply runsTo_trans (runsTo_until_continue _ 82 ctrl (encodeScriptNum 0) _ rfl hact (ip94 104 (by decide))
        (by rw [fn94_op_c2 24 (by decide)]; rfl) rfl rfl t1_toBool_zero')
      exact hRest

/-- IN 6 `EQ_POW_QUAD_LOOP` loop (`118..132`): evaluates `pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U64 q))`
    for each 9B `u64` in `t1PackU64 q0B off k` and pushes onto `alt`. -/
private theorem fn94_t1a_eq_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn4 : List (ByteArray × ByteArray)) (htbl4 : HasWhirM2V2Blob4Table fn4)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (entries : List (EF3 × EF3 × EF3 × EF3)) (hEntLen : entries.length = 6)
    (hEntCan : ∀ e ∈ entries, e.1.canonical ∧ e.2.1.canonical ∧ e.2.2.1.canonical ∧ e.2.2.2.canonical)
    (q0B : ByteArray) (n0B : Nat) (hnLe : n0B ≤ 8) (stkTail : List ByteArray)
    (k off : Nat) (hk1 : 1 ≤ k) (hbound : off + k = n0B) (altAcc : List ByteArray) :
    let newAlts := ((List.range k).map (fun j =>
      encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U64 (readU32LE q0B (4 * (off + j)))))))).reverse
    ∃ cost, RunsTo cost
      { ops := m2v2FnOps_94, ip := 119, codeSep := cs,
        stack := t1PackU64 q0B off k :: (quadTableStack entries ++ stkTail),
        altStack := altAcc, controlStack := .loop 118 false :: ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 133, codeSep := cs,
        stack := ByteArray.empty :: (quadTableStack entries ++ stkTail),
        altStack := newAlts ++ altAcc, controlStack := ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  induction k generalizing off altAcc with
  | zero => omega
  | succ k' ih =>
    intro newAlts
    have hactL : executionIsActive (.loop 118 false :: ctrl) = true := by simp [executionIsActive, hact]
    have hlk2c := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_79
    let q := readU32LE q0B (4 * off)
    let u := m2v2T0U64 q
    let u9 := ByteArray.mk (encodeNatFixed 9 u.toNat).toArray
    have hu9Sz : u9.size = 9 := by dsimp only [u9]; simp [ByteArray.size, encodeNatFixed_length]
    have hCurSz : (t1PackU64 q0B off (k' + 1)).size = 9 * (k' + 1) := t1PackU64_size q0B off (k' + 1)
    have hHd : (t1PackU64 q0B off (k' + 1)).extract 0 9 = u9 := by
      unfold t1PackU64; rw [← hu9Sz]; exact t0_ba_extract_append_left u9 (t1PackU64 q0B (off + 1) k')
    have hTl : (t1PackU64 q0B off (k' + 1)).extract 9 (t1PackU64 q0B off (k' + 1)).size = t1PackU64 q0B (off + 1) k' := by
      have h := t0_ba_extract_append_right u9 (t1PackU64 q0B (off + 1) k')
      rw [hu9Sz] at h
      exact h
    have hTlSz : (t1PackU64 q0B (off + 1) k').size = 9 * k' := t1PackU64_size q0B (off + 1) k'
    have hDec : decodeScriptNum u9 = u := t1_decode_encodeNatFixed9 u (m2v2T0U64_canon q)
    have hStep : ∃ c1, RunsTo c1
        { ops := m2v2FnOps_94, ip := 119, codeSep := cs,
          stack := t1PackU64 q0B off (k' + 1) :: (quadTableStack entries ++ stkTail),
          altStack := altAcc, controlStack := .loop 118 false :: ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_94, ip := 132, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (9 * k') == 0) = true then 1 else 0) ::
                   t1PackU64 q0B (off + 1) k' :: (quadTableStack entries ++ stkTail),
          altStack := encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 u)) :: altAcc,
          controlStack := .loop 118 false :: ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply Exists.intro
      apply rt_smallInt 9 hactL (ip94 119 (by decide)) (by rw [fn94_op_c2 39 (by decide)]; rfl)
      apply rt_split hcfg hactL (ip94 120 (by decide)) (by rw [fn94_op_c3 0 (by decide)]; rfl)
        (fitsNum_small 9 (by decide)) (by rw [hCurSz]; omega)
      rw [hHd, hTl]
      apply rt_toAlt hactL (ip94 121 (by decide)) (by rw [fn94_op_c3 1 (by decide)]; rfl)
      apply rt_bin2num hcfg hactL (ip94 122 (by decide)) (by rw [fn94_op_c3 2 (by decide)]; rfl)
        (by change u9.size ≤ 10000; omega) (by rw [hDec]; exact m2v2_fitsNum_canon (m2v2T0U64_canon q))
      rw [hDec]
      apply rt_smallInt 6 hactL (ip94 123 (by decide)) (by rw [fn94_op_c3 3 (by decide)]; rfl)
      apply rt_swap hactL (ip94 124 (by decide)) (by rw [fn94_op_c3 4 (by decide)]; rfl)
      apply rt_push (.direct 1) _ hcfg hactL (ip94 125 (by decide)) (by rw [fn94_op_c3 5 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn79_EQ_POW_QUAD_LOOP) hactL (ip94 126 (by decide)) (by rw [fn94_op_c3 6 (by decide)]; rfl) hlk2c decode_m2v2FnBody_79
        ⟨htbl4, rfl, hcfg, hasWhirM2V2Table_self, rfl, rfl, u, 6, entries, stkTail,
         m2v2T0U64_canon q, by decide, by omega, by omega, hEntCan, rfl, rfl, rfl⟩
      apply rt_fromAlt hactL (ip94 127 (by decide)) (by rw [fn94_op_c3 7 (by decide)]; rfl)
      apply rt_swap hactL (ip94 128 (by decide)) (by rw [fn94_op_c3 8 (by decide)]; rfl)
      apply rt_toAlt hactL (ip94 129 (by decide)) (by rw [fn94_op_c3 9 (by decide)]; rfl)
      apply rt_size hactL (ip94 130 (by decide)) (by rw [fn94_op_c3 10 (by decide)]; rfl)
      rw [show (t1PackU64 q0B (off + 1) k').data.size = 9 * k' from hTlSz]
      apply rt_not hcfg hactL (ip94 131 (by decide)) (by rw [fn94_op_c3 11 (by decide)]; rfl) (fitsNum_small _ (by omega))
      exact runsTo_refl _
    obtain ⟨c1, hS1⟩ := hStep
    cases k' with
    | zero =>
      have hNew : newAlts = [encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 u))] := by
        dsimp only [newAlts, u, q]; simp [List.range_succ]
      rw [show (Int.ofNat (9 * 0) == 0) = true by decide] at hS1
      rw [hNew, List.singleton_append]
      apply Exists.intro
      apply runsTo_trans hS1
      exact runsTo_until_exit _ 118 ctrl (encodeScriptNum 1) _ rfl hact (ip94 132 (by decide))
        (by rw [fn94_op_c3 12 (by decide)]; rfl) rfl rfl t1_toBool_one'
    | succ k'' =>
      have hNz : (Int.ofNat (9 * (k'' + 1)) == 0) = false := t1_ofNat_beq0 _ (by omega)
      rw [hNz] at hS1
      obtain ⟨cRest, hRest⟩ := ih (off + 1) (by omega) (by omega)
        (encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 u)) :: altAcc)
      have hNewEq :
          ((List.range (k'' + 1)).map (fun j =>
            encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U64 (readU32LE q0B (4 * (off + 1 + j)))))))).reverse ++
          (encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 u)) :: altAcc) = newAlts ++ altAcc := by
        dsimp only [newAlts, u, q]
        rw [show ((List.range (k'' + 1)).map (fun j =>
            encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U64 (readU32LE q0B (4 * (off + 1 + j)))))))).reverse ++
            (encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U64 (readU32LE q0B (4 * off))))) :: altAcc) =
            (((List.range (k'' + 1)).map (fun j =>
              encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U64 (readU32LE q0B (4 * (off + 1 + j)))))))).reverse ++
             [encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U64 (readU32LE q0B (4 * off)))))]) ++ altAcc by
          simp [List.append_assoc]]
        apply congrArg (· ++ altAcc)
        have hR : ((List.range (k'' + 1 + 1)).map (fun j =>
            encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U64 (readU32LE q0B (4 * (off + j)))))))).reverse =
            ((List.range (k'' + 1)).map (fun j =>
              encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U64 (readU32LE q0B (4 * (off + 1 + j)))))))).reverse ++
            [encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U64 (readU32LE q0B (4 * off)))))] := by
          rw [show k'' + 1 + 1 = (k'' + 1) + 1 from rfl, List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons]
          simp only [Nat.add_zero]
          apply congrArg (· ++ [encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U64 (readU32LE q0B (4 * off)))))])
          apply congrArg List.reverse; apply List.map_congr_left; intro j _
          dsimp only [Function.comp]
          rw [show off + j.succ = off + 1 + j by omega]
        exact hR.symm
      rw [hNewEq] at hRest
      apply Exists.intro
      apply runsTo_trans hS1
      apply runsTo_trans (runsTo_until_continue _ 118 ctrl (encodeScriptNum 0) _ rfl hact (ip94 132 (by decide))
        (by rw [fn94_op_c3 12 (by decide)]; rfl) rfl rfl t1_toBool_zero')
      exact hRest

/-- IN 6 alt-pop loop (`146..151`): pops canonical `pack17` elements from `alt` onto main stack until `-1`. -/
private theorem fn94_t1a_pop_alt_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn4 : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (ws : List EF3) (hCan : ∀ w ∈ ws, w.canonical) (stkAcc : List ByteArray) :
    ∃ cost, RunsTo cost
      { ops := m2v2FnOps_94, ip := 147, codeSep := cs,
        stack := stkAcc, altStack := ws.map (fun w => encodeScriptNum (pack17 w)) ++ [encodeScriptNum (-1)],
        controlStack := .loop 146 false :: ctrl, fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 152, codeSep := cs,
        stack := encodeScriptNum (-1) :: (ws.reverse.map (fun w => encodeScriptNum (pack17 w)) ++ stkAcc),
        altStack := [], controlStack := ctrl, fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  induction ws generalizing stkAcc with
  | nil =>
    have hactL : executionIsActive (.loop 146 false :: ctrl) = true := by simp [executionIsActive, hact]
    apply Exists.intro
    apply rt_fromAlt hactL (ip94 147 (by decide)) (by rw [fn94_op_c3 27 (by decide)]; rfl)
    apply rt_dup hactL (ip94 148 (by decide)) (by rw [fn94_op_c3 28 (by decide)]; rfl)
    apply rt_push .op0 _ hcfg hactL (ip94 149 (by decide)) (by rw [fn94_op_c3 29 (by decide)]; rfl) (by decide) (by decide)
    rw [t0_enc_0]
    apply rt_lt hcfg hactL (ip94 150 (by decide)) (by rw [fn94_op_c3 30 (by decide)]; rfl)
      (by unfold FitsNum; rw [← t0_enc_neg1]; decide) (fitsNum_small 0 (by decide))
    rw [show decide ((-1 : Int) < Int.ofNat 0) = true by decide]
    exact runsTo_until_exit _ 146 ctrl (encodeBool true) _ rfl hact (ip94 151 (by decide))
      (by rw [fn94_op_c3 31 (by decide)]; rfl) rfl rfl (by decide)
  | cons w tl ih =>
    have hactL : executionIsActive (.loop 146 false :: ctrl) = true := by simp [executionIsActive, hact]
    have hwC : w.canonical := hCan w (List.mem_cons_self ..)
    have hNotLt : decide (pack17 w < Int.ofNat 0) = false :=
      decide_eq_false (by have := t0_pack17_nonneg w hwC; change ¬ (pack17 w < 0); omega)
    obtain ⟨cRest, hRest⟩ := ih (fun x hx => hCan x (List.mem_cons_of_mem _ hx)) (encodeScriptNum (pack17 w) :: stkAcc)
    have hRev : (w :: tl).reverse.map (fun w => encodeScriptNum (pack17 w)) ++ stkAcc =
        tl.reverse.map (fun w => encodeScriptNum (pack17 w)) ++ (encodeScriptNum (pack17 w) :: stkAcc) := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hRev]
    apply Exists.intro
    simp only [List.map_cons, List.cons_append]
    apply rt_fromAlt hactL (ip94 147 (by decide)) (by rw [fn94_op_c3 27 (by decide)]; rfl)
    apply rt_dup hactL (ip94 148 (by decide)) (by rw [fn94_op_c3 28 (by decide)]; rfl)
    apply rt_push .op0 _ hcfg hactL (ip94 149 (by decide)) (by rw [fn94_op_c3 29 (by decide)]; rfl) (by decide) (by decide)
    rw [t0_enc_0]
    apply rt_lt hcfg hactL (ip94 150 (by decide)) (by rw [fn94_op_c3 30 (by decide)]; rfl)
      (t0_pack17_fits w hwC) (fitsNum_small 0 (by decide))
    rw [hNotLt]
    apply runsTo_trans (runsTo_until_continue _ 146 ctrl (encodeBool false) _ rfl hact (ip94 151 (by decide))
      (by rw [fn94_op_c3 31 (by decide)]; rfl) rfl rfl (by decide))
    exact hRest

/-- IN 6 `n0B > 0` branch (`63..248`): computes `sumWB` and verifies `out6[0..24) = encodeEF3_24 sumWB`. -/
private theorem fn94_t1a_t0b_pos (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn4 : List (ByteArray × ByteArray)) (htbl4 : HasWhirM2V2Blob4Table fn4)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (shared leaves1A out6 : ByteArray) (m0 : Nat)
    (hShSz : shared.size = 1151) (hOutSz : out6.size = 248)
    (hm0Lo : 12 ≤ m0) (hm0Hi : m0 ≤ 19)
    (hqLt : ∀ i < m0 - 11, readU32LE (shared.extract (985 + 4 * (m0 - (m0 - 11))) (985 + 4 * m0)) (4 * i) < 2 ^ 24)
    (hZsCan : ∀ j < 12, (decodeEF3_24 (shared.extract (288 + 24 * j) (288 + 24 * (j + 1)))).canonical)
    (hGam1Can : (decodeEF3_24 (shared.extract 960 984)).canonical)
    (hOut0Eq :
      let n0B := m0 - 11
      let q0B := shared.extract (985 + 4 * (m0 - n0B)) (985 + 4 * m0)
      let gam1 := decodeEF3_24 (shared.extract 960 984)
      let entries := quadTableEntries (shared.extract 288 576) 6
      let wsB := (List.range n0B).map (fun i =>
        m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U64 (readU32LE q0B (4 * i))))
      let mults := shared.extract 1061 1080
      let sumWB := m2v2T0BGamAccum mults 11 (11 + n0B) gam1 wsB 0 19 (EF3.mul gam1 gam1) EF3.zero
      out6.extract 0 24 = encodeEF3_24 sumWB) :
    let n0B := m0 - 11
    let q0Blob := shared.extract 985 (985 + 4 * m0)
    let mults := shared.extract 1061 1080
    ∃ cost, RunsTo cost
      { ops := m2v2FnOps_94, ip := 63, codeSep := cs,
        stack := [encodeScriptNum (Int.ofNat n0B), mults, q0Blob, shared, leaves1A, out6],
        altStack := [], controlStack := ctrl, fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 248, codeSep := cs,
        stack := [shared, leaves1A, out6],
        altStack := [], controlStack := ctrl, fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro n0B q0Blob mults
  have hn0BLo : 1 ≤ n0B := by omega
  have hn0BHi : n0B ≤ 8 := by omega
  have hqBlobSz : q0Blob.size = 4 * m0 := by
    dsimp only [q0Blob]; rw [ba_size_extract _ 985 (985 + 4 * m0) (by omega)]; omega
  have hMultsSz : mults.size = 19 := by
    dsimp only [mults]; rw [ba_size_extract _ 1061 1080 (by omega)]; omega
  let q0B := shared.extract (985 + 4 * (m0 - n0B)) (985 + 4 * m0)
  have hq0BSz : q0B.size = 4 * n0B := by
    dsimp only [q0B]; rw [ba_size_extract _ (985 + 4 * (m0 - n0B)) (985 + 4 * m0) (by omega)]; omega
  have hq0BEq : q0Blob.extract (4 * (m0 - n0B)) q0Blob.size = q0B := by
    rw [hqBlobSz]; dsimp only [q0Blob, q0B]
    have h := ba_extract_extract shared 985 (985 + 4 * m0) (4 * (m0 - n0B)) (4 * n0B) (by omega) (by omega)
    rw [show 4 * (m0 - n0B) + 4 * n0B = 4 * m0 by omega,
        show 985 + 4 * (m0 - n0B) + 4 * n0B = 985 + 4 * m0 by omega] at h; exact h
  have hlk1a := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_66
  have hlk9E := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_10
  have hlk28 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_77
  have hlk9D := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_9
  have hlk00 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_46
  have hlk01 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_47
  have hlk03 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_49
  have hlk05 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_51
  let gam1 := decodeEF3_24 (shared.extract 960 984)
  let entries := quadTableEntries (shared.extract 288 576) 6
  let wsB := (List.range n0B).map (fun i =>
    m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U64 (readU32LE q0B (4 * i))))
  have hZsPairs : ∀ i < 6,
      (decodeEF3_24 ((shared.extract 288 576).extract (48 * i) (48 * i + 24))).canonical ∧
      (decodeEF3_24 ((shared.extract 288 576).extract (48 * i + 24) (48 * i + 48))).canonical := by
    intro i hi
    have h1 : (shared.extract 288 576).extract (48 * i) (48 * i + 24) = shared.extract (288 + 24 * (2 * i)) (288 + 24 * (2 * i + 1)) := by
      have h := ba_extract_extract shared 288 576 (48 * i) 24 (by omega) (by omega)
      rw [show 288 + 48 * i = 288 + 24 * (2 * i) by omega,
          show 288 + 24 * (2 * i) + 24 = 288 + 24 * (2 * i + 1) by omega] at h; exact h
    have h2 : (shared.extract 288 576).extract (48 * i + 24) (48 * i + 48) = shared.extract (288 + 24 * (2 * i + 1)) (288 + 24 * (2 * i + 1 + 1)) := by
      have h := ba_extract_extract shared 288 576 (48 * i + 24) 24 (by omega) (by omega)
      rw [show 48 * i + 24 + 24 = 48 * i + 48 by omega,
          show 288 + (48 * i + 24) = 288 + 24 * (2 * i + 1) by omega,
          show 288 + 24 * (2 * i + 1) + 24 = 288 + 24 * (2 * i + 1 + 1) by omega] at h; exact h
    rw [h1, h2]; exact ⟨hZsCan (2 * i) (by omega), hZsCan (2 * i + 1) (by omega)⟩
  have hEntLen : entries.length = 6 := t1_quadTableEntries_length (shared.extract 288 576) 6
  have hEntCan : ∀ e ∈ entries, e.1.canonical ∧ e.2.1.canonical ∧ e.2.2.1.canonical ∧ e.2.2.2.canonical :=
    t1_quadTableEntries_canon (shared.extract 288 576) 6
  have hWsCan : ∀ w ∈ wsB, w.canonical := by
    intro w hw
    simp only [wsB, List.mem_map, List.mem_range] at hw
    rcases hw with ⟨i, _, rfl⟩
    exact t1_eqPowQuadLoopSpec_canon entries 6 _
  have hWsLen : wsB.length = n0B := by simp [wsB]
  obtain ⟨t5, t4, t3, t2, t1, t0, hTabs6, ht5, ht4, ht3, ht2, ht1, ht0⟩ :=
    t0_mkPowTablesSpec_6 M2V2_W24_64 t1_w24_64_canon
  obtain ⟨cU64, hU64⟩ := fn94_t1a_u64_loop tx idx cfg hcfg fn4 htbl4 cs ctrl hact
    t5 t4 t3 t2 t1 t0 ht5 ht4 ht3 ht2 ht1 ht0 q0B n0B hn0BHi hq0BSz hqLt
    [q0B, encodeScriptNum (Int.ofNat n0B), mults, shared, leaves1A, out6]
    n0B 0 hn0BLo (by omega) ByteArray.empty rfl
  rw [show q0B.extract (4 * 0) (4 * n0B) = q0B by rw [Nat.mul_zero, ← hq0BSz]; exact t0_ba_extract_full q0B,
      t1_ba_empty_append] at hU64
  obtain ⟨cEq, hEq⟩ := fn94_t1a_eq_loop tx idx cfg hcfg fn4 htbl4 cs ctrl hact
    entries hEntLen hEntCan q0B n0B hn0BHi
    [encodeScriptNum (Int.ofNat n0B), mults, shared, leaves1A, out6]
    n0B 0 hn0BLo (by omega) [encodeScriptNum (-1)]
  have hEqAlts :
      ((List.range n0B).map (fun j =>
        encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries 6 (m2v2T0U64 (readU32LE q0B (4 * (0 + j)))))))).reverse =
      wsB.reverse.map (fun w => encodeScriptNum (pack17 w)) := by
    dsimp only [wsB]
    rw [List.map_reverse, List.map_map]
    apply congrArg List.reverse; apply List.map_congr_left; intro j _
    simp only [Nat.zero_add, Function.comp]
  rw [hEqAlts] at hEq
  obtain ⟨cPop, hPop⟩ := fn94_t1a_pop_alt_loop tx idx cfg hcfg fn4 cs ctrl hact
    wsB.reverse (fun w hw => hWsCan w (List.mem_reverse.mp hw))
    [encodeScriptNum (Int.ofNat n0B), mults, shared, leaves1A, out6]
  rw [List.reverse_reverse] at hPop
  let tail5 := [encodeScriptNum (Int.ofNat n0B), mults, shared, leaves1A, out6]
  let wsPk := wsB.map (fun w => encodeScriptNum (pack17 w))
  let wStack := wsPk ++ tail5
  have hWsPkLen : wsPk.length = n0B := by simp [wsPk, wsB]
  have hWLen : wStack.length = n0B + 5 := by simp [wStack, hWsPkLen, tail5]
  -- 19-iter `gamma1` weighted sum loop (`177..224`)
  have hGamLoop : ∀ (k off : Nat) (gPow acc : EF3), 1 ≤ k → off + k = 19 →
      gPow.canonical → acc.canonical →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_94, ip := 178, codeSep := cs,
          stack := encodeScriptNum (pack17 acc) :: encodeScriptNum (pack17 gPow) ::
                   encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat 11) ::
                   encodeScriptNum (Int.ofNat (11 + n0B)) :: wStack,
          altStack := [mults.extract off 19], controlStack := .loop 177 false :: ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_94, ip := 225, codeSep := cs,
          stack := encodeScriptNum (pack17 (m2v2T0BGamAccum mults 11 (11 + n0B) gam1 wsB off k gPow acc)) ::
                   encodeScriptNum (pack17 (t0MulPow gam1 k gPow)) ::
                   encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat 11) ::
                   encodeScriptNum (Int.ofNat (11 + n0B)) :: wStack,
          altStack := [ByteArray.empty], controlStack := ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k; induction k with
    | zero => intro _ _ _ hk; omega
    | succ k' ih =>
      intro off gPow acc hk1 hok hgpC haccC
      have hactL : executionIsActive (.loop 177 false :: ctrl) = true := by simp [executionIsActive, hact]
      have hactLT : executionIsActive (.cond true :: .loop 177 false :: ctrl) = true := by simp [executionIsActive, hact]
      have hinactLF : executionIsActive (.cond false :: .loop 177 false :: ctrl) = false := by simp [executionIsActive]
      have hremSz : (mults.extract off 19).size = 19 - off := by
        rw [ba_size_extract _ off 19 (by omega)]; omega
      have hb0 : (mults.extract off 19).extract 0 1 = mults.extract off (off + 1) := by
        have h := ba_extract_extract mults off 19 0 1 (by omega) (by omega)
        simpa [Nat.add_zero] using h
      have hbt : (mults.extract off 19).extract 1 (mults.extract off 19).size = mults.extract (off + 1) 19 := by
        rw [hremSz]
        have h := ba_extract_extract mults off 19 1 (19 - off - 1) (by omega) (by omega)
        simpa [show 1 + (19 - off - 1) = 19 - off by omega, show off + 1 + (19 - off - 1) = 19 by omega] using h
      have hb0Sz : (mults.extract off (off + 1)).size = 1 := by
        rw [ba_size_extract _ off (off + 1) (by omega)]; omega
      let u := decodeNatLE (mults.extract off (off + 1)).data.toList
      have huLt : u < 256 := by
        have h := decodeNatLE_lt_256_pow (mults.extract off (off + 1)).data.toList
        have hl : (mults.extract off (off + 1)).data.toList.length = 1 := by rw [Array.length_toList]; exact hb0Sz
        rw [hl] at h; exact h
      have huCatSz : (mults.extract off (off + 1) ++ ByteArray.mk #[0x00]).data.size = 2 := by
        rw [t0_ba_data_size_append]; change (mults.extract off (off + 1)).size + 1 = 2; omega
      have huDec : decodeScriptNum (mults.extract off (off + 1) ++ ByteArray.mk #[0x00]) = Int.ofNat u := by
        simpa [u, zeroByte] using decodeScriptNum_append_zero (mults.extract off (off + 1))
      have hNextSz : (mults.extract (off + 1) 19).size = k' := by
        rw [ba_size_extract _ (off + 1) 19 (by omega)]; omega
      let cond := decide (11 ≤ u) && decide (u < 11 + n0B)
      let acc' := if 11 ≤ u ∧ u < 11 + n0B then EF3.add acc (EF3.mul (wsB.getD (u - 11) EF3.zero) gPow) else acc
      have hacc'C : acc'.canonical := by
        dsimp only [acc']; split
        · exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
                 ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
                 ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
        · exact haccC
      have hBranch : ∃ cB, RunsTo cB
          { ops := m2v2FnOps_94, ip := 194, codeSep := cs,
            stack := encodeBool cond ::
                     encodeScriptNum (Int.ofNat u) :: encodeScriptNum (pack17 acc) :: encodeScriptNum (pack17 gPow) ::
                     encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat 11) ::
                     encodeScriptNum (Int.ofNat (11 + n0B)) :: wStack,
            altStack := [mults.extract (off + 1) 19], controlStack := .loop 177 false :: ctrl,
            fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_94, ip := 211, codeSep := cs,
            stack := encodeScriptNum (pack17 acc') :: encodeScriptNum (pack17 gPow) ::
                     encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat 11) ::
                     encodeScriptNum (Int.ofNat (11 + n0B)) :: wStack,
            altStack := [mults.extract (off + 1) 19], controlStack := .loop 177 false :: ctrl,
            fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        by_cases hIn : 11 ≤ u ∧ u < 11 + n0B
        · have hCondT : cond = true := by
            dsimp only [cond]; rw [decide_eq_true hIn.1, decide_eq_true hIn.2]; rfl
          have hAcc'Eq : acc' = EF3.add acc (EF3.mul (wsB.getD (u - 11) EF3.zero) gPow) := by
            dsimp only [acc']; rw [ite_eq_left hIn]
          have hwMem : wsB.getD (u - 11) EF3.zero ∈ wsB := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact List.getElem_mem _
          have hwC : (wsB.getD (u - 11) EF3.zero).canonical := hWsCan _ hwMem
          have hPickW : (encodeScriptNum (pack17 acc) :: encodeScriptNum (pack17 gPow) ::
              encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat 11) ::
              encodeScriptNum (Int.ofNat (11 + n0B)) :: wStack)[u - 11 + 5]? =
              some (encodeScriptNum (pack17 (wsB.getD (u - 11) EF3.zero))) := by
            have h1 : (encodeScriptNum (pack17 acc) :: encodeScriptNum (pack17 gPow) ::
                encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat 11) ::
                encodeScriptNum (Int.ofNat (11 + n0B)) :: wStack)[u - 11 + 5]? = wStack[u - 11]? := rfl
            rw [h1]; dsimp only [wStack]
            rw [List.getElem?_append_left (by omega)]
            dsimp only [wsPk]
            rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          have ⟨hAddPb, hAddUnp⟩ := t0_add_mulUnredPk_spec acc (wsB.getD (u - 11) EF3.zero) gPow haccC hwC hgpC
          have hpbMul : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (wsB.getD (u - 11) EF3.zero)) (pack17 gPow)) :=
            m2v2MulUnredPk_packedBound (by decide)
              (by simpa only [Nat.one_mul] using pack17_packedBound _ hwC)
              (by simpa only [Nat.one_mul] using pack17_packedBound _ hgpC)
          have hAddFits : FitsNum (pack17 acc + m2v2MulUnredPk (pack17 (wsB.getD (u - 11) EF3.zero)) (pack17 gPow)) :=
            packedBound_fitsNum (Nat.le_refl _) hAddPb
          have hMulFits : FitsNum (m2v2MulUnredPk (pack17 (wsB.getD (u - 11) EF3.zero)) (pack17 gPow)) :=
            packedBound_fitsNum (by unfold PNat; decide) hpbMul
          rw [hCondT, hAcc'Eq]
          apply Exists.intro
          apply t0_rt_if hactL (ip94 194 (by decide)) (by rw [fn94_op_c4 34 (by decide)]; rfl)
          rw [show toBool (encodeBool true) = true by decide]
          apply rt_smallInt 4 hactLT (ip94 195 (by decide)) (by rw [fn94_op_c4 35 (by decide)]; rfl)
          apply rt_pick hcfg hactLT (ip94 196 (by decide)) (by rw [fn94_op_c4 36 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
          apply rt_sub hcfg hactLT (ip94 197 (by decide)) (by rw [fn94_op_c4 37 (by decide)]; rfl)
            (fitsNum_small u (by omega)) (fitsNum_small 11 (by decide))
            (by rw [t0_ofNat_sub hIn.1]; exact fitsNum_small (u - 11) (by omega))
          rw [t0_ofNat_sub hIn.1]
          apply rt_smallInt 5 hactLT (ip94 198 (by decide)) (by rw [fn94_op_c4 38 (by decide)]; rfl)
          apply rt_add hcfg hactLT (ip94 199 (by decide)) (by rw [fn94_op_c4 39 (by decide)]; rfl)
            (fitsNum_small (u - 11) (by omega)) (fitsNum_small 5 (by decide))
            (by rw [t0_ofNat_add]; exact fitsNum_small (u - 11 + 5) (by omega))
          rw [t0_ofNat_add]
          apply rt_pick hcfg hactLT (ip94 200 (by decide)) (by rw [fn94_op_c5 0 (by decide)]; rfl) (fitsNum_small (u - 11 + 5) (by omega)) hPickW
          apply rt_smallInt 2 hactLT (ip94 201 (by decide)) (by rw [fn94_op_c5 1 (by decide)]; rfl)
          apply rt_pick hcfg hactLT (ip94 202 (by decide)) (by rw [fn94_op_c5 2 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
          apply rt_smallInt 3 hactLT (ip94 203 (by decide)) (by rw [fn94_op_c5 3 (by decide)]; rfl)
          rw [t0_enc_small3]
          apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn49_MULE_UNRED_PK_gen) hactLT (ip94 204 (by decide)) (by rw [fn94_op_c5 4 (by decide)]; rfl) hlk03 decode_m2v2FnBody_49
            ⟨htbl4, rfl, hcfg, rfl, rfl, rfl, 1, 1, pack17 (wsB.getD (u - 11) EF3.zero), pack17 gPow, _,
             by decide, by decide, by decide,
             by simpa only [Nat.one_mul] using pack17_packedBound _ hwC,
             by simpa only [Nat.one_mul] using pack17_packedBound _ hgpC, rfl, rfl⟩
          apply rt_add hcfg hactLT (ip94 205 (by decide)) (by rw [fn94_op_c5 5 (by decide)]; rfl)
            (t0_pack17_fits acc haccC) hMulFits hAddFits
          apply rt_smallInt 1 hactLT (ip94 206 (by decide)) (by rw [fn94_op_c5 6 (by decide)]; rfl)
          rw [t0_enc_small1]
          apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn47_CANON17_pb) hactLT (ip94 207 (by decide)) (by rw [fn94_op_c5 7 (by decide)]; rfl) hlk01 decode_m2v2FnBody_47
            ⟨htbl4, rfl, hcfg, rfl, rfl, rfl, _, _, hAddPb, rfl, rfl⟩
          rw [hAddUnp]
          apply t0_rt_else (ip94 208 (by decide)) (by rw [fn94_op_c5 8 (by decide)]; rfl)
          apply t0_rt_skip_inactive hinactLF fn94_skip_209_209
          apply t0_rt_endif (ip94 210 (by decide)) (by rw [fn94_op_c5 10 (by decide)]; rfl)
          exact runsTo_refl _
        · have hCondF : cond = false := by
            dsimp only [cond]
            by_cases h1 : 11 ≤ u
            · have h2 : ¬ (u < 11 + n0B) := fun h => hIn ⟨h1, h⟩
              rw [decide_eq_false h2, Bool.and_false]
            · rw [decide_eq_false h1, Bool.false_and]
          have hAcc'Eq : acc' = acc := by dsimp only [acc']; rw [ite_eq_right hIn]
          rw [hCondF, hAcc'Eq]
          apply Exists.intro
          apply t0_rt_if hactL (ip94 194 (by decide)) (by rw [fn94_op_c4 34 (by decide)]; rfl)
          rw [show toBool (encodeBool false) = false by decide]
          apply t0_rt_skip_inactive hinactLF fn94_skip_195_207
          apply t0_rt_else (ip94 208 (by decide)) (by rw [fn94_op_c5 8 (by decide)]; rfl)
          apply rt_drop hactLT (ip94 209 (by decide)) (by rw [fn94_op_c5 9 (by decide)]; rfl)
          apply t0_rt_endif (ip94 210 (by decide)) (by rw [fn94_op_c5 10 (by decide)]; rfl)
          exact runsTo_refl _
      obtain ⟨cB, hB⟩ := hBranch
      have hStep : ∃ c1, RunsTo c1
          { ops := m2v2FnOps_94, ip := 178, codeSep := cs,
            stack := encodeScriptNum (pack17 acc) :: encodeScriptNum (pack17 gPow) ::
                     encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat 11) ::
                     encodeScriptNum (Int.ofNat (11 + n0B)) :: wStack,
            altStack := [mults.extract off 19], controlStack := .loop 177 false :: ctrl,
            fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_94, ip := 224, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat k' == 0) = true then 1 else 0) ::
                     encodeScriptNum (pack17 acc') :: encodeScriptNum (pack17 (EF3.mul gPow gam1)) ::
                     encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat 11) ::
                     encodeScriptNum (Int.ofNat (11 + n0B)) :: wStack,
            altStack := [mults.extract (off + 1) 19], controlStack := .loop 177 false :: ctrl,
            fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply Exists.intro
        apply rt_fromAlt hactL (ip94 178 (by decide)) (by rw [fn94_op_c4 18 (by decide)]; rfl)
        apply rt_smallInt 1 hactL (ip94 179 (by decide)) (by rw [fn94_op_c4 19 (by decide)]; rfl)
        apply rt_split hcfg hactL (ip94 180 (by decide)) (by rw [fn94_op_c4 20 (by decide)]; rfl) (fitsNum_small 1 (by decide)) (by rw [hremSz]; omega)
        rw [hb0, hbt]
        apply rt_toAlt hactL (ip94 181 (by decide)) (by rw [fn94_op_c4 21 (by decide)]; rfl)
        apply rt_push (.direct 1) _ hcfg hactL (ip94 182 (by decide)) (by rw [fn94_op_c4 22 (by decide)]; rfl) (by decide) (by decide)
        apply rt_cat hcfg hactL (ip94 183 (by decide)) (by rw [fn94_op_c4 23 (by decide)]; rfl) (by rw [huCatSz]; decide)
        apply rt_bin2num hcfg hactL (ip94 184 (by decide)) (by rw [fn94_op_c4 24 (by decide)]; rfl) (by rw [huCatSz]; decide) (by rw [huDec]; exact fitsNum_small u (by omega))
        rw [huDec]
        apply rt_dup hactL (ip94 185 (by decide)) (by rw [fn94_op_c4 25 (by decide)]; rfl)
        apply rt_smallInt 5 hactL (ip94 186 (by decide)) (by rw [fn94_op_c4 26 (by decide)]; rfl)
        apply rt_pick hcfg hactL (ip94 187 (by decide)) (by rw [fn94_op_c4 27 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
        apply t0_rt_ge hcfg hactL (ip94 188 (by decide)) (by rw [fn94_op_c4 28 (by decide)]; rfl) (fitsNum_small u (by omega)) (fitsNum_small 11 (by decide))
        apply rt_over hactL (ip94 189 (by decide)) (by rw [fn94_op_c4 29 (by decide)]; rfl)
        apply rt_smallInt 7 hactL (ip94 190 (by decide)) (by rw [fn94_op_c4 30 (by decide)]; rfl)
        apply rt_pick hcfg hactL (ip94 191 (by decide)) (by rw [fn94_op_c4 31 (by decide)]; rfl) (fitsNum_small 7 (by decide)) rfl
        apply rt_lt hcfg hactL (ip94 192 (by decide)) (by rw [fn94_op_c4 32 (by decide)]; rfl) (fitsNum_small u (by omega)) (fitsNum_small (11 + n0B) (by omega))
        rw [t0_encodeBool_eq (decide (Int.ofNat u ≥ Int.ofNat 11)), t0_encodeBool_eq (decide (Int.ofNat u < Int.ofNat (11 + n0B)))]
        apply t0_rt_boolAnd hcfg hactL (ip94 193 (by decide)) (by rw [fn94_op_c4 33 (by decide)]; rfl)
          (by split <;> exact fitsNum_small _ (by decide))
          (by split <;> exact fitsNum_small _ (by decide))
        have hbEq : ((if decide (Int.ofNat u ≥ Int.ofNat 11) = true then Int.ofNat 1 else Int.ofNat 0) != 0 &&
                     (if decide (Int.ofNat u < Int.ofNat (11 + n0B)) = true then Int.ofNat 1 else Int.ofNat 0) != 0) = cond := by
          have h1 : decide (Int.ofNat u ≥ Int.ofNat 11) = decide (11 ≤ u) := by simp only [ge_iff_le, Int.ofNat_eq_natCast, Int.ofNat_le]
          have h2 : decide (Int.ofNat u < Int.ofNat (11 + n0B)) = decide (u < 11 + n0B) := by simp only [Int.ofNat_eq_natCast, Int.ofNat_lt]
          rw [h1, h2]; dsimp only [cond]
          cases decide (11 ≤ u) <;> cases decide (u < 11 + n0B) <;> rfl
        rw [hbEq]
        apply runsTo_trans hB
        apply rt_swap hactL (ip94 211 (by decide)) (by rw [fn94_op_c5 11 (by decide)]; rfl)
        apply rt_smallInt 2 hactL (ip94 212 (by decide)) (by rw [fn94_op_c5 12 (by decide)]; rfl)
        apply rt_pick hcfg hactL (ip94 213 (by decide)) (by rw [fn94_op_c5 13 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
        apply rt_push .op0 ByteArray.empty hcfg hactL (ip94 214 (by decide)) (by rw [fn94_op_c5 14 (by decide)]; rfl) (by decide) (by decide)
        apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn46_MULE_PK_gen) hactL (ip94 215 (by decide)) (by rw [fn94_op_c5 15 (by decide)]; rfl) hlk00 decode_m2v2FnBody_46
          ⟨htbl4, rfl, hcfg, rfl, rfl, rfl, 1, 1, pack17 gPow, pack17 gam1, _, by decide, by decide, by decide,
           by simpa only [Nat.one_mul] using pack17_packedBound gPow hgpC,
           by simpa only [Nat.one_mul] using pack17_packedBound gam1 hGam1Can, rfl, rfl⟩
        rw [unpack17_pack17 gPow hgpC, unpack17_pack17 gam1 hGam1Can]
        apply rt_swap hactL (ip94 216 (by decide)) (by rw [fn94_op_c5 16 (by decide)]; rfl)
        apply rt_fromAlt hactL (ip94 217 (by decide)) (by rw [fn94_op_c5 17 (by decide)]; rfl)
        apply rt_dup hactL (ip94 218 (by decide)) (by rw [fn94_op_c5 18 (by decide)]; rfl)
        apply rt_size hactL (ip94 219 (by decide)) (by rw [fn94_op_c5 19 (by decide)]; rfl)
        rw [show (mults.extract (off + 1) 19).data.size = k' from hNextSz]
        apply rt_nip hactL (ip94 220 (by decide)) (by rw [fn94_op_c5 20 (by decide)]; rfl)
        apply rt_not hcfg hactL (ip94 221 (by decide)) (by rw [fn94_op_c5 21 (by decide)]; rfl) (fitsNum_small k' (by omega))
        apply rt_swap hactL (ip94 222 (by decide)) (by rw [fn94_op_c5 22 (by decide)]; rfl)
        apply rt_toAlt hactL (ip94 223 (by decide)) (by rw [fn94_op_c5 23 (by decide)]; rfl)
        exact runsTo_refl _
      obtain ⟨c1, hS1⟩ := hStep
      cases k' with
      | zero =>
        have hEmp : mults.extract (off + 1) 19 = ByteArray.empty := by
          rw [show off + 1 = 19 by omega]; exact t0_ba_extract_zero mults 19
        rw [hEmp, show (Int.ofNat 0 == 0) = true by decide] at hS1
        apply Exists.intro
        apply runsTo_trans hS1
        exact runsTo_until_exit _ 177 ctrl (encodeScriptNum 1) _ rfl hact (ip94 224 (by decide))
          (by rw [fn94_op_c5 24 (by decide)]; rfl) rfl rfl t1_toBool_one'
      | succ k'' =>
        have hNz : (Int.ofNat (k'' + 1) == 0) = false := t1_ofNat_beq0 _ (by omega)
        rw [hNz] at hS1
        obtain ⟨cRest, hRest⟩ := ih (off + 1) (EF3.mul gPow gam1) acc' (by omega) (by omega) (t0_ef3_mul_canon _ _) hacc'C
        apply Exists.intro
        apply runsTo_trans hS1
        apply runsTo_trans (runsTo_until_continue _ 177 ctrl (encodeScriptNum 0) _ rfl hact (ip94 224 (by decide))
          (by rw [fn94_op_c5 24 (by decide)]; rfl) rfl rfl t1_toBool_zero')
        exact hRest
  -- Drop `n0B` items loop (`230..236`)
  have hDropN : ∀ (m : Nat) (xs rest alt0 : List ByteArray), 1 ≤ m → m ≤ 8 → xs.length = m →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_94, ip := 231, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat m) :: (xs ++ rest), altStack := alt0,
          controlStack := .loop 230 false :: ctrl, fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_94, ip := 237, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 0) :: rest, altStack := alt0,
          controlStack := ctrl, fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro m; induction m with
    | zero => intro _ _ _ h; omega
    | succ m' ih =>
      intro xs rest alt0 _ hm8 hxs
      cases xs with
      | nil => simp at hxs
      | cons x xs' =>
        have hactL : executionIsActive (.loop 230 false :: ctrl) = true := by simp [executionIsActive, hact]
        have h1 : RunsTo 5
            { ops := m2v2FnOps_94, ip := 231, codeSep := cs,
              stack := encodeScriptNum (Int.ofNat (m' + 1)) :: x :: (xs' ++ rest), altStack := alt0,
              controlStack := .loop 230 false :: ctrl, fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := m2v2FnOps_94, ip := 236, codeSep := cs,
              stack := encodeScriptNum (if (Int.ofNat m' == 0) = true then 1 else 0) ::
                       encodeScriptNum (Int.ofNat m') :: (xs' ++ rest), altStack := alt0,
              controlStack := .loop 230 false :: ctrl, fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
          apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+0)))) = 5)
          apply rt_swap hactL (ip94 231 (by decide)) (by rw [fn94_op_c5 31 (by decide)]; rfl)
          apply rt_drop hactL (ip94 232 (by decide)) (by rw [fn94_op_c5 32 (by decide)]; rfl)
          apply rt_1sub hcfg hactL (ip94 233 (by decide)) (by rw [fn94_op_c5 33 (by decide)]; rfl)
            (fitsNum_small (m' + 1) (by omega)) (by rw [t0_ofNat_1sub]; exact fitsNum_small m' (by omega))
          rw [t0_ofNat_1sub]
          apply rt_dup hactL (ip94 234 (by decide)) (by rw [fn94_op_c5 34 (by decide)]; rfl)
          apply rt_not hcfg hactL (ip94 235 (by decide)) (by rw [fn94_op_c5 35 (by decide)]; rfl) (fitsNum_small m' (by omega))
          exact runsTo_refl _
        cases m' with
        | zero =>
          have hnil : xs' = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hxs; omega)
          rw [hnil, List.nil_append] at h1
          rw [hnil, List.cons_append, List.nil_append]
          apply Exists.intro; apply runsTo_trans h1
          exact runsTo_until_exit _ 230 ctrl (encodeScriptNum 1) _ rfl hact (ip94 236 (by decide))
            (by rw [fn94_op_c5 36 (by decide)]; rfl) rfl rfl t1_toBool_one'
        | succ m'' =>
          have hNz : (Int.ofNat (m'' + 1) == 0) = false := t1_ofNat_beq0 _ (by omega)
          rw [hNz] at h1
          obtain ⟨c2, h2⟩ := ih xs' rest alt0 (by omega) (by omega) (by simp only [List.length_cons] at hxs; omega)
          apply Exists.intro; apply runsTo_trans h1
          apply runsTo_trans (runsTo_until_continue _ 230 ctrl (encodeScriptNum 0) _ rfl hact (ip94 236 (by decide))
            (by rw [fn94_op_c5 36 (by decide)]; rfl) rfl rfl t1_toBool_zero')
          exact h2
  -- Stitch `63..248`
  have hPickNB : wStack[n0B]? = some (encodeScriptNum (Int.ofNat n0B)) := by
    simp only [wStack]; rw [List.getElem?_append_right (by omega), hWsPkLen]; simp [tail5]
  have hPickSh : (encodeScriptNum (Int.ofNat 11) :: encodeScriptNum (Int.ofNat n0B) :: wStack)[n0B + 4]? = some shared := by
    have hsub : (encodeScriptNum (Int.ofNat 11) :: encodeScriptNum (Int.ofNat n0B) :: wStack)[n0B + 4]? = wStack[n0B + 2]? := rfl
    rw [hsub]; simp only [wStack]; rw [List.getElem?_append_right (by omega), hWsPkLen]; simp [tail5]
  have hPickMults : (encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat 11) :: encodeScriptNum (Int.ofNat n0B) :: wStack)[n0B + 4]? = some mults := by
    have hsub : (encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat 11) :: encodeScriptNum (Int.ofNat n0B) :: wStack)[n0B + 4]? = wStack[n0B + 1]? := rfl
    rw [hsub]; simp only [wStack]; rw [List.getElem?_append_right (by omega), hWsPkLen]; simp [tail5]
  let sumWB := m2v2T0BGamAccum mults 11 (11 + n0B) gam1 wsB 0 19 (EF3.mul gam1 gam1) EF3.zero
  have hSumWC : sumWB.canonical := t0_gam1_accumB_canon mults 11 (11 + n0B) gam1 wsB 0 19 (EF3.mul gam1 gam1) EF3.zero t0_ef3_zero_canon
  obtain ⟨cg, hg⟩ := hGamLoop 19 0 (EF3.mul gam1 gam1) EF3.zero (by decide) rfl (t0_ef3_mul_canon _ _) t0_ef3_zero_canon
  rw [show mults.extract 0 19 = mults by rw [← hMultsSz, t0_ba_extract_full]] at hg
  obtain ⟨cd, hd⟩ := hDropN n0B wsPk tail5 [encodeScriptNum (pack17 sumWB)] hn0BLo hn0BHi hWsPkLen
  have hSubLshift : Int.ofNat (4 * m0) - Int.ofNat (n0B * 4) = Int.ofNat (4 * (m0 - n0B)) := by
    rw [t0_ofNat_sub (by omega)]; exact congrArg Int.ofNat (by omega)
  have hSh288Sz : (shared.extract 288 576).size = 288 := by rw [ba_size_extract _ 288 576 (by omega)]; omega
  have hQuad24 : ∃ q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23,
      quadTableStack entries = [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23] := by
    have hlen : (quadTableStack entries).length = 24 := by rw [t1_quadTableStack_length, hEntLen]
    rcases l0 : quadTableStack entries with _ | ⟨q0, l1⟩; · simp [l0] at hlen
    rcases l1 with _ | ⟨q1, l2⟩; · simp [l0] at hlen
    rcases l2 with _ | ⟨q2, l3⟩; · simp [l0] at hlen
    rcases l3 with _ | ⟨q3, l4⟩; · simp [l0] at hlen
    rcases l4 with _ | ⟨q4, l5⟩; · simp [l0] at hlen
    rcases l5 with _ | ⟨q5, l6⟩; · simp [l0] at hlen
    rcases l6 with _ | ⟨q6, l7⟩; · simp [l0] at hlen
    rcases l7 with _ | ⟨q7, l8⟩; · simp [l0] at hlen
    rcases l8 with _ | ⟨q8, l9⟩; · simp [l0] at hlen
    rcases l9 with _ | ⟨q9, l10⟩; · simp [l0] at hlen
    rcases l10 with _ | ⟨q10, l11⟩; · simp [l0] at hlen
    rcases l11 with _ | ⟨q11, l12⟩; · simp [l0] at hlen
    rcases l12 with _ | ⟨q12, l13⟩; · simp [l0] at hlen
    rcases l13 with _ | ⟨q13, l14⟩; · simp [l0] at hlen
    rcases l14 with _ | ⟨q14, l15⟩; · simp [l0] at hlen
    rcases l15 with _ | ⟨q15, l16⟩; · simp [l0] at hlen
    rcases l16 with _ | ⟨q16, l17⟩; · simp [l0] at hlen
    rcases l17 with _ | ⟨q17, l18⟩; · simp [l0] at hlen
    rcases l18 with _ | ⟨q18, l19⟩; · simp [l0] at hlen
    rcases l19 with _ | ⟨q19, l20⟩; · simp [l0] at hlen
    rcases l20 with _ | ⟨q20, l21⟩; · simp [l0] at hlen
    rcases l21 with _ | ⟨q21, l22⟩; · simp [l0] at hlen
    rcases l22 with _ | ⟨q22, l23⟩; · simp [l0] at hlen
    rcases l23 with _ | ⟨q23, l24⟩; · simp [l0] at hlen
    rcases l24 with _ | ⟨_, _⟩
    · exact ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, rfl⟩
    · simp [l0] at hlen
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, hQ24⟩ := hQuad24
  apply Exists.intro
  -- `63..82`: slice `q0B`, `MK_POW 6 M2V2_W24_64`, `0 TOALT`, `6 PICK`, `BEGIN`
  apply rt_rot hact (ip94 63 (by decide)) (by rw [fn94_op_c1 23 (by decide)]; rfl)
  apply rt_dup hact (ip94 64 (by decide)) (by rw [fn94_op_c1 24 (by decide)]; rfl)
  apply rt_size hact (ip94 65 (by decide)) (by rw [fn94_op_c1 25 (by decide)]; rfl)
  rw [show q0Blob.data.size = 4 * m0 from hqBlobSz]
  apply rt_nip hact (ip94 66 (by decide)) (by rw [fn94_op_c1 26 (by decide)]; rfl)
  apply rt_smallInt 2 hact (ip94 67 (by decide)) (by rw [fn94_op_c1 27 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip94 68 (by decide)) (by rw [fn94_op_c1 28 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
  apply rt_smallInt 2 hact (ip94 69 (by decide)) (by rw [fn94_op_c1 29 (by decide)]; rfl)
  apply rt_lshift hcfg hact (ip94 70 (by decide)) (by rw [fn94_op_c1 30 (by decide)]; rfl)
    (fitsNum_small n0B (by omega)) (fitsNum_small 2 (by decide)) (by decide)
    (by rw [t0_ofNat_mul]; exact fitsNum_small (n0B * 4) (by omega))
  rw [t0_ofNat_mul]
  apply rt_sub hcfg hact (ip94 71 (by decide)) (by rw [fn94_op_c1 31 (by decide)]; rfl)
    (fitsNum_small (4 * m0) (by omega)) (fitsNum_small (n0B * 4) (by omega))
    (by rw [hSubLshift]; exact fitsNum_small _ (by omega))
  rw [hSubLshift]
  apply rt_split hcfg hact (ip94 72 (by decide)) (by rw [fn94_op_c1 32 (by decide)]; rfl)
    (fitsNum_small _ (by omega)) (by rw [hqBlobSz]; omega)
  rw [hq0BEq]
  apply rt_nip hact (ip94 73 (by decide)) (by rw [fn94_op_c1 33 (by decide)]; rfl)
  apply rt_push (.direct 9) _ hcfg hact (ip94 74 (by decide)) (by rw [fn94_op_c1 34 (by decide)]; rfl) (by decide) (by decide)
  rw [t1_enc_w24_64]
  apply rt_smallInt 6 hact (ip94 75 (by decide)) (by rw [fn94_op_c1 35 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip94 76 (by decide)) (by rw [fn94_op_c1 36 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn66_MK_POW) hact (ip94 77 (by decide)) (by rw [fn94_op_c1 37 (by decide)]; rfl) hlk1a decode_m2v2FnBody_66
    ⟨htbl4, rfl, hcfg, rfl, rfl, 6, M2V2_W24_64, [q0B, encodeScriptNum (Int.ofNat n0B), mults, shared, leaves1A, out6],
     by decide, by decide, t1_w24_64_canon, rfl, rfl, rfl⟩
  rw [hTabs6]; simp only [List.cons_append, List.nil_append]
  apply rt_push .op0 ByteArray.empty hcfg hact (ip94 78 (by decide)) (by rw [fn94_op_c1 38 (by decide)]; rfl) (by decide) (by decide)
  apply rt_toAlt hact (ip94 79 (by decide)) (by rw [fn94_op_c1 39 (by decide)]; rfl)
  apply rt_smallInt 6 hact (ip94 80 (by decide)) (by rw [fn94_op_c2 0 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip94 81 (by decide)) (by rw [fn94_op_c2 1 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
  apply t0_rt_begin hact (ip94 82 (by decide)) (by rw [fn94_op_c2 2 (by decide)]; rfl)
  -- `83..105`: `u64` loop
  apply runsTo_trans hU64
  -- `105..118`: drop `rem`, drop 6 tables + `q0B`, `PICK_SLICE_288_288`, `EQ2_QUAD_TABLE`, `FROMALT`, `-1 TOALT`, `BEGIN`
  apply rt_drop hact (ip94 105 (by decide)) (by rw [fn94_op_c2 25 (by decide)]; rfl)
  apply rt_2drop hact (ip94 106 (by decide)) (by rw [fn94_op_c2 26 (by decide)]; rfl)
  apply rt_2drop hact (ip94 107 (by decide)) (by rw [fn94_op_c2 27 (by decide)]; rfl)
  apply rt_2drop hact (ip94 108 (by decide)) (by rw [fn94_op_c2 28 (by decide)]; rfl)
  apply rt_drop hact (ip94 109 (by decide)) (by rw [fn94_op_c2 29 (by decide)]; rfl)
  apply rt_smallInt 2 hact (ip94 110 (by decide)) (by rw [fn94_op_c2 30 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip94 111 (by decide)) (by rw [fn94_op_c2 31 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn10_PICK_SLICE_288_288) hact (ip94 112 (by decide)) (by rw [fn94_op_c2 32 (by decide)]; rfl) hlk9E decode_m2v2FnBody_10
    ⟨htbl4, rfl, hcfg, rfl, rfl, rfl, 2, shared, [encodeScriptNum (Int.ofNat n0B), mults, shared, leaves1A, out6],
     fitsNum_small 2 (by decide), rfl, by omega, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (ip94 113 (by decide)) (by rw [fn94_op_c2 33 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn77_EQ2_QUAD_TABLE) hact (ip94 114 (by decide)) (by rw [fn94_op_c2 34 (by decide)]; rfl) hlk28 decode_m2v2FnBody_77
    ⟨htbl4, rfl, hcfg, hasWhirM2V2Table_self, rfl, rfl, 6, shared.extract 288 576,
     [encodeScriptNum (Int.ofNat n0B), mults, shared, leaves1A, out6],
     by decide, hSh288Sz, by omega, hZsPairs, rfl, rfl, rfl⟩
  apply rt_fromAlt hact (ip94 115 (by decide)) (by rw [fn94_op_c2 35 (by decide)]; rfl)
  apply rt_op1Negate hact (ip94 116 (by decide)) (by rw [fn94_op_c2 36 (by decide)]; rfl)
  rw [t0_enc_neg1]
  apply rt_toAlt hact (ip94 117 (by decide)) (by rw [fn94_op_c2 37 (by decide)]; rfl)
  apply t0_rt_begin hact (ip94 118 (by decide)) (by rw [fn94_op_c2 38 (by decide)]; rfl)
  -- `119..133`: `EQ_POW_QUAD_LOOP` loop
  apply runsTo_trans hEq
  -- `133..146`: drop empty, drop 24 quad-table items (`12 × 2DROP`), `BEGIN`
  apply rt_drop hact (ip94 133 (by decide)) (by rw [fn94_op_c3 13 (by decide)]; rfl)
  rw [hQ24]; simp only [List.cons_append, List.nil_append]
  apply rt_2drop hact (ip94 134 (by decide)) (by rw [fn94_op_c3 14 (by decide)]; rfl)
  apply rt_2drop hact (ip94 135 (by decide)) (by rw [fn94_op_c3 15 (by decide)]; rfl)
  apply rt_2drop hact (ip94 136 (by decide)) (by rw [fn94_op_c3 16 (by decide)]; rfl)
  apply rt_2drop hact (ip94 137 (by decide)) (by rw [fn94_op_c3 17 (by decide)]; rfl)
  apply rt_2drop hact (ip94 138 (by decide)) (by rw [fn94_op_c3 18 (by decide)]; rfl)
  apply rt_2drop hact (ip94 139 (by decide)) (by rw [fn94_op_c3 19 (by decide)]; rfl)
  apply rt_2drop hact (ip94 140 (by decide)) (by rw [fn94_op_c3 20 (by decide)]; rfl)
  apply rt_2drop hact (ip94 141 (by decide)) (by rw [fn94_op_c3 21 (by decide)]; rfl)
  apply rt_2drop hact (ip94 142 (by decide)) (by rw [fn94_op_c3 22 (by decide)]; rfl)
  apply rt_2drop hact (ip94 143 (by decide)) (by rw [fn94_op_c3 23 (by decide)]; rfl)
  apply rt_2drop hact (ip94 144 (by decide)) (by rw [fn94_op_c3 24 (by decide)]; rfl)
  apply rt_2drop hact (ip94 145 (by decide)) (by rw [fn94_op_c3 25 (by decide)]; rfl)
  apply t0_rt_begin hact (ip94 146 (by decide)) (by rw [fn94_op_c3 26 (by decide)]; rfl)
  -- `147..152`: pop `wsB` from alt
  apply runsTo_trans hPop
  apply rt_drop hact (ip94 152 (by decide)) (by rw [fn94_op_c3 32 (by decide)]; rfl)
  -- `153..177`: setup `gamma1` loop
  apply rt_depth hact (ip94 153 (by decide)) (by rw [fn94_op_c3 33 (by decide)]; rfl)
  rw [hWLen]
  apply rt_smallInt 5 hact (ip94 154 (by decide)) (by rw [fn94_op_c3 34 (by decide)]; rfl)
  apply rt_sub hcfg hact (ip94 155 (by decide)) (by rw [fn94_op_c3 35 (by decide)]; rfl)
    (fitsNum_small (n0B + 5) (by omega)) (fitsNum_small 5 (by decide))
    (by rw [t0_ofNat_sub (by omega), show n0B + 5 - 5 = n0B by omega]; exact fitsNum_small n0B (by omega))
  rw [t0_ofNat_sub (by omega), show n0B + 5 - 5 = n0B by omega]
  apply rt_pick hcfg hact (ip94 156 (by decide)) (by rw [fn94_op_c3 36 (by decide)]; rfl) (fitsNum_small n0B (by omega)) hPickNB
  apply rt_smallInt 11 hact (ip94 157 (by decide)) (by rw [fn94_op_c3 37 (by decide)]; rfl)
  apply rt_depth hact (ip94 158 (by decide)) (by rw [fn94_op_c3 38 (by decide)]; rfl)
  rw [show (encodeScriptNum (Int.ofNat 11) :: encodeScriptNum (Int.ofNat n0B) :: wStack).length = n0B + 7 by simp [hWLen]]
  apply rt_smallInt 3 hact (ip94 159 (by decide)) (by rw [fn94_op_c3 39 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip94 160 (by decide)) (by rw [fn94_op_c4 0 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn9_LOAD_SHARED_960_PK) hact (ip94 161 (by decide)) (by rw [fn94_op_c4 1 (by decide)]; rfl) hlk9D decode_m2v2FnBody_9
    ⟨htbl4, rfl, hcfg, hasWhirM2V2Table_self, rfl, rfl, rfl, n0B + 7, 3, shared,
     encodeScriptNum (Int.ofNat 11) :: encodeScriptNum (Int.ofNat n0B) :: wStack,
     by omega, by omega, by simp [hWLen]; omega, by rw [show n0B + 7 - 3 = n0B + 4 by omega]; exact hPickSh,
     by omega, hGam1Can, rfl, rfl⟩
  rw [show (encodeScriptNum (Int.ofNat 11) :: encodeScriptNum (Int.ofNat n0B) :: wStack).length + 1 = n0B + 8 by simp [hWLen]]
  apply rt_smallInt 4 hact (ip94 162 (by decide)) (by rw [fn94_op_c4 2 (by decide)]; rfl)
  apply rt_sub hcfg hact (ip94 163 (by decide)) (by rw [fn94_op_c4 3 (by decide)]; rfl)
    (fitsNum_small (n0B + 8) (by omega)) (fitsNum_small 4 (by decide))
    (by rw [t0_ofNat_sub (by omega), show n0B + 8 - 4 = n0B + 4 by omega]; exact fitsNum_small (n0B + 4) (by omega))
  rw [t0_ofNat_sub (by omega), show n0B + 8 - 4 = n0B + 4 by omega]
  apply rt_pick hcfg hact (ip94 164 (by decide)) (by rw [fn94_op_c4 4 (by decide)]; rfl) (fitsNum_small (n0B + 4) (by omega)) hPickMults
  apply rt_toAlt hact (ip94 165 (by decide)) (by rw [fn94_op_c4 5 (by decide)]; rfl)
  apply rt_rot hact (ip94 166 (by decide)) (by rw [fn94_op_c4 6 (by decide)]; rfl)
  apply rt_smallInt 2 hact (ip94 167 (by decide)) (by rw [fn94_op_c4 7 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip94 168 (by decide)) (by rw [fn94_op_c4 8 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
  apply rt_add hcfg hact (ip94 169 (by decide)) (by rw [fn94_op_c4 9 (by decide)]; rfl)
    (fitsNum_small n0B (by omega)) (fitsNum_small 11 (by decide))
    (by rw [t0_ofNat_add, show n0B + 11 = 11 + n0B by omega]; exact fitsNum_small (11 + n0B) (by omega))
  rw [t0_ofNat_add, show n0B + 11 = 11 + n0B by omega]
  apply rt_rot hact (ip94 170 (by decide)) (by rw [fn94_op_c4 10 (by decide)]; rfl)
  apply rt_rot hact (ip94 171 (by decide)) (by rw [fn94_op_c4 11 (by decide)]; rfl)
  apply rt_dup hact (ip94 172 (by decide)) (by rw [fn94_op_c4 12 (by decide)]; rfl)
  apply rt_dup hact (ip94 173 (by decide)) (by rw [fn94_op_c4 13 (by decide)]; rfl)
  apply rt_push .op0 ByteArray.empty hcfg hact (ip94 174 (by decide)) (by rw [fn94_op_c4 14 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn46_MULE_PK_gen) hact (ip94 175 (by decide)) (by rw [fn94_op_c4 15 (by decide)]; rfl) hlk00 decode_m2v2FnBody_46
    ⟨htbl4, rfl, hcfg, rfl, rfl, rfl, 1, 1, pack17 gam1, pack17 gam1, _, by decide, by decide, by decide,
     by simpa only [Nat.one_mul] using pack17_packedBound gam1 hGam1Can,
     by simpa only [Nat.one_mul] using pack17_packedBound gam1 hGam1Can, rfl, rfl⟩
  rw [unpack17_pack17 gam1 hGam1Can]
  apply rt_push .op0 ByteArray.empty hcfg hact (ip94 176 (by decide)) (by rw [fn94_op_c4 16 (by decide)]; rfl) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (pack17 EF3.zero) from rfl]
  apply t0_rt_begin hact (ip94 177 (by decide)) (by rw [fn94_op_c4 17 (by decide)]; rfl)
  -- `178..225`: `gamma1` loop
  apply runsTo_trans hg
  -- `225..248`: drop empty mults, save `sumWB`, drop `wsB`, check `PK_EF17 sumWB = out6[0..24)`, `2DROP`
  apply rt_fromAlt hact (ip94 225 (by decide)) (by rw [fn94_op_c5 25 (by decide)]; rfl)
  apply rt_drop hact (ip94 226 (by decide)) (by rw [fn94_op_c5 26 (by decide)]; rfl)
  apply rt_toAlt hact (ip94 227 (by decide)) (by rw [fn94_op_c5 27 (by decide)]; rfl)
  apply rt_2drop hact (ip94 228 (by decide)) (by rw [fn94_op_c5 28 (by decide)]; rfl)
  apply rt_sub hcfg hact (ip94 229 (by decide)) (by rw [fn94_op_c5 29 (by decide)]; rfl)
    (fitsNum_small (11 + n0B) (by omega)) (fitsNum_small 11 (by decide))
    (by rw [t0_ofNat_sub (by omega), show 11 + n0B - 11 = n0B by omega]; exact fitsNum_small n0B (by omega))
  rw [t0_ofNat_sub (by omega), show 11 + n0B - 11 = n0B by omega]
  apply t0_rt_begin hact (ip94 230 (by decide)) (by rw [fn94_op_c5 30 (by decide)]; rfl)
  apply runsTo_trans hd
  apply rt_drop hact (ip94 237 (by decide)) (by rw [fn94_op_c5 37 (by decide)]; rfl)
  apply rt_fromAlt hact (ip94 238 (by decide)) (by rw [fn94_op_c5 38 (by decide)]; rfl)
  apply rt_smallInt 5 hact (ip94 239 (by decide)) (by rw [fn94_op_c5 39 (by decide)]; rfl)
  rw [t0_enc_small5]
  apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn51_PK_EF17) hact (ip94 240 (by decide)) (by rw [fn94_op_c6 0 (by decide)]; rfl) hlk05 decode_m2v2FnBody_51
    ⟨htbl4, rfl, hcfg, rfl, rfl, rfl, sumWB, tail5, hSumWC, rfl, rfl⟩
  apply rt_smallInt 5 hact (ip94 241 (by decide)) (by rw [fn94_op_c6 1 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip94 242 (by decide)) (by rw [fn94_op_c6 2 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip94 243 (by decide)) (by rw [fn94_op_c6 3 (by decide)]; rfl) (by decide) (by decide)
  rw [t1_enc_24]
  apply rt_split hcfg hact (ip94 244 (by decide)) (by rw [fn94_op_c6 4 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by omega)
  apply rt_drop hact (ip94 245 (by decide)) (by rw [fn94_op_c6 5 (by decide)]; rfl)
  apply rt_eqVerify hact (ip94 246 (by decide)) (by rw [fn94_op_c6 6 (by decide)]; rfl) hOut0Eq.symm
  apply rt_2drop hact (ip94 247 (by decide)) (by rw [fn94_op_c6 7 (by decide)]; rfl)
  exact runsTo_refl _

/-- 400 B SHA-256 chunk-hashing loop for IN 6 (`277..294`). -/
private theorem fn94_t1a_hash_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn4 : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (buf : ByteArray) (n : Nat) (hnLe : n ≤ 7) (hBufSz : buf.size = 400 * n) (stkTail : List ByteArray)
    (k off : Nat) (hbound : off + k = n) (acc : ByteArray) (hAccSz : acc.size = 32 * off) :
    ∃ cost, RunsTo cost
      { ops := m2v2FnOps_94, ip := 278, codeSep := cs,
        stack := buf.extract (400 * off) (400 * n) :: acc :: stkTail,
        altStack := [], controlStack := .loop 277 false :: ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 295, codeSep := cs,
        stack := ByteArray.empty :: (acc ++ m2v2HashChunks 400 buf off k) :: stkTail,
        altStack := [], controlStack := ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  induction k generalizing off acc with
  | zero =>
    have hactL : executionIsActive (.loop 277 false :: ctrl) = true := by simp [executionIsActive, hact]
    have hactLT : executionIsActive (.cond true :: .loop 277 false :: ctrl) = true := by simp [executionIsActive, hact]
    have hinactLF : executionIsActive (.cond false :: .loop 277 false :: ctrl) = false := by simp [executionIsActive]
    have hEmp : buf.extract (400 * off) (400 * n) = ByteArray.empty := by
      rw [show off = n by omega]; exact t0_ba_extract_zero buf (400 * n)
    rw [hEmp]; unfold m2v2HashChunks; rw [t1_ba_append_empty]
    apply Exists.intro
    apply rt_dup hactL (ip94 278 (by decide)) (by rw [fn94_op_c6 38 (by decide)]; rfl)
    apply rt_size hactL (ip94 279 (by decide)) (by rw [fn94_op_c6 39 (by decide)]; rfl)
    apply rt_nip hactL (ip94 280 (by decide)) (by rw [fn94_op_c7 0 (by decide)]; rfl)
    apply t0_rt_if hactL (ip94 281 (by decide)) (by rw [fn94_op_c7 1 (by decide)]; rfl)
    rw [show toBool (encodeScriptNum (Int.ofNat ByteArray.empty.data.size)) = false from t1_toBool_zero']
    apply t0_rt_skip_inactive hinactLF fn94_skip_282_290
    apply t0_rt_else (ip94 291 (by decide)) (by rw [fn94_op_c7 11 (by decide)]; rfl)
    apply rt_smallInt 1 hactLT (ip94 292 (by decide)) (by rw [fn94_op_c7 12 (by decide)]; rfl)
    apply t0_rt_endif (ip94 293 (by decide)) (by rw [fn94_op_c7 13 (by decide)]; rfl)
    exact runsTo_until_exit _ 277 ctrl (encodeScriptNum (Int.ofNat 1)) _ rfl hact (ip94 294 (by decide))
      (by rw [fn94_op_c7 14 (by decide)]; rfl) rfl rfl t1_toBool_one'
  | succ k' ih =>
    have hactL : executionIsActive (.loop 277 false :: ctrl) = true := by simp [executionIsActive, hact]
    have hactLT : executionIsActive (.cond true :: .loop 277 false :: ctrl) = true := by simp [executionIsActive, hact]
    have hinactLF : executionIsActive (.cond false :: .loop 277 false :: ctrl) = false := by simp [executionIsActive]
    have hCurSz : (buf.extract (400 * off) (400 * n)).size = 400 * (k' + 1) := by
      rw [ba_size_extract _ (400 * off) (400 * n) (by omega)]; omega
    have hHd : (buf.extract (400 * off) (400 * n)).extract 0 400 = buf.extract (400 * off) (400 * (off + 1)) := by
      have h := ba_extract_extract buf (400 * off) (400 * n) 0 400 (by omega) (by omega)
      rw [Nat.zero_add, Nat.add_zero, show 400 * off + 400 = 400 * (off + 1) by omega] at h; exact h
    have hTl : (buf.extract (400 * off) (400 * n)).extract 400 (buf.extract (400 * off) (400 * n)).size =
        buf.extract (400 * (off + 1)) (400 * n) := by
      rw [hCurSz]
      have h := ba_extract_extract buf (400 * off) (400 * n) 400 (400 * k') (by omega) (by omega)
      rw [show 400 + 400 * k' = 400 * (k' + 1) by omega,
          show 400 * off + 400 = 400 * (off + 1) by omega,
          show 400 * (off + 1) + 400 * k' = 400 * n by omega] at h; exact h
    let h := Sha256.sha256 (buf.extract (400 * off) (400 * (off + 1)))
    have hhSz : h.size = 32 := sha256_size _
    have hAccNext : (acc ++ h).size = 32 * (off + 1) := by
      rw [t0_ba_size_append]; omega
    obtain ⟨cRest, hRest⟩ := ih (off + 1) (by omega) (acc ++ h) hAccNext
    unfold m2v2HashChunks; rw [← t1_ba_append_assoc]
    apply Exists.intro
    apply rt_dup hactL (ip94 278 (by decide)) (by rw [fn94_op_c6 38 (by decide)]; rfl)
    apply rt_size hactL (ip94 279 (by decide)) (by rw [fn94_op_c6 39 (by decide)]; rfl)
    rw [show (buf.extract (400 * off) (400 * n)).data.size = 400 * (k' + 1) from hCurSz]
    apply rt_nip hactL (ip94 280 (by decide)) (by rw [fn94_op_c7 0 (by decide)]; rfl)
    apply t0_rt_if hactL (ip94 281 (by decide)) (by rw [fn94_op_c7 1 (by decide)]; rfl)
    rw [show toBool (encodeScriptNum (Int.ofNat (400 * (k' + 1)))) = true from (toBool_encode_iff _).mpr (Int.ofNat_ne_zero.mpr (by omega))]
    apply rt_push (.direct 2) _ hcfg hactLT (ip94 282 (by decide)) (by rw [fn94_op_c7 2 (by decide)]; rfl) (by decide) (by decide)
    rw [t1_enc_400]
    apply rt_split hcfg hactLT (ip94 283 (by decide)) (by rw [fn94_op_c7 3 (by decide)]; rfl) (fitsNum_small 400 (by decide)) (by rw [hCurSz]; omega)
    rw [hHd, hTl]
    apply rt_swap hactLT (ip94 284 (by decide)) (by rw [fn94_op_c7 4 (by decide)]; rfl)
    apply rt_sha256 hactLT (ip94 285 (by decide)) (by rw [fn94_op_c7 5 (by decide)]; rfl)
    apply rt_rot hactLT (ip94 286 (by decide)) (by rw [fn94_op_c7 6 (by decide)]; rfl)
    apply rt_swap hactLT (ip94 287 (by decide)) (by rw [fn94_op_c7 7 (by decide)]; rfl)
    apply rt_cat hcfg hactLT (ip94 288 (by decide)) (by rw [fn94_op_c7 8 (by decide)]; rfl)
      (by rw [t0_ba_data_size_append]; change acc.size + h.size ≤ 10000; omega)
    apply rt_swap hactLT (ip94 289 (by decide)) (by rw [fn94_op_c7 9 (by decide)]; rfl)
    apply rt_push .op0 ByteArray.empty hcfg hactLT (ip94 290 (by decide)) (by rw [fn94_op_c7 10 (by decide)]; rfl) (by decide) (by decide)
    apply t0_rt_else (ip94 291 (by decide)) (by rw [fn94_op_c7 11 (by decide)]; rfl)
    apply t0_rt_skip_inactive hinactLF fn94_skip_292_292
    apply t0_rt_endif (ip94 293 (by decide)) (by rw [fn94_op_c7 13 (by decide)]; rfl)
    apply runsTo_trans (runsTo_until_continue _ 277 ctrl ByteArray.empty _ rfl hact (ip94 294 (by decide))
      (by rw [fn94_op_c7 14 (by decide)]; rfl) rfl rfl t1_toBool_zero')
    exact hRest

/-- **Certified IN 6 Branch (`T1-A+CODE_FIN`, `ip = 4..317`):**
    Installs `blob4` into `fn4`, checks `out6[0..24)` & `out6[24..248)`, and leaves
    `[leaves1AAct, q1A, n1A, shared]` at `ip = 317` (`OP_ELSE`). -/
theorem fn94_branch_T1A (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (tail : List (ByteArray × ByteArray))
    (hdisj82 : fnLookup tail (ByteArray.mk #[0x82]) = none)
    (hdisjB4 : ∀ id ∈ whirM2V2_blob4_defPairs.map Prod.fst, fnLookup tail id = none)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (mk0Shard3 mk1Shard1 blob4 leaves1A out6 : ByteArray)
    (hVal : WhirM2V2RoleT1AValid tx mk0Shard3 mk1Shard1 blob4 leaves1A out6) :
    let fn4 := whirM2V2_blob4_fnTable ++ (ByteArray.mk #[0x82], whirM2V2_blob4) :: whirM2V2_fnTable ++ tail
    ∃ (shared q1A leaves1AAct : ByteArray) (n1A : Nat) (cost : Nat),
      WhirM2V2RoleT1EpilogueValid tx shared q1A leaves1AAct n1A ∧
      RunsTo cost
        { ops := m2v2FnOps_94, ip := 4, codeSep := cs,
          stack := [mk0Shard3, mk1Shard1, blob4, leaves1A, out6],
          altStack := [], controlStack := ctrl,
          fnTable := whirM2V2_fnTable ++ tail, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_94, ip := 317, codeSep := cs,
          stack := [leaves1AAct, q1A, encodeScriptNum (Int.ofNat n1A), shared],
          altStack := [], controlStack := ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  rcases hVal with ⟨hMk0Sz, hMk1Sz, rfl, hL1ASz, hOut6Sz, inp0, m0, m1, hIn0, hIn0Sz, hIn0Max, hIn0Pref,
      hm0Lo, hm0Hi, hm0Dec, hq0Zero, hT0B, hm1Lo, hm1Hi, hm1Dec, hq1Zero, hL1AZero, hOut6Rest, hEpi⟩
  let fn4 := whirM2V2_blob4_fnTable ++ (ByteArray.mk #[0x82], whirM2V2_blob4) :: whirM2V2_fnTable ++ tail
  have htbl4 : HasWhirM2V2Blob4Table fn4 := ⟨tail, rfl⟩
  let shared := inp0.unlockingBytecode.extract 8122 9273
  have hShSz : shared.size = 1151 := by rw [ba_size_extract _ 8122 9273 (by omega)]; omega
  let n0B := m0 - 11
  let q0Blob := shared.extract 985 (985 + 4 * m0)
  let mults := shared.extract 1061 1080
  let q1Blob := shared.extract 1081 (1081 + 4 * m1)
  let n1A := min m1 7
  let q1A := shared.extract 1081 (1081 + 4 * n1A)
  let leaves1AAct := leaves1A.extract 0 (400 * n1A)
  have hq0BlobSz : q0Blob.size = 4 * m0 := by rw [ba_size_extract _ 985 (985 + 4 * m0) (by omega)]; omega
  have hq1BlobSz : q1Blob.size = 4 * m1 := by rw [ba_size_extract _ 1081 (1081 + 4 * m1) (by omega)]; omega
  have hq1AEq : q1Blob.extract 0 (4 * n1A) = q1A := by
    have h := ba_extract_extract shared 1081 (1081 + 4 * m1) 0 (4 * n1A) (by omega) (by omega)
    simpa [Nat.add_zero] using h
  have hL1AActSz : leaves1AAct.size = 400 * n1A := by rw [ba_size_extract _ 0 (400 * n1A) (by omega)]; omega
  have hlkB9 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_37
  have hlkBC := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_40
  have hlkB7 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_35
  have hlkB2 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_30
  have hRshiftM0 : Int.fdiv (Int.ofNat (4 * m0)) (Int.ofNat 4) = Int.ofNat m0 := by
    rw [t0_ofNat_fdiv]; exact congrArg Int.ofNat (by omega)
  have hRshiftM1 : Int.fdiv (Int.ofNat (4 * m1)) (Int.ofNat 4) = Int.ofNat m1 := by
    rw [t0_ofNat_fdiv]; exact congrArg Int.ofNat (by omega)
  have hMaxN0B : (if Int.ofNat m0 - Int.ofNat 11 > Int.ofNat 0 then Int.ofNat m0 - Int.ofNat 11 else Int.ofNat 0) = Int.ofNat n0B := by
    by_cases h : m0 > 11
    · rw [ite_eq_left (by simp only [Int.ofNat_eq_natCast]; omega), t0_ofNat_sub (by omega)]
    · rw [ite_eq_right (by simp only [Int.ofNat_eq_natCast]; omega)]; exact congrArg Int.ofNat (by omega)
  have hMinN1A : (if Int.ofNat m1 < Int.ofNat 7 then Int.ofNat m1 else Int.ofNat 7) = Int.ofNat n1A := by
    by_cases h : m1 < 7
    · rw [ite_eq_left (by simp only [Int.ofNat_eq_natCast]; omega)]; exact congrArg Int.ofNat (by omega)
    · rw [ite_eq_right (by simp only [Int.ofNat_eq_natCast]; omega)]; exact congrArg Int.ofNat (by omega)
  -- Middle T0B branch (`48..249`): handles both `n0B = 0` and `n0B > 0`
  have hT0BRun : ∃ cM, RunsTo cM
      { ops := m2v2FnOps_94, ip := 48, codeSep := cs,
        stack := [encodeScriptNum (Int.ofNat n0B), mults, q0Blob, shared, leaves1A, out6],
        altStack := [], controlStack := ctrl, fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 249, codeSep := cs,
        stack := [shared, leaves1A, out6],
        altStack := [], controlStack := ctrl, fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    by_cases hn0 : n0B = 0
    · have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      have hinactF : executionIsActive (.cond false :: ctrl) = false := by simp [executionIsActive]
      have hOut0Zero : out6.extract 0 24 = m2v2ZeroBytes 24 := by
        dsimp only at hT0B; rw [ite_eq_left hn0] at hT0B; exact hT0B
      apply Exists.intro
      apply rt_dup hact (ip94 48 (by decide)) (by rw [fn94_op_c1 8 (by decide)]; rfl)
      apply rt_not hcfg hact (ip94 49 (by decide)) (by rw [fn94_op_c1 9 (by decide)]; rfl) (fitsNum_small n0B (by omega))
      rw [hn0, show (Int.ofNat 0 == 0) = true by decide, ite_eq_left rfl]
      apply t0_rt_if hact (ip94 50 (by decide)) (by rw [fn94_op_c1 10 (by decide)]; rfl)
      rw [t1_toBool_one']
      apply rt_2drop hactT (ip94 51 (by decide)) (by rw [fn94_op_c1 11 (by decide)]; rfl)
      apply rt_drop hactT (ip94 52 (by decide)) (by rw [fn94_op_c1 12 (by decide)]; rfl)
      apply rt_smallInt 2 hactT (ip94 53 (by decide)) (by rw [fn94_op_c1 13 (by decide)]; rfl)
      apply rt_pick hcfg hactT (ip94 54 (by decide)) (by rw [fn94_op_c1 14 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
      apply rt_push (.direct 1) _ hcfg hactT (ip94 55 (by decide)) (by rw [fn94_op_c1 15 (by decide)]; rfl) (by decide) (by decide)
      rw [t1_enc_24]
      apply rt_split hcfg hactT (ip94 56 (by decide)) (by rw [fn94_op_c1 16 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by omega)
      apply rt_drop hactT (ip94 57 (by decide)) (by rw [fn94_op_c1 17 (by decide)]; rfl)
      apply rt_push .op0 ByteArray.empty hcfg hactT (ip94 58 (by decide)) (by rw [fn94_op_c1 18 (by decide)]; rfl) (by decide) (by decide)
      rw [t0_enc_0]
      apply rt_push (.direct 1) _ hcfg hactT (ip94 59 (by decide)) (by rw [fn94_op_c1 19 (by decide)]; rfl) (by decide) (by decide)
      rw [t1_enc_24]
      apply rt_num2bin hcfg hactT (ip94 60 (by decide)) (by rw [fn94_op_c1 20 (by decide)]; rfl)
        (fitsNum_small 24 (by decide)) (by decide) (fitsNum_small 0 (by decide)) (t1_num2bin_zero 24)
      apply rt_eqVerify hactT (ip94 61 (by decide)) (by rw [fn94_op_c1 21 (by decide)]; rfl) hOut0Zero
      apply t0_rt_else (ip94 62 (by decide)) (by rw [fn94_op_c1 22 (by decide)]; rfl)
      apply t0_rt_skip_inactive hinactF fn94_skip_63_247
      apply t0_rt_endif (ip94 248 (by decide)) (by rw [fn94_op_c6 8 (by decide)]; rfl)
      exact runsTo_refl _
    · have hactE : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      have hinactF : executionIsActive (.cond false :: ctrl) = false := by simp [executionIsActive]
      dsimp only at hT0B; rw [ite_eq_right hn0] at hT0B
      rcases hT0B with ⟨hqLt, hZsCan, hGam1Can, hOut0Eq⟩
      obtain ⟨cPos, hPos⟩ := fn94_t1a_t0b_pos tx idx cfg hcfg fn4 htbl4 cs (.cond true :: ctrl) hactE
        shared leaves1A out6 m0 hShSz hOut6Sz (by omega) hm0Hi hqLt hZsCan hGam1Can hOut0Eq
      apply Exists.intro
      apply rt_dup hact (ip94 48 (by decide)) (by rw [fn94_op_c1 8 (by decide)]; rfl)
      apply rt_not hcfg hact (ip94 49 (by decide)) (by rw [fn94_op_c1 9 (by decide)]; rfl) (fitsNum_small n0B (by omega))
      rw [t1_ofNat_beq0 n0B hn0, ite_eq_right (by decide : ¬ (false = true))]
      apply t0_rt_if hact (ip94 50 (by decide)) (by rw [fn94_op_c1 10 (by decide)]; rfl)
      rw [t1_toBool_zero']
      apply t0_rt_skip_inactive hinactF fn94_skip_51_61
      apply t0_rt_else (ip94 62 (by decide)) (by rw [fn94_op_c1 22 (by decide)]; rfl)
      apply runsTo_trans hPos
      apply t0_rt_endif (ip94 248 (by decide)) (by rw [fn94_op_c6 8 (by decide)]; rfl)
      exact runsTo_refl _
  obtain ⟨cM, hM⟩ := hT0BRun
  -- Leaf hashing loop (`277..295`)
  obtain ⟨cH, hH⟩ := fn94_t1a_hash_loop tx idx cfg hcfg fn4 cs ctrl hact
    leaves1AAct n1A (by omega) hL1AActSz [leaves1AAct, q1A, encodeScriptNum (Int.ofNat n1A), shared, out6]
    n1A 0 (by omega) ByteArray.empty rfl
  rw [show leaves1AAct.extract (400 * 0) (400 * n1A) = leaves1AAct by rw [Nat.mul_zero, ← hL1AActSz]; exact t0_ba_extract_full leaves1AAct,
      t1_ba_empty_append] at hH
  -- Zero-pad `hashes1A` to 224 B (`296..311`)
  have hHashesSz : (m2v2HashChunks 400 leaves1AAct 0 n1A).size = 32 * n1A := by
    have hgen : ∀ k off, (m2v2HashChunks 400 leaves1AAct off k).size = 32 * k := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k' ih =>
        intro off; unfold m2v2HashChunks
        rw [t0_ba_size_append, sha256_size, ih]; omega
    exact hgen n1A 0
  have hPadRun : ∃ cP, RunsTo cP
      { ops := m2v2FnOps_94, ip := 302, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat ((7 - n1A) * 32)) :: m2v2HashChunks 400 leaves1AAct 0 n1A ::
                 leaves1AAct :: q1A :: encodeScriptNum (Int.ofNat n1A) :: shared :: [out6],
        altStack := [], controlStack := ctrl, fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 311, codeSep := cs,
        stack := (m2v2HashChunks 400 leaves1AAct 0 n1A ++ m2v2ZeroBytes ((7 - n1A) * 32)) ::
                 leaves1AAct :: q1A :: encodeScriptNum (Int.ofNat n1A) :: shared :: [out6],
        altStack := [], controlStack := ctrl, fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
    have hinactF : executionIsActive (.cond false :: ctrl) = false := by simp [executionIsActive]
    by_cases hPad0 : (7 - n1A) * 32 = 0
    · rw [hPad0]
      have hZ0 : m2v2ZeroBytes 0 = ByteArray.empty := rfl
      rw [hZ0, t1_ba_append_empty]
      apply Exists.intro
      apply rt_dup hact (ip94 302 (by decide)) (by rw [fn94_op_c7 22 (by decide)]; rfl)
      apply t0_rt_if hact (ip94 303 (by decide)) (by rw [fn94_op_c7 23 (by decide)]; rfl)
      rw [show toBool (encodeScriptNum (Int.ofNat 0)) = false from t1_toBool_zero']
      apply t0_rt_skip_inactive hinactF fn94_skip_304_307
      apply t0_rt_else (ip94 308 (by decide)) (by rw [fn94_op_c7 28 (by decide)]; rfl)
      apply rt_drop hactT (ip94 309 (by decide)) (by rw [fn94_op_c7 29 (by decide)]; rfl)
      apply t0_rt_endif (ip94 310 (by decide)) (by rw [fn94_op_c7 30 (by decide)]; rfl)
      exact runsTo_refl _
    · apply Exists.intro
      apply rt_dup hact (ip94 302 (by decide)) (by rw [fn94_op_c7 22 (by decide)]; rfl)
      apply t0_rt_if hact (ip94 303 (by decide)) (by rw [fn94_op_c7 23 (by decide)]; rfl)
      rw [show toBool (encodeScriptNum (Int.ofNat ((7 - n1A) * 32))) = true from (toBool_encode_iff _).mpr (Int.ofNat_ne_zero.mpr (by omega))]
      apply rt_push .op0 ByteArray.empty hcfg hactT (ip94 304 (by decide)) (by rw [fn94_op_c7 24 (by decide)]; rfl) (by decide) (by decide)
      rw [t0_enc_0]
      apply rt_swap hactT (ip94 305 (by decide)) (by rw [fn94_op_c7 25 (by decide)]; rfl)
      apply rt_num2bin hcfg hactT (ip94 306 (by decide)) (by rw [fn94_op_c7 26 (by decide)]; rfl)
        (fitsNum_small _ (by omega)) (by omega) (fitsNum_small 0 (by decide)) (t1_num2bin_zero _)
      apply rt_cat hcfg hactT (ip94 307 (by decide)) (by rw [fn94_op_c7 27 (by decide)]; rfl)
        (by rw [t0_ba_data_size_append, hHashesSz]
            have hz : (m2v2ZeroBytes ((7 - n1A) * 32)).size = (7 - n1A) * 32 := by simp [m2v2ZeroBytes, ByteArray.size]
            omega)
      apply t0_rt_else (ip94 308 (by decide)) (by rw [fn94_op_c7 28 (by decide)]; rfl)
      apply t0_rt_skip_inactive hinactF fn94_skip_309_309
      apply t0_rt_endif (ip94 310 (by decide)) (by rw [fn94_op_c7 30 (by decide)]; rfl)
      exact runsTo_refl _
  obtain ⟨cP, hP⟩ := hPadRun
  -- Assemble `4..317`
  refine ⟨shared, q1A, leaves1AAct, n1A, ?_⟩
  apply Exists.intro
  refine ⟨hEpi, ?_⟩
  -- `4..22`: witness sizes + `SHA256(blob4)` pin + `blob4` install
  apply rt_depth hact (ip94 4 (by decide)) (by rw [fn94_op_c0 4 (by decide)]; rfl)
  apply rt_smallInt 5 hact (ip94 5 (by decide)) (by rw [fn94_op_c0 5 (by decide)]; rfl)
  apply rt_numEqVerify hcfg hact (ip94 6 (by decide)) (by rw [fn94_op_c0 6 (by decide)]; rfl) (fitsNum_small 5 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_size hact (ip94 7 (by decide)) (by rw [fn94_op_c0 7 (by decide)]; rfl)
  rw [show mk0Shard3.data.size = 2016 from hMk0Sz]
  apply rt_push (.direct 2) _ hcfg hact (ip94 8 (by decide)) (by rw [fn94_op_c0 8 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_2016]
  apply rt_numEqVerify hcfg hact (ip94 9 (by decide)) (by rw [fn94_op_c0 9 (by decide)]; rfl) (fitsNum_small 2016 (by decide)) (fitsNum_small 2016 (by decide)) rfl
  apply rt_drop hact (ip94 10 (by decide)) (by rw [fn94_op_c0 10 (by decide)]; rfl)
  apply rt_size hact (ip94 11 (by decide)) (by rw [fn94_op_c0 11 (by decide)]; rfl)
  rw [show mk1Shard1.data.size = 1472 from hMk1Sz]
  apply rt_push (.direct 2) _ hcfg hact (ip94 12 (by decide)) (by rw [fn94_op_c0 12 (by decide)]; rfl) (by decide) (by decide)
  rw [t1_enc_1472]
  apply rt_numEqVerify hcfg hact (ip94 13 (by decide)) (by rw [fn94_op_c0 13 (by decide)]; rfl) (fitsNum_small 1472 (by decide)) (fitsNum_small 1472 (by decide)) rfl
  apply rt_drop hact (ip94 14 (by decide)) (by rw [fn94_op_c0 14 (by decide)]; rfl)
  apply rt_dup hact (ip94 15 (by decide)) (by rw [fn94_op_c0 15 (by decide)]; rfl)
  apply rt_sha256 hact (ip94 16 (by decide)) (by rw [fn94_op_c0 16 (by decide)]; rfl)
  apply rt_push (.direct 32) _ hcfg hact (ip94 17 (by decide)) (by rw [fn94_op_c0 17 (by decide)]; rfl) (by decide) (by decide)
  apply rt_eqVerify hact (ip94 18 (by decide)) (by rw [fn94_op_c0 18 (by decide)]; rfl) whirM2V2_sha256_blob4
  apply rt_push (.direct 1) _ hcfg hact (ip94 19 (by decide)) (by rw [fn94_op_c0 19 (by decide)]; rfl) (by decide) (by decide)
  apply t1_rt_define hcfg hact (ip94 20 (by decide)) (by rw [fn94_op_c0 20 (by decide)]; rfl) (by decide) (t1_fnLookup_82_none tail hdisj82)
  apply rt_push (.direct 1) _ hcfg hact (ip94 21 (by decide)) (by rw [fn94_op_c0 21 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_blob4_install_fnSpec hact (ip94 22 (by decide)) (by rw [fn94_op_c0 22 (by decide)]; rfl)
    (by simp [fnLookup]) whirM2V2_blob4_decode ⟨hcfg, rfl, rfl, rfl, tail, hdisjB4, rfl, rfl⟩
  -- `23..48`: `leaves1A: 2800`, `out6: 248`, `READ_HEAD_SHARED`, `PARSE_T0_QLIST`, `n0B`
  apply rt_dup hact (ip94 23 (by decide)) (by rw [fn94_op_c0 23 (by decide)]; rfl)
  apply rt_size hact (ip94 24 (by decide)) (by rw [fn94_op_c0 24 (by decide)]; rfl)
  rw [show leaves1A.data.size = 2800 from hL1ASz]
  apply rt_nip hact (ip94 25 (by decide)) (by rw [fn94_op_c0 25 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip94 26 (by decide)) (by rw [fn94_op_c0 26 (by decide)]; rfl) (by decide) (by decide)
  rw [t1_enc_2800]
  apply rt_numEqVerify hcfg hact (ip94 27 (by decide)) (by rw [fn94_op_c0 27 (by decide)]; rfl) (fitsNum_small 2800 (by decide)) (fitsNum_small 2800 (by decide)) rfl
  apply rt_over hact (ip94 28 (by decide)) (by rw [fn94_op_c0 28 (by decide)]; rfl)
  apply rt_size hact (ip94 29 (by decide)) (by rw [fn94_op_c0 29 (by decide)]; rfl)
  rw [show out6.data.size = 248 from hOut6Sz]
  apply rt_nip hact (ip94 30 (by decide)) (by rw [fn94_op_c0 30 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip94 31 (by decide)) (by rw [fn94_op_c0 31 (by decide)]; rfl) (by decide) (by decide)
  rw [t1_enc_248]
  apply rt_numEqVerify hcfg hact (ip94 32 (by decide)) (by rw [fn94_op_c0 32 (by decide)]; rfl) (fitsNum_small 248 (by decide)) (fitsNum_small 248 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip94 33 (by decide)) (by rw [fn94_op_c0 33 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn37_READ_HEAD_SHARED) hact (ip94 34 (by decide)) (by rw [fn94_op_c0 34 (by decide)]; rfl) hlkB9 decode_m2v2FnBody_37
    ⟨htbl4, rfl, hcfg, rfl, rfl, rfl, inp0, [leaves1A, out6], hIn0, hIn0Sz, hIn0Max, hIn0Pref, rfl, rfl⟩
  apply rt_dup hact (ip94 35 (by decide)) (by rw [fn94_op_c0 35 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip94 36 (by decide)) (by rw [fn94_op_c0 36 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn40_PARSE_T0_QLIST) hact (ip94 37 (by decide)) (by rw [fn94_op_c0 37 (by decide)]; rfl) hlkBC decode_m2v2FnBody_40
    ⟨htbl4, rfl, hcfg, hasWhirM2V2Table_self, rfl, rfl, shared, m0, [shared, leaves1A, out6],
     by omega, hm0Lo, hm0Hi, hm0Dec, hq0Zero, rfl, rfl, rfl⟩
  apply rt_fromAlt hact (ip94 38 (by decide)) (by rw [fn94_op_c0 38 (by decide)]; rfl)
  apply rt_over hact (ip94 39 (by decide)) (by rw [fn94_op_c0 39 (by decide)]; rfl)
  apply rt_size hact (ip94 40 (by decide)) (by rw [fn94_op_c1 0 (by decide)]; rfl)
  rw [show q0Blob.data.size = 4 * m0 from hq0BlobSz]
  apply rt_nip hact (ip94 41 (by decide)) (by rw [fn94_op_c1 1 (by decide)]; rfl)
  apply rt_smallInt 2 hact (ip94 42 (by decide)) (by rw [fn94_op_c1 2 (by decide)]; rfl)
  apply rt_rshift hcfg hact (ip94 43 (by decide)) (by rw [fn94_op_c1 3 (by decide)]; rfl)
    (fitsNum_small (4 * m0) (by omega)) (fitsNum_small 2 (by decide)) (Int.natCast_nonneg _)
    (by rw [hRshiftM0]; exact fitsNum_small m0 (by omega))
  rw [hRshiftM0]
  apply rt_smallInt 11 hact (ip94 44 (by decide)) (by rw [fn94_op_c1 4 (by decide)]; rfl)
  apply rt_sub hcfg hact (ip94 45 (by decide)) (by rw [fn94_op_c1 5 (by decide)]; rfl)
    (fitsNum_small m0 (by omega)) (fitsNum_small 11 (by decide))
    (fitsNum_of_natAbs_lt (Int.ofNat m0 - Int.ofNat 11) 2 (by decide) (by simp only [Int.ofNat_eq_natCast]; omega))
  apply rt_push .op0 ByteArray.empty hcfg hact (ip94 46 (by decide)) (by rw [fn94_op_c1 6 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_0]
  apply rt_max hcfg hact (ip94 47 (by decide)) (by rw [fn94_op_c1 7 (by decide)]; rfl)
    (fitsNum_of_natAbs_lt (Int.ofNat m0 - Int.ofNat 11) 2 (by decide) (by simp only [Int.ofNat_eq_natCast]; omega)) (fitsNum_small 0 (by decide))
  rw [hMaxN0B]
  -- `48..249`: T0B check
  apply runsTo_trans hM
  -- `249..277`: `PARSE_T1_QLIST`, `n1A`, `q1A`, `CHECK_ZEROPAD leaves1A`, `BEGIN` hash loop
  apply rt_dup hact (ip94 249 (by decide)) (by rw [fn94_op_c6 9 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip94 250 (by decide)) (by rw [fn94_op_c6 10 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn35_PARSE_T1_QLIST) hact (ip94 251 (by decide)) (by rw [fn94_op_c6 11 (by decide)]; rfl) hlkB7 decode_m2v2FnBody_35
    ⟨htbl4, rfl, hcfg, hasWhirM2V2Table_self, rfl, rfl, rfl, shared, m1, [shared, leaves1A, out6],
     by omega, hm1Lo, hm1Hi, hm1Dec, hq1Zero, rfl, rfl⟩
  apply rt_drop hact (ip94 252 (by decide)) (by rw [fn94_op_c6 12 (by decide)]; rfl)
  apply rt_dup hact (ip94 253 (by decide)) (by rw [fn94_op_c6 13 (by decide)]; rfl)
  apply rt_size hact (ip94 254 (by decide)) (by rw [fn94_op_c6 14 (by decide)]; rfl)
  rw [show q1Blob.data.size = 4 * m1 from hq1BlobSz]
  apply rt_nip hact (ip94 255 (by decide)) (by rw [fn94_op_c6 15 (by decide)]; rfl)
  apply rt_smallInt 2 hact (ip94 256 (by decide)) (by rw [fn94_op_c6 16 (by decide)]; rfl)
  apply rt_rshift hcfg hact (ip94 257 (by decide)) (by rw [fn94_op_c6 17 (by decide)]; rfl)
    (fitsNum_small (4 * m1) (by omega)) (fitsNum_small 2 (by decide)) (Int.natCast_nonneg _)
    (by rw [hRshiftM1]; exact fitsNum_small m1 (by omega))
  rw [hRshiftM1]
  apply rt_smallInt 7 hact (ip94 258 (by decide)) (by rw [fn94_op_c6 18 (by decide)]; rfl)
  apply rt_min hcfg hact (ip94 259 (by decide)) (by rw [fn94_op_c6 19 (by decide)]; rfl) (fitsNum_small m1 (by omega)) (fitsNum_small 7 (by decide))
  rw [hMinN1A]
  apply rt_dup hact (ip94 260 (by decide)) (by rw [fn94_op_c6 20 (by decide)]; rfl)
  apply rt_smallInt 2 hact (ip94 261 (by decide)) (by rw [fn94_op_c6 21 (by decide)]; rfl)
  apply rt_lshift hcfg hact (ip94 262 (by decide)) (by rw [fn94_op_c6 22 (by decide)]; rfl)
    (fitsNum_small n1A (by omega)) (fitsNum_small 2 (by decide)) (by decide)
    (by rw [t0_ofNat_mul]; exact fitsNum_small (n1A * 4) (by omega))
  rw [t0_ofNat_mul, show n1A * 4 = 4 * n1A by omega]
  apply rt_rot hact (ip94 263 (by decide)) (by rw [fn94_op_c6 23 (by decide)]; rfl)
  apply rt_swap hact (ip94 264 (by decide)) (by rw [fn94_op_c6 24 (by decide)]; rfl)
  apply rt_split hcfg hact (ip94 265 (by decide)) (by rw [fn94_op_c6 25 (by decide)]; rfl)
    (fitsNum_small (4 * n1A) (by omega)) (by rw [hq1BlobSz]; omega)
  rw [hq1AEq]
  apply rt_drop hact (ip94 266 (by decide)) (by rw [fn94_op_c6 26 (by decide)]; rfl)
  apply rt_over hact (ip94 267 (by decide)) (by rw [fn94_op_c6 27 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip94 268 (by decide)) (by rw [fn94_op_c6 28 (by decide)]; rfl) (by decide) (by decide)
  rw [t1_enc_400]
  apply rt_mul hcfg hact (ip94 269 (by decide)) (by rw [fn94_op_c6 29 (by decide)]; rfl)
    (fitsNum_small n1A (by omega)) (fitsNum_small 400 (by decide))
    (by rw [t0_ofNat_mul]; exact fitsNum_small (n1A * 400) (by omega))
  rw [t0_ofNat_mul, show n1A * 400 = 400 * n1A by omega]
  apply rt_smallInt 4 hact (ip94 270 (by decide)) (by rw [fn94_op_c6 30 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip94 271 (by decide)) (by rw [fn94_op_c6 31 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
  apply rt_swap hact (ip94 272 (by decide)) (by rw [fn94_op_c6 32 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip94 273 (by decide)) (by rw [fn94_op_c6 33 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn30_CHECK_ZEROPAD_fnSpec) hact (ip94 274 (by decide)) (by rw [fn94_op_c6 34 (by decide)]; rfl) hlkB2 decode_m2v2FnBody_30
    ⟨htbl4, rfl, hcfg, rfl, rfl, rfl, leaves1A, 400 * n1A, [q1A, encodeScriptNum (Int.ofNat n1A), shared, out6],
     by omega, by omega, by rw [hL1ASz]; exact hL1AZero, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (ip94 275 (by decide)) (by rw [fn94_op_c6 35 (by decide)]; rfl) (by decide) (by decide)
  apply rt_over hact (ip94 276 (by decide)) (by rw [fn94_op_c6 36 (by decide)]; rfl)
  apply t0_rt_begin hact (ip94 277 (by decide)) (by rw [fn94_op_c6 37 (by decide)]; rfl)
  -- `278..295`: hash loop
  apply runsTo_trans hH
  -- `295..317`: drop empty, zero-pad to 224 B, verify `out6[24..248)`
  apply rt_drop hact (ip94 295 (by decide)) (by rw [fn94_op_c7 15 (by decide)]; rfl)
  apply rt_smallInt 7 hact (ip94 296 (by decide)) (by rw [fn94_op_c7 16 (by decide)]; rfl)
  apply rt_smallInt 4 hact (ip94 297 (by decide)) (by rw [fn94_op_c7 17 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip94 298 (by decide)) (by rw [fn94_op_c7 18 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
  apply rt_sub hcfg hact (ip94 299 (by decide)) (by rw [fn94_op_c7 19 (by decide)]; rfl)
    (fitsNum_small 7 (by decide)) (fitsNum_small n1A (by omega))
    (by rw [t0_ofNat_sub (by omega)]; exact fitsNum_small (7 - n1A) (by omega))
  rw [t0_ofNat_sub (by omega)]
  apply rt_smallInt 5 hact (ip94 300 (by decide)) (by rw [fn94_op_c7 20 (by decide)]; rfl)
  apply rt_lshift hcfg hact (ip94 301 (by decide)) (by rw [fn94_op_c7 21 (by decide)]; rfl)
    (fitsNum_small (7 - n1A) (by omega)) (fitsNum_small 5 (by decide)) (by decide)
    (by rw [t0_ofNat_mul]; exact fitsNum_small ((7 - n1A) * 32) (by omega))
  rw [t0_ofNat_mul]
  apply runsTo_trans hP
  apply rt_smallInt 5 hact (ip94 311 (by decide)) (by rw [fn94_op_c7 31 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip94 312 (by decide)) (by rw [fn94_op_c7 32 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip94 313 (by decide)) (by rw [fn94_op_c7 33 (by decide)]; rfl) (by decide) (by decide)
  rw [t1_enc_24]
  apply rt_split hcfg hact (ip94 314 (by decide)) (by rw [fn94_op_c7 34 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by omega)
  apply rt_nip hact (ip94 315 (by decide)) (by rw [fn94_op_c7 35 (by decide)]; rfl)
  apply rt_eqVerify hact (ip94 316 (by decide)) (by rw [fn94_op_c7 36 (by decide)]; rfl) (by rw [hOut6Sz]; exact hOut6Rest.symm)
  exact runsTo_refl _

/-! ## Section 3: IN 7 (`T1-B+MK1`, `ip = 318..504`) -/

/-- 400 B SHA-256 chunk-hashing loop for IN 7 (`422..439`). -/
private theorem fn94_t1b_hash_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn4 : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (buf : ByteArray) (n : Nat) (hnLe : n ≤ 7) (hBufSz : buf.size = 400 * n) (stkTail alt0 : List ByteArray)
    (k off : Nat) (hbound : off + k = n) (acc : ByteArray) (hAccSz : acc.size = 32 * off) :
    ∃ cost, RunsTo cost
      { ops := m2v2FnOps_94, ip := 423, codeSep := cs,
        stack := buf.extract (400 * off) (400 * n) :: acc :: stkTail,
        altStack := alt0, controlStack := .loop 422 false :: ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 440, codeSep := cs,
        stack := ByteArray.empty :: (acc ++ m2v2HashChunks 400 buf off k) :: stkTail,
        altStack := alt0, controlStack := ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  induction k generalizing off acc with
  | zero =>
    have hactL : executionIsActive (.loop 422 false :: ctrl) = true := by simp [executionIsActive, hact]
    have hactLT : executionIsActive (.cond true :: .loop 422 false :: ctrl) = true := by simp [executionIsActive, hact]
    have hinactLF : executionIsActive (.cond false :: .loop 422 false :: ctrl) = false := by simp [executionIsActive]
    have hEmp : buf.extract (400 * off) (400 * n) = ByteArray.empty := by
      rw [show off = n by omega]; exact t0_ba_extract_zero buf (400 * n)
    rw [hEmp]; unfold m2v2HashChunks; rw [t1_ba_append_empty]
    apply Exists.intro
    apply rt_dup hactL (ip94 423 (by decide)) (by rw [fn94_op_c10 23 (by decide)]; rfl)
    apply rt_size hactL (ip94 424 (by decide)) (by rw [fn94_op_c10 24 (by decide)]; rfl)
    apply rt_nip hactL (ip94 425 (by decide)) (by rw [fn94_op_c10 25 (by decide)]; rfl)
    apply t0_rt_if hactL (ip94 426 (by decide)) (by rw [fn94_op_c10 26 (by decide)]; rfl)
    rw [show toBool (encodeScriptNum (Int.ofNat ByteArray.empty.data.size)) = false from t1_toBool_zero']
    apply t0_rt_skip_inactive hinactLF fn94_skip_427_435
    apply t0_rt_else (ip94 436 (by decide)) (by rw [fn94_op_c10 36 (by decide)]; rfl)
    apply rt_smallInt 1 hactLT (ip94 437 (by decide)) (by rw [fn94_op_c10 37 (by decide)]; rfl)
    apply t0_rt_endif (ip94 438 (by decide)) (by rw [fn94_op_c10 38 (by decide)]; rfl)
    exact runsTo_until_exit _ 422 ctrl (encodeScriptNum (Int.ofNat 1)) _ rfl hact (ip94 439 (by decide))
      (by rw [fn94_op_c10 39 (by decide)]; rfl) rfl rfl t1_toBool_one'
  | succ k' ih =>
    have hactL : executionIsActive (.loop 422 false :: ctrl) = true := by simp [executionIsActive, hact]
    have hactLT : executionIsActive (.cond true :: .loop 422 false :: ctrl) = true := by simp [executionIsActive, hact]
    have hinactLF : executionIsActive (.cond false :: .loop 422 false :: ctrl) = false := by simp [executionIsActive]
    have hCurSz : (buf.extract (400 * off) (400 * n)).size = 400 * (k' + 1) := by
      rw [ba_size_extract _ (400 * off) (400 * n) (by omega)]; omega
    have hHd : (buf.extract (400 * off) (400 * n)).extract 0 400 = buf.extract (400 * off) (400 * (off + 1)) := by
      have h := ba_extract_extract buf (400 * off) (400 * n) 0 400 (by omega) (by omega)
      rw [Nat.zero_add, Nat.add_zero, show 400 * off + 400 = 400 * (off + 1) by omega] at h; exact h
    have hTl : (buf.extract (400 * off) (400 * n)).extract 400 (buf.extract (400 * off) (400 * n)).size =
        buf.extract (400 * (off + 1)) (400 * n) := by
      rw [hCurSz]
      have h := ba_extract_extract buf (400 * off) (400 * n) 400 (400 * k') (by omega) (by omega)
      rw [show 400 + 400 * k' = 400 * (k' + 1) by omega,
          show 400 * off + 400 = 400 * (off + 1) by omega,
          show 400 * (off + 1) + 400 * k' = 400 * n by omega] at h; exact h
    let h := Sha256.sha256 (buf.extract (400 * off) (400 * (off + 1)))
    have hhSz : h.size = 32 := sha256_size _
    have hAccNext : (acc ++ h).size = 32 * (off + 1) := by
      rw [t0_ba_size_append]; omega
    obtain ⟨cRest, hRest⟩ := ih (off + 1) (by omega) (acc ++ h) hAccNext
    unfold m2v2HashChunks; rw [← t1_ba_append_assoc]
    apply Exists.intro
    apply rt_dup hactL (ip94 423 (by decide)) (by rw [fn94_op_c10 23 (by decide)]; rfl)
    apply rt_size hactL (ip94 424 (by decide)) (by rw [fn94_op_c10 24 (by decide)]; rfl)
    rw [show (buf.extract (400 * off) (400 * n)).data.size = 400 * (k' + 1) from hCurSz]
    apply rt_nip hactL (ip94 425 (by decide)) (by rw [fn94_op_c10 25 (by decide)]; rfl)
    apply t0_rt_if hactL (ip94 426 (by decide)) (by rw [fn94_op_c10 26 (by decide)]; rfl)
    rw [show toBool (encodeScriptNum (Int.ofNat (400 * (k' + 1)))) = true from (toBool_encode_iff _).mpr (Int.ofNat_ne_zero.mpr (by omega))]
    apply rt_push (.direct 2) _ hcfg hactLT (ip94 427 (by decide)) (by rw [fn94_op_c10 27 (by decide)]; rfl) (by decide) (by decide)
    rw [t1_enc_400]
    apply rt_split hcfg hactLT (ip94 428 (by decide)) (by rw [fn94_op_c10 28 (by decide)]; rfl) (fitsNum_small 400 (by decide)) (by rw [hCurSz]; omega)
    rw [hHd, hTl]
    apply rt_swap hactLT (ip94 429 (by decide)) (by rw [fn94_op_c10 29 (by decide)]; rfl)
    apply rt_sha256 hactLT (ip94 430 (by decide)) (by rw [fn94_op_c10 30 (by decide)]; rfl)
    apply rt_rot hactLT (ip94 431 (by decide)) (by rw [fn94_op_c10 31 (by decide)]; rfl)
    apply rt_swap hactLT (ip94 432 (by decide)) (by rw [fn94_op_c10 32 (by decide)]; rfl)
    apply rt_cat hcfg hactLT (ip94 433 (by decide)) (by rw [fn94_op_c10 33 (by decide)]; rfl)
      (by rw [t0_ba_data_size_append]; change acc.size + h.size ≤ 10000; omega)
    apply rt_swap hactLT (ip94 434 (by decide)) (by rw [fn94_op_c10 34 (by decide)]; rfl)
    apply rt_push .op0 ByteArray.empty hcfg hactLT (ip94 435 (by decide)) (by rw [fn94_op_c10 35 (by decide)]; rfl) (by decide) (by decide)
    apply t0_rt_else (ip94 436 (by decide)) (by rw [fn94_op_c10 36 (by decide)]; rfl)
    apply t0_rt_skip_inactive hinactLF fn94_skip_437_437
    apply t0_rt_endif (ip94 438 (by decide)) (by rw [fn94_op_c10 38 (by decide)]; rfl)
    apply runsTo_trans (runsTo_until_continue _ 422 ctrl ByteArray.empty _ rfl hact (ip94 439 (by decide))
      (by rw [fn94_op_c10 39 (by decide)]; rfl) rfl rfl t1_toBool_zero')
    exact hRest

/-- IN 7 Merkle leaf interleaving loop (`462..477`): zips `q1Blob` (`4*m1`) and `allHashes` (`32*m1`)
    into `encodeMerkleLeaves (m2v2ZipMerkleLeaves q1Blob allHashes 0 m1)`. -/
private theorem fn94_t1b_zip_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn4 : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (q1Blob allHashes : ByteArray) (m1 : Nat) (hm1Le : m1 ≤ 14)
    (hqSz : q1Blob.size = 4 * m1) (hhSz : allHashes.size = 32 * m1)
    (stkTail alt0 : List ByteArray)
    (k off : Nat) (hk1 : 1 ≤ k) (hbound : off + k = m1) (acc : ByteArray) (hAccSz : acc.size = 36 * off) :
    ∃ cost, RunsTo cost
      { ops := m2v2FnOps_94, ip := 463, codeSep := cs,
        stack := allHashes.extract (32 * off) (32 * m1) :: q1Blob.extract (4 * off) (4 * m1) :: acc :: stkTail,
        altStack := alt0, controlStack := .loop 462 false :: ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := 478, codeSep := cs,
        stack := ByteArray.empty :: ByteArray.empty :: (acc ++ encodeMerkleLeaves (m2v2ZipMerkleLeaves q1Blob allHashes off k)) :: stkTail,
        altStack := alt0, controlStack := ctrl,
        fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  induction k generalizing off acc with
  | zero => omega
  | succ k' ih =>
    have hactL : executionIsActive (.loop 462 false :: ctrl) = true := by simp [executionIsActive, hact]
    have hHSz : (allHashes.extract (32 * off) (32 * m1)).size = 32 * (k' + 1) := by
      rw [ba_size_extract _ (32 * off) (32 * m1) (by omega)]; omega
    have hQSz : (q1Blob.extract (4 * off) (4 * m1)).size = 4 * (k' + 1) := by
      rw [ba_size_extract _ (4 * off) (4 * m1) (by omega)]; omega
    have hHHd : (allHashes.extract (32 * off) (32 * m1)).extract 0 32 = allHashes.extract (32 * off) (32 * (off + 1)) := by
      have h := ba_extract_extract allHashes (32 * off) (32 * m1) 0 32 (by omega) (by omega)
      rw [Nat.zero_add, Nat.add_zero, show 32 * off + 32 = 32 * (off + 1) by omega] at h; exact h
    have hHTl : (allHashes.extract (32 * off) (32 * m1)).extract 32 (allHashes.extract (32 * off) (32 * m1)).size =
        allHashes.extract (32 * (off + 1)) (32 * m1) := by
      rw [hHSz]
      have h := ba_extract_extract allHashes (32 * off) (32 * m1) 32 (32 * k') (by omega) (by omega)
      rw [show 32 + 32 * k' = 32 * (k' + 1) by omega, show 32 * off + 32 = 32 * (off + 1) by omega,
          show 32 * (off + 1) + 32 * k' = 32 * m1 by omega] at h; exact h
    have hQHd : (q1Blob.extract (4 * off) (4 * m1)).extract 0 4 = q1Blob.extract (4 * off) (4 * off + 4) := by
      have h := ba_extract_extract q1Blob (4 * off) (4 * m1) 0 4 (by omega) (by omega)
      simpa [Nat.add_zero] using h
    have hQTl : (q1Blob.extract (4 * off) (4 * m1)).extract 4 (q1Blob.extract (4 * off) (4 * m1)).size =
        q1Blob.extract (4 * (off + 1)) (4 * m1) := by
      rw [hQSz]
      have h := ba_extract_extract q1Blob (4 * off) (4 * m1) 4 (4 * k') (by omega) (by omega)
      rw [show 4 + 4 * k' = 4 * (k' + 1) by omega, show 4 * off + 4 = 4 * (off + 1) by omega,
          show 4 * (off + 1) + 4 * k' = 4 * m1 by omega] at h; exact h
    let q4 := q1Blob.extract (4 * off) (4 * off + 4)
    let h32 := allHashes.extract (32 * off) (32 * (off + 1))
    have hq4Sz : q4.size = 4 := by dsimp only [q4]; rw [ba_size_extract _ (4 * off) (4 * off + 4) (by omega)]; omega
    have hh32Sz : h32.size = 32 := by dsimp only [h32]; rw [ba_size_extract _ (32 * off) (32 * (off + 1)) (by omega)]; omega
    have hHTlSz : (allHashes.extract (32 * (off + 1)) (32 * m1)).size = 32 * k' := by
      rw [ba_size_extract _ (32 * (off + 1)) (32 * m1) (by omega)]; omega
    have hEncU32 : ByteArray.mk (encodeNatFixed 4 (readU32LE q1Blob (4 * off))).toArray = q4 := by
      exact t0_encodeNatFixed_decodeNatLE_ba 4 q4 hq4Sz
    have hStep : ∃ c1, RunsTo c1
        { ops := m2v2FnOps_94, ip := 463, codeSep := cs,
          stack := allHashes.extract (32 * off) (32 * m1) :: q1Blob.extract (4 * off) (4 * m1) :: acc :: stkTail,
          altStack := alt0, controlStack := .loop 462 false :: ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_94, ip := 477, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (32 * k') == 0) = true then 1 else 0) ::
                   allHashes.extract (32 * (off + 1)) (32 * m1) :: q1Blob.extract (4 * (off + 1)) (4 * m1) ::
                   ((acc ++ q4) ++ h32) :: stkTail,
          altStack := alt0, controlStack := .loop 462 false :: ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply Exists.intro
      apply rt_push (.direct 1) _ hcfg hactL (ip94 463 (by decide)) (by rw [fn94_op_c11 23 (by decide)]; rfl) (by decide) (by decide)
      rw [t0_enc_32]
      apply rt_split hcfg hactL (ip94 464 (by decide)) (by rw [fn94_op_c11 24 (by decide)]; rfl) (fitsNum_small 32 (by decide)) (by rw [hHSz]; omega)
      rw [hHHd, hHTl]
      apply rt_toAlt hactL (ip94 465 (by decide)) (by rw [fn94_op_c11 25 (by decide)]; rfl)
      apply rt_swap hactL (ip94 466 (by decide)) (by rw [fn94_op_c11 26 (by decide)]; rfl)
      apply rt_smallInt 4 hactL (ip94 467 (by decide)) (by rw [fn94_op_c11 27 (by decide)]; rfl)
      apply rt_split hcfg hactL (ip94 468 (by decide)) (by rw [fn94_op_c11 28 (by decide)]; rfl) (fitsNum_small 4 (by decide)) (by rw [hQSz]; omega)
      rw [hQHd, hQTl]
      apply rt_toAlt hactL (ip94 469 (by decide)) (by rw [fn94_op_c11 29 (by decide)]; rfl)
      apply rt_swap hactL (ip94 470 (by decide)) (by rw [fn94_op_c11 30 (by decide)]; rfl)
      apply rt_cat hcfg hactL (ip94 471 (by decide)) (by rw [fn94_op_c11 31 (by decide)]; rfl)
        (by rw [t0_ba_data_size_append]; change q4.size + h32.size ≤ 10000; omega)
      apply rt_cat hcfg hactL (ip94 472 (by decide)) (by rw [fn94_op_c11 32 (by decide)]; rfl)
        (by rw [t0_ba_data_size_append, t0_ba_size_append]; change acc.size + (q4.size + h32.size) ≤ 10000; omega)
      rw [← t1_ba_append_assoc]
      apply rt_fromAlt hactL (ip94 473 (by decide)) (by rw [fn94_op_c11 33 (by decide)]; rfl)
      apply rt_fromAlt hactL (ip94 474 (by decide)) (by rw [fn94_op_c11 34 (by decide)]; rfl)
      apply rt_size hactL (ip94 475 (by decide)) (by rw [fn94_op_c11 35 (by decide)]; rfl)
      rw [show (allHashes.extract (32 * (off + 1)) (32 * m1)).data.size = 32 * k' from hHTlSz]
      apply rt_not hcfg hactL (ip94 476 (by decide)) (by rw [fn94_op_c11 36 (by decide)]; rfl) (fitsNum_small _ (by omega))
      exact runsTo_refl _
    obtain ⟨c1, hS1⟩ := hStep
    cases k' with
    | zero =>
      have hHEmp : allHashes.extract (32 * (off + 1)) (32 * m1) = ByteArray.empty := by
        rw [show off + 1 = m1 by omega]; exact t0_ba_extract_zero allHashes (32 * m1)
      have hQEmp : q1Blob.extract (4 * (off + 1)) (4 * m1) = ByteArray.empty := by
        rw [show off + 1 = m1 by omega]; exact t0_ba_extract_zero q1Blob (4 * m1)
      have hEnc1 : encodeMerkleLeaves (m2v2ZipMerkleLeaves q1Blob allHashes off 1) = q4 ++ h32 := by
        unfold m2v2ZipMerkleLeaves encodeMerkleLeaves
        rw [hEncU32]; change (q4 ++ h32) ++ ByteArray.empty = q4 ++ h32; exact t1_ba_append_empty _
      rw [hHEmp, hQEmp, show (Int.ofNat (32 * 0) == 0) = true by decide] at hS1
      rw [hEnc1, ← t1_ba_append_assoc]
      apply Exists.intro
      apply runsTo_trans hS1
      exact runsTo_until_exit _ 462 ctrl (encodeScriptNum 1) _ rfl hact (ip94 477 (by decide))
        (by rw [fn94_op_c11 37 (by decide)]; rfl) rfl rfl t1_toBool_one'
    | succ k'' =>
      have hNz : (Int.ofNat (32 * (k'' + 1)) == 0) = false := t1_ofNat_beq0 _ (by omega)
      rw [hNz] at hS1
      have hAccNext : ((acc ++ q4) ++ h32).size = 36 * (off + 1) := by
        rw [t0_ba_size_append, t0_ba_size_append]; omega
      obtain ⟨cRest, hRest⟩ := ih (off + 1) (by omega) (by omega) ((acc ++ q4) ++ h32) hAccNext
      have hEncStep : acc ++ encodeMerkleLeaves (m2v2ZipMerkleLeaves q1Blob allHashes off (k'' + 1 + 1)) =
          ((acc ++ q4) ++ h32) ++ encodeMerkleLeaves (m2v2ZipMerkleLeaves q1Blob allHashes (off + 1) (k'' + 1)) := by
        change acc ++ ((ByteArray.mk (encodeNatFixed 4 (readU32LE q1Blob (4 * off))).toArray ++ h32) ++
          encodeMerkleLeaves (m2v2ZipMerkleLeaves q1Blob allHashes (off + 1) (k'' + 1))) = _
        rw [hEncU32, ← t1_ba_append_assoc, ← t1_ba_append_assoc]
      rw [hEncStep]
      apply Exists.intro
      apply runsTo_trans hS1
      apply runsTo_trans (runsTo_until_continue _ 462 ctrl (encodeScriptNum 0) _ rfl hact (ip94 477 (by decide))
        (by rw [fn94_op_c11 37 (by decide)]; rfl) rfl rfl t1_toBool_zero')
      exact hRest

/-- **Certified IN 7 Branch (`T1-B+MK1`, `ip = 318..504`):**
    Loads & installs `blob4` from IN 6 (`3053..6400`), reassembles the 2-shard Tree-1 Merkle
    siblings, merges IN 6 `hashes1A` + IN 7 `hashes1B`, runs height-23 `MERKLE_PRUNED_N` (`fn84`)
    against `shared[32..64)`, and leaves `[leaves1BAct, q1B, n1B, shared]` at `ip = 504` (`OP_ENDIF`). -/
theorem fn94_branch_T1B (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (tail : List (ByteArray × ByteArray))
    (hdisj82 : fnLookup tail (ByteArray.mk #[0x82]) = none)
    (hdisjB4 : ∀ id ∈ whirM2V2_blob4_defPairs.map Prod.fst, fnLookup tail id = none)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (mk1Shard0 s1Count2 leaves1B : ByteArray)
    (hVal : WhirM2V2RoleT1BValid tx mk1Shard0 s1Count2 leaves1B) :
    let fn4 := whirM2V2_blob4_fnTable ++ (ByteArray.mk #[0x82], whirM2V2_blob4) :: whirM2V2_fnTable ++ tail
    ∃ (shared q1B leaves1BAct : ByteArray) (n1B : Nat) (cost : Nat),
      WhirM2V2RoleT1EpilogueValid tx shared q1B leaves1BAct n1B ∧
      RunsTo cost
        { ops := m2v2FnOps_94, ip := 318, codeSep := cs,
          stack := [mk1Shard0, s1Count2, leaves1B],
          altStack := [], controlStack := ctrl,
          fnTable := whirM2V2_fnTable ++ tail, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_94, ip := 504, codeSep := cs,
          stack := [leaves1BAct, q1B, encodeScriptNum (Int.ofNat n1B), shared],
          altStack := [], controlStack := ctrl,
          fnTable := fn4, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  rcases hVal with ⟨hL1BSz, hS1CntSz, hMk0Sz, inp0, inp6, m1, hIn0, hIn0Sz, hIn0Max, hIn0Pref,
      hIn6, hIn6Sz, hIn6Max, hIn6OutPref, hIn6B4Pref, hIn6B4Eq, hIn6Sh1Pref,
      hRem1Le, hMk0Zero, hMk1Zero, hm1Lo, hm1Hi, hm1Dec, hq1Zero, hL1BZero,
      hq1Lt, hMerkle, hEpi⟩
  let fn4 := whirM2V2_blob4_fnTable ++ (ByteArray.mk #[0x82], whirM2V2_blob4) :: whirM2V2_fnTable ++ tail
  have htbl4 : HasWhirM2V2Blob4Table fn4 := ⟨tail, rfl⟩
  let shared := inp0.unlockingBytecode.extract 8122 9273
  have hShSz : shared.size = 1151 := by rw [ba_size_extract _ 8122 9273 (by omega)]; omega
  let s1Cnt := decodeNatLE s1Count2.data.toList
  have hS1CntLt : s1Cnt < 65536 := by
    have h := decodeNatLE_lt_256_pow s1Count2.data.toList
    have hl : s1Count2.data.toList.length = 2 := by rw [Array.length_toList]; exact hS1CntSz
    rw [hl] at h; simpa using h
  let tot1 := s1Cnt * 32
  let t0 := min tot1 7104
  let rem1 := tot1 - t0
  let mk1Shard1 := inp6.unlockingBytecode.extract 6403 7875
  let sh0Act := mk1Shard0.extract 0 t0
  let sh1Act := mk1Shard1.extract 0 rem1
  let q1Blob := shared.extract 1081 (1081 + 4 * m1)
  let n1A := min m1 7
  let n1B := m1 - 7
  let leaves1BAct := leaves1B.extract 0 (400 * n1B)
  let out6Rest := inp6.unlockingBytecode.extract 26 250
  let hashes1A := out6Rest.extract 0 (32 * n1A)
  let hashes1B := m2v2HashChunks 400 leaves1BAct 0 n1B
  let allHashes := hashes1A ++ hashes1B
  let leavesZipped := m2v2ZipMerkleLeaves q1Blob allHashes 0 m1
  let q1B := q1Blob.extract (4 * (m1 - n1B)) (4 * m1)
  have hlkB9 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_37
  have hlk34 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_85
  have hlkB7 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_35
  have hlkB2 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_30
  have hlk97 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_3
  have hlk95 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_1
  have hlk31 := fnTableExtends_blob4 htbl4 _ _ m2v2FnLookup_84
  -- IN 6 byte-slice arithmetic (explicit sums avoid unary-Nat kernel blowup!)
  have hIn6T1 : (inp6.unlockingBytecode.extract 3053 inp6.unlockingBytecode.size).size = inp6.unlockingBytecode.size - 3053 := by
    rw [ba_size_extract _ 3053 _ (by omega)]; omega
  have hIn6B4Pref' : (inp6.unlockingBytecode.extract 3053 inp6.unlockingBytecode.size).extract 0 3 = ByteArray.mk #[0x4d, 0x10, 0x0d] := by
    have h := ba_extract_extract inp6.unlockingBytecode 3053 inp6.unlockingBytecode.size 0 3 (by omega) (by omega)
    rw [Nat.zero_add, Nat.add_zero, show 3053 + 3 = 3056 by omega] at h; rw [h]; exact hIn6B4Pref
  have hIn6B4Tail : (inp6.unlockingBytecode.extract 3053 inp6.unlockingBytecode.size).extract 3 (inp6.unlockingBytecode.extract 3053 inp6.unlockingBytecode.size).size =
      inp6.unlockingBytecode.extract 3056 inp6.unlockingBytecode.size := by
    rw [hIn6T1]
    have h := ba_extract_extract inp6.unlockingBytecode 3053 inp6.unlockingBytecode.size 3 (inp6.unlockingBytecode.size - 3056) (by omega) (by omega)
    rw [show 3 + (inp6.unlockingBytecode.size - 3056) = inp6.unlockingBytecode.size - 3053 by omega,
        show 3053 + 3 = 3056 by omega, show 3056 + (inp6.unlockingBytecode.size - 3056) = inp6.unlockingBytecode.size by omega] at h; exact h
  have hIn6B4TailSz : (inp6.unlockingBytecode.extract 3056 inp6.unlockingBytecode.size).size = inp6.unlockingBytecode.size - 3056 := by
    rw [ba_size_extract _ 3056 _ (by omega)]; omega
  have hIn6B4Pay : (inp6.unlockingBytecode.extract 3056 inp6.unlockingBytecode.size).extract 0 3344 = whirM2V2_blob4 := by
    have h := ba_extract_extract inp6.unlockingBytecode 3056 inp6.unlockingBytecode.size 0 3344 (by omega) (by omega)
    rw [Nat.zero_add, Nat.add_zero, show 3056 + 3344 = 6400 by omega] at h; rw [h]; exact hIn6B4Eq
  have hIn6T2 : (inp6.unlockingBytecode.extract 6400 inp6.unlockingBytecode.size).size = inp6.unlockingBytecode.size - 6400 := by
    rw [ba_size_extract _ 6400 _ (by omega)]; omega
  have hIn6Sh1Pref' : (inp6.unlockingBytecode.extract 6400 inp6.unlockingBytecode.size).extract 0 3 = ByteArray.mk #[0x4d, 0xc0, 0x05] := by
    have h := ba_extract_extract inp6.unlockingBytecode 6400 inp6.unlockingBytecode.size 0 3 (by omega) (by omega)
    rw [Nat.zero_add, Nat.add_zero, show 6400 + 3 = 6403 by omega] at h; rw [h]; exact hIn6Sh1Pref
  have hIn6Sh1Tail : (inp6.unlockingBytecode.extract 6400 inp6.unlockingBytecode.size).extract 3 (inp6.unlockingBytecode.extract 6400 inp6.unlockingBytecode.size).size =
      inp6.unlockingBytecode.extract 6403 inp6.unlockingBytecode.size := by
    rw [hIn6T2]
    have h := ba_extract_extract inp6.unlockingBytecode 6400 inp6.unlockingBytecode.size 3 (inp6.unlockingBytecode.size - 6403) (by omega) (by omega)
    rw [show 3 + (inp6.unlockingBytecode.size - 6403) = inp6.unlockingBytecode.size - 6400 by omega,
        show 6400 + 3 = 6403 by omega, show 6403 + (inp6.unlockingBytecode.size - 6403) = inp6.unlockingBytecode.size by omega] at h; exact h
  have hIn6Sh1TailSz : (inp6.unlockingBytecode.extract 6403 inp6.unlockingBytecode.size).size = inp6.unlockingBytecode.size - 6403 := by
    rw [ba_size_extract _ 6403 _ (by omega)]; omega
  have hIn6Sh1Pay : (inp6.unlockingBytecode.extract 6403 inp6.unlockingBytecode.size).extract 0 1472 = mk1Shard1 := by
    have h := ba_extract_extract inp6.unlockingBytecode 6403 inp6.unlockingBytecode.size 0 1472 (by omega) (by omega)
    rw [Nat.zero_add, Nat.add_zero, show 6403 + 1472 = 7875 by omega] at h; exact h
  have hMk1Sz : mk1Shard1.size = 1472 := by rw [ba_size_extract _ 6403 7875 (by omega)]; omega
  have hS1CatSz : (s1Count2 ++ ByteArray.mk #[0x00]).data.size = 3 := by
    rw [t0_ba_data_size_append]; change s1Count2.size + 1 = 3; omega
  have hS1Dec : decodeScriptNum (s1Count2 ++ ByteArray.mk #[0x00]) = Int.ofNat s1Cnt := by
    simpa [s1Cnt, zeroByte] using decodeScriptNum_append_zero s1Count2
  have hTotFit : FitsNum (Int.ofNat tot1) := fitsNum_of_natAbs_lt (Int.ofNat tot1) 4 (by decide) (by change s1Cnt * 32 < 256 ^ 4; omega)
  have hMinT0 : (if Int.ofNat tot1 < Int.ofNat 7104 then Int.ofNat tot1 else Int.ofNat 7104) = Int.ofNat t0 := by
    by_cases h : tot1 < 7104
    · rw [ite_eq_left (by simp only [Int.ofNat_eq_natCast]; omega)]; exact congrArg Int.ofNat (by omega)
    · rw [ite_eq_right (by simp only [Int.ofNat_eq_natCast]; omega)]; exact congrArg Int.ofNat (by omega)
  have hSubRem1 : Int.ofNat tot1 - Int.ofNat t0 = Int.ofNat rem1 := t0_ofNat_sub (by omega)
  have hq1BlobSz : q1Blob.size = 4 * m1 := by rw [ba_size_extract _ 1081 (1081 + 4 * m1) (by omega)]; omega
  have hRshiftM1 : Int.fdiv (Int.ofNat (4 * m1)) (Int.ofNat 4) = Int.ofNat m1 := by
    rw [t0_ofNat_fdiv]; exact congrArg Int.ofNat (by omega)
  have hMaxN1B : (if Int.ofNat m1 - Int.ofNat 7 > Int.ofNat 0 then Int.ofNat m1 - Int.ofNat 7 else Int.ofNat 0) = Int.ofNat n1B := by
    by_cases h : m1 > 7
    · rw [ite_eq_left (by simp only [Int.ofNat_eq_natCast]; omega), t0_ofNat_sub (by omega)]
    · rw [ite_eq_right (by simp only [Int.ofNat_eq_natCast]; omega)]; exact congrArg Int.ofNat (by omega)
  have hMinN1A : (if Int.ofNat m1 < Int.ofNat 7 then Int.ofNat m1 else Int.ofNat 7) = Int.ofNat n1A := by
    by_cases h : m1 < 7
    · rw [ite_eq_left (by simp only [Int.ofNat_eq_natCast]; omega)]; exact congrArg Int.ofNat (by omega)
    · rw [ite_eq_right (by simp only [Int.ofNat_eq_natCast]; omega)]; exact congrArg Int.ofNat (by omega)
  have hL1BActSz : leaves1BAct.size = 400 * n1B := by rw [ba_size_extract _ 0 (400 * n1B) (by omega)]; omega
  have hOut6RestSz : out6Rest.size = 224 := by rw [ba_size_extract _ 26 250 (by omega)]; omega
  have hH1ASz : hashes1A.size = 32 * n1A := by rw [ba_size_extract _ 0 (32 * n1A) (by omega), hOut6RestSz]; omega
  have hH1BSz : hashes1B.size = 32 * n1B := by
    have hgen : ∀ k off, (m2v2HashChunks 400 leaves1BAct off k).size = 32 * k := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k' ih =>
        intro off; unfold m2v2HashChunks
        rw [t0_ba_size_append, sha256_size, ih]; omega
    exact hgen n1B 0
  have hAllHSz : allHashes.size = 32 * m1 := by
    change (hashes1A ++ hashes1B).data.size = 32 * m1
    rw [t0_ba_data_size_append]; change hashes1A.size + hashes1B.size = 32 * m1; omega
  obtain ⟨cH, hH⟩ := fn94_t1b_hash_loop tx idx cfg hcfg fn4 cs ctrl hact
    leaves1BAct n1B (by omega) hL1BActSz
    [leaves1BAct, encodeScriptNum (Int.ofNat n1B), q1Blob, shared] [sh0Act, sh1Act]
    n1B 0 (by omega) ByteArray.empty rfl
  rw [show leaves1BAct.extract (400 * 0) (400 * n1B) = leaves1BAct by rw [Nat.mul_zero, ← hL1BActSz]; exact t0_ba_extract_full leaves1BAct,
      t1_ba_empty_append] at hH
  obtain ⟨cZ, hZ⟩ := fn94_t1b_zip_loop tx idx cfg hcfg fn4 cs ctrl hact
    q1Blob allHashes m1 hm1Hi hq1BlobSz hAllHSz
    [leaves1BAct, encodeScriptNum (Int.ofNat n1B), q1Blob, shared] [sh0Act, sh1Act]
    m1 0 hm1Lo (by omega) ByteArray.empty rfl
  rw [show allHashes.extract (32 * 0) (32 * m1) = allHashes by rw [Nat.mul_zero, ← hAllHSz]; exact t0_ba_extract_full allHashes,
      show q1Blob.extract (4 * 0) (4 * m1) = q1Blob by rw [Nat.mul_zero, ← hq1BlobSz]; exact t0_ba_extract_full q1Blob,
      t1_ba_empty_append] at hZ
  have hLeavesNe : leavesZipped ≠ [] := by
    dsimp only [leavesZipped]; cases m1 with | zero => omega | succ _ => simp [m2v2ZipMerkleLeaves]
  have hLeavesProps : ∀ p ∈ leavesZipped, p.1 < 2 ^ 23 ∧ p.2.size = 32 := by
    have hgen : ∀ k off, off + k ≤ m1 → ∀ p ∈ m2v2ZipMerkleLeaves q1Blob allHashes off k, p.1 < 2 ^ 23 ∧ p.2.size = 32 := by
      intro k; induction k with
      | zero => intro _ _ _ hp; simp [m2v2ZipMerkleLeaves] at hp
      | succ k' ih =>
        intro off hok p hp
        simp only [m2v2ZipMerkleLeaves, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact ⟨by have := hq1Lt off (by omega); exact this, by rw [ba_size_extract _ (32 * off) (32 * (off + 1)) (by omega), hAllHSz]; omega⟩
        · exact ih (off + 1) (by omega) p hp'
    exact hgen m1 0 (by omega)
  have hSh0ActSz : sh0Act.size = t0 := by rw [ba_size_extract _ 0 t0 (by omega)]; omega
  have hSh1ActSz : sh1Act.size = rem1 := by rw [ba_size_extract _ 0 rem1 (by omega)]; omega
  have hBufsOk : ∀ b ∈ [sh1Act, sh0Act], b.size ≤ 10000 ∧ b.size % 32 = 0 := by
    intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨by omega, by rw [hSh1ActSz]; omega⟩
    · exact ⟨by omega, by rw [hSh0ActSz]; omega⟩
  have hRevBufs : ([sh1Act, sh0Act] : List ByteArray).reverse = [sh0Act, sh1Act] := rfl
  have hSubQ1B : Int.ofNat (4 * m1) - Int.ofNat (n1B * 4) = Int.ofNat (4 * (m1 - n1B)) := by
    rw [t0_ofNat_sub (by omega)]; exact congrArg Int.ofNat (by omega)
  -- Assemble `318..504`
  refine ⟨shared, q1B, leaves1BAct, n1B, ?_⟩
  apply Exists.intro
  refine ⟨hEpi, ?_⟩
  -- `318..349`: witness checks + cross-input `blob4` load from IN 6 + install
  apply rt_depth hact (ip94 318 (by decide)) (by rw [fn94_op_c7 38 (by decide)]; rfl)
  apply rt_smallInt 3 hact (ip94 319 (by decide)) (by rw [fn94_op_c7 39 (by decide)]; rfl)
  apply rt_numEqVerify hcfg hact (ip94 320 (by decide)) (by rw [fn94_op_c8 0 (by decide)]; rfl) (fitsNum_small 3 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 2 hact (ip94 321 (by decide)) (by rw [fn94_op_c8 1 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip94 322 (by decide)) (by rw [fn94_op_c8 2 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
  apply rt_size hact (ip94 323 (by decide)) (by rw [fn94_op_c8 3 (by decide)]; rfl)
  rw [show leaves1B.data.size = 2800 from hL1BSz]
  apply rt_nip hact (ip94 324 (by decide)) (by rw [fn94_op_c8 4 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip94 325 (by decide)) (by rw [fn94_op_c8 5 (by decide)]; rfl) (by decide) (by decide)
  rw [t1_enc_2800]
  apply rt_numEqVerify hcfg hact (ip94 326 (by decide)) (by rw [fn94_op_c8 6 (by decide)]; rfl) (fitsNum_small 2800 (by decide)) (fitsNum_small 2800 (by decide)) rfl
  apply rt_smallInt 1 hact (ip94 327 (by decide)) (by rw [fn94_op_c8 7 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip94 328 (by decide)) (by rw [fn94_op_c8 8 (by decide)]; rfl) (fitsNum_small 1 (by decide)) rfl
  apply rt_size hact (ip94 329 (by decide)) (by rw [fn94_op_c8 9 (by decide)]; rfl)
  rw [show s1Count2.data.size = 2 from hS1CntSz]
  apply rt_nip hact (ip94 330 (by decide)) (by rw [fn94_op_c8 10 (by decide)]; rfl)
  apply rt_smallInt 2 hact (ip94 331 (by decide)) (by rw [fn94_op_c8 11 (by decide)]; rfl)
  apply rt_numEqVerify hcfg hact (ip94 332 (by decide)) (by rw [fn94_op_c8 12 (by decide)]; rfl) (fitsNum_small 2 (by decide)) (fitsNum_small 2 (by decide)) rfl
  apply rt_smallInt 6 hact (ip94 333 (by decide)) (by rw [fn94_op_c8 13 (by decide)]; rfl)
  apply rt_inputBytecode hcfg hact (ip94 334 (by decide)) (by rw [fn94_op_c8 14 (by decide)]; rfl) (fitsNum_small 6 (by decide)) hIn6 hIn6Max
  apply rt_push (.direct 2) _ hcfg hact (ip94 335 (by decide)) (by rw [fn94_op_c8 15 (by decide)]; rfl) (by decide) (by decide)
  rw [t1_enc_3053]
  apply rt_split hcfg hact (ip94 336 (by decide)) (by rw [fn94_op_c8 16 (by decide)]; rfl) (fitsNum_small 3053 (by decide)) (by omega)
  apply rt_nip hact (ip94 337 (by decide)) (by rw [fn94_op_c8 17 (by decide)]; rfl)
  apply rt_smallInt 3 hact (ip94 338 (by decide)) (by rw [fn94_op_c8 18 (by decide)]; rfl)
  apply rt_split hcfg hact (ip94 339 (by decide)) (by rw [fn94_op_c8 19 (by decide)]; rfl) (fitsNum_small 3 (by decide)) (by rw [hIn6T1]; omega)
  rw [hIn6B4Pref', hIn6B4Tail]
  apply rt_swap hact (ip94 340 (by decide)) (by rw [fn94_op_c8 20 (by decide)]; rfl)
  apply rt_push (.direct 3) _ hcfg hact (ip94 341 (by decide)) (by rw [fn94_op_c8 21 (by decide)]; rfl) (by decide) (by decide)
  apply rt_eqVerify hact (ip94 342 (by decide)) (by rw [fn94_op_c8 22 (by decide)]; rfl) rfl
  apply rt_push (.direct 2) _ hcfg hact (ip94 343 (by decide)) (by rw [fn94_op_c8 23 (by decide)]; rfl) (by decide) (by decide)
  rw [t1_enc_3344]
  apply rt_split hcfg hact (ip94 344 (by decide)) (by rw [fn94_op_c8 24 (by decide)]; rfl) (fitsNum_small 3344 (by decide)) (by rw [hIn6B4TailSz]; omega)
  rw [hIn6B4Pay]
  apply rt_drop hact (ip94 345 (by decide)) (by rw [fn94_op_c8 25 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip94 346 (by decide)) (by rw [fn94_op_c8 26 (by decide)]; rfl) (by decide) (by decide)
  apply t1_rt_define hcfg hact (ip94 347 (by decide)) (by rw [fn94_op_c8 27 (by decide)]; rfl) (by decide) (t1_fnLookup_82_none tail hdisj82)
  apply rt_push (.direct 1) _ hcfg hact (ip94 348 (by decide)) (by rw [fn94_op_c8 28 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_blob4_install_fnSpec hact (ip94 349 (by decide)) (by rw [fn94_op_c8 29 (by decide)]; rfl)
    (by simp [fnLookup]) whirM2V2_blob4_decode ⟨hcfg, rfl, rfl, rfl, tail, hdisjB4, rfl, rfl⟩
  -- `350..398`: `READ_HEAD_SHARED` + 2-shard Tree-1 sibling `SPLIT_CHECK_ZEROPAD`
  apply rt_push (.direct 1) _ hcfg hact (ip94 350 (by decide)) (by rw [fn94_op_c8 30 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn37_READ_HEAD_SHARED) hact (ip94 351 (by decide)) (by rw [fn94_op_c8 31 (by decide)]; rfl) hlkB9 decode_m2v2FnBody_37
    ⟨htbl4, rfl, hcfg, rfl, rfl, rfl, inp0, [mk1Shard0, s1Count2, leaves1B], hIn0, hIn0Sz, hIn0Max, hIn0Pref, rfl, rfl⟩
  apply rt_smallInt 2 hact (ip94 352 (by decide)) (by rw [fn94_op_c8 32 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip94 353 (by decide)) (by rw [fn94_op_c8 33 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip94 354 (by decide)) (by rw [fn94_op_c8 34 (by decide)]; rfl) (by decide) (by decide)
  apply rt_cat hcfg hact (ip94 355 (by decide)) (by rw [fn94_op_c8 35 (by decide)]; rfl) (by rw [hS1CatSz]; decide)
  apply rt_bin2num hcfg hact (ip94 356 (by decide)) (by rw [fn94_op_c8 36 (by decide)]; rfl)
    (by rw [hS1CatSz]; decide) (by rw [hS1Dec]; exact fitsNum_of_natAbs_lt _ 4 (by decide) (by change s1Cnt < 256 ^ 4; omega))
  rw [hS1Dec]
  apply rt_smallInt 5 hact (ip94 357 (by decide)) (by rw [fn94_op_c8 37 (by decide)]; rfl)
  apply rt_lshift hcfg hact (ip94 358 (by decide)) (by rw [fn94_op_c8 38 (by decide)]; rfl)
    (fitsNum_of_natAbs_lt _ 4 (by decide) (by change s1Cnt < 256 ^ 4; omega)) (fitsNum_small 5 (by decide)) (by decide)
    (by rw [t0_ofNat_mul]; exact hTotFit)
  rw [t0_ofNat_mul]
  apply rt_dup hact (ip94 359 (by decide)) (by rw [fn94_op_c8 39 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip94 360 (by decide)) (by rw [fn94_op_c9 0 (by decide)]; rfl) (by decide) (by decide)
  rw [t1_enc_7104]
  apply rt_min hcfg hact (ip94 361 (by decide)) (by rw [fn94_op_c9 1 (by decide)]; rfl) hTotFit (fitsNum_small 7104 (by decide))
  rw [hMinT0]
  apply rt_dup hact (ip94 362 (by decide)) (by rw [fn94_op_c9 2 (by decide)]; rfl)
  apply rt_toAlt hact (ip94 363 (by decide)) (by rw [fn94_op_c9 3 (by decide)]; rfl)
  apply rt_sub hcfg hact (ip94 364 (by decide)) (by rw [fn94_op_c9 4 (by decide)]; rfl)
    hTotFit (fitsNum_small t0 (by omega)) (by rw [hSubRem1]; exact fitsNum_small rem1 (by omega))
  rw [hSubRem1]
  apply rt_toAlt hact (ip94 365 (by decide)) (by rw [fn94_op_c9 5 (by decide)]; rfl)
  apply rt_swap hact (ip94 366 (by decide)) (by rw [fn94_op_c9 6 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip94 367 (by decide)) (by rw [fn94_op_c9 7 (by decide)]; rfl) (by decide) (by decide)
  rw [t1_enc_7104]
  apply rt_fromAlt hact (ip94 368 (by decide)) (by rw [fn94_op_c9 8 (by decide)]; rfl)
  apply rt_fromAlt hact (ip94 369 (by decide)) (by rw [fn94_op_c9 9 (by decide)]; rfl)
  apply rt_swap hact (ip94 370 (by decide)) (by rw [fn94_op_c9 10 (by decide)]; rfl)
  apply rt_toAlt hact (ip94 371 (by decide)) (by rw [fn94_op_c9 11 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip94 372 (by decide)) (by rw [fn94_op_c9 12 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn85_SPLIT_CHECK_ZEROPAD_fnSpec) hact (ip94 373 (by decide)) (by rw [fn94_op_c9 13 (by decide)]; rfl) hlk34 decode_m2v2FnBody_85
    ⟨htbl4, rfl, hcfg, hasWhirM2V2Table_self, rfl, rfl, rfl, mk1Shard0, t0, 7104, [shared, leaves1B],
     hMk0Sz, by decide, by omega, hMk0Zero, rfl, rfl⟩
  apply rt_toAlt hact (ip94 374 (by decide)) (by rw [fn94_op_c9 14 (by decide)]; rfl)
  apply rt_smallInt 6 hact (ip94 375 (by decide)) (by rw [fn94_op_c9 15 (by decide)]; rfl)
  apply rt_inputBytecode hcfg hact (ip94 376 (by decide)) (by rw [fn94_op_c9 16 (by decide)]; rfl) (fitsNum_small 6 (by decide)) hIn6 hIn6Max
  apply rt_push (.direct 2) _ hcfg hact (ip94 377 (by decide)) (by rw [fn94_op_c9 17 (by decide)]; rfl) (by decide) (by decide)
  rw [t1_enc_6400]
  apply rt_split hcfg hact (ip94 378 (by decide)) (by rw [fn94_op_c9 18 (by decide)]; rfl) (fitsNum_small 6400 (by decide)) (by omega)
  apply rt_nip hact (ip94 379 (by decide)) (by rw [fn94_op_c9 19 (by decide)]; rfl)
  apply rt_smallInt 3 hact (ip94 380 (by decide)) (by rw [fn94_op_c9 20 (by decide)]; rfl)
  apply rt_split hcfg hact (ip94 381 (by decide)) (by rw [fn94_op_c9 21 (by decide)]; rfl) (fitsNum_small 3 (by decide)) (by rw [hIn6T2]; omega)
  rw [hIn6Sh1Pref', hIn6Sh1Tail]
  apply rt_swap hact (ip94 382 (by decide)) (by rw [fn94_op_c9 22 (by decide)]; rfl)
  apply rt_push (.direct 3) _ hcfg hact (ip94 383 (by decide)) (by rw [fn94_op_c9 23 (by decide)]; rfl) (by decide) (by decide)
  apply rt_eqVerify hact (ip94 384 (by decide)) (by rw [fn94_op_c9 24 (by decide)]; rfl) rfl
  apply rt_push (.direct 2) _ hcfg hact (ip94 385 (by decide)) (by rw [fn94_op_c9 25 (by decide)]; rfl) (by decide) (by decide)
  rw [t1_enc_1472]
  apply rt_split hcfg hact (ip94 386 (by decide)) (by rw [fn94_op_c9 26 (by decide)]; rfl) (fitsNum_small 1472 (by decide)) (by rw [hIn6Sh1TailSz]; omega)
  rw [hIn6Sh1Pay]
  apply rt_drop hact (ip94 387 (by decide)) (by rw [fn94_op_c9 27 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip94 388 (by decide)) (by rw [fn94_op_c9 28 (by decide)]; rfl) (by decide) (by decide)
  rw [t1_enc_1472]
  apply rt_fromAlt hact (ip94 389 (by decide)) (by rw [fn94_op_c9 29 (by decide)]; rfl)
  apply rt_fromAlt hact (ip94 390 (by decide)) (by rw [fn94_op_c9 30 (by decide)]; rfl)
  apply rt_swap hact (ip94 391 (by decide)) (by rw [fn94_op_c9 31 (by decide)]; rfl)
  apply rt_toAlt hact (ip94 392 (by decide)) (by rw [fn94_op_c9 32 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip94 393 (by decide)) (by rw [fn94_op_c9 33 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn85_SPLIT_CHECK_ZEROPAD_fnSpec) hact (ip94 394 (by decide)) (by rw [fn94_op_c9 34 (by decide)]; rfl) hlk34 decode_m2v2FnBody_85
    ⟨htbl4, rfl, hcfg, hasWhirM2V2Table_self, rfl, rfl, rfl, mk1Shard1, rem1, 1472, [shared, leaves1B],
     hMk1Sz, by decide, hRem1Le, hMk1Zero, rfl, rfl⟩
  apply rt_fromAlt hact (ip94 395 (by decide)) (by rw [fn94_op_c9 35 (by decide)]; rfl)
  apply rt_swap hact (ip94 396 (by decide)) (by rw [fn94_op_c9 36 (by decide)]; rfl)
  apply rt_toAlt hact (ip94 397 (by decide)) (by rw [fn94_op_c9 37 (by decide)]; rfl)
  apply rt_toAlt hact (ip94 398 (by decide)) (by rw [fn94_op_c9 38 (by decide)]; rfl)
  -- `399..422`: `PARSE_T1_QLIST`, `n1B`, `CHECK_ZEROPAD leaves1B`, `BEGIN` hash loop
  apply rt_dup hact (ip94 399 (by decide)) (by rw [fn94_op_c9 39 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip94 400 (by decide)) (by rw [fn94_op_c10 0 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn35_PARSE_T1_QLIST) hact (ip94 401 (by decide)) (by rw [fn94_op_c10 1 (by decide)]; rfl) hlkB7 decode_m2v2FnBody_35
    ⟨htbl4, rfl, hcfg, hasWhirM2V2Table_self, rfl, rfl, rfl, shared, m1, [shared, leaves1B],
     by omega, hm1Lo, hm1Hi, hm1Dec, hq1Zero, rfl, rfl⟩
  apply rt_drop hact (ip94 402 (by decide)) (by rw [fn94_op_c10 2 (by decide)]; rfl)
  apply rt_dup hact (ip94 403 (by decide)) (by rw [fn94_op_c10 3 (by decide)]; rfl)
  apply rt_size hact (ip94 404 (by decide)) (by rw [fn94_op_c10 4 (by decide)]; rfl)
  rw [show q1Blob.data.size = 4 * m1 from hq1BlobSz]
  apply rt_nip hact (ip94 405 (by decide)) (by rw [fn94_op_c10 5 (by decide)]; rfl)
  apply rt_smallInt 2 hact (ip94 406 (by decide)) (by rw [fn94_op_c10 6 (by decide)]; rfl)
  apply rt_rshift hcfg hact (ip94 407 (by decide)) (by rw [fn94_op_c10 7 (by decide)]; rfl)
    (fitsNum_small (4 * m1) (by omega)) (fitsNum_small 2 (by decide)) (Int.natCast_nonneg _)
    (by rw [hRshiftM1]; exact fitsNum_small m1 (by omega))
  rw [hRshiftM1]
  apply rt_smallInt 7 hact (ip94 408 (by decide)) (by rw [fn94_op_c10 8 (by decide)]; rfl)
  apply rt_sub hcfg hact (ip94 409 (by decide)) (by rw [fn94_op_c10 9 (by decide)]; rfl)
    (fitsNum_small m1 (by omega)) (fitsNum_small 7 (by decide))
    (fitsNum_of_natAbs_lt (Int.ofNat m1 - Int.ofNat 7) 2 (by decide) (by simp only [Int.ofNat_eq_natCast]; omega))
  apply rt_push .op0 ByteArray.empty hcfg hact (ip94 410 (by decide)) (by rw [fn94_op_c10 10 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_0]
  apply rt_max hcfg hact (ip94 411 (by decide)) (by rw [fn94_op_c10 11 (by decide)]; rfl)
    (fitsNum_of_natAbs_lt (Int.ofNat m1 - Int.ofNat 7) 2 (by decide) (by simp only [Int.ofNat_eq_natCast]; omega)) (fitsNum_small 0 (by decide))
  rw [hMaxN1B]
  apply rt_dup hact (ip94 412 (by decide)) (by rw [fn94_op_c10 12 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip94 413 (by decide)) (by rw [fn94_op_c10 13 (by decide)]; rfl) (by decide) (by decide)
  rw [t1_enc_400]
  apply rt_mul hcfg hact (ip94 414 (by decide)) (by rw [fn94_op_c10 14 (by decide)]; rfl)
    (fitsNum_small n1B (by omega)) (fitsNum_small 400 (by decide))
    (by rw [t0_ofNat_mul]; exact fitsNum_small (n1B * 400) (by omega))
  rw [t0_ofNat_mul, show n1B * 400 = 400 * n1B by omega]
  apply rt_smallInt 4 hact (ip94 415 (by decide)) (by rw [fn94_op_c10 15 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip94 416 (by decide)) (by rw [fn94_op_c10 16 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
  apply rt_swap hact (ip94 417 (by decide)) (by rw [fn94_op_c10 17 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip94 418 (by decide)) (by rw [fn94_op_c10 18 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn30_CHECK_ZEROPAD_fnSpec) hact (ip94 419 (by decide)) (by rw [fn94_op_c10 19 (by decide)]; rfl) hlkB2 decode_m2v2FnBody_30
    ⟨htbl4, rfl, hcfg, rfl, rfl, rfl, leaves1B, 400 * n1B, [encodeScriptNum (Int.ofNat n1B), q1Blob, shared],
     by omega, by omega, by rw [hL1BSz]; exact hL1BZero, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (ip94 420 (by decide)) (by rw [fn94_op_c10 20 (by decide)]; rfl) (by decide) (by decide)
  apply rt_over hact (ip94 421 (by decide)) (by rw [fn94_op_c10 21 (by decide)]; rfl)
  apply t0_rt_begin hact (ip94 422 (by decide)) (by rw [fn94_op_c10 22 (by decide)]; rfl)
  -- `423..440`: hash loop
  apply runsTo_trans hH
  -- `440..462`: drop empty, `READ_IN6_T1A_OUT`, slice `hashes1A`, `CAT`, setup zip loop
  apply rt_drop hact (ip94 440 (by decide)) (by rw [fn94_op_c11 0 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip94 441 (by decide)) (by rw [fn94_op_c11 1 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn3_READ_IN6_T1A_OUT) hact (ip94 442 (by decide)) (by rw [fn94_op_c11 2 (by decide)]; rfl) hlk97 decode_m2v2FnBody_3
    ⟨htbl4, rfl, hcfg, rfl, rfl, rfl, inp6, [hashes1B, leaves1BAct, encodeScriptNum (Int.ofNat n1B), q1Blob, shared],
     hIn6, by omega, hIn6Max, hIn6OutPref, rfl, rfl⟩
  apply rt_nip hact (ip94 443 (by decide)) (by rw [fn94_op_c11 3 (by decide)]; rfl)
  apply rt_smallInt 4 hact (ip94 444 (by decide)) (by rw [fn94_op_c11 4 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip94 445 (by decide)) (by rw [fn94_op_c11 5 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
  apply rt_size hact (ip94 446 (by decide)) (by rw [fn94_op_c11 6 (by decide)]; rfl)
  rw [show q1Blob.data.size = 4 * m1 from hq1BlobSz]
  apply rt_nip hact (ip94 447 (by decide)) (by rw [fn94_op_c11 7 (by decide)]; rfl)
  apply rt_smallInt 2 hact (ip94 448 (by decide)) (by rw [fn94_op_c11 8 (by decide)]; rfl)
  apply rt_rshift hcfg hact (ip94 449 (by decide)) (by rw [fn94_op_c11 9 (by decide)]; rfl)
    (fitsNum_small (4 * m1) (by omega)) (fitsNum_small 2 (by decide)) (Int.natCast_nonneg _)
    (by rw [hRshiftM1]; exact fitsNum_small m1 (by omega))
  rw [hRshiftM1]
  apply rt_smallInt 7 hact (ip94 450 (by decide)) (by rw [fn94_op_c11 10 (by decide)]; rfl)
  apply rt_min hcfg hact (ip94 451 (by decide)) (by rw [fn94_op_c11 11 (by decide)]; rfl) (fitsNum_small m1 (by omega)) (fitsNum_small 7 (by decide))
  rw [hMinN1A]
  apply rt_smallInt 5 hact (ip94 452 (by decide)) (by rw [fn94_op_c11 12 (by decide)]; rfl)
  apply rt_lshift hcfg hact (ip94 453 (by decide)) (by rw [fn94_op_c11 13 (by decide)]; rfl)
    (fitsNum_small n1A (by omega)) (fitsNum_small 5 (by decide)) (by decide)
    (by rw [t0_ofNat_mul]; exact fitsNum_small (n1A * 32) (by omega))
  rw [t0_ofNat_mul, show n1A * 32 = 32 * n1A by omega]
  apply rt_split hcfg hact (ip94 454 (by decide)) (by rw [fn94_op_c11 14 (by decide)]; rfl)
    (fitsNum_small (32 * n1A) (by omega)) (by rw [hOut6RestSz]; omega)
  apply rt_drop hact (ip94 455 (by decide)) (by rw [fn94_op_c11 15 (by decide)]; rfl)
  apply rt_swap hact (ip94 456 (by decide)) (by rw [fn94_op_c11 16 (by decide)]; rfl)
  apply rt_cat hcfg hact (ip94 457 (by decide)) (by rw [fn94_op_c11 17 (by decide)]; rfl)
    (by rw [t0_ba_data_size_append]; change hashes1A.size + hashes1B.size ≤ 10000; omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (ip94 458 (by decide)) (by rw [fn94_op_c11 18 (by decide)]; rfl) (by decide) (by decide)
  apply rt_smallInt 4 hact (ip94 459 (by decide)) (by rw [fn94_op_c11 19 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip94 460 (by decide)) (by rw [fn94_op_c11 20 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
  apply rt_rot hact (ip94 461 (by decide)) (by rw [fn94_op_c11 21 (by decide)]; rfl)
  apply t0_rt_begin hact (ip94 462 (by decide)) (by rw [fn94_op_c11 22 (by decide)]; rfl)
  -- `463..478`: zip loop
  apply runsTo_trans hZ
  -- `478..504`: `2DROP`, `SLICE_32 rt1`, `MERKLE_PRUNED_N`, slice `q1B`, `SWAP`
  apply rt_2drop hact (ip94 478 (by decide)) (by rw [fn94_op_c11 38 (by decide)]; rfl)
  apply rt_smallInt 4 hact (ip94 479 (by decide)) (by rw [fn94_op_c11 39 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip94 480 (by decide)) (by rw [fn94_op_c12 0 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip94 481 (by decide)) (by rw [fn94_op_c12 1 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_32]
  apply rt_push (.direct 1) _ hcfg hact (ip94 482 (by decide)) (by rw [fn94_op_c12 2 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn1_SLICE_32) hact (ip94 483 (by decide)) (by rw [fn94_op_c12 3 (by decide)]; rfl) hlk95 decode_m2v2FnBody_1
    ⟨htbl4, rfl, hcfg, rfl, rfl, rfl, shared, 32,
     [encodeMerkleLeaves leavesZipped, leaves1BAct, encodeScriptNum (Int.ofNat n1B), q1Blob, shared],
     by omega, fitsNum_small 32 (by decide), rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (ip94 484 (by decide)) (by rw [fn94_op_c12 4 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_23]
  apply rt_rot hact (ip94 485 (by decide)) (by rw [fn94_op_c12 5 (by decide)]; rfl)
  apply rt_fromAlt hact (ip94 486 (by decide)) (by rw [fn94_op_c12 6 (by decide)]; rfl)
  apply rt_fromAlt hact (ip94 487 (by decide)) (by rw [fn94_op_c12 7 (by decide)]; rfl)
  apply rt_smallInt 2 hact (ip94 488 (by decide)) (by rw [fn94_op_c12 8 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip94 489 (by decide)) (by rw [fn94_op_c12 9 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke (fnSpec_lift_blob4 cert_m2v2_fn84_MERKLE_PRUNED_N) hact (ip94 490 (by decide)) (by rw [fn94_op_c12 10 (by decide)]; rfl) hlk31 decode_m2v2FnBody_84
    ⟨htbl4, rfl, hcfg, rfl, rfl, shared.extract 32 64, 23, leavesZipped, [sh1Act, sh0Act],
     [leaves1BAct, encodeScriptNum (Int.ofNat n1B), q1Blob, shared],
     by decide, by decide, hLeavesNe, hLeavesProps, by simp, by simp, hBufsOk,
     by rw [hRevBufs]; exact hMerkle, rfl, rfl, rfl⟩
  apply rt_smallInt 2 hact (ip94 491 (by decide)) (by rw [fn94_op_c12 11 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip94 492 (by decide)) (by rw [fn94_op_c12 12 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
  apply rt_dup hact (ip94 493 (by decide)) (by rw [fn94_op_c12 13 (by decide)]; rfl)
  apply rt_size hact (ip94 494 (by decide)) (by rw [fn94_op_c12 14 (by decide)]; rfl)
  rw [show q1Blob.data.size = 4 * m1 from hq1BlobSz]
  apply rt_nip hact (ip94 495 (by decide)) (by rw [fn94_op_c12 15 (by decide)]; rfl)
  apply rt_smallInt 3 hact (ip94 496 (by decide)) (by rw [fn94_op_c12 16 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip94 497 (by decide)) (by rw [fn94_op_c12 17 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 2 hact (ip94 498 (by decide)) (by rw [fn94_op_c12 18 (by decide)]; rfl)
  apply rt_lshift hcfg hact (ip94 499 (by decide)) (by rw [fn94_op_c12 19 (by decide)]; rfl)
    (fitsNum_small n1B (by omega)) (fitsNum_small 2 (by decide)) (by decide)
    (by rw [t0_ofNat_mul]; exact fitsNum_small (n1B * 4) (by omega))
  rw [t0_ofNat_mul]
  apply rt_sub hcfg hact (ip94 500 (by decide)) (by rw [fn94_op_c12 20 (by decide)]; rfl)
    (fitsNum_small (4 * m1) (by omega)) (fitsNum_small (n1B * 4) (by omega))
    (by rw [hSubQ1B]; exact fitsNum_small _ (by omega))
  rw [hSubQ1B]
  apply rt_split hcfg hact (ip94 501 (by decide)) (by rw [fn94_op_c12 21 (by decide)]; rfl)
    (fitsNum_small _ (by omega)) (by rw [hq1BlobSz]; omega)
  rw [hq1BlobSz]
  apply rt_nip hact (ip94 502 (by decide)) (by rw [fn94_op_c12 22 (by decide)]; rfl)
  apply rt_swap hact (ip94 503 (by decide)) (by rw [fn94_op_c12 23 (by decide)]; rfl)
  exact runsTo_refl _

/-! ## Section 4: Unified Certification of `fn94` (`ROLE_T1`, IN 6 + IN 7) -/

/-- **100% Separate-Specification Certification of `m2v2FnOps_94` (`ROLE_T1`, `id = 0x3a`, 679 ops):**
    Certifies BOTH **IN 6 (`T1-A+CODE_FIN`, `idx = 6`)** and **IN 7 (`T1-B+MK1`, `idx = 7`)**,
    including `blob4` installation (`HasWhirM2V2Blob4Table`), Tree-0B `gamma1`-weighted `eq`-power
    sum, Tree-1 2-shard height-23 Merkle proof, 4-level extension-field WHIR leaf fold, and
    degree-255 univariate final polynomial evaluation (`blob4`). -/
theorem cert_m2v2_fn94_ROLE_T1 (tx : Tx) (idx : Nat) (cfg : VmConfig)
    (tail : List (ByteArray × ByteArray))
    (hdisj82 : fnLookup tail (ByteArray.mk #[0x82]) = none)
    (hdisjB4 : ∀ id ∈ whirM2V2_blob4_defPairs.map Prod.fst, fnLookup tail id = none)
    (sin : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hCase :
      (idx = 6 ∧ ∃ mk0Shard3 mk1Shard1 blob4 leaves1A out6,
          sin = [mk0Shard3, mk1Shard1, blob4, leaves1A, out6] ∧
          WhirM2V2RoleT1AValid tx mk0Shard3 mk1Shard1 blob4 leaves1A out6) ∨
      (idx = 7 ∧ ∃ mk1Shard0 s1Count2 leaves1B,
          sin = [mk1Shard0, s1Count2, leaves1B] ∧
          WhirM2V2RoleT1BValid tx mk1Shard0 s1Count2 leaves1B)) :
    let fn4 := whirM2V2_blob4_fnTable ++ (ByteArray.mk #[0x82], whirM2V2_blob4) :: whirM2V2_fnTable ++ tail
    ∃ cost, RunsTo cost
      { ops := m2v2FnOps_94, ip := 0, codeSep := cs, stack := sin, altStack := [],
        controlStack := ctrl, fnTable := whirM2V2_fnTable ++ tail,
        tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_94, ip := m2v2FnOps_94.size, codeSep := cs,
        stack := [encodeScriptNum (Int.ofNat 1)], altStack := [],
        controlStack := ctrl, fnTable := fn4,
        tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro fn4
  have htbl4 : HasWhirM2V2Blob4Table fn4 := ⟨tail, rfl⟩
  rw [m2v2FnOps_94_size]
  rcases hCase with ⟨rfl, mk0Shard3, mk1Shard1, blob4, leaves1A, out6, rfl, hVal⟩ |
                    ⟨rfl, mk1Shard0, s1Count2, leaves1B, rfl, hVal⟩
  · have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
    have hinactF : executionIsActive (.cond false :: ctrl) = false := by simp [executionIsActive]
    obtain ⟨shared, q1A, leaves1AAct, n1A, cA, hEpi, hA⟩ :=
      fn94_branch_T1A tx 6 cfg hcfg tail hdisj82 hdisjB4 cs (.cond true :: ctrl) hactT
        mk0Shard3 mk1Shard1 blob4 leaves1A out6 hVal
    obtain ⟨cE, hE⟩ := fn94_epilogue tx 6 cfg hcfg fn4 htbl4 cs ctrl hact shared q1A leaves1AAct n1A hEpi
    apply Exists.intro
    apply rt_inputIndex hact (ip94 0 (by decide)) (by rw [fn94_op_c0 0 (by decide)]; rfl)
    apply rt_smallInt 6 hact (ip94 1 (by decide)) (by rw [fn94_op_c0 1 (by decide)]; rfl)
    apply rt_numEq hcfg hact (ip94 2 (by decide)) (by rw [fn94_op_c0 2 (by decide)]; rfl) (fitsNum_small 6 (by decide)) (fitsNum_small 6 (by decide))
    apply t0_rt_if hact (ip94 3 (by decide)) (by rw [fn94_op_c0 3 (by decide)]; rfl)
    rw [show toBool (encodeBool (decide (Int.ofNat 6 = Int.ofNat 6))) = true by decide]
    apply runsTo_trans hA
    apply t0_rt_else (ip94 317 (by decide)) (by rw [fn94_op_c7 37 (by decide)]; rfl)
    apply t0_rt_skip_inactive hinactF fn94_skip_318_503
    apply t0_rt_endif (ip94 504 (by decide)) (by rw [fn94_op_c12 24 (by decide)]; rfl)
    exact hE
  · have hactE : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
    have hinactF : executionIsActive (.cond false :: ctrl) = false := by simp [executionIsActive]
    obtain ⟨shared, q1B, leaves1BAct, n1B, cB, hEpi, hB⟩ :=
      fn94_branch_T1B tx 7 cfg hcfg tail hdisj82 hdisjB4 cs (.cond true :: ctrl) hactE
        mk1Shard0 s1Count2 leaves1B hVal
    obtain ⟨cE, hE⟩ := fn94_epilogue tx 7 cfg hcfg fn4 htbl4 cs ctrl hact shared q1B leaves1BAct n1B hEpi
    apply Exists.intro
    apply rt_inputIndex hact (ip94 0 (by decide)) (by rw [fn94_op_c0 0 (by decide)]; rfl)
    apply rt_smallInt 6 hact (ip94 1 (by decide)) (by rw [fn94_op_c0 1 (by decide)]; rfl)
    apply rt_numEq hcfg hact (ip94 2 (by decide)) (by rw [fn94_op_c0 2 (by decide)]; rfl) (fitsNum_small 7 (by decide)) (fitsNum_small 6 (by decide))
    apply t0_rt_if hact (ip94 3 (by decide)) (by rw [fn94_op_c0 3 (by decide)]; rfl)
    rw [show toBool (encodeBool (decide (Int.ofNat 7 = Int.ofNat 6))) = false by decide]
    apply t0_rt_skip_inactive hinactF fn94_skip_4_316
    apply t0_rt_else (ip94 317 (by decide)) (by rw [fn94_op_c7 37 (by decide)]; rfl)
    apply runsTo_trans hB
    apply t0_rt_endif (ip94 504 (by decide)) (by rw [fn94_op_c12 24 (by decide)]; rfl)
    exact hE

end CashVM.WhirM2Blake3V2Cert
