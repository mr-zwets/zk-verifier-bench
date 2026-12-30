/-
  Plonky3D28CertFriDeepC.lean
  ============================
  100% pure-kernel Hoare certification of 4 Kronecker/Lagrange/Quotient functions of
  `d28-p2-1tx-cap5` (`fn[11]`, `fn[9]`, `fn[6]`, `fn[7]`):
    - `fn[11]` (`id=0x29`, 93 ops):  Kronecker base-2^136 sparse/dense EF3 accumulator
    - `fn[9]`  (`id=0x49`, 97 ops):  Lagrange-basis butterfly + 2x Kronecker fold step
    - `fn[6]`  (`id=0x4c`, 112 ops): Quotient chunk unpack + EF3 weighted accumulator step
    - `fn[7]`  (`id=0x27`, 113 ops): General `k`-element radix-2 EF3 butterfly (`k ≥ 2`)

  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

import CashVM.Plonky3D28CertFriDeepB

namespace CashVM.Plonky3D28Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.Plonky3D28Bytes CashVM.Plonky3D28Spec CashVM.Plonky3D28Decode

/-! ## Shared Local Helpers -/

private theorem p3_fn11_lt (ip : Nat) (h : ip < 93) : ip < p3FnOps_11.size := by
  rw [p3FnOps_11_size]; exact h
private theorem p3_fn9_lt (ip : Nat) (h : ip < 97) : ip < p3FnOps_9.size := by
  rw [p3FnOps_9_size]; exact h
private theorem p3_fn6_lt (ip : Nat) (h : ip < 112) : ip < p3FnOps_6.size := by
  rw [p3FnOps_6_size]; exact h
private theorem p3_fn7_lt (ip : Nat) (h : ip < 113) : ip < p3FnOps_7.size := by
  rw [p3FnOps_7_size]; exact h

private theorem p3c_ba_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  change (a ++ b).data.size = a.data.size + b.data.size
  rw [ba_data_append, Array.size_append]

private theorem p3c_ba_eq_of_size_zero {a b : ByteArray} (ha : a.size = 0) (hb : b.size = 0) : a = b := by
  cases a with
  | mk da =>
    cases b with
    | mk db =>
      congr 1
      apply Array.ext
      · change da.size = db.size; exact ha.trans hb.symm
      · intro j hj _; change da.size = 0 at ha; omega

private theorem p3c_pow2_le_256_k (k : Nat) {s : Nat} (hs : s ≤ 8 * k) : 2 ^ s ≤ 256 ^ k := by
  calc 2 ^ s ≤ 2 ^ (8 * k) := Nat.pow_le_pow_right (by omega) hs
    _ = (2 ^ 8) ^ k := Nat.pow_mul 2 8 k
    _ = 256 ^ k := rfl

private theorem p3c_fits_of_bounds {x : Int} (hlo : -(256 ^ 17 : Int) < x) (hhi : x < (256 ^ 17 : Int)) :
    FitsNum x := fitsNum_of_natAbs_lt x 17 (by decide) (by omega)

private theorem p3c_fits_nat (n : Nat) (h : n < 256 ^ 16) : FitsNum (Int.ofNat n) :=
  fitsNum_of_natAbs_lt (Int.ofNat n) 16 (by decide) h

private theorem p3c_get_eq {ops : Array Opcode} {i j : Nat} (heq : i = j)
    (hi : i < ops.size) (hj : j < ops.size) (op : Opcode) (h : ops[j]'hj = op) : ops[i]'hi = op := by
  subst heq; exact h

private theorem p3c_canon_fits {x : Int} (h : FpCanon x) : FitsNum x :=
  fitsNum_of_nonneg_lt h.1 h.2 (by unfold P pGoldilocks; decide)

private theorem p3c_fpMul_canon {a b : Int} : FpCanon (fpMul a b) :=
  ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide),
   Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩

private theorem p3c_fpAdd_canon {a b : Int} : FpCanon (fpAdd a b) :=
  ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide),
   Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩

private theorem p3c_fpSub_canon {a b : Int} : FpCanon (fpSub a b) :=
  ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide),
   Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩

private theorem p3c_mul_canon_fits {a b : Int} (ha : FpCanon a) (hb : FpCanon b) :
    FitsNum (a * b) ∧ 0 ≤ a * b := by
  have hPpos : (0 : Int) < P := by unfold P pGoldilocks; decide
  have hlt : a * b < P * P :=
    Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (by have := hb.2; omega) ha.1)
      (Int.mul_lt_mul_of_pos_right ha.2 hPpos)
  exact ⟨fitsNum_of_nonneg_lt (Int.mul_nonneg ha.1 hb.1) hlt (by unfold P pGoldilocks; decide),
         Int.mul_nonneg ha.1 hb.1⟩

private theorem p3c_ef3_fits {a : P3EF3} (ha : a.canonical) :
    FitsNum a.c0 ∧ FitsNum a.c1 ∧ FitsNum a.c2 :=
  ⟨p3c_canon_fits ha.1, p3c_canon_fits ha.2.1, p3c_canon_fits ha.2.2⟩

private theorem p3c_add_fits {a b : P3EF3} (ha : a.canonical) (hb : b.canonical) :
    FitsNum (a.c0 + b.c0) ∧ FitsNum (a.c1 + b.c1) ∧ FitsNum (a.c2 + b.c2) ∧
    0 ≤ a.c0 + b.c0 ∧ 0 ≤ a.c1 + b.c1 ∧ 0 ≤ a.c2 + b.c2 := by
  rcases ha with ⟨⟨ha0, ha1⟩, ⟨ha2, ha3⟩, ⟨ha4, ha5⟩⟩
  rcases hb with ⟨⟨hb0, hb1⟩, ⟨hb2, hb3⟩, ⟨hb4, hb5⟩⟩
  have h2P : 2 * P < (256 ^ 17 : Int) := by unfold P pGoldilocks; decide
  exact ⟨p3c_fits_of_bounds (by omega) (by omega),
         p3c_fits_of_bounds (by omega) (by omega),
         p3c_fits_of_bounds (by omega) (by omega),
         by omega, by omega, by omega⟩

private theorem p3c_sub_fits {a b : P3EF3} (ha : a.canonical) (hb : b.canonical) :
    FitsNum (a.c0 - b.c0) ∧ FitsNum (a.c0 - b.c0 + 2 * P) ∧ 0 ≤ a.c0 - b.c0 + 2 * P ∧
    FitsNum (a.c1 - b.c1) ∧ FitsNum (a.c1 - b.c1 + 2 * P) ∧ 0 ≤ a.c1 - b.c1 + 2 * P ∧
    FitsNum (a.c2 - b.c2) ∧ FitsNum (a.c2 - b.c2 + 2 * P) ∧ 0 ≤ a.c2 - b.c2 + 2 * P := by
  rcases ha with ⟨⟨ha0, ha1⟩, ⟨ha2, ha3⟩, ⟨ha4, ha5⟩⟩
  rcases hb with ⟨⟨hb0, hb1⟩, ⟨hb2, hb3⟩, ⟨hb4, hb5⟩⟩
  have h3P : 3 * P < (256 ^ 17 : Int) := by unfold P pGoldilocks; decide
  exact ⟨p3c_fits_of_bounds (by omega) (by omega),
         p3c_fits_of_bounds (by omega) (by omega), by omega,
         p3c_fits_of_bounds (by omega) (by omega),
         p3c_fits_of_bounds (by omega) (by omega), by omega,
         p3c_fits_of_bounds (by omega) (by omega),
         p3c_fits_of_bounds (by omega) (by omega), by omega⟩

private theorem p3c_scale_fits {a : P3EF3} {s : Int} (ha : a.canonical) (hs : FpCanon s) :
    FitsNum (a.c0 * s) ∧ FitsNum (a.c1 * s) ∧ FitsNum (a.c2 * s) ∧
    0 ≤ a.c0 * s ∧ 0 ≤ a.c1 * s ∧ 0 ≤ a.c2 * s :=
  ⟨(p3c_mul_canon_fits ha.1 hs).1, (p3c_mul_canon_fits ha.2.1 hs).1, (p3c_mul_canon_fits ha.2.2 hs).1,
   (p3c_mul_canon_fits ha.1 hs).2, (p3c_mul_canon_fits ha.2.1 hs).2, (p3c_mul_canon_fits ha.2.2 hs).2⟩

private theorem p3c_ef3_add_canon {a b : P3EF3} : (P3EF3.add a b).canonical :=
  ⟨p3c_fpAdd_canon, p3c_fpAdd_canon, p3c_fpAdd_canon⟩

private theorem p3c_ef3_sub_canon {a b : P3EF3} : (P3EF3.sub a b).canonical := by
  unfold P3EF3.sub P3EF3.canonical FpCanon
  have hP : (0 : Int) < P := by unfold P pGoldilocks; decide
  exact ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩,
         ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩,
         ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩⟩

private theorem p3c_ef3_scale_canon {a : P3EF3} {s : Int} : (P3EF3.scale a s).canonical :=
  ⟨p3c_fpMul_canon, p3c_fpMul_canon, p3c_fpMul_canon⟩

private theorem p3c_ef3_mul_canon {a b : P3EF3} : (P3EF3.mul a b).canonical := by
  unfold P3EF3.mul P3EF3.canonical FpCanon
  have hP : (0 : Int) < P := by unfold P pGoldilocks; decide
  exact ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩,
         ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩,
         ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩⟩

private theorem p3c_enc_0 : ByteArray.empty = encodeScriptNum (0 : Int) := rfl
private theorem p3c_enc_1 : encodeScriptNum (Int.ofNat 1) = p3FnId_12 :=
  encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3c_enc_3 : encodeScriptNum (Int.ofNat 3) = p3FnId_41 :=
  encodeScriptNum_of_pos_bytes 3 [0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3c_enc_4 : encodeScriptNum (Int.ofNat 4) = p3FnId_97 :=
  encodeScriptNum_of_pos_bytes 4 [0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3c_enc_9 : encodeScriptNum (Int.ofNat 9) = p3FnId_101 :=
  encodeScriptNum_of_pos_bytes 9 [0x09] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3c_enc_10 : encodeScriptNum (Int.ofNat 10) = p3FnId_96 :=
  encodeScriptNum_of_pos_bytes 10 [0x0a] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3c_enc_11 : encodeScriptNum (Int.ofNat 11) = p3FnId_69 :=
  encodeScriptNum_of_pos_bytes 11 [0x0b] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3c_enc_16 : encodeScriptNum (Int.ofNat 16) = p3FnId_21 :=
  encodeScriptNum_of_pos_bytes 16 [0x10] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3c_enc_17 : ByteArray.mk #[0x11] = encodeScriptNum (Int.ofNat 17) :=
  (encodeScriptNum_of_pos_bytes 17 [0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3c_enc_19 : ByteArray.mk #[0x13] = encodeScriptNum (Int.ofNat 19) :=
  (encodeScriptNum_of_pos_bytes 19 [0x13] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3c_enc_72 : ByteArray.mk #[0x48] = encodeScriptNum (Int.ofNat 72) :=
  (encodeScriptNum_of_pos_bytes 72 [0x48] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3c_enc_136 : ByteArray.mk #[0x88, 0x00] = encodeScriptNum 136 :=
  (encodeScriptNum_of_pos_bytes 136 [0x88] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem p3_skip_inactive_begin (st : VmState)
    (he : st.error = none) (hinact : executionIsActive st.controlStack = false)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opBegin) :
    RunsTo 1 st { st with controlStack := .loop 0 true :: st.controlStack, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opBegin he hip hop
  unfold stepOne; simp [hinact]

private theorem p3_skip_inactive_until (st : VmState) (ctrlRest : List ControlEntry)
    (he : st.error = none) (hinact : executionIsActive st.controlStack = false)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opUntil)
    (hc : st.controlStack = .loop 0 true :: ctrlRest) :
    RunsTo 1 st { st with controlStack := ctrlRest, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opUntil he hip hop
  unfold stepOne; dsimp only; rw [hinact, hc]; rfl

private theorem p3_skip_inactive_if (st : VmState)
    (he : st.error = none) (hinact : executionIsActive st.controlStack = false)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opIf) :
    RunsTo 1 st { st with controlStack := .cond false :: st.controlStack, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opIf he hip hop
  unfold stepOne; simp [hinact]

private theorem p3c_not_succ_toBool (n : Nat) :
    toBool (encodeScriptNum (if (Int.ofNat (n + 1) == 0) = true then 1 else 0)) = false := by
  have h : (Int.ofNat (n + 1) == 0) = false := beq_false_of_ne (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero n))
  rw [h]; exact toBool_zero_false

private theorem p3c_fn11_nc_10_4 : ∀ (j : Fin 4), isNonControlOp (p3Fn11_c0[10 + j.val]'(by have := j.isLt; change 10 + j.val < 40; omega)) = true := by decide
private theorem p3c_fn11_nc_15_11 : ∀ (j : Fin 11), isNonControlOp (p3Fn11_c0[15 + j.val]'(by have := j.isLt; change 15 + j.val < 40; omega)) = true := by decide
private theorem p3c_fn11_nc_27_2 : ∀ (j : Fin 2), isNonControlOp (p3Fn11_c0[27 + j.val]'(by have := j.isLt; change 27 + j.val < 40; omega)) = true := by decide
private theorem p3c_fn11_nc_30_2 : ∀ (j : Fin 2), isNonControlOp (p3Fn11_c0[30 + j.val]'(by have := j.isLt; change 30 + j.val < 40; omega)) = true := by decide
private theorem p3c_fn11_nc_46_3 : ∀ (j : Fin 3), isNonControlOp (p3Fn11_c1[6 + j.val]'(by have := j.isLt; change 6 + j.val < 40; omega)) = true := by decide
private theorem p3c_fn11_nc_50_2 : ∀ (j : Fin 2), isNonControlOp (p3Fn11_c1[10 + j.val]'(by have := j.isLt; change 10 + j.val < 40; omega)) = true := by decide
private theorem p3c_fn11_nc_53_8 : ∀ (j : Fin 8), isNonControlOp (p3Fn11_c1[13 + j.val]'(by have := j.isLt; change 13 + j.val < 40; omega)) = true := by decide
private theorem p3c_fn11_nc_63_1 : ∀ (j : Fin 1), isNonControlOp (p3Fn11_c1[23 + j.val]'(by have := j.isLt; change 23 + j.val < 40; omega)) = true := by decide
private theorem p3c_fn6_nc_9_3 : ∀ (j : Fin 3), isNonControlOp (p3Fn6_c0[9 + j.val]'(by have := j.isLt; change 9 + j.val < 40; omega)) = true := by decide

/-! ## `fn[11]` (`0x29`, 93 ops): Kronecker Base-2^136 Accumulator -/

/-- 9 zero bytes appended after each 8-byte limb (total 17 bytes = 136 bits per limb). -/
def p3Zero9 : ByteArray := ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- 17 zero bytes forming limb 0 of the Kronecker accumulator. -/
def p3Zero17 : ByteArray := ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Kronecker limb-padding loop inside `fn[11]`: packs `m` 8-byte limbs at 17-byte (136-bit) stride. -/
def p3KronPad8 (bs acc : ByteArray) : Nat → ByteArray
  | 0 => acc
  | m + 1 => p3KronPad8 (bs.extract 8 bs.size) (acc ++ (bs.extract 0 8 ++ p3Zero9)) m

/-- Base value decoded from a `chunk` of `8 * m` bytes in `fn[11]`. -/
def p3KronBaseVal (chunk : ByteArray) (m : Nat) : Int :=
  if m == 0 then 0 else decodeScriptNum (p3KronPad8 chunk p3Zero17 m)

/-- Tag-adjusted Kronecker multiplier in `fn[11]` for `tag ∈ {0, 1, 2, 3}`. -/
def p3KronTagVal (val tag : Int) : Int :=
  if tag == 0 then val
  else if tag == 1 then val + 1
  else val + 1 * Int.ofNat (2 ^ ((tag + 7) * 136).toNat)

/-- Exact step count of `fn[11]` for `m` 8-byte limbs in the current blob chunk. -/
def p3Fn11Cost (m : Nat) : Nat :=
  if m == 0 then 93 else 81 + 12 * m

private theorem p3_kronPad8_size (m : Nat) (bs acc : ByteArray) (hsz : bs.size = 8 * m) :
    (p3KronPad8 bs acc m).data.size = acc.data.size + 17 * m := by
  induction m generalizing bs acc with
  | zero => simp [p3KronPad8]
  | succ m' ih =>
    have h8le : 8 ≤ bs.size := by omega
    have hsz0 : (bs.extract 0 8).size = 8 := by
      rw [ba_size_extract bs 0 8 (by decide)]; omega
    have hszRem : (bs.extract 8 bs.size).size = 8 * m' := by
      rw [ba_size_extract bs 8 bs.size h8le]; omega
    have hcatSz : (acc ++ (bs.extract 0 8 ++ p3Zero9)).size = acc.size + 17 := by
      rw [p3c_ba_size_append, p3c_ba_size_append, hsz0]; change acc.size + (8 + 9) = acc.size + 17; omega
    simp only [p3KronPad8]
    rw [ih (bs.extract 8 bs.size) (acc ++ (bs.extract 0 8 ++ p3Zero9)) hszRem]
    change (acc ++ (bs.extract 0 8 ++ p3Zero9)).size + 17 * m' = acc.size + 17 * (m' + 1)
    omega

private theorem p3_fn11_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (m : Nat) (bs acc : ByteArray) (rest : List ByteArray)
    (hm1 : 1 ≤ m) (hsz : bs.size = 8 * m) (haccMax : acc.data.size + 17 * m ≤ 10000) :
    RunsTo (12 * m)
      { ops := p3FnOps_11, ip := 15, codeSep := cs,
        stack := bs :: acc :: rest, altStack := alt,
        controlStack := .loop 14 false :: .cond true :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_11, ip := 27, codeSep := cs,
        stack := bs.extract (8 * m) bs.size :: p3KronPad8 bs acc m :: rest,
        altStack := alt, controlStack := .cond true :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 14 false :: .cond true :: ctrl) = true := by
    simp [executionIsActive, hact]
  have hactC : executionIsActive (.cond true :: ctrl) = true := by
    simp [executionIsActive, hact]
  induction m generalizing bs acc with
  | zero => omega
  | succ m' ih =>
    have h8le : 8 ≤ bs.size := by omega
    have hsz0 : (bs.extract 0 8).data.size = 8 := by
      have := ba_size_extract bs 0 8 (by decide); change (bs.extract 0 8).size = 8; omega
    have hszRem : (bs.extract 8 bs.size).data.size = 8 * m' := by
      have := ba_size_extract bs 8 bs.size h8le; change (bs.extract 8 bs.size).size = 8 * m'; omega
    have hcat1Sz : (bs.extract 0 8 ++ p3Zero9).data.size = 17 := by
      change (bs.extract 0 8 ++ p3Zero9).size = 17
      rw [p3c_ba_size_append]; change (bs.extract 0 8).data.size + 9 = 17; omega
    have hcat1Le : (bs.extract 0 8 ++ p3Zero9).data.size ≤ 10000 := by omega
    have hcat2Sz : (acc ++ (bs.extract 0 8 ++ p3Zero9)).data.size ≤ 10000 := by
      change (acc ++ (bs.extract 0 8 ++ p3Zero9)).size ≤ 10000
      rw [p3c_ba_size_append]; change acc.data.size + (bs.extract 0 8 ++ p3Zero9).data.size ≤ 10000; omega
    have hfitRem : FitsNum (Int.ofNat (8 * m')) := p3c_fits_nat (8 * m') (by omega)
    cases m' with
    | zero =>
      have hszRem0 : (bs.extract 8 bs.size).data.size = 0 := by omega
      apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))) = 12 * 1)
      apply rt_smallInt 8 hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 15 (by decide))
      apply rt_split hcfg hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 16 (by decide)) (fitsNum_small 8 (by decide)) h8le
      apply rt_swap hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 17 (by decide))
      apply rt_push (.direct 9) p3Zero9 hcfg hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 18 (by decide)) (by decide) (by decide)
      apply rt_cat hcfg hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 19 (by decide)) hcat1Le
      apply rt_rot hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 20 (by decide))
      apply rt_swap hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 21 (by decide))
      apply rt_cat hcfg hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 22 (by decide)) hcat2Sz
      apply rt_swap hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 23 (by decide))
      apply rt_size hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 24 (by decide))
      rw [hszRem0]
      apply rt_not hcfg hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 25 (by decide)) (fitsNum_small 0 (by decide))
      simpa [p3KronPad8, p3Zero9] using runsTo_until_exit
        { ops := p3FnOps_11, ip := 26, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   bs.extract 8 bs.size :: (acc ++ (bs.extract 0 8 ++ p3Zero9)) :: rest,
          altStack := alt, controlStack := .loop 14 false :: .cond true :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        14 (.cond true :: ctrl) _ _ rfl hactC (p3_fn11_lt 26 (by decide)) (p3Fn11_op_c0 26 (by decide)) rfl rfl toBool_one_true
    | succ k =>
      have hszRemK : (bs.extract 8 bs.size).size = 8 * (k + 1) := hszRem
      apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 12 * (k + 1)))))))))))) = 12 * (k + 1 + 1))
      apply rt_smallInt 8 hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 15 (by decide))
      apply rt_split hcfg hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 16 (by decide)) (fitsNum_small 8 (by decide)) h8le
      apply rt_swap hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 17 (by decide))
      apply rt_push (.direct 9) p3Zero9 hcfg hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 18 (by decide)) (by decide) (by decide)
      apply rt_cat hcfg hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 19 (by decide)) hcat1Le
      apply rt_rot hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 20 (by decide))
      apply rt_swap hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 21 (by decide))
      apply rt_cat hcfg hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 22 (by decide)) hcat2Sz
      apply rt_swap hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 23 (by decide))
      apply rt_size hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 24 (by decide))
      rw [hszRem]
      apply rt_not hcfg hact1 (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 25 (by decide)) hfitRem
      have hcont := runsTo_until_continue
        { ops := p3FnOps_11, ip := 26, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (8 * (k + 1)) == 0) = true then 1 else 0) ::
                   bs.extract 8 bs.size :: (acc ++ (bs.extract 0 8 ++ p3Zero9)) :: rest,
          altStack := alt, controlStack := .loop 14 false :: .cond true :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        14 (.cond true :: ctrl) _ _ rfl hactC (p3_fn11_lt 26 (by decide)) (p3Fn11_op_c0 26 (by decide)) rfl rfl (by
          rw [show 8 * (k + 1) = (8 * k + 7) + 1 from by omega]
          exact p3c_not_succ_toBool (8 * k + 7))
      apply runsTo_trans hcont
      dsimp only
      have hih := ih (bs.extract 8 bs.size) (acc ++ (bs.extract 0 8 ++ p3Zero9)) (by omega) hszRemK
        (by change (acc ++ (bs.extract 0 8 ++ p3Zero9)).size + 17 * (k + 1) ≤ 10000
            rw [p3c_ba_size_append]; change acc.data.size + (bs.extract 0 8 ++ p3Zero9).data.size + 17 * (k + 1) ≤ 10000; omega)
      have hExtEq : (bs.extract 8 bs.size).extract (8 * (k + 1)) (bs.extract 8 bs.size).size =
                    bs.extract (8 * (k + 1 + 1)) bs.size :=
        p3c_ba_eq_of_size_zero
          (by rw [ba_size_extract _ _ _ (by omega)]; omega)
          (by rw [ba_size_extract _ _ _ (by omega)]; omega)
      rw [hExtEq] at hih
      rw [p3KronPad8]
      exact hih

private theorem p3_fn11_branch_m (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (m : Nat) (chunk : ByteArray) (rest : List ByteArray)
    (hsz : chunk.size = 8 * m) (hmMax : 17 + 17 * m ≤ 10000)
    (hfitVal : FitsNum (p3KronBaseVal chunk m)) :
    RunsTo (if m == 0 then 24 else 12 + 12 * m)
      { ops := p3FnOps_11, ip := 9, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat chunk.data.size) :: chunk :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_11, ip := 33, codeSep := cs,
        stack := encodeScriptNum (p3KronBaseVal chunk m) :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hcsz : chunk.data.size = 8 * m := hsz
  rw [hcsz]
  cases m with
  | zero =>
    simp only [Nat.mul_zero, BEq.rfl, ↓reduceIte, p3KronBaseVal]
    have hif := runsTo_if_enter
      { ops := p3FnOps_11, ip := 9, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 0) :: chunk :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      _ _ rfl hact (p3_fn11_lt 9 (by decide)) (p3Fn11_op_c0 9 (by decide)) rfl
    rw [show toBool (encodeScriptNum (Int.ofNat 0)) = false from toBool_zero_false] at hif
    have hsk1 := runsTo_skip_inactive
      { ops := p3FnOps_11, ip := 10, codeSep := cs, stack := chunk :: rest, altStack := alt,
        controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      4 rfl rfl (by dsimp only; rw [p3FnOps_11_size]; omega) (by
        intro k hk
        dsimp only
        have h : p3FnOps_11[10 + k]'(by rw [p3FnOps_11_size]; omega) = p3Fn11_c0[10 + k]'(by change 10 + k < 40; omega) :=
          p3c_get_eq (by omega) _ _ _ (p3Fn11_op_c0 (10 + k) (by omega))
        rw [h]
        exact p3c_fn11_nc_10_4 ⟨k, hk⟩)
    have hbeg := p3_skip_inactive_begin
      { ops := p3FnOps_11, ip := 14, codeSep := cs, stack := chunk :: rest, altStack := alt,
        controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      rfl rfl (p3_fn11_lt 14 (by decide)) (p3Fn11_op_c0 14 (by decide))
    have hsk2 := runsTo_skip_inactive
      { ops := p3FnOps_11, ip := 15, codeSep := cs, stack := chunk :: rest, altStack := alt,
        controlStack := .loop 0 true :: .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      11 rfl rfl (by dsimp only; rw [p3FnOps_11_size]; omega) (by
        intro k hk
        dsimp only
        have h : p3FnOps_11[15 + k]'(by rw [p3FnOps_11_size]; omega) = p3Fn11_c0[15 + k]'(by change 15 + k < 40; omega) :=
          p3c_get_eq (by omega) _ _ _ (p3Fn11_op_c0 (15 + k) (by omega))
        rw [h]
        exact p3c_fn11_nc_15_11 ⟨k, hk⟩)
    have hunt := p3_skip_inactive_until
      { ops := p3FnOps_11, ip := 26, codeSep := cs, stack := chunk :: rest, altStack := alt,
        controlStack := .loop 0 true :: .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (.cond false :: ctrl) rfl (by simp [executionIsActive]) (p3_fn11_lt 26 (by decide)) (p3Fn11_op_c0 26 (by decide)) rfl
    have hsk3 := runsTo_skip_inactive
      { ops := p3FnOps_11, ip := 27, codeSep := cs, stack := chunk :: rest, altStack := alt,
        controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      2 rfl rfl (by dsimp only; rw [p3FnOps_11_size]; omega) (by
        intro k hk
        dsimp only
        have h : p3FnOps_11[27 + k]'(by rw [p3FnOps_11_size]; omega) = p3Fn11_c0[27 + k]'(by change 27 + k < 40; omega) :=
          p3c_get_eq (by omega) _ _ _ (p3Fn11_op_c0 (27 + k) (by omega))
        rw [h]
        exact p3c_fn11_nc_27_2 ⟨k, hk⟩)
    have helse := runsTo_else
      { ops := p3FnOps_11, ip := 29, codeSep := cs, stack := chunk :: rest, altStack := alt,
        controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false ctrl rfl (p3_fn11_lt 29 (by decide)) (p3Fn11_op_c0 29 (by decide)) rfl
    have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
    apply rt_cast_cost (by decide : 1 + (4 + (1 + (11 + (1 + (2 + (1 + (1 + (1 + 1)))))))) = 24)
    apply runsTo_trans hif
    apply runsTo_trans hsk1
    apply runsTo_trans hbeg
    apply runsTo_trans hsk2
    apply runsTo_trans hunt
    apply runsTo_trans hsk3
    apply runsTo_trans helse
    dsimp only
    apply rt_drop hactT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 30 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hactT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 31 (by decide)) (by decide) (by decide)
    exact runsTo_endif _ true ctrl rfl (p3_fn11_lt 32 (by decide)) (p3Fn11_op_c0 32 (by decide)) rfl
  | succ m' =>
    have hneq : ((m' + 1) == 0) = false := beq_false_of_ne (by omega)
    simp only [hneq, Bool.false_eq_true, ↓reduceIte, p3KronBaseVal] at hfitVal ⊢
    have htbPos : toBool (encodeScriptNum (Int.ofNat (8 * (m' + 1)))) = true :=
      (toBool_encode_iff (Int.ofNat (8 * (m' + 1)))).mpr (Int.ofNat_ne_zero.mpr (by omega))
    have hif := runsTo_if_enter
      { ops := p3FnOps_11, ip := 9, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (8 * (m' + 1))) :: chunk :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      _ _ rfl hact (p3_fn11_lt 9 (by decide)) (p3Fn11_op_c0 9 (by decide)) rfl
    rw [htbPos] at hif
    have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
    have hpad17 : padScriptNum (encodeScriptNum 0) 17 = some p3Zero17 := by decide
    have hpadSz : (p3KronPad8 chunk p3Zero17 (m' + 1)).data.size ≤ 10000 := by
      rw [p3_kronPad8_size (m' + 1) chunk p3Zero17 hsz]
      have : p3Zero17.data.size = 17 := rfl
      omega
    have hloop := p3_fn11_loop tx idx cfg hcfg fn alt cs ctrl hact (m' + 1) chunk p3Zero17 rest
      (by omega) hsz (by change 17 + 17 * (m' + 1) ≤ 10000; omega)
    have helse := runsTo_else
      { ops := p3FnOps_11, ip := 29, codeSep := cs,
        stack := encodeScriptNum (decodeScriptNum (p3KronPad8 chunk p3Zero17 (m' + 1))) :: rest,
        altStack := alt, controlStack := .cond true :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true ctrl rfl (p3_fn11_lt 29 (by decide)) (p3Fn11_op_c0 29 (by decide)) rfl
    have hskE := runsTo_skip_inactive
      { ops := p3FnOps_11, ip := 30, codeSep := cs,
        stack := encodeScriptNum (decodeScriptNum (p3KronPad8 chunk p3Zero17 (m' + 1))) :: rest,
        altStack := alt, controlStack := .cond false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      2 rfl rfl (by dsimp only; rw [p3FnOps_11_size]; omega) (by
        intro k hk
        dsimp only
        have h : p3FnOps_11[30 + k]'(by rw [p3FnOps_11_size]; omega) = p3Fn11_c0[30 + k]'(by change 30 + k < 40; omega) :=
          p3c_get_eq (by omega) _ _ _ (p3Fn11_op_c0 (30 + k) (by omega))
        rw [h]
        exact p3c_fn11_nc_30_2 ⟨k, hk⟩)
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (12 * (m' + 1) + (1 + (1 + (1 + (2 + 1)))))))))) = 12 + 12 * (m' + 1))
    apply runsTo_trans hif
    dsimp only
    apply rt_push .op0 ByteArray.empty hcfg hactT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 10 (by decide)) (by decide) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hactT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 11 (by decide)) (by decide) (by decide)
    rw [p3c_enc_17, p3c_enc_0]
    apply rt_num2bin hcfg hactT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 12 (by decide))
      (fitsNum_small 17 (by decide)) (by omega) (fitsNum_small 0 (by decide)) hpad17
    apply rt_swap hactT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 13 (by decide))
    apply runsTo_trans (runsTo_begin _ rfl hactT (p3_fn11_lt 14 (by decide)) (p3Fn11_op_c0 14 (by decide)))
    dsimp only
    apply runsTo_trans hloop
    apply rt_drop hactT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 27 (by decide))
    apply rt_bin2num hcfg hactT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 28 (by decide)) hpadSz hfitVal
    apply runsTo_trans helse
    dsimp only
    apply runsTo_trans hskE
    exact runsTo_endif _ false ctrl rfl (p3_fn11_lt 32 (by decide)) (p3Fn11_op_c0 32 (by decide)) rfl

private theorem p3_pow2_136_fits (k : Nat) (hk : k = 9 ∨ k = 10) :
    FitsNum (1 * Int.ofNat (2 ^ (k * 136))) := by
  have hle : 2 ^ (k * 136) ≤ 256 ^ 171 :=
    p3c_pow2_le_256_k 171 (by rcases hk with rfl | rfl <;> omega)
  have h256 : (256 : Nat) ^ 171 < 256 ^ 172 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hlt : 2 ^ (k * 136) < 256 ^ 172 := Nat.lt_of_le_of_lt hle h256
  have h1 : 1 * Int.ofNat (2 ^ (k * 136)) = Int.ofNat (2 ^ (k * 136)) := Int.one_mul _
  rw [h1]
  exact fitsNum_of_natAbs_lt (Int.ofNat (2 ^ (k * 136))) 172 (by decide) hlt

private theorem p3_fn11_branch_tag (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (val tag : Int) (rest : List ByteArray)
    (htag : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3)
    (hfitVal : FitsNum val) (hfitOut : FitsNum (p3KronTagVal val tag)) :
    RunsTo 20
      { ops := p3FnOps_11, ip := 45, codeSep := cs,
        stack := encodeScriptNum tag :: encodeScriptNum tag :: encodeScriptNum val :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_11, ip := 65, codeSep := cs,
        stack := encodeScriptNum (p3KronTagVal val tag) :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
  have hactTT : executionIsActive (.cond true :: .cond true :: ctrl) = true := by simp [executionIsActive, hact]
  rcases htag with rfl | rfl | rfl | rfl
  · -- tag = 0
    simp only [p3KronTagVal, BEq.rfl, ↓reduceIte]
    have hif := runsTo_if_enter
      { ops := p3FnOps_11, ip := 45, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum 0 :: encodeScriptNum val :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      _ _ rfl hact (p3_fn11_lt 45 (by decide)) (p3Fn11_op_c1 5 (by decide)) rfl
    rw [toBool_zero_false] at hif
    have hsk1 := runsTo_skip_inactive
      { ops := p3FnOps_11, ip := 46, codeSep := cs, stack := encodeScriptNum 0 :: encodeScriptNum val :: rest,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      3 rfl rfl (by dsimp only; rw [p3FnOps_11_size]; omega) (by
        intro k hk
        dsimp only
        have h : p3FnOps_11[46 + k]'(by rw [p3FnOps_11_size]; omega) = p3Fn11_c1[6 + k]'(by change 6 + k < 40; omega) :=
          p3c_get_eq (by omega) _ _ _ (p3Fn11_op_c1 (6 + k) (by omega))
        rw [h]
        exact p3c_fn11_nc_46_3 ⟨k, hk⟩)
    have hif2 := p3_skip_inactive_if
      { ops := p3FnOps_11, ip := 49, codeSep := cs, stack := encodeScriptNum 0 :: encodeScriptNum val :: rest,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      rfl rfl (p3_fn11_lt 49 (by decide)) (p3Fn11_op_c1 9 (by decide))
    have hsk2 := runsTo_skip_inactive
      { ops := p3FnOps_11, ip := 50, codeSep := cs, stack := encodeScriptNum 0 :: encodeScriptNum val :: rest,
        altStack := alt, controlStack := .cond false :: .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      2 rfl rfl (by dsimp only; rw [p3FnOps_11_size]; omega) (by
        intro k hk
        dsimp only
        have h : p3FnOps_11[50 + k]'(by rw [p3FnOps_11_size]; omega) = p3Fn11_c1[10 + k]'(by change 10 + k < 40; omega) :=
          p3c_get_eq (by omega) _ _ _ (p3Fn11_op_c1 (10 + k) (by omega))
        rw [h]
        exact p3c_fn11_nc_50_2 ⟨k, hk⟩)
    have hel2 := runsTo_else
      { ops := p3FnOps_11, ip := 52, codeSep := cs, stack := encodeScriptNum 0 :: encodeScriptNum val :: rest,
        altStack := alt, controlStack := .cond false :: .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false (.cond false :: ctrl) rfl (p3_fn11_lt 52 (by decide)) (p3Fn11_op_c1 12 (by decide)) rfl
    have hsk3 := runsTo_skip_inactive
      { ops := p3FnOps_11, ip := 53, codeSep := cs, stack := encodeScriptNum 0 :: encodeScriptNum val :: rest,
        altStack := alt, controlStack := .cond true :: .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      8 rfl (by simp [executionIsActive]) (by dsimp only; rw [p3FnOps_11_size]; omega) (by
        intro k hk
        dsimp only
        have h : p3FnOps_11[53 + k]'(by rw [p3FnOps_11_size]; omega) = p3Fn11_c1[13 + k]'(by change 13 + k < 40; omega) :=
          p3c_get_eq (by omega) _ _ _ (p3Fn11_op_c1 (13 + k) (by omega))
        rw [h]
        exact p3c_fn11_nc_53_8 ⟨k, hk⟩)
    have hend2 := runsTo_endif
      { ops := p3FnOps_11, ip := 61, codeSep := cs, stack := encodeScriptNum 0 :: encodeScriptNum val :: rest,
        altStack := alt, controlStack := .cond true :: .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true (.cond false :: ctrl) rfl (p3_fn11_lt 61 (by decide)) (p3Fn11_op_c1 21 (by decide)) rfl
    have hel1 := runsTo_else
      { ops := p3FnOps_11, ip := 62, codeSep := cs, stack := encodeScriptNum 0 :: encodeScriptNum val :: rest,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false ctrl rfl (p3_fn11_lt 62 (by decide)) (p3Fn11_op_c1 22 (by decide)) rfl
    apply rt_cast_cost (by decide : 1 + (3 + (1 + (2 + (1 + (8 + (1 + (1 + (1 + 1)))))))) = 20)
    apply runsTo_trans hif
    apply runsTo_trans hsk1
    apply runsTo_trans hif2
    apply runsTo_trans hsk2
    apply runsTo_trans hel2
    dsimp only
    apply runsTo_trans hsk3
    apply runsTo_trans hend2
    apply runsTo_trans hel1
    dsimp only
    apply rt_drop hactT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 23 (by decide))
    exact runsTo_endif _ true ctrl rfl (p3_fn11_lt 64 (by decide)) (p3Fn11_op_c1 24 (by decide)) rfl
  · -- tag = 1
    simp only [p3KronTagVal, show ((1 : Int) == 0) = false from by decide,
               show ((1 : Int) == 1) = true from by decide, Bool.false_eq_true, ↓reduceIte] at hfitOut ⊢
    have hif := runsTo_if_enter
      { ops := p3FnOps_11, ip := 45, codeSep := cs,
        stack := encodeScriptNum 1 :: encodeScriptNum 1 :: encodeScriptNum val :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      _ _ rfl hact (p3_fn11_lt 45 (by decide)) (p3Fn11_op_c1 5 (by decide)) rfl
    rw [toBool_one_true] at hif
    have hif2 := runsTo_if_enter
      { ops := p3FnOps_11, ip := 49, codeSep := cs,
        stack := encodeBool (decide ((1 : Int) = Int.ofNat 1)) :: encodeScriptNum 1 :: encodeScriptNum val :: rest,
        altStack := alt, controlStack := .cond true :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      _ _ rfl hactT (p3_fn11_lt 49 (by decide)) (p3Fn11_op_c1 9 (by decide)) rfl
    rw [show toBool (encodeBool (decide ((1 : Int) = Int.ofNat 1))) = true from by decide] at hif2
    have hel2 := runsTo_else
      { ops := p3FnOps_11, ip := 52, codeSep := cs, stack := encodeScriptNum (val + 1) :: rest,
        altStack := alt, controlStack := .cond true :: .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true (.cond true :: ctrl) rfl (p3_fn11_lt 52 (by decide)) (p3Fn11_op_c1 12 (by decide)) rfl
    have hsk2 := runsTo_skip_inactive
      { ops := p3FnOps_11, ip := 53, codeSep := cs, stack := encodeScriptNum (val + 1) :: rest,
        altStack := alt, controlStack := .cond false :: .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      8 rfl rfl (by dsimp only; rw [p3FnOps_11_size]; omega) (by
        intro k hk
        dsimp only
        have h : p3FnOps_11[53 + k]'(by rw [p3FnOps_11_size]; omega) = p3Fn11_c1[13 + k]'(by change 13 + k < 40; omega) :=
          p3c_get_eq (by omega) _ _ _ (p3Fn11_op_c1 (13 + k) (by omega))
        rw [h]
        exact p3c_fn11_nc_53_8 ⟨k, hk⟩)
    have hend2 := runsTo_endif
      { ops := p3FnOps_11, ip := 61, codeSep := cs, stack := encodeScriptNum (val + 1) :: rest,
        altStack := alt, controlStack := .cond false :: .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false (.cond true :: ctrl) rfl (p3_fn11_lt 61 (by decide)) (p3Fn11_op_c1 21 (by decide)) rfl
    have hel1 := runsTo_else
      { ops := p3FnOps_11, ip := 62, codeSep := cs, stack := encodeScriptNum (val + 1) :: rest,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true ctrl rfl (p3_fn11_lt 62 (by decide)) (p3Fn11_op_c1 22 (by decide)) rfl
    have hskE := runsTo_skip_inactive
      { ops := p3FnOps_11, ip := 63, codeSep := cs, stack := encodeScriptNum (val + 1) :: rest,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      1 rfl rfl (by dsimp only; rw [p3FnOps_11_size]; omega) (by
        intro k hk
        dsimp only
        have h : p3FnOps_11[63 + k]'(by rw [p3FnOps_11_size]; omega) = p3Fn11_c1[23 + k]'(by change 23 + k < 40; omega) :=
          p3c_get_eq (by omega) _ _ _ (p3Fn11_op_c1 (23 + k) (by omega))
        rw [h]
        exact p3c_fn11_nc_63_1 ⟨k, hk⟩)
    apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (8 + (1 + (1 + (1 + 1))))))))))) = 20)
    apply runsTo_trans hif
    dsimp only
    apply rt_dup hactT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 6 (by decide))
    apply rt_smallInt 1 hactT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 7 (by decide))
    apply rt_numEq hcfg hactT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 8 (by decide)) (fitsNum_small 1 (by decide)) (fitsNum_small 1 (by decide))
    apply runsTo_trans hif2
    dsimp only
    apply rt_drop hactTT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 10 (by decide))
    apply rt_1add hcfg hactTT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 11 (by decide)) hfitVal hfitOut
    apply runsTo_trans hel2
    dsimp only
    apply runsTo_trans hsk2
    apply runsTo_trans hend2
    apply runsTo_trans hel1
    dsimp only
    apply runsTo_trans hskE
    exact runsTo_endif _ false ctrl rfl (p3_fn11_lt 64 (by decide)) (p3Fn11_op_c1 24 (by decide)) rfl
  · -- tag = 2
    simp only [p3KronTagVal, show ((2 : Int) == 0) = false from by decide,
               show ((2 : Int) == 1) = false from by decide, Bool.false_eq_true, ↓reduceIte] at hfitOut ⊢
    have hif := runsTo_if_enter
      { ops := p3FnOps_11, ip := 45, codeSep := cs,
        stack := encodeScriptNum 2 :: encodeScriptNum 2 :: encodeScriptNum val :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      _ _ rfl hact (p3_fn11_lt 45 (by decide)) (p3Fn11_op_c1 5 (by decide)) rfl
    rw [show toBool (encodeScriptNum 2) = true from (toBool_encode_iff 2).mpr (by decide)] at hif
    have hif2 := runsTo_if_enter
      { ops := p3FnOps_11, ip := 49, codeSep := cs,
        stack := encodeBool (decide ((2 : Int) = Int.ofNat 1)) :: encodeScriptNum 2 :: encodeScriptNum val :: rest,
        altStack := alt, controlStack := .cond true :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      _ _ rfl hactT (p3_fn11_lt 49 (by decide)) (p3Fn11_op_c1 9 (by decide)) rfl
    rw [show toBool (encodeBool (decide ((2 : Int) = Int.ofNat 1))) = false from by decide] at hif2
    have hsk2 := runsTo_skip_inactive
      { ops := p3FnOps_11, ip := 50, codeSep := cs, stack := encodeScriptNum 2 :: encodeScriptNum val :: rest,
        altStack := alt, controlStack := .cond false :: .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      2 rfl rfl (by dsimp only; rw [p3FnOps_11_size]; omega) (by
        intro k hk
        dsimp only
        have h : p3FnOps_11[50 + k]'(by rw [p3FnOps_11_size]; omega) = p3Fn11_c1[10 + k]'(by change 10 + k < 40; omega) :=
          p3c_get_eq (by omega) _ _ _ (p3Fn11_op_c1 (10 + k) (by omega))
        rw [h]
        exact p3c_fn11_nc_50_2 ⟨k, hk⟩)
    have hel2 := runsTo_else
      { ops := p3FnOps_11, ip := 52, codeSep := cs, stack := encodeScriptNum 2 :: encodeScriptNum val :: rest,
        altStack := alt, controlStack := .cond false :: .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false (.cond true :: ctrl) rfl (p3_fn11_lt 52 (by decide)) (p3Fn11_op_c1 12 (by decide)) rfl
    have hend2 := runsTo_endif
      { ops := p3FnOps_11, ip := 61, codeSep := cs,
        stack := encodeScriptNum (val + 1 * Int.ofNat (2 ^ (9 * 136))) :: rest,
        altStack := alt, controlStack := .cond true :: .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true (.cond true :: ctrl) rfl (p3_fn11_lt 61 (by decide)) (p3Fn11_op_c1 21 (by decide)) rfl
    have hel1 := runsTo_else
      { ops := p3FnOps_11, ip := 62, codeSep := cs,
        stack := encodeScriptNum (val + 1 * Int.ofNat (2 ^ (9 * 136))) :: rest,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true ctrl rfl (p3_fn11_lt 62 (by decide)) (p3Fn11_op_c1 22 (by decide)) rfl
    have hskE := runsTo_skip_inactive
      { ops := p3FnOps_11, ip := 63, codeSep := cs,
        stack := encodeScriptNum (val + 1 * Int.ofNat (2 ^ (9 * 136))) :: rest,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      1 rfl rfl (by dsimp only; rw [p3FnOps_11_size]; omega) (by
        intro k hk
        dsimp only
        have h : p3FnOps_11[63 + k]'(by rw [p3FnOps_11_size]; omega) = p3Fn11_c1[23 + k]'(by change 23 + k < 40; omega) :=
          p3c_get_eq (by omega) _ _ _ (p3Fn11_op_c1 (23 + k) (by omega))
        rw [h]
        exact p3c_fn11_nc_63_1 ⟨k, hk⟩)
    apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (2 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))))))))))) = 20)
    apply runsTo_trans hif
    dsimp only
    apply rt_dup hactT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 6 (by decide))
    apply rt_smallInt 1 hactT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 7 (by decide))
    apply rt_numEq hcfg hactT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 8 (by decide)) (fitsNum_small 2 (by decide)) (fitsNum_small 1 (by decide))
    apply runsTo_trans hif2
    dsimp only
    apply runsTo_trans hsk2
    apply runsTo_trans hel2
    dsimp only
    apply rt_smallInt 7 hactTT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 13 (by decide))
    apply rt_add hcfg hactTT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 14 (by decide)) (fitsNum_small 2 (by decide)) (fitsNum_small 7 (by decide)) (fitsNum_small 9 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x00]) hcfg hactTT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 15 (by decide)) (by decide) (by decide)
    rw [p3c_enc_136]
    apply rt_mul hcfg hactTT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 16 (by decide)) (fitsNum_small 9 (by decide)) (fitsNum_small 136 (by decide)) (p3c_fits_of_bounds (by decide) (by decide))
    apply rt_smallInt 1 hactTT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 17 (by decide))
    apply rt_swap hactTT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 18 (by decide))
    rw [show Int.ofNat 9 * Int.ofNat 136 = Int.ofNat (9 * 136) from rfl]
    apply rt_lshift hcfg hactTT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 19 (by decide))
      (fitsNum_small 1 (by decide)) (p3c_fits_of_bounds (by decide) (by decide)) (by decide) (p3_pow2_136_fits 9 (Or.inl rfl))
    apply rt_add hcfg hactTT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 20 (by decide)) hfitVal (p3_pow2_136_fits 9 (Or.inl rfl))
      (by rw [show ((2 + 7 : Int) * 136).toNat = 9 * 136 from rfl] at hfitOut; exact hfitOut)
    apply runsTo_trans hend2
    apply runsTo_trans hel1
    dsimp only
    apply runsTo_trans hskE
    rw [show ((2 + 7 : Int) * 136).toNat = 9 * 136 from rfl]
    exact runsTo_endif _ false ctrl rfl (p3_fn11_lt 64 (by decide)) (p3Fn11_op_c1 24 (by decide)) rfl
  · -- tag = 3
    simp only [p3KronTagVal, show ((3 : Int) == 0) = false from by decide,
               show ((3 : Int) == 1) = false from by decide, Bool.false_eq_true, ↓reduceIte] at hfitOut ⊢
    have hif := runsTo_if_enter
      { ops := p3FnOps_11, ip := 45, codeSep := cs,
        stack := encodeScriptNum 3 :: encodeScriptNum 3 :: encodeScriptNum val :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      _ _ rfl hact (p3_fn11_lt 45 (by decide)) (p3Fn11_op_c1 5 (by decide)) rfl
    rw [show toBool (encodeScriptNum 3) = true from (toBool_encode_iff 3).mpr (by decide)] at hif
    have hif2 := runsTo_if_enter
      { ops := p3FnOps_11, ip := 49, codeSep := cs,
        stack := encodeBool (decide ((3 : Int) = Int.ofNat 1)) :: encodeScriptNum 3 :: encodeScriptNum val :: rest,
        altStack := alt, controlStack := .cond true :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      _ _ rfl hactT (p3_fn11_lt 49 (by decide)) (p3Fn11_op_c1 9 (by decide)) rfl
    rw [show toBool (encodeBool (decide ((3 : Int) = Int.ofNat 1))) = false from by decide] at hif2
    have hsk2 := runsTo_skip_inactive
      { ops := p3FnOps_11, ip := 50, codeSep := cs, stack := encodeScriptNum 3 :: encodeScriptNum val :: rest,
        altStack := alt, controlStack := .cond false :: .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      2 rfl rfl (by dsimp only; rw [p3FnOps_11_size]; omega) (by
        intro k hk
        dsimp only
        have h : p3FnOps_11[50 + k]'(by rw [p3FnOps_11_size]; omega) = p3Fn11_c1[10 + k]'(by change 10 + k < 40; omega) :=
          p3c_get_eq (by omega) _ _ _ (p3Fn11_op_c1 (10 + k) (by omega))
        rw [h]
        exact p3c_fn11_nc_50_2 ⟨k, hk⟩)
    have hel2 := runsTo_else
      { ops := p3FnOps_11, ip := 52, codeSep := cs, stack := encodeScriptNum 3 :: encodeScriptNum val :: rest,
        altStack := alt, controlStack := .cond false :: .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false (.cond true :: ctrl) rfl (p3_fn11_lt 52 (by decide)) (p3Fn11_op_c1 12 (by decide)) rfl
    have hend2 := runsTo_endif
      { ops := p3FnOps_11, ip := 61, codeSep := cs,
        stack := encodeScriptNum (val + 1 * Int.ofNat (2 ^ (10 * 136))) :: rest,
        altStack := alt, controlStack := .cond true :: .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true (.cond true :: ctrl) rfl (p3_fn11_lt 61 (by decide)) (p3Fn11_op_c1 21 (by decide)) rfl
    have hel1 := runsTo_else
      { ops := p3FnOps_11, ip := 62, codeSep := cs,
        stack := encodeScriptNum (val + 1 * Int.ofNat (2 ^ (10 * 136))) :: rest,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true ctrl rfl (p3_fn11_lt 62 (by decide)) (p3Fn11_op_c1 22 (by decide)) rfl
    have hskE := runsTo_skip_inactive
      { ops := p3FnOps_11, ip := 63, codeSep := cs,
        stack := encodeScriptNum (val + 1 * Int.ofNat (2 ^ (10 * 136))) :: rest,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      1 rfl rfl (by dsimp only; rw [p3FnOps_11_size]; omega) (by
        intro k hk
        dsimp only
        have h : p3FnOps_11[63 + k]'(by rw [p3FnOps_11_size]; omega) = p3Fn11_c1[23 + k]'(by change 23 + k < 40; omega) :=
          p3c_get_eq (by omega) _ _ _ (p3Fn11_op_c1 (23 + k) (by omega))
        rw [h]
        exact p3c_fn11_nc_63_1 ⟨k, hk⟩)
    apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (2 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))))))))))) = 20)
    apply runsTo_trans hif
    dsimp only
    apply rt_dup hactT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 6 (by decide))
    apply rt_smallInt 1 hactT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 7 (by decide))
    apply rt_numEq hcfg hactT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 8 (by decide)) (fitsNum_small 3 (by decide)) (fitsNum_small 1 (by decide))
    apply runsTo_trans hif2
    dsimp only
    apply runsTo_trans hsk2
    apply runsTo_trans hel2
    dsimp only
    apply rt_smallInt 7 hactTT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 13 (by decide))
    apply rt_add hcfg hactTT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 14 (by decide)) (fitsNum_small 3 (by decide)) (fitsNum_small 7 (by decide)) (fitsNum_small 10 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x00]) hcfg hactTT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 15 (by decide)) (by decide) (by decide)
    rw [p3c_enc_136]
    apply rt_mul hcfg hactTT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 16 (by decide)) (fitsNum_small 10 (by decide)) (fitsNum_small 136 (by decide)) (p3c_fits_of_bounds (by decide) (by decide))
    apply rt_smallInt 1 hactTT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 17 (by decide))
    apply rt_swap hactTT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 18 (by decide))
    rw [show Int.ofNat 10 * Int.ofNat 136 = Int.ofNat (10 * 136) from rfl]
    apply rt_lshift hcfg hactTT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 19 (by decide))
      (fitsNum_small 1 (by decide)) (p3c_fits_of_bounds (by decide) (by decide)) (by decide) (p3_pow2_136_fits 10 (Or.inr rfl))
    apply rt_add hcfg hactTT (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 20 (by decide)) hfitVal (p3_pow2_136_fits 10 (Or.inr rfl))
      (by rw [show ((3 + 7 : Int) * 136).toNat = 10 * 136 from rfl] at hfitOut; exact hfitOut)
    apply runsTo_trans hend2
    apply runsTo_trans hel1
    dsimp only
    apply runsTo_trans hskE
    rw [show ((3 + 7 : Int) * 136).toNat = 10 * 136 from rfl]
    exact runsTo_endif _ false ctrl rfl (p3_fn11_lt 64 (by decide)) (p3Fn11_op_c1 24 (by decide)) rfl

/-- **Certified `fn[11]` (`id=0x29`, 93 ops):** Kronecker base-2^136 sparse/dense EF3 accumulator. -/
theorem cert_p3_fn11 :
    FnSpec p3FnOps_11 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a c : P3EF3) (bits : Int) (blob : ByteArray) (m : Nat) (r : List ByteArray),
        1 + 8 * m ≤ blob.size ∧
        decodeScriptNum (blob.extract 0 1) = Int.ofNat (8 * m) ∧
        17 + 17 * m ≤ 10000 ∧
        0 ≤ bits ∧ FitsNum bits ∧ FitsNum (Int.fdiv bits 4) ∧
        FitsNum a.c0 ∧ FitsNum a.c1 ∧ FitsNum a.c2 ∧
        FitsNum c.c0 ∧ FitsNum c.c1 ∧ FitsNum c.c2 ∧
        (let after1 := blob.extract 1 blob.size
         let chunk := after1.extract 0 (8 * m)
         let blobRem := after1.extract (8 * m) after1.size
         let val := p3KronBaseVal chunk m
         let val2 := p3KronTagVal val (Int.tmod bits 4)
         FitsNum val ∧ FitsNum val2 ∧
         FitsNum (a.c2 * val2) ∧ FitsNum (a.c1 * val2) ∧ FitsNum (a.c0 * val2) ∧
         FitsNum (a.c2 * val2 + c.c2) ∧ FitsNum (a.c1 * val2 + c.c1) ∧ FitsNum (a.c0 * val2 + c.c0) ∧
         cost = p3Fn11Cost m ∧
         sin = pushP3EF3 a (encodeScriptNum bits :: pushP3EF3 c (blob :: r)) ∧
         sout = encodeScriptNum (Int.fdiv bits 4) ::
                encodeScriptNum (a.c2 * val2 + c.c2) ::
                encodeScriptNum (a.c1 * val2 + c.c1) ::
                encodeScriptNum (a.c0 * val2 + c.c0) :: blobRem :: r)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, a, c, bits, blob, m, r,
    hblSz, hlenDec, hmMax, hbits0, hfitBits, hfitBitsDiv,
    hfa0, hfa1, hfa2, hfc0, hfc1, hfc2,
    hfitVal, hfitVal2, hfm2, hfm1, hfm0, hfadd2, hfadd1, hfadd0, rfl, rfl, rfl⟩
  let after1 := blob.extract 1 blob.size
  let chunk := after1.extract 0 (8 * m)
  let blobRem := after1.extract (8 * m) after1.size
  let val := p3KronBaseVal chunk m
  let tag := Int.tmod bits 4
  let val2 := p3KronTagVal val tag
  have h1le : 1 ≤ blob.size := by omega
  have hafter1Sz : after1.size = blob.size - 1 := by
    have := ba_size_extract blob 1 blob.size h1le
    change (blob.extract 1 blob.size).size = blob.size - 1; omega
  have h8mle : 8 * m ≤ after1.size := by omega
  have hchunkSz : chunk.size = 8 * m := by
    have := ba_size_extract after1 0 (8 * m) (Nat.zero_le _)
    change (after1.extract 0 (8 * m)).size = 8 * m; omega
  have hlen1Sz : (blob.extract 0 1).data.size = 1 := by
    have := ba_size_extract blob 0 1 (by decide)
    change (blob.extract 0 1).size = 1; omega
  have hfitLen : FitsNum (Int.ofNat (8 * m)) := p3c_fits_nat (8 * m) (by omega)
  have htagRange : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 := by
    have h0 : 0 ≤ tag := Int.tmod_nonneg (b := 4) hbits0
    have hlt : tag < 4 := Int.tmod_lt_of_pos bits (by omega : (0 : Int) < 4)
    omega
  have hfitTag : FitsNum tag := by
    rcases htagRange with h | h | h | h <;> rw [h] <;> exact fitsNum_small _ (by decide)
  have hbrM := p3_fn11_branch_m tx idx cfg hcfg fnOut altOut cs ctrl hact m chunk
    (blobRem :: pushP3EF3 a (encodeScriptNum bits :: pushP3EF3 c r)) hchunkSz hmMax hfitVal
  have hbrT := p3_fn11_branch_tag tx idx cfg hcfg fnOut altOut cs ctrl hact val tag
    (encodeScriptNum (Int.fdiv bits 4) :: blobRem :: pushP3EF3 a (pushP3EF3 c r))
    htagRange hfitVal hfitVal2
  have hcostEq :
      1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
      ((if m == 0 then 24 else 12 + 12 * m) +
       (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
        (20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
         (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
          (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))))))))))))) =
      p3Fn11Cost m := by
    unfold p3Fn11Cost; cases m <;> simp <;> omega
  apply rt_cast_cost hcostEq
  -- ip 0..8
  apply rt_smallInt 7 hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 0 (by decide))
  apply rt_roll hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 1 (by decide)) (fitsNum_small 7 (by decide)) rfl
  apply rt_smallInt 1 hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 2 (by decide))
  apply rt_split hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 3 (by decide)) (fitsNum_small 1 (by decide)) h1le
  apply rt_swap hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 4 (by decide))
  apply rt_bin2num hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 5 (by decide)) (by omega) (by rw [hlenDec]; exact hfitLen)
  rw [hlenDec]
  apply rt_split hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 6 (by decide)) hfitLen h8mle
  apply rt_swap hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 7 (by decide))
  apply rt_size hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 8 (by decide))
  -- ip 9..33
  apply runsTo_trans hbrM
  -- ip 33..44
  apply rt_smallInt 5 hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 33 (by decide))
  apply rt_roll hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 34 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_dup hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 35 (by decide))
  apply rt_smallInt 4 hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 36 (by decide))
  apply rt_mod hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 37 (by decide)) hfitBits (fitsNum_small 4 (by decide)) (by decide) hfitTag
  apply rt_swap hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 38 (by decide))
  apply rt_smallInt 2 hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c0 39 (by decide))
  apply rt_rshift hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 0 (by decide)) hfitBits (fitsNum_small 2 (by decide)) hbits0 hfitBitsDiv
  apply rt_swap hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 1 (by decide))
  apply rt_rot hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 2 (by decide))
  apply rt_swap hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 3 (by decide))
  apply rt_dup hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 4 (by decide))
  -- ip 45..65
  apply runsTo_trans hbrT
  -- ip 65..92
  apply rt_smallInt 5 hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 25 (by decide))
  apply rt_roll hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 26 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_over hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 27 (by decide))
  apply rt_mul hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 28 (by decide)) hfa0 hfitVal2 hfm0
  apply rt_smallInt 8 hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 29 (by decide))
  apply rt_roll hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 30 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_add hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 31 (by decide)) hfm0 hfc0 hfadd0
  apply rt_smallInt 5 hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 32 (by decide))
  apply rt_roll hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 33 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 2 hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 34 (by decide))
  apply rt_pick hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 35 (by decide)) (fitsNum_small 2 (by decide)) (item := encodeScriptNum val2) rfl
  apply rt_mul hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 36 (by decide)) hfa1 hfitVal2 hfm1
  apply rt_smallInt 7 hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 37 (by decide))
  apply rt_roll hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 38 (by decide)) (fitsNum_small 7 (by decide)) rfl
  apply rt_add hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c1 39 (by decide)) hfm1 hfc1 hfadd1
  apply rt_smallInt 5 hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c2 0 (by decide))
  apply rt_roll hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c2 1 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 3 hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c2 2 (by decide))
  apply rt_pick hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c2 3 (by decide)) (fitsNum_small 3 (by decide)) (item := encodeScriptNum val2) rfl
  apply rt_mul hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c2 4 (by decide)) hfa2 hfitVal2 hfm2
  apply rt_smallInt 6 hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c2 5 (by decide))
  apply rt_roll hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c2 6 (by decide)) (fitsNum_small 6 (by decide)) rfl
  apply rt_add hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c2 7 (by decide)) hfm2 hfc2 hfadd2
  apply rt_smallInt 3 hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c2 8 (by decide))
  apply rt_roll hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c2 9 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_drop hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c2 10 (by decide))
  apply rt_smallInt 3 hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c2 11 (by decide))
  apply rt_roll hcfg hact (p3_fn11_lt _ (by decide)) (p3Fn11_op_c2 12 (by decide)) (fitsNum_small 3 (by decide)) rfl
  exact runsTo_refl _

/-! ## `fn[9]` (`0x49`, 97 ops): Lagrange-Basis Butterfly + 2× Kronecker Fold Step -/

/-- Step multiplier `0x3fffffffc000` (`70368744161280`) used in `fn[9]`. -/
def p3Fn9StepG : Int := 70368744161280

private theorem p3_fn9_stepG_enc :
    ByteArray.mk #[0x00, 0xc0, 0xff, 0xff, 0xff, 0x3f] = encodeScriptNum p3Fn9StepG :=
  (encodeScriptNum_of_pos_bytes 70368744161280 [0x00, 0xc0, 0xff, 0xff, 0xff, 0x3f] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem p3_fn9_stepG_canon : FpCanon p3Fn9StepG :=
  ⟨by unfold p3Fn9StepG; decide, by unfold p3Fn9StepG P pGoldilocks; decide⟩

private theorem p3_fn9_cost_eq (x y : Nat) :
    1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 63) +
    (1 + (1 + (1 + ((1 + 22) +
    (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 21) +
    (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 33) +
    (1 + (1 + (1 + (1 + ((1 + 3) +
    (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + x) +
    (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + y) +
    (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) =
    239 + x + y := by simp only [Nat.add_zero, Nat.add_assoc]; omega

/-- **Certified `fn[9]` (`id=0x49`, 97 ops):** Computes `t = g * (a * b)`, `a + t`, `a - t`,
    advances `g := g * p3Fn9StepG`, folds `(a - t)` and `(a + t)` via two `fn[11]` calls, and decrements `cnt`. -/
theorem cert_p3_fn9 :
    FnSpec p3FnOps_9 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (cnt bits1 bits2 g : Int) (a b c : P3EF3) (blob : ByteArray) (m1 m2 : Nat) (r : List ByteArray),
        FitsNum cnt ∧ FitsNum (cnt - 1) ∧ FpCanon g ∧
        a.canonical ∧ b.canonical ∧
        FitsNum c.c0 ∧ FitsNum c.c1 ∧ FitsNum c.c2 ∧
        0 ≤ bits1 ∧ FitsNum bits1 ∧ FitsNum (Int.fdiv bits1 4) ∧
        0 ≤ bits2 ∧ FitsNum bits2 ∧ FitsNum (Int.fdiv bits2 4) ∧
        (let e2 := P3EF3.scale (P3EF3.mul a b) g
         let e3 := P3EF3.add a e2
         let e4 := P3EF3.sub a e2
         let af1 := blob.extract 1 blob.size
         let ch1 := af1.extract 0 (8 * m1)
         let bl1 := af1.extract (8 * m1) af1.size
         let v1 := p3KronBaseVal ch1 m1
         let v1' := p3KronTagVal v1 (Int.tmod bits1 4)
         let c1 : P3EF3 := ⟨e4.c0 * v1' + c.c0, e4.c1 * v1' + c.c1, e4.c2 * v1' + c.c2⟩
         let af2 := bl1.extract 1 bl1.size
         let ch2 := af2.extract 0 (8 * m2)
         let bl2 := af2.extract (8 * m2) af2.size
         let v2 := p3KronBaseVal ch2 m2
         let v2' := p3KronTagVal v2 (Int.tmod bits2 4)
         let c2 : P3EF3 := ⟨e3.c0 * v2' + c1.c0, e3.c1 * v2' + c1.c1, e3.c2 * v2' + c1.c2⟩
         1 + 8 * m1 ≤ blob.size ∧ decodeScriptNum (blob.extract 0 1) = Int.ofNat (8 * m1) ∧ 17 + 17 * m1 ≤ 10000 ∧
         FitsNum v1 ∧ FitsNum v1' ∧
         FitsNum (e4.c2 * v1') ∧ FitsNum (e4.c1 * v1') ∧ FitsNum (e4.c0 * v1') ∧
         FitsNum c1.c2 ∧ FitsNum c1.c1 ∧ FitsNum c1.c0 ∧
         1 + 8 * m2 ≤ bl1.size ∧ decodeScriptNum (bl1.extract 0 1) = Int.ofNat (8 * m2) ∧ 17 + 17 * m2 ≤ 10000 ∧
         FitsNum v2 ∧ FitsNum v2' ∧
         FitsNum (e3.c2 * v2') ∧ FitsNum (e3.c1 * v2') ∧ FitsNum (e3.c0 * v2') ∧
         FitsNum c2.c2 ∧ FitsNum c2.c1 ∧ FitsNum c2.c0 ∧
         cost = 239 + p3Fn11Cost m1 + p3Fn11Cost m2 ∧
         sin = encodeScriptNum cnt :: encodeScriptNum bits1 :: encodeScriptNum bits2 :: encodeScriptNum g ::
               pushP3EF3 c (blob :: pushP3EF3 b (pushP3EF3 a r)) ∧
         sout = encodeScriptNum (cnt - 1) :: encodeScriptNum (Int.fdiv bits1 4) ::
                encodeScriptNum (Int.fdiv bits2 4) :: encodeScriptNum (fpMul g p3Fn9StepG) ::
                pushP3EF3 c2 (bl2 :: pushP3EF3 b r))) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, cnt, bits1, bits2, g, a, b, c, blob, m1, m2, r,
    hfcnt, hfcnt1, hg, ha, hb, hfc0, hfc1, hfc2,
    hb10, hfb1, hfb1d, hb20, hfb2, hfb2d,
    hbl1Sz, hlen1, hm1Max, hfv1, hfv1', hfm12, hfm11, hfm10, hfc12, hfc11, hfc10,
    hbl2Sz, hlen2, hm2Max, hfv2, hfv2', hfm22, hfm21, hfm20, hfc22, hfc21, hfc20,
    rfl, rfl, rfl⟩
  dsimp only at hbl1Sz hlen1 hm1Max hfv1 hfv1' hfm12 hfm11 hfm10 hfc12 hfc11 hfc10 hbl2Sz hlen2 hm2Max hfv2 hfv2' hfm22 hfm21 hfm20 hfc22 hfc21 hfc20 ⊢
  generalize he1Eq : P3EF3.mul a b = e1 at hfm12 hfm11 hfm10 hfc12 hfc11 hfc10 hfm22 hfm21 hfm20 hfc22 hfc21 hfc20 ⊢
  have he1c : e1.canonical := he1Eq ▸ p3c_ef3_mul_canon
  have he2c : (P3EF3.scale e1 g).canonical := p3c_ef3_scale_canon
  have he3c : (P3EF3.add a (P3EF3.scale e1 g)).canonical := p3c_ef3_add_canon
  have he4c : (P3EF3.sub a (P3EF3.scale e1 g)).canonical := p3c_ef3_sub_canon
  have hcostEq := p3_fn9_cost_eq (p3Fn11Cost m1) (p3Fn11Cost m2)
  apply rt_cast_cost hcostEq
  -- ip 0..13: pick a, b, invoke fn[12] (mul)
  apply rt_smallInt 13 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 0 (by decide))
  apply rt_pick hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 1 (by decide)) (fitsNum_small 13 (by decide)) (item := encodeScriptNum a.c0) rfl
  apply rt_smallInt 13 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 2 (by decide))
  apply rt_pick hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 3 (by decide)) (fitsNum_small 13 (by decide)) (item := encodeScriptNum a.c1) rfl
  apply rt_smallInt 13 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 4 (by decide))
  apply rt_pick hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 5 (by decide)) (fitsNum_small 13 (by decide)) (item := encodeScriptNum a.c2) rfl
  apply rt_smallInt 13 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 6 (by decide))
  apply rt_pick hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 7 (by decide)) (fitsNum_small 13 (by decide)) (item := encodeScriptNum b.c0) rfl
  apply rt_smallInt 13 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 8 (by decide))
  apply rt_pick hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 9 (by decide)) (fitsNum_small 13 (by decide)) (item := encodeScriptNum b.c1) rfl
  apply rt_smallInt 13 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 10 (by decide))
  apply rt_pick hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 11 (by decide)) (fitsNum_small 13 (by decide)) (item := encodeScriptNum b.c2) rfl
  apply rt_smallInt 1 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 12 (by decide))
  rw [p3c_enc_1]
  apply rt_invoke cert_p3_fn12 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 13 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
    ⟨hcfg, rfl, rfl, rfl, a, b, _, ha, hb, rfl, rfl⟩
  rw [he1Eq]
  -- ip 14..17: pick g, invoke fn[101] (scale)
  apply rt_smallInt 6 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 14 (by decide))
  apply rt_pick hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 15 (by decide)) (fitsNum_small 6 (by decide)) (item := encodeScriptNum g) rfl
  apply rt_smallInt 9 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 16 (by decide))
  rw [p3c_enc_9]
  have ⟨hs0, hs1, hs2, hsn0, hsn1, hsn2⟩ := p3c_scale_fits he1c hg
  have ⟨hfe10, hfe11, hfe12⟩ := p3c_ef3_fits he1c
  apply rt_invoke cert_p3_fn101 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 17 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_101) decode_p3FnBody_101
    ⟨hcfg, htbl, rfl, rfl, rfl, e1, g, _, hfe10, hfe11, hfe12, p3c_canon_fits hg, hs0, hs1, hs2, hsn0, hsn1, hsn2, rfl, rfl⟩
  -- ip 18..31: pick a, pick e2, invoke fn[21] (add)
  apply rt_smallInt 16 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 18 (by decide))
  apply rt_pick hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 19 (by decide)) (fitsNum_small 16 (by decide)) (item := encodeScriptNum a.c0) rfl
  apply rt_smallInt 16 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 20 (by decide))
  apply rt_pick hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 21 (by decide)) (fitsNum_small 16 (by decide)) (item := encodeScriptNum a.c1) rfl
  apply rt_smallInt 16 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 22 (by decide))
  apply rt_pick hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 23 (by decide)) (fitsNum_small 16 (by decide)) (item := encodeScriptNum a.c2) rfl
  apply rt_smallInt 5 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 24 (by decide))
  apply rt_pick hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 25 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum (P3EF3.scale e1 g).c0) rfl
  apply rt_smallInt 5 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 26 (by decide))
  apply rt_pick hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 27 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum (P3EF3.scale e1 g).c1) rfl
  apply rt_smallInt 5 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 28 (by decide))
  apply rt_pick hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 29 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum (P3EF3.scale e1 g).c2) rfl
  apply rt_smallInt 16 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 30 (by decide))
  rw [p3c_enc_16]
  have ⟨hfa0, hfa1, hfa2⟩ := p3c_ef3_fits ha
  have ⟨hfe20, hfe21, hfe22⟩ := p3c_ef3_fits he2c
  have ⟨had0, had1, had2, hadn0, hadn1, hadn2⟩ := p3c_add_fits ha he2c
  apply rt_invoke cert_p3_fn21 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 31 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_21) decode_p3FnBody_21
    ⟨hcfg, rfl, rfl, rfl, a, P3EF3.scale e1 g, _, hfa0, hfa1, hfa2, hfe20, hfe21, hfe22, had0, had1, had2, hadn0, hadn1, hadn2, rfl, rfl⟩
  -- ip 32..45: roll a (depth 19), roll e2 (depth 8), invoke fn[54] (sub)
  apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 32 (by decide)) (by decide) (by decide)
  rw [p3c_enc_19]
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 33 (by decide)) (fitsNum_small 19 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 34 (by decide)) (by decide) (by decide)
  rw [p3c_enc_19]
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 35 (by decide)) (fitsNum_small 19 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 36 (by decide)) (by decide) (by decide)
  rw [p3c_enc_19]
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 37 (by decide)) (fitsNum_small 19 (by decide)) rfl
  apply rt_smallInt 8 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 38 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c0 39 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_smallInt 8 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 0 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 1 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_smallInt 8 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 2 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 3 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_push (.direct 1) p3FnId_54 hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 4 (by decide)) (by decide) (by decide)
  have ⟨hsb0, hsb0p, hsb0n, hsb1, hsb1p, hsb1n, hsb2, hsb2p, hsb2n⟩ := p3c_sub_fits ha he2c
  apply rt_invoke cert_p3_fn54 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 5 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_54) decode_p3FnBody_54
    ⟨hcfg, htbl, rfl, rfl, rfl, a, P3EF3.scale e1 g, _, hfa0, hfa1, hfa2, hfe20, hfe21, hfe22,
     hsb0, hsb0p, hsb0n, hsb1, hsb1p, hsb1n, hsb2, hsb2p, hsb2n, rfl, rfl⟩
  -- ip 46..50: roll g, mul by p3Fn9StepG
  apply rt_smallInt 9 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 6 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 7 (by decide)) (fitsNum_small 9 (by decide)) rfl
  apply rt_push (.direct 6) (ByteArray.mk #[0x00, 0xc0, 0xff, 0xff, 0xff, 0x3f]) hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 8 (by decide)) (by decide) (by decide)
  rw [p3_fn9_stepG_enc]
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 9 (by decide)) (by decide) (by decide)
  have hmg := p3c_mul_canon_fits hg p3_fn9_stepG_canon
  apply rt_invoke cert_p3_fn74 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 10 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, g, p3Fn9StepG, _, p3c_canon_fits hg, p3c_canon_fits p3_fn9_stepG_canon, hmg.1, hmg.2, rfl, rfl⟩
  -- ip 51..68: arrange & invoke fn[11] #1 on e4
  apply rt_smallInt 13 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 11 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 12 (by decide)) (fitsNum_small 13 (by decide)) rfl
  apply rt_smallInt 13 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 13 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 14 (by decide)) (fitsNum_small 13 (by decide)) rfl
  apply rt_smallInt 13 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 15 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 16 (by decide)) (fitsNum_small 13 (by decide)) rfl
  apply rt_smallInt 13 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 17 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 18 (by decide)) (fitsNum_small 13 (by decide)) rfl
  apply rt_smallInt 12 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 19 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 20 (by decide)) (fitsNum_small 12 (by decide)) rfl
  apply rt_smallInt 8 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 21 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 22 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_smallInt 8 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 23 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 24 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_smallInt 8 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 25 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 26 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_push (.direct 1) p3FnId_11 hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 27 (by decide)) (by decide) (by decide)
  have ⟨hfe40, hfe41, hfe42⟩ := p3c_ef3_fits he4c
  apply rt_invoke cert_p3_fn11 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 28 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_11) decode_p3FnBody_11
    ⟨hcfg, rfl, rfl, P3EF3.sub a (P3EF3.scale e1 g), c, bits1, blob, m1, _,
     hbl1Sz, hlen1, hm1Max, hb10, hfb1, hfb1d, hfe40, hfe41, hfe42, hfc0, hfc1, hfc2,
     hfv1, hfv1', hfm12, hfm11, hfm10, hfc12, hfc11, hfc10, rfl, rfl, rfl⟩
  -- ip 69..86: arrange & invoke fn[11] #2 on e3
  apply rt_smallInt 4 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 29 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 30 (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_smallInt 4 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 31 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 32 (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_smallInt 4 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 33 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 34 (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_smallInt 4 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 35 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 36 (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_smallInt 10 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 37 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 38 (by decide)) (fitsNum_small 10 (by decide)) rfl
  apply rt_smallInt 9 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c1 39 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c2 0 (by decide)) (fitsNum_small 9 (by decide)) rfl
  apply rt_smallInt 9 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c2 1 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c2 2 (by decide)) (fitsNum_small 9 (by decide)) rfl
  apply rt_smallInt 9 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c2 3 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c2 4 (by decide)) (fitsNum_small 9 (by decide)) rfl
  apply rt_push (.direct 1) p3FnId_11 hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c2 5 (by decide)) (by decide) (by decide)
  have ⟨hfe30, hfe31, hfe32⟩ := p3c_ef3_fits he3c
  apply rt_invoke cert_p3_fn11 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c2 6 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_11) decode_p3FnBody_11
    ⟨hcfg, rfl, rfl, P3EF3.add a (P3EF3.scale e1 g),
     ⟨(P3EF3.sub a (P3EF3.scale e1 g)).c0 * p3KronTagVal (p3KronBaseVal ((blob.extract 1 blob.size).extract 0 (8 * m1)) m1) (Int.tmod bits1 4) + c.c0,
      (P3EF3.sub a (P3EF3.scale e1 g)).c1 * p3KronTagVal (p3KronBaseVal ((blob.extract 1 blob.size).extract 0 (8 * m1)) m1) (Int.tmod bits1 4) + c.c1,
      (P3EF3.sub a (P3EF3.scale e1 g)).c2 * p3KronTagVal (p3KronBaseVal ((blob.extract 1 blob.size).extract 0 (8 * m1)) m1) (Int.tmod bits1 4) + c.c2⟩,
     bits2, (blob.extract 1 blob.size).extract (8 * m1) (blob.extract 1 blob.size).size, m2, _,
     hbl2Sz, hlen2, hm2Max, hb20, hfb2, hfb2d, hfe30, hfe31, hfe32, hfc10, hfc11, hfc12,
     hfv2, hfv2', hfm22, hfm21, hfm20, hfc22, hfc21, hfc20, rfl, rfl, rfl⟩
  -- ip 87..96: decrement cnt and reorder top
  apply rt_smallInt 7 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c2 7 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c2 8 (by decide)) (fitsNum_small 7 (by decide)) rfl
  apply rt_1sub hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c2 9 (by decide)) hfcnt hfcnt1
  apply rt_smallInt 7 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c2 10 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c2 11 (by decide)) (fitsNum_small 7 (by decide)) rfl
  apply rt_rot hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c2 12 (by decide))
  apply rt_smallInt 7 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c2 13 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c2 14 (by decide)) (fitsNum_small 7 (by decide)) rfl
  apply rt_smallInt 3 hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c2 15 (by decide))
  apply rt_roll hcfg hact (p3_fn9_lt _ (by decide)) (p3Fn9_op_c2 16 (by decide)) (fitsNum_small 3 (by decide)) rfl
  exact runsTo_refl _

/-! ## `fn[6]` (`0x4c`, 112 ops): Quotient Chunk Unpack + EF3 Weighted Accumulator Step -/

/-- Step multiplier `0x00ffffffff00` (`1099511627520`) used in `fn[6]`. -/
def p3Fn6StepG : Int := 1099511627520

private theorem p3_fn6_stepG_enc :
    ByteArray.mk #[0x00, 0xff, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum p3Fn6StepG :=
  (encodeScriptNum_of_pos_bytes 1099511627520 [0x00, 0xff, 0xff, 0xff, 0xff] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem p3_fn6_stepG_canon : FpCanon p3Fn6StepG :=
  ⟨by unfold p3Fn6StepG; decide, by unfold p3Fn6StepG P pGoldilocks; decide⟩

/-- 9-limb u64 unpack helper for `p3UnpackU64Push bs 9 r` (using recursive `b0..b8` slices). -/
private def p3Fn6Limb (b : ByteArray) : Int :=
  decodeScriptNum (b.extract 0 8 ++ ByteArray.mk #[0])

private theorem p3c_decodeNatLE_lt (l : List UInt8) : decodeNatLE l < 256 ^ l.length := by
  induction l with
  | nil => simp [decodeNatLE]
  | cons b bs ih =>
    simp only [decodeNatLE, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toNat_lt
    omega

private theorem p3c_ofNat_pow (a n : Nat) : Int.ofNat (a ^ n) = (Int.ofNat a) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Int.pow_succ, ← ih]
    rfl

private theorem p3_fn6_limb_bounds (b : ByteArray) (hsz : 8 ≤ b.size) :
    0 ≤ p3Fn6Limb b ∧ p3Fn6Limb b < (256 : Int) ^ 8 := by
  have h8 : (b.extract 0 8).data.toList.length = 8 := by
    have := ba_size_extract b 0 8 (by decide)
    change (b.extract 0 8).size = 8; omega
  have heq : p3Fn6Limb b = Int.ofNat (decodeNatLE (b.extract 0 8).data.toList) :=
    decodeScriptNum_append_zero (b.extract 0 8)
  have hlt := p3c_decodeNatLE_lt (b.extract 0 8).data.toList
  rw [h8] at hlt
  rw [heq]
  refine ⟨Int.natCast_nonneg _, ?_⟩
  rw [show (256 : Int) ^ 8 = Int.ofNat (256 ^ 8) from (p3c_ofNat_pow 256 8).symm]
  exact Int.ofNat_lt.mpr hlt

private theorem p3c_fits_of_lt_k_256_8 {x : Int} (h0 : 0 ≤ x) (hlt : x < 10 * (256 : Int) ^ 8) :
    FitsNum x := by
  have h10 : 10 * (256 : Int) ^ 8 < (256 : Int) ^ 10 := by decide
  exact fitsNum_of_nonneg_lt h0 (Int.lt_trans hlt h10) (by decide)

/-- Unpacked 9-u64 quotient evaluation triple from 72-byte block `bs0`. -/
def p3Fn6EvalTriple (bs0 : ByteArray) : P3EF3 :=
  let b1 := bs0.extract 8 bs0.size
  let b2 := b1.extract 8 b1.size
  let b3 := b2.extract 8 b2.size
  let b4 := b3.extract 8 b3.size
  let b5 := b4.extract 8 b4.size
  let b6 := b5.extract 8 b5.size
  let b7 := b6.extract 8 b6.size
  let b8 := b7.extract 8 b7.size
  let u0 := p3Fn6Limb bs0
  let u1 := p3Fn6Limb b1
  let u2 := p3Fn6Limb b2
  let u3 := p3Fn6Limb b3
  let u4 := p3Fn6Limb b4
  let u5 := p3Fn6Limb b5
  let u6 := p3Fn6Limb b6
  let u7 := p3Fn6Limb b7
  let u8 := p3Fn6Limb b8
  ⟨fpAdd (u0 + u5) u7,
   ((u1 + (u3 + u5)) + (u8 + u7)) % P,
   ((u2 + u4) + (u6 + u8)) % P⟩

/-- Next buffer slice in `fn[6]`: consumes 72B chunk and skips an additional 72B stride if non-empty. -/
def p3Fn6NextBuf (bs : ByteArray) : ByteArray :=
  let tail := bs.extract 72 bs.size
  if tail.size == 0 then tail else tail.extract 72 tail.size

private theorem p3_unpackU64Push_9_gen (b0 : ByteArray) (r : List ByteArray) :
    let b1 := b0.extract 8 b0.size
    let b2 := b1.extract 8 b1.size
    let b3 := b2.extract 8 b2.size
    let b4 := b3.extract 8 b3.size
    let b5 := b4.extract 8 b4.size
    let b6 := b5.extract 8 b5.size
    let b7 := b6.extract 8 b6.size
    let b8 := b7.extract 8 b7.size
    p3UnpackU64Push b0 9 r =
      encodeScriptNum (p3Fn6Limb b8) :: encodeScriptNum (p3Fn6Limb b7) :: encodeScriptNum (p3Fn6Limb b6) ::
      encodeScriptNum (p3Fn6Limb b5) :: encodeScriptNum (p3Fn6Limb b4) :: encodeScriptNum (p3Fn6Limb b3) ::
      encodeScriptNum (p3Fn6Limb b2) :: encodeScriptNum (p3Fn6Limb b1) :: encodeScriptNum (p3Fn6Limb b0) :: r := by
  let b1 := b0.extract 8 b0.size
  let b2 := b1.extract 8 b1.size
  let b3 := b2.extract 8 b2.size
  let b4 := b3.extract 8 b3.size
  let b5 := b4.extract 8 b4.size
  let b6 := b5.extract 8 b5.size
  let b7 := b6.extract 8 b6.size
  let b8 := b7.extract 8 b7.size
  let b9 := b8.extract 8 b8.size
  let v0 := encodeScriptNum (decodeScriptNum (b0.extract 0 8 ++ ByteArray.mk #[0]))
  let v1 := encodeScriptNum (decodeScriptNum (b1.extract 0 8 ++ ByteArray.mk #[0]))
  let v2 := encodeScriptNum (decodeScriptNum (b2.extract 0 8 ++ ByteArray.mk #[0]))
  let v3 := encodeScriptNum (decodeScriptNum (b3.extract 0 8 ++ ByteArray.mk #[0]))
  let v4 := encodeScriptNum (decodeScriptNum (b4.extract 0 8 ++ ByteArray.mk #[0]))
  let v5 := encodeScriptNum (decodeScriptNum (b5.extract 0 8 ++ ByteArray.mk #[0]))
  let v6 := encodeScriptNum (decodeScriptNum (b6.extract 0 8 ++ ByteArray.mk #[0]))
  let v7 := encodeScriptNum (decodeScriptNum (b7.extract 0 8 ++ ByteArray.mk #[0]))
  let v8 := encodeScriptNum (decodeScriptNum (b8.extract 0 8 ++ ByteArray.mk #[0]))
  have h1 := p3UnpackU64Push.eq_2 b0 r 8
  have h2 := p3UnpackU64Push.eq_2 b1 (v0 :: r) 7
  have h3 := p3UnpackU64Push.eq_2 b2 (v1 :: v0 :: r) 6
  have h4 := p3UnpackU64Push.eq_2 b3 (v2 :: v1 :: v0 :: r) 5
  have h5 := p3UnpackU64Push.eq_2 b4 (v3 :: v2 :: v1 :: v0 :: r) 4
  have h6 := p3UnpackU64Push.eq_2 b5 (v4 :: v3 :: v2 :: v1 :: v0 :: r) 3
  have h7 := p3UnpackU64Push.eq_2 b6 (v5 :: v4 :: v3 :: v2 :: v1 :: v0 :: r) 2
  have h8 := p3UnpackU64Push.eq_2 b7 (v6 :: v5 :: v4 :: v3 :: v2 :: v1 :: v0 :: r) 1
  have h9 := p3UnpackU64Push.eq_2 b8 (v7 :: v6 :: v5 :: v4 :: v3 :: v2 :: v1 :: v0 :: r) 0
  have h10 := p3UnpackU64Push.eq_1 b9 (v8 :: v7 :: v6 :: v5 :: v4 :: v3 :: v2 :: v1 :: v0 :: r)
  exact (((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10)

private theorem p3_fn6_evalTriple_canon (bs0 : ByteArray) :
    (p3Fn6EvalTriple bs0).canonical := by
  have hP : (0 : Int) < P := by unfold P pGoldilocks; decide
  refine ⟨p3c_fpAdd_canon,
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩,
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩⟩

private theorem p3_fn6_branch (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (tail : ByteArray) (rest : List ByteArray)
    (htail : tail.size = 0 ∨ 72 ≤ tail.size) :
    RunsTo 5
      { ops := p3FnOps_6, ip := 8, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat tail.data.size) :: tail :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_6, ip := 13, codeSep := cs,
        stack := (if tail.size == 0 then tail else tail.extract 72 tail.size) :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  rcases htail with h0 | h72
  · have hdsz : tail.data.size = 0 := h0
    simp only [h0, BEq.rfl, ↓reduceIte, hdsz]
    have hif := runsTo_if_enter
      { ops := p3FnOps_6, ip := 8, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 0) :: tail :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      _ _ rfl hact (p3_fn6_lt 8 (by decide)) (p3Fn6_op_c0 8 (by decide)) rfl
    rw [show toBool (encodeScriptNum (Int.ofNat 0)) = false from toBool_zero_false] at hif
    have hsk := runsTo_skip_inactive
      { ops := p3FnOps_6, ip := 9, codeSep := cs, stack := tail :: rest, altStack := alt,
        controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      3 rfl rfl (by dsimp only; rw [p3FnOps_6_size]; omega) (by
        intro k hk
        dsimp only
        have h : p3FnOps_6[9 + k]'(by rw [p3FnOps_6_size]; omega) = p3Fn6_c0[9 + k]'(by change 9 + k < 40; omega) :=
          p3c_get_eq (by omega) _ _ _ (p3Fn6_op_c0 (9 + k) (by omega))
        rw [h]
        exact p3c_fn6_nc_9_3 ⟨k, hk⟩)
    apply rt_cast_cost (by decide : 1 + (3 + 1) = 5)
    apply runsTo_trans hif
    apply runsTo_trans hsk
    exact runsTo_endif _ false ctrl rfl (p3_fn6_lt 12 (by decide)) (p3Fn6_op_c0 12 (by decide)) rfl
  · have hneq : (tail.size == 0) = false := by cases h : tail.size <;> simp_all
    simp only [hneq, Bool.false_eq_true, ↓reduceIte]
    have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
    have htb : toBool (encodeScriptNum (Int.ofNat tail.data.size)) = true :=
      (toBool_encode_iff _).mpr (by intro h; have : tail.size = 0 := Int.ofNat.inj h; omega)
    have hif := runsTo_if_enter
      { ops := p3FnOps_6, ip := 8, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat tail.data.size) :: tail :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      _ _ rfl hact (p3_fn6_lt 8 (by decide)) (p3Fn6_op_c0 8 (by decide)) rfl
    rw [htb] at hif
    apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + 1))) = 5)
    apply runsTo_trans hif
    dsimp only
    apply rt_push (.direct 1) (ByteArray.mk #[0x48]) hcfg hactT (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 9 (by decide)) (by decide) (by decide)
    rw [p3c_enc_72]
    apply rt_split hcfg hactT (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 10 (by decide)) (fitsNum_small 72 (by decide)) h72
    apply rt_nip hactT (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 11 (by decide))
    exact runsTo_endif _ true ctrl rfl (p3_fn6_lt 12 (by decide)) (p3Fn6_op_c0 12 (by decide)) rfl

/-- **Certified `fn[6]` (`id=0x4c`, 112 ops, 472 steps):** Unpacks 9 u64s from 72B slice of `bs`,
    folds `p3Fn6EvalTriple` weighted by `y * p` (popped from `altStack`) into `acc`, updates
    `y := y * (g * z - 1)`, `g := g * p3Fn6StepG`, and decrements `cnt`. -/
theorem cert_p3_fn6 :
    FnSpec p3FnOps_6 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ fnOut = fn ∧ cost = 472 ∧
      ∃ (cnt g : Int) (bs : ByteArray) (y acc z p : P3EF3) (r altRest : List ByteArray),
        FitsNum cnt ∧ FitsNum (cnt - 1) ∧ FpCanon g ∧
        y.canonical ∧ acc.canonical ∧ z.canonical ∧ p.canonical ∧
        72 ≤ bs.size ∧ ((bs.extract 72 bs.size).size = 0 ∨ 72 ≤ (bs.extract 72 bs.size).size) ∧
        alt = pushP3EF3 p altRest ∧
        altOut = altRest ∧
        (let v := p3Fn6EvalTriple (bs.extract 0 72)
         let acc' := P3EF3.add acc (P3EF3.mul (P3EF3.mul y p) v)
         let gz := P3EF3.scale z g
         let y' := P3EF3.mul y ⟨fpSub gz.c0 1, gz.c1, gz.c2⟩
         sin = encodeScriptNum cnt :: bs :: encodeScriptNum g ::
               pushP3EF3 y (pushP3EF3 acc (pushP3EF3 z r)) ∧
         sout = encodeScriptNum (cnt - 1) :: p3Fn6NextBuf bs ::
                encodeScriptNum (fpMul g p3Fn6StepG) ::
                pushP3EF3 y' (pushP3EF3 acc' (pushP3EF3 z r)))) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, cnt, g, bs, y, acc, z, p, r, altRest,
    hfcnt, hfcnt1, hg, hy, hacc, hz, hp, hbs72, htailCond, rfl, rfl, rfl, rfl⟩
  let b0 := bs.extract 0 72
  let b1 := b0.extract 8 b0.size
  let b2 := b1.extract 8 b1.size
  let b3 := b2.extract 8 b2.size
  let b4 := b3.extract 8 b3.size
  let b5 := b4.extract 8 b4.size
  let b6 := b5.extract 8 b5.size
  let b7 := b6.extract 8 b6.size
  let b8 := b7.extract 8 b7.size
  have hs0 : b0.size = 72 := by rw [ba_size_extract bs 0 72 (by decide)]; omega
  have hs1 : b1.size = 64 := by rw [ba_size_extract b0 8 b0.size (by omega)]; omega
  have hs2 : b2.size = 56 := by rw [ba_size_extract b1 8 b1.size (by omega)]; omega
  have hs3 : b3.size = 48 := by rw [ba_size_extract b2 8 b2.size (by omega)]; omega
  have hs4 : b4.size = 40 := by rw [ba_size_extract b3 8 b3.size (by omega)]; omega
  have hs5 : b5.size = 32 := by rw [ba_size_extract b4 8 b4.size (by omega)]; omega
  have hs6 : b6.size = 24 := by rw [ba_size_extract b5 8 b5.size (by omega)]; omega
  have hs7 : b7.size = 16 := by rw [ba_size_extract b6 8 b6.size (by omega)]; omega
  have hs8 : b8.size = 8 := by rw [ba_size_extract b7 8 b7.size (by omega)]; omega
  have ⟨h0l, h0u⟩ := p3_fn6_limb_bounds b0 (by omega)
  have ⟨h1l, h1u⟩ := p3_fn6_limb_bounds b1 (by omega)
  have ⟨h2l, h2u⟩ := p3_fn6_limb_bounds b2 (by omega)
  have ⟨h3l, h3u⟩ := p3_fn6_limb_bounds b3 (by omega)
  have ⟨h4l, h4u⟩ := p3_fn6_limb_bounds b4 (by omega)
  have ⟨h5l, h5u⟩ := p3_fn6_limb_bounds b5 (by omega)
  have ⟨h6l, h6u⟩ := p3_fn6_limb_bounds b6 (by omega)
  have ⟨h7l, h7u⟩ := p3_fn6_limb_bounds b7 (by omega)
  have ⟨h8l, h8u⟩ := p3_fn6_limb_bounds b8 (by omega)
  have hunp : p3UnpackU64Push b0 9
      (p3Fn6NextBuf bs :: encodeScriptNum p.c0 :: encodeScriptNum p.c1 :: encodeScriptNum p.c2 :: encodeScriptNum cnt :: encodeScriptNum g :: pushP3EF3 y (pushP3EF3 acc (pushP3EF3 z r))) =
      encodeScriptNum (p3Fn6Limb b8) :: encodeScriptNum (p3Fn6Limb b7) :: encodeScriptNum (p3Fn6Limb b6) ::
      encodeScriptNum (p3Fn6Limb b5) :: encodeScriptNum (p3Fn6Limb b4) :: encodeScriptNum (p3Fn6Limb b3) ::
      encodeScriptNum (p3Fn6Limb b2) :: encodeScriptNum (p3Fn6Limb b1) :: encodeScriptNum (p3Fn6Limb b0) ::
      (p3Fn6NextBuf bs :: encodeScriptNum p.c0 :: encodeScriptNum p.c1 :: encodeScriptNum p.c2 :: encodeScriptNum cnt :: encodeScriptNum g :: pushP3EF3 y (pushP3EF3 acc (pushP3EF3 z r))) :=
    p3_unpackU64Push_9_gen b0 _
  have hvc : (p3Fn6EvalTriple b0).canonical := p3_fn6_evalTriple_canon b0
  have hypc : (P3EF3.mul y p).canonical := p3c_ef3_mul_canon
  have hvpc : (P3EF3.mul (P3EF3.mul y p) (p3Fn6EvalTriple b0)).canonical := p3c_ef3_mul_canon
  have hgzc : (P3EF3.scale z g).canonical := p3c_ef3_scale_canon
  have hgz1c : (⟨fpSub (P3EF3.scale z g).c0 1, (P3EF3.scale z g).c1, (P3EF3.scale z g).c2⟩ : P3EF3).canonical :=
    ⟨p3c_fpSub_canon, hgzc.2.1, hgzc.2.2⟩
  have hbr := p3_fn6_branch tx idx cfg hcfg fnOut altOut cs ctrl hact (bs.extract 72 bs.size)
    (b0 :: encodeScriptNum p.c0 :: encodeScriptNum p.c1 :: encodeScriptNum p.c2 :: encodeScriptNum cnt :: encodeScriptNum g :: pushP3EF3 y (pushP3EF3 acc (pushP3EF3 z r))) htailCond
  apply rt_cast_cost (by decide :
      1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (5 + (1 + (1 + ((1 + 92) +
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 4) +
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 6) +
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 6) +
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 63) +
      (1 + ((1 + 6) + (1 + ((1 + 63) +
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 6) + (1 + ((1 + 21) +
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 22) +
      (1 + (1 + (1 + ((1 + 5) +
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 63) +
      (1 + (1 + (1 + (1 + ((1 + 3) +
      (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 472)
  -- ip 0..7
  apply rt_fromAlt hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 0 (by decide))
  apply rt_fromAlt hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 1 (by decide))
  apply rt_fromAlt hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 2 (by decide))
  apply rt_smallInt 4 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 3 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 4 (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x48]) hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 5 (by decide)) (by decide) (by decide)
  rw [p3c_enc_72]
  apply rt_split hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 6 (by decide)) (fitsNum_small 72 (by decide)) hbs72
  apply rt_size hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 7 (by decide))
  -- ip 8..13
  apply runsTo_trans hbr
  change RunsTo _
    { ops := p3FnOps_6, ip := 13, codeSep := cs,
      stack := p3Fn6NextBuf bs :: b0 :: encodeScriptNum p.c0 :: encodeScriptNum p.c1 :: encodeScriptNum p.c2 :: encodeScriptNum cnt :: encodeScriptNum g :: pushP3EF3 y (pushP3EF3 acc (pushP3EF3 z r)),
      altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
  -- ip 13..15: swap, invoke fn[69] (unpack 9 u64s)
  apply rt_swap hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 13 (by decide))
  apply rt_smallInt 11 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 14 (by decide))
  rw [p3c_enc_11]
  apply rt_invoke cert_p3_fn69 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 15 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_69) decode_p3FnBody_69
    ⟨hcfg, rfl, rfl, 9, b0, _, by decide, by decide, hs0, by decide, rfl, rfl⟩
  rw [hunp]
  -- ip 16..23: t1 = fpAdd (u0 + u5) u7
  apply rt_smallInt 8 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 16 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 17 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_smallInt 4 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 18 (by decide))
  apply rt_pick hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 19 (by decide)) (fitsNum_small 4 (by decide)) (item := encodeScriptNum (p3Fn6Limb b5)) rfl
  apply rt_add hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 20 (by decide))
    (p3c_fits_of_lt_k_256_8 (by omega) (by omega)) (p3c_fits_of_lt_k_256_8 (by omega) (by omega)) (p3c_fits_of_lt_k_256_8 (by omega) (by omega))
  apply rt_smallInt 2 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 21 (by decide))
  apply rt_push (.direct 1) p3FnId_67 hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 22 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn67 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 23 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_67) decode_p3FnBody_67
    ⟨hcfg, rfl, rfl, rfl, 2, p3Fn6Limb b0 + p3Fn6Limb b5, p3Fn6Limb b7, _, by decide, rfl,
     p3c_fits_of_lt_k_256_8 (by omega) (by omega), p3c_fits_of_lt_k_256_8 (by omega) (by omega),
     p3c_fits_of_lt_k_256_8 (by omega) (by omega), by omega, rfl, rfl⟩
  -- ip 24..35: t2 = ((u1 + (u3 + u5)) + (u8 + u7)) % P
  apply rt_smallInt 8 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 24 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 25 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_smallInt 7 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 26 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 27 (by decide)) (fitsNum_small 7 (by decide)) rfl
  apply rt_smallInt 6 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 28 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 29 (by decide)) (fitsNum_small 6 (by decide)) rfl
  apply rt_add hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 30 (by decide))
    (p3c_fits_of_lt_k_256_8 (by omega) (by omega)) (p3c_fits_of_lt_k_256_8 (by omega) (by omega)) (p3c_fits_of_lt_k_256_8 (by omega) (by omega))
  apply rt_add hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 31 (by decide))
    (p3c_fits_of_lt_k_256_8 (by omega) (by omega)) (p3c_fits_of_lt_k_256_8 (by omega) (by omega)) (p3c_fits_of_lt_k_256_8 (by omega) (by omega))
  apply rt_smallInt 2 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 32 (by decide))
  apply rt_pick hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 33 (by decide)) (fitsNum_small 2 (by decide)) (item := encodeScriptNum (p3Fn6Limb b8)) rfl
  apply rt_push (.direct 1) p3FnId_56 hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 34 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn56 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 35 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_56) decode_p3FnBody_56
    ⟨hcfg, rfl, rfl, rfl, p3Fn6Limb b8, p3Fn6Limb b1 + (p3Fn6Limb b3 + p3Fn6Limb b5), p3Fn6Limb b7, _, _, _,
     p3c_fits_of_lt_k_256_8 (by omega) (by omega), p3c_fits_of_lt_k_256_8 (by omega) (by omega),
     p3c_fits_of_lt_k_256_8 (by omega) (by omega), p3c_fits_of_lt_k_256_8 (by omega) (by omega),
     p3c_fits_of_lt_k_256_8 (by omega) (by omega), by omega, rfl, rfl⟩
  -- ip 36..44: t3 = ((u2 + u4) + (u6 + u8)) % P
  apply rt_smallInt 5 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 36 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 37 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 5 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 38 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c0 39 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_add hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 0 (by decide))
    (p3c_fits_of_lt_k_256_8 (by omega) (by omega)) (p3c_fits_of_lt_k_256_8 (by omega) (by omega)) (p3c_fits_of_lt_k_256_8 (by omega) (by omega))
  apply rt_smallInt 4 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 1 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 2 (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_push (.direct 1) p3FnId_56 hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 3 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn56 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 4 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_56) decode_p3FnBody_56
    ⟨hcfg, rfl, rfl, rfl, p3Fn6Limb b6, p3Fn6Limb b2 + p3Fn6Limb b4, p3Fn6Limb b8, _, _, _,
     p3c_fits_of_lt_k_256_8 (by omega) (by omega), p3c_fits_of_lt_k_256_8 (by omega) (by omega),
     p3c_fits_of_lt_k_256_8 (by omega) (by omega), p3c_fits_of_lt_k_256_8 (by omega) (by omega),
     p3c_fits_of_lt_k_256_8 (by omega) (by omega), by omega, rfl, rfl⟩
  -- ip 45..58: pick y, roll p, mul(y, p)
  apply rt_smallInt 11 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 5 (by decide))
  apply rt_pick hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 6 (by decide)) (fitsNum_small 11 (by decide)) (item := encodeScriptNum y.c0) rfl
  apply rt_smallInt 11 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 7 (by decide))
  apply rt_pick hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 8 (by decide)) (fitsNum_small 11 (by decide)) (item := encodeScriptNum y.c1) rfl
  apply rt_smallInt 11 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 9 (by decide))
  apply rt_pick hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 10 (by decide)) (fitsNum_small 11 (by decide)) (item := encodeScriptNum y.c2) rfl
  apply rt_smallInt 7 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 11 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 12 (by decide)) (fitsNum_small 7 (by decide)) rfl
  apply rt_smallInt 8 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 13 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 14 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_smallInt 9 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 15 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 16 (by decide)) (fitsNum_small 9 (by decide)) rfl
  apply rt_smallInt 1 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 17 (by decide))
  rw [p3c_enc_1]
  apply rt_invoke cert_p3_fn12 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 18 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
    ⟨hcfg, rfl, rfl, rfl, y, p, _, hy, hp, rfl, rfl⟩
  -- ip 59..62: swap3 (fn[96]), mul(y*p, v)
  apply rt_smallInt 10 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 19 (by decide))
  rw [p3c_enc_10]
  apply rt_invoke cert_p3_fn96 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 20 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_96) decode_p3FnBody_96
    ⟨hcfg, rfl, rfl, rfl, _, _, _, _, _, _, _, rfl, rfl⟩
  apply rt_smallInt 1 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 21 (by decide))
  rw [p3c_enc_1]
  apply rt_invoke cert_p3_fn12 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 22 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
    ⟨hcfg, rfl, rfl, rfl, P3EF3.mul y p, p3Fn6EvalTriple b0, _, hypc, hvc, rfl, rfl⟩
  -- ip 63..72: roll acc, swap3, add(acc, (y*p)*v)
  apply rt_smallInt 11 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 23 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 24 (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 11 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 25 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 26 (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 11 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 27 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 28 (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 10 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 29 (by decide))
  rw [p3c_enc_10]
  apply rt_invoke cert_p3_fn96 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 30 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_96) decode_p3FnBody_96
    ⟨hcfg, rfl, rfl, rfl, _, _, _, _, _, _, _, rfl, rfl⟩
  apply rt_smallInt 16 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 31 (by decide))
  rw [p3c_enc_16]
  have ⟨hfacc0, hfacc1, hfacc2⟩ := p3c_ef3_fits hacc
  have ⟨hfvp0, hfvp1, hfvp2⟩ := p3c_ef3_fits hvpc
  have ⟨hadd0, hadd1, hadd2, haddn0, haddn1, haddn2⟩ := p3c_add_fits hacc hvpc
  apply rt_invoke cert_p3_fn21 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 32 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_21) decode_p3FnBody_21
    ⟨hcfg, rfl, rfl, rfl, acc, P3EF3.mul (P3EF3.mul y p) (p3Fn6EvalTriple b0), _,
     hfacc0, hfacc1, hfacc2, hfvp0, hfvp1, hfvp2, hadd0, hadd1, hadd2, haddn0, haddn1, haddn2, rfl, rfl⟩
  -- ip 73..82: pick z, pick g, scale(z, g)
  apply rt_smallInt 11 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 33 (by decide))
  apply rt_pick hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 34 (by decide)) (fitsNum_small 11 (by decide)) (item := encodeScriptNum z.c0) rfl
  apply rt_smallInt 11 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 35 (by decide))
  apply rt_pick hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 36 (by decide)) (fitsNum_small 11 (by decide)) (item := encodeScriptNum z.c1) rfl
  apply rt_smallInt 11 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 37 (by decide))
  apply rt_pick hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 38 (by decide)) (fitsNum_small 11 (by decide)) (item := encodeScriptNum z.c2) rfl
  apply rt_smallInt 8 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c1 39 (by decide))
  apply rt_pick hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 0 (by decide)) (fitsNum_small 8 (by decide)) (item := encodeScriptNum g) rfl
  apply rt_smallInt 9 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 1 (by decide))
  rw [p3c_enc_9]
  have ⟨hfz0, hfz1, hfz2⟩ := p3c_ef3_fits hz
  have ⟨hsz0, hsz1, hsz2, hszn0, hszn1, hszn2⟩ := p3c_scale_fits hz hg
  apply rt_invoke cert_p3_fn101 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 2 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_101) decode_p3FnBody_101
    ⟨hcfg, htbl, rfl, rfl, rfl, z, g, _, hfz0, hfz1, hfz2, p3c_canon_fits hg, hsz0, hsz1, hsz2, hszn0, hszn1, hszn2, rfl, rfl⟩
  -- ip 83..86: rot, 1, fpSub((g*z).c0, 1)
  apply rt_rot hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 3 (by decide))
  apply rt_smallInt 1 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 4 (by decide))
  apply rt_smallInt 3 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 5 (by decide))
  rw [p3c_enc_3]
  have ⟨hgz0l, hgz0u⟩ := hgzc.1
  have h2P : 2 * P < (256 ^ 17 : Int) := by unfold P pGoldilocks; decide
  apply rt_invoke cert_p3_fn41 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 6 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_41) decode_p3FnBody_41
    ⟨hcfg, rfl, rfl, rfl, (P3EF3.scale z g).c0, 1, _, p3c_canon_fits hgzc.1, fitsNum_small 1 (by decide),
     p3c_fits_of_bounds (by omega) (by omega), p3c_fits_of_bounds (by omega) (by omega), by omega, rfl, rfl⟩
  -- ip 87..100: roll y, rearrange (gz-1), mul(y, gz-1)
  apply rt_smallInt 11 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 7 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 8 (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 11 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 9 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 10 (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 11 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 11 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 12 (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 3 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 13 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 14 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 5 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 15 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 16 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 5 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 17 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 18 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 1 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 19 (by decide))
  rw [p3c_enc_1]
  apply rt_invoke cert_p3_fn12 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 20 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
    ⟨hcfg, rfl, rfl, rfl, y, ⟨fpSub (P3EF3.scale z g).c0 1, (P3EF3.scale z g).c1, (P3EF3.scale z g).c2⟩, _,
     hy, hgz1c, rfl, rfl⟩
  -- ip 101..111: update g, decrement cnt, reorder top
  apply rt_smallInt 8 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 21 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 22 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_push (.direct 6) (ByteArray.mk #[0x00, 0xff, 0xff, 0xff, 0xff, 0x00]) hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 23 (by decide)) (by decide) (by decide)
  rw [p3_fn6_stepG_enc]
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 24 (by decide)) (by decide) (by decide)
  have hmg := p3c_mul_canon_fits hg p3_fn6_stepG_canon
  apply rt_invoke cert_p3_fn74 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 25 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, g, p3Fn6StepG, _, p3c_canon_fits hg, p3c_canon_fits p3_fn6_stepG_canon, hmg.1, hmg.2, rfl, rfl⟩
  apply rt_smallInt 8 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 26 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 27 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_1sub hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 28 (by decide)) hfcnt hfcnt1
  apply rt_smallInt 8 hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 29 (by decide))
  apply rt_roll hcfg hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 30 (by decide)) (fitsNum_small 8 (by decide)) rfl
  apply rt_swap hact (p3_fn6_lt _ (by decide)) (p3Fn6_op_c2 31 (by decide))
  exact runsTo_refl _

/-! ## `fn[7]` (`0x27`, 113 ops): General `k`-Element Radix-2 EF3 Butterfly (`k ≥ 2`) -/

/-- Push a list of `P3EF3` elements onto the stack (`hd` on top). -/
def pushP3EF3List : List P3EF3 → List ByteArray → List ByteArray
  | [], r => r
  | a :: xs, r => pushP3EF3 a (pushP3EF3List xs r)

/-- Push a list of `P3EF3` elements onto `altStack` (`c0` on top per element, `hd` on top). -/
def pushP3EF3Alt : List P3EF3 → List ByteArray → List ByteArray
  | [], r => r
  | a :: xs, r => encodeScriptNum a.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c2 :: pushP3EF3Alt xs r

/-- One step of `fn[7]`'s butterfly over `xs` (in processing order `x_0, x_1, ...`):
    returns `(addsRev, subsRev)` where `addsRev` has `x_{k-1} + t_{k-1}` at head, `subsRev` has `x_{k-1} - t_{k-1}` at head. -/
def p3Fn7Step (z : P3EF3) (g : Int) : Int → List P3EF3 → List P3EF3 → List P3EF3 → List P3EF3 × List P3EF3
  | _, [], adds, subs => (adds, subs)
  | w, x :: xs, adds, subs =>
    let t := P3EF3.scale (P3EF3.mul x z) w
    p3Fn7Step z g (fpMul w g) xs (P3EF3.add x t :: adds) (P3EF3.sub x t :: subs)

/-- Final output list of `fn[7]` on `xs` (`[x_0, ..., x_{k-1}]`): `subsRev ++ addsRev`. -/
def p3Fn7Out (z : P3EF3) (g w : Int) (xs : List P3EF3) : List P3EF3 :=
  let (adds, subs) := p3Fn7Step z g w xs [] []
  subs ++ adds

private theorem pushP3EF3List_append (xs ys : List P3EF3) (r : List ByteArray) :
    pushP3EF3List (xs ++ ys) r = pushP3EF3List xs (pushP3EF3List ys r) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, pushP3EF3List, ih]

private theorem pushP3EF3List_len (xs : List P3EF3) (r : List ByteArray) :
    (pushP3EF3List xs r).length = 3 * xs.length + r.length := by
  induction xs with
  | nil => simp [pushP3EF3List]
  | cons a xs ih => simp [pushP3EF3List, pushP3EF3, ih]; omega

private theorem p3c_removeAt_append_right {α : Type} (l1 l2 : List α) (n : Nat) :
    removeAt (l1.length + n) (l1 ++ l2) =
      (removeAt n l2).map (fun p => (p.1, l1 ++ p.2)) := by
  induction l1 with
  | nil => cases h : removeAt n l2 <;> simp [h, Option.map, Nat.zero_add]
  | cons a l1 ih =>
    simp only [List.cons_append, List.length_cons, Nat.succ_add, removeAt]
    rw [ih]
    cases removeAt n l2 <;> rfl

private theorem p3_roll_ef3_tail (a : P3EF3) (pre : List P3EF3) (r : List ByteArray) :
    removeAt (3 * pre.length + 2) (pushP3EF3List (pre ++ [a]) r) =
      some (encodeScriptNum a.c0, pushP3EF3List pre (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r)) ∧
    removeAt (3 * pre.length + 1) (pushP3EF3List pre (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r)) =
      some (encodeScriptNum a.c1, pushP3EF3List pre (encodeScriptNum a.c2 :: r)) ∧
    removeAt (3 * pre.length) (pushP3EF3List pre (encodeScriptNum a.c2 :: r)) =
      some (encodeScriptNum a.c2, pushP3EF3List pre r) := by
  have h1 : ∀ (l : List P3EF3) (x : ByteArray) (r1 r2 : List ByteArray),
      removeAt (3 * l.length + r1.length) (pushP3EF3List l (r1 ++ x :: r2)) =
        some (x, pushP3EF3List l (r1 ++ r2)) := by
    intro l x r1 r2
    have hsplit : pushP3EF3List l (r1 ++ x :: r2) = (pushP3EF3List l [] ++ r1) ++ (x :: r2) := by
      induction l with
      | nil => simp [pushP3EF3List]
      | cons b bs ih => simp only [pushP3EF3List, pushP3EF3, ih, List.cons_append]
    have hsplit2 : pushP3EF3List l (r1 ++ r2) = (pushP3EF3List l [] ++ r1) ++ r2 := by
      clear hsplit
      induction l with
      | nil => simp [pushP3EF3List]
      | cons b bs ih => simp [pushP3EF3List, pushP3EF3, ih, List.cons_append, List.append_assoc]
    have hlen : (pushP3EF3List l [] ++ r1).length = 3 * l.length + r1.length := by
      simp [pushP3EF3List_len]
    rw [hsplit, hsplit2, ← hlen]
    have := p3c_removeAt_append_right (pushP3EF3List l [] ++ r1) (x :: r2) 0
    simpa [removeAt] using this
  refine ⟨?_, ?_, ?_⟩
  · rw [pushP3EF3List_append]
    simpa only [pushP3EF3List, pushP3EF3, List.cons_append, List.nil_append, List.length_cons, List.length_nil] using
      h1 pre (encodeScriptNum a.c0) [encodeScriptNum a.c2, encodeScriptNum a.c1] r
  · simpa using h1 pre (encodeScriptNum a.c1) [encodeScriptNum a.c2] r
  · simpa using h1 pre (encodeScriptNum a.c2) [] r

private theorem p3_fn7_loop1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (k : Nat) (g : Int) (z : P3EF3) (r : List ByteArray)
    (hk1 : 1 ≤ k) (hkMax : k < 256 ^ 8) (hg : FpCanon g) (hz : z.canonical)
    (todo adds subs : List P3EF3) (w : Int) (alt : List ByteArray)
    (htodo1 : 1 ≤ todo.length) (hsum : adds.length + todo.length = k) (hw : FpCanon w)
    (htodoCanon : ∀ x ∈ todo, x.canonical) :
    ∃ (wEnd : Int),
      RunsTo (216 * todo.length)
        { ops := p3FnOps_7, ip := 1, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat todo.length) :: encodeScriptNum (Int.ofNat k) ::
                   encodeScriptNum g :: encodeScriptNum w ::
                   pushP3EF3 z (pushP3EF3List (adds ++ todo.reverse) r),
          altStack := pushP3EF3Alt subs alt,
          controlStack := .loop 0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_7, ip := 69, codeSep := cs,
          stack := encodeScriptNum 0 :: encodeScriptNum (Int.ofNat k) ::
                   encodeScriptNum g :: encodeScriptNum wEnd ::
                   pushP3EF3 z (pushP3EF3List (p3Fn7Step z g w todo adds subs).1 r),
          altStack := pushP3EF3Alt (p3Fn7Step z g w todo adds subs).2 alt,
          controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 0 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction todo generalizing adds subs w with
  | nil => simp at htodo1
  | cons x xs ih =>
    have hx : x.canonical := htodoCanon x List.mem_cons_self
    have hxsCanon : ∀ y ∈ xs, y.canonical := fun y hy => htodoCanon y (List.mem_cons_of_mem x hy)
    have hpreEq : adds ++ (x :: xs).reverse = (adds ++ xs.reverse) ++ [x] := by simp [List.append_assoc]
    have hpreLen : (adds ++ xs.reverse).length = k - 1 := by simp at hsum ⊢; omega
    have ⟨hrm0, hrm1, hrm2⟩ := p3_roll_ef3_tail x (adds ++ xs.reverse) r
    have hdVal : Int.ofNat k * Int.ofNat 3 + Int.ofNat 6 = Int.ofNat (3 * k + 6) := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hd1 : Int.ofNat (3 * k + 6) + 1 = Int.ofNat (3 * k + 7) := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hfitK : FitsNum (Int.ofNat k) := p3c_fits_nat k (by omega)
    have hfit3K : FitsNum (Int.ofNat k * Int.ofNat 3) := by
      rw [show Int.ofNat k * Int.ofNat 3 = Int.ofNat (k * 3) from by simp only [Int.ofNat_eq_natCast]; omega]
      exact p3c_fits_nat (k * 3) (by omega)
    have hfitD : FitsNum (Int.ofNat (3 * k + 6)) := p3c_fits_nat (3 * k + 6) (by omega)
    have hfitD1 : FitsNum (Int.ofNat (3 * k + 7)) := p3c_fits_nat (3 * k + 7) (by omega)
    have hfitCnt : FitsNum (Int.ofNat (xs.length + 1)) := p3c_fits_nat (xs.length + 1) (by simp at hsum; omega)
    have hfitCnt1 : FitsNum (Int.ofNat (xs.length + 1) - 1) := by
      rw [show (Int.ofNat (xs.length + 1) - 1 : Int) = Int.ofNat xs.length from by simp only [Int.ofNat_eq_natCast]; omega]
      exact p3c_fits_nat xs.length (by simp at hsum; omega)
    have hrmRoll0 :
        removeAt (3 * k + 7) (encodeScriptNum (Int.ofNat (3 * k + 6)) :: encodeScriptNum (Int.ofNat (xs.length + 1)) ::
          encodeScriptNum (Int.ofNat k) :: encodeScriptNum g :: encodeScriptNum w ::
          pushP3EF3 z (pushP3EF3List ((adds ++ xs.reverse) ++ [x]) r)) =
        some (encodeScriptNum x.c0,
          encodeScriptNum (Int.ofNat (3 * k + 6)) :: encodeScriptNum (Int.ofNat (xs.length + 1)) ::
          encodeScriptNum (Int.ofNat k) :: encodeScriptNum g :: encodeScriptNum w ::
          pushP3EF3 z (pushP3EF3List (adds ++ xs.reverse) (encodeScriptNum x.c2 :: encodeScriptNum x.c1 :: r))) := by
      have h8 : 3 * k + 7 = (3 * (adds ++ xs.reverse).length + 2) + 8 := by omega
      rw [h8]; simp only [pushP3EF3, removeAt, hrm0]
    have hrmRoll1 :
        removeAt (3 * k + 7) (encodeScriptNum x.c0 :: encodeScriptNum (Int.ofNat (3 * k + 6)) ::
          encodeScriptNum (Int.ofNat (xs.length + 1)) :: encodeScriptNum (Int.ofNat k) ::
          encodeScriptNum g :: encodeScriptNum w ::
          pushP3EF3 z (pushP3EF3List (adds ++ xs.reverse) (encodeScriptNum x.c2 :: encodeScriptNum x.c1 :: r))) =
        some (encodeScriptNum x.c1,
          encodeScriptNum x.c0 :: encodeScriptNum (Int.ofNat (3 * k + 6)) ::
          encodeScriptNum (Int.ofNat (xs.length + 1)) :: encodeScriptNum (Int.ofNat k) ::
          encodeScriptNum g :: encodeScriptNum w ::
          pushP3EF3 z (pushP3EF3List (adds ++ xs.reverse) (encodeScriptNum x.c2 :: r))) := by
      have h9 : 3 * k + 7 = (3 * (adds ++ xs.reverse).length + 1) + 9 := by omega
      rw [h9]; simp only [pushP3EF3, removeAt, hrm1]
    have hrmRoll2 :
        removeAt (3 * k + 6) (encodeScriptNum x.c1 :: encodeScriptNum x.c0 ::
          encodeScriptNum (Int.ofNat (xs.length + 1)) :: encodeScriptNum (Int.ofNat k) ::
          encodeScriptNum g :: encodeScriptNum w ::
          pushP3EF3 z (pushP3EF3List (adds ++ xs.reverse) (encodeScriptNum x.c2 :: r))) =
        some (encodeScriptNum x.c2,
          encodeScriptNum x.c1 :: encodeScriptNum x.c0 ::
          encodeScriptNum (Int.ofNat (xs.length + 1)) :: encodeScriptNum (Int.ofNat k) ::
          encodeScriptNum g :: encodeScriptNum w ::
          pushP3EF3 z (pushP3EF3List (adds ++ xs.reverse) r)) := by
      have h9 : 3 * k + 6 = (3 * (adds ++ xs.reverse).length) + 9 := by omega
      rw [h9]; simp only [pushP3EF3, removeAt, hrm2]
    have hstep1 :
        RunsTo 215
          { ops := p3FnOps_7, ip := 1, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat (xs.length + 1)) :: encodeScriptNum (Int.ofNat k) ::
                     encodeScriptNum g :: encodeScriptNum w ::
                     pushP3EF3 z (pushP3EF3List ((adds ++ xs.reverse) ++ [x]) r),
            altStack := pushP3EF3Alt subs alt,
            controlStack := .loop 0 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := p3FnOps_7, ip := 68, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat xs.length == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat xs.length) :: encodeScriptNum (Int.ofNat k) ::
                     encodeScriptNum g :: encodeScriptNum (fpMul w g) ::
                     pushP3EF3 z (pushP3EF3List ((P3EF3.add x (P3EF3.scale (P3EF3.mul x z) w) :: adds) ++ xs.reverse) r),
            altStack := pushP3EF3Alt (P3EF3.sub x (P3EF3.scale (P3EF3.mul x z) w) :: subs) alt,
            controlStack := .loop 0 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      generalize hxzEq : P3EF3.mul x z = xz
      have hxzc : xz.canonical := hxzEq ▸ p3c_ef3_mul_canon
      have htc : (P3EF3.scale xz w).canonical := p3c_ef3_scale_canon
      have ⟨hfx0, hfx1, hfx2⟩ := p3c_ef3_fits hx
      have ⟨hfxz0, hfxz1, hfxz2⟩ := p3c_ef3_fits hxzc
      have ⟨hft0, hft1, hft2⟩ := p3c_ef3_fits htc
      have ⟨hsc0, hsc1, hsc2, hscn0, hscn1, hscn2⟩ := p3c_scale_fits hxzc hw
      have ⟨hsb0, hsb0p, hsb0n, hsb1, hsb1p, hsb1n, hsb2, hsb2p, hsb2n⟩ := p3c_sub_fits hx htc
      have ⟨had0, had1, had2, hadn0, hadn1, hadn2⟩ := p3c_add_fits hx htc
      apply rt_cast_cost (by decide :
          1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 6) +
          (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 63) +
          (1 + (1 + (1 + ((1 + 22) +
          (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 33) +
          (1 + (1 + (1 + (1 + ((1 + 21) +
          (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 3) +
          (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 215)
      -- ip 1..15: roll x from depth 3*k+6, dup3 (fn[97])
      apply rt_over hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 1 (by decide))
      apply rt_smallInt 3 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 2 (by decide))
      apply rt_mul hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 3 (by decide)) hfitK (fitsNum_small 3 (by decide)) hfit3K
      apply rt_smallInt 6 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 4 (by decide))
      apply rt_add hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 5 (by decide)) hfit3K (fitsNum_small 6 (by decide)) (by rw [hdVal]; exact hfitD)
      rw [hdVal]
      apply rt_dup hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 6 (by decide))
      apply rt_1add hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 7 (by decide)) hfitD (by rw [hd1]; exact hfitD1)
      rw [hd1]
      apply rt_roll hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 8 (by decide)) hfitD1 hrmRoll0
      apply rt_over hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 9 (by decide))
      apply rt_1add hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 10 (by decide)) hfitD (by rw [hd1]; exact hfitD1)
      rw [hd1]
      apply rt_roll hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 11 (by decide)) hfitD1 hrmRoll1
      apply rt_rot hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 12 (by decide))
      apply rt_roll hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 13 (by decide)) hfitD hrmRoll2
      apply rt_smallInt 4 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 14 (by decide))
      rw [p3c_enc_4]
      apply rt_invoke cert_p3_fn97 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 15 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_97) decode_p3FnBody_97
        ⟨hcfg, rfl, rfl, rfl, _, _, _, _, rfl, rfl⟩
      -- ip 16..27: pick z, mul(x, z), pick w, scale(xz, w)
      apply rt_smallInt 12 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 16 (by decide))
      apply rt_pick hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 17 (by decide)) (fitsNum_small 12 (by decide)) (item := encodeScriptNum z.c0) rfl
      apply rt_smallInt 12 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 18 (by decide))
      apply rt_pick hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 19 (by decide)) (fitsNum_small 12 (by decide)) (item := encodeScriptNum z.c1) rfl
      apply rt_smallInt 12 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 20 (by decide))
      apply rt_pick hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 21 (by decide)) (fitsNum_small 12 (by decide)) (item := encodeScriptNum z.c2) rfl
      apply rt_smallInt 1 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 22 (by decide))
      rw [p3c_enc_1]
      apply rt_invoke cert_p3_fn12 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 23 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
        ⟨hcfg, rfl, rfl, rfl, x, z, _, hx, hz, rfl, rfl⟩
      rw [hxzEq]
      apply rt_smallInt 9 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 24 (by decide))
      apply rt_pick hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 25 (by decide)) (fitsNum_small 9 (by decide)) (item := encodeScriptNum w) rfl
      apply rt_smallInt 9 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 26 (by decide))
      rw [p3c_enc_9]
      apply rt_invoke cert_p3_fn101 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 27 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_101) decode_p3FnBody_101
        ⟨hcfg, htbl, rfl, rfl, rfl, xz, w, _, hfxz0, hfxz1, hfxz2, p3c_canon_fits hw, hsc0, hsc1, hsc2, hscn0, hscn1, hscn2, rfl, rfl⟩
      -- ip 28..46: pick x, pick t, sub(x, t) -> toAlt x3, add(x, t)
      apply rt_smallInt 5 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 28 (by decide))
      apply rt_pick hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 29 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum x.c0) rfl
      apply rt_smallInt 5 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 30 (by decide))
      apply rt_pick hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 31 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum x.c1) rfl
      apply rt_smallInt 5 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 32 (by decide))
      apply rt_pick hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 33 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum x.c2) rfl
      apply rt_smallInt 5 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 34 (by decide))
      apply rt_pick hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 35 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum (P3EF3.scale xz w).c0) rfl
      apply rt_smallInt 5 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 36 (by decide))
      apply rt_pick hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 37 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum (P3EF3.scale xz w).c1) rfl
      apply rt_smallInt 5 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 38 (by decide))
      apply rt_pick hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c0 39 (by decide)) (fitsNum_small 5 (by decide)) (item := encodeScriptNum (P3EF3.scale xz w).c2) rfl
      apply rt_push (.direct 1) p3FnId_54 hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 0 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_p3_fn54 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 1 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_54) decode_p3FnBody_54
        ⟨hcfg, htbl, rfl, rfl, rfl, x, P3EF3.scale xz w, _, hfx0, hfx1, hfx2, hft0, hft1, hft2,
         hsb0, hsb0p, hsb0n, hsb1, hsb1p, hsb1n, hsb2, hsb2p, hsb2n, rfl, rfl⟩
      apply rt_toAlt hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 2 (by decide))
      apply rt_toAlt hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 3 (by decide))
      apply rt_toAlt hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 4 (by decide))
      apply rt_smallInt 16 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 5 (by decide))
      rw [p3c_enc_16]
      apply rt_invoke cert_p3_fn21 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 6 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_21) decode_p3FnBody_21
        ⟨hcfg, rfl, rfl, rfl, x, P3EF3.scale xz w, _, hfx0, hfx1, hfx2, hft0, hft1, hft2,
         had0, had1, had2, hadn0, hadn1, hadn2, rfl, rfl⟩
      -- ip 47..67: roll z, w*g, g, k, cnt-1, dup, not
      apply rt_smallInt 9 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 7 (by decide))
      apply rt_roll hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 8 (by decide)) (fitsNum_small 9 (by decide)) rfl
      apply rt_smallInt 9 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 9 (by decide))
      apply rt_roll hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 10 (by decide)) (fitsNum_small 9 (by decide)) rfl
      apply rt_smallInt 9 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 11 (by decide))
      apply rt_roll hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 12 (by decide)) (fitsNum_small 9 (by decide)) rfl
      apply rt_smallInt 9 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 13 (by decide))
      apply rt_roll hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 14 (by decide)) (fitsNum_small 9 (by decide)) rfl
      apply rt_smallInt 9 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 15 (by decide))
      apply rt_pick hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 16 (by decide)) (fitsNum_small 9 (by decide)) (item := encodeScriptNum g) rfl
      apply rt_push .op0 ByteArray.empty hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 17 (by decide)) (by decide) (by decide)
      have hwg := p3c_mul_canon_fits hw hg
      apply rt_invoke cert_p3_fn74 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 18 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
        ⟨hcfg, rfl, rfl, rfl, w, g, _, p3c_canon_fits hw, p3c_canon_fits hg, hwg.1, hwg.2, rfl, rfl⟩
      apply rt_smallInt 9 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 19 (by decide))
      apply rt_roll hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 20 (by decide)) (fitsNum_small 9 (by decide)) rfl
      apply rt_smallInt 9 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 21 (by decide))
      apply rt_roll hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 22 (by decide)) (fitsNum_small 9 (by decide)) rfl
      apply rt_smallInt 9 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 23 (by decide))
      apply rt_roll hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 24 (by decide)) (fitsNum_small 9 (by decide)) rfl
      apply rt_1sub hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 25 (by decide)) hfitCnt hfitCnt1
      rw [show (Int.ofNat (xs.length + 1) - 1 : Int) = Int.ofNat xs.length from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 26 (by decide))
      apply rt_not hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 27 (by decide)) (p3c_fits_nat xs.length (by simp at hsum; omega))
      exact runsTo_refl _
    cases xs with
    | nil =>
      refine ⟨fpMul w g, ?_⟩
      rw [hpreEq]
      simp only [List.length_cons, List.length_nil, p3Fn7Step, Nat.zero_add, List.reverse_nil, List.append_nil] at hstep1 ⊢
      apply rt_cast_cost (by omega : 215 + 1 = 216 * 1)
      apply runsTo_trans hstep1
      exact runsTo_until_exit
        { ops := p3FnOps_7, ip := 68, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   encodeScriptNum 0 :: encodeScriptNum (Int.ofNat k) ::
                   encodeScriptNum g :: encodeScriptNum (fpMul w g) ::
                   pushP3EF3 z (pushP3EF3List (P3EF3.add x (P3EF3.scale (P3EF3.mul x z) w) :: adds) r),
          altStack := pushP3EF3Alt (P3EF3.sub x (P3EF3.scale (P3EF3.mul x z) w) :: subs) alt,
          controlStack := .loop 0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        0 ctrl _ _ rfl hact (p3_fn7_lt 68 (by decide)) (p3c_get_eq rfl _ _ _ (p3Fn7_op_c1 28 (by decide))) rfl rfl toBool_one_true
    | cons x2 xs2 =>
      have hw' : FpCanon (fpMul w g) := p3c_fpMul_canon
      rcases ih (P3EF3.add x (P3EF3.scale (P3EF3.mul x z) w) :: adds)
                (P3EF3.sub x (P3EF3.scale (P3EF3.mul x z) w) :: subs) (fpMul w g)
                (by simp) (by simp at hsum ⊢; omega) hw' hxsCanon with ⟨wEnd, hih⟩
      refine ⟨wEnd, ?_⟩
      simp only [List.length_cons, p3Fn7Step] at hstep1 hih ⊢
      rw [hpreEq]
      apply rt_cast_cost (by omega : 215 + (1 + 216 * (xs2.length + 1)) = 216 * (xs2.length + 1 + 1))
      apply runsTo_trans hstep1
      have hcont := runsTo_until_continue
        { ops := p3FnOps_7, ip := 68, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (xs2.length + 1) == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat (xs2.length + 1)) :: encodeScriptNum (Int.ofNat k) ::
                   encodeScriptNum g :: encodeScriptNum (fpMul w g) ::
                   pushP3EF3 z (pushP3EF3List ((P3EF3.add x (P3EF3.scale (P3EF3.mul x z) w) :: adds) ++ (x2 :: xs2).reverse) r),
          altStack := pushP3EF3Alt (P3EF3.sub x (P3EF3.scale (P3EF3.mul x z) w) :: subs) alt,
          controlStack := .loop 0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        0 ctrl _ _ rfl hact (p3_fn7_lt 68 (by decide)) (p3Fn7_op_c1 28 (by decide)) rfl rfl
        (p3c_not_succ_toBool xs2.length)
      apply runsTo_trans hcont
      exact hih

private theorem p3_fn7_loop2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (k : Nat) (hkMax : k < 256 ^ 8) (todo acc : List P3EF3) (r alt : List ByteArray)
    (htodo1 : 1 ≤ todo.length) (htodoMax : todo.length ≤ k) :
    RunsTo (11 * todo.length)
      { ops := p3FnOps_7, ip := 77, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat todo.length) :: encodeScriptNum (Int.ofNat k) :: pushP3EF3List acc r,
        altStack := pushP3EF3Alt todo alt,
        controlStack := .loop 76 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_7, ip := 88, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum (Int.ofNat k) :: pushP3EF3List (todo.reverse ++ acc) r,
        altStack := alt,
        controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 76 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction todo generalizing acc with
  | nil => simp at htodo1
  | cons a xs ih =>
    have hfitC : FitsNum (Int.ofNat (xs.length + 1)) := p3c_fits_nat (xs.length + 1) (by simp at htodoMax; omega)
    have hfitC1 : FitsNum (Int.ofNat (xs.length + 1) - 1) := by
      rw [show (Int.ofNat (xs.length + 1) - 1 : Int) = Int.ofNat xs.length from by simp only [Int.ofNat_eq_natCast]; omega]
      exact p3c_fits_nat xs.length (by simp at htodoMax; omega)
    cases xs with
    | nil =>
      apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))) = 11 * 1)
      apply rt_fromAlt hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 37 (by decide))
      apply rt_fromAlt hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 38 (by decide))
      apply rt_fromAlt hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 39 (by decide))
      apply rt_smallInt 4 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 0 (by decide))
      apply rt_roll hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 1 (by decide)) (fitsNum_small 4 (by decide)) rfl
      apply rt_smallInt 4 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 2 (by decide))
      apply rt_roll hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 3 (by decide)) (fitsNum_small 4 (by decide)) rfl
      apply rt_1sub hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 4 (by decide)) (fitsNum_small 1 (by decide)) (fitsNum_small 0 (by decide))
      apply rt_dup hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 5 (by decide))
      apply rt_not hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 6 (by decide)) (fitsNum_small 0 (by decide))
      simpa [pushP3EF3List, pushP3EF3, pushP3EF3Alt] using
        runsTo_until_exit
          { ops := p3FnOps_7, ip := 87, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                     encodeScriptNum 0 :: encodeScriptNum (Int.ofNat k) ::
                     pushP3EF3 a (pushP3EF3List acc r),
            altStack := alt, controlStack := .loop 76 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          76 ctrl _ _ rfl hact (p3_fn7_lt 87 (by decide)) (p3c_get_eq rfl _ _ _ (p3Fn7_op_c2 7 (by decide))) rfl rfl toBool_one_true
    | cons b bs =>
      apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 11 * (bs.length + 1))))))))))) = 11 * (bs.length + 1 + 1))
      apply rt_fromAlt hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 37 (by decide))
      apply rt_fromAlt hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 38 (by decide))
      apply rt_fromAlt hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 39 (by decide))
      apply rt_smallInt 4 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 0 (by decide))
      apply rt_roll hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 1 (by decide)) (fitsNum_small 4 (by decide)) rfl
      apply rt_smallInt 4 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 2 (by decide))
      apply rt_roll hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 3 (by decide)) (fitsNum_small 4 (by decide)) rfl
      apply rt_1sub hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 4 (by decide)) hfitC hfitC1
      rw [show (Int.ofNat ((b :: bs).length + 1) - 1 : Int) = Int.ofNat (bs.length + 1) from by simp only [List.length_cons, Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 5 (by decide))
      apply rt_not hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 6 (by decide)) (p3c_fits_nat (bs.length + 1) (by simp at htodoMax; omega))
      have hcont := runsTo_until_continue
        { ops := p3FnOps_7, ip := 87, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (bs.length + 1) == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat (bs.length + 1)) :: encodeScriptNum (Int.ofNat k) ::
                   pushP3EF3 a (pushP3EF3List acc r),
          altStack := pushP3EF3Alt (b :: bs) alt,
          controlStack := .loop 76 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        76 ctrl _ _ rfl hact (p3_fn7_lt 87 (by decide)) (p3Fn7_op_c2 7 (by decide)) rfl rfl (p3c_not_succ_toBool bs.length)
      apply runsTo_trans hcont
      have hih := ih (a :: acc) (by simp) (by simp at htodoMax ⊢; omega)
      simpa [List.reverse_cons, List.append_assoc, pushP3EF3List] using hih

private theorem p3_fn7_loop3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (k : Nat) (hkMax : k < 256 ^ 8) (done todo : List P3EF3) (r alt : List ByteArray)
    (htodo1 : 1 ≤ todo.length) (hsum : done.length + todo.length = k) :
    RunsTo (21 * todo.length)
      { ops := p3FnOps_7, ip := 91, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat done.length) :: encodeScriptNum (Int.ofNat k) ::
                 pushP3EF3List (done ++ todo) r,
        altStack := alt,
        controlStack := .loop 90 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_7, ip := 112, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat k) ::
                 pushP3EF3List (todo.reverse ++ done) r,
        altStack := alt,
        controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 90 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction todo generalizing done with
  | nil => simp at htodo1
  | cons a xs ih =>
    have hfitJ : FitsNum (Int.ofNat done.length) := p3c_fits_nat done.length (by simp at hsum; omega)
    have hfitK : FitsNum (Int.ofNat k) := p3c_fits_nat k (by omega)
    have hfit3J : FitsNum (Int.ofNat done.length * Int.ofNat 3) := by
      rw [show Int.ofNat done.length * Int.ofNat 3 = Int.ofNat (done.length * 3) from by simp only [Int.ofNat_eq_natCast]; omega]
      exact p3c_fits_nat (done.length * 3) (by simp at hsum; omega)
    have hdVal : Int.ofNat done.length * Int.ofNat 3 + Int.ofNat 4 = Int.ofNat (3 * done.length + 4) := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hd1 : Int.ofNat (3 * done.length + 4) + 1 = Int.ofNat (3 * done.length + 5) := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hfitD : FitsNum (Int.ofNat (3 * done.length + 4)) := p3c_fits_nat (3 * done.length + 4) (by simp at hsum; omega)
    have hfitD1 : FitsNum (Int.ofNat (3 * done.length + 5)) := p3c_fits_nat (3 * done.length + 5) (by simp at hsum; omega)
    have ⟨hrm0, hrm1, hrm2⟩ := p3_roll_ef3_tail a done (pushP3EF3List xs r)
    have hpreEq : done ++ (a :: xs) = (done ++ [a]) ++ xs := by simp [List.append_assoc]
    have hrmRoll0 :
        removeAt (3 * done.length + 5) (encodeScriptNum (Int.ofNat (3 * done.length + 4)) ::
          encodeScriptNum (Int.ofNat done.length) :: encodeScriptNum (Int.ofNat k) ::
          pushP3EF3List (done ++ [a]) (pushP3EF3List xs r)) =
        some (encodeScriptNum a.c0,
          encodeScriptNum (Int.ofNat (3 * done.length + 4)) ::
          encodeScriptNum (Int.ofNat done.length) :: encodeScriptNum (Int.ofNat k) ::
          pushP3EF3List done (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: pushP3EF3List xs r)) := by
      have h3 : 3 * done.length + 5 = (3 * done.length + 2) + 3 := by omega
      rw [h3]; simp only [removeAt, hrm0]
    have hrmRoll1 :
        removeAt (3 * done.length + 5) (encodeScriptNum a.c0 :: encodeScriptNum (Int.ofNat (3 * done.length + 4)) ::
          encodeScriptNum (Int.ofNat done.length) :: encodeScriptNum (Int.ofNat k) ::
          pushP3EF3List done (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: pushP3EF3List xs r)) =
        some (encodeScriptNum a.c1,
          encodeScriptNum a.c0 :: encodeScriptNum (Int.ofNat (3 * done.length + 4)) ::
          encodeScriptNum (Int.ofNat done.length) :: encodeScriptNum (Int.ofNat k) ::
          pushP3EF3List done (encodeScriptNum a.c2 :: pushP3EF3List xs r)) := by
      have h4 : 3 * done.length + 5 = (3 * done.length + 1) + 4 := by omega
      rw [h4]; simp only [removeAt, hrm1]
    have hrmRoll2 :
        removeAt (3 * done.length + 4) (encodeScriptNum a.c1 :: encodeScriptNum a.c0 ::
          encodeScriptNum (Int.ofNat done.length) :: encodeScriptNum (Int.ofNat k) ::
          pushP3EF3List done (encodeScriptNum a.c2 :: pushP3EF3List xs r)) =
        some (encodeScriptNum a.c2,
          encodeScriptNum a.c1 :: encodeScriptNum a.c0 ::
          encodeScriptNum (Int.ofNat done.length) :: encodeScriptNum (Int.ofNat k) ::
          pushP3EF3List done (pushP3EF3List xs r)) := by
      have h4 : 3 * done.length + 4 = (3 * done.length) + 4 := by omega
      rw [h4]; simp only [removeAt, hrm2]
    have hstep1 :
        RunsTo 20
          { ops := p3FnOps_7, ip := 91, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat done.length) :: encodeScriptNum (Int.ofNat k) ::
                     pushP3EF3List (done ++ a :: xs) r,
            altStack := alt, controlStack := .loop 90 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := p3FnOps_7, ip := 111, codeSep := cs,
            stack := encodeBool (decide (Int.ofNat k = Int.ofNat (done.length + 1))) ::
                     encodeScriptNum (Int.ofNat (done.length + 1)) :: encodeScriptNum (Int.ofNat k) ::
                     pushP3EF3List ((a :: done) ++ xs) r,
            altStack := alt, controlStack := .loop 90 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      rw [hpreEq, pushP3EF3List_append]
      apply rt_cast_cost (by decide :
          1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))) = 20)
      apply rt_dup hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 11 (by decide))
      apply rt_smallInt 3 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 12 (by decide))
      apply rt_mul hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 13 (by decide)) hfitJ (fitsNum_small 3 (by decide)) hfit3J
      apply rt_smallInt 4 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 14 (by decide))
      apply rt_add hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 15 (by decide)) hfit3J (fitsNum_small 4 (by decide)) (by rw [hdVal]; exact hfitD)
      rw [hdVal]
      apply rt_dup hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 16 (by decide))
      apply rt_1add hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 17 (by decide)) hfitD (by rw [hd1]; exact hfitD1)
      rw [hd1]
      apply rt_roll hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 18 (by decide)) hfitD1 hrmRoll0
      apply rt_over hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 19 (by decide))
      apply rt_1add hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 20 (by decide)) hfitD (by rw [hd1]; exact hfitD1)
      rw [hd1]
      apply rt_roll hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 21 (by decide)) hfitD1 hrmRoll1
      apply rt_rot hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 22 (by decide))
      apply rt_roll hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 23 (by decide)) hfitD hrmRoll2
      apply rt_smallInt 4 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 24 (by decide))
      apply rt_roll hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 25 (by decide)) (fitsNum_small 4 (by decide)) rfl
      apply rt_smallInt 4 hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 26 (by decide))
      apply rt_roll hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 27 (by decide)) (fitsNum_small 4 (by decide)) rfl
      apply rt_1add hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 28 (by decide)) hfitJ (by rw [show (Int.ofNat done.length + 1 : Int) = Int.ofNat (done.length + 1) from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3c_fits_nat (done.length + 1) (by simp at hsum; omega))
      rw [show (Int.ofNat done.length + 1 : Int) = Int.ofNat (done.length + 1) from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_2dup hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 29 (by decide))
      apply rt_numEq hcfg hact1 (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 30 (by decide)) hfitK (p3c_fits_nat (done.length + 1) (by simp at hsum; omega))
      have hEqL : pushP3EF3List ((a :: done) ++ xs) r = pushP3EF3 a (pushP3EF3List done (pushP3EF3List xs r)) := by
        simp [pushP3EF3List, pushP3EF3List_append]
      rw [hEqL]
      exact runsTo_refl _
    cases xs with
    | nil =>
      have hkEq : done.length + 1 = k := by simp at hsum; omega
      apply rt_cast_cost (by omega : 20 + 1 = 21 * 1)
      apply runsTo_trans hstep1
      rw [hkEq]
      simpa using runsTo_until_exit
        { ops := p3FnOps_7, ip := 111, codeSep := cs,
          stack := encodeBool (decide (Int.ofNat k = Int.ofNat k)) ::
                   encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat k) ::
                   pushP3EF3List ((a :: done) ++ []) r,
          altStack := alt, controlStack := .loop 90 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        90 ctrl _ _ rfl hact (p3_fn7_lt 111 (by decide)) (p3c_get_eq rfl _ _ _ (p3Fn7_op_c2 31 (by decide))) rfl rfl (by
          simp [decide_true, encodeBool, toBool, toBoolBytes])
    | cons b bs =>
      have hneq : decide (Int.ofNat k = Int.ofNat (done.length + 1)) = false := by
        simp at hsum
        exact decide_eq_false (by simp only [Int.ofNat_eq_natCast]; omega)
      apply rt_cast_cost (by omega : 20 + (1 + 21 * (bs.length + 1)) = 21 * (bs.length + 1 + 1))
      apply runsTo_trans hstep1
      rw [hneq]
      have hcont := runsTo_until_continue
        { ops := p3FnOps_7, ip := 111, codeSep := cs,
          stack := encodeBool false ::
                   encodeScriptNum (Int.ofNat (done.length + 1)) :: encodeScriptNum (Int.ofNat k) ::
                   pushP3EF3List ((a :: done) ++ b :: bs) r,
          altStack := alt, controlStack := .loop 90 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        90 ctrl _ _ rfl hact (p3_fn7_lt 111 (by decide)) (p3c_get_eq rfl _ _ _ (p3Fn7_op_c2 31 (by decide))) rfl rfl rfl
      apply runsTo_trans hcont
      have hih := ih (a :: done) (by simp) (by simp at hsum ⊢; omega)
      simpa [List.length_cons, List.reverse_cons, List.append_assoc] using hih

private theorem p3_fn7_step_lens (z : P3EF3) (g w : Int) (xs adds subs : List P3EF3) :
    (p3Fn7Step z g w xs adds subs).1.length = adds.length + xs.length ∧
    (p3Fn7Step z g w xs adds subs).2.length = subs.length + xs.length := by
  induction xs generalizing w adds subs with
  | nil => simp [p3Fn7Step]
  | cons x xs ih =>
    simp only [p3Fn7Step]
    have ⟨h1, h2⟩ := ih (fpMul w g) (P3EF3.add x (P3EF3.scale (P3EF3.mul x z) w) :: adds)
      (P3EF3.sub x (P3EF3.scale (P3EF3.mul x z) w) :: subs)
    simp at h1 h2 ⊢; omega

/-- **Certified `fn[7]` (`id=0x27`, 113 ops, `248 * k - 8` steps):**
    General `k`-element (`k ≥ 2`) radix-2 EF3 butterfly expanding `[x_{k-1}, ..., x_0]` into
    `p3Fn7Out z g w [x_0, ..., x_{k-1}] = subsRev ++ addsRev`. -/
theorem cert_p3_fn7 :
    FnSpec p3FnOps_7 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (g w : Int) (z : P3EF3) (xs : List P3EF3) (r : List ByteArray),
        2 ≤ k ∧ k < 256 ^ 8 ∧ xs.length = k ∧
        FpCanon g ∧ FpCanon w ∧ z.canonical ∧ (∀ x ∈ xs, x.canonical) ∧
        cost = 248 * k - 8 ∧
        sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat k) ::
              encodeScriptNum g :: encodeScriptNum w ::
              pushP3EF3 z (pushP3EF3List xs.reverse r) ∧
        sout = pushP3EF3List (p3Fn7Out z g w xs) r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, k, g, w, z, xs, r, hk2, hkMax, hxsLen, hg, hw, hz, hxsCanon, rfl, rfl, rfl⟩
  have hbeg0 : RunsTo 1
      { ops := p3FnOps_7, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat k) ::
                 encodeScriptNum g :: encodeScriptNum w :: pushP3EF3 z (pushP3EF3List xs.reverse r),
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_7, ip := 1, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat xs.length) :: encodeScriptNum (Int.ofNat k) ::
                 encodeScriptNum g :: encodeScriptNum w :: pushP3EF3 z (pushP3EF3List ([] ++ xs.reverse) r),
        altStack := pushP3EF3Alt [] altOut, controlStack := .loop 0 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [hxsLen]; exact runsTo_begin _ rfl hact (p3_fn7_lt 0 (by decide)) (p3Fn7_op_c0 0 (by decide))
  rcases p3_fn7_loop1 tx idx cfg hcfg fnOut htbl cs ctrl hact k g z r (by omega) hkMax hg hz xs [] [] w altOut
    (by omega) (by simp; omega) hw hxsCanon with ⟨wEnd, hloop1⟩
  rw [hxsLen] at hloop1
  generalize hresEq : p3Fn7Step z g w xs [] [] = res at hloop1
  rcases res with ⟨adds, subs⟩
  have hlenS : subs.length = k := by
    have := (p3_fn7_step_lens z g w xs [] []).2
    rw [hresEq] at this; simp at this; omega
  have hloop2 := p3_fn7_loop2 tx idx cfg hcfg fnOut cs ctrl hact k hkMax subs adds r altOut (by omega) (by omega)
  rw [hlenS] at hloop2
  cases hrev : subs.reverse with
  | nil =>
    have : subs.reverse.length = 0 := by rw [hrev]; rfl
    rw [List.length_reverse] at this; omega
  | cons s0 sRest =>
    have hsRestLen : sRest.length = k - 1 := by
      have : (s0 :: sRest).length = subs.reverse.length := by rw [hrev]
      rw [List.length_reverse] at this; change sRest.length + 1 = subs.length at this; omega
    have hloop3 := p3_fn7_loop3 tx idx cfg hcfg fnOut cs ctrl hact k hkMax [s0] sRest (pushP3EF3List adds r) altOut
      (by omega) (by simp; omega)
    rw [hsRestLen] at hloop3
    have hrevBack : sRest.reverse ++ [s0] = subs := by
      have h := congrArg List.reverse hrev
      rw [List.reverse_reverse, List.reverse_cons] at h
      exact h.symm
    have houtEq : p3Fn7Out z g w xs = subs ++ adds := by
      unfold p3Fn7Out; rw [hresEq]
    apply rt_cast_cost (by omega : 1 + (216 * k + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (11 * k + (1 + (1 + (1 + (21 * (k - 1) + (1 + 0))))))))))))))) = 248 * k - 8)
    apply runsTo_trans hbeg0
    rw [hxsLen]
    apply runsTo_trans hloop1
    -- ip 69..75: drop 0, toAlt k, 2drop, 2drop, drop, fromAlt k, dup
    apply rt_drop hact (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 29 (by decide))
    apply rt_toAlt hact (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 30 (by decide))
    apply rt_2drop hact (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 31 (by decide))
    apply rt_2drop hact (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 32 (by decide))
    apply rt_drop hact (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 33 (by decide))
    apply rt_fromAlt hact (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 34 (by decide))
    apply rt_dup hact (p3_fn7_lt _ (by decide)) (p3Fn7_op_c1 35 (by decide))
    apply runsTo_trans (runsTo_begin
      { ops := p3FnOps_7, ip := 76, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat k) :: pushP3EF3List adds r,
        altStack := pushP3EF3Alt subs altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      rfl hact (p3_fn7_lt 76 (by decide)) (p3c_get_eq rfl _ _ _ (p3Fn7_op_c1 36 (by decide))))
    dsimp only
    apply runsTo_trans hloop2
    -- ip 88..90: drop 0, push 1, begin
    apply rt_drop hact (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 8 (by decide))
    apply rt_smallInt 1 hact (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 9 (by decide))
    apply runsTo_trans (runsTo_begin
      { ops := p3FnOps_7, ip := 90, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 1) :: encodeScriptNum (Int.ofNat k) :: pushP3EF3List (subs.reverse ++ adds) r,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      rfl hact (p3_fn7_lt 90 (by decide)) (p3c_get_eq rfl _ _ _ (p3Fn7_op_c2 10 (by decide))))
    dsimp only
    rw [pushP3EF3List_append, hrev]
    rw [show ([s0] : List P3EF3).length = 1 from rfl] at hloop3
    apply runsTo_trans hloop3
    apply rt_2drop hact (p3_fn7_lt _ (by decide)) (p3Fn7_op_c2 32 (by decide))
    rw [hrevBack, ← pushP3EF3List_append, ← houtEq]
    exact runsTo_refl _

end CashVM.Plonky3D28Cert
