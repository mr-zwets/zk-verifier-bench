import CashVM.WhirD13V2Cert
import Air.PrivateSpendM1
import MiniVmV3AirBridge

/-!
# WhirD13V2AirBridge — End-to-End Deployed Bytecode → `Air.PrivateSpendM1` → `M1Valid` Bridge

Closes the AIR-to-bytecode gap for shipped **`whir-m1-d13-v2`**
(`stark/submission/private-spend.open-system.bch-2026.128/whir-m1-d13-v2`,
`35,925 B` total tx, `1` tx, `4` inputs, `9,598 B` deployed bytecode:
`70 B` `R.hex` + `9,528 B` `blob1.hex`, `116 / 116` `OP_DEFINE` functions = 100.0% certified)
with a pure-kernel Lean 4 proof chain:

1. **Exact Constant & Linear-Layer Parity (`CashVM` ↔ `Air.PrivateSpendM1`):**
   proves bit-for-bit agreement between `CashVM.WhirD13Spec`/`CashVM.WhirD13V2Spec` and
   `Air.PrivateSpendM1` for all Poseidon2-Gl-8 round constants (`rcPhaseV2`), internal diagonal
   (`MATRIX_DIAG_8`), nullifier IV (`IV_NF`), hardcoded Merkle root (`ROOT_T0`), `inv105`,
   and all linear layers (`m4Spec`, `meSpec`, `m4Inv35Spec`, `meInvSpec`, `miSpec`) plus the
   128-row 3+1-phase cyclic shift bijection `evalShiftTSpec`.
2. **Exact 109-Constraint Equivalence (`evalAirV2Spec_eq_ef3Horner_m1`):**
   proves that on ANY active row `(slot : Fin 32, phase : Fin 3)` lifted from `Air.Fp` and ANY
   canonical cubic-extension Fiat-Shamir challenge `alpha : EF3`, `CashVM.WhirD13V2Spec.evalAirV2Spec`
   equals `EF3.horner alpha ((Air.PrivateSpendM1.whirM1AirConstraints slot phase col nxt ROOT_T0 (decodeNf4 nf)).map liftFp)`
   across all 3 phases (`49` Phase-0 + `32` Phase-1 + `28` Phase-2 = `109` constraints).
   Specialized to base-field challenges `liftFp a`, it matches `liftFp (Air.PrivateSpendM1.evalAirV2 ...)` identically!
3. **Deployed `blob1.hex` / `fn113` (`EVAL_AIR`) Bridge (`whirD13v2_deployed_evalAir_ef3_eq_airV2`):**
   connects shipped `whirD13v2_blob1` (`SHA-256` pinned, `116` `OP_DEFINE`s installed via
   `whirD13v2_blob1_install_table`, `fn 113` = `0x71 ↦ v2FnBody_113` decoded to `v2FnOps_113`,
   cost `31,844` CashVM steps via `cert_v2_fn113_EVAL_AIR`) directly to `Air.PrivateSpendM1.whirM1AirConstraints`.
4. **End-to-End Capstone Theorem (`whirD13v2_deployed_bytecode_implies_m1_valid`):**
   combining deployed `v2FnOps_113` returning `(0, 0, 0)` across all `32 × 3 = 96` active rows
   and `109` distinct base-field challenges `{0..108} ⊂ Fp`, the pure-kernel polynomial root bound
   (`MiniVmV3AirBridge.hornerFp_all_zero_of_roots`), and `Air.PrivateSpendM1.air_satisfies_implies_m1_valid_t0`
   proves **`Air.PrivateSpendM1.M1Valid Air.PrivateSpendM1.ROOT_T0 (decodeNf4 nf)`** — i.e., valid
   depth-30 Poseidon2-Gl-8 Merkle membership in `ROOT_T0` + exact nullifier binding!
5. **Completeness (`m1_witness_implies_deployed_evalAir_zero`):**
   every valid `M1` witness constructively builds `buildM1Trace` on which deployed `v2FnOps_113`
   evaluates to `(0, 0, 0)` for every `(slot, phase)` and every canonical `alpha : EF3`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace WhirD13V2AirBridge

open CashVM CashVM.Hoare CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open MiniVmV3AirBridge

/-! ## Section 1: Additional `liftFp` Algebra & Exact Poseidon2 Constant Parity -/

theorem liftFp_ef3OneMinus (x : Air.Fp) :
    liftFp (1 - x) = EF3.oneMinus (liftFp x) := by
  rw [liftFp_sub, liftFp_one]; rfl

theorem liftFp_ef3OfBase_nat (n : Nat) :
    liftFp (Air.Fp.ofNat n) = EF3.ofBase (Int.ofNat n) :=
  liftFp_ofNat n

theorem liftFp_ef3OfBase_val (x : Air.Fp) :
    liftFp x = EF3.ofBase (Int.ofNat x.val) := by
  rw [← liftFp_ef3OfBase_nat, Air.Fp.ofNat_val_eq]

theorem liftFp_ef3Scale (x : Air.Fp) (k : Nat) :
    liftFp (x * Air.Fp.ofNat k) = EF3.scale (liftFp x) (Int.ofNat k) :=
  liftFp_scale x k

theorem liftFp_ef3Scale_val (x y : Air.Fp) :
    liftFp (x * y) = EF3.scale (liftFp x) (Int.ofNat y.val) := by
  conv => lhs; rw [← Air.Fp.ofNat_val_eq y]
  exact liftFp_ef3Scale x y.val

theorem liftFp_ef3AddBase_1 (x : Air.Fp) :
    liftFp (x + 1) = EF3.addBase (liftFp x) 1 := by
  have hz : (0 : Int) % CashVM.WhirD13Spec.P = 0 := by decide
  rw [liftFp_add, liftFp_one]
  unfold EF3.add EF3.addBase EF3.one liftFp fAdd
  dsimp only
  rw [Int.add_zero, hz]

theorem liftFp_sbox7 (x : Air.Fp) :
    liftFp (Air.Fp.sbox7 x) = EF3.sbox7 (liftFp x) := by
  unfold Air.Fp.sbox7 EF3.sbox7 EF3.sq
  simp only [liftFp_mul]

private theorem liftFp_sc_2 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 2) = EF3.scale (liftFp x) 2 := liftFp_ef3Scale x 2
private theorem liftFp_sc_3 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 3) = EF3.scale (liftFp x) 3 := liftFp_ef3Scale x 3
private theorem liftFp_sc_4 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 4) = EF3.scale (liftFp x) 4 := liftFp_ef3Scale x 4
private theorem liftFp_sc_11 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 11) = EF3.scale (liftFp x) 11 := liftFp_ef3Scale x 11
private theorem liftFp_sc_17 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 17) = EF3.scale (liftFp x) 17 := liftFp_ef3Scale x 17

/-- Exact parity of all `3 × 32 = 96` phase-indexed Poseidon2 round constants `rcPhaseV2`. -/
theorem rcPhaseV2_int_eq (p : Fin 3) (c : Fin 32) :
    rcPhaseV2 p.val c.val = Int.ofNat (Air.PrivateSpendM1.rcPhaseV2 p.val c.val).val := by
  revert p c; decide

/-- Exact parity of all 8 Poseidon2 internal diagonal entries `MATRIX_DIAG_8`. -/
theorem matrix_diag_8_int_eq (j : Fin 8) :
    MATRIX_DIAG_8.getD j.val 0 = Int.ofNat (Air.PrivateSpendM1.MATRIX_DIAG_8.getD j.val 0).val := by
  revert j; decide

/-- Exact parity of all 4 nullifier IV lanes `IV_NF`. -/
theorem iv_nf_int_eq (k : Fin 4) :
    IV_NF.getD k.val 0 = Int.ofNat (Air.PrivateSpendM1.IV_NF k).val := by
  revert k; decide

/-- Exact parity of all 4 hardcoded Merkle root lanes `ROOT_T0`. -/
theorem root_t0_int_eq (j : Fin 4) :
    ROOT_T0.getD j.val 0 = Int.ofNat (Air.PrivateSpendM1.ROOT_T0 j).val := by
  revert j; decide

/-- Exact parity of `105⁻¹ mod P` (`inv105` vs `Air.PrivateSpendM1.INV_105`). -/
theorem inv105_int_eq :
    inv105 = Int.ofNat Air.PrivateSpendM1.INV_105.val := by
  decide

/-! ## Section 2: Exact Linear-Layer & Shift Bijection Bridges (`m4`, `me`, `m4Inv35`, `meInv`, `mi`, `evalShiftT`) -/

private theorem arr_ofFn_getD {α : Type} (n : Nat) (f : Fin n → α) (d : α) (i : Nat) (hi : i < n) :
    (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [Array.getD, hi]

private theorem arr_ofFn8_set0 {α : Type} (f : Fin 8 → α) (v : α) :
    (Array.ofFn (n := 8) f).set! 0 v = Array.ofFn (n := 8) (fun i => if i.val = 0 then v else f i) := by
  apply Array.ext
  · simp
  · intro i _ hi2
    have hi : i < 8 := by simp at hi2; exact hi2
    simp only [Array.set!, Array.setIfInBounds, Array.size_ofFn, show (0 : Nat) < 8 by decide, ↓reduceDIte,
               Array.getElem_set, Array.getElem_ofFn]
    by_cases h0 : 0 = i
    · subst h0; simp
    · have hne : i ≠ 0 := fun h => h0 h.symm
      simp [h0, hne]

theorem liftFp_m4 (x0 x1 x2 x3 : Air.Fp) :
    m4Spec (liftFp x0) (liftFp x1) (liftFp x2) (liftFp x3) =
      let r := Air.PrivateSpendM1.m4 x0 x1 x2 x3
      (liftFp r.1, liftFp r.2.1, liftFp r.2.2.1, liftFp r.2.2.2) := by
  unfold m4Spec Air.PrivateSpendM1.m4
  dsimp only
  simp only [← liftFp_sc_2, ← liftFp_sc_3, ← liftFp_add]

theorem liftFp_me (x : Fin 8 → Air.Fp) :
    meSpec (Array.ofFn (n := 8) fun i => liftFp (x i)) =
      Array.ofFn (n := 8) fun j => liftFp (Air.PrivateSpendM1.me x j) := by
  unfold meSpec Air.PrivateSpendM1.me
  simp only [arr_ofFn_getD 8 _ _ 0 (by decide), arr_ofFn_getD 8 _ _ 1 (by decide),
             arr_ofFn_getD 8 _ _ 2 (by decide), arr_ofFn_getD 8 _ _ 3 (by decide),
             arr_ofFn_getD 8 _ _ 4 (by decide), arr_ofFn_getD 8 _ _ 5 (by decide),
             arr_ofFn_getD 8 _ _ 6 (by decide), arr_ofFn_getD 8 _ _ 7 (by decide),
             liftFp_m4]
  simp only [← liftFp_add]
  apply Array.ext
  · simp
  · intro i hi1 _
    have hilt : i < 8 := by simp at hi1; exact hi1
    simp only [Array.getElem_ofFn]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem liftFp_me_getD (x : Fin 8 → Air.Fp) (j : Fin 8) :
    (meSpec (Array.ofFn (n := 8) fun i => liftFp (x i))).getD j.val EF3.zero =
      liftFp (Air.PrivateSpendM1.me x j) := by
  rw [liftFp_me, arr_ofFn_getD 8 _ _ j.val j.isLt]

theorem liftFp_m4Inv35Row (a b c d : Air.Fp) :
    m4Inv35RowSpec (liftFp a) (liftFp b) (liftFp c) (liftFp d) =
      liftFp (Air.PrivateSpendM1.m4Inv35Row a b c d) := by
  unfold m4Inv35RowSpec Air.PrivateSpendM1.m4Inv35Row
  simp only [← liftFp_sc_17, ← liftFp_sc_3, ← liftFp_sc_4, ← liftFp_sc_11, ← liftFp_add, ← liftFp_sub]

theorem liftFp_m4Inv35 (x0 x1 x2 x3 : Air.Fp) :
    m4Inv35Spec (liftFp x0) (liftFp x1) (liftFp x2) (liftFp x3) =
      let r := Air.PrivateSpendM1.m4Inv35 x0 x1 x2 x3
      (liftFp r.1, liftFp r.2.1, liftFp r.2.2.1, liftFp r.2.2.2) := by
  unfold m4Inv35Spec Air.PrivateSpendM1.m4Inv35
  dsimp only
  simp only [liftFp_m4Inv35Row]

theorem liftFp_meInv (c : Fin 8 → Air.Fp) :
    meInvSpec (Array.ofFn (n := 8) fun i => liftFp (c i)) =
      Array.ofFn (n := 8) fun j => liftFp (Air.PrivateSpendM1.meInv c j) := by
  unfold meInvSpec Air.PrivateSpendM1.meInv
  simp only [arr_ofFn_getD 8 _ _ 0 (by decide), arr_ofFn_getD 8 _ _ 1 (by decide),
             arr_ofFn_getD 8 _ _ 2 (by decide), arr_ofFn_getD 8 _ _ 3 (by decide),
             arr_ofFn_getD 8 _ _ 4 (by decide), arr_ofFn_getD 8 _ _ 5 (by decide),
             arr_ofFn_getD 8 _ _ 6 (by decide), arr_ofFn_getD 8 _ _ 7 (by decide),
             ← liftFp_sc_2, ← liftFp_sub, liftFp_m4Inv35, inv105_int_eq, ← liftFp_ef3Scale_val]
  apply Array.ext
  · simp
  · intro i hi1 _
    have hilt : i < 8 := by simp at hi1; exact hi1
    simp only [Array.getElem_ofFn]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem liftFp_meInv_getD (c : Fin 8 → Air.Fp) (j : Fin 8) :
    (meInvSpec (Array.ofFn (n := 8) fun i => liftFp (c i))).getD j.val EF3.zero =
      liftFp (Air.PrivateSpendM1.meInv c j) := by
  rw [liftFp_meInv, arr_ofFn_getD 8 _ _ j.val j.isLt]

theorem liftFp_mi (x : Fin 8 → Air.Fp) :
    miSpec (Array.ofFn (n := 8) fun i => liftFp (x i)) =
      Array.ofFn (n := 8) fun j => liftFp (Air.PrivateSpendM1.mi x j) := by
  unfold miSpec Air.PrivateSpendM1.mi
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from by decide]
  simp only [List.foldl_cons, List.foldl_nil,
             arr_ofFn_getD 8 _ _ 0 (by decide), arr_ofFn_getD 8 _ _ 1 (by decide),
             arr_ofFn_getD 8 _ _ 2 (by decide), arr_ofFn_getD 8 _ _ 3 (by decide),
             arr_ofFn_getD 8 _ _ 4 (by decide), arr_ofFn_getD 8 _ _ 5 (by decide),
             arr_ofFn_getD 8 _ _ 6 (by decide), arr_ofFn_getD 8 _ _ 7 (by decide),
             ← liftFp_zero, ← liftFp_add, Air.Fp.zero_add]
  apply Array.ext
  · simp
  · intro i hi1 _
    have hilt : i < 8 := by simp at hi1; exact hi1
    simp only [Array.getElem_ofFn, arr_ofFn_getD 8 _ _ i hilt]
    rw [matrix_diag_8_int_eq ⟨i, hilt⟩, ← liftFp_ef3Scale_val, ← liftFp_add]

theorem liftFp_evalShiftT (x y : Fin 7 → Air.Fp) :
    CashVM.WhirD13Spec.evalShiftTSpec
      (Array.ofFn (n := 7) fun i => liftFp (x i))
      (Array.ofFn (n := 7) fun i => liftFp (y i)) =
    liftFp (Air.PrivateSpendM1.evalWhirShiftT ((List.finRange 7).map x) ((List.finRange 7).map y)) := by
  unfold CashVM.WhirD13Spec.evalShiftTSpec evalEqSpec Air.PrivateSpendM1.evalWhirShiftT
  have h5 : List.range 5 = [0, 1, 2, 3, 4] := by decide
  have hf7 : List.finRange 7 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] := by decide
  rw [h5, hf7]
  simp only [List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero,
             List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil,
             List.getD_cons_succ, List.getD_cons_zero,
             arr_ofFn_getD 7 _ _ 0 (by decide), arr_ofFn_getD 7 _ _ 1 (by decide),
             arr_ofFn_getD 7 _ _ 2 (by decide), arr_ofFn_getD 7 _ _ 3 (by decide),
             arr_ofFn_getD 7 _ _ 4 (by decide), arr_ofFn_getD 7 _ _ 5 (by decide),
             arr_ofFn_getD 7 _ _ 6 (by decide)]
  have heqF : ∀ a b : Air.Fp, EF3.eqFactor (liftFp a) (liftFp b) = liftFp (Air.PrivateSpendM1.eqBitM1 a b) := by
    intro a b; unfold EF3.eqFactor Air.PrivateSpendM1.eqBitM1
    simp only [← liftFp_ef3OneMinus, ← liftFp_mul, ← liftFp_add]
  simp only [heqF, ← liftFp_zero, ← liftFp_one, ← liftFp_ef3OneMinus, ← liftFp_ef3AddBase_1,
             ← liftFp_mul, ← liftFp_sub, ← liftFp_add]

/-! ## Section 3: Row Coordinate / Nullifier Encoders & Boolean Selector Lemmas -/

/-- 7-bit boolean hypercube row coordinate `(slot[0..4], phase[0..1]) : Fin 7 → Air.Fp`. -/
def m1RowCoord (slot : Fin 32) (phase : Fin 3) : Fin 7 → Air.Fp :=
  fun i =>
    if i.val < 5 then Air.Fp.ofBool ((slot.val / 2 ^ i.val) % 2 == 1)
    else Air.Fp.ofBool ((phase.val / 2 ^ (i.val - 5)) % 2 == 1)

/-- Encode `(slot, phase)` as a 168-byte (`7 × 24 B`) `EF3` coordinate buffer. -/
def encodeM1RowCoord (slot : Fin 32) (phase : Fin 3) : ByteArray :=
  encodeFpVec (m1RowCoord slot phase)

/-- Decode a 32-byte nullifier buffer (`4 × u64le`) into `Fin 4 → Air.Fp`. -/
def decodeNf4 (nf : ByteArray) : Fin 4 → Air.Fp :=
  fun j => Air.Fp.ofNat (CashVM.decodeNatLE (nf.extract (8 * j.val) (8 * (j.val + 1))).data.toList)

theorem encodeFpVec_ofFn {n : Nat} (f : Fin n → Air.Fp) :
    (Array.ofFn (n := n) fun i => decodeEF3_24 ((encodeFpVec f).extract (24 * i.val) (24 * (i.val + 1)))) =
      Array.ofFn (n := n) fun i => liftFp (f i) := by
  apply Array.ext
  · simp
  · intro i hi1 _
    have hi : i < n := by simp at hi1; exact hi1
    simp only [Array.getElem_ofFn]
    unfold encodeFpVec
    have hlen : (((List.finRange n).map f).map liftFp).length = n := by simp
    rw [encodeEF3List_extract _ i (by omega)]
    have hget : ((((List.finRange n).map f).map liftFp)[i]'(by omega)) = liftFp (f ⟨i, hi⟩) := by
      simp only [List.getElem_map, List.getElem_finRange]; rfl
    rw [hget, decodeEF3_24_encodeEF3_24 _ (liftFp_canon _)]

theorem encodeM1RowCoord_size (slot : Fin 32) (phase : Fin 3) :
    (encodeM1RowCoord slot phase).size = 168 :=
  encodeFpVec_size (m1RowCoord slot phase)

theorem encodeM1RowCoord_canon (slot : Fin 32) (phase : Fin 3) :
    ∀ i < 7, (decodeEF3_24 ((encodeM1RowCoord slot phase).extract (24 * i) (24 * (i + 1)))).canonical :=
  encodeFpVec_canon (m1RowCoord slot phase)

private theorem m1RowCoord_phase_sels (slot : Fin 32) (phase : Fin 3) :
    let rArr := Array.ofFn (n := 7) fun i => liftFp (m1RowCoord slot phase i)
    EF3.mul (EF3.oneMinus (rArr.getD 5 EF3.zero)) (EF3.oneMinus (rArr.getD 6 EF3.zero)) =
      (if phase.val = 0 then EF3.one else EF3.zero) ∧
    EF3.mul (rArr.getD 5 EF3.zero) (EF3.oneMinus (rArr.getD 6 EF3.zero)) =
      (if phase.val = 1 then EF3.one else EF3.zero) ∧
    EF3.mul (EF3.oneMinus (rArr.getD 5 EF3.zero)) (rArr.getD 6 EF3.zero) =
      (if phase.val = 2 then EF3.one else EF3.zero) := by
  dsimp only
  rw [arr_ofFn_getD 7 _ _ 5 (by decide), arr_ofFn_getD 7 _ _ 6 (by decide)]
  unfold m1RowCoord
  simp only [show ¬ ((5 : Nat) < 5) by decide, show ¬ ((6 : Nat) < 5) by decide, ↓reduceIte]
  clear slot; revert phase; decide

private theorem m1RowCoord_slot_sels (slot : Fin 32) (phase : Fin 3) :
    let rArr := Array.ofFn (n := 7) fun i => liftFp (m1RowCoord slot phase i)
    let tail0 := (List.range 4).foldl (fun acc k => EF3.mul acc (EF3.oneMinus (rArr.getD (k + 1) EF3.zero))) EF3.one
    EF3.mul (EF3.oneMinus (rArr.getD 0 EF3.zero)) tail0 = liftFp (if slot.val = 0 then 1 else 0) ∧
    EF3.mul (rArr.getD 0 EF3.zero) tail0 = liftFp (if slot.val = 1 then 1 else 0) := by
  dsimp only
  rw [show List.range 4 = [0, 1, 2, 3] from by decide]
  simp only [List.foldl_cons, List.foldl_nil,
             arr_ofFn_getD 7 _ _ 0 (by decide), arr_ofFn_getD 7 _ _ 1 (by decide),
             arr_ofFn_getD 7 _ _ 2 (by decide), arr_ofFn_getD 7 _ _ 3 (by decide),
             arr_ofFn_getD 7 _ _ 4 (by decide)]
  unfold m1RowCoord
  simp only [show (0 : Nat) < 5 by decide, show (1 : Nat) < 5 by decide,
             show (2 : Nat) < 5 by decide, show (3 : Nat) < 5 by decide,
             show (4 : Nat) < 5 by decide, ↓reduceIte]
  clear phase; revert slot; decide

/-! ## Section 4: `EF3` Horner Helpers & Exact 109-Constraint Equivalence -/

private theorem ef3_zero_canon : EF3.zero.canonical := by
  unfold EF3.zero EF3.canonical FpCanon P; decide

private theorem ef3_add_zero (a : EF3) (ha : a.canonical) : EF3.add a EF3.zero = a := by
  cases a with | mk c0 c1 c2 =>
  unfold EF3.add EF3.zero fAdd
  simp only [Int.add_zero]
  congr 1
  · exact Int.emod_eq_of_lt ha.1.1 ha.1.2
  · exact Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2
  · exact Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2

private theorem ef3_zero_add (a : EF3) (ha : a.canonical) : EF3.add EF3.zero a = a := by
  cases a with | mk c0 c1 c2 =>
  unfold EF3.add EF3.zero fAdd
  simp only [Int.zero_add]
  congr 1
  · exact Int.emod_eq_of_lt ha.1.1 ha.1.2
  · exact Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2
  · exact Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2

private theorem ef3_mul_zero (a : EF3) : EF3.mul a EF3.zero = EF3.zero := by
  unfold EF3.mul EF3.zero; simp

private theorem ef3_zero_mul (a : EF3) : EF3.mul EF3.zero a = EF3.zero := by
  rw [EF3.mul_comm]; exact ef3_mul_zero a

private theorem ef3_mul_one (a : EF3) (ha : a.canonical) : EF3.mul a EF3.one = a := by
  cases a with | mk c0 c1 c2 =>
  unfold EF3.mul EF3.one
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
  congr 1
  · exact Int.emod_eq_of_lt ha.1.1 ha.1.2
  · exact Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2
  · exact Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2

private theorem ef3_one_mul (a : EF3) (ha : a.canonical) : EF3.mul EF3.one a = a := by
  rw [EF3.mul_comm]; exact ef3_mul_one a ha

private theorem ef3_scale_zero (k : Int) : EF3.scale EF3.zero k = EF3.zero := by
  unfold EF3.scale EF3.zero fMul; simp

private theorem ef3_scale_one (k : Int) : EF3.scale EF3.one k = EF3.ofBase k := by
  unfold EF3.scale EF3.one EF3.ofBase fMul; simp

private theorem ef3_foldl_canon (α : EF3) :
    ∀ (cs : List EF3) (acc : EF3), acc.canonical →
      (cs.foldl (fun a c => EF3.add (EF3.mul a α) c) acc).canonical
  | [], _, ha => ha
  | _ :: xs, _, _ => ef3_foldl_canon α xs _ (EF3.add_canonical _ _)

private theorem ef3_horner_canon (α : EF3) (cs : List EF3) : (EF3.horner α cs).canonical :=
  ef3_foldl_canon α cs EF3.zero ef3_zero_canon

private theorem ef3_foldl_zeros (α : EF3) :
    ∀ (cs : List EF3) (acc : EF3), acc.canonical → (∀ c ∈ cs, c = EF3.zero) →
      cs.foldl (fun a c => EF3.add (EF3.mul a α) c) acc = EF3.mul acc (EF3.pow α cs.length)
  | [], acc, hacc, _ => (ef3_mul_one acc hacc).symm
  | c :: rest, acc, _, hz => by
    simp only [List.foldl_cons, List.length_cons]
    have hc : c = EF3.zero := hz c (List.mem_cons_self ..)
    rw [hc, ef3_add_zero _ (EF3.mul_canonical _ _)]
    rw [ef3_foldl_zeros α rest (EF3.mul acc α) (EF3.mul_canonical _ _)
          (fun x hx => hz x (List.mem_cons_of_mem _ hx))]
    exact CashVM.MiniVmV3Cert.mv3_air_ef3_mul_assoc acc α (EF3.pow α rest.length)

private theorem ef3_horner_zeros (α : EF3) (cs : List EF3) (hz : ∀ c ∈ cs, c = EF3.zero) :
    EF3.horner α cs = EF3.zero := by
  unfold EF3.horner
  rw [ef3_foldl_zeros α cs EF3.zero ef3_zero_canon hz, ef3_zero_mul]

private theorem liftFp_y_phase (slot : Fin 32) (phase : Fin 3) (col : Fin 32 → Air.Fp) :
    let rArr := Array.ofFn (n := 7) fun i => liftFp (m1RowCoord slot phase i)
    let colArr := Array.ofFn (n := 32) fun i => liftFp (col i)
    let sel0 := EF3.mul (EF3.oneMinus (rArr.getD 5 EF3.zero)) (EF3.oneMinus (rArr.getD 6 EF3.zero))
    let sel1 := EF3.mul (rArr.getD 5 EF3.zero) (EF3.oneMinus (rArr.getD 6 EF3.zero))
    let sel2 := EF3.mul (EF3.oneMinus (rArr.getD 5 EF3.zero)) (rArr.getD 6 EF3.zero)
    (Array.ofFn (n := 32) fun c =>
      let rc := EF3.add (EF3.add (EF3.scale sel0 (rcPhaseV2 0 c.val)) (EF3.scale sel1 (rcPhaseV2 1 c.val)))
                        (EF3.scale sel2 (rcPhaseV2 2 c.val))
      EF3.sbox7 (EF3.add (colArr.getD c.val EF3.zero) rc)) =
    Array.ofFn (n := 32) fun c =>
      liftFp (Air.Fp.sbox7 (col c + Air.PrivateSpendM1.rcPhaseV2 phase.val c.val)) := by
  dsimp only
  have ⟨hs0, hs1, hs2⟩ := m1RowCoord_phase_sels slot phase
  rw [hs0, hs1, hs2]
  apply congrArg Array.ofFn
  funext c
  rw [arr_ofFn_getD 32 _ _ c.val c.isLt]
  have hrc : ∀ (p : Nat) (hp : p < 3),
      rcPhaseV2 p c.val = Int.ofNat (Air.PrivateSpendM1.rcPhaseV2 p c.val).val :=
    fun p hp => rcPhaseV2_int_eq ⟨p, hp⟩ c
  rcases (show phase.val = 0 ∨ phase.val = 1 ∨ phase.val = 2 by have := phase.isLt; omega) with hp | hp | hp
  · rw [hp, ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide),
        ef3_scale_one, ef3_scale_zero, ef3_scale_zero,
        hrc 0 (by decide), ← liftFp_ef3OfBase_val,
        ef3_add_zero _ (liftFp_canon _), ef3_add_zero _ (liftFp_canon _),
        ← liftFp_add, ← liftFp_sbox7]
  · rw [hp, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide),
        ef3_scale_one, ef3_scale_zero, ef3_scale_zero,
        hrc 1 (by decide), ← liftFp_ef3OfBase_val,
        ef3_zero_add _ (liftFp_canon _), ef3_add_zero _ (liftFp_canon _),
        ← liftFp_add, ← liftFp_sbox7]
  · rw [hp, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl,
        ef3_scale_one, ef3_scale_zero, ef3_scale_zero,
        hrc 2 (by decide), ← liftFp_ef3OfBase_val,
        ef3_add_zero _ ef3_zero_canon, ef3_zero_add _ (liftFp_canon _),
        ← liftFp_add, ← liftFp_sbox7]

private theorem list_range_map_eq_finRange {α : Type} (n : Nat) (f : Nat → α) (g : Fin n → α)
    (h : ∀ i : Fin n, f i.val = g i) :
    (List.range n).map f = (List.finRange n).map g := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    have hi : i < n := by simp at h1; exact h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
    exact h ⟨i, hi⟩

private theorem list_append_congr {α : Type} {a b c d : List α} (h1 : a = c) (h2 : b = d) :
    a ++ b = c ++ d := by
  rw [h1, h2]

private theorem arr_ofFn32_slice8 (f : Fin 32 → EF3) (off : Nat) (hoff : off ≤ 24) :
    (Array.ofFn (n := 8) fun i => (Array.ofFn (n := 32) f).getD (off + i.val) EF3.zero) =
      Array.ofFn (n := 8) fun i => f ⟨off + i.val, by have := i.isLt; omega⟩ := by
  apply Array.ext
  · simp
  · intro i hi1 _
    have hi : i < 8 := by simp at hi1; exact hi1
    simp only [Array.getElem_ofFn, arr_ofFn_getD 32 _ _ (off + i) (by omega)]

private theorem arr_ofFn32_slice8_zero (f : Fin 32 → EF3) :
    (Array.ofFn (n := 8) fun i => (Array.ofFn (n := 32) f).getD i.val EF3.zero) =
      Array.ofFn (n := 8) fun i => f ⟨i.val, by have := i.isLt; omega⟩ := by
  simpa only [Nat.zero_add] using arr_ofFn32_slice8 f 0 (by decide)

private theorem liftFp_phase0_list (slot : Fin 32) (col : Fin 32 → Air.Fp) (nxt : Fin 12 → Air.Fp) (nf : ByteArray) :
    let rArr := Array.ofFn (n := 7) fun i => liftFp (m1RowCoord slot ⟨0, by decide⟩ i)
    let colArr := Array.ofFn (n := 32) fun i => liftFp (col i)
    let nxtArr := Array.ofFn (n := 12) fun i => liftFp (nxt i)
    let nfArr := Array.ofFn (n := 4) fun j => Int.ofNat (CashVM.decodeNatLE (nf.extract (8 * j.val) (8 * (j.val + 1))).data.toList)
    let tail0 := (List.range 4).foldl (fun acc k => EF3.mul acc (EF3.oneMinus (rArr.getD (k + 1) EF3.zero))) EF3.one
    let isSlot0 := EF3.mul (EF3.oneMinus (rArr.getD 0 EF3.zero)) tail0
    let isSlot1 := EF3.mul (rArr.getD 0 EF3.zero) tail0
    let notSlot0 := EF3.oneMinus isSlot0
    let y : Array EF3 := Array.ofFn (n := 32) fun c =>
      liftFp (Air.Fp.sbox7 (col c + Air.PrivateSpendM1.rcPhaseV2 0 c.val))
    let sIn := meInvSpec (Array.ofFn (n := 8) fun i => colArr.getD i.val EF3.zero)
    let meY0 := meSpec (Array.ofFn (n := 8) fun i => y.getD i.val EF3.zero)
    let meY1 := meSpec (Array.ofFn (n := 8) fun i => y.getD (8 + i.val) EF3.zero)
    let meY2 := meSpec (Array.ofFn (n := 8) fun i => y.getD (16 + i.val) EF3.zero)
    let bit := colArr.getD 28 EF3.zero
    let g0 := EF3.mul notSlot0 (EF3.oneMinus bit)
    let g1 := EF3.mul notSlot0 bit
    ((List.range 8).map (fun j => EF3.sub (colArr.getD (8 + j) EF3.zero) (meY0.getD j EF3.zero)) ++
     (List.range 8).map (fun j => EF3.sub (colArr.getD (16 + j) EF3.zero) (meY1.getD j EF3.zero)) ++
     (List.range 8).map (fun j => EF3.sub (nxtArr.getD j EF3.zero) (meY2.getD j EF3.zero)) ++
     (List.range 4).map (fun j => EF3.mul g0 (EF3.sub (sIn.getD j EF3.zero) (colArr.getD (24 + j) EF3.zero))) ++
     (List.range 4).map (fun j => EF3.mul g1 (EF3.sub (sIn.getD (4 + j) EF3.zero) (colArr.getD (24 + j) EF3.zero))) ++
     [ EF3.mul bit (EF3.sub bit EF3.one),
       EF3.mul (EF3.add isSlot0 isSlot1) bit ] ++
     (List.range 4).map (fun k => EF3.mul isSlot0 (EF3.sub (sIn.getD (4 + k) EF3.zero) (EF3.ofBase (IV_NF.getD k 0)))) ++
     (List.range 4).map (fun j => EF3.mul isSlot0 (EF3.sub (colArr.getD (24 + j) EF3.zero) (EF3.ofBase (ROOT_T0.getD j 0)))) ++
     (List.range 4).map (fun j => EF3.mul isSlot1 (EF3.sub (colArr.getD (24 + j) EF3.zero) (EF3.ofBase (nfArr.getD j 0)))) ++
     [ colArr.getD 29 EF3.zero, colArr.getD 30 EF3.zero, colArr.getD 31 EF3.zero ]) =
    (Air.PrivateSpendM1.whirM1Phase0Constraints slot col nxt Air.PrivateSpendM1.ROOT_T0 (decodeNf4 nf)).map liftFp := by
  dsimp only
  have ⟨hS0, hS1⟩ := m1RowCoord_slot_sels slot ⟨0, by decide⟩
  rw [hS0, hS1]
  rw [arr_ofFn32_slice8_zero (fun i => liftFp (col i)),
      arr_ofFn32_slice8_zero (fun c => liftFp (Air.Fp.sbox7 (col c + Air.PrivateSpendM1.rcPhaseV2 0 c.val))),
      arr_ofFn32_slice8 (fun c => liftFp (Air.Fp.sbox7 (col c + Air.PrivateSpendM1.rcPhaseV2 0 c.val))) 8 (by decide),
      arr_ofFn32_slice8 (fun c => liftFp (Air.Fp.sbox7 (col c + Air.PrivateSpendM1.rcPhaseV2 0 c.val))) 16 (by decide)]
  unfold Air.PrivateSpendM1.whirM1Phase0Constraints
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def]
  repeat' apply list_append_congr
  · exact list_range_map_eq_finRange 8 _ _ fun j => by
      rw [arr_ofFn_getD 32 _ _ (8 + j.val) (by omega), liftFp_me_getD _ j, ← liftFp_sub]
  · exact list_range_map_eq_finRange 8 _ _ fun j => by
      rw [arr_ofFn_getD 32 _ _ (16 + j.val) (by omega), liftFp_me_getD _ j, ← liftFp_sub]
  · exact list_range_map_eq_finRange 8 _ _ fun j => by
      rw [arr_ofFn_getD 12 _ _ j.val (by omega), liftFp_me_getD _ j, ← liftFp_sub]
  · exact list_range_map_eq_finRange 4 _ _ fun j => by
      rw [arr_ofFn_getD 32 _ _ 28 (by decide), arr_ofFn_getD 32 _ _ (24 + j.val) (by omega),
          liftFp_meInv_getD _ ⟨j.val, by omega⟩,
          ← liftFp_ef3OneMinus, ← liftFp_ef3OneMinus, ← liftFp_sub, ← liftFp_mul, ← liftFp_mul]
  · exact list_range_map_eq_finRange 4 _ _ fun j => by
      rw [arr_ofFn_getD 32 _ _ 28 (by decide), arr_ofFn_getD 32 _ _ (24 + j.val) (by omega),
          liftFp_meInv_getD _ ⟨4 + j.val, by omega⟩,
          ← liftFp_ef3OneMinus, ← liftFp_sub, ← liftFp_mul, ← liftFp_mul]
  · rw [arr_ofFn_getD 32 _ _ 28 (by decide), ← liftFp_one, ← liftFp_sub, ← liftFp_add, ← liftFp_mul, ← liftFp_mul]
  · exact list_range_map_eq_finRange 4 _ _ fun k => by
      rw [liftFp_meInv_getD _ ⟨4 + k.val, by omega⟩, iv_nf_int_eq k, ← liftFp_ef3OfBase_val,
          ← liftFp_sub, ← liftFp_mul]
  · exact list_range_map_eq_finRange 4 _ _ fun j => by
      rw [arr_ofFn_getD 32 _ _ (24 + j.val) (by omega), root_t0_int_eq j, ← liftFp_ef3OfBase_val,
          ← liftFp_sub, ← liftFp_mul]
  · exact list_range_map_eq_finRange 4 _ _ fun j => by
      rw [arr_ofFn_getD 32 _ _ (24 + j.val) (by omega), arr_ofFn_getD 4 _ _ j.val j.isLt,
          ← liftFp_ef3OfBase_nat, ← liftFp_sub, ← liftFp_mul]; rfl
  · rw [arr_ofFn_getD 32 _ _ 29 (by decide), arr_ofFn_getD 32 _ _ 30 (by decide), arr_ofFn_getD 32 _ _ 31 (by decide)]

private theorem liftFp_phase1_fold (col : Fin 32 → Air.Fp) (alpha : EF3) :
    let colArr := Array.ofFn (n := 32) fun i => liftFp (col i)
    let y : Array EF3 := Array.ofFn (n := 32) fun c =>
      liftFp (Air.Fp.sbox7 (col c + Air.PrivateSpendM1.rcPhaseV2 1 c.val))
    ∀ (l : List Nat), (∀ rIdx ∈ l, rIdx < 22) →
      ∀ (stFp : Fin 8 → Air.Fp) (csRev : List Air.Fp),
        let pE := l.foldl
          (fun (st, acc) rIdx =>
            let acc' := EF3.add (EF3.mul acc alpha) (EF3.sub (colArr.getD (8 + rIdx) EF3.zero) (st.getD 0 EF3.zero))
            let st' := miSpec (st.set! 0 (y.getD (8 + rIdx) EF3.zero))
            (st', acc'))
          (Array.ofFn (n := 8) fun i => liftFp (stFp i), EF3.horner alpha (csRev.reverse.map liftFp))
        let pF := l.foldl (Air.PrivateSpendM1.phase1Step col) (stFp, csRev)
        pE.1 = Array.ofFn (n := 8) (fun i => liftFp (pF.1 i)) ∧
        pE.2 = EF3.horner alpha (pF.2.reverse.map liftFp) := by
  intro colArr y l
  induction l with
  | nil => intro _ stFp csRev; exact ⟨rfl, rfl⟩
  | cons rIdx rest ih =>
    intro hl stFp csRev
    have hr : rIdx < 22 := hl rIdx (List.mem_cons_self ..)
    have hmod : (8 + rIdx) % 32 = 8 + rIdx := Nat.mod_eq_of_lt (by omega)
    have hAcc :
        EF3.add (EF3.mul (EF3.horner alpha (csRev.reverse.map liftFp)) alpha)
          (EF3.sub (colArr.getD (8 + rIdx) EF3.zero) ((Array.ofFn (n := 8) fun i => liftFp (stFp i)).getD 0 EF3.zero)) =
        EF3.horner alpha (((col ⟨(8 + rIdx) % 32, Nat.mod_lt _ (by decide)⟩ - stFp ⟨0, by decide⟩) :: csRev).reverse.map liftFp) := by
      rw [arr_ofFn_getD 32 _ _ (8 + rIdx) (by omega), arr_ofFn_getD 8 _ _ 0 (by decide), ← liftFp_sub]
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
                 EF3.horner, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hfin : (⟨8 + rIdx, by omega⟩ : Fin 32) = ⟨(8 + rIdx) % 32, Nat.mod_lt _ (by decide)⟩ := Fin.ext hmod.symm
      rw [hfin]
    have hYval : y.getD (8 + rIdx) EF3.zero =
        liftFp (Air.Fp.sbox7 (col ⟨(8 + rIdx) % 32, Nat.mod_lt _ (by decide)⟩ +
                              Air.PrivateSpendM1.rcPhaseV2 1 ((8 + rIdx) % 32))) := by
      rw [arr_ofFn_getD 32 _ _ (8 + rIdx) (by omega)]
      have hfin : (⟨8 + rIdx, by omega⟩ : Fin 32) = ⟨(8 + rIdx) % 32, Nat.mod_lt _ (by decide)⟩ := Fin.ext hmod.symm
      rw [hfin]
    have hSet :
        (Array.ofFn (n := 8) fun i => liftFp (stFp i)).set! 0 (y.getD (8 + rIdx) EF3.zero) =
        Array.ofFn (n := 8) fun i =>
          liftFp (if i.val = 0 then Air.Fp.sbox7 (col ⟨(8 + rIdx) % 32, Nat.mod_lt _ (by decide)⟩ +
                                                  Air.PrivateSpendM1.rcPhaseV2 1 ((8 + rIdx) % 32))
                  else stFp i) := by
      rw [hYval, arr_ofFn8_set0]
      apply Array.ext
      · simp
      · intro i hi1 _
        have hi : i < 8 := by simp at hi1; exact hi1
        simp only [Array.getElem_ofFn]
        split <;> rfl
    have hSt :
        miSpec ((Array.ofFn (n := 8) fun i => liftFp (stFp i)).set! 0 (y.getD (8 + rIdx) EF3.zero)) =
        Array.ofFn (n := 8) fun i => liftFp ((Air.PrivateSpendM1.phase1Step col (stFp, csRev) rIdx).1 i) := by
      rw [hSet, liftFp_mi]; rfl
    simp only [List.foldl_cons]
    rw [hAcc, hSt]
    exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) _ _

private theorem liftFp_phase1_horner (col : Fin 32 → Air.Fp) (nxt : Fin 12 → Air.Fp) (alpha : EF3) :
    let colArr := Array.ofFn (n := 32) fun i => liftFp (col i)
    let nxtArr := Array.ofFn (n := 12) fun i => liftFp (nxt i)
    let y : Array EF3 := Array.ofFn (n := 32) fun c =>
      liftFp (Air.Fp.sbox7 (col c + Air.PrivateSpendM1.rcPhaseV2 1 c.val))
    let push (acc c : EF3) := EF3.add (EF3.mul acc alpha) c
    let st0 := meSpec (Array.ofFn (n := 8) fun i => y.getD i.val EF3.zero)
    let (stFin, p1Mid) := (List.range 22).foldl
      (fun (st, acc) rIdx =>
        let acc' := push acc (EF3.sub (colArr.getD (8 + rIdx) EF3.zero) (st.getD 0 EF3.zero))
        let st' := miSpec (st.set! 0 (y.getD (8 + rIdx) EF3.zero))
        (st', acc'))
      (st0, EF3.zero)
    let p1Tail : List EF3 :=
      (List.range 8).map (fun j => EF3.sub (nxtArr.getD j EF3.zero) (stFin.getD j EF3.zero)) ++
      [colArr.getD 30 EF3.zero, colArr.getD 31 EF3.zero]
    p1Tail.foldl push p1Mid =
    EF3.horner alpha ((Air.PrivateSpendM1.whirM1Phase1Constraints col nxt).map liftFp) := by
  dsimp only
  rw [arr_ofFn32_slice8_zero (fun c => liftFp (Air.Fp.sbox7 (col c + Air.PrivateSpendM1.rcPhaseV2 1 c.val))), liftFp_me]
  have hFold := liftFp_phase1_fold col alpha (List.range 22) (fun r hr => List.mem_range.mp hr)
    (Air.PrivateSpendM1.me fun i : Fin 8 => Air.Fp.sbox7 (col ⟨i.val, by omega⟩ + Air.PrivateSpendM1.rcPhaseV2 1 i.val)) []
  dsimp only at hFold
  have hZeroH : EF3.horner alpha (([]: List Air.Fp).reverse.map liftFp) = EF3.zero := rfl
  rw [hZeroH] at hFold
  unfold Air.PrivateSpendM1.whirM1Phase1Constraints
  dsimp only
  generalize hpE : (List.range 22).foldl
      (fun (x : Array EF3 × EF3) rIdx =>
        (miSpec (x.1.set! 0 ((Array.ofFn fun c => liftFp (Air.Fp.sbox7 (col c + Air.PrivateSpendM1.rcPhaseV2 1 c.val))).getD (8 + rIdx) EF3.zero)),
         EF3.add (EF3.mul x.2 alpha) (EF3.sub ((Array.ofFn fun i => liftFp (col i)).getD (8 + rIdx) EF3.zero) (x.1.getD 0 EF3.zero))))
      (Array.ofFn fun j => liftFp (Air.PrivateSpendM1.me (fun i => Air.Fp.sbox7 (col ⟨i.val, by omega⟩ + Air.PrivateSpendM1.rcPhaseV2 1 i.val)) j), EF3.zero) = pE at hFold ⊢
  generalize hpF : (List.range 22).foldl (Air.PrivateSpendM1.phase1Step col)
      (Air.PrivateSpendM1.me (fun i => Air.Fp.sbox7 (col ⟨i.val, by omega⟩ + Air.PrivateSpendM1.rcPhaseV2 1 i.val)), []) = pF at hFold ⊢
  rcases hFold with ⟨hStFin, hMid⟩
  rw [hStFin, hMid]
  simp only [EF3.horner, List.map_append, List.foldl_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def]
  have hTail8 :
      (List.range 8).map (fun j => EF3.sub ((Array.ofFn (n := 12) fun i => liftFp (nxt i)).getD j EF3.zero)
                                           ((Array.ofFn (n := 8) fun i => liftFp (pF.1 i)).getD j EF3.zero)) =
      (List.finRange 8).map (fun j => liftFp (nxt ⟨j.val, by omega⟩ - pF.1 j)) :=
    list_range_map_eq_finRange 8 _ _ fun j => by
      rw [arr_ofFn_getD 12 _ _ j.val (by omega), arr_ofFn_getD 8 _ _ j.val j.isLt, ← liftFp_sub]
  rw [hTail8, arr_ofFn_getD 32 _ _ 30 (by decide), arr_ofFn_getD 32 _ _ 31 (by decide)]

private theorem liftFp_phase2_list (col : Fin 32 → Air.Fp) (nxt : Fin 12 → Air.Fp) :
    let colArr := Array.ofFn (n := 32) fun i => liftFp (col i)
    let nxtArr := Array.ofFn (n := 12) fun i => liftFp (nxt i)
    let y : Array EF3 := Array.ofFn (n := 32) fun c =>
      liftFp (Air.Fp.sbox7 (col c + Air.PrivateSpendM1.rcPhaseV2 2 c.val))
    let meY0 := meSpec (Array.ofFn (n := 8) fun i => y.getD i.val EF3.zero)
    let meY1 := meSpec (Array.ofFn (n := 8) fun i => y.getD (8 + i.val) EF3.zero)
    let meY2 := meSpec (Array.ofFn (n := 8) fun i => y.getD (16 + i.val) EF3.zero)
    let meY3 := meSpec (Array.ofFn (n := 8) fun i => y.getD (24 + i.val) EF3.zero)
    ((List.range 8).map (fun j => EF3.sub (colArr.getD (8 + j) EF3.zero) (meY0.getD j EF3.zero)) ++
     (List.range 8).map (fun j => EF3.sub (colArr.getD (16 + j) EF3.zero) (meY1.getD j EF3.zero)) ++
     (List.range 8).map (fun j => EF3.sub (colArr.getD (24 + j) EF3.zero) (meY2.getD j EF3.zero)) ++
     (List.range 4).map (fun j => EF3.sub (nxtArr.getD (8 + j) EF3.zero) (meY3.getD j EF3.zero))) =
    (Air.PrivateSpendM1.whirM1Phase2Constraints col nxt).map liftFp := by
  dsimp only
  rw [arr_ofFn32_slice8_zero (fun c => liftFp (Air.Fp.sbox7 (col c + Air.PrivateSpendM1.rcPhaseV2 2 c.val))),
      arr_ofFn32_slice8 (fun c => liftFp (Air.Fp.sbox7 (col c + Air.PrivateSpendM1.rcPhaseV2 2 c.val))) 8 (by decide),
      arr_ofFn32_slice8 (fun c => liftFp (Air.Fp.sbox7 (col c + Air.PrivateSpendM1.rcPhaseV2 2 c.val))) 16 (by decide),
      arr_ofFn32_slice8 (fun c => liftFp (Air.Fp.sbox7 (col c + Air.PrivateSpendM1.rcPhaseV2 2 c.val))) 24 (by decide)]
  unfold Air.PrivateSpendM1.whirM1Phase2Constraints
  simp only [List.map_append, List.map_map, Function.comp_def]
  repeat' apply list_append_congr
  · exact list_range_map_eq_finRange 8 _ _ fun j => by
      rw [arr_ofFn_getD 32 _ _ (8 + j.val) (by omega), liftFp_me_getD _ j, ← liftFp_sub]
  · exact list_range_map_eq_finRange 8 _ _ fun j => by
      rw [arr_ofFn_getD 32 _ _ (16 + j.val) (by omega), liftFp_me_getD _ j, ← liftFp_sub]
  · exact list_range_map_eq_finRange 8 _ _ fun j => by
      rw [arr_ofFn_getD 32 _ _ (24 + j.val) (by omega), liftFp_me_getD _ j, ← liftFp_sub]
  · exact list_range_map_eq_finRange 4 _ _ fun j => by
      rw [arr_ofFn_getD 12 _ _ (8 + j.val) (by omega), liftFp_me_getD _ ⟨j.val, by omega⟩, ← liftFp_sub]

private theorem evalAirV2Spec_of_sel0 (r col nxt : Array EF3) (nf : Array Int) (alpha : EF3)
    (hs0 : EF3.mul (EF3.oneMinus (r.getD 5 EF3.zero)) (EF3.oneMinus (r.getD 6 EF3.zero)) = EF3.one)
    (hs1 : EF3.mul (r.getD 5 EF3.zero) (EF3.oneMinus (r.getD 6 EF3.zero)) = EF3.zero)
    (hs2 : EF3.mul (EF3.oneMinus (r.getD 5 EF3.zero)) (r.getD 6 EF3.zero) = EF3.zero) :
    let getR i := r.getD i EF3.zero
    let getC i := col.getD i EF3.zero
    let getN i := nxt.getD i EF3.zero
    let tail0 := (List.range 4).foldl (fun acc k => EF3.mul acc (EF3.oneMinus (getR (k + 1)))) EF3.one
    let isSlot0 := EF3.mul (EF3.oneMinus (getR 0)) tail0
    let isSlot1 := EF3.mul (getR 0) tail0
    let notSlot0 := EF3.oneMinus isSlot0
    let y : Array EF3 := Array.ofFn (n := 32) fun c =>
      let rc := EF3.add (EF3.add (EF3.scale EF3.one (rcPhaseV2 0 c.val)) (EF3.scale EF3.zero (rcPhaseV2 1 c.val)))
                        (EF3.scale EF3.zero (rcPhaseV2 2 c.val))
      EF3.sbox7 (EF3.add (getC c.val) rc)
    let sIn := meInvSpec (Array.ofFn (n := 8) fun i => getC i.val)
    let meY0 := meSpec (Array.ofFn (n := 8) fun i => y.getD i.val EF3.zero)
    let meY1 := meSpec (Array.ofFn (n := 8) fun i => y.getD (8 + i.val) EF3.zero)
    let meY2 := meSpec (Array.ofFn (n := 8) fun i => y.getD (16 + i.val) EF3.zero)
    let bit := getC 28
    let g0 := EF3.mul notSlot0 (EF3.oneMinus bit)
    let g1 := EF3.mul notSlot0 bit
    let p0Cs : List EF3 :=
      (List.range 8).map (fun j => EF3.sub (getC (8 + j)) (meY0.getD j EF3.zero)) ++
      (List.range 8).map (fun j => EF3.sub (getC (16 + j)) (meY1.getD j EF3.zero)) ++
      (List.range 8).map (fun j => EF3.sub (getN j) (meY2.getD j EF3.zero)) ++
      (List.range 4).map (fun j => EF3.mul g0 (EF3.sub (sIn.getD j EF3.zero) (getC (24 + j)))) ++
      (List.range 4).map (fun j => EF3.mul g1 (EF3.sub (sIn.getD (4 + j) EF3.zero) (getC (24 + j)))) ++
      [ EF3.mul bit (EF3.sub bit EF3.one),
        EF3.mul (EF3.add isSlot0 isSlot1) bit ] ++
      (List.range 4).map (fun k => EF3.mul isSlot0 (EF3.sub (sIn.getD (4 + k) EF3.zero) (EF3.ofBase (IV_NF.getD k 0)))) ++
      (List.range 4).map (fun j => EF3.mul isSlot0 (EF3.sub (getC (24 + j)) (EF3.ofBase (ROOT_T0.getD j 0)))) ++
      (List.range 4).map (fun j => EF3.mul isSlot1 (EF3.sub (getC (24 + j)) (EF3.ofBase (nf.getD j 0)))) ++
      [ getC 29, getC 30, getC 31 ]
    evalAirV2Spec r col nxt nf alpha =
      EF3.mul (EF3.mul (EF3.horner alpha p0Cs) (EF3.pow alpha 32)) (EF3.pow alpha 28) := by
  unfold evalAirV2Spec
  dsimp only
  rw [hs0, hs1, hs2, ef3_zero_mul, ef3_zero_mul]
  have hfold : ∀ l : List EF3, l.foldl (fun a c => EF3.add (EF3.mul a alpha) c) EF3.zero = EF3.horner alpha l := fun _ => rfl
  rw [hfold, ef3_one_mul _ (ef3_horner_canon alpha _),
      ef3_add_zero _ (EF3.mul_canonical _ _), ef3_add_zero _ (EF3.mul_canonical _ _)]

private theorem evalAirV2Spec_of_sel1 (r col nxt : Array EF3) (nf : Array Int) (alpha : EF3)
    (hs0 : EF3.mul (EF3.oneMinus (r.getD 5 EF3.zero)) (EF3.oneMinus (r.getD 6 EF3.zero)) = EF3.zero)
    (hs1 : EF3.mul (r.getD 5 EF3.zero) (EF3.oneMinus (r.getD 6 EF3.zero)) = EF3.one)
    (hs2 : EF3.mul (EF3.oneMinus (r.getD 5 EF3.zero)) (r.getD 6 EF3.zero) = EF3.zero) :
    let getC i := col.getD i EF3.zero
    let getN i := nxt.getD i EF3.zero
    let y : Array EF3 := Array.ofFn (n := 32) fun c =>
      let rc := EF3.add (EF3.add (EF3.scale EF3.zero (rcPhaseV2 0 c.val)) (EF3.scale EF3.one (rcPhaseV2 1 c.val)))
                        (EF3.scale EF3.zero (rcPhaseV2 2 c.val))
      EF3.sbox7 (EF3.add (getC c.val) rc)
    let push (acc c : EF3) := EF3.add (EF3.mul acc alpha) c
    let st0 := meSpec (Array.ofFn (n := 8) fun i => y.getD i.val EF3.zero)
    let (stFin, p1Mid) := (List.range 22).foldl
      (fun (st, acc) rIdx =>
        let acc' := push acc (EF3.sub (getC (8 + rIdx)) (st.getD 0 EF3.zero))
        let st' := miSpec (st.set! 0 (y.getD (8 + rIdx) EF3.zero))
        (st', acc'))
      (st0, EF3.zero)
    let p1Tail : List EF3 :=
      (List.range 8).map (fun j => EF3.sub (getN j) (stFin.getD j EF3.zero)) ++ [getC 30, getC 31]
    evalAirV2Spec r col nxt nf alpha =
      EF3.mul (p1Tail.foldl push p1Mid) (EF3.pow alpha 28) := by
  unfold evalAirV2Spec
  dsimp only
  rw [hs0, hs1, hs2, ef3_zero_mul, ef3_zero_mul, ef3_zero_mul]
  have hp1C :
      ((List.range 8).map (fun j => EF3.sub (nxt.getD j EF3.zero)
        (((List.range 22).foldl (fun (st, acc) rIdx =>
          (miSpec (st.set! 0 ((Array.ofFn (n := 32) fun c =>
            EF3.sbox7 (EF3.add (col.getD c.val EF3.zero)
              (EF3.add (EF3.add (EF3.scale EF3.zero (rcPhaseV2 0 c.val)) (EF3.scale EF3.one (rcPhaseV2 1 c.val)))
                (EF3.scale EF3.zero (rcPhaseV2 2 c.val))))).getD (8 + rIdx) EF3.zero)),
           EF3.add (EF3.mul acc alpha) (EF3.sub (col.getD (8 + rIdx) EF3.zero) (st.getD 0 EF3.zero))))
          (meSpec (Array.ofFn (n := 8) fun i => (Array.ofFn (n := 32) fun c =>
            EF3.sbox7 (EF3.add (col.getD c.val EF3.zero)
              (EF3.add (EF3.add (EF3.scale EF3.zero (rcPhaseV2 0 c.val)) (EF3.scale EF3.one (rcPhaseV2 1 c.val)))
                (EF3.scale EF3.zero (rcPhaseV2 2 c.val))))).getD i.val EF3.zero), EF3.zero)).1.getD j EF3.zero)) ++
       [col.getD 30 EF3.zero, col.getD 31 EF3.zero]).foldl (fun a c => EF3.add (EF3.mul a alpha) c)
        ((List.range 22).foldl (fun (st, acc) rIdx =>
          (miSpec (st.set! 0 ((Array.ofFn (n := 32) fun c =>
            EF3.sbox7 (EF3.add (col.getD c.val EF3.zero)
              (EF3.add (EF3.add (EF3.scale EF3.zero (rcPhaseV2 0 c.val)) (EF3.scale EF3.one (rcPhaseV2 1 c.val)))
                (EF3.scale EF3.zero (rcPhaseV2 2 c.val))))).getD (8 + rIdx) EF3.zero)),
           EF3.add (EF3.mul acc alpha) (EF3.sub (col.getD (8 + rIdx) EF3.zero) (st.getD 0 EF3.zero))))
          (meSpec (Array.ofFn (n := 8) fun i => (Array.ofFn (n := 32) fun c =>
            EF3.sbox7 (EF3.add (col.getD c.val EF3.zero)
              (EF3.add (EF3.add (EF3.scale EF3.zero (rcPhaseV2 0 c.val)) (EF3.scale EF3.one (rcPhaseV2 1 c.val)))
                (EF3.scale EF3.zero (rcPhaseV2 2 c.val))))).getD i.val EF3.zero), EF3.zero)).2 |>.canonical := by
    apply ef3_foldl_canon
    suffices ∀ (l : List Nat) (st : Array EF3) (acc : EF3), acc.canonical →
        (l.foldl (fun (st, acc) rIdx =>
          (miSpec (st.set! 0 ((Array.ofFn (n := 32) fun c =>
            EF3.sbox7 (EF3.add (col.getD c.val EF3.zero)
              (EF3.add (EF3.add (EF3.scale EF3.zero (rcPhaseV2 0 c.val)) (EF3.scale EF3.one (rcPhaseV2 1 c.val)))
                (EF3.scale EF3.zero (rcPhaseV2 2 c.val))))).getD (8 + rIdx) EF3.zero)),
           EF3.add (EF3.mul acc alpha) (EF3.sub (col.getD (8 + rIdx) EF3.zero) (st.getD 0 EF3.zero)))) (st, acc)).2.canonical from
      this _ _ _ ef3_zero_canon
    intro l; induction l with
    | nil => intro _ _ ha; exact ha
    | cons _ _ ih => intro _ _ _; exact ih _ _ (EF3.add_canonical _ _)
  rw [ef3_one_mul _ hp1C, ef3_zero_add _ hp1C, ef3_add_zero _ (EF3.mul_canonical _ _)]

private theorem evalAirV2Spec_of_sel2 (r col nxt : Array EF3) (nf : Array Int) (alpha : EF3)
    (hs0 : EF3.mul (EF3.oneMinus (r.getD 5 EF3.zero)) (EF3.oneMinus (r.getD 6 EF3.zero)) = EF3.zero)
    (hs1 : EF3.mul (r.getD 5 EF3.zero) (EF3.oneMinus (r.getD 6 EF3.zero)) = EF3.zero)
    (hs2 : EF3.mul (EF3.oneMinus (r.getD 5 EF3.zero)) (r.getD 6 EF3.zero) = EF3.one) :
    let getC i := col.getD i EF3.zero
    let getN i := nxt.getD i EF3.zero
    let y : Array EF3 := Array.ofFn (n := 32) fun c =>
      let rc := EF3.add (EF3.add (EF3.scale EF3.zero (rcPhaseV2 0 c.val)) (EF3.scale EF3.zero (rcPhaseV2 1 c.val)))
                        (EF3.scale EF3.one (rcPhaseV2 2 c.val))
      EF3.sbox7 (EF3.add (getC c.val) rc)
    let meY0 := meSpec (Array.ofFn (n := 8) fun i => y.getD i.val EF3.zero)
    let meY1 := meSpec (Array.ofFn (n := 8) fun i => y.getD (8 + i.val) EF3.zero)
    let meY2 := meSpec (Array.ofFn (n := 8) fun i => y.getD (16 + i.val) EF3.zero)
    let meY3 := meSpec (Array.ofFn (n := 8) fun i => y.getD (24 + i.val) EF3.zero)
    let p2Cs : List EF3 :=
      (List.range 8).map (fun j => EF3.sub (getC (8 + j)) (meY0.getD j EF3.zero)) ++
      (List.range 8).map (fun j => EF3.sub (getC (16 + j)) (meY1.getD j EF3.zero)) ++
      (List.range 8).map (fun j => EF3.sub (getC (24 + j)) (meY2.getD j EF3.zero)) ++
      (List.range 4).map (fun j => EF3.sub (getN (8 + j)) (meY3.getD j EF3.zero))
    evalAirV2Spec r col nxt nf alpha = EF3.horner alpha p2Cs := by
  unfold evalAirV2Spec
  dsimp only
  rw [hs0, hs1, hs2, ef3_zero_mul, ef3_zero_mul, ef3_zero_mul,
      ef3_add_zero _ ef3_zero_canon, ef3_zero_mul]
  have hfold : ∀ l : List EF3, l.foldl (fun a c => EF3.add (EF3.mul a alpha) c) EF3.zero = EF3.horner alpha l := fun _ => rfl
  rw [hfold, ef3_one_mul _ (ef3_horner_canon alpha _), ef3_zero_add _ (ef3_horner_canon alpha _)]

/-- **Exact 109-Constraint Equivalence (`evalAirV2Spec` ↔ `Air.PrivateSpendM1.whirM1AirConstraints`):**
    On ANY active row `(slot : Fin 32, phase : Fin 3)` lifted from `Air.Fp` and ANY canonical
    cubic-extension challenge `alpha : EF3`, `CashVM.WhirD13V2Spec.evalAirV2Spec` computes the exact
    `EF3` Horner evaluation of all 109 `Air.PrivateSpendM1.whirM1AirConstraints`! -/
theorem evalAirV2Spec_eq_ef3Horner_m1
    (slot : Fin 32) (phase : Fin 3) (col : Fin 32 → Air.Fp) (nxt : Fin 12 → Air.Fp)
    (nf : ByteArray) (alpha : EF3) :
    evalAirV2Spec
      (Array.ofFn (n := 7)  fun i => liftFp (m1RowCoord slot phase i))
      (Array.ofFn (n := 32) fun i => liftFp (col i))
      (Array.ofFn (n := 12) fun i => liftFp (nxt i))
      (Array.ofFn (n := 4)  fun j => Int.ofNat (CashVM.decodeNatLE (nf.extract (8 * j.val) (8 * (j.val + 1))).data.toList))
      alpha =
    EF3.horner alpha
      ((Air.PrivateSpendM1.whirM1AirConstraints slot phase col nxt
          Air.PrivateSpendM1.ROOT_T0 (decodeNf4 nf)).map liftFp) := by
  have hMapOne : ∀ cs : List Air.Fp, (cs.map (1 * ·)).map liftFp = cs.map liftFp := fun cs => by
    rw [List.map_map]; apply List.map_congr_left; intro c _; simp [Air.Fp.one_mul]
  have hMapZero : ∀ cs : List Air.Fp, ∀ x ∈ (cs.map (0 * ·)).map liftFp, x = EF3.zero := by
    intro cs x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    rw [Air.Fp.zero_mul]; rfl
  have hRhsSplit :
      EF3.horner alpha
        ((Air.PrivateSpendM1.whirM1AirConstraints slot phase col nxt
            Air.PrivateSpendM1.ROOT_T0 (decodeNf4 nf)).map liftFp) =
      let sel0 : Air.Fp := if phase.val = 0 then 1 else 0
      let sel1 : Air.Fp := if phase.val = 1 then 1 else 0
      let sel2 : Air.Fp := if phase.val = 2 then 1 else 0
      let c0 := ((Air.PrivateSpendM1.whirM1Phase0Constraints slot col nxt Air.PrivateSpendM1.ROOT_T0 (decodeNf4 nf)).map (sel0 * ·)).map liftFp
      let c1 := ((Air.PrivateSpendM1.whirM1Phase1Constraints col nxt).map (sel1 * ·)).map liftFp
      let c2 := ((Air.PrivateSpendM1.whirM1Phase2Constraints col nxt).map (sel2 * ·)).map liftFp
      c2.foldl (fun a c => EF3.add (EF3.mul a alpha) c)
        (c1.foldl (fun a c => EF3.add (EF3.mul a alpha) c)
          (EF3.horner alpha c0)) := by
    unfold Air.PrivateSpendM1.whirM1AirConstraints EF3.horner
    simp only [List.map_append, List.foldl_append]
  have hPhaseCases : phase = ⟨0, by decide⟩ ∨ phase = ⟨1, by decide⟩ ∨ phase = ⟨2, by decide⟩ := by
    rcases phase with ⟨p, hp⟩
    have : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  have hFoldToHorner : ∀ l : List EF3,
      l.foldl (fun a c => EF3.add (EF3.mul a alpha) c) EF3.zero = EF3.horner alpha l := fun _ => rfl
  rw [hRhsSplit]
  rcases hPhaseCases with rfl | rfl | rfl
  · -- Phase 0
    have hy := liftFp_y_phase slot ⟨0, by decide⟩ col
    have ⟨hs0, hs1, hs2⟩ := m1RowCoord_phase_sels slot ⟨0, by decide⟩
    simp only [↓reduceIte, show ¬ ((0 : Nat) = 1) by decide, show ¬ ((0 : Nat) = 2) by decide] at hs0 hs1 hs2 ⊢
    rw [evalAirV2Spec_of_sel0 _ _ _ _ _ hs0 hs1 hs2]
    dsimp only at hy ⊢
    rw [hs0, hs1, hs2] at hy
    rw [hy, liftFp_phase0_list slot col nxt nf, hMapOne,
        ef3_foldl_zeros alpha _ _ (ef3_horner_canon alpha _) (hMapZero _),
        ef3_foldl_zeros alpha _ _ (EF3.mul_canonical _ _) (hMapZero _)]
    simp only [List.length_map, Air.PrivateSpendM1.whirM1Phase1Constraints_length,
               Air.PrivateSpendM1.whirM1Phase2Constraints_length]
  · -- Phase 1
    have hy := liftFp_y_phase slot ⟨1, by decide⟩ col
    have ⟨hs0, hs1, hs2⟩ := m1RowCoord_phase_sels slot ⟨1, by decide⟩
    simp only [↓reduceIte, show ¬ ((1 : Nat) = 0) by decide, show ¬ ((1 : Nat) = 2) by decide] at hs0 hs1 hs2 ⊢
    rw [evalAirV2Spec_of_sel1 _ _ _ _ _ hs0 hs1 hs2]
    dsimp only at hy ⊢
    rw [hs0, hs1, hs2] at hy
    rw [hy, liftFp_phase1_horner col nxt alpha, hMapOne,
        ef3_horner_zeros alpha _ (hMapZero _), hFoldToHorner,
        ef3_foldl_zeros alpha _ _ (ef3_horner_canon alpha _) (hMapZero _)]
    simp only [List.length_map, Air.PrivateSpendM1.whirM1Phase2Constraints_length]
  · -- Phase 2
    have hy := liftFp_y_phase slot ⟨2, by decide⟩ col
    have ⟨hs0, hs1, hs2⟩ := m1RowCoord_phase_sels slot ⟨2, by decide⟩
    simp only [↓reduceIte, show ¬ ((2 : Nat) = 0) by decide, show ¬ ((2 : Nat) = 1) by decide] at hs0 hs1 hs2 ⊢
    rw [evalAirV2Spec_of_sel2 _ _ _ _ _ hs0 hs1 hs2]
    dsimp only at hy ⊢
    rw [hs0, hs1, hs2] at hy
    rw [hy, liftFp_phase2_list col nxt, hMapOne,
        ef3_horner_zeros alpha _ (hMapZero _),
        ef3_foldl_zeros alpha _ _ ef3_zero_canon (hMapZero _), ef3_zero_mul, hFoldToHorner]

/-- **Base-Field Specialization (`evalAirV2Spec` ↔ `Air.PrivateSpendM1.evalAirV2`):**
    On ANY base-field challenge `a : Air.Fp`, `evalAirV2Spec` equals `liftFp (evalAirV2 ... a)`. -/
theorem evalAirV2Spec_liftFp_eq_evalAirV2
    (slot : Fin 32) (phase : Fin 3) (col : Fin 32 → Air.Fp) (nxt : Fin 12 → Air.Fp)
    (nf : ByteArray) (a : Air.Fp) :
    evalAirV2Spec
      (Array.ofFn (n := 7)  fun i => liftFp (m1RowCoord slot phase i))
      (Array.ofFn (n := 32) fun i => liftFp (col i))
      (Array.ofFn (n := 12) fun i => liftFp (nxt i))
      (Array.ofFn (n := 4)  fun j => Int.ofNat (CashVM.decodeNatLE (nf.extract (8 * j.val) (8 * (j.val + 1))).data.toList))
      (liftFp a) =
    liftFp (Air.PrivateSpendM1.evalAirV2 slot phase col nxt
      Air.PrivateSpendM1.ROOT_T0 (decodeNf4 nf) a) := by
  rw [evalAirV2Spec_eq_ef3Horner_m1]
  exact (liftFp_horner a _).symm

/-! ## Section 5: Deployed Bytecode Bridge, 109-Point Root Bound, & End-to-End `M1Valid` Capstone -/

/-- **Shipped `blob1.hex` Installation & `fn 113` (`EVAL_AIR`) Provenance Theorem:**
    Verifies that the exact shipped 9,528-byte `whirD13v2_blob1` hashes to `whirD13v2_codeHash`,
    decodes to `whirD13v2_blob1_ops`, installs the 116-entry `whirD13v2_fnTable` in `348` CashVM
    steps (`HasWhirD13V2Table`), and registers `0x71 ↦ v2FnBody_113` decoding to `v2FnOps_113`. -/
theorem whirD13v2_deployed_blob1_installs_evalAir
    (st : VmState) (he : st.error = none) (hcfg : OkCfg st.cfg)
    (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = whirD13v2_blob1_ops) (hip : st.ip = 0)
    (hdisj : ∀ id ∈ whirD13v2_defPairs.map Prod.fst, fnLookup st.fnTable id = none) :
    Sha256.sha256 whirD13v2_blob1 = whirD13v2_codeHash ∧
    decodeBytecode whirD13v2_blob1 = some whirD13v2_blob1_ops ∧
    RunsTo 348 st { st with fnTable := whirD13v2_fnTable ++ st.fnTable, ip := 348 } ∧
    HasWhirD13V2Table (whirD13v2_fnTable ++ st.fnTable) ∧
    fnLookup (whirD13v2_fnTable ++ st.fnTable) (ByteArray.mk #[0x71]) = some v2FnBody_113 ∧
    decodeBytecode v2FnBody_113 = some v2FnOps_113 :=
  ⟨whirD13v2_sha256_blob1,
   whirD13v2_decode_blob1,
   whirD13v2_blob1_install_table st he hcfg hact hops hip hdisj,
   ⟨st.fnTable, rfl⟩,
   fnLookup_append_some v2FnLookup_113,
   decode_v2FnBody_113⟩

/-- **Deployed Bytecode EF3 Horner Theorem (Any Canonical `alpha : EF3`):**
    On ANY active row `(slot, phase)` lifted from `Air.Fp`, ANY canonical 32-byte nullifier `nf`,
    and ANY canonical cubic-extension challenge `alpha : EF3`, executing shipped `v2FnOps_113`
    (`EVAL_AIR`, `1,750 B`, `776` ops, `31,844` CashVM steps) computes the exact `EF3` Horner
    evaluation of all 109 `Air.PrivateSpendM1.whirM1AirConstraints` against hardcoded `ROOT_T0`
    and `decodeNf4 nf`! -/
theorem whirD13v2_deployed_evalAir_ef3_eq_airV2
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt rest : List ByteArray)
    (slot : Fin 32) (phase : Fin 3) (col : Fin 32 → Air.Fp) (nxt : Fin 12 → Air.Fp)
    (nf : ByteArray) (hnfSz : nf.size = 32)
    (hnfC : ∀ j < 4, CashVM.decodeNatLE (nf.extract (8 * j) (8 * (j + 1))).data.toList < PNat)
    (alpha : EF3) (halphaC : alpha.canonical) :
    let res := EF3.horner alpha
      ((Air.PrivateSpendM1.whirM1AirConstraints slot phase col nxt
          Air.PrivateSpendM1.ROOT_T0 (decodeNf4 nf)).map liftFp)
    RunsTo 31844
      { ops := v2FnOps_113, ip := 0, codeSep := cs,
        stack := encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 ::
                 nf :: encodeFpVec nxt :: encodeFpVec col :: encodeM1RowCoord slot phase :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := v2FnOps_113.size, codeSep := cs,
        stack := encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hRun := cert_v2_fn113_EVAL_AIR tx idx cfg fn
    (encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 ::
     nf :: encodeFpVec nxt :: encodeFpVec col :: encodeM1RowCoord slot phase :: rest)
    alt 31844
    (let rArr := Array.ofFn (n := 7) fun i => decodeEF3_24 ((encodeM1RowCoord slot phase).extract (24 * i.val) (24 * (i.val + 1)))
     let colArr := Array.ofFn (n := 32) fun i => decodeEF3_24 ((encodeFpVec col).extract (24 * i.val) (24 * (i.val + 1)))
     let nxtArr := Array.ofFn (n := 12) fun i => decodeEF3_24 ((encodeFpVec nxt).extract (24 * i.val) (24 * (i.val + 1)))
     let nfArr := Array.ofFn (n := 4) fun j => Int.ofNat (CashVM.decodeNatLE (nf.extract (8 * j.val) (8 * (j.val + 1))).data.toList)
     let res := evalAirV2Spec rArr colArr nxtArr nfArr alpha
     encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest)
    alt fn
    ⟨hcfg, htbl, rfl, rfl, rfl, encodeM1RowCoord slot phase, encodeFpVec col, encodeFpVec nxt, nf, alpha, rest,
     encodeM1RowCoord_size slot phase, encodeFpVec_size col, encodeFpVec_size nxt, hnfSz, halphaC,
     encodeM1RowCoord_canon slot phase, encodeFpVec_canon col, encodeFpVec_canon nxt, hnfC, rfl, rfl⟩
    cs ctrl hact
  dsimp only [encodeM1RowCoord] at hRun ⊢
  rw [encodeFpVec_ofFn (m1RowCoord slot phase), encodeFpVec_ofFn col, encodeFpVec_ofFn nxt,
      evalAirV2Spec_eq_ef3Horner_m1] at hRun
  exact hRun

/-- The 109 distinct base-field evaluation points `0, 1, ..., 108 ∈ Air.Fp`. -/
def evalPoints109 : List Air.Fp := (List.range 109).map Air.Fp.ofNat

theorem evalPoints109_length : evalPoints109.length = 109 := by decide

theorem evalPoints109_pairwiseNe : PairwiseNe evalPoints109 := by
  have hgen : ∀ (start len : Nat), start + len < Air.P →
      PairwiseNe ((List.range len).map (fun i => Air.Fp.ofNat (start + i))) := by
    intro start len
    induction len generalizing start with
    | zero => intro _; trivial
    | succ m ih =>
      intro hlt
      rw [show List.range (m + 1) = 0 :: (List.range m).map (· + 1) from by rw [List.range_succ_eq_map],
          List.map_cons, List.map_map]
      constructor
      · intro y hy
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        have hjm : j < m := List.mem_range.mp hj
        intro heq
        have hv : (start + (j + 1)) % Air.P = (start + 0) % Air.P := congrArg Air.Fp.val heq
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · have hmap : (List.range m).map ((fun i => Air.Fp.ofNat (start + i)) ∘ (· + 1)) =
            (List.range m).map (fun i => Air.Fp.ofNat ((start + 1) + i)) := by
          apply List.map_congr_left; intro j _; simp only [Function.comp]; congr 1; omega
        rw [hmap]
        exact ih (start + 1) (by omega)
  have h := hgen 0 109 (by decide)
  unfold evalPoints109
  simpa only [Nat.zero_add] using h

private theorem runsTo_det_end_v2 {c : Nat} {st : VmState} {ops : Array Opcode}
    {cs : Nat} {sk1 sk2 alt1 alt2 : List ByteArray} {fn : List (ByteArray × ByteArray)}
    {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (h1 : RunsTo c st { ops := ops, ip := ops.size, codeSep := cs, stack := sk1, altStack := alt1,
                        controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none })
    (h2 : RunsTo c st { ops := ops, ip := ops.size, codeSep := cs, stack := sk2, altStack := alt2,
                        controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) :
    sk1 = sk2 := by
  have h := (h1 0).symm.trans (h2 0)
  simp only [runLoop, unwindFrames, Nat.le_refl, Nat.lt_irrefl, List.isEmpty_nil, ↓reduceDIte, ↓reduceIte] at h
  exact congrArg VmState.stack h

/-- **Deployed Bytecode Zero Evaluation → Full 109-Constraint `WhirM1AirSatisfied`:**
    If deployed `v2FnOps_113` (`EVAL_AIR`) outputs `(0, 0, 0)` across all `32 × 3 = 96` active rows
    and 109 distinct base-field challenges `a ∈ {0..108} ⊂ Fp`, then EVERY single one of the 109
    `Air.PrivateSpendM1` constraints vanishes on every active row! -/
theorem whirD13v2_deployed_bytecode_implies_m1_satisfied
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (nf : ByteArray) (hnfSz : nf.size = 32)
    (hnfC : ∀ j < 4, CashVM.decodeNatLE (nf.extract (8 * j) (8 * (j + 1))).data.toList < PNat)
    (tr : Fin 3 → Fin 32 → Fin 32 → Air.Fp)
    (hBytecodeAirZero :
      ∀ (slot : Fin 32) (phase : Fin 3) (a : Air.Fp), a ∈ evalPoints109 →
        RunsTo 31844
          { ops := v2FnOps_113, ip := 0, codeSep := 0,
            stack := encodeScriptNum (liftFp a).c2 :: encodeScriptNum (liftFp a).c1 :: encodeScriptNum (liftFp a).c0 ::
                     nf :: encodeFpVec (Air.PrivateSpendM1.m1NextRow tr phase slot) ::
                     encodeFpVec (tr phase slot) :: encodeM1RowCoord slot phase :: [],
            altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_113, ip := v2FnOps_113.size, codeSep := 0,
            stack := encodeScriptNum 0 :: encodeScriptNum 0 :: encodeScriptNum 0 :: [],
            altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) :
    Air.PrivateSpendM1.WhirM1AirSatisfied tr Air.PrivateSpendM1.ROOT_T0 (decodeNf4 nf) := by
  intro slot phase
  let cs := Air.PrivateSpendM1.whirM1AirConstraints slot phase (tr phase slot)
              (Air.PrivateSpendM1.m1NextRow tr phase slot) Air.PrivateSpendM1.ROOT_T0 (decodeNf4 nf)
  have hRoots : ∀ a ∈ evalPoints109, hornerFp a cs = 0 := by
    intro a ha
    have hRun0 := hBytecodeAirZero slot phase a ha
    have hBridge := whirD13v2_deployed_evalAir_ef3_eq_airV2 tx idx cfg hcfg fn htbl 0 [] rfl [] []
      slot phase (tr phase slot) (Air.PrivateSpendM1.m1NextRow tr phase slot) nf hnfSz hnfC
      (liftFp a) (liftFp_canon a)
    dsimp only at hBridge
    have hStk := runsTo_det_end_v2 hRun0 hBridge
    simp only [List.cons.injEq] at hStk
    have hdec : ∀ (u v : Int), encodeScriptNum u = encodeScriptNum v → u = v := fun u v heq => by
      have h := congrArg decodeScriptNum heq
      rw [CashVM.decode_encode_id, CashVM.decode_encode_id] at h
      exact h
    have hc0 : (EF3.horner (liftFp a) (cs.map liftFp)).c0 = 0 := (hdec _ _ hStk.2.2.1).symm
    have hH : EF3.horner (liftFp a) (cs.map liftFp) = liftFp (hornerFp a cs) :=
      (liftFp_horner a cs).symm
    rw [hH] at hc0
    exact Air.Fp.ext (Int.ofNat.inj hc0)
  exact hornerFp_all_zero_of_roots cs evalPoints109
    (by rw [evalPoints109_length, Air.PrivateSpendM1.whirM1AirConstraints_length]; exact Nat.le_refl 109)
    evalPoints109_pairwiseNe hRoots

/-- **End-to-End Capstone Theorem (`whirD13v2_deployed_bytecode_implies_m1_valid`):**

    Combines:
    1. Exact shipped `whir-m1-d13-v2/code/blob1.hex` (`9,528 B`, `116` `OP_DEFINE`s,
       `fn 113` `EVAL_AIR` = `v2FnOps_113`, `RunsTo 31844`, certified via `cert_v2_fn113_EVAL_AIR`),
    2. Exact 109-constraint Poseidon2 AIR equivalence (`whirD13v2_deployed_evalAir_ef3_eq_airV2`),
    3. Pure-kernel 109-point polynomial root bound over `Air.Fp` (`hornerFp_all_zero_of_roots`),
    4. Unconditional Layer-3 soundness (`Air.PrivateSpendM1.air_satisfies_implies_m1_valid_t0`).

    **Statement:** If executing deployed `v2FnOps_113` (`EVAL_AIR`) on a `3 × 32 × 32` Goldilocks
    trace `tr` and canonical 32-byte public nullifier `nf` evaluates to `(0, 0, 0)` across all
    `32 × 3 = 96` active rows and `109` distinct base-field challenges `a ∈ {0..108} ⊂ Fp`, then
    **`Air.PrivateSpendM1.M1Valid Air.PrivateSpendM1.ROOT_T0 (decodeNf4 nf)`** holds — i.e., there
    exists a valid Poseidon2-Gl-8 private-spend witness `(nk, r, bits, sibs)` with exact nullifier
    binding `decodeNf4 nf = T(P(nk ‖ IV_NF))` and 30-level Merkle membership in `ROOT_T0`! -/
theorem whirD13v2_deployed_bytecode_implies_m1_valid
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (nf : ByteArray) (hnfSz : nf.size = 32)
    (hnfC : ∀ j < 4, CashVM.decodeNatLE (nf.extract (8 * j) (8 * (j + 1))).data.toList < PNat)
    (tr : Fin 3 → Fin 32 → Fin 32 → Air.Fp)
    (hBytecodeAirZero :
      ∀ (slot : Fin 32) (phase : Fin 3) (a : Air.Fp), a ∈ evalPoints109 →
        RunsTo 31844
          { ops := v2FnOps_113, ip := 0, codeSep := 0,
            stack := encodeScriptNum (liftFp a).c2 :: encodeScriptNum (liftFp a).c1 :: encodeScriptNum (liftFp a).c0 ::
                     nf :: encodeFpVec (Air.PrivateSpendM1.m1NextRow tr phase slot) ::
                     encodeFpVec (tr phase slot) :: encodeM1RowCoord slot phase :: [],
            altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_113, ip := v2FnOps_113.size, codeSep := 0,
            stack := encodeScriptNum 0 :: encodeScriptNum 0 :: encodeScriptNum 0 :: [],
            altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) :
    Air.PrivateSpendM1.M1Valid Air.PrivateSpendM1.ROOT_T0 (decodeNf4 nf) :=
  Air.PrivateSpendM1.air_satisfies_implies_m1_valid_t0 (decodeNf4 nf) tr
    (whirD13v2_deployed_bytecode_implies_m1_satisfied tx idx cfg hcfg fn htbl nf hnfSz hnfC tr hBytecodeAirZero)

/-- **Completeness Bridge (`m1_witness_implies_deployed_evalAir_zero`):**
    Conversely, for ANY valid `M1` witness `(nk, r, bits, sibs)` satisfying
    `Air.PrivateSpendM1.M1Relation ROOT_T0 (decodeNf4 nf) nk r bits sibs`, the canonical trace
    `tr := Air.PrivateSpendM1.buildM1Trace ROOT_T0 (decodeNf4 nf) nk r bits sibs` causes deployed
    `v2FnOps_113` (`EVAL_AIR`, cost `31,844`) to evaluate to `(0, 0, 0)` on EVERY `(slot, phase)`
    and EVERY canonical cubic-extension Fiat-Shamir challenge `alpha : EF3`! -/
theorem m1_witness_implies_deployed_evalAir_zero
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt rest : List ByteArray)
    (nf : ByteArray) (hnfSz : nf.size = 32)
    (hnfC : ∀ j < 4, CashVM.decodeNatLE (nf.extract (8 * j) (8 * (j + 1))).data.toList < PNat)
    (nk r : Fin 4 → Air.Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Air.Fp)
    (hrel : Air.PrivateSpendM1.M1Relation Air.PrivateSpendM1.ROOT_T0 (decodeNf4 nf) nk r bits sibs)
    (slot : Fin 32) (phase : Fin 3) (alpha : EF3) (halphaC : alpha.canonical) :
    let tr := Air.PrivateSpendM1.buildM1Trace Air.PrivateSpendM1.ROOT_T0 (decodeNf4 nf) nk r bits sibs
    RunsTo 31844
      { ops := v2FnOps_113, ip := 0, codeSep := cs,
        stack := encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 ::
                 nf :: encodeFpVec (Air.PrivateSpendM1.m1NextRow tr phase slot) ::
                 encodeFpVec (tr phase slot) :: encodeM1RowCoord slot phase :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := v2FnOps_113.size, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum 0 :: encodeScriptNum 0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro tr
  have hSat := Air.PrivateSpendM1.m1_witness_satisfies_air Air.PrivateSpendM1.ROOT_T0 (decodeNf4 nf) nk r bits sibs hrel
  have hRun := whirD13v2_deployed_evalAir_ef3_eq_airV2 tx idx cfg hcfg fn htbl cs ctrl hact alt rest
    slot phase (tr phase slot) (Air.PrivateSpendM1.m1NextRow tr phase slot) nf hnfSz hnfC alpha halphaC
  dsimp only at hRun
  have hZero : EF3.horner alpha
      ((Air.PrivateSpendM1.whirM1AirConstraints slot phase (tr phase slot)
          (Air.PrivateSpendM1.m1NextRow tr phase slot) Air.PrivateSpendM1.ROOT_T0 (decodeNf4 nf)).map liftFp) =
      EF3.zero := by
    apply ef3_horner_zeros alpha
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    rw [hSat slot phase c hc]; rfl
  rw [hZero] at hRun
  exact hRun

end WhirD13V2AirBridge
