import CashVM.WhirM2Blake3V2Cert
import Air.PrivateSpendM2V2
import MiniVmV3AirBridge

/-!
# WhirM2Blake3V2AirBridge — End-to-End Deployed Bytecode → `Air.PrivateSpendM2V2` → `M2Valid` Bridge

Closes the AIR-to-bytecode gap for shipped zero-Poseidon STARK board leader
**`whir-m2-blake3-v2`** (`stark/submission/private-spend-blake3.open-system.bch-2026.128/whir-m2-blake3-v2`,
`77,484 B` total tx, `1` tx, `8` inputs, `18,842 B` deployed bytecode across 5 scripts:
`70 B` `R.hex` + `8,904 B` `blob1.hex` + `5,428 B` `blob2.hex` + `1,096 B` `blob3.hex` + `3,344 B` `blob4.hex`,
`190 / 190` `OP_DEFINE` functions = 100.0% separate-spec certified) with a pure-kernel Lean 4 proof chain:

1. **Exact `Air.Fp` → `CashVM.WhirD13Spec.EF3` Lifting & `B2Ctx` Constructors (`mkB2CtxFp`):**
   lifts any 2,048-row × 64-column trace row `(row : Fin 2048, col : Fin 64 → Fp)`, public
   32-byte nullifier `nfBytes` (`decodeU32Vec8 nfBytes`), AIR challenge `alphaAir : EF3`,
   LogUp challenges `(gamma, beta, lam : Fp)`, and group selector `rGroup : Fin 3 → Fp` into
   exact CashVM `B2Ctx` buffers (`264 B` `rZc`, `1,536 B` `colBytes`, `32 B` `nfBytes`,
   `72 B` `rGroupB`, `24 B` challenges).
2. **Exact 29-Constraint Equivalence (`liftFp_m2v2AirConstraints_eq`):**
   proves that on ANY row lifted from `Air.Fp`, the 29 BLAKE3-v2 AIR constraints evaluated by
   deployed `blob2.hex` (`whirM2V2_blob2_ops` → `m2v2B2FnOps_71`, `EVAL_AIR_AND_LEAF_V2`,
   `2,776` ops, `28,358` VM steps) match `(Air.PrivateSpendM2V2.m2V2AirConstraints ...).map liftFp`
   against hardcoded `Air.Blake3.ROOT_T0` and `decodeU32Vec8 nfBytes` **element-by-element,
   in exact order, with exact sign and scaling**.
3. **Exact 32-Slot LogUp Leaf Equivalence (`liftFp_m2v2ExpandTTbl_eq`, `liftFp_m2v2LeafV_eq`):**
   proves that on ALL 2,048 rows (both active rows `c < 22` and `T_XOR6`/`T_XOR7` table rows
   `c ≥ 22`), the 32-entry doubling table `m2v2ExpandTTbl` and all 8 × 4-way LogUp rational-fraction
   combinations computed by deployed `blob2.hex` (`leafV`) match `Air.PrivateSpendM2V2.m2V2Slot`
   and `Air.PrivateSpendM2V2.evalTableSlot` identically!
4. **Deployed `blob2.hex` Bridge Theorem (`whirM2Blake3V2_deployed_blob2_eq_airV2`):**
   for ANY canonical cubic-extension challenge `alphaAir : EF3` and base-field LogUp challenges
   `(gamma, beta, rGroup, lam)`, executing deployed `whirM2V2_blob2_ops` (`RunsTo 28358`,
   installing all 72 `blob2` `OP_DEFINE`s and invoking `fn71`) computes the exact `EF3` reverse
   Horner fold of all 29 `Air.PrivateSpendM2V2.m2V2AirConstraints` AND the exact 8-group LogUp
   leaf value `m2V2LogUpLeafFp`!
5. **End-to-End Capstone Theorem (`whirM2Blake3V2_deployed_bytecode_implies_m2_valid`):**
   combining deployed `blob2.hex` (`whirM2V2_blob2_ops`) returning `airV = encodeEF3_24 EF3.zero`
   across all 2,048 rows and 29 distinct base-field challenges `{0..28} ⊂ Fp`, the pure-kernel
   polynomial root bound (`hornerFp_all_zero_of_roots`), exact LogUp multiset balance
   (`Air.PrivateSpendM2V2.LogUpBalanced`), and Track A2's `Air.PrivateSpendM2V2.m2_v2_air_sound_t0`
   proves **`Air.Blake3.M2Valid Air.Blake3.ROOT_T0 (decodeU32Vec8 nfBytes)`** — i.e., there exists
   a valid 32-bit private-spend BLAKE3 witness `(sk, noteRand, dirs, sibs)` with exact note
   commitment `cm`, nullifier binding `nf = decodeU32Vec8 nfBytes`, and 20-level unmodified
   BLAKE3 Merkle membership in `ROOT_T0`!

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace WhirM2Blake3V2AirBridge

open CashVM CashVM.Hoare CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirM2Blake3V2Bytes CashVM.WhirM2Blake3V2Decode CashVM.WhirM2Blake3V2Spec
open CashVM.WhirM2Blake3V2Cert
open Air Air.Fp Air.Blake3 Air.PrivateSpendM2V2
open MiniVmV3AirBridge

/-! ## Section 1: Additional `liftFp` Algebra & `whir-m2-blake3-v2` Byte Encoders -/

private theorem liftFp_nat1 : liftFp (Air.Fp.ofNat 1) = ⟨1, 0, 0⟩ := by decide
private theorem liftFp_nat2 : liftFp (Air.Fp.ofNat 2) = ⟨2, 0, 0⟩ := by decide
private theorem liftFp_nat3 : liftFp (Air.Fp.ofNat 3) = ⟨3, 0, 0⟩ := by decide
private theorem liftFp_nat4 : liftFp (Air.Fp.ofNat 4) = ⟨4, 0, 0⟩ := by decide
private theorem liftFp_nat8 : liftFp (Air.Fp.ofNat 8) = ⟨8, 0, 0⟩ := by decide
private theorem liftFp_nat9 : liftFp (Air.Fp.ofNat 9) = ⟨9, 0, 0⟩ := by decide
private theorem liftFp_nat48 : liftFp (Air.Fp.ofNat 48) = ⟨48, 0, 0⟩ := by decide

private theorem liftFp_ef3Neg (x : Air.Fp) :
    liftFp (-x) = ef3Neg (liftFp x) := by
  have h0 : (CashVM.WhirD13Spec.P - (0 : Int) % CashVM.WhirD13Spec.P) % CashVM.WhirD13Spec.P = 0 := by decide
  have hxlt : Int.ofNat x.val < CashVM.WhirD13Spec.P := by
    rw [← airP_int_eq_P]; exact Int.ofNat_lt.mpr x.lt
  have hxmod : Int.ofNat x.val % CashVM.WhirD13Spec.P = Int.ofNat x.val :=
    Int.emod_eq_of_lt (Int.ofNat_nonneg _) hxlt
  unfold ef3Neg liftFp
  dsimp only
  rw [h0, hxmod]
  congr 1
  by_cases hx0 : x.val = 0
  · have hneg0 : (-x).val = 0 := by
      show (Air.Fp.neg x).val = 0; unfold Air.Fp.neg; simp [hx0]; rfl
    rw [hneg0, hx0]; decide
  · have hneg : (-x).val = Air.P - x.val := by
      show (Air.Fp.neg x).val = Air.P - x.val; unfold Air.Fp.neg; simp [hx0]
    rw [hneg, ← airP_int_eq_P]
    have hx : x.val < Air.P := x.lt
    have hsub : Int.ofNat Air.P - Int.ofNat x.val = Int.ofNat (Air.P - x.val) := by
      simp only [Int.ofNat_eq_coe]; omega
    rw [hsub]
    exact (Int.emod_eq_of_lt (Int.ofNat_nonneg _) (Int.ofNat_lt.mpr (by omega))).symm

private theorem liftFp_m2v2OneMinus (x : Air.Fp) :
    liftFp (1 - x) = CashVM.WhirM2Blake3V2Spec.ef3OneMinus (liftFp x) := by
  rw [liftFp_sub, liftFp_one]; rfl

private theorem fp_one_sub_add (a b : Air.Fp) : (1 : Air.Fp) - (a + b) = 1 - a - b :=
  (Air.Fp.sub_sub 1 a b).symm

private theorem liftFp_m2v2AddBase (x : Air.Fp) (k : Nat) :
    liftFp (x + Air.Fp.ofNat k) = CashVM.WhirM2Blake3V2Spec.ef3AddBase (liftFp x) (Int.ofNat k) := by
  have hz : (0 : Int) % CashVM.WhirD13Spec.P = 0 := by decide
  rw [liftFp_add, liftFp_ofNat]
  unfold EF3.add CashVM.WhirM2Blake3V2Spec.ef3AddBase liftFp CashVM.WhirD13Spec.fAdd
  dsimp only
  rw [Int.add_zero, hz]
  congr 1
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem liftFp_addBase_48 (x : Air.Fp) :
    liftFp (x + Air.Fp.ofNat 48) = CashVM.WhirM2Blake3V2Spec.ef3AddBase (liftFp x) 48 :=
  liftFp_m2v2AddBase x 48

private theorem liftFp_scale_ef3 (x : Air.Fp) (k : Nat) :
    liftFp (x * Air.Fp.ofNat k) = EF3.scale (liftFp x) (Int.ofNat k) :=
  liftFp_scale x k

-- Exact literal-Int scaling lemmas matching `EF3.scale _ n` for every constant `n` in `m2v2EvalAirAndLeafV2Spec`
private theorem liftFp_sc_2 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 2) = EF3.scale (liftFp x) 2 := liftFp_scale_ef3 x 2
private theorem liftFp_sc_3 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 3) = EF3.scale (liftFp x) 3 := liftFp_scale_ef3 x 3
private theorem liftFp_sc_4 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 4) = EF3.scale (liftFp x) 4 := liftFp_scale_ef3 x 4
private theorem liftFp_sc_7 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 7) = EF3.scale (liftFp x) 7 := liftFp_scale_ef3 x 7
private theorem liftFp_sc_8 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 8) = EF3.scale (liftFp x) 8 := liftFp_scale_ef3 x 8
private theorem liftFp_sc_0x0B (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 0x0B) = EF3.scale (liftFp x) 0x0B := liftFp_scale_ef3 x 0x0B
private theorem liftFp_sc_16 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 16) = EF3.scale (liftFp x) 16 := liftFp_scale_ef3 x 16
private theorem liftFp_sc_32 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 32) = EF3.scale (liftFp x) 32 := liftFp_scale_ef3 x 32
private theorem liftFp_sc_64 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 64) = EF3.scale (liftFp x) 64 := liftFp_scale_ef3 x 64
private theorem liftFp_sc_128 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 128) = EF3.scale (liftFp x) 128 := liftFp_scale_ef3 x 128
private theorem liftFp_sc_1024 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 1024) = EF3.scale (liftFp x) 1024 := liftFp_scale_ef3 x 1024
private theorem liftFp_sc_4096 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 4096) = EF3.scale (liftFp x) 4096 := liftFp_scale_ef3 x 4096
private theorem liftFp_sc_8192 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 8192) = EF3.scale (liftFp x) 8192 := liftFp_scale_ef3 x 8192
private theorem liftFp_sc_16384 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 16384) = EF3.scale (liftFp x) 16384 := liftFp_scale_ef3 x 16384
private theorem liftFp_sc_65536 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 65536) = EF3.scale (liftFp x) 65536 := liftFp_scale_ef3 x 65536
private theorem liftFp_sc_262144 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 262144) = EF3.scale (liftFp x) 262144 := liftFp_scale_ef3 x 262144
private theorem liftFp_sc_524288 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 524288) = EF3.scale (liftFp x) 524288 := liftFp_scale_ef3 x 524288
private theorem liftFp_sc_1048576 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 1048576) = EF3.scale (liftFp x) 1048576 := liftFp_scale_ef3 x 1048576
private theorem liftFp_sc_4194304 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 4194304) = EF3.scale (liftFp x) 4194304 := liftFp_scale_ef3 x 4194304
private theorem liftFp_sc_16777216 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 16777216) = EF3.scale (liftFp x) 16777216 := liftFp_scale_ef3 x 16777216
private theorem liftFp_sc_33554432 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 33554432) = EF3.scale (liftFp x) 33554432 := liftFp_scale_ef3 x 33554432
private theorem liftFp_sc_67108864 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 67108864) = EF3.scale (liftFp x) 67108864 := liftFp_scale_ef3 x 67108864
private theorem liftFp_sc_268435456 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 268435456) = EF3.scale (liftFp x) 268435456 := liftFp_scale_ef3 x 268435456
private theorem liftFp_sc_2147483648 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 2147483648) = EF3.scale (liftFp x) 2147483648 := liftFp_scale_ef3 x 2147483648
private theorem liftFp_inv2_32 (x : Air.Fp) : liftFp (x * INV_2_32) = EF3.scale (liftFp x) M2V2_INV_2_32 := liftFp_scale_ef3 x 0xFFFFFFFE00000002

private theorem liftFp_m2v2XorB (a b : Air.Fp) :
    liftFp (a + b - a * b * Air.Fp.ofNat 2) = m2v2XorB (liftFp a) (liftFp b) := by
  unfold m2v2XorB
  rw [liftFp_sub, liftFp_add, liftFp_sc_2, liftFp_mul]

private theorem liftFp_list_getD (xs : List Air.Fp) (i : Nat) :
    liftFp (xs.getD i 0) = (xs.map liftFp).getD i EF3.zero :=
  liftFp_getD xs i

private theorem liftFp_finRange_getD {n : Nat} (f : Fin n → Air.Fp) (i : Nat) (hi : i < n) :
    (((List.finRange n).map f).map liftFp).getD i EF3.zero = liftFp (f ⟨i, hi⟩) := by
  rw [← liftFp_list_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; exact hi), Option.getD_some,
      List.getElem_map, List.getElem_finRange]
  rfl

/-- Decode a 32-byte nullifier buffer into 8 unsigned 32-bit little-endian words (`Fin 8 → Nat`). -/
def decodeU32Vec8 (nfBytes : ByteArray) : Fin 8 → Nat :=
  fun i => m2v2ReadU32LE nfBytes (4 * i.val)

theorem decodeU32Vec8_lt (nfBytes : ByteArray) (hsz : nfBytes.size = 32) (i : Fin 8) :
    decodeU32Vec8 nfBytes i < 2 ^ 32 := by
  unfold decodeU32Vec8 m2v2ReadU32LE
  have hex : (nfBytes.extract (4 * i.val) (4 * i.val + 4)).size = 4 := by
    rw [ba_size_extract nfBytes (4 * i.val) (4 * i.val + 4) (by omega)]
    have hi := i.isLt; omega
  have hlt := decodeNatLE_lt_256_pow (nfBytes.extract (4 * i.val) (4 * i.val + 4)).data.toList
  have hlen : (nfBytes.extract (4 * i.val) (4 * i.val + 4)).data.toList.length = 4 := hex
  rw [hlen] at hlt
  exact Nat.lt_of_lt_of_eq hlt (by decide)

/-- Encode a `Fin 2048` row coordinate vector (`11 × Fp`) into a `264 B` `EF3` buffer. -/
def encodeRowBits11 (row : Fin 2048) : ByteArray := encodeFpVec (rowBits row)

/-- Encode a `Fin 64` trace row (`64 × Fp`) into a `1,536 B` `EF3` buffer. -/
def encodeCol64 (col : Fin 64 → Air.Fp) : ByteArray := encodeFpVec col

/-- Encode a 3-element GKR group point (`3 × Fp`) into a `72 B` `EF3` buffer. -/
def encodeRGroup3 (rg : Fin 3 → Air.Fp) : ByteArray := encodeFpVec rg

private theorem m2v2DecodeEF3Slice_encodeFpVec {n : Nat} (f : Fin n → Air.Fp) :
    m2v2DecodeEF3Slice (encodeFpVec f) 0 n = ((List.finRange n).map f).map liftFp := by
  have hlen : (((List.finRange n).map f).map liftFp).length = n := by simp
  have hcan : ∀ x ∈ (((List.finRange n).map f).map liftFp), x.canonical := by
    intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact liftFp_canon y
  apply List.ext_getElem
  · simp [m2v2DecodeEF3Slice]
  · intro i h1 _
    have hi : i < n := by simp [m2v2DecodeEF3Slice] at h1; exact h1
    simp only [m2v2DecodeEF3Slice, List.getElem_map, List.getElem_range, Nat.zero_add]
    unfold encodeFpVec
    rw [encodeEF3List_extract _ i (by omega),
        decodeEF3_24_encodeEF3_24 _ (hcan _ (List.getElem_mem (by omega)))]
    simp only [List.getElem_map, List.getElem_finRange]

/-- Build a valid CashVM `B2Ctx` directly from base-field trace data and challenges. -/
def mkB2CtxFp (row : Fin 2048) (col : Fin 64 → Air.Fp)
    (nfBytes : ByteArray) (hnf : nfBytes.size = 32)
    (alphaAir : EF3) (halphaC : alphaAir.canonical)
    (gamma beta : Air.Fp) (rGroup : Fin 3 → Air.Fp) (lam : Air.Fp) : B2Ctx where
  rZc := encodeRowBits11 row
  colBytes := encodeCol64 col
  nfBytes := nfBytes
  alphaAirB := encodeEF3_24 alphaAir
  gammaB := encodeEF3_24 (liftFp gamma)
  betaB := encodeEF3_24 (liftFp beta)
  rGroupB := encodeRGroup3 rGroup
  lamB := encodeEF3_24 (liftFp lam)
  hRzc := encodeFpVec_size (rowBits row)
  hCol := encodeFpVec_size col
  hNf := hnf
  hAlp := encodeEF3_24_size alphaAir
  hGam := encodeEF3_24_size (liftFp gamma)
  hBet := encodeEF3_24_size (liftFp beta)
  hRgr := encodeFpVec_size rGroup
  hLam := encodeEF3_24_size (liftFp lam)
  hRzcC := fun i hi => by
    rw [show 24 * i + 24 = 24 * (i + 1) by omega]; exact encodeFpVec_canon (rowBits row) i hi
  hColC := fun i hi => by
    rw [show 24 * i + 24 = 24 * (i + 1) by omega]; exact encodeFpVec_canon col i hi
  hAlpC := by rw [decodeEF3_24_encodeEF3_24 alphaAir halphaC]; exact halphaC
  hGamC := by rw [decodeEF3_24_encodeEF3_24 _ (liftFp_canon gamma)]; exact liftFp_canon gamma
  hBetC := by rw [decodeEF3_24_encodeEF3_24 _ (liftFp_canon beta)]; exact liftFp_canon beta
  hRgrC := fun i hi => by
    rw [show 24 * i + 24 = 24 * (i + 1) by omega]; exact encodeFpVec_canon rGroup i hi
  hLamC := by rw [decodeEF3_24_encodeEF3_24 _ (liftFp_canon lam)]; exact liftFp_canon lam

private theorem mkB2CtxFp_fields (row : Fin 2048) (col : Fin 64 → Air.Fp)
    (nfBytes : ByteArray) (hnf : nfBytes.size = 32)
    (alphaAir : EF3) (halphaC : alphaAir.canonical)
    (gamma beta : Air.Fp) (rGroup : Fin 3 → Air.Fp) (lam : Air.Fp) :
    let c := mkB2CtxFp row col nfBytes hnf alphaAir halphaC gamma beta rGroup lam
    c.x = ((List.finRange 11).map (rowBits row)).map liftFp ∧
    c.col = ((List.finRange 64).map col).map liftFp ∧
    c.rGroup = ((List.finRange 3).map rGroup).map liftFp ∧
    c.alphaAir = alphaAir ∧
    c.gamma = liftFp gamma ∧
    c.beta = liftFp beta ∧
    c.lam = liftFp lam := by
  dsimp only [mkB2CtxFp, B2Ctx.x, B2Ctx.col, B2Ctx.rGroup, B2Ctx.alphaAir, B2Ctx.gamma, B2Ctx.beta, B2Ctx.lam,
              encodeRowBits11, encodeCol64, encodeRGroup3]
  refine ⟨m2v2DecodeEF3Slice_encodeFpVec (rowBits row),
          m2v2DecodeEF3Slice_encodeFpVec col,
          m2v2DecodeEF3Slice_encodeFpVec rGroup,
          decodeEF3_24_encodeEF3_24 alphaAir halphaC,
          decodeEF3_24_encodeEF3_24 _ (liftFp_canon gamma),
          decodeEF3_24_encodeEF3_24 _ (liftFp_canon beta),
          decodeEF3_24_encodeEF3_24 _ (liftFp_canon lam)⟩

/-! ## Section 2: Constant-Table & Coordinate-Evaluator Bridges (`CashVM` ↔ `Air.PrivateSpendM2V2`) -/

private theorem liftFp_m2v2ReconA (col : Fin 64 → Air.Fp) (off : Nat) (hoff : off + 5 ≤ 64) :
    m2v2ReconA (((List.finRange 64).map col).map liftFp) off =
    liftFp (reconA (col ⟨off, by omega⟩) (col ⟨off + 1, by omega⟩) (col ⟨off + 2, by omega⟩)
                   (col ⟨off + 3, by omega⟩) (col ⟨off + 4, by omega⟩)) := by
  unfold m2v2ReconA reconA
  dsimp only
  rw [Nat.add_zero,
      liftFp_finRange_getD col off (by omega),
      liftFp_finRange_getD col (off + 1) (by omega),
      liftFp_finRange_getD col (off + 2) (by omega),
      liftFp_finRange_getD col (off + 3) (by omega),
      liftFp_finRange_getD col (off + 4) (by omega)]
  rw [← liftFp_sc_64, ← liftFp_sc_4096, ← liftFp_sc_524288, ← liftFp_sc_67108864]
  simp only [← liftFp_add]

private theorem liftFp_m2v2ReconB (col : Fin 64 → Air.Fp) (off : Nat) (hoff : off + 5 ≤ 64) :
    m2v2ReconB (((List.finRange 64).map col).map liftFp) off =
    liftFp (reconB (col ⟨off, by omega⟩) (col ⟨off + 1, by omega⟩) (col ⟨off + 2, by omega⟩)
                   (col ⟨off + 3, by omega⟩) (col ⟨off + 4, by omega⟩)) := by
  unfold m2v2ReconB reconB
  dsimp only
  rw [Nat.add_zero,
      liftFp_finRange_getD col off (by omega),
      liftFp_finRange_getD col (off + 1) (by omega),
      liftFp_finRange_getD col (off + 2) (by omega),
      liftFp_finRange_getD col (off + 3) (by omega),
      liftFp_finRange_getD col (off + 4) (by omega)]
  rw [← liftFp_sc_128, ← liftFp_sc_16384, ← liftFp_sc_1048576, ← liftFp_sc_67108864]
  simp only [← liftFp_add]

private theorem liftFp_m2v2EvalEq2 (x0 x1 : Air.Fp) :
    m2v2EvalEq2 (liftFp x0) (liftFp x1) = ((List.finRange 4).map (eq2Table x0 x1)).map liftFp := by
  unfold m2v2EvalEq2
  have hfr : List.finRange 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by decide
  rw [hfr]
  simp only [List.map_cons, List.map_nil, eq2Table, ← liftFp_m2v2OneMinus, ← liftFp_mul]

private theorem liftFp_m2v2EvalEq2_getD (x0 x1 : Air.Fp) (i : Fin 4) :
    (m2v2EvalEq2 (liftFp x0) (liftFp x1)).getD i.val EF3.zero = liftFp (eq2Table x0 x1 i) := by
  rw [liftFp_m2v2EvalEq2, liftFp_finRange_getD]

private theorem liftFp_m2v2Eq3Tab (x0 x1 x2 : Air.Fp) :
    m2v2Eq3Tab (liftFp x0) (liftFp x1) (liftFp x2) =
    ((List.finRange 8).map (eq3Table x0 x1 x2)).map liftFp := by
  unfold m2v2Eq3Tab
  rw [liftFp_m2v2EvalEq2]
  have hfr4 : List.finRange 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by decide
  have hfr8 : List.finRange 8 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩] := by decide
  rw [hfr4, hfr8]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, eq3Table,
             show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide,
             show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide,
             show ¬ ((4 : Nat) < 4) by decide, show ¬ ((5 : Nat) < 4) by decide,
             show ¬ ((6 : Nat) < 4) by decide, show ¬ ((7 : Nat) < 4) by decide,
             ↓reduceDIte, ← liftFp_m2v2OneMinus, ← liftFp_mul]

private theorem liftFp_m2v2Eq3Tab_getD (x0 x1 x2 : Air.Fp) (i : Fin 8) :
    (m2v2Eq3Tab (liftFp x0) (liftFp x1) (liftFp x2)).getD i.val EF3.zero = liftFp (eq3Table x0 x1 x2 i) := by
  rw [liftFp_m2v2Eq3Tab, liftFp_finRange_getD]

private theorem liftFp_linEq2_fold4 (x0 x1 : Air.Fp) (vals : List Nat) (f : Fin 4 → Nat) (step off : Nat)
    (hmatch : ∀ i : Fin 4, vals.getD (step * i.val + off) 0 = f i) :
    (List.range 4).foldl (fun acc i =>
      EF3.add acc (EF3.scale ((m2v2EvalEq2 (liftFp x0) (liftFp x1)).getD i EF3.zero)
        (Int.ofNat (vals.getD (step * i + off) 0)))) EF3.zero =
    liftFp ((List.finRange 4).foldl (fun acc i => acc + eq2Table x0 x1 i * Air.Fp.ofNat (f i)) 0) := by
  have hr4 : List.range 4 = [0, 1, 2, 3] := by decide
  have hf4 : List.finRange 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by decide
  rw [hr4, hf4]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [liftFp_m2v2EvalEq2_getD x0 x1 ⟨0, by decide⟩,
      liftFp_m2v2EvalEq2_getD x0 x1 ⟨1, by decide⟩,
      liftFp_m2v2EvalEq2_getD x0 x1 ⟨2, by decide⟩,
      liftFp_m2v2EvalEq2_getD x0 x1 ⟨3, by decide⟩,
      hmatch ⟨0, by decide⟩, hmatch ⟨1, by decide⟩, hmatch ⟨2, by decide⟩, hmatch ⟨3, by decide⟩]
  simp only [← liftFp_zero, ← liftFp_scale_ef3, ← liftFp_add]

private theorem m2v2_root_t0_eq (i : Fin 8) :
    M2V2_ROOT_T0_WORDS.getD i.val 0 = Air.Blake3.ROOT_T0 i := by
  revert i; decide

private theorem m2v2_blake3_iv_eq (i : Fin 8) :
    M2V2_BLAKE3_IV.getD i.val 0 = Air.Blake3.BLAKE3_IV i := by
  revert i; decide

private theorem m2v2_g_indices_eq (g : Fin 8) (k : Fin 4) :
    ((M2V2_G_INDICES.getD g.val []).getD k.val 0) = (Air.Blake3.G_INDICES g k).val := by
  revert g k; decide

private theorem m2v2_msg_sched_eq (r : Fin 7) (g : Fin 8) :
    ((M2V2_MSG_SCHED.getD r.val []).getD g.val (0, 0)).1 = (Air.Blake3.MSG_SCHED r g ⟨0, by decide⟩).val ∧
    ((M2V2_MSG_SCHED.getD r.val []).getD g.val (0, 0)).2 = (Air.Blake3.MSG_SCHED r g ⟨1, by decide⟩).val := by
  revert r g; decide

private theorem liftFp_gIdx (x0 x1 x2 : Air.Fp) (k : Fin 4) :
    (List.range 8).foldl (fun acc g =>
      EF3.add acc (EF3.scale ((m2v2Eq3Tab (liftFp x0) (liftFp x1) (liftFp x2)).getD g EF3.zero)
        (Int.ofNat ((M2V2_G_INDICES.getD g []).getD k.val 0)))) EF3.zero =
    liftFp ((List.finRange 8).foldl (fun acc g =>
      acc + eq3Table x0 x1 x2 g * Air.Fp.ofNat (Air.Blake3.G_INDICES g k).val) 0) := by
  have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  have hf8 : List.finRange 8 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩] := by decide
  rw [hr8, hf8]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨0, by decide⟩, liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨1, by decide⟩,
      liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨2, by decide⟩, liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨3, by decide⟩,
      liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨4, by decide⟩, liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨5, by decide⟩,
      liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨6, by decide⟩, liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨7, by decide⟩,
      m2v2_g_indices_eq ⟨0, by decide⟩ k, m2v2_g_indices_eq ⟨1, by decide⟩ k,
      m2v2_g_indices_eq ⟨2, by decide⟩ k, m2v2_g_indices_eq ⟨3, by decide⟩ k,
      m2v2_g_indices_eq ⟨4, by decide⟩ k, m2v2_g_indices_eq ⟨5, by decide⟩ k,
      m2v2_g_indices_eq ⟨6, by decide⟩ k, m2v2_g_indices_eq ⟨7, by decide⟩ k]
  simp only [← liftFp_zero, ← liftFp_scale_ef3, ← liftFp_add]

private theorem liftFp_imx_imy (x0 x1 x2 x3 x4 x5 : Air.Fp) :
    let eqG := m2v2Eq3Tab (liftFp x0) (liftFp x1) (liftFp x2)
    let eqR := m2v2Eq3Tab (liftFp x3) (liftFp x4) (liftFp x5)
    ((List.range 7).foldl (fun acc r =>
      let sx := (List.range 8).foldl (fun s g =>
        EF3.add s (EF3.scale (eqG.getD g EF3.zero) (Int.ofNat ((M2V2_MSG_SCHED.getD r []).getD g (0, 0)).1))) EF3.zero
      EF3.add acc (EF3.mul (eqR.getD r EF3.zero) sx)) EF3.zero =
      liftFp ((List.finRange 7).foldl (fun acc r =>
        let sr := (List.finRange 8).foldl
          (fun a g => a + eq3Table x0 x1 x2 g * Air.Fp.ofNat (Air.Blake3.MSG_SCHED r g ⟨0, by decide⟩).val) 0
        acc + eq3Table x3 x4 x5 ⟨r.val, by omega⟩ * sr) 0)) ∧
    ((List.range 7).foldl (fun acc r =>
      let sy := (List.range 8).foldl (fun s g =>
        EF3.add s (EF3.scale (eqG.getD g EF3.zero) (Int.ofNat ((M2V2_MSG_SCHED.getD r []).getD g (0, 0)).2))) EF3.zero
      EF3.add acc (EF3.mul (eqR.getD r EF3.zero) sy)) EF3.zero =
      liftFp ((List.finRange 7).foldl (fun acc r =>
        let sr := (List.finRange 8).foldl
          (fun a g => a + eq3Table x0 x1 x2 g * Air.Fp.ofNat (Air.Blake3.MSG_SCHED r g ⟨1, by decide⟩).val) 0
        acc + eq3Table x3 x4 x5 ⟨r.val, by omega⟩ * sr) 0)) := by
  have hr7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
  have hf7 : List.finRange 7 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] := by decide
  have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  have hf8 : List.finRange 8 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩] := by decide
  have hRowX : ∀ r : Fin 7,
      (List.range 8).foldl (fun s g =>
        EF3.add s (EF3.scale ((m2v2Eq3Tab (liftFp x0) (liftFp x1) (liftFp x2)).getD g EF3.zero)
          (Int.ofNat ((M2V2_MSG_SCHED.getD r.val []).getD g (0, 0)).1))) EF3.zero =
      liftFp ((List.finRange 8).foldl
        (fun a g => a + eq3Table x0 x1 x2 g * Air.Fp.ofNat (Air.Blake3.MSG_SCHED r g ⟨0, by decide⟩).val) 0) := by
    intro r; rw [hr8, hf8]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨0, by decide⟩, liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨1, by decide⟩,
        liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨2, by decide⟩, liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨3, by decide⟩,
        liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨4, by decide⟩, liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨5, by decide⟩,
        liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨6, by decide⟩, liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨7, by decide⟩,
        (m2v2_msg_sched_eq r ⟨0, by decide⟩).1, (m2v2_msg_sched_eq r ⟨1, by decide⟩).1,
        (m2v2_msg_sched_eq r ⟨2, by decide⟩).1, (m2v2_msg_sched_eq r ⟨3, by decide⟩).1,
        (m2v2_msg_sched_eq r ⟨4, by decide⟩).1, (m2v2_msg_sched_eq r ⟨5, by decide⟩).1,
        (m2v2_msg_sched_eq r ⟨6, by decide⟩).1, (m2v2_msg_sched_eq r ⟨7, by decide⟩).1]
    simp only [← liftFp_zero, ← liftFp_scale_ef3, ← liftFp_add]
  have hRowY : ∀ r : Fin 7,
      (List.range 8).foldl (fun s g =>
        EF3.add s (EF3.scale ((m2v2Eq3Tab (liftFp x0) (liftFp x1) (liftFp x2)).getD g EF3.zero)
          (Int.ofNat ((M2V2_MSG_SCHED.getD r.val []).getD g (0, 0)).2))) EF3.zero =
      liftFp ((List.finRange 8).foldl
        (fun a g => a + eq3Table x0 x1 x2 g * Air.Fp.ofNat (Air.Blake3.MSG_SCHED r g ⟨1, by decide⟩).val) 0) := by
    intro r; rw [hr8, hf8]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨0, by decide⟩, liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨1, by decide⟩,
        liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨2, by decide⟩, liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨3, by decide⟩,
        liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨4, by decide⟩, liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨5, by decide⟩,
        liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨6, by decide⟩, liftFp_m2v2Eq3Tab_getD x0 x1 x2 ⟨7, by decide⟩,
        (m2v2_msg_sched_eq r ⟨0, by decide⟩).2, (m2v2_msg_sched_eq r ⟨1, by decide⟩).2,
        (m2v2_msg_sched_eq r ⟨2, by decide⟩).2, (m2v2_msg_sched_eq r ⟨3, by decide⟩).2,
        (m2v2_msg_sched_eq r ⟨4, by decide⟩).2, (m2v2_msg_sched_eq r ⟨5, by decide⟩).2,
        (m2v2_msg_sched_eq r ⟨6, by decide⟩).2, (m2v2_msg_sched_eq r ⟨7, by decide⟩).2]
    simp only [← liftFp_zero, ← liftFp_scale_ef3, ← liftFp_add]
  dsimp only
  constructor
  · rw [hr7, hf7]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [liftFp_m2v2Eq3Tab_getD x3 x4 x5 ⟨0, by decide⟩, liftFp_m2v2Eq3Tab_getD x3 x4 x5 ⟨1, by decide⟩,
        liftFp_m2v2Eq3Tab_getD x3 x4 x5 ⟨2, by decide⟩, liftFp_m2v2Eq3Tab_getD x3 x4 x5 ⟨3, by decide⟩,
        liftFp_m2v2Eq3Tab_getD x3 x4 x5 ⟨4, by decide⟩, liftFp_m2v2Eq3Tab_getD x3 x4 x5 ⟨5, by decide⟩,
        liftFp_m2v2Eq3Tab_getD x3 x4 x5 ⟨6, by decide⟩,
        hRowX ⟨0, by decide⟩, hRowX ⟨1, by decide⟩, hRowX ⟨2, by decide⟩, hRowX ⟨3, by decide⟩,
        hRowX ⟨4, by decide⟩, hRowX ⟨5, by decide⟩, hRowX ⟨6, by decide⟩]
    simp only [← liftFp_zero, ← liftFp_mul, ← liftFp_add]
  · rw [hr7, hf7]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [liftFp_m2v2Eq3Tab_getD x3 x4 x5 ⟨0, by decide⟩, liftFp_m2v2Eq3Tab_getD x3 x4 x5 ⟨1, by decide⟩,
        liftFp_m2v2Eq3Tab_getD x3 x4 x5 ⟨2, by decide⟩, liftFp_m2v2Eq3Tab_getD x3 x4 x5 ⟨3, by decide⟩,
        liftFp_m2v2Eq3Tab_getD x3 x4 x5 ⟨4, by decide⟩, liftFp_m2v2Eq3Tab_getD x3 x4 x5 ⟨5, by decide⟩,
        liftFp_m2v2Eq3Tab_getD x3 x4 x5 ⟨6, by decide⟩,
        hRowY ⟨0, by decide⟩, hRowY ⟨1, by decide⟩, hRowY ⟨2, by decide⟩, hRowY ⟨3, by decide⟩,
        hRowY ⟨4, by decide⟩, hRowY ⟨5, by decide⟩, hRowY ⟨6, by decide⟩]
    simp only [← liftFp_zero, ← liftFp_mul, ← liftFp_add]

/-! ## Section 3: Exact 29-Constraint & 32-Slot LogUp Equivalence (`CashVM` ↔ `Air.PrivateSpendM2V2`) -/

/-- Exact 4-way rational fraction combination in `Air.Fp`. -/
def addFracFp (p0 q0 p1 q1 : Air.Fp) : Air.Fp × Air.Fp :=
  (p0 * q1 + p1 * q0, q0 * q1)

def combine4FracFp (p q : Fin 4 → Air.Fp) : Air.Fp × Air.Fp :=
  let (p01, q01) := addFracFp (p ⟨0, by decide⟩) (q ⟨0, by decide⟩) (p ⟨1, by decide⟩) (q ⟨1, by decide⟩)
  let (p23, q23) := addFracFp (p ⟨2, by decide⟩) (q ⟨2, by decide⟩) (p ⟨3, by decide⟩) (q ⟨3, by decide⟩)
  addFracFp p01 q01 p23 q23

/-- Exact Layer-3 base-field LogUp leaf value for `row : Fin 2048` built directly from
    `Air.PrivateSpendM2V2.m2V2Slot` across all 8 groups × 4 slots. -/
def m2V2LogUpLeafFp (tr : Fin 2048 → Fin 64 → Air.Fp) (row : Fin 2048)
    (gamma beta : Air.Fp) (rGroup : Fin 3 → Air.Fp) (lam : Air.Fp) : Air.Fp :=
  let eqGr := eq3Table (rGroup ⟨0, by decide⟩) (rGroup ⟨1, by decide⟩) (rGroup ⟨2, by decide⟩)
  (List.finRange 8).foldl (fun acc g =>
    let ns : Fin 4 → Air.Fp := fun j => (m2V2Slot tr row ⟨4 * g.val + j.val, by omega⟩).1
    let ds : Fin 4 → Air.Fp := fun j => evalTupleFP gamma beta (m2V2Slot tr row ⟨4 * g.val + j.val, by omega⟩).2
    let (pg, qg) := combine4FracFp ns ds
    acc + eqGr g * (pg + lam * qg)) 0

private theorem dblList_spec (k : Nat) (del : Nat → Air.Fp) (base : Air.Fp) :
    let tbl := (List.range k).foldl (fun t b => t ++ t.map (fun v => v + del b)) [base]
    tbl.length = 2 ^ k ∧
    ∀ idx : Nat, idx < 2 ^ k →
      tbl.getD idx 0 = (List.range k).foldl (fun acc b => if (idx / 2 ^ b) % 2 = 1 then acc + del b else acc) base := by
  induction k with
  | zero =>
    refine ⟨rfl, fun idx hidx => ?_⟩
    have : idx = 0 := by omega
    subst this; rfl
  | succ m ih =>
    obtain ⟨hlen, hget⟩ := ih
    generalize hprev : (List.range m).foldl (fun t b => t ++ t.map (fun v => v + del b)) [base] = prev at hlen hget ⊢
    have hfold : (List.range (m + 1)).foldl (fun t b => t ++ t.map (fun v => v + del b)) [base] =
        prev ++ prev.map (fun v => v + del m) := by
      rw [List.range_succ, List.foldl_append, hprev]; rfl
    rw [hfold]
    constructor
    · simp only [List.length_append, List.length_map, hlen, Nat.pow_succ]; omega
    · intro idx hidx
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hlt : idx < 2 ^ m
      · have hbit0 : (idx / 2 ^ m) % 2 = 0 := by rw [Nat.div_eq_of_lt hlt]
        have hgetL : (prev ++ prev.map (fun v => v + del m)).getD idx 0 = prev.getD idx 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
        rw [hgetL, hbit0]
        simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
        exact hget idx hlt
      · have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
        have hsub : idx - 2 ^ m < 2 ^ m := by omega
        have hbit1 : (idx / 2 ^ m) % 2 = 1 := by
          have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
          have h1 : idx / 2 ^ m = 1 := by
            have hle : 2 ^ m ≤ idx := by omega
            have hlt2 : idx < 2 * 2 ^ m := by omega
            have hdiv := Nat.div_add_mod idx (2 ^ m)
            have hmod := Nat.mod_lt idx hpos
            have hge1 : 1 ≤ idx / 2 ^ m := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
            have hlt2' : idx / 2 ^ m < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
            omega
          rw [h1]
        have hgetR : (prev ++ prev.map (fun v => v + del m)).getD idx 0 = prev.getD (idx - 2 ^ m) 0 + del m := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
              List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [hgetR, hbit1, if_pos rfl]
        have hSameBits : ∀ (b : Nat), b < m → ((idx - 2 ^ m) / 2 ^ b) % 2 = (idx / 2 ^ b) % 2 := by
          intro b hb
          have hpowM : 2 ^ m = 2 ^ b * 2 ^ (m - b) := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
          have heven : 2 ∣ 2 ^ (m - b) := by
            have hmb : m - b = (m - b - 1) + 1 := by omega
            rw [hmb, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
          have hdiv : idx / 2 ^ b = (idx - 2 ^ m) / 2 ^ b + 2 ^ (m - b) := by
            have hsplit : idx = (idx - 2 ^ m) + 2 ^ b * 2 ^ (m - b) := by rw [← hpowM]; omega
            conv => lhs; rw [hsplit]
            exact Nat.add_mul_div_left (idx - 2 ^ m) (2 ^ (m - b)) (Nat.two_pow_pos b)
          rw [hdiv]
          obtain ⟨q, hq2⟩ := heven
          rw [hq2]; omega
        have hFoldCongr : ∀ (l : List Nat), (∀ b ∈ l, b < m) → ∀ init : Air.Fp,
            l.foldl (fun acc b => if ((idx - 2 ^ m) / 2 ^ b) % 2 = 1 then acc + del b else acc) init =
            l.foldl (fun acc b => if (idx / 2 ^ b) % 2 = 1 then acc + del b else acc) init := by
          intro l; induction l with
          | nil => intro _ _; rfl
          | cons b bs ihB =>
            intro hl init
            simp only [List.foldl_cons, hSameBits b (hl b (List.mem_cons_self ..))]
            exact ihB (fun b' hb' => hl b' (List.mem_cons_of_mem _ hb')) _
        rw [hget (idx - 2 ^ m) hsub, hFoldCongr (List.range m) (fun b hb => List.mem_range.mp hb) base]

/-- **Exact 32-Entry Doubling-Table Equivalence (`m2v2ExpandTTbl` ↔ `Air.PrivateSpendM2V2.evalTableSlot`):**
    For ANY row coordinates `x : Fin 11 → Air.Fp`, challenges `(gamma, beta)`, and slot `s : Fin 32`,
    slot `s` of `m2v2ExpandTTbl` equals `liftFp (evalTableSlot x s gamma beta)`! -/
theorem liftFp_m2v2ExpandTTbl_eq (x : Fin 11 → Air.Fp) (gamma beta : Air.Fp) (s : Fin 32) :
    let xL := ((List.finRange 11).map x).map liftFp
    let gx i := xL.getD i EF3.zero
    let o9 := CashVM.WhirM2Blake3V2Spec.ef3OneMinus (gx 9)
    let isT7 := EF3.mul (gx 10) (gx 9)
    let isT6 := EF3.mul (EF3.mul (EF3.mul (gx 10) o9) (gx 8)) (gx 7)
    let b2 := EF3.sq (liftFp beta)
    let b3 := EF3.mul b2 (liftFp beta)
    let enc4 (t0 t1 t2 t3 : EF3) : EF3 :=
      EF3.add (EF3.add (EF3.add (EF3.add (liftFp gamma) t0) (EF3.mul (liftFp beta) t1)) (EF3.mul b2 t2)) (EF3.mul b3 t3)
    let a6lo5 := EF3.add (EF3.add (EF3.add (EF3.add (gx 1) (EF3.scale (gx 2) 2))
                   (EF3.scale (gx 3) 4)) (EF3.scale (gx 4) 8)) (EF3.scale (gx 5) 16)
    let a6 := EF3.add a6lo5 (EF3.scale (gx 6) 32)
    let d6Base := enc4 ⟨1, 0, 0⟩ a6 (EF3.scale (gx 0) 32)
                    (EF3.add a6lo5 (EF3.scale (m2v2XorB (gx 6) (gx 0)) 32))
    let a7lo5 := EF3.add (EF3.add (EF3.add (EF3.add (gx 2) (EF3.scale (gx 3) 2))
                   (EF3.scale (gx 4) 4)) (EF3.scale (gx 5) 8)) (EF3.scale (gx 6) 16)
    let a7 := EF3.add (EF3.add a7lo5 (EF3.scale (gx 7) 32)) (EF3.scale (gx 8) 64)
    let d7Base := enc4 ⟨2, 0, 0⟩ a7 (EF3.add (EF3.scale (gx 0) 32) (EF3.scale (gx 1) 64))
                    (EF3.add (EF3.add a7lo5 (EF3.scale (m2v2XorB (gx 7) (gx 0)) 32))
                      (EF3.scale (m2v2XorB (gx 8) (gx 1)) 64))
    let tBase := EF3.add (EF3.mul isT6 d6Base) (EF3.mul isT7 d7Base)
    (m2v2ExpandTTbl xL b2 b3 isT6 isT7 tBase).getD s.val EF3.zero =
    liftFp (evalTableSlot x s gamma beta) := by
  have hDblLift : ∀ (l : List Nat) (del : Nat → Air.Fp) (acc : List Air.Fp),
      (l.foldl (fun t b => t ++ t.map (fun v => v + del b)) acc).map liftFp =
      l.foldl (fun t b => t ++ t.map (fun v => EF3.add v (liftFp (del b)))) (acc.map liftFp) := by
    intro l del; induction l with
    | nil => intro acc; rfl
    | cons b bs ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih, List.map_append, List.map_map, List.map_map]
      have hmap : List.map (liftFp ∘ fun v => v + del b) acc =
          List.map ((fun v => v.add (liftFp (del b))) ∘ liftFp) acc := by
        apply List.map_congr_left; intro v _; exact liftFp_add v (del b)
      rw [hmap]
  dsimp only
  unfold m2v2ExpandTTbl evalTableSlot evalRowCoordsV2 TAG_XOR6 TAG_XOR7
  dsimp only
  let rc := evalRowCoordsV2 x
  let b2Fp := beta * beta; let b3Fp := b2Fp * beta
  let enc4Fp (t0 t1 t2 t3 : Air.Fp) : Air.Fp := gamma + t0 + beta * t1 + b2Fp * t2 + b3Fp * t3
  let a6lo5Fp := x ⟨1, by decide⟩ + x ⟨2, by decide⟩ * Air.Fp.ofNat 2 + x ⟨3, by decide⟩ * Air.Fp.ofNat 4 +
                 x ⟨4, by decide⟩ * Air.Fp.ofNat 8 + x ⟨5, by decide⟩ * Air.Fp.ofNat 16
  let a6Fp := a6lo5Fp + x ⟨6, by decide⟩ * Air.Fp.ofNat 32
  let d6BaseFp := enc4Fp (Air.Fp.ofNat 1) a6Fp (x ⟨0, by decide⟩ * Air.Fp.ofNat 32)
    (a6lo5Fp + (x ⟨6, by decide⟩ + x ⟨0, by decide⟩ - x ⟨6, by decide⟩ * x ⟨0, by decide⟩ * Air.Fp.ofNat 2) * Air.Fp.ofNat 32)
  let a7lo5Fp := x ⟨2, by decide⟩ + x ⟨3, by decide⟩ * Air.Fp.ofNat 2 + x ⟨4, by decide⟩ * Air.Fp.ofNat 4 +
                 x ⟨5, by decide⟩ * Air.Fp.ofNat 8 + x ⟨6, by decide⟩ * Air.Fp.ofNat 16
  let a7Fp := a7lo5Fp + x ⟨7, by decide⟩ * Air.Fp.ofNat 32 + x ⟨8, by decide⟩ * Air.Fp.ofNat 64
  let d7BaseFp := enc4Fp (Air.Fp.ofNat 2) a7Fp (x ⟨0, by decide⟩ * Air.Fp.ofNat 32 + x ⟨1, by decide⟩ * Air.Fp.ofNat 64)
    (a7lo5Fp + (x ⟨7, by decide⟩ + x ⟨0, by decide⟩ - x ⟨7, by decide⟩ * x ⟨0, by decide⟩ * Air.Fp.ofNat 2) * Air.Fp.ofNat 32 +
     (x ⟨8, by decide⟩ + x ⟨1, by decide⟩ - x ⟨8, by decide⟩ * x ⟨1, by decide⟩ * Air.Fp.ofNat 2) * Air.Fp.ofNat 64)
  let tBaseFp := rc.isT6 * d6BaseFp + rc.isT7 * d7BaseFp
  let delFp (bit : Nat) : Air.Fp :=
    if h : bit < 5 then
      let powK := Air.Fp.ofNat (2 ^ bit)
      let d6k := (b2Fp + b3Fp * (1 - x ⟨bit + 1, by omega⟩ * Air.Fp.ofNat 2)) * powK
      let d7k := (b2Fp + b3Fp * (1 - x ⟨bit + 2, by omega⟩ * Air.Fp.ofNat 2)) * powK
      rc.isT6 * d6k + rc.isT7 * d7k
    else 0
  have hBaseEq :
      EF3.add (EF3.mul (EF3.mul (EF3.mul (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
        (CashVM.WhirM2Blake3V2Spec.ef3OneMinus ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero)))
        ((((List.finRange 11).map x).map liftFp).getD 8 EF3.zero))
        ((((List.finRange 11).map x).map liftFp).getD 7 EF3.zero))
        (EF3.add (EF3.add (EF3.add (EF3.add (liftFp gamma) ⟨1, 0, 0⟩)
          (EF3.mul (liftFp beta) (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add ((((List.finRange 11).map x).map liftFp).getD 1 EF3.zero)
            (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 2 EF3.zero) 2))
            (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 3 EF3.zero) 4))
            (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 4 EF3.zero) 8))
            (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 5 EF3.zero) 16))
            (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 6 EF3.zero) 32))))
          (EF3.mul (EF3.sq (liftFp beta)) (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 0 EF3.zero) 32)))
          (EF3.mul (EF3.mul (EF3.sq (liftFp beta)) (liftFp beta))
            (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add ((((List.finRange 11).map x).map liftFp).getD 1 EF3.zero)
              (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 2 EF3.zero) 2))
              (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 3 EF3.zero) 4))
              (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 4 EF3.zero) 8))
              (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 5 EF3.zero) 16))
              (EF3.scale (m2v2XorB ((((List.finRange 11).map x).map liftFp).getD 6 EF3.zero)
                ((((List.finRange 11).map x).map liftFp).getD 0 EF3.zero)) 32)))))
        (EF3.mul (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
          ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero))
        (EF3.add (EF3.add (EF3.add (EF3.add (liftFp gamma) ⟨2, 0, 0⟩)
          (EF3.mul (liftFp beta) (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add ((((List.finRange 11).map x).map liftFp).getD 2 EF3.zero)
            (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 3 EF3.zero) 2))
            (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 4 EF3.zero) 4))
            (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 5 EF3.zero) 8))
            (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 6 EF3.zero) 16))
            (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 7 EF3.zero) 32))
            (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 8 EF3.zero) 64))))
          (EF3.mul (EF3.sq (liftFp beta)) (EF3.add (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 0 EF3.zero) 32)
            (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 1 EF3.zero) 64))))
          (EF3.mul (EF3.mul (EF3.sq (liftFp beta)) (liftFp beta))
            (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add ((((List.finRange 11).map x).map liftFp).getD 2 EF3.zero)
              (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 3 EF3.zero) 2))
              (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 4 EF3.zero) 4))
              (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 5 EF3.zero) 8))
              (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 6 EF3.zero) 16))
              (EF3.scale (m2v2XorB ((((List.finRange 11).map x).map liftFp).getD 7 EF3.zero)
                ((((List.finRange 11).map x).map liftFp).getD 0 EF3.zero)) 32))
              (EF3.scale (m2v2XorB ((((List.finRange 11).map x).map liftFp).getD 8 EF3.zero)
                ((((List.finRange 11).map x).map liftFp).getD 1 EF3.zero)) 64))))) =
      liftFp tBaseFp := by
    simp only [liftFp_finRange_getD x 0 (by decide), liftFp_finRange_getD x 1 (by decide),
      liftFp_finRange_getD x 2 (by decide), liftFp_finRange_getD x 3 (by decide),
      liftFp_finRange_getD x 4 (by decide), liftFp_finRange_getD x 5 (by decide),
      liftFp_finRange_getD x 6 (by decide), liftFp_finRange_getD x 7 (by decide),
      liftFp_finRange_getD x 8 (by decide), liftFp_finRange_getD x 9 (by decide),
      liftFp_finRange_getD x 10 (by decide),
      ← liftFp_nat1, ← liftFp_nat2,
      ← liftFp_m2v2XorB, ← liftFp_m2v2OneMinus, ← liftFp_sq,
      ← liftFp_sc_2, ← liftFp_sc_4, ← liftFp_sc_8, ← liftFp_sc_16, ← liftFp_sc_32, ← liftFp_sc_64,
      ← liftFp_mul, ← liftFp_add]
    rfl
  have hDelEq : ∀ bit : Nat, bit < 5 →
      EF3.add
        (EF3.mul (EF3.mul (EF3.mul (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
          (CashVM.WhirM2Blake3V2Spec.ef3OneMinus ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero)))
          ((((List.finRange 11).map x).map liftFp).getD 8 EF3.zero))
          ((((List.finRange 11).map x).map liftFp).getD 7 EF3.zero))
          (EF3.scale (EF3.add (EF3.sq (liftFp beta))
            (EF3.mul (EF3.mul (EF3.sq (liftFp beta)) (liftFp beta))
              (EF3.sub EF3.one (EF3.scale ((((List.finRange 11).map x).map liftFp).getD (bit + 1) EF3.zero) 2)))) (Int.ofNat (2 ^ bit))))
        (EF3.mul (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
          ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero))
          (EF3.scale (EF3.add (EF3.sq (liftFp beta))
            (EF3.mul (EF3.mul (EF3.sq (liftFp beta)) (liftFp beta))
              (EF3.sub EF3.one (EF3.scale ((((List.finRange 11).map x).map liftFp).getD (bit + 2) EF3.zero) 2)))) (Int.ofNat (2 ^ bit)))) =
      liftFp (delFp bit) := by
    intro bit hbit
    dsimp only [delFp]; rw [dif_pos hbit]
    simp only [liftFp_finRange_getD x (bit + 1) (by omega), liftFp_finRange_getD x (bit + 2) (by omega),
      liftFp_finRange_getD x 7 (by decide), liftFp_finRange_getD x 8 (by decide),
      liftFp_finRange_getD x 9 (by decide), liftFp_finRange_getD x 10 (by decide),
      ← liftFp_one, ← liftFp_m2v2OneMinus, ← liftFp_sq, ← liftFp_sc_2, ← liftFp_scale_ef3,
      ← liftFp_sub, ← liftFp_mul, ← liftFp_add]
    rfl
  rw [hBaseEq]
  have hFoldCongr : ∀ (l : List Nat), (∀ b ∈ l, b < 5) → ∀ init : List EF3,
      l.foldl (fun tbl bit =>
        let pk2 : Int := Int.ofNat (2 ^ bit)
        let d6k := EF3.scale (EF3.add (EF3.sq (liftFp beta)) (EF3.mul (EF3.mul (EF3.sq (liftFp beta)) (liftFp beta))
          (EF3.sub EF3.one (EF3.scale ((((List.finRange 11).map x).map liftFp).getD (bit + 1) EF3.zero) 2)))) pk2
        let d7k := EF3.scale (EF3.add (EF3.sq (liftFp beta)) (EF3.mul (EF3.mul (EF3.sq (liftFp beta)) (liftFp beta))
          (EF3.sub EF3.one (EF3.scale ((((List.finRange 11).map x).map liftFp).getD (bit + 2) EF3.zero) 2)))) pk2
        let del := EF3.add (EF3.mul (EF3.mul (EF3.mul (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
          (CashVM.WhirM2Blake3V2Spec.ef3OneMinus ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero)))
          ((((List.finRange 11).map x).map liftFp).getD 8 EF3.zero))
          ((((List.finRange 11).map x).map liftFp).getD 7 EF3.zero)) d6k)
          (EF3.mul (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
            ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero)) d7k)
        tbl ++ tbl.map (fun t => EF3.add t del)) init =
      l.foldl (fun tbl bit => tbl ++ tbl.map (fun t => EF3.add t (liftFp (delFp bit)))) init := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons b bs ihL =>
      intro hl init; simp only [List.foldl_cons]
      rw [hDelEq b (hl b (List.mem_cons_self ..))]
      exact ihL (fun b' hb' => hl b' (List.mem_cons_of_mem _ hb')) _
  rw [hFoldCongr (List.range 5) (fun b hb => List.mem_range.mp hb) [liftFp tBaseFp]]
  have hMapEq : [liftFp tBaseFp] = ([tBaseFp]).map liftFp := rfl
  rw [hMapEq, ← hDblLift (List.range 5) delFp [tBaseFp], ← liftFp_list_getD,
      (dblList_spec 5 delFp tBaseFp).2 s.val s.isLt]
  congr 1

/-- **Exact 29-Constraint Equivalence (`m2v2EvalAirAndLeafV2Spec.1` ↔ `Air.PrivateSpendM2V2.m2V2AirConstraints`):**
    For ANY row `x : Fin 11 → Air.Fp`, column vector `col : Fin 64 → Air.Fp`, 32-byte `nfBytes`,
    and ANY canonical cubic-extension challenge `alphaAir : EF3`, the `airV` output of
    `m2v2EvalAirAndLeafV2Spec` equals the exact `EF3` reverse Horner fold of
    `(Air.PrivateSpendM2V2.m2V2AirConstraints (evalRowCoordsV2 x) col ROOT_T0 (decodeU32Vec8 nfBytes)).reverse.map liftFp`! -/
theorem liftFp_m2v2AirConstraints_eq (x : Fin 11 → Air.Fp) (col : Fin 64 → Air.Fp)
    (nfBytes : ByteArray) (alphaAir gamma beta : EF3) (rGroup : List EF3) (lam : EF3) :
    let xL := ((List.finRange 11).map x).map liftFp
    let colL := ((List.finRange 64).map col).map liftFp
    let nfWords := (List.range 8).map (fun i => m2v2ReadU32LE nfBytes (4 * i))
    (m2v2EvalAirAndLeafV2Spec xL colL M2V2_ROOT_T0_WORDS nfWords alphaAir gamma beta rGroup lam).1 =
    CashVM.MiniVmV2Spec.ef3Horner alphaAir
      ((Air.PrivateSpendM2V2.m2V2AirConstraints (evalRowCoordsV2 x) col Air.Blake3.ROOT_T0
        (decodeU32Vec8 nfBytes)).reverse.map liftFp) := by
  dsimp only
  unfold m2v2EvalAirAndLeafV2Spec Air.PrivateSpendM2V2.m2V2AirConstraints evalRowCoordsV2 CashVM.MiniVmV2Spec.ef3Horner
  dsimp only
  have hNfMatch : ∀ (step off : Nat) (i : Fin 4), step = 2 → (hoff : off ≤ 1) →
      ((List.range 8).map (fun j => m2v2ReadU32LE nfBytes (4 * j))).getD (step * i.val + off) 0 =
      decodeU32Vec8 nfBytes ⟨2 * i.val + off, by omega⟩ := by
    intro step off i hs ho; subst hs
    have hlt : 2 * i.val + off < 8 := by omega
    rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp; exact hlt), Option.getD_some,
        List.getElem_map, List.getElem_range]
    rfl
  have hIvA := liftFp_linEq2_fold4 (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) M2V2_BLAKE3_IV
    (fun i => Air.Blake3.BLAKE3_IV ⟨i.val, by omega⟩) 1 0
    (fun i => by rw [Nat.one_mul, Nat.add_zero]; exact m2v2_blake3_iv_eq ⟨i.val, by omega⟩)
  have hIvB := liftFp_linEq2_fold4 (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) M2V2_BLAKE3_IV
    (fun i => Air.Blake3.BLAKE3_IV ⟨4 + i.val, by omega⟩) 1 4
    (fun i => by rw [Nat.one_mul, Nat.add_comm]; exact m2v2_blake3_iv_eq ⟨4 + i.val, by omega⟩)
  have hNfE := liftFp_linEq2_fold4 (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)
    ((List.range 8).map (fun j => m2v2ReadU32LE nfBytes (4 * j)))
    (fun i => decodeU32Vec8 nfBytes ⟨2 * i.val, by omega⟩) 2 0
    (fun i => hNfMatch 2 0 i rfl (by decide))
  have hNfO := liftFp_linEq2_fold4 (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)
    ((List.range 8).map (fun j => m2v2ReadU32LE nfBytes (4 * j)))
    (fun i => decodeU32Vec8 nfBytes ⟨2 * i.val + 1, by omega⟩) 2 1
    (fun i => hNfMatch 2 1 i rfl (by decide))
  have hRtE := liftFp_linEq2_fold4 (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) M2V2_ROOT_T0_WORDS
    (fun i => Air.Blake3.ROOT_T0 ⟨2 * i.val, by omega⟩) 2 0
    (fun i => by rw [Nat.add_zero]; exact m2v2_root_t0_eq ⟨2 * i.val, by omega⟩)
  have hRtO := liftFp_linEq2_fold4 (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) M2V2_ROOT_T0_WORDS
    (fun i => Air.Blake3.ROOT_T0 ⟨2 * i.val + 1, by omega⟩) 2 1
    (fun i => m2v2_root_t0_eq ⟨2 * i.val + 1, by omega⟩)
  congr 1
  simp only [List.reverse_cons, List.reverse_nil, List.append_assoc, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil]
  simp only [
    liftFp_finRange_getD x 0 (by decide), liftFp_finRange_getD x 1 (by decide),
    liftFp_finRange_getD x 2 (by decide), liftFp_finRange_getD x 3 (by decide),
    liftFp_finRange_getD x 4 (by decide), liftFp_finRange_getD x 5 (by decide),
    liftFp_finRange_getD x 6 (by decide), liftFp_finRange_getD x 7 (by decide),
    liftFp_finRange_getD x 8 (by decide), liftFp_finRange_getD x 9 (by decide),
    liftFp_finRange_getD x 10 (by decide),
    liftFp_finRange_getD col 10 (by decide), liftFp_finRange_getD col 11 (by decide),
    liftFp_finRange_getD col 12 (by decide), liftFp_finRange_getD col 13 (by decide),
    liftFp_finRange_getD col 14 (by decide), liftFp_finRange_getD col 25 (by decide),
    liftFp_finRange_getD col 26 (by decide), liftFp_finRange_getD col 27 (by decide),
    liftFp_finRange_getD col 28 (by decide), liftFp_finRange_getD col 29 (by decide),
    liftFp_finRange_getD col 30 (by decide), liftFp_finRange_getD col 31 (by decide),
    liftFp_finRange_getD col 40 (by decide), liftFp_finRange_getD col 41 (by decide),
    liftFp_finRange_getD col 42 (by decide), liftFp_finRange_getD col 43 (by decide),
    liftFp_finRange_getD col 44 (by decide), liftFp_finRange_getD col 52 (by decide),
    liftFp_finRange_getD col 55 (by decide), liftFp_finRange_getD col 56 (by decide),
    liftFp_finRange_getD col 57 (by decide), liftFp_finRange_getD col 58 (by decide),
    liftFp_finRange_getD col 59 (by decide), liftFp_finRange_getD col 60 (by decide),
    liftFp_finRange_getD col 61 (by decide), liftFp_finRange_getD col 62 (by decide),
    liftFp_finRange_getD col 63 (by decide),
    liftFp_m2v2ReconA col 0 (by decide), liftFp_m2v2ReconA col 5 (by decide),
    liftFp_m2v2ReconA col 10 (by decide), liftFp_m2v2ReconA col 15 (by decide),
    liftFp_m2v2ReconA col 20 (by decide), liftFp_m2v2ReconA col 25 (by decide),
    liftFp_m2v2ReconB col 30 (by decide), liftFp_m2v2ReconB col 35 (by decide),
    liftFp_m2v2ReconB col 45 (by decide),
    liftFp_m2v2EvalEq2_getD (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) ⟨0, by decide⟩,
    liftFp_m2v2EvalEq2_getD (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) ⟨2, by decide⟩,
    liftFp_m2v2EvalEq2_getD (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) ⟨3, by decide⟩,
    liftFp_m2v2Eq3Tab_getD (x ⟨3, by decide⟩) (x ⟨4, by decide⟩) (x ⟨5, by decide⟩) ⟨0, by decide⟩,
    liftFp_m2v2Eq3Tab_getD (x ⟨3, by decide⟩) (x ⟨4, by decide⟩) (x ⟨5, by decide⟩) ⟨7, by decide⟩,
    hIvA, hIvB, hNfE, hNfO, hRtE, hRtO]
  simp only [
    ← liftFp_one, ← liftFp_nat2,
    ← liftFp_m2v2OneMinus, ← liftFp_inv2_32,
    ← liftFp_sc_2, ← liftFp_sc_4, ← liftFp_sc_8, ← liftFp_sc_0x0B, ← liftFp_sc_16,
    ← liftFp_sc_32, ← liftFp_sc_64, ← liftFp_sc_128, ← liftFp_sc_1024, ← liftFp_sc_4096,
    ← liftFp_sc_16384, ← liftFp_sc_65536, ← liftFp_sc_262144, ← liftFp_sc_1048576,
    ← liftFp_sc_4194304, ← liftFp_sc_16777216, ← liftFp_sc_67108864, ← liftFp_sc_268435456,
    ← liftFp_sc_2147483648,
    ← liftFp_mul, ← liftFp_sub, ← liftFp_add, fp_one_sub_add]
  rfl

private theorem liftFp_combine4Frac (p q : Fin 4 → Air.Fp) :
    let (pg, qg) := combine4FracFp p q
    m2v2Combine4Frac (((List.finRange 4).map p).map liftFp) (((List.finRange 4).map q).map liftFp) =
    (liftFp pg, liftFp qg) := by
  unfold m2v2Combine4Frac m2v2AddFrac combine4FracFp addFracFp
  dsimp only
  simp only [liftFp_finRange_getD p 0 (by decide), liftFp_finRange_getD p 1 (by decide),
    liftFp_finRange_getD p 2 (by decide), liftFp_finRange_getD p 3 (by decide),
    liftFp_finRange_getD q 0 (by decide), liftFp_finRange_getD q 1 (by decide),
    liftFp_finRange_getD q 2 (by decide), liftFp_finRange_getD q 3 (by decide),
    ← liftFp_mul, ← liftFp_add]

set_option maxHeartbeats 1600000 in
/-- **Exact 32-Slot LogUp Leaf Equivalence (`m2v2EvalAirAndLeafV2Spec.2` ↔ `Air.PrivateSpendM2V2.m2V2Slot`):**
    On EVERY row `row : Fin 2048` (both active rows `c < 22` and `T_XOR6`/`T_XOR7` table rows `c ≥ 22`),
    the `leafV` output of `m2v2EvalAirAndLeafV2Spec` equals `liftFp (m2V2LogUpLeafFp tr row gamma beta rGroup lam)`! -/
theorem liftFp_m2v2LeafV_eq (tr : Fin 2048 → Fin 64 → Air.Fp) (row : Fin 2048)
    (nfBytes : ByteArray) (alphaAir : EF3) (gamma beta : Air.Fp) (rGroup : Fin 3 → Air.Fp) (lam : Air.Fp) :
    let xL := ((List.finRange 11).map (rowBits row)).map liftFp
    let colL := ((List.finRange 64).map (tr row)).map liftFp
    let rGrL := ((List.finRange 3).map rGroup).map liftFp
    let nfWords := (List.range 8).map (fun i => m2v2ReadU32LE nfBytes (4 * i))
    (m2v2EvalAirAndLeafV2Spec xL colL M2V2_ROOT_T0_WORDS nfWords alphaAir (liftFp gamma) (liftFp beta) rGrL (liftFp lam)).2 =
    liftFp (m2V2LogUpLeafFp tr row gamma beta rGroup lam) := by
  let x := rowBits row
  let col := tr row
  let rc := evalRowCoordsV2 x
  have hrowEta : mkRow (rowComp row) (rowLocal row) = row := mkRow_eta row
  have hrcComp := evalRowCoordsV2_comp (rowComp row) (rowLocal row)
  rw [hrowEta] at hrcComp
  dsimp only at hrcComp
  obtain ⟨hT6, hT7, hAct, _, _, _, _, _, _⟩ := hrcComp
  have hTblSel : rc.isT7 + rc.isT6 = if (rowComp row).val < 22 then 0 else 1 := by
    change (evalRowCoordsV2 (rowBits row)).isT7 + (evalRowCoordsV2 (rowBits row)).isT6 = _
    rw [hT7, hT6]
    by_cases hc : (rowComp row).val < 22
    · have h1 : ¬ (24 ≤ (rowComp row).val) := by omega
      have h2 : ¬ ((rowComp row).val = 22 ∨ (rowComp row).val = 23) := by omega
      simp [hc, h1, h2, ofBool, Air.Fp.add_zero]
    · by_cases h24 : 24 ≤ (rowComp row).val
      · have h2 : ¬ ((rowComp row).val = 22 ∨ (rowComp row).val = 23) := by omega
        simp [hc, h24, h2, ofBool, Air.Fp.add_zero]
      · have h2 : (rowComp row).val = 22 ∨ (rowComp row).val = 23 := by omega
        simp [hc, h24, h2, ofBool, Air.Fp.zero_add]
  have hIsAct : rc.isAct = if (rowComp row).val < 22 then 1 else 0 := by
    change (evalRowCoordsV2 (rowBits row)).isAct = _
    rw [hAct]
    by_cases hc : (rowComp row).val < 22
    · simp [hc, ofBool]
    · simp [hc, ofBool]
  -- Abstract out `ndList` equality once as a list equality!
  have hEqG :
      ((m2v2EvalEq2 (liftFp (x ⟨0, by decide⟩)) (liftFp (x ⟨1, by decide⟩))).map
        (fun v => EF3.mul v (CashVM.WhirM2Blake3V2Spec.ef3OneMinus (liftFp (x ⟨2, by decide⟩))))) ++
      ((m2v2EvalEq2 (liftFp (x ⟨0, by decide⟩)) (liftFp (x ⟨1, by decide⟩))).map
        (fun v => EF3.mul v (liftFp (x ⟨2, by decide⟩)))) =
      m2v2Eq3Tab (liftFp (x ⟨0, by decide⟩)) (liftFp (x ⟨1, by decide⟩)) (liftFp (x ⟨2, by decide⟩)) := rfl
  have him := liftFp_imx_imy (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩)
                             (x ⟨3, by decide⟩) (x ⟨4, by decide⟩) (x ⟨5, by decide⟩)
  -- Prove the 32-element `ndList` equals `(List.finRange 32).map (fun s => (liftFp (m2V2ActiveSlot rc col s).1, liftFp (evalTupleFP ...)))`
  have hNdListEq :
      let xL := ((List.finRange 11).map x).map liftFp
      let colL := ((List.finRange 64).map col).map liftFp
      let gx i := xL.getD i EF3.zero
      let gc i := colL.getD i EF3.zero
      let o2 := CashVM.WhirM2Blake3V2Spec.ef3OneMinus (gx 2)
      let o6 := CashVM.WhirM2Blake3V2Spec.ef3OneMinus (gx 6)
      let o7 := CashVM.WhirM2Blake3V2Spec.ef3OneMinus (gx 7)
      let o8 := CashVM.WhirM2Blake3V2Spec.ef3OneMinus (gx 8)
      let o9 := CashVM.WhirM2Blake3V2Spec.ef3OneMinus (gx 9)
      let o10 := CashVM.WhirM2Blake3V2Spec.ef3OneMinus (gx 10)
      let eq2 := m2v2EvalEq2 (gx 0) (gx 1)
      let geq2 i := eq2.getD i EF3.zero
      let eqG := (eq2.map (fun v => EF3.mul v o2)) ++ (eq2.map (fun v => EF3.mul v (gx 2)))
      let eqR := m2v2Eq3Tab (gx 3) (gx 4) (gx 5)
      let geqR i := eqR.getD i EF3.zero
      let isT7 := EF3.mul (gx 10) (gx 9)
      let isT6 := EF3.mul (EF3.mul (EF3.mul (gx 10) o9) (gx 8)) (gx 7)
      let tblSel := EF3.add isT7 isT6
      let ac := CashVM.WhirM2Blake3V2Spec.ef3OneMinus tblSel
      let o9_o10 := EF3.mul o9 o10
      let o7_10 := EF3.mul (EF3.mul o7 o8) o9_o10
      let isC0 := EF3.mul o6 o7_10
      let isC1 := EF3.mul (gx 6) o7_10
      let isC21 := EF3.mul (EF3.mul (EF3.mul (EF3.mul (gx 6) o7) (gx 8)) o9) (gx 10)
      let isC4_7 := EF3.mul o9_o10 (gx 8)
      let isFinMuxC := EF3.sub (EF3.sub ac isC1) isC21
      let r7 := geqR 7
      let isG := CashVM.WhirM2Blake3V2Spec.ef3OneMinus r7
      let isIv := EF3.mul (geqR 0) o2
      let isStRd := EF3.sub isG isIv
      let isFin := EF3.mul r7 o2
      let isFin0 := EF3.mul isFin (geq2 0)
      let is60_63 := EF3.mul r7 (gx 2)
      let dIn := m2v2ReconA colL 0
      let bIn := m2v2ReconA colL 15
      let a2 := m2v2ReconB colL 35
      let c2 := m2v2ReconB colL 45
      let aIn := gc 55; let cIn := gc 56; let mx := gc 57; let my := gc 58
      let rb0 := gc 59; let rb1 := gc 60; let rb2 := gc 61; let b8 := gc 62; let z2hi6 := gc 63
      let hi3 := EF3.add (EF3.add rb0 (EF3.scale rb1 2)) (EF3.scale rb2 4)
      let lo4 := EF3.sub (gc 12) (EF3.scale hi3 16)
      let r8  := EF3.add (EF3.add (EF3.add (EF3.add (EF3.add z2hi6 (EF3.scale (gc 42) 64))
                   (EF3.scale (gc 43) 4096)) (EF3.scale (gc 44) 262144))
                   (EF3.scale (gc 40) 16777216)) (EF3.scale b8 2147483648)
      let r7z3 := EF3.add (EF3.add (EF3.add (EF3.add (gc 51) (EF3.scale (gc 52) 128))
                    (EF3.scale (gc 53) 8192)) (EF3.scale (gc 54) 524288)) (EF3.scale (gc 50) 33554432)
      let acG := EF3.mul ac isG
      let b2 := EF3.sq (liftFp beta); let b3 := EF3.mul b2 (liftFp beta); let b4 := EF3.mul b3 (liftFp beta)
      let enc4 (t0 t1 t2 t3 : EF3) : EF3 :=
        EF3.add (EF3.add (EF3.add (EF3.add (liftFp gamma) t0) (EF3.mul (liftFp beta) t1)) (EF3.mul b2 t2)) (EF3.mul b3 t3)
      let enc5 (t0 : Int) (t1 t2 t3 t4 : EF3) : EF3 :=
        EF3.add (enc4 ⟨t0, 0, 0⟩ t1 t2 t3) (EF3.mul b4 t4)
      let cVal := EF3.add (EF3.add (EF3.add (EF3.add (gx 6) (EF3.scale (gx 7) 2))
                    (EF3.scale (gx 8) 4)) (EF3.scale (gx 9) 8)) (EF3.scale (gx 10) 16)
      let i2_2 := EF3.add (EF3.scale (gx 0) 2) (EF3.scale (gx 1) 4)
      let epIn := EF3.add (EF3.add (EF3.add (gx 2) (EF3.scale (gx 3) 2))
                    (EF3.scale (gx 4) 4)) (EF3.scale (gx 5) 8)
      let epOut := EF3.add epIn EF3.one
      let gIdx (k : Nat) : EF3 :=
        (List.range 8).foldl (fun acc g =>
          EF3.add acc (EF3.scale (eqG.getD g EF3.zero) (Int.ofNat ((M2V2_G_INDICES.getD g []).getD k 0)))) EF3.zero
      let ia := gIdx 0; let ib := gIdx 1; let ic := gIdx 2; let id := gIdx 3
      let imx := (List.range 7).foldl (fun acc r =>
        let sx := (List.range 8).foldl (fun s g =>
          EF3.add s (EF3.scale (eqG.getD g EF3.zero) (Int.ofNat ((M2V2_MSG_SCHED.getD r []).getD g (0, 0)).1))) EF3.zero
        EF3.add acc (EF3.mul (geqR r) sx)) EF3.zero
      let imy := (List.range 7).foldl (fun acc r =>
        let sy := (List.range 8).foldl (fun s g =>
          EF3.add s (EF3.scale (eqG.getD g EF3.zero) (Int.ofNat ((M2V2_MSG_SCHED.getD r []).getD g (0, 0)).2))) EF3.zero
        EF3.add acc (EF3.mul (geqR r) sy)) EF3.zero
      let isXor01 := EF3.mul ac (EF3.add isG isFin)
      let isStRdA := EF3.mul ac (EF3.add isStRd isFin)
      let isGkrBl := EF3.mul isC4_7 is60_63
      let msgWrMux := EF3.add (EF3.mul isFinMuxC isFin) (EF3.mul isC0 is60_63)
      let nMsgGWr := EF3.sub acG (EF3.scale msgWrMux 7)
      let nMsgC0  := EF3.sub acG (EF3.scale (EF3.mul isC0 r7) 7)
      let nSw := ef3Neg acG
      let nSw0 := EF3.add nSw (EF3.mul isFinMuxC (EF3.sub isFin (EF3.scale isFin0 4)))
      let tagXor6 : EF3 := ⟨1, 0, 0⟩
      let tagT7B := EF3.add ⟨2, 0, 0⟩ (EF3.scale is60_63 3)
      let tagT6M := EF3.add ⟨1, 0, 0⟩ (EF3.scale r7 3)
      let tagMsg : EF3 := ⟨4, 0, 0⟩
      let cMsgDel := EF3.mul o2 (EF3.add EF3.one isC0)
      let cMsg := EF3.add cVal (EF3.mul r7 cMsgDel)
      let r7CMsg := EF3.mul r7 (EF3.add cVal cMsgDel)
      let off8O2 := EF3.scale o2 8
      let m7Bl := ef3Neg (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (gc 55) (gc 56))
                    (gc 57)) (gc 58)) (gc 59)) (gc 60)) (gc 61))
      [ (EF3.add isXor01 (EF3.mul isGkrBl (gc 55)), enc4 tagT7B (gc 2) (gc 7) (gc 12)),
        (isXor01, enc4 tagXor6 (gc 0) (gc 5) (gc 10)),
        (isXor01, enc4 tagXor6 (gc 1) (gc 6) (gc 11)),
        (isXor01, enc4 tagXor6 (gc 4) (gc 9) (gc 14)),
        (EF3.add isXor01 (EF3.mul isGkrBl (gc 56)), enc4 tagT7B (gc 3) (gc 8) (gc 13)),
        (isXor01, enc4 tagXor6 (gc 15) (gc 20) (gc 25)),
        (isXor01, enc4 tagXor6 (gc 16) (gc 21) (gc 26)),
        (isXor01, enc4 tagXor6 (gc 19) (gc 24) (gc 29)),
        (EF3.add isXor01 (EF3.mul isGkrBl (gc 57)), enc4 tagT7B (gc 17) (gc 22) (gc 27)),
        (acG, enc4 tagXor6 (gc 25) (gc 48) (gc 53)),
        (acG, enc4 tagXor6 (gc 26) (gc 49) (gc 54)),
        (acG, enc4 tagXor6 lo4 ⟨48, 0, 0⟩ (CashVM.WhirM2Blake3V2Spec.ef3AddBase lo4 48)),
        (EF3.add isXor01 (EF3.mul isGkrBl (gc 58)), enc4 tagT7B (gc 18) (gc 23) (gc 28)),
        (acG, enc4 tagXor6 z2hi6 EF3.zero z2hi6),
        (nMsgGWr, enc4 tagT6M (EF3.add (EF3.mul isG (gc 32)) r7CMsg) (EF3.add (EF3.mul isG (gc 37)) (EF3.mul r7 (EF3.add EF3.one i2_2))) (gc 42)),
        (nMsgGWr, enc4 tagT6M (EF3.add (EF3.mul isG (gc 33)) r7CMsg) (EF3.add (EF3.mul isG (gc 38)) (EF3.mul r7 (EF3.add ⟨9, 0, 0⟩ i2_2))) (gc 43)),
        (EF3.add acG (EF3.mul isGkrBl (gc 59)), enc4 tagT7B (gc 30) (gc 35) (gc 40)),
        (nMsgC0, enc4 tagT6M (EF3.add (EF3.mul isG (gc 34)) r7) (EF3.add (EF3.mul isG (gc 39)) (EF3.mul r7 (EF3.add off8O2 i2_2))) (gc 44)),
        (nMsgC0, enc4 tagT6M (EF3.add (EF3.mul isG (gc 29)) r7) (EF3.add (EF3.mul isG (gc 47)) (EF3.mul r7 (EF3.add (EF3.add off8O2 EF3.one) i2_2))) (gc 52)),
        (nMsgGWr, enc4 tagMsg cMsg (EF3.add imx (EF3.mul r7 i2_2)) mx),
        (EF3.add acG (EF3.mul isGkrBl (gc 60)), enc4 tagT7B (gc 31) (gc 36) (gc 41)),
        (nMsgGWr, enc4 tagMsg cMsg (EF3.add imy (EF3.mul r7 (EF3.add ⟨8, 0, 0⟩ i2_2))) my),
        (isStRdA, enc5 3 cVal epIn (EF3.add (EF3.mul isG ia) (EF3.mul r7 (EF3.add ⟨8, 0, 0⟩ i2_2))) aIn),
        (isStRdA, enc5 3 cVal epIn (EF3.add (EF3.mul isG ib) (EF3.mul r7 (EF3.add EF3.one i2_2))) bIn),
        (EF3.add acG (EF3.mul isGkrBl (gc 61)), enc4 tagT7B (gc 27) (gc 45) (gc 50)),
        (isStRdA, enc5 3 cVal epIn (EF3.add (EF3.mul isG ic) (EF3.mul r7 (EF3.add ⟨9, 0, 0⟩ i2_2))) cIn),
        (isStRdA, enc5 3 cVal epIn (EF3.add (EF3.mul isG id) (EF3.mul r7 i2_2)) dIn),
        (nSw0, enc5 3 cVal epOut (EF3.add (EF3.mul isG ia) (EF3.scale r7 16)) a2),
        (EF3.add acG (EF3.mul isGkrBl m7Bl), enc4 tagT7B (gc 28) (gc 46) (gc 51)),
        (nSw, enc5 3 cVal epOut ib r7z3),
        (nSw, enc5 3 cVal epOut ic c2),
        (nSw, enc5 3 cVal epOut id r8)
      ] =
      (List.finRange 32).map (fun s =>
        (liftFp (m2V2ActiveSlot rc col s).1, liftFp (evalTupleFP gamma beta (m2V2ActiveSlot rc col s).2))) := by
    have hfr32 : List.finRange 32 =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
         ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
         ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩,
         ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩,
         ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩,
         ⟨20, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩,
         ⟨24, by decide⟩, ⟨25, by decide⟩, ⟨26, by decide⟩, ⟨27, by decide⟩,
         ⟨28, by decide⟩, ⟨29, by decide⟩, ⟨30, by decide⟩, ⟨31, by decide⟩] := by decide
    dsimp only
    rw [hfr32]
    simp only [
      List.map_cons, List.map_nil,
      liftFp_finRange_getD x 0 (by decide), liftFp_finRange_getD x 1 (by decide),
      liftFp_finRange_getD x 2 (by decide), liftFp_finRange_getD x 3 (by decide),
      liftFp_finRange_getD x 4 (by decide), liftFp_finRange_getD x 5 (by decide),
      liftFp_finRange_getD x 6 (by decide), liftFp_finRange_getD x 7 (by decide),
      liftFp_finRange_getD x 8 (by decide), liftFp_finRange_getD x 9 (by decide),
      liftFp_finRange_getD x 10 (by decide),
      liftFp_finRange_getD col 0 (by decide), liftFp_finRange_getD col 1 (by decide),
      liftFp_finRange_getD col 2 (by decide), liftFp_finRange_getD col 3 (by decide),
      liftFp_finRange_getD col 4 (by decide), liftFp_finRange_getD col 5 (by decide),
      liftFp_finRange_getD col 6 (by decide), liftFp_finRange_getD col 7 (by decide),
      liftFp_finRange_getD col 8 (by decide), liftFp_finRange_getD col 9 (by decide),
      liftFp_finRange_getD col 10 (by decide), liftFp_finRange_getD col 11 (by decide),
      liftFp_finRange_getD col 12 (by decide), liftFp_finRange_getD col 13 (by decide),
      liftFp_finRange_getD col 14 (by decide), liftFp_finRange_getD col 15 (by decide),
      liftFp_finRange_getD col 16 (by decide), liftFp_finRange_getD col 17 (by decide),
      liftFp_finRange_getD col 18 (by decide), liftFp_finRange_getD col 19 (by decide),
      liftFp_finRange_getD col 20 (by decide), liftFp_finRange_getD col 21 (by decide),
      liftFp_finRange_getD col 22 (by decide), liftFp_finRange_getD col 23 (by decide),
      liftFp_finRange_getD col 24 (by decide), liftFp_finRange_getD col 25 (by decide),
      liftFp_finRange_getD col 26 (by decide), liftFp_finRange_getD col 27 (by decide),
      liftFp_finRange_getD col 28 (by decide), liftFp_finRange_getD col 29 (by decide),
      liftFp_finRange_getD col 30 (by decide), liftFp_finRange_getD col 31 (by decide),
      liftFp_finRange_getD col 32 (by decide), liftFp_finRange_getD col 33 (by decide),
      liftFp_finRange_getD col 34 (by decide), liftFp_finRange_getD col 35 (by decide),
      liftFp_finRange_getD col 36 (by decide), liftFp_finRange_getD col 37 (by decide),
      liftFp_finRange_getD col 38 (by decide), liftFp_finRange_getD col 39 (by decide),
      liftFp_finRange_getD col 40 (by decide), liftFp_finRange_getD col 41 (by decide),
      liftFp_finRange_getD col 42 (by decide), liftFp_finRange_getD col 43 (by decide),
      liftFp_finRange_getD col 44 (by decide), liftFp_finRange_getD col 45 (by decide),
      liftFp_finRange_getD col 46 (by decide), liftFp_finRange_getD col 47 (by decide),
      liftFp_finRange_getD col 48 (by decide), liftFp_finRange_getD col 49 (by decide),
      liftFp_finRange_getD col 50 (by decide), liftFp_finRange_getD col 51 (by decide),
      liftFp_finRange_getD col 52 (by decide), liftFp_finRange_getD col 53 (by decide),
      liftFp_finRange_getD col 54 (by decide), liftFp_finRange_getD col 55 (by decide),
      liftFp_finRange_getD col 56 (by decide), liftFp_finRange_getD col 57 (by decide),
      liftFp_finRange_getD col 58 (by decide), liftFp_finRange_getD col 59 (by decide),
      liftFp_finRange_getD col 60 (by decide), liftFp_finRange_getD col 61 (by decide),
      liftFp_finRange_getD col 62 (by decide), liftFp_finRange_getD col 63 (by decide),
      liftFp_m2v2ReconA col 0 (by decide), liftFp_m2v2ReconA col 15 (by decide),
      liftFp_m2v2ReconB col 35 (by decide), liftFp_m2v2ReconB col 45 (by decide),
      liftFp_m2v2EvalEq2_getD (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) ⟨0, by decide⟩,
      liftFp_m2v2Eq3Tab_getD (x ⟨3, by decide⟩) (x ⟨4, by decide⟩) (x ⟨5, by decide⟩) ⟨0, by decide⟩,
      liftFp_m2v2Eq3Tab_getD (x ⟨3, by decide⟩) (x ⟨4, by decide⟩) (x ⟨5, by decide⟩) ⟨7, by decide⟩,
      hEqG,
      liftFp_gIdx (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩) ⟨0, by decide⟩,
      liftFp_gIdx (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩) ⟨1, by decide⟩,
      liftFp_gIdx (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩) ⟨2, by decide⟩,
      liftFp_gIdx (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩) ⟨3, by decide⟩,
      him.1, him.2]
    simp only [
      ← liftFp_zero, ← liftFp_one,
      ← liftFp_nat1, ← liftFp_nat2, ← liftFp_nat3, ← liftFp_nat4,
      ← liftFp_nat8, ← liftFp_nat9, ← liftFp_nat48,
      ← liftFp_m2v2OneMinus, ← liftFp_addBase_48,
      ← liftFp_sc_2, ← liftFp_sc_3, ← liftFp_sc_4, ← liftFp_sc_7, ← liftFp_sc_8,
      ← liftFp_sc_16, ← liftFp_sc_64, ← liftFp_sc_128, ← liftFp_sc_4096, ← liftFp_sc_8192,
      ← liftFp_sc_262144, ← liftFp_sc_524288, ← liftFp_sc_16777216, ← liftFp_sc_33554432,
      ← liftFp_sc_2147483648,
      ← liftFp_sq, ← liftFp_mul, ← liftFp_sub, ← liftFp_add, ← liftFp_ef3Neg, fp_one_sub_add]
    dsimp only [rc, evalRowCoordsV2, m2V2ActiveSlot, evalTupleFP, enc4T, enc5T,
      TAG_XOR6, TAG_XOR7, TAG_STATE, TAG_MSG]
    simp only [Air.Fp.mul_zero, Air.Fp.add_zero]
  have hNumDen : ∀ s : Fin 32,
      (m2V2ActiveSlot rc col s).1 - (rc.isT7 + rc.isT6) * col ⟨s.val, by omega⟩ = (m2V2Slot tr row s).1 ∧
      rc.isAct * evalTupleFP gamma beta (m2V2ActiveSlot rc col s).2 + evalTableSlot x s gamma beta =
        evalTupleFP gamma beta (m2V2Slot tr row s).2 := by
    intro s
    have hTab := evalTableSlot_bools (rowComp row) (rowLocal row) s gamma beta
    rw [hrowEta] at hTab
    have hSl := m2V2Slot_mkRow tr (rowComp row) (rowLocal row) s
    rw [hrowEta] at hSl
    rw [hTblSel, hIsAct, hTab, hSl]
    by_cases hc : (rowComp row).val < 22
    · simp only [hc, ↓reduceIte, Air.Fp.zero_mul, Air.Fp.one_mul, Air.Fp.sub_zero, Air.Fp.add_zero]
      exact ⟨rfl, rfl⟩
    · have hZeroAct := m2V2ActiveSlot_zero_on_table (rowComp row) (rowLocal row) (by omega) col s
      rw [hrowEta] at hZeroAct
      simp only [hc, ↓reduceIte, Air.Fp.zero_mul, Air.Fp.one_mul, Air.Fp.zero_add]
      refine ⟨?_, trivial⟩
      change (m2V2ActiveSlot (evalRowCoordsV2 (rowBits row)) col s).1 - col ⟨s.val, by omega⟩ = -(col ⟨s.val, by omega⟩)
      rw [hZeroAct, Air.Fp.sub_eq_add_neg, Air.Fp.zero_add]
  have hNdGetD : ∀ s : Fin 32,
      (((List.finRange 32).map (fun s' =>
        (liftFp (m2V2ActiveSlot rc col s').1, liftFp (evalTupleFP gamma beta (m2V2ActiveSlot rc col s').2)))).getD s.val (EF3.zero, EF3.zero)) =
      (liftFp (m2V2ActiveSlot rc col s).1, liftFp (evalTupleFP gamma beta (m2V2ActiveSlot rc col s).2)) := by
    intro s
    rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp), Option.getD_some,
        List.getElem_map, List.getElem_finRange]
    rfl
  -- Assemble the 8-group fold
  dsimp only
  unfold m2v2EvalAirAndLeafV2Spec m2V2LogUpLeafFp
  dsimp only
  rw [hNdListEq]
  have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  have hf8 : List.finRange 8 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩] := by decide
  have hr4 : List.range 4 = [0, 1, 2, 3] := by decide
  have hGroup : ∀ g : Fin 8,
      let xL := ((List.finRange 11).map x).map liftFp
      let colL := ((List.finRange 64).map col).map liftFp
      let tTbl := m2v2ExpandTTbl xL (EF3.sq (liftFp beta)) (EF3.mul (EF3.sq (liftFp beta)) (liftFp beta))
        (EF3.mul (EF3.mul (EF3.mul (xL.getD 10 EF3.zero) (CashVM.WhirM2Blake3V2Spec.ef3OneMinus (xL.getD 9 EF3.zero)))
          (xL.getD 8 EF3.zero)) (xL.getD 7 EF3.zero))
        (EF3.mul (xL.getD 10 EF3.zero) (xL.getD 9 EF3.zero))
        (EF3.add
          (EF3.mul (EF3.mul (EF3.mul (EF3.mul (xL.getD 10 EF3.zero) (CashVM.WhirM2Blake3V2Spec.ef3OneMinus (xL.getD 9 EF3.zero)))
            (xL.getD 8 EF3.zero)) (xL.getD 7 EF3.zero))
            (EF3.add (EF3.add (EF3.add (EF3.add (liftFp gamma) ⟨1, 0, 0⟩)
              (EF3.mul (liftFp beta) (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (xL.getD 1 EF3.zero)
                (EF3.scale (xL.getD 2 EF3.zero) 2)) (EF3.scale (xL.getD 3 EF3.zero) 4))
                (EF3.scale (xL.getD 4 EF3.zero) 8)) (EF3.scale (xL.getD 5 EF3.zero) 16))
                (EF3.scale (xL.getD 6 EF3.zero) 32))))
              (EF3.mul (EF3.sq (liftFp beta)) (EF3.scale (xL.getD 0 EF3.zero) 32)))
              (EF3.mul (EF3.mul (EF3.sq (liftFp beta)) (liftFp beta))
                (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (xL.getD 1 EF3.zero)
                  (EF3.scale (xL.getD 2 EF3.zero) 2)) (EF3.scale (xL.getD 3 EF3.zero) 4))
                  (EF3.scale (xL.getD 4 EF3.zero) 8)) (EF3.scale (xL.getD 5 EF3.zero) 16))
                  (EF3.scale (m2v2XorB (xL.getD 6 EF3.zero) (xL.getD 0 EF3.zero)) 32)))))
          (EF3.mul (EF3.mul (xL.getD 10 EF3.zero) (xL.getD 9 EF3.zero))
            (EF3.add (EF3.add (EF3.add (EF3.add (liftFp gamma) ⟨2, 0, 0⟩)
              (EF3.mul (liftFp beta) (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (xL.getD 2 EF3.zero)
                (EF3.scale (xL.getD 3 EF3.zero) 2)) (EF3.scale (xL.getD 4 EF3.zero) 4))
                (EF3.scale (xL.getD 5 EF3.zero) 8)) (EF3.scale (xL.getD 6 EF3.zero) 16))
                (EF3.scale (xL.getD 7 EF3.zero) 32)) (EF3.scale (xL.getD 8 EF3.zero) 64))))
              (EF3.mul (EF3.sq (liftFp beta)) (EF3.add (EF3.scale (xL.getD 0 EF3.zero) 32)
                (EF3.scale (xL.getD 1 EF3.zero) 64))))
              (EF3.mul (EF3.mul (EF3.sq (liftFp beta)) (liftFp beta))
                (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (xL.getD 2 EF3.zero)
                  (EF3.scale (xL.getD 3 EF3.zero) 2)) (EF3.scale (xL.getD 4 EF3.zero) 4))
                  (EF3.scale (xL.getD 5 EF3.zero) 8)) (EF3.scale (xL.getD 6 EF3.zero) 16))
                  (EF3.scale (m2v2XorB (xL.getD 7 EF3.zero) (xL.getD 0 EF3.zero)) 32))
                  (EF3.scale (m2v2XorB (xL.getD 8 EF3.zero) (xL.getD 1 EF3.zero)) 64))))))
      let ndList := (List.finRange 32).map (fun s' =>
        (liftFp (m2V2ActiveSlot rc col s').1, liftFp (evalTupleFP gamma beta (m2V2ActiveSlot rc col s').2)))
      let tblSel := EF3.add (EF3.mul (xL.getD 10 EF3.zero) (xL.getD 9 EF3.zero))
        (EF3.mul (EF3.mul (EF3.mul (xL.getD 10 EF3.zero) (CashVM.WhirM2Blake3V2Spec.ef3OneMinus (xL.getD 9 EF3.zero)))
          (xL.getD 8 EF3.zero)) (xL.getD 7 EF3.zero))
      let ac := CashVM.WhirM2Blake3V2Spec.ef3OneMinus tblSel
      let ns := (List.range 4).map (fun j =>
        let s := 4 * g.val + j
        EF3.sub (ndList.getD s (EF3.zero, EF3.zero)).1 (EF3.mul tblSel (colL.getD s EF3.zero)))
      let ds := (List.range 4).map (fun j =>
        let s := 4 * g.val + j
        EF3.add (EF3.mul ac (ndList.getD s (EF3.zero, EF3.zero)).2) (tTbl.getD s EF3.zero))
      m2v2Combine4Frac ns ds =
        let pF : Fin 4 → Air.Fp := fun j => (m2V2Slot tr row ⟨4 * g.val + j.val, by omega⟩).1
        let qF : Fin 4 → Air.Fp := fun j => evalTupleFP gamma beta (m2V2Slot tr row ⟨4 * g.val + j.val, by omega⟩).2
        (liftFp (combine4FracFp pF qF).1, liftFp (combine4FracFp pF qF).2) := by
    intro g
    dsimp only
    have hnsItem : ∀ (j : Fin 4),
        EF3.sub (((List.finRange 32).map (fun s' =>
            (liftFp (m2V2ActiveSlot rc col s').1, liftFp (evalTupleFP gamma beta (m2V2ActiveSlot rc col s').2)))).getD
            (4 * g.val + j.val) (EF3.zero, EF3.zero)).1
          (EF3.mul (EF3.add (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
            ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero))
            (EF3.mul (EF3.mul (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
              (CashVM.WhirM2Blake3V2Spec.ef3OneMinus ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero)))
              ((((List.finRange 11).map x).map liftFp).getD 8 EF3.zero))
              ((((List.finRange 11).map x).map liftFp).getD 7 EF3.zero)))
            ((((List.finRange 64).map col).map liftFp).getD (4 * g.val + j.val) EF3.zero)) =
        liftFp (m2V2Slot tr row ⟨4 * g.val + j.val, by omega⟩).1 := by
      intro j
      have h1 := congrArg Prod.fst (hNdGetD ⟨4 * g.val + j.val, by omega⟩)
      have h2 := (hNumDen ⟨4 * g.val + j.val, by omega⟩).1
      rw [h1, liftFp_finRange_getD col (4 * g.val + j.val) (by omega),
          liftFp_finRange_getD x 7 (by decide), liftFp_finRange_getD x 8 (by decide),
          liftFp_finRange_getD x 9 (by decide), liftFp_finRange_getD x 10 (by decide)]
      simp only [← liftFp_m2v2OneMinus, ← liftFp_mul, ← liftFp_add, ← liftFp_sub]
      exact congrArg liftFp h2
    have hdsItem : ∀ (j : Fin 4),
        EF3.add (EF3.mul (CashVM.WhirM2Blake3V2Spec.ef3OneMinus
          (EF3.add (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
            ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero))
            (EF3.mul (EF3.mul (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
              (CashVM.WhirM2Blake3V2Spec.ef3OneMinus ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero)))
              ((((List.finRange 11).map x).map liftFp).getD 8 EF3.zero))
              ((((List.finRange 11).map x).map liftFp).getD 7 EF3.zero))))
          (((List.finRange 32).map (fun s' =>
            (liftFp (m2V2ActiveSlot rc col s').1, liftFp (evalTupleFP gamma beta (m2V2ActiveSlot rc col s').2)))).getD
            (4 * g.val + j.val) (EF3.zero, EF3.zero)).2)
          ((m2v2ExpandTTbl (((List.finRange 11).map x).map liftFp) (EF3.sq (liftFp beta))
            (EF3.mul (EF3.sq (liftFp beta)) (liftFp beta))
            (EF3.mul (EF3.mul (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
              (CashVM.WhirM2Blake3V2Spec.ef3OneMinus ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero)))
              ((((List.finRange 11).map x).map liftFp).getD 8 EF3.zero))
              ((((List.finRange 11).map x).map liftFp).getD 7 EF3.zero))
            (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
              ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero))
            (EF3.add
              (EF3.mul (EF3.mul (EF3.mul (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
                (CashVM.WhirM2Blake3V2Spec.ef3OneMinus ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero)))
                ((((List.finRange 11).map x).map liftFp).getD 8 EF3.zero))
                ((((List.finRange 11).map x).map liftFp).getD 7 EF3.zero))
                (EF3.add (EF3.add (EF3.add (EF3.add (liftFp gamma) ⟨1, 0, 0⟩)
                  (EF3.mul (liftFp beta) (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add ((((List.finRange 11).map x).map liftFp).getD 1 EF3.zero)
                    (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 2 EF3.zero) 2))
                    (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 3 EF3.zero) 4))
                    (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 4 EF3.zero) 8))
                    (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 5 EF3.zero) 16))
                    (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 6 EF3.zero) 32))))
                  (EF3.mul (EF3.sq (liftFp beta)) (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 0 EF3.zero) 32)))
                  (EF3.mul (EF3.mul (EF3.sq (liftFp beta)) (liftFp beta))
                    (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add ((((List.finRange 11).map x).map liftFp).getD 1 EF3.zero)
                      (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 2 EF3.zero) 2))
                      (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 3 EF3.zero) 4))
                      (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 4 EF3.zero) 8))
                      (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 5 EF3.zero) 16))
                      (EF3.scale (m2v2XorB ((((List.finRange 11).map x).map liftFp).getD 6 EF3.zero)
                        ((((List.finRange 11).map x).map liftFp).getD 0 EF3.zero)) 32)))))
              (EF3.mul (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
                ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero))
                (EF3.add (EF3.add (EF3.add (EF3.add (liftFp gamma) ⟨2, 0, 0⟩)
                  (EF3.mul (liftFp beta) (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add ((((List.finRange 11).map x).map liftFp).getD 2 EF3.zero)
                    (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 3 EF3.zero) 2))
                    (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 4 EF3.zero) 4))
                    (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 5 EF3.zero) 8))
                    (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 6 EF3.zero) 16))
                    (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 7 EF3.zero) 32))
                    (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 8 EF3.zero) 64))))
                  (EF3.mul (EF3.sq (liftFp beta)) (EF3.add (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 0 EF3.zero) 32)
                    (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 1 EF3.zero) 64))))
                  (EF3.mul (EF3.mul (EF3.sq (liftFp beta)) (liftFp beta))
                    (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add ((((List.finRange 11).map x).map liftFp).getD 2 EF3.zero)
                      (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 3 EF3.zero) 2))
                      (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 4 EF3.zero) 4))
                      (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 5 EF3.zero) 8))
                      (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 6 EF3.zero) 16))
                      (EF3.scale (m2v2XorB ((((List.finRange 11).map x).map liftFp).getD 7 EF3.zero)
                        ((((List.finRange 11).map x).map liftFp).getD 0 EF3.zero)) 32))
                      (EF3.scale (m2v2XorB ((((List.finRange 11).map x).map liftFp).getD 8 EF3.zero)
                        ((((List.finRange 11).map x).map liftFp).getD 1 EF3.zero)) 64))))))).getD
            (4 * g.val + j.val) EF3.zero) =
        liftFp (evalTupleFP gamma beta (m2V2Slot tr row ⟨4 * g.val + j.val, by omega⟩).2) := by
      intro j
      have h1 := congrArg Prod.snd (hNdGetD ⟨4 * g.val + j.val, by omega⟩)
      have h2 := liftFp_m2v2ExpandTTbl_eq x gamma beta ⟨4 * g.val + j.val, by omega⟩
      have h3 := (hNumDen ⟨4 * g.val + j.val, by omega⟩).2
      dsimp only at h2
      rw [h1, h2, liftFp_finRange_getD x 7 (by decide), liftFp_finRange_getD x 8 (by decide),
          liftFp_finRange_getD x 9 (by decide), liftFp_finRange_getD x 10 (by decide)]
      simp only [← liftFp_m2v2OneMinus, ← liftFp_mul, ← liftFp_add, fp_one_sub_add]
      exact congrArg liftFp h3
    have hf4 : List.finRange 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by decide
    have hns :
        (List.range 4).map (fun j =>
          EF3.sub (((List.finRange 32).map (fun s' =>
              (liftFp (m2V2ActiveSlot rc col s').1, liftFp (evalTupleFP gamma beta (m2V2ActiveSlot rc col s').2)))).getD
              (4 * g.val + j) (EF3.zero, EF3.zero)).1
            (EF3.mul (EF3.add (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
              ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero))
              (EF3.mul (EF3.mul (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
                (CashVM.WhirM2Blake3V2Spec.ef3OneMinus ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero)))
                ((((List.finRange 11).map x).map liftFp).getD 8 EF3.zero))
                ((((List.finRange 11).map x).map liftFp).getD 7 EF3.zero)))
              ((((List.finRange 64).map col).map liftFp).getD (4 * g.val + j) EF3.zero))) =
        ((List.finRange 4).map (fun j : Fin 4 => (m2V2Slot tr row ⟨4 * g.val + j.val, by omega⟩).1)).map liftFp := by
      rw [hr4, hf4]; simp only [List.map_cons, List.map_nil]
      rw [hnsItem ⟨0, by decide⟩, hnsItem ⟨1, by decide⟩, hnsItem ⟨2, by decide⟩, hnsItem ⟨3, by decide⟩]
    have hds :
        (List.range 4).map (fun j =>
          EF3.add (EF3.mul (CashVM.WhirM2Blake3V2Spec.ef3OneMinus
            (EF3.add (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
              ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero))
              (EF3.mul (EF3.mul (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
                (CashVM.WhirM2Blake3V2Spec.ef3OneMinus ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero)))
                ((((List.finRange 11).map x).map liftFp).getD 8 EF3.zero))
                ((((List.finRange 11).map x).map liftFp).getD 7 EF3.zero))))
            (((List.finRange 32).map (fun s' =>
              (liftFp (m2V2ActiveSlot rc col s').1, liftFp (evalTupleFP gamma beta (m2V2ActiveSlot rc col s').2)))).getD
              (4 * g.val + j) (EF3.zero, EF3.zero)).2)
            ((m2v2ExpandTTbl (((List.finRange 11).map x).map liftFp) (EF3.sq (liftFp beta))
              (EF3.mul (EF3.sq (liftFp beta)) (liftFp beta))
              (EF3.mul (EF3.mul (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
                (CashVM.WhirM2Blake3V2Spec.ef3OneMinus ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero)))
                ((((List.finRange 11).map x).map liftFp).getD 8 EF3.zero))
                ((((List.finRange 11).map x).map liftFp).getD 7 EF3.zero))
              (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
                ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero))
              (EF3.add
                (EF3.mul (EF3.mul (EF3.mul (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
                  (CashVM.WhirM2Blake3V2Spec.ef3OneMinus ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero)))
                  ((((List.finRange 11).map x).map liftFp).getD 8 EF3.zero))
                  ((((List.finRange 11).map x).map liftFp).getD 7 EF3.zero))
                  (EF3.add (EF3.add (EF3.add (EF3.add (liftFp gamma) ⟨1, 0, 0⟩)
                    (EF3.mul (liftFp beta) (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add ((((List.finRange 11).map x).map liftFp).getD 1 EF3.zero)
                      (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 2 EF3.zero) 2))
                      (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 3 EF3.zero) 4))
                      (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 4 EF3.zero) 8))
                      (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 5 EF3.zero) 16))
                      (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 6 EF3.zero) 32))))
                    (EF3.mul (EF3.sq (liftFp beta)) (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 0 EF3.zero) 32)))
                    (EF3.mul (EF3.mul (EF3.sq (liftFp beta)) (liftFp beta))
                      (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add ((((List.finRange 11).map x).map liftFp).getD 1 EF3.zero)
                        (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 2 EF3.zero) 2))
                        (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 3 EF3.zero) 4))
                        (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 4 EF3.zero) 8))
                        (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 5 EF3.zero) 16))
                        (EF3.scale (m2v2XorB ((((List.finRange 11).map x).map liftFp).getD 6 EF3.zero)
                          ((((List.finRange 11).map x).map liftFp).getD 0 EF3.zero)) 32)))))
                (EF3.mul (EF3.mul ((((List.finRange 11).map x).map liftFp).getD 10 EF3.zero)
                  ((((List.finRange 11).map x).map liftFp).getD 9 EF3.zero))
                  (EF3.add (EF3.add (EF3.add (EF3.add (liftFp gamma) ⟨2, 0, 0⟩)
                    (EF3.mul (liftFp beta) (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add ((((List.finRange 11).map x).map liftFp).getD 2 EF3.zero)
                      (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 3 EF3.zero) 2))
                      (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 4 EF3.zero) 4))
                      (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 5 EF3.zero) 8))
                      (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 6 EF3.zero) 16))
                      (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 7 EF3.zero) 32))
                      (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 8 EF3.zero) 64))))
                    (EF3.mul (EF3.sq (liftFp beta)) (EF3.add (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 0 EF3.zero) 32)
                      (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 1 EF3.zero) 64))))
                    (EF3.mul (EF3.mul (EF3.sq (liftFp beta)) (liftFp beta))
                      (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add ((((List.finRange 11).map x).map liftFp).getD 2 EF3.zero)
                        (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 3 EF3.zero) 2))
                        (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 4 EF3.zero) 4))
                        (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 5 EF3.zero) 8))
                        (EF3.scale ((((List.finRange 11).map x).map liftFp).getD 6 EF3.zero) 16))
                        (EF3.scale (m2v2XorB ((((List.finRange 11).map x).map liftFp).getD 7 EF3.zero)
                          ((((List.finRange 11).map x).map liftFp).getD 0 EF3.zero)) 32))
                        (EF3.scale (m2v2XorB ((((List.finRange 11).map x).map liftFp).getD 8 EF3.zero)
                          ((((List.finRange 11).map x).map liftFp).getD 1 EF3.zero)) 64))))))).getD
              (4 * g.val + j) EF3.zero)) =
        ((List.finRange 4).map (fun j : Fin 4 => evalTupleFP gamma beta (m2V2Slot tr row ⟨4 * g.val + j.val, by omega⟩).2)).map liftFp := by
      rw [hr4, hf4]; simp only [List.map_cons, List.map_nil]
      rw [hdsItem ⟨0, by decide⟩, hdsItem ⟨1, by decide⟩, hdsItem ⟨2, by decide⟩, hdsItem ⟨3, by decide⟩]
    rw [hns, hds]
    exact liftFp_combine4Frac _ _
  have hGr0 := hGroup ⟨0, by decide⟩
  have hGr1 := hGroup ⟨1, by decide⟩
  have hGr2 := hGroup ⟨2, by decide⟩
  have hGr3 := hGroup ⟨3, by decide⟩
  have hGr4 := hGroup ⟨4, by decide⟩
  have hGr5 := hGroup ⟨5, by decide⟩
  have hGr6 := hGroup ⟨6, by decide⟩
  have hGr7 := hGroup ⟨7, by decide⟩
  rw [hr8, hf8]
  simp only [List.foldl_cons, List.foldl_nil,
    liftFp_finRange_getD rGroup 0 (by decide),
    liftFp_finRange_getD rGroup 1 (by decide),
    liftFp_finRange_getD rGroup 2 (by decide),
    liftFp_m2v2Eq3Tab_getD (rGroup ⟨0, by decide⟩) (rGroup ⟨1, by decide⟩) (rGroup ⟨2, by decide⟩) ⟨0, by decide⟩,
    liftFp_m2v2Eq3Tab_getD (rGroup ⟨0, by decide⟩) (rGroup ⟨1, by decide⟩) (rGroup ⟨2, by decide⟩) ⟨1, by decide⟩,
    liftFp_m2v2Eq3Tab_getD (rGroup ⟨0, by decide⟩) (rGroup ⟨1, by decide⟩) (rGroup ⟨2, by decide⟩) ⟨2, by decide⟩,
    liftFp_m2v2Eq3Tab_getD (rGroup ⟨0, by decide⟩) (rGroup ⟨1, by decide⟩) (rGroup ⟨2, by decide⟩) ⟨3, by decide⟩,
    liftFp_m2v2Eq3Tab_getD (rGroup ⟨0, by decide⟩) (rGroup ⟨1, by decide⟩) (rGroup ⟨2, by decide⟩) ⟨4, by decide⟩,
    liftFp_m2v2Eq3Tab_getD (rGroup ⟨0, by decide⟩) (rGroup ⟨1, by decide⟩) (rGroup ⟨2, by decide⟩) ⟨5, by decide⟩,
    liftFp_m2v2Eq3Tab_getD (rGroup ⟨0, by decide⟩) (rGroup ⟨1, by decide⟩) (rGroup ⟨2, by decide⟩) ⟨6, by decide⟩,
    liftFp_m2v2Eq3Tab_getD (rGroup ⟨0, by decide⟩) (rGroup ⟨1, by decide⟩) (rGroup ⟨2, by decide⟩) ⟨7, by decide⟩]
  rw [hGr0, hGr1, hGr2, hGr3, hGr4, hGr5, hGr6, hGr7]
  simp only [← liftFp_zero, ← liftFp_mul, ← liftFp_add]

/-! ## Section 4: Deployed `blob2.hex` Bridge & End-to-End `M2Valid` Capstone -/

/-- **Deployed `blob2.hex` Bridge Theorem (Any Canonical `alphaAir : EF3`):**
    Executing the exact shipped `whir-m2-blake3-v2/code/blob2.hex` (`5,428 B`, 72 `OP_DEFINE`s
    + `OP_INVOKE 0x63` → `m2v2B2FnOps_71`, `RunsTo 28358`) on ANY row `row : Fin 2048` of a
    base-field trace `tr`, ANY 32-byte nullifier `nfBytes`, ANY canonical cubic-extension challenge
    `alphaAir : EF3`, and ANY base-field LogUp challenges `(gamma, beta, rGroup, lam)` computes:
    1. `airV = ef3Horner alphaAir ((Air.PrivateSpendM2V2.m2V2AirConstraints ...).reverse.map liftFp)`
       against hardcoded `Air.Blake3.ROOT_T0` and `decodeU32Vec8 nfBytes`, AND
    2. `leafV = liftFp (m2V2LogUpLeafFp tr row gamma beta rGroup lam)`! -/
theorem whirM2Blake3V2_deployed_blob2_eq_airV2
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (tail : List (ByteArray × ByteArray))
    (hdisjTail : ∀ id ∈ whirM2V2_blob2_defPairs.map Prod.fst, fnLookup tail id = none)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt rest : List ByteArray)
    (tr : Fin 2048 → Fin 64 → Air.Fp) (row : Fin 2048)
    (nfBytes : ByteArray) (hnf : nfBytes.size = 32)
    (alphaAir : EF3) (halphaC : alphaAir.canonical)
    (gamma beta : Air.Fp) (rGroup : Fin 3 → Air.Fp) (lam : Air.Fp) :
    let fnIn := (ByteArray.mk #[0x62], whirM2V2_blob2) :: whirM2V2_fnTable ++ tail
    let fnOut := whirM2V2_blob2_fnTable ++ fnIn
    let airV := CashVM.MiniVmV2Spec.ef3Horner alphaAir
      ((Air.PrivateSpendM2V2.m2V2AirConstraints (evalRowCoordsV2 (rowBits row)) (tr row)
        Air.Blake3.ROOT_T0 (decodeU32Vec8 nfBytes)).reverse.map liftFp)
    let leafV := liftFp (m2V2LogUpLeafFp tr row gamma beta rGroup lam)
    RunsTo 28358
      { ops := whirM2V2_blob2_ops, ip := 0, codeSep := 0,
        stack := encodeEF3_24 (liftFp lam) :: encodeRGroup3 rGroup :: encodeEF3_24 (liftFp beta) ::
                 encodeEF3_24 (liftFp gamma) :: encodeEF3_24 alphaAir :: nfBytes ::
                 encodeCol64 (tr row) :: encodeRowBits11 row :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnIn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := whirM2V2_blob2_ops, ip := whirM2V2_blob2_ops.size, codeSep := 0,
        stack := encodeEF3_24 leafV :: encodeEF3_24 airV :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let c := mkB2CtxFp row (tr row) nfBytes hnf alphaAir halphaC gamma beta rGroup lam
  have hRun := whirM2V2_blob2_e2e tx idx cfg hcfg tail hdisjTail ctrl hact alt rest c
  have ⟨hx, hcol, hrgr, halp, hgam, hbet, hlam⟩ :=
    mkB2CtxFp_fields row (tr row) nfBytes hnf alphaAir halphaC gamma beta rGroup lam
  dsimp only at hRun
  rw [hx, hcol, hrgr, halp, hgam, hbet, hlam] at hRun
  dsimp only [c, mkB2CtxFp] at hRun
  have hAir := liftFp_m2v2AirConstraints_eq (rowBits row) (tr row) nfBytes alphaAir (liftFp gamma) (liftFp beta)
    (((List.finRange 3).map rGroup).map liftFp) (liftFp lam)
  have hLeaf := liftFp_m2v2LeafV_eq tr row nfBytes alphaAir gamma beta rGroup lam
  dsimp only at hAir hLeaf
  rw [hAir, hLeaf] at hRun
  exact hRun

/-- The 29 distinct base-field evaluation points `0, 1, ..., 28 ∈ Air.Fp`. -/
def evalPoints29 : List Air.Fp := (List.range 29).map Air.Fp.ofNat

theorem evalPoints29_length : evalPoints29.length = 29 := by decide

theorem evalPoints29_pairwiseNe : PairwiseNe evalPoints29 := by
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
  have h := hgen 0 29 (by decide)
  simpa only [Nat.zero_add] using h

private theorem runsTo_det_end_blob2 {c : Nat} {st : VmState} {ops : Array Opcode}
    {cs : Nat} {sk1 sk2 alt1 alt2 : List ByteArray} {fn1 fn2 : List (ByteArray × ByteArray)}
    {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (h1 : RunsTo c st { ops := ops, ip := ops.size, codeSep := cs, stack := sk1, altStack := alt1,
                        controlStack := [], fnTable := fn1, tx := tx, inputIndex := idx, cfg := cfg, error := none })
    (h2 : RunsTo c st { ops := ops, ip := ops.size, codeSep := cs, stack := sk2, altStack := alt2,
                        controlStack := [], fnTable := fn2, tx := tx, inputIndex := idx, cfg := cfg, error := none }) :
    sk1 = sk2 := by
  have h := (h1 0).symm.trans (h2 0)
  simp only [runLoop, unwindFrames, Nat.le_refl, Nat.lt_irrefl, List.isEmpty_nil, ite_self, ↓reduceDIte, ↓reduceIte] at h
  exact congrArg VmState.stack h

/-- **End-to-End Capstone Theorem (`whirM2Blake3V2_deployed_bytecode_implies_m2_valid`):**

    Combines:
    1. Exact deployed `whir-m2-blake3-v2/code/blob2.hex` (`5,428 B`, `72` `OP_DEFINE`s +
       `fn71` `EVAL_AIR_AND_LEAF_V2`, `RunsTo 28358`),
    2. Exact 29-constraint & 32-slot LogUp equivalence (`whirM2Blake3V2_deployed_blob2_eq_airV2`),
    3. Pure-kernel 29-point polynomial root bound over `Air.Fp` (`hornerFp_all_zero_of_roots`),
    4. Exact LogUp multiset conservation (`Air.PrivateSpendM2V2.LogUpBalanced tr`),
    5. Track A2's Layer-3 soundness theorem (`Air.PrivateSpendM2V2.m2_v2_air_sound_t0`).

    **Statement:** If executing deployed `whirM2V2_blob2_ops` on a 2,048-row × 64-column trace `tr`
    and 32-byte public nullifier `nfBytes` evaluates `airV` to `encodeEF3_24 EF3.zero` across all
    2,048 rows and 29 distinct base-field challenges `a ∈ {0..28} ⊂ Fp`, and the 32-slot LogUp bus
    is balanced (`LogUpBalanced tr`), then **`Air.Blake3.M2Valid Air.Blake3.ROOT_T0 (decodeU32Vec8 nfBytes)`**
    holds — i.e. there exists a 32-bit private-spend BLAKE3 witness `(sk, noteRand, dirs, sibs)`
    with exact unmodified BLAKE3 note commitment, nullifier binding to `nfBytes`, and 20-level
    Merkle membership in `ROOT_T0`! -/
theorem whirM2Blake3V2_deployed_bytecode_implies_m2_valid
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (tail : List (ByteArray × ByteArray))
    (hdisjTail : ∀ id ∈ whirM2V2_blob2_defPairs.map Prod.fst, fnLookup tail id = none)
    (nfBytes : ByteArray) (hnf : nfBytes.size = 32)
    (tr : Fin 2048 → Fin 64 → Air.Fp)
    (hLogUp : LogUpBalanced tr)
    (hBytecodeAirZero :
      ∀ (row : Fin 2048) (a : Air.Fp), a ∈ evalPoints29 →
        ∃ (leafB : ByteArray),
          let fnIn := (ByteArray.mk #[0x62], whirM2V2_blob2) :: whirM2V2_fnTable ++ tail
          let fnOut := whirM2V2_blob2_fnTable ++ fnIn
          RunsTo 28358
            { ops := whirM2V2_blob2_ops, ip := 0, codeSep := 0,
              stack := encodeEF3_24 EF3.zero :: encodeRGroup3 (fun _ => 0) :: encodeEF3_24 EF3.zero ::
                       encodeEF3_24 EF3.zero :: encodeEF3_24 (liftFp a) :: nfBytes ::
                       encodeCol64 (tr row) :: encodeRowBits11 row :: [],
              altStack := [], controlStack := [], fnTable := fnIn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := whirM2V2_blob2_ops, ip := whirM2V2_blob2_ops.size, codeSep := 0,
              stack := leafB :: encodeEF3_24 EF3.zero :: [],
              altStack := [], controlStack := [], fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }) :
    Air.Blake3.M2Valid Air.Blake3.ROOT_T0 (decodeU32Vec8 nfBytes) := by
  have hAirSat : M2V2AirSatisfied tr Air.Blake3.ROOT_T0 (decodeU32Vec8 nfBytes) := by
    refine ⟨?_, hLogUp⟩
    intro row
    let cs := Air.PrivateSpendM2V2.m2V2AirConstraints (evalRowCoordsV2 (rowBits row)) (tr row)
                Air.Blake3.ROOT_T0 (decodeU32Vec8 nfBytes)
    have hRoots : ∀ a ∈ evalPoints29, hornerFp a cs.reverse = 0 := by
      intro a ha
      obtain ⟨leafB, hRun⟩ := hBytecodeAirZero row a ha
      have hBridge := whirM2Blake3V2_deployed_blob2_eq_airV2 tx idx cfg hcfg tail hdisjTail
        [] rfl [] [] tr row nfBytes hnf (liftFp a) (liftFp_canon a) 0 0 (fun _ => 0) 0
      have hStk := runsTo_det_end_blob2 hRun hBridge
      simp only [List.cons.injEq] at hStk
      have hEncEq : encodeEF3_24 (CashVM.MiniVmV2Spec.ef3Horner (liftFp a) (cs.reverse.map liftFp)) = encodeEF3_24 EF3.zero :=
        hStk.2.1.symm
      rw [← liftFp_horner] at hEncEq
      have hDec := congrArg decodeEF3_24 hEncEq
      rw [decodeEF3_24_encodeEF3_24 _ (liftFp_canon _),
          decodeEF3_24_encodeEF3_24 EF3.zero (liftFp_canon 0)] at hDec
      exact liftFp_inj hDec
    have hRevZero := hornerFp_all_zero_of_roots cs.reverse evalPoints29
      (by rw [List.length_reverse, evalPoints29_length, Air.PrivateSpendM2V2.m2V2AirConstraints_length]; exact Nat.le_refl 29)
      evalPoints29_pairwiseNe hRoots
    intro c hc
    exact hRevZero c (List.mem_reverse.mpr hc)
  exact Air.PrivateSpendM2V2.m2_v2_air_sound_t0 (decodeU32Vec8_lt nfBytes hnf) hAirSat

end WhirM2Blake3V2AirBridge
