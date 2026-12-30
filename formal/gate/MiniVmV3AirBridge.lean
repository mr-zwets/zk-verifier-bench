import CashVM.MiniVmV3Cert
import Air.MiniVmG1V3

/-!
# MiniVmV3AirBridge — End-to-End Deployed Bytecode → `Air.MiniVmG1V3` → `G1Run` Bridge

Closes the AIR-to-bytecode gap for shipped **`minivm-v3`**
(`stark/submission/general-program.open-system.bch-2026.128/minivm-v3`, `9,037 B` deployed
bytecode: `70 B` `R.hex` + `8,967 B` `blob1.hex`) with a pure-kernel Lean 4 proof chain:

1. **Exact `Air.Fp` → `CashVM.WhirD13Spec.EF3` embedding (`liftFp`) & byte encoders:**
   lifts base-field trace rows (`col : Fin 32 → Fp`, `dig : Fin 22 → Fp`, `next : Fin 11 → Fp`),
   row hypercube coordinates (`t : Fin 64`), and `G1` program/state blobs into exact CashVM
   24-byte `EF3` buffers (`colB`, `digB`, `nextB`, `rZc`).
2. **Program-Validity Bridge (`g1ProgValid_of_mv3ProgCtlValid`):**
   connects the deployed 40-byte 512-bit SWAR checker `mv3ProgCtlCheck_ops`
   (`mv3FnBody_87.extract 28 68`, certified bidirectional via `cert_mv3_progCtlCheck_iff`)
   directly to `Air.MiniVmG1.G1ProgValid (decodeG1Prog prog320)`.
3. **Exact 84-Constraint Equivalence (`liftFp_minivmV3AirConstraints_eq`):**
   proves that on any base-field row lifted from `Air.Fp`, the exact 84-constraint list
   `minivmV3Air84ConstraintsEF3` evaluated by deployed `mv3FnBody_83` (`EVAL_AIR`, 985 ops,
   constraints `0..61`) followed by deployed `mv3DigitLoop_bytes` (`mv3FnBody_87.extract 361 431`,
   47 ops, constraints `62..83`) equals `(Air.MiniVmG1V3.minivmV3AirConstraints ...).map liftFp`
   **element-by-element, in exact order, with exact sign and scaling**.
4. **Deployed Bytecode EF3 Horner Theorem (`minivmV3_deployed_evalAir_digitLoop_ef3_eq_airV3`):**
   for ANY canonical cubic-extension Fiat-Shamir challenge `alpha : EF3`, executing deployed
   `mv3FnOps_83` (`EVAL_AIR`, cost `30,384`) followed by deployed `mv3DigitLoop_ops` (cost `4,704`)
   computes `pack17 (ef3Horner alpha ((Air.MiniVmG1V3.minivmV3AirConstraints ...).map liftFp))`.
5. **Pure-Kernel Polynomial Root Bound (`hornerFp_all_zero_of_roots`):**
   if a degree `< 84` Horner polynomial over `Air.Fp` vanishes on `84` distinct points
   (`{0, ..., 83} ⊂ Fp`, since `84 < P = 2^64 - 2^32 + 1`), then all 84 constraint coefficients vanish.
6. **End-to-End Master Theorem (`minivmV3_deployed_bytecode_implies_g1_run`):**
   combining deployed `R.hex` + `blob1.hex` SHA-256 pinning, deployed `mv3ProgCtlCheck_ops`
   accepting `prog320.extract 0 64`, and deployed `mv3FnOps_83` + `mv3DigitLoop_ops` evaluating
   to `0` across all 64 active rows and 84 distinct challenges proves
   `∃ wits, Air.MiniVmG1.G1Run (decodeG1Prog prog320) (decodeState4 stateIn) (decodeState4 stateOut) wits`
   (exact floor-division `SHR2`, no wrap-around).

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace MiniVmV3AirBridge

open CashVM CashVM.Hoare CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert CashVM.MiniVmV2Spec CashVM.MiniVmV2Cert
open CashVM.MiniVmV3Bytes CashVM.MiniVmV3Decode CashVM.MiniVmV3Cert
open Air Air.Fp Air.MiniVmG1 Air.MiniVmG1V3

/-! ## Section 1: Prime Equality & Base-Field Embedding `Air.Fp → EF3` -/

theorem airP_eq_pNat : Air.P = PNat := by decide
theorem airP_int_eq_P : Int.ofNat Air.P = CashVM.WhirD13Spec.P := by decide

/-- Embed a base-field element `x : Air.Fp` into the cubic extension `EF3` as `(x, 0, 0)`. -/
def liftFp (x : Air.Fp) : EF3 := ⟨Int.ofNat x.val, 0, 0⟩

theorem liftFp_canon (x : Air.Fp) : (liftFp x).canonical := by
  have hP0 : (0 : Int) < CashVM.WhirD13Spec.P := by decide
  have hlt : Int.ofNat x.val < CashVM.WhirD13Spec.P := by
    rw [← airP_int_eq_P]; exact Int.ofNat_lt.mpr x.lt
  exact ⟨⟨Int.natCast_nonneg x.val, hlt⟩, ⟨Int.le_refl 0, hP0⟩, ⟨Int.le_refl 0, hP0⟩⟩

theorem liftFp_inj {x y : Air.Fp} (h : liftFp x = liftFp y) : x = y := by
  apply Air.Fp.ext
  have h0 : Int.ofNat x.val = Int.ofNat y.val := congrArg EF3.c0 h
  exact Int.ofNat.inj h0

theorem liftFp_zero : liftFp 0 = EF3.zero := rfl
theorem liftFp_one : liftFp 1 = EF3.one := rfl

theorem liftFp_ofNat (n : Nat) :
    liftFp (Air.Fp.ofNat n) = ⟨Int.ofNat n % CashVM.WhirD13Spec.P, 0, 0⟩ := by
  unfold liftFp Air.Fp.ofNat
  rw [← airP_int_eq_P]
  simp only [Int.ofNat_eq_natCast, Int.natCast_emod]

theorem liftFp_add (x y : Air.Fp) : liftFp (x + y) = EF3.add (liftFp x) (liftFp y) := by
  have h0 : ((0 + 0 : Int) % CashVM.WhirD13Spec.P) = 0 := by decide
  have hc0 : Int.ofNat ((x.val + y.val) % Air.P) = (Int.ofNat x.val + Int.ofNat y.val) % CashVM.WhirD13Spec.P := by
    rw [← airP_int_eq_P]
    simp only [Int.ofNat_eq_natCast, Int.natCast_emod, Int.natCast_add]
  change EF3.mk (Int.ofNat ((x.val + y.val) % Air.P)) 0 0 =
         EF3.mk ((Int.ofNat x.val + Int.ofNat y.val) % CashVM.WhirD13Spec.P)
                ((0 + 0) % CashVM.WhirD13Spec.P) ((0 + 0) % CashVM.WhirD13Spec.P)
  rw [h0, hc0]

theorem liftFp_sub (x y : Air.Fp) : liftFp (x - y) = EF3.sub (liftFp x) (liftFp y) := by
  have h0 : ((0 - 0 + CashVM.WhirD13Spec.P : Int) % CashVM.WhirD13Spec.P) = 0 := by decide
  have hc0 : Int.ofNat ((x.val + (Air.P - y.val)) % Air.P) =
      (Int.ofNat x.val - Int.ofNat y.val + CashVM.WhirD13Spec.P) % CashVM.WhirD13Spec.P := by
    rw [← airP_int_eq_P]
    have hy : y.val < Air.P := y.lt
    have h1 : Int.ofNat (x.val + (Air.P - y.val)) = Int.ofNat x.val - Int.ofNat y.val + Int.ofNat Air.P := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [← h1]
    simp only [Int.ofNat_eq_natCast, Int.natCast_emod]
  change EF3.mk (Int.ofNat ((x.val + (Air.P - y.val)) % Air.P)) 0 0 =
         EF3.mk ((Int.ofNat x.val - Int.ofNat y.val + CashVM.WhirD13Spec.P) % CashVM.WhirD13Spec.P)
                ((0 - 0 + CashVM.WhirD13Spec.P) % CashVM.WhirD13Spec.P)
                ((0 - 0 + CashVM.WhirD13Spec.P) % CashVM.WhirD13Spec.P)
  rw [h0, hc0]

theorem liftFp_mul (x y : Air.Fp) : liftFp (x * y) = EF3.mul (liftFp x) (liftFp y) := by
  have hc0 : Int.ofNat ((x.val * y.val) % Air.P) =
      (Int.ofNat x.val * Int.ofNat y.val) % CashVM.WhirD13Spec.P := by
    rw [← airP_int_eq_P]
    simp only [Int.ofNat_eq_natCast, Int.natCast_emod, Int.natCast_mul]
  change EF3.mk (Int.ofNat ((x.val * y.val) % Air.P)) 0 0 =
         EF3.mk ((Int.ofNat x.val * Int.ofNat y.val + 7 * (0 * 0 + 0 * 0)) % CashVM.WhirD13Spec.P)
                ((Int.ofNat x.val * 0 + 0 * Int.ofNat y.val + 7 * (0 * 0)) % CashVM.WhirD13Spec.P)
                ((Int.ofNat x.val * 0 + 0 * 0 + 0 * Int.ofNat y.val) % CashVM.WhirD13Spec.P)
  simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_emod, hc0]

theorem liftFp_sq (x : Air.Fp) : liftFp (x * x) = EF3.sq (liftFp x) := by
  rw [liftFp_mul]; rfl

theorem liftFp_scale (x : Air.Fp) (k : Nat) :
    liftFp (x * Air.Fp.ofNat k) = ef3Scale (liftFp x) (Int.ofNat k) := by
  rw [liftFp_mul]
  unfold ef3Scale liftFp EF3.mul Air.Fp.ofNat
  simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_emod]
  congr 1
  rw [← airP_int_eq_P]
  simp only [Int.ofNat_eq_natCast, Int.natCast_emod, Int.mul_emod, Int.emod_emod]

theorem liftFp_scale_left (k : Nat) (x : Air.Fp) :
    liftFp (Air.Fp.ofNat k * x) = ef3Scale (liftFp x) (Int.ofNat k) := by
  rw [Air.Fp.mul_comm, liftFp_scale]

theorem liftFp_scale_int (x : Air.Fp) (k : Nat) :
    liftFp (x * Air.Fp.ofNat k) = ef3Scale (liftFp x) (Int.ofNat k % CashVM.WhirD13Spec.P) := by
  rw [liftFp_scale]
  unfold ef3Scale liftFp
  simp only [Int.zero_mul, Int.zero_emod]
  congr 1
  simp only [Int.mul_emod, Int.emod_emod]

theorem liftFp_addBase (x : Air.Fp) (k : Nat) :
    liftFp (x + Air.Fp.ofNat k) = ef3AddBase (liftFp x) (Int.ofNat k) := by
  rw [liftFp_add, liftFp_ofNat]
  unfold EF3.add ef3AddBase liftFp fAdd
  have h0 : ((0 + 0 : Int) % CashVM.WhirD13Spec.P) = 0 := by decide
  have hz : ((0 : Int) % CashVM.WhirD13Spec.P) = 0 := by decide
  rw [h0, hz]

theorem liftFp_subBase (x : Air.Fp) (k : Nat) :
    liftFp (x - Air.Fp.ofNat k) = ef3SubBase (liftFp x) (Int.ofNat k) := by
  rw [liftFp_sub, liftFp_ofNat]
  unfold EF3.sub ef3SubBase liftFp fSub
  have h0 : ((0 - 0 + CashVM.WhirD13Spec.P : Int) % CashVM.WhirD13Spec.P) = 0 := by decide
  have hz : ((0 : Int) % CashVM.WhirD13Spec.P) = 0 := by decide
  rw [h0, hz]

theorem liftFp_subBase_1 (x : Air.Fp) : liftFp (x - 1) = ef3SubBase (liftFp x) 1 := by
  exact liftFp_subBase x 1

theorem liftFp_addBase_1 (x : Air.Fp) : liftFp (x + 1) = ef3AddBase (liftFp x) 1 := by
  exact liftFp_addBase x 1

theorem liftFp_subBase_2 (x : Air.Fp) : liftFp (x - 2) = ef3SubBase (liftFp x) 2 := by
  exact liftFp_subBase x 2

theorem liftFp_scale_left_6 (x : Air.Fp) : liftFp (6 * x) = ef3Scale (liftFp x) 6 := by
  exact liftFp_scale_left 6 x

theorem liftFp_scale_2 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 2) = ef3Scale (liftFp x) 2 := liftFp_scale x 2
theorem liftFp_scale_4 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 4) = ef3Scale (liftFp x) 4 := liftFp_scale x 4
theorem liftFp_scale_8 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 8) = ef3Scale (liftFp x) 8 := liftFp_scale x 8
theorem liftFp_scale_16 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 16) = ef3Scale (liftFp x) 16 := liftFp_scale x 16
theorem liftFp_scale_128 (x : Air.Fp) : liftFp (x * Air.Fp.ofNat 128) = ef3Scale (liftFp x) 128 := liftFp_scale x 128

theorem liftFp_oneMinus (x : Air.Fp) : liftFp (1 - x) = ef3OneMinus (liftFp x) := by
  rw [liftFp_sub, liftFp_one]; rfl

theorem liftFp_getD (xs : List Air.Fp) (i : Nat) :
    liftFp (xs.getD i 0) = ef3Get (xs.map liftFp) i := by
  unfold ef3Get
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_map]; exact hi),
        Option.getD_some, Option.getD_some, List.getElem_map]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_map]; omega),
        Option.getD_none, Option.getD_none, liftFp_zero]

theorem liftFp_expandEqStep (r : Air.Fp) (xs : List Air.Fp) :
    (Air.Fp.expandEqStep r xs).map liftFp = expandEqEF3Step (liftFp r) (xs.map liftFp) := by
  unfold Air.Fp.expandEqStep expandEqEF3Step
  dsimp only
  rw [List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
  congr 1
  · apply List.map_congr_left; intro v _; simp only [Function.comp, liftFp_mul, liftFp_oneMinus]
  · apply List.map_congr_left; intro v _; simp only [Function.comp, liftFp_mul]

theorem liftFp_expandEqBits (bits : List Air.Fp) :
    (Air.Fp.expandEqBits bits).map liftFp = expandEqBitsEF3 (bits.map liftFp) := by
  unfold Air.Fp.expandEqBits expandEqBitsEF3
  have hgen : ∀ (bs acc : List Air.Fp),
      (bs.foldl (fun a rb => Air.Fp.expandEqStep rb a) acc).map liftFp =
      (bs.map liftFp).foldl (fun a rb => expandEqEF3Step rb a) (acc.map liftFp) := by
    intro bs; induction bs with
    | nil => intro acc; rfl
    | cons b bs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons]
      rw [ih, liftFp_expandEqStep]
  exact hgen bits [1]

theorem liftFp_dot : ∀ (xs ys : List Air.Fp),
    liftFp (Air.Fp.dot xs ys) = ef3Dot (xs.map liftFp) (ys.map liftFp)
  | [], _ => by simp [Air.Fp.dot, ef3Dot, liftFp_zero]
  | _ :: _, [] => by simp [Air.Fp.dot, ef3Dot, liftFp_zero]
  | x :: xs, y :: ys => by
    simp only [Air.Fp.dot, List.map_cons, ef3Dot, liftFp_add, liftFp_mul, liftFp_dot xs ys]

theorem liftFp_sumRange (n : Nat) (f : Nat → Air.Fp) :
    liftFp (Air.Fp.sumRange n f) = (List.range n).foldl (fun acc k => EF3.add acc (liftFp (f k))) EF3.zero := by
  unfold Air.Fp.sumRange
  have hgen : ∀ (l : List Nat) (init : Air.Fp),
      liftFp (l.foldl (fun acc k => acc + f k) init) =
      l.foldl (fun acc k => EF3.add acc (liftFp (f k))) (liftFp init) := by
    intro l; induction l with
    | nil => intro init; rfl
    | cons k ks ih =>
      intro init; simp only [List.foldl_cons]; rw [ih, liftFp_add]
  exact hgen (List.range n) 0

theorem liftFp_digitHorner : ∀ (xs : List Air.Fp),
    liftFp (Air.MiniVmG1V3.digitHorner xs) = digitHornerEF3 (xs.map liftFp)
  | [] => rfl
  | x :: xs => by
    simp only [Air.MiniVmG1V3.digitHorner, digitHornerEF3, List.foldr_cons, List.map_cons]
    have ih := liftFp_digitHorner xs
    unfold Air.MiniVmG1V3.digitHorner digitHornerEF3 at ih
    rw [liftFp_add, ← ih]
    have h7 : liftFp (xs.foldr (fun x acc => acc * 7 + x) 0 * 7) =
        EF3.scale (liftFp (xs.foldr (fun x acc => acc * 7 + x) 0)) 7 := by
      have h := liftFp_scale (xs.foldr (fun x acc => acc * 7 + x) 0) 7
      exact h
    rw [h7]

theorem liftFp_digitChk (x : Air.Fp) :
    liftFp (Air.MiniVmG1V3.digitChk x) = digitChkEF3 (liftFp x) := by
  unfold Air.MiniVmG1V3.digitChk digitChkEF3
  have h7 : (7 : Air.Fp) = Air.Fp.ofNat 7 := rfl
  have h36 : (36 : Air.Fp) = Air.Fp.ofNat 36 := rfl
  rw [h7, h36, Air.Fp.mul_comm x (x * x - Air.Fp.ofNat 7)]
  rw [liftFp_mul, liftFp_subBase, liftFp_mul, liftFp_mul, liftFp_subBase, liftFp_mul]
  rfl

theorem liftFp_shrQuot (dig : Fin 22 → Air.Fp) (aux isZero : Air.Fp) :
    liftFp (Air.MiniVmG1V3.shrQuot dig aux isZero) =
    shrQuotEF3 (((List.finRange 22).map dig).map liftFp) (liftFp aux) (liftFp isZero) := by
  unfold Air.MiniVmG1V3.shrQuot shrQuotEF3
  have hhalf : Air.Fp.ofNat ((7 ^ 22 - 1) / 2) = Air.Fp.ofNat 1954910524291494024 := by decide
  rw [hhalf, liftFp_add, liftFp_addBase, liftFp_digitHorner, liftFp_mul, liftFp_addBase]
  rfl

/-! ## Section 2: Byte Encoders & Program / State Decoders -/

/-- Decode a 320-byte `prog320` buffer (`64 B` control words + `256 B` LE u64 immediates)
    into a canonical `Air.MiniVmG1.G1Prog`. -/
def decodeG1Prog (prog320 : ByteArray) : G1Prog :=
  fun k =>
    let w := CashVM.MiniVmV2Spec.readU16LE prog320 (2 * k.val)
    let (op, dst, src) := decodeCtlWord w
    let immN := CashVM.decodeNatLE (prog320.extract (64 + 8 * k.val) (64 + 8 * k.val + 8)).data.toList
    { op := op, dst := dst, src := src, imm := Air.Fp.ofNat immN }

/-- Decode a 32-byte state buffer (`4 × u64le`) into `Fin 4 → Air.Fp`. -/
def decodeState4 (st32 : ByteArray) : Fin 4 → Air.Fp :=
  fun k => Air.Fp.ofNat (CashVM.decodeNatLE (st32.extract (8 * k.val) (8 * k.val + 8)).data.toList)

private theorem ba_getD_extract (bs : ByteArray) (s e i : Nat) (hle : s ≤ e) (hse : e ≤ bs.size) (hi : i < e - s) :
    (bs.extract s e).get! i = bs.get! (s + i) := by
  have hd := ba_data_extract bs s e hle
  have h1 : (bs.extract s e).data.getD i 0 = (bs.data.extract s e).getD i 0 :=
    congrArg (fun a => a.getD i 0) hd
  change (bs.extract s e).data.getD i 0 = bs.data.getD (s + i) 0
  rw [h1]
  have hiA : i < (bs.data.extract s e).size := by
    rw [Array.size_extract]; have : bs.data.size = bs.size := rfl; omega
  have hiB : s + i < bs.data.size := by change s + i < bs.size; omega
  simp only [Array.getD, hiA, hiB, ↓reduceDIte]
  exact Array.getElem_extract ..

private theorem readU16LE_eq_bytes (bs : ByteArray) (off : Nat) (h : off + 2 ≤ bs.size) :
    CashVM.MiniVmV2Spec.readU16LE bs off = (bs.get! off).toNat + 256 * (bs.get! (off + 1)).toNat := by
  unfold CashVM.MiniVmV2Spec.readU16LE
  have hsz : (bs.extract off (off + 2)).data.size = 2 := by
    change (bs.extract off (off + 2)).size = 2
    rw [ba_size_extract bs off (off + 2) (by omega)]; omega
  have hlist : (bs.extract off (off + 2)).data.toList = [bs.get! off, bs.get! (off + 1)] := by
    apply List.ext_getElem
    · rw [Array.length_toList, hsz]; rfl
    · intro i h1 _
      have hi : i < 2 := by rw [Array.length_toList, hsz] at h1; exact h1
      have hget : (bs.extract off (off + 2)).data.toList[i]'h1 = (bs.extract off (off + 2)).get! i := by
        change (bs.extract off (off + 2)).data[i]'(by rw [hsz]; exact hi) = (bs.extract off (off + 2)).data.getD i 0
        simp only [Array.getD, hsz, hi, ↓reduceDIte]; rfl
      rw [hget, ba_getD_extract bs off (off + 2) i (by omega) h (by omega)]
      rcases i with _ | _ | i
      · simp only [Nat.add_zero, List.getElem_cons_zero]
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      · omega
  rw [hlist]
  simp only [CashVM.decodeNatLE, Nat.mul_zero, Nat.add_zero]

/-- **Program-Validity Bridge (`mv3ProgCtlValid` → `Air.MiniVmG1.G1ProgValid`):**
    If the 64-byte control prefix `prog320.extract 0 64` passes the deployed 40-byte 512-bit
    SWAR checker `mv3ProgCtlCheck_ops`, then `decodeG1Prog prog320` is a valid `G1Prog`
    (`op ≤ 12`, `dst < 8`, `src < 8`) and its packed control words match `readU16LE prog320 (2 * k)`. -/
theorem g1ProgValid_of_mv3ProgCtlValid (prog320 : ByteArray) (hsz : prog320.size = 320)
    (hctl : mv3ProgCtlValid (prog320.extract 0 64)) :
    G1ProgValid (decodeG1Prog prog320) ∧
    (∀ k : Fin 32, (decodeG1Prog prog320 k).ctlWord = CashVM.MiniVmV2Spec.readU16LE prog320 (2 * k.val)) := by
  have hword : ∀ k : Fin 32,
      CashVM.MiniVmV2Spec.readU16LE prog320 (2 * k.val) < 1024 ∧
      CashVM.MiniVmV2Spec.readU16LE prog320 (2 * k.val) % 16 ≤ 12 := by
    intro k
    have hv := hctl.2 k.val k.isLt
    unfold mv3ProgCtlWordValid at hv
    have heq : ∀ j < 64, (prog320.extract 0 64).get! j = prog320.get! j := fun j hj => by
      have h := ba_getD_extract prog320 0 64 j (by omega) (by omega) (by omega)
      simpa only [Nat.zero_add] using h
    rw [heq (2 * k.val) (by omega), heq (2 * k.val + 1) (by omega)] at hv
    rw [readU16LE_eq_bytes prog320 (2 * k.val) (by omega)]
    exact hv
  constructor
  · intro k
    have ⟨h1, h2⟩ := hword k
    unfold decodeG1Prog decodeCtlWord G1Instr.valid
    dsimp only
    exact ⟨h2, by omega, by omega⟩
  · intro k
    have ⟨h1, _⟩ := hword k
    unfold decodeG1Prog decodeCtlWord G1Instr.ctlWord
    dsimp only
    omega

/-- Encode a list of `EF3` elements into a flat `24 * xs.length`-byte buffer. -/
def encodeEF3List : List EF3 → ByteArray
  | [] => ByteArray.empty
  | x :: xs => encodeEF3_24 x ++ encodeEF3List xs

theorem encodeEF3List_size : ∀ (xs : List EF3), (encodeEF3List xs).size = 24 * xs.length
  | [] => rfl
  | x :: xs => by
    simp only [encodeEF3List, List.length_cons]
    rw [mv2_ba_size_append, encodeEF3_24_size, encodeEF3List_size xs]
    omega

private theorem ba_extract_append_left_ge (a b : ByteArray) (s e : Nat) (hle : s ≤ e) (he : e ≤ a.size) :
    (a ++ b).extract s e = a.extract s e := by
  apply ba_ext
  rw [ba_data_extract _ s e hle, ba_data_extract _ s e hle]
  apply Array.toList_inj.mp
  rw [ba_data_append, Array.toList_extract, Array.toList_extract, Array.toList_append,
      List.extract_eq_take_drop, List.extract_eq_take_drop,
      List.drop_append_of_le_length (by change s ≤ a.size; omega),
      List.take_append_of_le_length (by simp only [List.length_drop]; change e - s ≤ a.size - s; omega)]

private theorem ba_extract_append_right_ge (a b : ByteArray) (s e : Nat) (hle : s ≤ e) (hs : a.size ≤ s) :
    (a ++ b).extract s e = b.extract (s - a.size) (e - a.size) := by
  apply ba_ext
  rw [ba_data_extract _ s e hle, ba_data_extract _ (s - a.size) (e - a.size) (by omega)]
  apply Array.toList_inj.mp
  rw [ba_data_append, Array.toList_extract, Array.toList_extract, Array.toList_append,
      List.extract_eq_take_drop, List.extract_eq_take_drop]
  rw [List.drop_append, List.drop_eq_nil_of_le (by change a.size ≤ s; omega), List.nil_append]
  have hlenA : a.data.toList.length = a.size := rfl
  rw [hlenA, show e - a.size - (s - a.size) = e - s by omega]

theorem encodeEF3List_extract :
    ∀ (xs : List EF3) (i : Nat) (hi : i < xs.length),
      (encodeEF3List xs).extract (24 * i) (24 * (i + 1)) = encodeEF3_24 (xs[i]'hi)
  | [], i, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, _ => by
    simp only [encodeEF3List, Nat.mul_zero, Nat.zero_add, Nat.mul_one, List.getElem_cons_zero]
    have hszX : (encodeEF3_24 x).size = 24 := encodeEF3_24_size x
    rw [ba_extract_append_left_ge _ _ 0 24 (by omega) (by omega), mv3_air_ba_extract_full _ 24 hszX]
  | x :: xs, i + 1, hi => by
    simp only [encodeEF3List, List.getElem_cons_succ]
    have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
    have hszX : (encodeEF3_24 x).size = 24 := encodeEF3_24_size x
    rw [ba_extract_append_right_ge _ _ (24 * (i + 1)) (24 * (i + 1 + 1)) (by omega) (by omega)]
    rw [hszX, show 24 * (i + 1) - 24 = 24 * i by omega,
        show 24 * (i + 1 + 1) - 24 = 24 * (i + 1) by omega]
    exact encodeEF3List_extract xs i hi'

theorem decodeEF3List_encodeEF3List (xs : List EF3) (hc : ∀ x ∈ xs, x.canonical) :
    decodeEF3List (encodeEF3List xs) xs.length = xs := by
  apply List.ext_getElem
  · rw [mv2_decodeEF3List_length]
  · intro i h1 h2
    have hg := mv3_air_decodeEF3List_getD (encodeEF3List xs) xs.length i h2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hg
    rw [hg, encodeEF3List_extract xs i h2, decodeEF3_24_encodeEF3_24 _ (hc _ (List.getElem_mem h2))]

theorem encodeEF3List_canon_slices (xs : List EF3) (hc : ∀ x ∈ xs, x.canonical) :
    ∀ i < xs.length, (decodeEF3_24 ((encodeEF3List xs).extract (24 * i) (24 * (i + 1)))).canonical := by
  intro i hi
  rw [encodeEF3List_extract xs i hi, decodeEF3_24_encodeEF3_24 _ (hc _ (List.getElem_mem hi))]
  exact hc _ (List.getElem_mem hi)

/-- Encode a base-field vector `f : Fin n → Air.Fp` as a flat `24 * n`-byte `EF3` buffer. -/
def encodeFpVec {n : Nat} (f : Fin n → Air.Fp) : ByteArray :=
  encodeEF3List (((List.finRange n).map f).map liftFp)

/-- Encode an active row coordinate `t : Fin 64` as the 7-element (`168 B`) boolean hypercube
    evaluation point `[(t_0), ..., (t_5), 0]` lifted to `EF3` (bit 6 = 0 = active half). -/
def encodeRowCoord7 (t : Fin 64) : ByteArray :=
  encodeEF3List ((((natToBools 6 t.val).map ofBool) ++ [0]).map liftFp)

theorem encodeFpVec_size {n : Nat} (f : Fin n → Air.Fp) : (encodeFpVec f).size = 24 * n := by
  unfold encodeFpVec; rw [encodeEF3List_size]; simp

theorem encodeFpVec_decode {n : Nat} (f : Fin n → Air.Fp) :
    decodeEF3List (encodeFpVec f) n = ((List.finRange n).map f).map liftFp := by
  unfold encodeFpVec
  have hlen : (((List.finRange n).map f).map liftFp).length = n := by simp
  have hcan : ∀ x ∈ (((List.finRange n).map f).map liftFp), x.canonical := by
    intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact liftFp_canon y
  have h := decodeEF3List_encodeEF3List _ hcan
  rwa [hlen] at h

theorem encodeFpVec_canon {n : Nat} (f : Fin n → Air.Fp) :
    ∀ i < n, (decodeEF3_24 ((encodeFpVec f).extract (24 * i) (24 * (i + 1)))).canonical := by
  intro i hi
  unfold encodeFpVec
  have hlen : (((List.finRange n).map f).map liftFp).length = n := by simp
  have hcan : ∀ x ∈ (((List.finRange n).map f).map liftFp), x.canonical := by
    intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact liftFp_canon y
  exact encodeEF3List_canon_slices _ hcan i (by omega)

theorem encodeRowCoord7_size (t : Fin 64) : (encodeRowCoord7 t).size = 168 := by
  unfold encodeRowCoord7; rw [encodeEF3List_size]; simp [natToBools_length]

theorem encodeRowCoord7_decode (t : Fin 64) :
    decodeEF3List (encodeRowCoord7 t) 7 = (((natToBools 6 t.val).map ofBool) ++ [0]).map liftFp := by
  unfold encodeRowCoord7
  have hlen : ((((natToBools 6 t.val).map ofBool) ++ [0]).map liftFp).length = 7 := by
    simp [natToBools_length]
  have hcan : ∀ x ∈ ((((natToBools 6 t.val).map ofBool) ++ [0]).map liftFp), x.canonical := by
    intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact liftFp_canon y
  have h := decodeEF3List_encodeEF3List _ hcan
  rwa [hlen] at h

theorem encodeRowCoord7_canon (t : Fin 64) :
    ∀ i < 7, (decodeEF3_24 ((encodeRowCoord7 t).extract (24 * i) (24 * (i + 1)))).canonical := by
  intro i hi
  unfold encodeRowCoord7
  have hlen : ((((natToBools 6 t.val).map ofBool) ++ [0]).map liftFp).length = 7 := by
    simp [natToBools_length]
  have hcan : ∀ x ∈ ((((natToBools 6 t.val).map ofBool) ++ [0]).map liftFp), x.canonical := by
    intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact liftFp_canon y
  exact encodeEF3List_canon_slices _ hcan i (by omega)

/-! ## Section 3: Exact 1-to-1 Equivalence of All 84 Constraints (`CashVM` ↔ `Air.MiniVmG1V3`) -/

/-- Base-field first 62 constraints of `minivm-v3` (Groups A, B, C_v3, D, E). -/
def minivmV3Air62ConstraintsFp (t : Fin 64) (col : Fin 32 → Air.Fp) (dig : Fin 22 → Air.Fp)
    (next : Fin 11 → Air.Fp) (progCtl : Fin 32 → Nat) (progImm : Fin 32 → Air.Fp)
    (stateIn stateOut : Fin 4 → Air.Fp) : List Air.Fp :=
  miniVmGrpA col ++
  miniVmGrpB col progCtl progImm ++
  miniVmV3GrpC col dig ++
  miniVmGrpD t col next ++
  miniVmGrpE t col stateIn stateOut

theorem minivmV3AirConstraints_split (t : Fin 64) (col : Fin 32 → Air.Fp) (dig : Fin 22 → Air.Fp)
    (next : Fin 11 → Air.Fp) (progCtl : Fin 32 → Nat) (progImm : Fin 32 → Air.Fp)
    (stateIn stateOut : Fin 4 → Air.Fp) :
    Air.MiniVmG1V3.minivmV3AirConstraints t col dig next progCtl progImm stateIn stateOut =
    minivmV3Air62ConstraintsFp t col dig next progCtl progImm stateIn stateOut ++
    miniVmV3GrpF dig := rfl

private theorem finRange_map_getD {n : Nat} (f : Fin n → Air.Fp) (i : Nat) (hi : i < n) :
    ((List.finRange n).map f).getD i 0 = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hi),
      Option.getD_some, List.getElem_map, List.getElem_finRange]
  rfl

private theorem ef3Get_finRange_map {n : Nat} (f : Fin n → Air.Fp) (i : Nat) (hi : i < n) :
    ef3Get (((List.finRange n).map f).map liftFp) i = liftFp (f ⟨i, hi⟩) := by
  rw [← liftFp_getD, finRange_map_getD f i hi]

private theorem liftFp_foldl_mul (l : List Nat) (f : Nat → Air.Fp) :
    ∀ init : Air.Fp,
      liftFp (l.foldl (fun acc i => acc * f i) init) =
      l.foldl (fun acc i => EF3.mul acc (liftFp (f i))) (liftFp init) := by
  induction l with
  | nil => intro init; rfl
  | cons x xs ih => intro init; simp only [List.foldl_cons]; rw [ih, liftFp_mul]

private theorem liftFp_rowBit (t : Fin 64) (i : Nat) (hi : i < 6) :
    ef3Get ((((natToBools 6 t.val).map ofBool) ++ [0]).map liftFp) i =
    liftFp (((natToBools 6 t.val).map ofBool).getD i 0) := by
  rw [← liftFp_getD]
  congr 1
  have hlen : ((natToBools 6 t.val).map ofBool).length = 6 := by simp [natToBools_length]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]

private theorem liftFp_isFirst (t : Fin 64) :
    (List.range 6).foldl (fun acc i => EF3.mul acc (ef3OneMinus (ef3Get ((((natToBools 6 t.val).map ofBool) ++ [0]).map liftFp) i))) EF3.one =
    liftFp ((List.range 6).foldl (fun acc i => acc * (1 - ((natToBools 6 t.val).map ofBool).getD i 0)) 1) := by
  rw [liftFp_foldl_mul, liftFp_one]
  have hcongr : ∀ (l : List Nat), (∀ i ∈ l, i < 6) → ∀ init : EF3,
      l.foldl (fun acc i => EF3.mul acc (ef3OneMinus (ef3Get ((((natToBools 6 t.val).map ofBool) ++ [0]).map liftFp) i))) init =
      l.foldl (fun acc i => EF3.mul acc (liftFp (1 - ((natToBools 6 t.val).map ofBool).getD i 0))) init := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons i is ih =>
      intro hl init
      simp only [List.foldl_cons]
      rw [liftFp_rowBit t i (hl i (List.mem_cons_self ..)), ← liftFp_oneMinus]
      exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) _
  exact hcongr (List.range 6) (fun i hi => List.mem_range.mp hi) EF3.one

private theorem liftFp_isLast (t : Fin 64) :
    (List.range 6).foldl (fun acc i => EF3.mul acc (ef3Get ((((natToBools 6 t.val).map ofBool) ++ [0]).map liftFp) i)) EF3.one =
    liftFp ((List.range 6).foldl (fun acc i => acc * ((natToBools 6 t.val).map ofBool).getD i 0) 1) := by
  rw [liftFp_foldl_mul, liftFp_one]
  have hcongr : ∀ (l : List Nat), (∀ i ∈ l, i < 6) → ∀ init : EF3,
      l.foldl (fun acc i => EF3.mul acc (ef3Get ((((natToBools 6 t.val).map ofBool) ++ [0]).map liftFp) i)) init =
      l.foldl (fun acc i => EF3.mul acc (liftFp (((natToBools 6 t.val).map ofBool).getD i 0))) init := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons i is ih =>
      intro hl init
      simp only [List.foldl_cons]
      rw [liftFp_rowBit t i (hl i (List.mem_cons_self ..))]
      exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) _
  exact hcongr (List.range 6) (fun i hi => List.mem_range.mp hi) EF3.one

private theorem liftFp_colDropTake (col : Fin 32 → Air.Fp) (a b : Nat) :
    (((((List.finRange 32).map col).map liftFp).drop a).take b) =
    ((((List.finRange 32).map col).drop a).take b).map liftFp := by
  rw [← List.map_drop, ← List.map_take]

private theorem liftFp_grpA (col : Fin 32 → Air.Fp) :
    ((List.range 16).map (fun i => EF3.mul (ef3Get (((List.finRange 32).map col).map liftFp) (10 + i))
      (ef3SubBase (ef3Get (((List.finRange 32).map col).map liftFp) (10 + i)) 1)) ++
     [EF3.mul (ef3Get (((List.finRange 32).map col).map liftFp) 31)
        (ef3SubBase (ef3Get (((List.finRange 32).map col).map liftFp) 31) 1)]) =
    (miniVmGrpA col).map liftFp := by
  unfold miniVmGrpA
  rw [show List.range 16 = 0 :: (List.range 15).map (· + 1) from by decide]
  rw [List.map_append, List.map_append, List.map_cons, List.map_cons, List.map_nil, List.map_cons, List.map_nil,
      List.cons_append, List.cons_append, List.nil_append]
  congr 1
  · rw [Nat.add_zero, ef3Get_finRange_map col 10 (by decide), ← liftFp_subBase_1, ← liftFp_mul]
  · congr 1
    · apply List.ext_getElem
      · simp
      · intro i h1 _
        have hi : i < 15 := by simp at h1; exact h1
        simp only [List.getElem_map, List.getElem_range]
        rw [show 10 + (i + 1) = 11 + i by omega, ef3Get_finRange_map col (11 + i) (by omega),
            finRange_map_getD col (11 + i) (by omega), ← liftFp_subBase_1, ← liftFp_mul]
    · congr 1
      rw [ef3Get_finRange_map col 31 (by decide), ← liftFp_subBase_1, ← liftFp_mul]

private theorem liftFp_grpB (col : Fin 32 → Air.Fp) (prog320 : ByteArray) :
    let colL := ((List.finRange 32).map col).map liftFp
    let isPc := expandEqBitsEF3 ((colL.drop 11).take 5)
    let progCtlV := (List.range 32).foldl
      (fun acc k => EF3.add acc (ef3Scale (ef3Get isPc k) (Int.ofNat (CashVM.MiniVmV2Spec.readU16LE prog320 (2 * k))))) EF3.zero
    let progImmV := (List.range 32).foldl
      (fun acc k => EF3.add acc (ef3Scale (ef3Get isPc k) (readU64LEInt prog320 (64 + 8 * k) % CashVM.WhirD13Spec.P))) EF3.zero
    let isDst := expandEqBitsEF3 ((colL.drop 20).take 3)
    let isSrc := expandEqBitsEF3 ((colL.drop 23).take 3)
    let muxDst := ef3Dot isDst (colL.take 8)
    let muxSrc := ef3Dot isSrc (colL.take 8)
    let pcBits := EF3.add (EF3.add (EF3.add (EF3.add (ef3Get colL 11) (ef3Scale (ef3Get colL 12) 2))
                    (ef3Scale (ef3Get colL 13) 4)) (ef3Scale (ef3Get colL 14) 8)) (ef3Scale (ef3Get colL 15) 16)
    let opVal := EF3.add (EF3.add (ef3Get colL 16) (ef3Scale (ef3Get colL 17) 2))
                    (EF3.add (ef3Scale (ef3Get colL 18) 4) (ef3Scale (ef3Get colL 19) 8))
    let dstVal := EF3.add (EF3.add (ef3Get colL 20) (ef3Scale (ef3Get colL 21) 2)) (ef3Scale (ef3Get colL 22) 4)
    let srcVal := EF3.add (EF3.add (ef3Get colL 23) (ef3Scale (ef3Get colL 24) 2)) (ef3Scale (ef3Get colL 25) 4)
    let ctlWord := EF3.add opVal (EF3.add (ef3Scale dstVal 16) (ef3Scale srcVal 128))
    let op32 := EF3.mul (ef3Get colL 19) (ef3Get colL 18)
    [ EF3.mul op32 (ef3Get colL 16), EF3.mul op32 (ef3Get colL 17),
      EF3.sub (ef3Get colL 8) pcBits, EF3.sub ctlWord progCtlV, EF3.sub (ef3Get colL 26) progImmV,
      EF3.sub (ef3Get colL 27) muxDst, EF3.sub (ef3Get colL 28) muxSrc ] =
    (miniVmGrpB col (fun k => CashVM.MiniVmV2Spec.readU16LE prog320 (2 * k.val)) (fun k => (decodeG1Prog prog320 k).imm)).map liftFp := by
  dsimp only; unfold miniVmGrpB
  have hisPc : expandEqBitsEF3 (((((List.finRange 32).map col).map liftFp).drop 11).take 5) =
      (Air.Fp.expandEqBits ((((List.finRange 32).map col).drop 11).take 5)).map liftFp := by
    rw [liftFp_colDropTake, liftFp_expandEqBits]
  have hisDst : expandEqBitsEF3 (((((List.finRange 32).map col).map liftFp).drop 20).take 3) =
      (Air.Fp.expandEqBits ((((List.finRange 32).map col).drop 20).take 3)).map liftFp := by
    rw [liftFp_colDropTake, liftFp_expandEqBits]
  have hisSrc : expandEqBitsEF3 (((((List.finRange 32).map col).map liftFp).drop 23).take 3) =
      (Air.Fp.expandEqBits ((((List.finRange 32).map col).drop 23).take 3)).map liftFp := by
    rw [liftFp_colDropTake, liftFp_expandEqBits]
  have hcolTake8 : ((((List.finRange 32).map col).map liftFp).take 8) =
      (((List.finRange 32).map col).take 8).map liftFp := (List.map_take (f := liftFp)).symm
  simp only [List.map_cons, List.map_nil, hisPc, hisDst, hisSrc, hcolTake8, ← liftFp_dot,
             ef3Get_finRange_map col 8 (by decide), ef3Get_finRange_map col 11 (by decide),
             ef3Get_finRange_map col 12 (by decide), ef3Get_finRange_map col 13 (by decide),
             ef3Get_finRange_map col 14 (by decide), ef3Get_finRange_map col 15 (by decide),
             ef3Get_finRange_map col 16 (by decide), ef3Get_finRange_map col 17 (by decide),
             ef3Get_finRange_map col 18 (by decide), ef3Get_finRange_map col 19 (by decide),
             ef3Get_finRange_map col 20 (by decide), ef3Get_finRange_map col 21 (by decide),
             ef3Get_finRange_map col 22 (by decide), ef3Get_finRange_map col 23 (by decide),
             ef3Get_finRange_map col 24 (by decide), ef3Get_finRange_map col 25 (by decide),
             ef3Get_finRange_map col 26 (by decide), ef3Get_finRange_map col 27 (by decide),
             ef3Get_finRange_map col 28 (by decide)]
  have hctlSum :
      (List.range 32).foldl
        (fun acc k => EF3.add acc (ef3Scale (ef3Get ((Air.Fp.expandEqBits ((((List.finRange 32).map col).drop 11).take 5)).map liftFp) k)
          (Int.ofNat (CashVM.MiniVmV2Spec.readU16LE prog320 (2 * k))))) EF3.zero =
      liftFp (Air.Fp.sumRange 32 (fun k =>
        (Air.Fp.expandEqBits ((((List.finRange 32).map col).drop 11).take 5)).getD k 0 *
          if h : k < 32 then Air.Fp.ofNat (CashVM.MiniVmV2Spec.readU16LE prog320 (2 * k)) else 0)) := by
    rw [liftFp_sumRange]
    have hgen : ∀ (l : List Nat), (∀ k ∈ l, k < 32) → ∀ init : EF3,
        l.foldl (fun acc k => EF3.add acc (ef3Scale (ef3Get ((Air.Fp.expandEqBits ((((List.finRange 32).map col).drop 11).take 5)).map liftFp) k)
          (Int.ofNat (CashVM.MiniVmV2Spec.readU16LE prog320 (2 * k))))) init =
        l.foldl (fun acc k => EF3.add acc (liftFp ((Air.Fp.expandEqBits ((((List.finRange 32).map col).drop 11).take 5)).getD k 0 *
          if h : k < 32 then Air.Fp.ofNat (CashVM.MiniVmV2Spec.readU16LE prog320 (2 * k)) else 0))) init := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons k ks ih =>
        intro hl init; simp only [List.foldl_cons]
        have hk : k < 32 := hl k (List.mem_cons_self ..)
        rw [dite_eq_left hk, ← liftFp_getD, ← liftFp_scale]
        exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) _
    exact hgen (List.range 32) (fun k hk => List.mem_range.mp hk) EF3.zero
  have himmSum :
      (List.range 32).foldl
        (fun acc k => EF3.add acc (ef3Scale (ef3Get ((Air.Fp.expandEqBits ((((List.finRange 32).map col).drop 11).take 5)).map liftFp) k)
          (readU64LEInt prog320 (64 + 8 * k) % CashVM.WhirD13Spec.P))) EF3.zero =
      liftFp (Air.Fp.sumRange 32 (fun k =>
        (Air.Fp.expandEqBits ((((List.finRange 32).map col).drop 11).take 5)).getD k 0 *
          if h : k < 32 then (decodeG1Prog prog320 ⟨k, h⟩).imm else 0)) := by
    rw [liftFp_sumRange]
    have hgen : ∀ (l : List Nat), (∀ k ∈ l, k < 32) → ∀ init : EF3,
        l.foldl (fun acc k => EF3.add acc (ef3Scale (ef3Get ((Air.Fp.expandEqBits ((((List.finRange 32).map col).drop 11).take 5)).map liftFp) k)
          (readU64LEInt prog320 (64 + 8 * k) % CashVM.WhirD13Spec.P))) init =
        l.foldl (fun acc k => EF3.add acc (liftFp ((Air.Fp.expandEqBits ((((List.finRange 32).map col).drop 11).take 5)).getD k 0 *
          if h : k < 32 then (decodeG1Prog prog320 ⟨k, h⟩).imm else 0))) init := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons k ks ih =>
        intro hl init; simp only [List.foldl_cons]
        have hk : k < 32 := hl k (List.mem_cons_self ..)
        rw [dite_eq_left hk, ← liftFp_getD]
        unfold decodeG1Prog readU64LEInt
        dsimp only
        rw [← liftFp_scale_int]
        exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) _
    exact hgen (List.range 32) (fun k hk => List.mem_range.mp hk) EF3.zero
  rw [hctlSum, himmSum]
  simp only [← liftFp_scale_2, ← liftFp_scale_4, ← liftFp_scale_8, ← liftFp_scale_16, ← liftFp_scale_128,
             ← liftFp_add, ← liftFp_sub, ← liftFp_mul]

private theorem liftFp_grpC (col : Fin 32 → Air.Fp) (dig : Fin 22 → Air.Fp) :
    let colL := ((List.finRange 32).map col).map liftFp
    let digL := ((List.finRange 22).map dig).map liftFp
    let isOp := expandEqBitsEF3 ((colL.drop 16).take 4)
    let halted := ef3Get colL 10
    let imm := ef3Get colL 26
    let valDst := ef3Get colL 27
    let valSrc := ef3Get colL 28
    let res := ef3Get colL 29
    let aux := ef3Get colL 30
    let isZero := ef3Get colL 31
    let isKeep := EF3.add (EF3.add (ef3Get isOp 0) (ef3Get isOp 8)) (ef3Get isOp 10)
    let tMix := EF3.add (EF3.add valDst valSrc) imm
    let aluRes :=
      EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add
        (EF3.mul isKeep (EF3.sub res valDst))
        (EF3.mul (ef3Get isOp 1) (EF3.sub (EF3.sub res valDst) valSrc)))
        (EF3.mul (ef3Get isOp 2) (EF3.add (EF3.sub res valDst) valSrc)))
        (EF3.mul (ef3Get isOp 3) (EF3.sub res (EF3.mul valDst valSrc))))
        (EF3.mul (ef3Get isOp 4) (EF3.sub (EF3.sub res valDst) imm)))
        (EF3.mul (ef3Get isOp 5) (EF3.sub res valSrc)))
        (EF3.mul (ef3Get isOp 6) (EF3.sub res imm)))
        (EF3.mul (ef3Get isOp 7) (EF3.sub res isZero)))
        (EF3.mul (ef3Get isOp 12) (EF3.sub (EF3.sub res (EF3.mul (EF3.sq aux) tMix)) valDst))
    let isZop := EF3.add (ef3Get isOp 7) (ef3Get isOp 8)
    let dShr := EF3.sub valSrc (ef3Scale res 4)
    let uShr := ef3SubBase dShr 2
    let t3 := EF3.mul (EF3.sq tMix) tMix
    [ EF3.mul halted (ef3OneMinus (ef3Get isOp 0)),
      aluRes,
      EF3.mul (EF3.mul isZop valSrc) isZero,
      EF3.mul isZop (EF3.sub (EF3.mul valSrc aux) (ef3OneMinus isZero)),
      EF3.mul (ef3Get isOp 10) valSrc,
      EF3.mul (ef3Get isOp 11) (EF3.add (ef3Scale aux 6) (EF3.mul uShr (ef3SubBase (EF3.sq uShr) 1))),
      EF3.mul (EF3.mul (ef3Get isOp 11) aux) dShr,
      EF3.mul (ef3Get isOp 12) (EF3.sub aux t3),
      EF3.mul (ef3OneMinus (EF3.add (EF3.add isZop (ef3Get isOp 11)) (ef3Get isOp 12))) aux,
      EF3.mul (ef3OneMinus (EF3.add isZop (ef3Get isOp 11))) isZero,
      EF3.mul (ef3Get isOp 11) (EF3.sub res (shrQuotEF3 digL aux isZero)) ] =
    (miniVmV3GrpC col dig).map liftFp := by
  dsimp only; unfold miniVmV3GrpC
  have hisOp : expandEqBitsEF3 (((((List.finRange 32).map col).map liftFp).drop 16).take 4) =
      (Air.Fp.expandEqBits ((((List.finRange 32).map col).drop 16).take 4)).map liftFp := by
    rw [liftFp_colDropTake, liftFp_expandEqBits]
  simp only [List.map_cons, List.map_nil, hisOp,
             ef3Get_finRange_map col 10 (by decide), ef3Get_finRange_map col 26 (by decide),
             ef3Get_finRange_map col 27 (by decide), ef3Get_finRange_map col 28 (by decide),
             ef3Get_finRange_map col 29 (by decide), ef3Get_finRange_map col 30 (by decide),
             ef3Get_finRange_map col 31 (by decide), ← liftFp_getD,
             ← liftFp_shrQuot, ← liftFp_sq, ← liftFp_scale_left_6, ← liftFp_scale_4,
             ← liftFp_subBase_2, ← liftFp_subBase_1, ← liftFp_oneMinus,
             ← liftFp_add, ← liftFp_sub, ← liftFp_mul]

private theorem liftFp_grpD (t : Fin 64) (col : Fin 32 → Air.Fp) (next : Fin 11 → Air.Fp) :
    let rL := (((natToBools 6 t.val).map ofBool) ++ [0]).map liftFp
    let isLast := (List.range 6).foldl (fun acc i => EF3.mul acc (ef3Get rL i)) EF3.one
    let notLast := ef3OneMinus isLast
    let colL := ((List.finRange 32).map col).map liftFp
    let nextL := ((List.finRange 11).map next).map liftFp
    let isOp := expandEqBitsEF3 ((colL.drop 16).take 4)
    let isDst := expandEqBitsEF3 ((colL.drop 20).take 3)
    let imm := ef3Get colL 26
    let res := ef3Get colL 29
    let isZero := ef3Get colL 31
    (((List.range 8).map (fun k =>
        let target := EF3.add (ef3Get colL k) (EF3.mul (ef3Get isDst k) (EF3.sub res (ef3Get colL k)))
        EF3.sub (ef3Get nextL k) target) ++
     [ EF3.sub (ef3Get nextL 8)
         (EF3.add (EF3.sub (ef3AddBase (ef3Get colL 8) 1) (ef3Get isOp 0))
           (EF3.mul (EF3.mul (ef3Get isOp 8) (ef3OneMinus isZero)) (EF3.sub imm (ef3AddBase (ef3Get colL 8) 1)))),
       EF3.sub (ef3Get nextL 9) (ef3AddBase (ef3Get colL 9) 1),
       EF3.sub (ef3Get nextL 10) (ef3Get isOp 0) ]).map (EF3.mul notLast)) =
    (miniVmGrpD t col next).map liftFp := by
  dsimp only; unfold miniVmGrpD
  have hisOp : expandEqBitsEF3 (((((List.finRange 32).map col).map liftFp).drop 16).take 4) =
      (Air.Fp.expandEqBits ((((List.finRange 32).map col).drop 16).take 4)).map liftFp := by
    rw [liftFp_colDropTake, liftFp_expandEqBits]
  have hisDst : expandEqBitsEF3 (((((List.finRange 32).map col).map liftFp).drop 20).take 3) =
      (Air.Fp.expandEqBits ((((List.finRange 32).map col).drop 20).take 3)).map liftFp := by
    rw [liftFp_colDropTake, liftFp_expandEqBits]
  rw [liftFp_isLast t, ← liftFp_oneMinus, hisOp, hisDst, List.map_append, List.map_append]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro i h1 _
      have hi : i < 8 := by simp at h1; exact h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
      rw [ef3Get_finRange_map col i (by omega), ef3Get_finRange_map col 29 (by decide),
          ef3Get_finRange_map next i (by omega), ← liftFp_getD,
          ← liftFp_sub, ← liftFp_mul, ← liftFp_add, ← liftFp_sub, ← liftFp_mul]
      rfl
  · simp only [List.map_cons, List.map_nil,
               ef3Get_finRange_map col 8 (by decide), ef3Get_finRange_map col 9 (by decide),
               ef3Get_finRange_map col 26 (by decide), ef3Get_finRange_map col 31 (by decide),
               ef3Get_finRange_map next 8 (by decide), ef3Get_finRange_map next 9 (by decide),
               ef3Get_finRange_map next 10 (by decide), ← liftFp_getD,
               ← liftFp_addBase_1, ← liftFp_oneMinus, ← liftFp_sub, ← liftFp_add, ← liftFp_mul]

private theorem liftFp_subBase_u64 (x : Air.Fp) (bs : ByteArray) (off : Nat) :
    ef3SubBase (liftFp x) (readU64LEInt bs off % CashVM.WhirD13Spec.P) =
    liftFp (x - Air.Fp.ofNat (CashVM.decodeNatLE (bs.extract off (off + 8)).data.toList)) := by
  unfold readU64LEInt
  rw [liftFp_sub, liftFp_ofNat]
  unfold EF3.sub ef3SubBase liftFp fSub
  have h0 : ((0 - 0 + CashVM.WhirD13Spec.P : Int) % CashVM.WhirD13Spec.P) = 0 := by decide
  have hz : ((0 : Int) % CashVM.WhirD13Spec.P) = 0 := by decide
  rw [h0, hz, Int.emod_emod]

private theorem liftFp_grpE (t : Fin 64) (col : Fin 32 → Air.Fp) (stateIn stateOut : ByteArray) :
    let rL := (((natToBools 6 t.val).map ofBool) ++ [0]).map liftFp
    let isFirst := (List.range 6).foldl (fun acc i => EF3.mul acc (ef3OneMinus (ef3Get rL i))) EF3.one
    let isLast := (List.range 6).foldl (fun acc i => EF3.mul acc (ef3Get rL i)) EF3.one
    let colL := ((List.finRange 32).map col).map liftFp
    let isOp := expandEqBitsEF3 ((colL.drop 16).take 4)
    (((List.range 4).map (fun k => ef3SubBase (ef3Get colL k) (readU64LEInt stateIn (8 * k) % CashVM.WhirD13Spec.P)) ++
      (List.range 7).map (fun i => ef3Get colL (4 + i))).map (EF3.mul isFirst) ++
     ((List.range 4).map (fun k => ef3SubBase (ef3Get colL k) (readU64LEInt stateOut (8 * k) % CashVM.WhirD13Spec.P)) ++
      [ef3OneMinus (ef3Get isOp 0)]).map (EF3.mul isLast)) =
    (miniVmGrpE t col (decodeState4 stateIn) (decodeState4 stateOut)).map liftFp := by
  dsimp only; unfold miniVmGrpE
  have hisOp : expandEqBitsEF3 (((((List.finRange 32).map col).map liftFp).drop 16).take 4) =
      (Air.Fp.expandEqBits ((((List.finRange 32).map col).drop 16).take 4)).map liftFp := by
    rw [liftFp_colDropTake, liftFp_expandEqBits]
  rw [liftFp_isFirst t, liftFp_isLast t, hisOp]
  rw [show List.range 7 = List.range 4 ++ [4, 5, 6] from by decide]
  simp only [List.map_append, List.append_assoc]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro i h1 _
      have hi : i < 4 := by simp at h1; exact h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
      rw [ef3Get_finRange_map col i (by omega), liftFp_subBase_u64, ← liftFp_mul]
      rfl
  · congr 1
    · apply List.ext_getElem
      · simp
      · intro i h1 _
        have hi : i < 4 := by simp at h1; exact h1
        simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
        rw [ef3Get_finRange_map col (4 + i) (by omega), ← liftFp_mul]
        rfl
    · congr 1
      · simp only [List.map_cons, List.map_nil,
                   ef3Get_finRange_map col 8 (by decide), ef3Get_finRange_map col 9 (by decide),
                   ef3Get_finRange_map col 10 (by decide), ← liftFp_mul]
      · congr 1
        · apply List.ext_getElem
          · simp
          · intro i h1 _
            have hi : i < 4 := by simp at h1; exact h1
            simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
            rw [ef3Get_finRange_map col i (by omega), liftFp_subBase_u64, ← liftFp_mul]
            rfl
        · simp only [List.map_cons, List.map_nil, ← liftFp_getD, ← liftFp_oneMinus, ← liftFp_mul]

/-- **Exact 62-Constraint Equivalence (`EVAL_AIR` ↔ `Air.MiniVmG1V3` Groups A–E):**
    On any base-field row lifted from `Air.Fp`, the 62 constraints evaluated by shipped
    `mv3FnBody_83` (`EVAL_AIR`) match `(minivmV3Air62ConstraintsFp ...).map liftFp`
    element-for-element! -/
theorem liftFp_minivmV3Air62Constraints_eq
    (t : Fin 64) (col : Fin 32 → Air.Fp) (dig : Fin 22 → Air.Fp) (next : Fin 11 → Air.Fp)
    (prog320 stateIn stateOut : ByteArray) :
    let rL := (((natToBools 6 t.val).map ofBool) ++ [0]).map liftFp
    let colL := ((List.finRange 32).map col).map liftFp
    let digL := ((List.finRange 22).map dig).map liftFp
    let nextL := ((List.finRange 11).map next).map liftFp
    let progCtl := fun k : Fin 32 => CashVM.MiniVmV2Spec.readU16LE prog320 (2 * k.val)
    let progImm := fun k : Fin 32 => (decodeG1Prog prog320 k).imm
    minivmV3Air62ConstraintsEF3 rL colL digL nextL prog320 stateIn stateOut =
    (minivmV3Air62ConstraintsFp t col dig next progCtl progImm (decodeState4 stateIn) (decodeState4 stateOut)).map liftFp := by
  dsimp only
  unfold minivmV3Air62ConstraintsEF3 minivmV3Air62ConstraintsFp
  dsimp only
  have hA := liftFp_grpA col
  have hB := liftFp_grpB col prog320
  have hC := liftFp_grpC col dig
  have hD := liftFp_grpD t col next
  have hE := liftFp_grpE t col stateIn stateOut
  dsimp only at hA hB hC hD hE
  rw [hA, hB, hC, hD]
  simp only [List.map_append, List.append_assoc] at hE ⊢
  rw [hE]

/-- **Exact 84-Constraint Equivalence (`EVAL_AIR` + `ROLE_HEAD` 22-digit loop ↔ `Air.MiniVmG1V3`):**
    Every single one of the 84 constraints in `minivmV3Air84ConstraintsEF3` equals the `liftFp`
    image of `Air.MiniVmG1V3.minivmV3AirConstraints`! -/
theorem liftFp_minivmV3AirConstraints_eq
    (t : Fin 64) (col : Fin 32 → Air.Fp) (dig : Fin 22 → Air.Fp) (next : Fin 11 → Air.Fp)
    (prog320 stateIn stateOut : ByteArray) :
    let rL := (((natToBools 6 t.val).map ofBool) ++ [0]).map liftFp
    let colL := ((List.finRange 32).map col).map liftFp
    let digL := ((List.finRange 22).map dig).map liftFp
    let nextL := ((List.finRange 11).map next).map liftFp
    let progCtl := fun k : Fin 32 => CashVM.MiniVmV2Spec.readU16LE prog320 (2 * k.val)
    let progImm := fun k : Fin 32 => (decodeG1Prog prog320 k).imm
    minivmV3Air84ConstraintsEF3 rL colL digL nextL prog320 stateIn stateOut =
    (Air.MiniVmG1V3.minivmV3AirConstraints t col dig next progCtl progImm
      (decodeState4 stateIn) (decodeState4 stateOut)).map liftFp := by
  dsimp only
  rw [minivmV3AirConstraints_split]
  unfold minivmV3Air84ConstraintsEF3
  have hmapR : (minivmV3Air62ConstraintsFp t col dig next
      (fun k => CashVM.MiniVmV2Spec.readU16LE prog320 (2 * k.val))
      (fun k => (decodeG1Prog prog320 k).imm) (decodeState4 stateIn) (decodeState4 stateOut) ++
      miniVmV3GrpF dig).map liftFp =
      (minivmV3Air62ConstraintsFp t col dig next
        (fun k => CashVM.MiniVmV2Spec.readU16LE prog320 (2 * k.val))
        (fun k => (decodeG1Prog prog320 k).imm) (decodeState4 stateIn) (decodeState4 stateOut)).map liftFp ++
      (miniVmV3GrpF dig).map liftFp := List.map_append
  rw [hmapR, liftFp_minivmV3Air62Constraints_eq]
  congr 1
  unfold miniVmV3GrpF
  apply List.ext_getElem
  · simp
  · intro i h1 _
    have hi : i < 22 := by simp at h1; exact h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
    rw [ef3Get_finRange_map dig i hi, ← liftFp_digitChk]
    rfl

/-! ## Section 4: Deployed Bytecode EF3 Horner Theorem & Polynomial Root Bound -/

/-- Horner evaluation in `Air.Fp`: `c_0 * a^(n-1) + ... + c_{n-1}`. -/
def hornerFp (a : Air.Fp) (cs : List Air.Fp) : Air.Fp :=
  cs.foldl (fun acc c => acc * a + c) 0

theorem liftFp_horner (a : Air.Fp) (cs : List Air.Fp) :
    liftFp (hornerFp a cs) = ef3Horner (liftFp a) (cs.map liftFp) := by
  unfold hornerFp ef3Horner
  have hgen : ∀ (l : List Air.Fp) (init : Air.Fp),
      liftFp (l.foldl (fun acc c => acc * a + c) init) =
      (l.map liftFp).foldl (fun acc c => EF3.add (EF3.mul acc (liftFp a)) c) (liftFp init) := by
    intro l; induction l with
    | nil => intro init; rfl
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons, List.map_cons]
      rw [ih, liftFp_add, liftFp_mul]
  exact hgen cs 0

/-- **Deployed Bytecode EF3 Horner Theorem (Any Canonical Cubic-Extension Challenge `alpha : EF3`):**
    On any active row `(t, col, dig, next)` lifted from `Air.Fp` and any canonical Fiat-Shamir
    challenge `alpha : EF3`, executing shipped `mv3FnOps_83` (`EVAL_AIR`, cost `30,384`) produces
    the exact 62-constraint Horner polynomial of `Air.MiniVmG1V3` Groups A–E, and feeding its
    output into shipped `mv3DigitLoop_ops` (`mv3FnBody_87.extract 361 431`, cost `4,704`) produces
    `pack17 (ef3Horner alpha ((Air.MiniVmG1V3.minivmV3AirConstraints ...).map liftFp))`! -/
theorem minivmV3_deployed_evalAir_digitLoop_ef3_eq_airV3
    (t : Fin 64) (col : Fin 32 → Air.Fp) (dig : Fin 22 → Air.Fp) (next : Fin 11 → Air.Fp)
    (prog320 stateIn stateOut : ByteArray) (alpha : EF3)
    (halphaC : alpha.canonical)
    (hsoSz : stateOut.size = 32) (hsiSz : stateIn.size = 32) (hprogSz : prog320.size = 320)
    (hprogImmC : ∀ k < 32, FpCanon (readU64LEInt prog320 (64 + 8 * k)))
    (hsiC : ∀ k < 4, FpCanon (readU64LEInt stateIn (8 * k)))
    (hsoC : ∀ k < 4, FpCanon (readU64LEInt stateOut (8 * k))) :
    let progCtl := fun k : Fin 32 => CashVM.MiniVmV2Spec.readU16LE prog320 (2 * k.val)
    let progImm := fun k : Fin 32 => (decodeG1Prog prog320 k).imm
    let air62 := ef3Horner alpha
      ((minivmV3Air62ConstraintsFp t col dig next progCtl progImm
        (decodeState4 stateIn) (decodeState4 stateOut)).map liftFp)
    let air84 := ef3Horner alpha
      ((Air.MiniVmG1V3.minivmV3AirConstraints t col dig next progCtl progImm
        (decodeState4 stateIn) (decodeState4 stateOut)).map liftFp)
    (∀ tx idx cfg fn rest alt cs ctrl,
      OkCfg cfg → HasMiniVmV3Table fn → executionIsActive ctrl = true →
      RunsTo 30384
        { ops := mv3FnOps_83, ip := 0, codeSep := cs,
          stack := encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 ::
                   stateOut :: stateIn :: prog320 :: encodeFpVec dig :: encodeFpVec col ::
                   encodeFpVec next :: encodeRowCoord7 t :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_83, ip := mv3FnOps_83.size, codeSep := cs,
          stack := encodeScriptNum air62.c2 :: encodeScriptNum air62.c1 :: encodeScriptNum air62.c0 :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) ∧
    (∀ tx idx cfg fn rest alt cs ctrl,
      OkCfg cfg → HasMiniVmV3Table fn → executionIsActive ctrl = true →
      RunsTo 4704
        { ops := mv3DigitLoop_ops, ip := 0, codeSep := cs,
          stack := encodeEF3_24 air62 :: encodeFpVec dig ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                   encodeScriptNum (colsk alpha).1 :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3DigitLoop_ops, ip := mv3DigitLoop_ops.size, codeSep := cs,
          stack := encodeScriptNum (pack17 air84) ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                   encodeScriptNum (colsk alpha).1 :: rest,
          altStack := ((((List.finRange 22).map dig).map liftFp).reverse.map (fun x => encodeScriptNum (pack17 x))) ++ alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) := by
  dsimp only
  have hcert := cert_mv3_evalAir_and_digitLoop
    (encodeRowCoord7 t) (encodeFpVec next) (encodeFpVec col) (encodeFpVec dig)
    prog320 stateIn stateOut alpha halphaC hsoSz hsiSz hprogSz
    (encodeFpVec_size dig) (encodeFpVec_size col) (encodeFpVec_size next) (encodeRowCoord7_size t)
    (encodeFpVec_canon dig) (encodeFpVec_canon col) (encodeFpVec_canon next) (encodeRowCoord7_canon t)
    hprogImmC hsiC hsoC
  dsimp only at hcert
  rw [encodeRowCoord7_decode, encodeFpVec_decode col, encodeFpVec_decode dig, encodeFpVec_decode next] at hcert
  unfold evalMinivmV3Air62Spec evalMinivmV3Air84Spec at hcert
  rw [liftFp_minivmV3Air62Constraints_eq, liftFp_minivmV3AirConstraints_eq] at hcert
  exact ⟨hcert.2.2.1, hcert.2.2.2⟩

/-! ### Pure-Kernel Polynomial Root Bound over `Air.Fp` -/

private def evalAccFp (a : Air.Fp) (acc : Air.Fp) (cs : List Air.Fp) : Air.Fp :=
  cs.foldl (fun s c => s * a + c) acc

private def synQuotFp (r : Air.Fp) (acc : Air.Fp) : List Air.Fp → List Air.Fp
  | [] => []
  | c :: cs => acc :: synQuotFp r (acc * r + c) cs

private theorem synQuotFp_length (r acc : Air.Fp) : ∀ cs : List Air.Fp,
    (synQuotFp r acc cs).length = cs.length
  | [] => rfl
  | c :: cs => by simp [synQuotFp, synQuotFp_length r (acc * r + c) cs]

private theorem fp_pow_zero (a : Air.Fp) : a ^ 0 = 1 := rfl
private theorem fp_pow_succ (a : Air.Fp) (n : Nat) : a ^ (n + 1) = a * a ^ n := rfl

private theorem evalAccFp_shift (a : Air.Fp) :
    ∀ (cs : List Air.Fp) (x d : Air.Fp),
      evalAccFp a (x + d) cs = evalAccFp a x cs + d * a ^ cs.length
  | [], x, d => by simp [evalAccFp, fp_pow_zero, Air.Fp.mul_one]
  | c :: cs, x, d => by
    simp only [evalAccFp, List.foldl_cons, List.length_cons]
    have h1 : (x + d) * a + c = (x * a + c) + d * a := by
      rw [Air.Fp.right_distrib, Air.Fp.add_assoc, Air.Fp.add_comm (d * a) c, ← Air.Fp.add_assoc]
    rw [h1]
    have ih := evalAccFp_shift a cs (x * a + c) (d * a)
    dsimp only [evalAccFp] at ih
    rw [ih, fp_pow_succ, Air.Fp.mul_assoc]

private theorem evalAccFp_sub_eq_mul_synQuot (a r : Air.Fp) :
    ∀ (cs : List Air.Fp) (acc : Air.Fp),
      evalAccFp a acc cs - evalAccFp r acc cs = (a - r) * evalAccFp a 0 (synQuotFp r acc cs)
  | [], acc => by simp [evalAccFp, synQuotFp, Air.Fp.sub_self, Air.Fp.mul_zero]
  | c :: cs, acc => by
    have hstep : evalAccFp a acc (c :: cs) = evalAccFp a (acc * r + c + (a - r) * acc) cs := by
      simp only [evalAccFp, List.foldl_cons]
      congr 1
      have h : (acc * r + c) + (a - r) * acc = acc * a + c := by
        rw [Air.Fp.mul_comm (a - r) acc, Air.Fp.mul_sub,
            Air.Fp.add_assoc, Air.Fp.add_comm c, ← Air.Fp.add_assoc,
            Air.Fp.add_comm (acc * r), Air.Fp.sub_add_cancel]
      exact h.symm
    have hstepR : evalAccFp r acc (c :: cs) = evalAccFp r (acc * r + c) cs := rfl
    rw [hstep, hstepR, evalAccFp_shift a cs (acc * r + c) ((a - r) * acc)]
    have hsplit : (evalAccFp a (acc * r + c) cs + (a - r) * acc * a ^ cs.length) - evalAccFp r (acc * r + c) cs =
        (a - r) * acc * a ^ cs.length + (evalAccFp a (acc * r + c) cs - evalAccFp r (acc * r + c) cs) := by
      rw [← Air.Fp.sub_add_eq_add_sub, Air.Fp.add_comm]
    rw [hsplit, evalAccFp_sub_eq_mul_synQuot a r cs (acc * r + c)]
    have hrhs : evalAccFp a 0 (synQuotFp r acc (c :: cs)) =
        acc * a ^ cs.length + evalAccFp a 0 (synQuotFp r (acc * r + c) cs) := by
      simp only [synQuotFp, evalAccFp, List.foldl_cons, Air.Fp.zero_mul, Air.Fp.zero_add]
      have hsh := evalAccFp_shift a (synQuotFp r (acc * r + c) cs) 0 acc
      dsimp only [evalAccFp] at hsh
      rw [Air.Fp.zero_add, synQuotFp_length] at hsh
      rw [hsh, Air.Fp.add_comm]
    rw [hrhs, Air.Fp.left_distrib, Air.Fp.mul_assoc]

/-- Pairwise distinctness of a list of field elements. -/
def PairwiseNe : List Air.Fp → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, y ≠ x) ∧ PairwiseNe xs

/-- **Pure-Kernel Polynomial Root Bound over `Air.Fp`:**
    If `cs` has length at most the size of a pairwise-distinct set `S` of roots in `Air.Fp`
    and `hornerFp a cs = 0` for every `a ∈ S`, then every coefficient `c ∈ cs` is `0`! -/
theorem hornerFp_all_zero_of_roots :
    ∀ (cs S : List Air.Fp),
      cs.length ≤ S.length →
      PairwiseNe S →
      (∀ a ∈ S, hornerFp a cs = 0) →
      ∀ c ∈ cs, c = 0 := by
  have hmain : ∀ (n : Nat) (cs S : List Air.Fp),
      cs.length = n → cs.length ≤ S.length → PairwiseNe S →
      (∀ a ∈ S, hornerFp a cs = 0) → ∀ c ∈ cs, c = 0 := by
    intro n
    induction n with
    | zero =>
      intro cs _ h0 _ _ _ c hc
      cases cs with
      | nil => cases hc
      | cons _ _ => simp at h0
    | succ m ih =>
      intro cs S hcs hlen hnd hroots
      cases cs with
      | nil => simp at hcs
      | cons c0 rest =>
        cases S with
        | nil => simp at hlen
        | cons r S' =>
          rcases hnd with ⟨hrNotIn, hndS'⟩
          have hrestLen : rest.length = m := by simp at hcs; omega
          have hlen' : rest.length ≤ S'.length := by simp at hlen; omega
          have hrootR : hornerFp r (c0 :: rest) = 0 := hroots r (List.mem_cons_self ..)
          have hc0 : c0 = 0 := by
            cases rest with
            | nil => simpa [hornerFp, Air.Fp.zero_mul, Air.Fp.zero_add] using hrootR
            | cons c1 rest' =>
              let q := synQuotFp r c0 (c1 :: rest')
              have hqLen : q.length = m := by dsimp only [q]; rw [synQuotFp_length]; exact hrestLen
              have hqLe : q.length ≤ S'.length := by omega
              have hqRoots : ∀ a ∈ S', hornerFp a q = 0 := by
                intro a ha
                have hne : a - r ≠ 0 := fun h => hrNotIn a ha (Air.Fp.sub_eq_zero.mp h)
                have hfa := hroots a (List.mem_cons_of_mem _ ha)
                have hfac := evalAccFp_sub_eq_mul_synQuot a r (c1 :: rest') c0
                have hL : evalAccFp a c0 (c1 :: rest') = hornerFp a (c0 :: c1 :: rest') := by
                  simp [hornerFp, evalAccFp, Air.Fp.zero_mul, Air.Fp.zero_add]
                have hR : evalAccFp r c0 (c1 :: rest') = hornerFp r (c0 :: c1 :: rest') := by
                  simp [hornerFp, evalAccFp, Air.Fp.zero_mul, Air.Fp.zero_add]
                rw [hL, hR, hfa, hrootR, Air.Fp.sub_self] at hfac
                rcases Air.Fp.mul_eq_zero.mp hfac.symm with h1 | h2
                · exact absurd h1 hne
                · exact h2
              exact ih q S' hqLen hqLe hndS' hqRoots c0 (List.mem_cons_self ..)
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hc0
          · have hrestRoots : ∀ a ∈ S', hornerFp a rest = 0 := by
              intro a ha
              have := hroots a (List.mem_cons_of_mem _ ha)
              simpa [hornerFp, hc0, Air.Fp.zero_mul, Air.Fp.zero_add] using this
            exact ih rest S' hrestLen hlen' hndS' hrestRoots c hc'
  intro cs S hlen hnd hroots
  exact hmain cs.length cs S rfl hlen hnd hroots

/-- The 84 distinct base-field evaluation points `0, 1, ..., 83 ∈ F_p`. -/
def evalPoints84 : List Air.Fp := (List.range 84).map Air.Fp.ofNat

theorem evalPoints84_length : evalPoints84.length = 84 := by decide

theorem evalPoints84_pairwiseNe : PairwiseNe evalPoints84 := by
  have hgen : ∀ (start len : Nat), start + len < Air.P →
      PairwiseNe ((List.range len).map (fun i => Air.Fp.ofNat (start + i))) := by
    intro start len
    induction len generalizing start with
    | zero => intro _; trivial
    | succ m ih =>
      intro hlt
      rw [mv3_air_range_succ_cons, List.map_cons, List.map_map]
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
  have h := hgen 0 84 (by decide)
  unfold evalPoints84
  simpa only [Nat.zero_add] using h

private theorem pack17_liftFp_eq_zero_iff (x : Air.Fp) :
    pack17 (liftFp x) = 0 ↔ x = 0 := by
  unfold pack17 liftFp
  simp only [Int.zero_mul, Int.add_zero]
  constructor
  · intro h
    apply Air.Fp.ext
    have : x.val = 0 := Int.ofNat.inj h
    exact this
  · intro h; rw [h]; rfl

private theorem ef3_ext {a b : EF3} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) : a = b := by
  cases a; cases b; simp only [EF3.mk.injEq]; exact ⟨h0, h1, h2⟩

private theorem runsTo_det_end {c : Nat} {st : VmState} {ops : Array Opcode}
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

/-! ## Section 5: End-to-End Master Theorem (`Deployed Bytecode → G1Run`) -/

/-- **End-to-End Deployed-Bytecode Soundness Theorem for Shipped `minivm-v3`:**

    Combines:
    1. Exact deployed `miniVmV3_R` (`70 B`) + `miniVmV3_blob1` (`8,967 B`) locked SHA-256 & decoding,
    2. Deployed 40-byte 512-bit SWAR program control checker `mv3ProgCtlCheck_ops`
       (`mv3FnBody_87.extract 28 68`, certified via `cert_mv3_progCtlCheck_iff`),
    3. Deployed `mv3FnOps_83` (`EVAL_AIR`, `1,288 B`, 985 ops, cost `30,384`, constraints `0..61`)
       composed with deployed `mv3DigitLoop_ops` (`mv3FnBody_87.extract 361 431`, `70 B`, 47 ops,
       cost `4,704`, constraints `62..83`),
    4. Pure-kernel 84-point polynomial root bound over `Air.Fp` (`hornerFp_all_zero_of_roots`),
    5. Exact `AIR ⇒ G1` soundness with exact floor-division `SHR2` (`Air.MiniVmG1V3.v3_air_implies_g1_run`).

    **Statement:** If `prog320.extract 0 64` is accepted by deployed `mv3ProgCtlCheck_ops`, and on
    every active row `t : Fin 64` and every base-field challenge `a ∈ {0..83} ⊂ Fp` running
    deployed `mv3FnOps_83` (`EVAL_AIR`) followed by deployed `mv3DigitLoop_ops` produces packed `0`
    (`encodeScriptNum 0`), then `decodeG1Prog prog320` is a valid `G1` program and has an exact
    64-cycle `G1Run` from `decodeState4 stateIn` to `decodeState4 stateOut` with exact floor-division
    `SHR2`! -/
theorem minivmV3_deployed_bytecode_implies_g1_run
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasMiniVmV3Table fn)
    (prog320 stateIn stateOut : ByteArray)
    (hsoSz : stateOut.size = 32) (hsiSz : stateIn.size = 32) (hprogSz : prog320.size = 320)
    (hprogImmC : ∀ k < 32, FpCanon (readU64LEInt prog320 (64 + 8 * k)))
    (hsiC : ∀ k < 4, FpCanon (readU64LEInt stateIn (8 * k)))
    (hsoC : ∀ k < 4, FpCanon (readU64LEInt stateOut (8 * k)))
    (fuelCtl : Nat) (hfuelCtl : fuelCtl ≥ 53)
    (hCtlAccepts :
      let fin := evalOps mv3ProgCtlCheck_ops [prog320.extract 0 64] tx idx cfg fuelCtl
      fin.error = none ∧ fin.stack = [])
    (tr : Fin 64 → Fin 32 → Air.Fp) (dig : Fin 64 → Fin 22 → Air.Fp)
    (hBytecodeAirZero :
      ∀ (t : Fin 64) (a : Air.Fp), a ∈ evalPoints84 →
        ∃ (air62 : EF3),
          RunsTo 30384
            { ops := mv3FnOps_83, ip := 0, codeSep := 0,
              stack := encodeScriptNum (liftFp a).c2 :: encodeScriptNum (liftFp a).c1 :: encodeScriptNum (liftFp a).c0 ::
                       stateOut :: stateIn :: prog320 :: encodeFpVec (dig t) :: encodeFpVec (tr t) ::
                       encodeFpVec (nextRow tr t) :: encodeRowCoord7 t :: [],
              altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := mv3FnOps_83, ip := mv3FnOps_83.size, codeSep := 0,
              stack := encodeScriptNum air62.c2 :: encodeScriptNum air62.c1 :: encodeScriptNum air62.c0 :: [],
              altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } ∧
          RunsTo 4704
            { ops := mv3DigitLoop_ops, ip := 0, codeSep := 0,
              stack := encodeEF3_24 air62 :: encodeFpVec (dig t) ::
                       encodeScriptNum (colsk (liftFp a)).2.2 :: encodeScriptNum (colsk (liftFp a)).2.1 ::
                       encodeScriptNum (colsk (liftFp a)).1 :: [],
              altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := mv3DigitLoop_ops, ip := mv3DigitLoop_ops.size, codeSep := 0,
              stack := encodeScriptNum 0 ::
                       encodeScriptNum (colsk (liftFp a)).2.2 :: encodeScriptNum (colsk (liftFp a)).2.1 ::
                       encodeScriptNum (colsk (liftFp a)).1 :: [],
              altStack := ((((List.finRange 22).map (dig t)).map liftFp).reverse.map (fun x => encodeScriptNum (pack17 x))),
              controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) :
    G1ProgValid (decodeG1Prog prog320) ∧
    ∃ wits : List Air.Fp,
      G1Run (decodeG1Prog prog320) (decodeState4 stateIn) (decodeState4 stateOut) wits := by
  have hctlSz : (prog320.extract 0 64).size = 64 := by
    rw [ba_size_extract prog320 0 64 (by omega)]; omega
  have hctlValid : mv3ProgCtlValid (prog320.extract 0 64) :=
    (cert_mv3_progCtlCheck_iff tx idx cfg hcfg (prog320.extract 0 64) hctlSz [] fuelCtl hfuelCtl).mp hCtlAccepts
  obtain ⟨hProgValid, hCtlWords⟩ := g1ProgValid_of_mv3ProgCtlValid prog320 hprogSz hctlValid
  have hSat : MiniVmV3AirSatisfied tr dig
      (fun k => (decodeG1Prog prog320 k).ctlWord) (fun k => (decodeG1Prog prog320 k).imm)
      (decodeState4 stateIn) (decodeState4 stateOut) := by
    intro t
    have hCtlFun : (fun k : Fin 32 => (decodeG1Prog prog320 k).ctlWord) =
        (fun k : Fin 32 => CashVM.MiniVmV2Spec.readU16LE prog320 (2 * k.val)) := funext hCtlWords
    rw [hCtlFun]
    let cs := Air.MiniVmG1V3.minivmV3AirConstraints t (tr t) (dig t) (nextRow tr t)
                (fun k => CashVM.MiniVmV2Spec.readU16LE prog320 (2 * k.val)) (fun k => (decodeG1Prog prog320 k).imm)
                (decodeState4 stateIn) (decodeState4 stateOut)
    have hRoots : ∀ a ∈ evalPoints84, hornerFp a cs = 0 := by
      intro a ha
      obtain ⟨air62, hRun83, hRunDig⟩ := hBytecodeAirZero t a ha
      have hBridge := minivmV3_deployed_evalAir_digitLoop_ef3_eq_airV3
        t (tr t) (dig t) (nextRow tr t) prog320 stateIn stateOut (liftFp a)
        (liftFp_canon a) hsoSz hsiSz hprogSz hprogImmC hsiC hsoC
      dsimp only at hBridge
      have hStk83 := runsTo_det_end hRun83 (hBridge.1 tx idx cfg fn [] [] 0 [] hcfg htbl rfl)
      simp only [List.cons.injEq] at hStk83
      have hdec : ∀ (u v : Int), encodeScriptNum u = encodeScriptNum v → u = v := fun u v heq => by
        have h := congrArg decodeScriptNum heq
        rw [CashVM.decode_encode_id, CashVM.decode_encode_id] at h
        exact h
      have hair62Eq : air62 = ef3Horner (liftFp a)
          ((minivmV3Air62ConstraintsFp t (tr t) (dig t) (nextRow tr t)
            (fun k => CashVM.MiniVmV2Spec.readU16LE prog320 (2 * k.val)) (fun k => (decodeG1Prog prog320 k).imm)
            (decodeState4 stateIn) (decodeState4 stateOut)).map liftFp) :=
        ef3_ext (hdec _ _ hStk83.2.2.1) (hdec _ _ hStk83.2.1) (hdec _ _ hStk83.1)
      rw [hair62Eq] at hRunDig
      have hStkDig := runsTo_det_end hRunDig (hBridge.2 tx idx cfg fn [] [] 0 [] hcfg htbl rfl)
      simp only [List.cons.injEq] at hStkDig
      have hpk0 : pack17 (ef3Horner (liftFp a) (cs.map liftFp)) = 0 :=
        (hdec _ _ hStkDig.1).symm
      rw [← liftFp_horner] at hpk0
      exact (pack17_liftFp_eq_zero_iff (hornerFp a cs)).mp hpk0
    exact hornerFp_all_zero_of_roots cs evalPoints84
      (by rw [evalPoints84_length, Air.MiniVmG1V3.minivmV3AirConstraints_length]; exact Nat.le_refl 84)
      evalPoints84_pairwiseNe hRoots
  exact ⟨hProgValid, Air.MiniVmG1V3.v3_air_implies_g1_run
    (decodeG1Prog prog320) hProgValid (decodeState4 stateIn) (decodeState4 stateOut) tr dig hSat⟩

end MiniVmV3AirBridge
