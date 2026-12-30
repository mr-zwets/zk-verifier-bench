import CashVM.HoareStep
import CashVM.WhirD13V2Spec
import CashVM.WhirD13V2CertEqMle

/-!
# CashVM.WhirD13V2CertFinalEval

Direct zero-`sorry` Lean 4 bytecode certification of `v2FnBody_104` (`FINAL_EVAL`, 974 B, 807 ops,
0 loops, 0 branches) from shipped `whir-m1-d13-v2/code/blob1.hex`:

- Evaluates a 128-coefficient `F_{p³}` polynomial packed as 128 × 17B-slot Kronecker integers
  (in the exact top-to-bottom stack order `[pack17 c_{127}, ..., pack17 c_0]` emitted by
  `PACK_FP`, fn `103`) at base-field query point `u ∈ F_p`.
- Uses baby-step giant-step (`GH = 16` baby powers `u¹..u¹⁶` via 3 × `MUL_MOD_P_5X` fn `65`,
  `GG = 8` giant Horner groups of 16 terms with 7 × `CANON17` fn `6` and 1 × `UNPK_SK` fn `4`),
  and computes `u¹²⁷ mod P = u¹⁵ · (u¹⁶)⁷` via 1 squaring + 2 × `MUL2_MOD_P` fn `89`.
- Preserves all 128 packed coefficients on the stack below `[u¹²⁷ mod P, e.c0, e.c1, e.c2]`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

/-! ## Section 0: Mathematical Specification (`CashVM.WhirD13V2Spec`) -/

namespace CashVM.WhirD13V2Spec

open CashVM
open CashVM.WhirLayer2
open CashVM.WhirD13Spec

/-- Base-field modular power `u^n mod P` (with `u^0 = 1`). -/
def fpPow (u : Int) : Nat → Int
  | 0 => 1
  | n + 1 => (fpPow u n * u) % P

/-- Evaluate an `F_{p³}` polynomial `∑_{j=0}^{|cs|-1} cs[j] · u^j` in Horner form.
    When `cs = coeffs.reverse = [c_{127}, ..., c_0]` (stack top-to-bottom order from `PACK_FP`),
    this equals `∑_{j=0}^{127} c_{127 - j} · u^j = u^{127} · a_final(u⁻¹)`. -/
def evalPolyEF3 : List EF3 → Int → EF3
  | [], _ => EF3.zero
  | c :: cs, u => EF3.add c (EF3.scale (evalPolyEF3 cs u) u)

/-- Explicit direct power-series sum `∑_{j=0}^{|cs|-1} cs[j] · u^{j + k}` in `F_{p³}`. -/
def sumPolyEF3From (u : Int) : Nat → List EF3 → EF3
  | _, [] => EF3.zero
  | k, c :: cs => EF3.add (EF3.scale c ((u ^ k) % P)) (sumPolyEF3From u (k + 1) cs)

/-- Explicit 128-coefficient polynomial evaluation `∑_{j=0}^{127} coeffs[127 - j] · u^j` in `F_{p³}`. -/
def evalPoly128EF3 (coeffs : List EF3) (u : Int) : EF3 :=
  evalPolyEF3 coeffs.reverse u

/-- Exact `FINAL_EVAL` (`fn 104`) mathematical specification returning
    `(evalPoly128EF3 coeffs u, u^127 mod P)`. -/
def finalEvalSpec (coeffs : List EF3) (u : Int) : EF3 × Int :=
  (evalPoly128EF3 coeffs u, (u ^ 127) % P)

private theorem mul_emod_left_cancel (a b : Int) : ((a % P) * b) % P = (a * b) % P := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem mul_emod_right_cancel (a b : Int) : (a * (b % P)) % P = (a * b) % P := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

theorem fpPow_eq_pow_mod (u : Int) (n : Nat) : fpPow u n = (u ^ n) % P := by
  induction n with
  | zero =>
    unfold fpPow
    have h1 : (1 : Int) % P = 1 := by decide
    simpa [Int.pow_zero] using h1.symm
  | succ m ih =>
    simp only [fpPow, ih, Int.pow_succ]
    exact mul_emod_left_cancel (u ^ m) u

theorem evalPolyEF3_eq_sumPolyEF3From (cs : List EF3) (u : Int) :
    evalPolyEF3 cs u = sumPolyEF3From u 0 cs := by
  have hgen : ∀ (k : Nat) (l : List EF3),
      EF3.scale (evalPolyEF3 l u) ((u ^ k) % P) = sumPolyEF3From u k l := by
    intro k l
    induction l generalizing k with
    | nil =>
      simp [evalPolyEF3, sumPolyEF3From, EF3.scale, EF3.zero, fMul]
    | cons c tl ih =>
      simp only [evalPolyEF3, sumPolyEF3From]
      have hdist : ∀ (a b : EF3) (s : Int),
          EF3.scale (EF3.add a b) s = EF3.add (EF3.scale a s) (EF3.scale b s) := by
        intro a b s
        unfold EF3.scale EF3.add fMul fAdd
        congr 1 <;> (rw [mul_emod_left_cancel, Int.add_mul, Int.add_emod])
      rw [hdist]
      congr 1
      have hsc2 : EF3.scale (EF3.scale (evalPolyEF3 tl u) u) ((u ^ k) % P) =
          EF3.scale (evalPolyEF3 tl u) ((u ^ (k + 1)) % P) := by
        unfold EF3.scale fMul
        have hstep : ∀ z : Int, ((z * u) % P * ((u ^ k) % P)) % P = (z * ((u ^ (k + 1)) % P)) % P := fun z => by
          rw [mul_emod_left_cancel, mul_emod_right_cancel, mul_emod_right_cancel,
              Int.mul_assoc, Int.pow_succ, Int.mul_comm (u ^ k) u]
        simp only [hstep]
      rw [hsc2, ih (k + 1)]
  have h0 := hgen 0 cs
  have h1 : (u ^ 0) % P = 1 := by simp [Int.pow_zero]; decide
  rw [h1] at h0
  rw [← h0]
  cases cs with
  | nil => simp [evalPolyEF3, EF3.scale, EF3.zero, fMul]
  | cons c tl =>
    simp only [evalPolyEF3, EF3.scale, EF3.add, fMul, fAdd, Int.mul_one, Int.emod_emod]

theorem packFpSpec_eq_map_reverse (fp : ByteArray) :
    packFpSpec fp = (decodeEF3List fp 128).reverse.map pack17 := by
  have hgen : ∀ n : Nat, packFpSlice fp 0 n = (decodeEF3List fp n).reverse.map pack17 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [packFpSlice, decodeEF3List, List.reverse_append, List.reverse_cons,
                 List.reverse_nil, List.nil_append, List.singleton_append,
                 List.map_cons, Nat.zero_add, ih]
  exact hgen 128

end CashVM.WhirD13V2Spec

/-! ## Section 1: Programmatic Opcodes & Chunked Bytecode Decoding (`v2FnBody_104`) -/

namespace CashVM.WhirD13V2Cert

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes
open CashVM.WhirD13V2Spec

/-- Canonical minimal opcode pushing positive small integer `n ∈ [1..255]`. -/
private def pushPosNat (n : Nat) : Opcode :=
  if n ≤ 16 then .opSmallInt n
  else if n < 128 then .push (.direct 1) (ByteArray.mk #[UInt8.ofNat n])
  else .push (.direct 2) (ByteArray.mk #[UInt8.ofNat (n % 256), UInt8.ofNat (n / 256)])

/-- Single 6-op baby-step MAC: `PUSH cDepth, PICK, PUSH uDepth, PICK, MUL, ADD`. -/
private def fn104_macOps (cDepth uDepth : Nat) : Array Opcode :=
  #[pushPosNat cDepth, .opPick, pushPosNat uDepth, .opPick, .opMul, .opAdd]

/-- `k` consecutive baby-step MACs starting at `j` with base coefficient depth `baseDepth`. -/
private def fn104_macRange (baseDepth : Nat) : Nat → Nat → Array Opcode
  | _, 0 => #[]
  | j, k + 1 => fn104_macOps (baseDepth + j) (18 - j) ++ fn104_macRange baseDepth (j + 1) k

/-- Prefix (8 ops): build `u^1 .. u^16` via `DUP`, 3 × `MUL_MOD_P_5X` (`fn 65`), `DROP`. -/
private def fn104_preOps : Array Opcode :=
  #[.opDup,
    .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke,
    .opDrop]

/-- Initial group `g = 7` (94 ops): `PUSH 128, PICK`, 15 baby-step MACs, `CANON17` (`fn 6`). -/
private def fn104_group7Ops : Array Opcode :=
  #[pushPosNat 128, .opPick] ++ fn104_macRange 129 1 15 ++ #[.opSmallInt 6, .opInvoke]

/-- Giant Horner group `g ∈ {0..6}` (97 ops): `OVER, MUL, PICK c_{16g}, ADD`, 15 baby-step MACs,
    followed by `CANON17` (`fn 6`, `g > 0`) or `UNPK_SK` (`fn 4`, `g = 0`). -/
private def fn104_groupOps (g : Nat) : Array Opcode :=
  #[.opOver, .opMul, pushPosNat (17 + 16 * g), .opPick, .opAdd] ++
  fn104_macRange (17 + 16 * g) 1 15 ++
  #[.opSmallInt (if g > 0 then 6 else 4), .opInvoke]

/-- Suffix (26 ops): stash `e2,e1,e0`, compute `u^127 = u^15 * u^16 * (u^32)^3`, drop `u^1..u^14`, restore. -/
private def fn104_sufOps : Array Opcode :=
  #[.opToAltStack, .opToAltStack, .opToAltStack,
    .opDup, .opDup, .opMul, .push (.direct 9) pGoldilocksBytes, .opMod,
    .opDup, .opDup,
    .push (.direct 1) (ByteArray.mk #[0x59]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x59]), .opInvoke,
    .opToAltStack,
    .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop,
    .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack]

/-- Complete 807-opcode decoded body of `v2FnBody_104` (`FINAL_EVAL`). -/
def v2FnOps_104 : Array Opcode :=
  fn104_preOps ++ fn104_group7Ops ++
  fn104_groupOps 6 ++ fn104_groupOps 5 ++ fn104_groupOps 4 ++
  fn104_groupOps 3 ++ fn104_groupOps 2 ++ fn104_groupOps 1 ++ fn104_groupOps 0 ++
  fn104_sufOps

private def fn104_b0 : List UInt8 :=
  [0x76, 0x01, 0x41, 0x8a, 0x01, 0x41, 0x8a, 0x01, 0x41, 0x8a, 0x75]
private def fn104_b1 : List UInt8 :=
  [0x02, 0x80, 0x00, 0x79, 0x02, 0x82, 0x00, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x02, 0x83, 0x00, 0x79, 0x60, 0x79, 0x95, 0x93, 0x02, 0x84, 0x00, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x02, 0x85, 0x00, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x02, 0x86, 0x00, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x02, 0x87, 0x00, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x02, 0x88, 0x00, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x02, 0x89, 0x00, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x02, 0x8a, 0x00, 0x79, 0x59, 0x79, 0x95, 0x93, 0x02, 0x8b, 0x00, 0x79, 0x58, 0x79, 0x95, 0x93, 0x02, 0x8c, 0x00, 0x79, 0x57, 0x79, 0x95, 0x93, 0x02, 0x8d, 0x00, 0x79, 0x56, 0x79, 0x95, 0x93, 0x02, 0x8e, 0x00, 0x79, 0x55, 0x79, 0x95, 0x93, 0x02, 0x8f, 0x00, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x90, 0x00, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def fn104_b2 : List UInt8 :=
  [0x78, 0x95, 0x01, 0x71, 0x79, 0x93, 0x01, 0x72, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x73, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x74, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x75, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x76, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x77, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x78, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x79, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x7a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x7b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x7c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x7d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x7e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x7f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x80, 0x00, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def fn104_b3 : List UInt8 :=
  [0x78, 0x95, 0x01, 0x61, 0x79, 0x93, 0x01, 0x62, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x63, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x64, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x65, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x66, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x67, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x68, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x69, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x6a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x6b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x6c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x6d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x6e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x6f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x70, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def fn104_b4 : List UInt8 :=
  [0x78, 0x95, 0x01, 0x51, 0x79, 0x93, 0x01, 0x52, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x53, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x54, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x55, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x56, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x57, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x58, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x59, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x5a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x5b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x5c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x5d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x5e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x5f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x60, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def fn104_b5 : List UInt8 :=
  [0x78, 0x95, 0x01, 0x41, 0x79, 0x93, 0x01, 0x42, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x43, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x44, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x45, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x46, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x47, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x48, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x49, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x4a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x4b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x4c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x4d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x4e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x4f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x50, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def fn104_b6 : List UInt8 :=
  [0x78, 0x95, 0x01, 0x31, 0x79, 0x93, 0x01, 0x32, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x33, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x34, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x35, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x36, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x37, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x38, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x39, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x3a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x3b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x3c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x3d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x3e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x3f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x40, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def fn104_b7 : List UInt8 :=
  [0x78, 0x95, 0x01, 0x21, 0x79, 0x93, 0x01, 0x22, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x23, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x24, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x25, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x26, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x27, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x28, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x29, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x2a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x2b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x2c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x2d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x2e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x2f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x30, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def fn104_b8 : List UInt8 :=
  [0x78, 0x95, 0x01, 0x11, 0x79, 0x93, 0x01, 0x12, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x13, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x14, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x15, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x16, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x17, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x18, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x19, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x1a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x1b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x1c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x1d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x1e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x1f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x20, 0x79, 0x53, 0x79, 0x95, 0x93, 0x54, 0x8a]
private def fn104_b9 : List UInt8 :=
  [0x6b, 0x6b, 0x6b, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x01, 0x59, 0x8a, 0x01, 0x59, 0x8a, 0x6b, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x6c]

private def fn104_bChunks : List (List UInt8) :=
  [fn104_b0, fn104_b1, fn104_b2, fn104_b3, fn104_b4, fn104_b5, fn104_b6, fn104_b7, fn104_b8, fn104_b9]

private def fn104_oChunks : List (Array Opcode) :=
  [fn104_preOps, fn104_group7Ops,
   fn104_groupOps 6, fn104_groupOps 5, fn104_groupOps 4,
   fn104_groupOps 3, fn104_groupOps 2, fn104_groupOps 1, fn104_groupOps 0,
   fn104_sufOps]

private theorem validOpEncoding_pushPosNat (n : Nat) (hn : 1 ≤ n) :
    validOpEncoding (pushPosNat n) = true := by
  unfold pushPosNat
  split
  · rename_i h16
    simp [validOpEncoding, hn, h16]
  · split
    · rfl
    · rfl

private theorem array_all_append {α : Type} (p : α → Bool) (a b : Array α)
    (ha : a.all p = true) (hb : b.all p = true) : (a ++ b).all p = true := by
  rw [Array.all_eq_true] at ha hb ⊢
  intro i hi
  by_cases h : i < a.size
  · rw [Array.getElem_append_left h]; exact ha i h
  · rw [Array.getElem_append_right (by omega)]; exact hb (i - a.size) (by rw [Array.size_append] at hi; omega)

private theorem validOpEncoding_macOps (cDepth uDepth : Nat) (hc : 1 ≤ cDepth) (hu : 1 ≤ uDepth) :
    (fn104_macOps cDepth uDepth).all validOpEncoding = true := by
  rw [Array.all_eq_true]
  intro i hi
  have hsz : (fn104_macOps cDepth uDepth).size = 6 := rfl
  have hc6 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hc6 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact validOpEncoding_pushPosNat cDepth hc
  · rfl
  · exact validOpEncoding_pushPosNat uDepth hu
  · rfl
  · rfl
  · rfl

private theorem validOpEncoding_macRange (baseDepth j k : Nat) (hb : 1 ≤ baseDepth) (hj : j + k ≤ 18) :
    (fn104_macRange baseDepth j k).all validOpEncoding = true := by
  induction k generalizing j with
  | zero => unfold fn104_macRange; exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
  | succ m ih =>
    unfold fn104_macRange
    exact array_all_append _ _ _
      (validOpEncoding_macOps (baseDepth + j) (18 - j) (by omega) (by omega))
      (ih (j + 1) (by omega))

private theorem validOpEncoding_group7Ops : fn104_group7Ops.all validOpEncoding = true := by
  unfold fn104_group7Ops
  apply array_all_append _ _ _
  · apply array_all_append _ _ _
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact validOpEncoding_macRange 129 1 15 (by omega) (by omega)
  · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)

private theorem validOpEncoding_groupOps (g : Nat) : (fn104_groupOps g).all validOpEncoding = true := by
  unfold fn104_groupOps
  apply array_all_append _ _ _
  · apply array_all_append _ _ _
    · rw [Array.all_eq_true]
      intro i hi
      have hsz : (#[.opOver, .opMul, pushPosNat (17 + 16 * g), .opPick, .opAdd] : Array Opcode).size = 5 := rfl
      have hc5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases hc5 with rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · exact validOpEncoding_pushPosNat (17 + 16 * g) (by omega)
      · rfl
      · rfl
    · exact validOpEncoding_macRange (17 + 16 * g) 1 15 (by omega) (by omega)
  · by_cases hg : g > 0 <;> simp [hg] <;> decide

private def encPosNatBytes (n : Nat) : List UInt8 :=
  if n ≤ 16 then [UInt8.ofNat (80 + n)]
  else if n < 128 then [0x01, UInt8.ofNat n]
  else [0x02, UInt8.ofNat (n % 256), UInt8.ofNat (n / 256)]

private def encMacOpsBytes (cDepth uDepth : Nat) : List UInt8 :=
  encPosNatBytes cDepth ++ [0x79] ++ encPosNatBytes uDepth ++ [0x79, 0x95, 0x93]

private def encMacRangeBytes (baseDepth : Nat) : Nat → Nat → List UInt8
  | _, 0 => []
  | j, k + 1 => encMacOpsBytes (baseDepth + j) (18 - j) ++ encMacRangeBytes baseDepth (j + 1) k

private def encGroup7Bytes : List UInt8 :=
  encPosNatBytes 128 ++ [0x79] ++ encMacRangeBytes 129 1 15 ++ [0x56, 0x8a]

private def encGroupBytes (g : Nat) : List UInt8 :=
  [0x78, 0x95] ++ encPosNatBytes (17 + 16 * g) ++ [0x79, 0x93] ++
  encMacRangeBytes (17 + 16 * g) 1 15 ++ [if g > 0 then 0x56 else 0x54, 0x8a]

private theorem encodeOpcode_pushPosNat (n : Nat) :
    (encodeOpcode (pushPosNat n)).data.toList = encPosNatBytes n := by
  unfold pushPosNat encPosNatBytes
  split
  · rfl
  · split
    · simp only [encodeOpcode, ba_data_append, Array.toList_append]; rfl
    · simp only [encodeOpcode, ba_data_append, Array.toList_append]; rfl

private theorem encodeOps_append (a b : Array Opcode) :
    ((a ++ b).toList.map (fun o => (encodeOpcode o).data.toList)).flatten =
    (a.toList.map (fun o => (encodeOpcode o).data.toList)).flatten ++
    (b.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
  simp only [Array.toList_append, List.map_append, List.flatten_append]

private theorem encodeOps_macOps (cDepth uDepth : Nat) :
    ((fn104_macOps cDepth uDepth).toList.map (fun o => (encodeOpcode o).data.toList)).flatten =
    encMacOpsBytes cDepth uDepth := by
  simp only [fn104_macOps, encMacOpsBytes, List.map_cons, List.map_nil,
             List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
             encodeOpcode_pushPosNat]
  rfl

private theorem encodeOps_macRange (baseDepth j k : Nat) :
    ((fn104_macRange baseDepth j k).toList.map (fun o => (encodeOpcode o).data.toList)).flatten =
    encMacRangeBytes baseDepth j k := by
  induction k generalizing j with
  | zero => rfl
  | succ m ih =>
    simp only [fn104_macRange, encMacRangeBytes, encodeOps_append, encodeOps_macOps, ih]

private theorem encodeOps_group7Ops :
    (fn104_group7Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten =
    encGroup7Bytes := by
  simp only [fn104_group7Ops, encGroup7Bytes, encodeOps_append, encodeOps_macRange]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
             List.append_nil, List.append_assoc, encodeOpcode_pushPosNat]
  rfl

private theorem encodeOps_groupOps (g : Nat) :
    ((fn104_groupOps g).toList.map (fun o => (encodeOpcode o).data.toList)).flatten =
    encGroupBytes g := by
  simp only [fn104_groupOps, encGroupBytes, encodeOps_append, encodeOps_macRange]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
             List.append_nil, List.append_assoc, encodeOpcode_pushPosNat]
  by_cases hg : g > 0 <;> simp [hg, encodeOpcode]

set_option maxRecDepth 20000 in
theorem decode_v2FnBody_104 : decodeBytecode v2FnBody_104 = some v2FnOps_104 := by
  apply decode_of_chunks_eq v2FnBody_104 v2FnOps_104 fn104_bChunks fn104_oChunks
  · rfl
  · simp only [v2FnOps_104, fn104_oChunks, Array.toList_append,
               List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
               List.append_nil, List.append_assoc]
  · refine ⟨rfl, ?_⟩
    intro i h1 h2
    have hi : i < 10 := h1
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · change fn104_b1 = (fn104_group7Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten
      rw [encodeOps_group7Ops]; rfl
    · change fn104_b2 = ((fn104_groupOps 6).toList.map (fun o => (encodeOpcode o).data.toList)).flatten
      rw [encodeOps_groupOps 6]; rfl
    · change fn104_b3 = ((fn104_groupOps 5).toList.map (fun o => (encodeOpcode o).data.toList)).flatten
      rw [encodeOps_groupOps 5]; rfl
    · change fn104_b4 = ((fn104_groupOps 4).toList.map (fun o => (encodeOpcode o).data.toList)).flatten
      rw [encodeOps_groupOps 4]; rfl
    · change fn104_b5 = ((fn104_groupOps 3).toList.map (fun o => (encodeOpcode o).data.toList)).flatten
      rw [encodeOps_groupOps 3]; rfl
    · change fn104_b6 = ((fn104_groupOps 2).toList.map (fun o => (encodeOpcode o).data.toList)).flatten
      rw [encodeOps_groupOps 2]; rfl
    · change fn104_b7 = ((fn104_groupOps 1).toList.map (fun o => (encodeOpcode o).data.toList)).flatten
      rw [encodeOps_groupOps 1]; rfl
    · change fn104_b8 = ((fn104_groupOps 0).toList.map (fun o => (encodeOpcode o).data.toList)).flatten
      rw [encodeOps_groupOps 0]; rfl
    · rfl
  · intro o ho
    simp only [fn104_oChunks, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact validOpEncoding_group7Ops
    · exact validOpEncoding_groupOps 6
    · exact validOpEncoding_groupOps 5
    · exact validOpEncoding_groupOps 4
    · exact validOpEncoding_groupOps 3
    · exact validOpEncoding_groupOps 2
    · exact validOpEncoding_groupOps 1
    · exact validOpEncoding_groupOps 0
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)

theorem v2FnLookup_104 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x68]) = some v2FnBody_104 := rfl

/-! ## Section 2: `SliceAt` & `rt_pushPosNat` Combinators -/

private def SliceAt (ops sub : Array Opcode) (base : Nat) : Prop :=
  ∃ hle : base + sub.size ≤ ops.size,
    ∀ (i : Nat) (hi : i < sub.size), ops[base + i]'(by omega) = sub[i]'hi

private theorem SliceAt.self (ops : Array Opcode) : SliceAt ops ops 0 :=
  ⟨by omega, fun i hi => by simp⟩

private theorem SliceAt.left {ops a b : Array Opcode} {base : Nat}
    (h : SliceAt ops (a ++ b) base) : SliceAt ops a base := by
  rcases h with ⟨hle, hget⟩
  refine ⟨by rw [Array.size_append] at hle; omega, fun i hi => ?_⟩
  have h1 := hget i (by rw [Array.size_append]; omega)
  rw [Array.getElem_append_left hi] at h1
  exact h1

private theorem SliceAt.right {ops a b : Array Opcode} {base : Nat}
    (h : SliceAt ops (a ++ b) base) : SliceAt ops b (base + a.size) := by
  rcases h with ⟨hle, hget⟩
  have hle' : base + a.size + b.size ≤ ops.size := by rw [Array.size_append] at hle; omega
  refine ⟨hle', fun i hi => ?_⟩
  have h1 := hget (a.size + i) (by rw [Array.size_append]; omega)
  have h2 : (a ++ b)[a.size + i]'(by rw [Array.size_append]; omega) = b[i]'hi := by
    rw [Array.getElem_append_right (Nat.le_add_right a.size i)]
    congr 1; omega
  rw [h2] at h1
  have hidx : base + a.size + i = base + (a.size + i) := by omega
  simpa only [hidx] using h1

private theorem SliceAt.get {ops sub : Array Opcode} {base i : Nat}
    (h : SliceAt ops sub base) (hi : i < sub.size) :
    ops[base + i]'(by have := h.1; omega) = sub[i]'hi :=
  h.2 i hi

private theorem encodeNatLE_lt256 (n : Nat) (hn1 : 1 ≤ n) (hn2 : n < 256) :
    encodeNatLE n = [UInt8.ofNat n] := by
  have hne : n ≠ 0 := by omega
  have hdiv : n / 256 = 0 := Nat.div_eq_of_lt hn2
  have hmod : n % 256 = n := Nat.mod_eq_of_lt hn2
  rw [encodeNatLE.eq_def]
  simp only [hne, ↓reduceDIte, hmod, hdiv]
  rw [encodeNatLE.eq_def]
  simp

private theorem encodeScriptNum_of_lt128 (n : Nat) (hn1 : 1 ≤ n) (hn2 : n < 128) :
    encodeScriptNum (Int.ofNat n) = ByteArray.mk #[UInt8.ofNat n] := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [encodeScriptNum, encodeScriptNumBytes]
    rw [encodeNatLE_lt256 (m + 1) (by omega) (by omega)]
    unfold attachSign
    have hlt : ¬ ((UInt8.ofNat (m + 1)).toNat ≥ 128) := by
      have : (UInt8.ofNat (m + 1)).toNat = (m + 1) % 256 := rfl
      omega
    rw [ite_eq_right hlt]; rfl

private theorem encodeScriptNum_of_ge128 (n : Nat) (hn1 : 128 ≤ n) (hn2 : n < 256) :
    encodeScriptNum (Int.ofNat n) = ByteArray.mk #[UInt8.ofNat n, 0x00] := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [encodeScriptNum, encodeScriptNumBytes]
    rw [encodeNatLE_lt256 (m + 1) (by omega) (by omega)]
    unfold attachSign
    have hge : (UInt8.ofNat (m + 1)).toNat ≥ 128 := by
      have : (UInt8.ofNat (m + 1)).toNat = (m + 1) % 256 := rfl
      omega
    rw [ite_eq_left hge]; rfl

private theorem rt_pushPosNat {ops ip cs sk alt ctrl fn tx idx cfg c stEnd}
    (n : Nat) (hn1 : 1 ≤ n) (hn2 : n ≤ 200)
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = pushPosNat n)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs,
                        stack := encodeScriptNum (Int.ofNat n) :: sk,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := sk, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd := by
  by_cases h16 : n ≤ 16
  · have hop' : ops[ip]'hip = .opSmallInt n := by simpa [pushPosNat, h16] using hop
    exact rt_smallInt n hact hip hop' hnext
  · by_cases h128 : n < 128
    · have hop' : ops[ip]'hip = .push (.direct 1) (ByteArray.mk #[UInt8.ofNat n]) := by
        simpa [pushPosNat, h16, h128] using hop
      have hmin : isMinimalPush (.direct 1) (ByteArray.mk #[UInt8.ofNat n]) = true := by
        unfold isMinimalPush
        have hto : (UInt8.ofNat n).toNat = n := by
          have : (UInt8.ofNat n).toNat = n % 256 := rfl
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have hne81 : (UInt8.ofNat n != 0x81) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro heq
          have := congrArg UInt8.toNat heq
          rw [hto] at this
          have h129 : (0x81 : UInt8).toNat = 129 := rfl
          omega
        have hgt16 : ¬ ((UInt8.ofNat n ≥ 1) ∧ (UInt8.ofNat n ≤ 16)) := by
          intro ⟨_, hle⟩
          have : (UInt8.ofNat n).toNat ≤ (16 : UInt8).toNat := hle
          rw [hto] at this
          have h16v : (16 : UInt8).toNat = 16 := rfl
          omega
        have hltb : (decide (UInt8.ofNat n ≥ 1) && decide (UInt8.ofNat n ≤ 16)) = false := by
          by_cases ha : UInt8.ofNat n ≥ 1 <;> by_cases hb : UInt8.ofNat n ≤ 16 <;> simp_all
        simp [hne81, hltb]
      have henc := encodeScriptNum_of_lt128 n hn1 h128
      exact rt_push (.direct 1) (ByteArray.mk #[UInt8.ofNat n]) hcfg hact hip hop' hmin (by simp) (by rw [← henc]; exact hnext)
    · have hmod : n % 256 = n := Nat.mod_eq_of_lt (by omega)
      have hdiv : n / 256 = 0 := Nat.div_eq_of_lt (by omega)
      have hop' : ops[ip]'hip = .push (.direct 2) (ByteArray.mk #[UInt8.ofNat n, 0x00]) := by
        simpa [pushPosNat, h16, h128, hmod, hdiv] using hop
      have hmin : isMinimalPush (.direct 2) (ByteArray.mk #[UInt8.ofNat n, 0x00]) = true := by
        unfold isMinimalPush; rfl
      have henc := encodeScriptNum_of_ge128 n (by omega) (by omega)
      exact rt_push (.direct 2) (ByteArray.mk #[UInt8.ofNat n, 0x00]) hcfg hact hip hop' hmin (by simp) (by rw [← henc]; exact hnext)

/-! ## Section 3: Pure Algebra for `EF3`, `fpPow`, `evalPolyEF3`, and `PackedRep` -/

private theorem fpCanon_emod (x : Int) : FpCanon (x % P) :=
  ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩

private theorem fpPow_canon (u : Int) (n : Nat) : FpCanon (fpPow u n) := by
  cases n with
  | zero => exact ⟨by unfold fpPow; decide, by unfold fpPow; decide⟩
  | succ _ => exact fpCanon_emod _

private theorem fpPow_one (u : Int) (hu : FpCanon u) : fpPow u 1 = u := by
  simp only [fpPow, Int.one_mul]
  exact Int.emod_eq_of_lt hu.1 hu.2

private theorem int_pow_add (u : Int) (a b : Nat) : u ^ (a + b) = u ^ a * u ^ b := by
  induction b with
  | zero => simp [Int.pow_zero]
  | succ m ih => rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

private theorem fpPow_add (u : Int) (a b : Nat) :
    (fpPow u a * fpPow u b) % P = fpPow u (a + b) := by
  rw [fpPow_eq_pow_mod, fpPow_eq_pow_mod, fpPow_eq_pow_mod, int_pow_add]
  rw [Int.mul_emod, Int.emod_emod, Int.emod_emod, ← Int.mul_emod]

private theorem fitsNum_fpMul_local {a b : Int} (ha : FpCanon a) (hb : FpCanon b) :
    FitsNum (a * b) := by
  apply fitsNum_of_nonneg_lt (bound := P * P) (Int.mul_nonneg ha.1 hb.1) _ (by decide)
  have h1 : a * b ≤ (P - 1) * b := Int.mul_le_mul_of_nonneg_right (by have := ha.2; omega) hb.1
  have h2 : (P - 1) * b ≤ (P - 1) * (P - 1) := Int.mul_le_mul_of_nonneg_left (by have := hb.2; omega) (by decide)
  have h3 : (P - 1) * (P - 1) < P * P := by decide
  omega

private theorem ef3_add_canonical (a b : EF3) : (EF3.add a b).canonical :=
  ⟨fpCanon_emod _, fpCanon_emod _, fpCanon_emod _⟩

private theorem evalPolyEF3_canonical (cs : List EF3) (u : Int) : (evalPolyEF3 cs u).canonical := by
  cases cs with
  | nil =>
    simp only [evalPolyEF3, EF3.zero, EF3.canonical, FpCanon]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  | cons _ _ => exact ef3_add_canonical _ _

private theorem add_emod_left_cancel (a b : Int) : ((a % P) + b) % P = (a + b) % P := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem add_emod_right_cancel (a b : Int) : (a + (b % P)) % P = (a + b) % P := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem mul_emod_left_cancel' (a b : Int) : ((a % P) * b) % P = (a * b) % P := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem mul_emod_right_cancel' (a b : Int) : (a * (b % P)) % P = (a * b) % P := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem ef3_add_assoc (a b c : EF3) :
    EF3.add (EF3.add a b) c = EF3.add a (EF3.add b c) := by
  unfold EF3.add fAdd
  congr 1 <;> (dsimp only; rw [add_emod_left_cancel, add_emod_right_cancel, Int.add_assoc])

private theorem ef3_add_comm (a b : EF3) : EF3.add a b = EF3.add b a := by
  unfold EF3.add fAdd
  congr 1 <;> rw [Int.add_comm]

private theorem ef3_add_zero (a : EF3) (ha : a.canonical) : EF3.add a EF3.zero = a := by
  cases a with | mk c0 c1 c2 =>
  unfold EF3.add EF3.zero fAdd
  simp only [Int.add_zero]
  rw [Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2]

private theorem ef3_zero_add (a : EF3) (ha : a.canonical) : EF3.add EF3.zero a = a := by
  rw [ef3_add_comm]; exact ef3_add_zero a ha

private theorem ef3_scale_zero (s : Int) : EF3.scale EF3.zero s = EF3.zero := by
  simp [EF3.scale, EF3.zero, fMul]

private theorem ef3_scale_one (a : EF3) (ha : a.canonical) : EF3.scale a 1 = a := by
  cases a with | mk c0 c1 c2 =>
  unfold EF3.scale fMul
  simp only [Int.mul_one]
  rw [Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2]

private theorem ef3_scale_add (a b : EF3) (s : Int) :
    EF3.scale (EF3.add a b) s = EF3.add (EF3.scale a s) (EF3.scale b s) := by
  unfold EF3.scale EF3.add fMul fAdd
  congr 1 <;> (dsimp only; rw [mul_emod_left_cancel', Int.add_mul, Int.add_emod])

private theorem ef3_scale_scale (a : EF3) (x y : Int) :
    EF3.scale (EF3.scale a x) y = EF3.scale a ((x * y) % P) := by
  unfold EF3.scale fMul
  have h1 : ∀ z : Int, ((z * x) % P * y) % P = (z * ((x * y) % P)) % P := fun z => by
    rw [mul_emod_left_cancel', mul_emod_right_cancel', Int.mul_assoc]
  simp only [h1]

private theorem evalPolyEF3_append (xs ys : List EF3) (u : Int) :
    evalPolyEF3 (xs ++ ys) u = EF3.add (evalPolyEF3 xs u) (EF3.scale (evalPolyEF3 ys u) (fpPow u xs.length)) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, List.length_nil, fpPow, evalPolyEF3]
    rw [ef3_scale_one _ (evalPolyEF3_canonical ys u), ef3_zero_add _ (evalPolyEF3_canonical ys u)]
  | cons a as ih =>
    simp only [List.cons_append, List.length_cons, evalPolyEF3]
    rw [ih, ef3_scale_add, ← ef3_add_assoc, ef3_scale_scale]
    rfl

private def macAccum (s : List EF3) (base j : Nat) : Nat → Int → EF3 → EF3
  | 0, _, acc => acc
  | k + 1, u, acc =>
    macAccum s base (j + 1) k u (EF3.add acc (EF3.scale (s.getD (base + j) EF3.zero) (fpPow u j)))

private def polySumFrom (s : List EF3) (base j : Nat) : Nat → Int → EF3
  | 0, _ => EF3.zero
  | k + 1, u =>
    EF3.add (EF3.scale (s.getD (base + j) EF3.zero) (fpPow u j)) (polySumFrom s base (j + 1) k u)

private theorem macAccum_eq_add_polySumFrom (s : List EF3) (base j k : Nat) (u : Int) (acc : EF3)
    (hacc : acc.canonical) :
    macAccum s base j k u acc = EF3.add acc (polySumFrom s base j k u) := by
  induction k generalizing j acc with
  | zero => simp [macAccum, polySumFrom, ef3_add_zero acc hacc]
  | succ m ih =>
    simp only [macAccum, polySumFrom]
    rw [ih (j + 1) _ (ef3_add_canonical _ _), ef3_add_assoc]

private theorem polySumFrom_eq_scale_evalPoly (s : List EF3) (base j k : Nat) (u : Int)
    (hb : base + j + k ≤ s.length) :
    polySumFrom s base j k u = EF3.scale (evalPolyEF3 ((s.drop (base + j)).take k) u) (fpPow u j) := by
  induction k generalizing j with
  | zero => simp [polySumFrom, evalPolyEF3, ef3_scale_zero]
  | succ m ih =>
    have hlt : base + j < s.length := by omega
    have hdrop : (s.drop (base + j)).take (m + 1) =
        s.getD (base + j) EF3.zero :: (s.drop (base + (j + 1))).take m := by
      have h1 : s.drop (base + j) = s[base + j]'hlt :: s.drop (base + j + 1) :=
        List.drop_eq_getElem_cons hlt
      have h2 : s.getD (base + j) EF3.zero = s[base + j]'hlt := by simp [List.getD, hlt]
      have h3 : base + j + 1 = base + (j + 1) := by omega
      rw [h1, h2, h3, List.take_succ_cons]
    simp only [polySumFrom, hdrop, evalPolyEF3]
    rw [ef3_scale_add, ef3_scale_scale]
    have hcomm : (u * fpPow u j) % P = fpPow u (j + 1) := by
      simp only [fpPow, Int.mul_comm u]
    rw [hcomm, ih (j + 1) (by omega)]

private theorem macAccum_group7_eq (s : List EF3) (u : Int) (hlen : s.length = 128)
    (hu : FpCanon u) (h112 : (s.getD 112 EF3.zero).canonical) :
    macAccum s 112 1 15 u (s.getD 112 EF3.zero) = evalPolyEF3 (s.drop 112) u := by
  rw [macAccum_eq_add_polySumFrom s 112 1 15 u _ h112]
  rw [polySumFrom_eq_scale_evalPoly s 112 1 15 u (by omega)]
  rw [fpPow_one u hu]
  have htake : (s.drop 113).take 15 = s.drop 113 :=
    List.take_of_length_le (by simp [hlen])
  have hdrop : s.drop 112 = s.getD 112 EF3.zero :: s.drop 113 := by
    have hlt : 112 < s.length := by omega
    have h1 := List.drop_eq_getElem_cons hlt
    have h2 : s.getD 112 EF3.zero = s[112]'hlt := by simp [List.getD, hlt]
    rw [h2]; exact h1
  rw [htake, hdrop, evalPolyEF3]

private theorem macAccum_group_eq (s : List EF3) (g : Nat) (u : Int) (hlen : s.length = 128)
    (hg : g < 7) (hu : FpCanon u) :
    macAccum s (16 * g) 1 15 u
      (EF3.add (EF3.scale (evalPolyEF3 (s.drop (16 * (g + 1))) u) (fpPow u 16))
               (s.getD (16 * g) EF3.zero)) =
    evalPolyEF3 (s.drop (16 * g)) u := by
  rw [macAccum_eq_add_polySumFrom s (16 * g) 1 15 u _ (ef3_add_canonical _ _)]
  rw [polySumFrom_eq_scale_evalPoly s (16 * g) 1 15 u (by omega)]
  rw [fpPow_one u hu]
  rw [ef3_add_assoc, ef3_add_comm (EF3.scale _ _)]
  have htake16 : (s.drop (16 * g)).take 16 =
      s.getD (16 * g) EF3.zero :: (s.drop (16 * g + 1)).take 15 := by
    have hlt : 16 * g < s.length := by omega
    have h1 := List.drop_eq_getElem_cons hlt
    have h2 : s.getD (16 * g) EF3.zero = s[16 * g]'hlt := by simp [List.getD, hlt]
    rw [h1, h2, List.take_succ_cons]
  have hlen16 : ((s.drop (16 * g)).take 16).length = 16 := by simp [hlen]; omega
  have hsplit : s.drop (16 * g) = (s.drop (16 * g)).take 16 ++ s.drop (16 * (g + 1)) := by
    have h1 := (List.take_append_drop 16 (s.drop (16 * g))).symm
    rw [List.drop_drop] at h1
    have hidx : 16 * g + 16 = 16 * (g + 1) := by omega
    simpa only [hidx] using h1
  have hrhs : evalPolyEF3 (s.drop (16 * g)) u =
      EF3.add (evalPolyEF3 ((s.drop (16 * g)).take 16) u)
              (EF3.scale (evalPolyEF3 (s.drop (16 * (g + 1))) u) (fpPow u 16)) := by
    calc evalPolyEF3 (s.drop (16 * g)) u
        = evalPolyEF3 ((s.drop (16 * g)).take 16 ++ s.drop (16 * (g + 1))) u :=
            congrArg (fun l => evalPolyEF3 l u) hsplit
      _ = EF3.add (evalPolyEF3 ((s.drop (16 * g)).take 16) u)
                  (EF3.scale (evalPolyEF3 (s.drop (16 * (g + 1))) u) (fpPow u 16)) := by
          rw [evalPolyEF3_append, hlen16]
  rw [htake16, evalPolyEF3] at hrhs
  exact hrhs.symm

/-- 17B-slot Kronecker packed representation carrying BOTH limb bound `< M` and exact `EF3` value. -/
private def PackedRep (M : Nat) (e : EF3) (v : Int) : Prop :=
  ∃ x0 x1 x2 : Nat,
    x0 < M ∧ x1 < M ∧ x2 < M ∧
    v = Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) ∧
    e = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩

private theorem packedRep_mono {M1 M2 : Nat} {e : EF3} {v : Int}
    (hle : M1 ≤ M2) (h : PackedRep M1 e v) : PackedRep M2 e v := by
  rcases h with ⟨x0, x1, x2, h0, h1, h2, hv, he⟩
  exact ⟨x0, x1, x2, by omega, by omega, by omega, hv, he⟩

private theorem packedRep_fitsNum {M : Nat} {e : EF3} {v : Int}
    (hM : M ≤ 128 * 256 ^ 16) (h : PackedRep M e v) : FitsNum v := by
  rcases h with ⟨x0, x1, x2, h0, h1, h2, hv, _⟩
  exact packedBound_fitsNum hM ⟨x0, x1, x2, h0, h1, h2, hv⟩

private theorem pack17_packedRep (a : EF3) (ha : a.canonical) : PackedRep PNat a (pack17 a) := by
  rcases pack17_packedBound a ha with ⟨x0, x1, x2, h0, h1, h2, hv⟩
  refine ⟨x0, x1, x2, h0, h1, h2, hv, ?_⟩
  have hP : PNat < 256 ^ 17 := by decide
  have hunp := unpack17_of_packed (by omega : x0 < 256 ^ 17) (by omega : x1 < 256 ^ 17) (by omega : x2 < 256 ^ 17)
  rw [← hv] at hunp
  have hrt := unpack17_pack17 a ha
  rw [hrt] at hunp
  exact hunp

private theorem packedRep_mul_fp (a : EF3) (k : Int) (ha : a.canonical) (hk : FpCanon k) :
    PackedRep (PNat * PNat) (EF3.scale a k) (pack17 a * k) := by
  rcases pack17_packedRep a ha with ⟨x0, x1, x2, h0, h1, h2, hv, he⟩
  have hkn : k.toNat < PNat := fpCanon_toNat_lt hk
  have hkEq : Int.ofNat k.toNat = k := ofNat_toNat_eq hk.1
  have hmulLt : ∀ x y : Nat, x < PNat → y < PNat → x * y < PNat * PNat := fun x y hx hy => by
    have h1 : x * y ≤ (PNat - 1) * y := Nat.mul_le_mul_right y (by omega)
    have h2 : (PNat - 1) * y ≤ (PNat - 1) * (PNat - 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (PNat - 1) * (PNat - 1) < PNat * PNat := by decide
    omega
  refine ⟨x0 * k.toNat, x1 * k.toNat, x2 * k.toNat,
          hmulLt _ _ h0 hkn, hmulLt _ _ h1 hkn, hmulLt _ _ h2 hkn, ?_, ?_⟩
  · rw [hv, ← hkEq]
    change Int.ofNat ((x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) * k.toNat) =
           Int.ofNat (x0 * k.toNat + 256 ^ 17 * (x1 * k.toNat + 256 ^ 17 * (x2 * k.toNat)))
    congr 1
    simp only [Nat.add_mul, Nat.mul_assoc]
  · rw [he]
    unfold EF3.scale fMul
    have hm : ∀ x : Nat, ((Int.ofNat x % P) * k) % P = Int.ofNat (x * k.toNat) % P := fun x => by
      rw [← hkEq, mul_emod_left_cancel']; rfl
    simp only [hm]

private theorem packedRep_add {M1 M2 : Nat} {e1 e2 : EF3} {v1 v2 : Int}
    (h1 : PackedRep M1 e1 v1) (h2 : PackedRep M2 e2 v2) :
    PackedRep (M1 + M2) (EF3.add e1 e2) (v1 + v2) := by
  rcases h1 with ⟨a0, a1, a2, ha0, ha1, ha2, hv1, he1⟩
  rcases h2 with ⟨b0, b1, b2, hb0, hb1, hb2, hv2, he2⟩
  refine ⟨a0 + b0, a1 + b1, a2 + b2, by omega, by omega, by omega, ?_, ?_⟩
  · rw [hv1, hv2]
    change Int.ofNat ((a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) + (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) =
           Int.ofNat ((a0 + b0) + 256 ^ 17 * ((a1 + b1) + 256 ^ 17 * (a2 + b2)))
    congr 1
    simp only [Nat.mul_add]
    omega
  · rw [he1, he2]
    unfold EF3.add fAdd
    have ha : ∀ x y : Nat, ((Int.ofNat x % P) + (Int.ofNat y % P)) % P = Int.ofNat (x + y) % P := fun x y => by
      rw [← Int.add_emod]; rfl
    simp only [ha]

/-! ## Section 4: Reusable Compositional VM Lemmas for `FINAL_EVAL` -/

/-- Stack of base-field powers `[u^k, u^{k-1}, ..., u^1]` (top to bottom). -/
private def uPowStack (u : Int) : Nat → List ByteArray
  | 0 => []
  | k + 1 => encodeScriptNum (fpPow u (k + 1)) :: uPowStack u k

private theorem uPowStack_length (u : Int) (n : Nat) : (uPowStack u n).length = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [uPowStack, ih]

private theorem uPowStack_getElem? (u : Int) (j : Nat) (hj1 : 1 ≤ j) (hj2 : j ≤ 16) :
    (uPowStack u 16)[16 - j]? = some (encodeScriptNum (fpPow u j)) := by
  have hc : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨
            j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-- Phase 0 (`fn104_preOps`, 8 ops, cost 128): builds `uPowStack u 16` from `u`. -/
private theorem run_fn104_pre (ops : Array Opcode) (base : Nat)
    (hslice : SliceAt ops fn104_preOps base)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (u : Int) (hu : FpCanon u) (tail alt : List ByteArray) :
    RunsTo 128
      { ops, ip := base, codeSep := cs, stack := encodeScriptNum u :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := base + 8, codeSep := cs, stack := uPowStack u 16 ++ tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hlk65 := v2FnLookup_of_hasTable htbl v2FnLookup_65
  have hu1 : fpPow u 1 = u := fpPow_one u hu
  apply rt_cast_cost (by omega : 1 + (1 + (1 + 40 + (1 + (1 + 40 + (1 + (1 + 40 + (1 + 0))))))) = 128)
  apply rt_dup hact (by have := hslice.1; simp [fn104_preOps] at this; omega) (hslice.get (i := 0) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x41]) hcfg hact (by have := hslice.1; simp [fn104_preOps] at this; omega) (hslice.get (i := 1) (by decide)) (by decide) (by decide)
  apply rt_invoke (sout := encodeScriptNum u :: uPowStack u 6 ++ tail)
    cert_v2_fn65_MUL_MOD_P_5X hact (by have := hslice.1; simp [fn104_preOps] at this; omega) (hslice.get (i := 2) (by decide)) hlk65 decode_v2FnBody_65
    ⟨hcfg, htbl, rfl, rfl, rfl, fpPow u 1, u, tail, fpPow_canon u 1, hu, by rw [hu1], rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x41]) hcfg hact (by have := hslice.1; simp [fn104_preOps] at this; omega) (hslice.get (i := 3) (by decide)) (by decide) (by decide)
  apply rt_invoke (sout := encodeScriptNum u :: uPowStack u 11 ++ tail)
    cert_v2_fn65_MUL_MOD_P_5X hact (by have := hslice.1; simp [fn104_preOps] at this; omega) (hslice.get (i := 4) (by decide)) hlk65 decode_v2FnBody_65
    ⟨hcfg, htbl, rfl, rfl, rfl, fpPow u 6, u, uPowStack u 5 ++ tail, fpPow_canon u 6, hu, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x41]) hcfg hact (by have := hslice.1; simp [fn104_preOps] at this; omega) (hslice.get (i := 5) (by decide)) (by decide) (by decide)
  apply rt_invoke (sout := encodeScriptNum u :: uPowStack u 16 ++ tail)
    cert_v2_fn65_MUL_MOD_P_5X hact (by have := hslice.1; simp [fn104_preOps] at this; omega) (hslice.get (i := 6) (by decide)) hlk65 decode_v2FnBody_65
    ⟨hcfg, htbl, rfl, rfl, rfl, fpPow u 11, u, uPowStack u 10 ++ tail, fpPow_canon u 11, hu, rfl, rfl⟩
  apply rt_drop hact (by have := hslice.1; simp [fn104_preOps] at this; omega) (hslice.get (i := 7) (by decide))
  exact runsTo_refl _

/-- Single 6-op baby-step MAC (`fn104_macOps`, cost 6):
    `acc ↦ acc + pack17 s[cIdx] * fpPow u j`. -/
private theorem run_fn104_macOps (ops : Array Opcode) (base : Nat)
    (cIdx j : Nat) (hcIdx : cIdx < 128) (hj1 : 1 ≤ j) (hj2 : j ≤ 15)
    (hslice : SliceAt ops (fn104_macOps (17 + cIdx) (18 - j)) base)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (s : List EF3) (hsLen : s.length = 128) (hsCanon : ∀ c ∈ s, c.canonical)
    (u : Int) (M : Nat) (accE : EF3) (accV : Int)
    (hacc : PackedRep M accE accV) (hM : M + PNat * PNat ≤ 128 * 256 ^ 16)
    (rest alt : List ByteArray) :
    ∃ accV' : Int,
      PackedRep (M + PNat * PNat) (EF3.add accE (EF3.scale (s.getD cIdx EF3.zero) (fpPow u j))) accV' ∧
      RunsTo 6
        { ops, ip := base, codeSep := cs,
          stack := encodeScriptNum accV :: (uPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest),
          altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
        { ops, ip := base + 6, codeSep := cs,
          stack := encodeScriptNum accV' :: (uPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest),
          altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  let c := s.getD cIdx EF3.zero
  have hcEq : c = s[cIdx]'(by omega) := by simp [c, List.getD, hsLen, hcIdx]
  have hcCanon : c.canonical := by rw [hcEq]; exact hsCanon _ (List.getElem_mem _)
  let uj := fpPow u j
  have hujCanon : FpCanon uj := fpPow_canon u j
  have hprodRep : PackedRep (PNat * PNat) (EF3.scale c uj) (pack17 c * uj) :=
    packedRep_mul_fp c uj hcCanon hujCanon
  have hsumRep : PackedRep (M + PNat * PNat) (EF3.add accE (EF3.scale c uj)) (accV + pack17 c * uj) :=
    packedRep_add hacc hprodRep
  refine ⟨accV + pack17 c * uj, hsumRep, ?_⟩
  let tail := uPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest
  have hpickC : (encodeScriptNum accV :: tail)[17 + cIdx]? = some (encodeScriptNum (pack17 c)) := by
    have h17 : 17 + cIdx = (16 + cIdx) + 1 := by omega
    rw [h17, List.getElem?_cons_succ]
    simp only [tail, List.append_assoc]
    rw [List.getElem?_append_right (by rw [uPowStack_length]; omega)]
    rw [uPowStack_length, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simp [hsLen, hcIdx])]
    simp [List.getElem?_map, hsLen, hcIdx, hcEq]
  have hpickU : (encodeScriptNum (pack17 c) :: encodeScriptNum accV :: tail)[18 - j]? = some (encodeScriptNum uj) := by
    have h18 : 18 - j = ((16 - j) + 1) + 1 := by omega
    rw [h18, List.getElem?_cons_succ, List.getElem?_cons_succ]
    simp only [tail, List.append_assoc]
    rw [List.getElem?_append_left (by rw [uPowStack_length]; omega)]
    exact uPowStack_getElem? u j hj1 (by omega)
  have h128 : PNat * PNat ≤ 128 * 256 ^ 16 := by decide
  have hP128 : PNat ≤ 128 * 256 ^ 16 := by decide
  have hsz6 : (fn104_macOps (17 + cIdx) (18 - j)).size = 6 := rfl
  have hle := hslice.1
  rw [hsz6] at hle
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + 0))))) = 6)
  apply rt_pushPosNat (17 + cIdx) (by omega) (by omega) hcfg hact
    (by omega) (hslice.get (i := 0) (by rw [hsz6]; omega))
  apply rt_pick hcfg hact
    (by omega) (hslice.get (i := 1) (by rw [hsz6]; omega))
    (fitsNum_small (17 + cIdx) (by omega)) hpickC
  apply rt_pushPosNat (18 - j) (by omega) (by omega) hcfg hact
    (by omega) (hslice.get (i := 2) (by rw [hsz6]; omega))
  apply rt_pick hcfg hact
    (by omega) (hslice.get (i := 3) (by rw [hsz6]; omega))
    (fitsNum_small (18 - j) (by omega)) hpickU
  apply rt_mul hcfg hact
    (by omega) (hslice.get (i := 4) (by rw [hsz6]; omega))
    (packedRep_fitsNum hP128 (pack17_packedRep c hcCanon)) (fitsNum_canon hujCanon)
    (packedRep_fitsNum h128 hprodRep)
  apply rt_add hcfg hact
    (by omega) (hslice.get (i := 5) (by rw [hsz6]; omega))
    (packedRep_fitsNum (by omega) hacc) (packedRep_fitsNum h128 hprodRep)
    (packedRep_fitsNum hM hsumRep)
  exact runsTo_refl _

private theorem fn104_macRange_size (baseDepth j k : Nat) :
    (fn104_macRange baseDepth j k).size = 6 * k := by
  induction k generalizing j with
  | zero => simp [fn104_macRange]
  | succ m ih =>
    simp only [fn104_macRange, Array.size_append, ih]
    have h6 : (fn104_macOps (baseDepth + j) (18 - j)).size = 6 := rfl
    omega

/-- Inductive `k`-step baby-step MAC sequence (`fn104_macRange`, `6 * k` ops, cost `6 * k`). -/
private theorem run_fn104_macRange (ops : Array Opcode) (base : Nat)
    (cBase j k : Nat) (hcRange : cBase + j + k ≤ 128) (hj1 : 1 ≤ j) (hj2 : j + k ≤ 16)
    (hslice : SliceAt ops (fn104_macRange (17 + cBase) j k) base)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (s : List EF3) (hsLen : s.length = 128) (hsCanon : ∀ c ∈ s, c.canonical)
    (u : Int) (B : Nat) (accE : EF3) (accV : Int)
    (hacc : PackedRep (B * (PNat * PNat)) accE accV) (hBk : B + k ≤ 17)
    (rest alt : List ByteArray) :
    ∃ accV' : Int,
      PackedRep ((B + k) * (PNat * PNat)) (macAccum s cBase j k u accE) accV' ∧
      RunsTo (6 * k)
        { ops, ip := base, codeSep := cs,
          stack := encodeScriptNum accV :: (uPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest),
          altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
        { ops, ip := base + 6 * k, codeSep := cs,
          stack := encodeScriptNum accV' :: (uPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest),
          altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  induction k generalizing base j B accE accV with
  | zero =>
    exact ⟨accV, by simpa [macAccum] using hacc, runsTo_refl _⟩
  | succ m ih =>
    have hslice' : SliceAt ops (fn104_macOps (17 + (cBase + j)) (18 - j) ++ fn104_macRange (17 + cBase) (j + 1) m) base := by
      have ha : 17 + cBase + j = 17 + (cBase + j) := by omega
      simpa [fn104_macRange, ha] using hslice
    have h17lim : 17 * (PNat * PNat) ≤ 128 * 256 ^ 16 := by decide
    have hMstep : B * (PNat * PNat) + PNat * PNat ≤ 128 * 256 ^ 16 := by
      have h1 : B * (PNat * PNat) + PNat * PNat = (B + 1) * (PNat * PNat) := by
        rw [Nat.add_mul, Nat.one_mul]
      have h2 : (B + 1) * (PNat * PNat) ≤ 17 * (PNat * PNat) := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨v1, hv1Rep, hrun1⟩ :=
      run_fn104_macOps ops base (cBase + j) j (by omega) hj1 (by omega) hslice'.left
        tx idx cfg hcfg fn cs ctrl hact s hsLen hsCanon u (B * (PNat * PNat)) accE accV hacc hMstep rest alt
    have hv1Rep' : PackedRep ((B + 1) * (PNat * PNat))
        (EF3.add accE (EF3.scale (s.getD (cBase + j) EF3.zero) (fpPow u j))) v1 := by
      simpa [Nat.add_mul, Nat.one_mul] using hv1Rep
    have hsz6 : (fn104_macOps (17 + (cBase + j)) (18 - j)).size = 6 := rfl
    have hright : SliceAt ops (fn104_macRange (17 + cBase) (j + 1) m) (base + 6) := by
      simpa [hsz6] using hslice'.right
    obtain ⟨v2, hv2Rep, hrun2⟩ :=
      ih (base + 6) (j + 1) (by omega) (by omega) (by omega) hright
        (B + 1) _ v1 hv1Rep' (by omega)
    refine ⟨v2, ?_, ?_⟩
    · have hB : B + 1 + m = B + (m + 1) := by omega
      simpa [macAccum, hB] using hv2Rep
    · have htot := runsTo_trans hrun1 hrun2
      have hc : 6 + 6 * m = 6 * (m + 1) := by omega
      have hip : base + 6 + 6 * m = base + 6 * (m + 1) := by omega
      rw [hip] at htot
      exact rt_cast_cost hc htot

/-- Initial group `g = 7` (`fn104_group7Ops`, 94 ops, cost 117):
    evaluates `evalPolyEF3 (s.drop 112) u` and canonicalizes via `CANON17` (`fn 6`). -/
private theorem run_fn104_group7 (ops : Array Opcode) (base : Nat)
    (hslice : SliceAt ops fn104_group7Ops base)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (s : List EF3) (hsLen : s.length = 128) (hsCanon : ∀ c ∈ s, c.canonical)
    (u : Int) (hu : FpCanon u) (rest alt : List ByteArray) :
    RunsTo 117
      { ops, ip := base, codeSep := cs,
        stack := uPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := base + 94, codeSep := cs,
        stack := encodeScriptNum (pack17 (evalPolyEF3 (s.drop 112) u)) ::
                 (uPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hlk6 := v2FnLookup_of_hasTable htbl v2FnLookup_6
  have hs01 : SliceAt ops (#[pushPosNat 128, .opPick] ++ fn104_macRange 129 1 15) base := hslice.left
  have hsHead : SliceAt ops #[pushPosNat 128, .opPick] base := hs01.left
  have hsMac : SliceAt ops (fn104_macRange (17 + 112) 1 15) (base + 2) := by
    have hsz2 : (#[pushPosNat 128, .opPick] : Array Opcode).size = 2 := rfl
    have h129 : 17 + 112 = 129 := rfl
    simpa [hsz2, h129] using hs01.right
  have hsTail : SliceAt ops #[.opSmallInt 6, .opInvoke] (base + 92) := by
    have hsz92 : (#[pushPosNat 128, .opPick] ++ fn104_macRange 129 1 15).size = 92 := by
      rw [Array.size_append, fn104_macRange_size]; rfl
    simpa [hsz92] using hslice.right
  let c112 := s.getD 112 EF3.zero
  have hc112Eq : c112 = s[112]'(by omega) := by simp [c112, List.getD, hsLen]
  have hc112Canon : c112.canonical := by rw [hc112Eq]; exact hsCanon _ (List.getElem_mem _)
  let tail := uPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest
  have hpick128 : tail[128]? = some (encodeScriptNum (pack17 c112)) := by
    simp only [tail, List.append_assoc]
    rw [List.getElem?_append_right (by rw [uPowStack_length]; omega)]
    rw [uPowStack_length]
    have h112 : 128 - 16 = 112 := rfl
    rw [h112, List.getElem?_append_left (by simp [hsLen])]
    simp [List.getElem?_map, hsLen, hc112Eq]
  have hinitRep : PackedRep (1 * (PNat * PNat)) c112 (pack17 c112) :=
    packedRep_mono (by decide : PNat ≤ 1 * (PNat * PNat)) (pack17_packedRep c112 hc112Canon)
  obtain ⟨accV', haccRep, hrunMac⟩ :=
    run_fn104_macRange ops (base + 2) 112 1 15 (by omega) (by omega) (by omega) hsMac
      tx idx cfg hcfg fn cs ctrl hact s hsLen hsCanon u 1 c112 (pack17 c112) hinitRep (by omega) rest alt
  rw [macAccum_group7_eq s u hsLen hu hc112Canon] at haccRep
  rcases haccRep with ⟨x0, x1, x2, hx0, hx1, hx2, hvEq, heEq⟩
  have h16lim : (1 + 15) * (PNat * PNat) ≤ 128 * 256 ^ 16 := by decide
  have hrunHead : RunsTo 2
      { ops, ip := base, codeSep := cs, stack := tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := base + 2, codeSep := cs, stack := encodeScriptNum (pack17 c112) :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + 0) = 2)
    apply rt_pushPosNat 128 (by omega) (by omega) hcfg hact
      (by have := hsHead.1; simp at this; omega) (hsHead.get (i := 0) (by decide))
    apply rt_pick hcfg hact
      (by have := hsHead.1; simp at this; omega) (hsHead.get (i := 1) (by decide))
      (fitsNum_small 128 (by omega)) hpick128
    exact runsTo_refl _
  have hrunTail : RunsTo 25
      { ops, ip := base + 92, codeSep := cs, stack := encodeScriptNum accV' :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := base + 94, codeSep := cs,
        stack := encodeScriptNum (pack17 (evalPolyEF3 (s.drop 112) u)) :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + 23 + 0) = 25)
    apply rt_smallInt 6 hact
      (by have := hsTail.1; simp at this; omega) (hsTail.get (i := 0) (by decide))
    apply rt_invoke (sout := encodeScriptNum (pack17 (evalPolyEF3 (s.drop 112) u)) :: tail)
      cert_v2_fn6_CANON17 hact
      (by have := hsTail.1; simp at this; omega) (hsTail.get (i := 1) (by decide)) hlk6 decode_v2FnBody_6
      ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, tail, by omega, by omega, by omega, by rw [hvEq], by rw [heEq]⟩
    exact runsTo_refl _
  have hmid : RunsTo (2 + 6 * 15)
      { ops, ip := base, codeSep := cs, stack := tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := base + 92, codeSep := cs, stack := encodeScriptNum accV' :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    have h := runsTo_trans hrunHead hrunMac
    have hip : base + 2 + 6 * 15 = base + 92 := by omega
    rwa [hip] at h
  exact rt_cast_cost (by omega : 2 + 6 * 15 + 25 = 117) (runsTo_trans hmid hrunTail)

/-- Giant Horner step for ANY group `g ∈ {0..6}` before the final `CANON17` / `UNPK_SK` (95 ops, cost 95):
    updates `pack17 (evalPolyEF3 (s.drop (16*(g+1))) u)` to a `PackedRep (17 * PNat^2)` of
    `evalPolyEF3 (s.drop (16*g)) u`. -/
private theorem run_fn104_group_body (ops : Array Opcode) (base g : Nat) (hg : g < 7)
    (hslice : SliceAt ops (#[.opOver, .opMul, pushPosNat (17 + 16 * g), .opPick, .opAdd] ++
                           fn104_macRange (17 + 16 * g) 1 15) base)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (s : List EF3) (hsLen : s.length = 128) (hsCanon : ∀ c ∈ s, c.canonical)
    (u : Int) (hu : FpCanon u) (rest alt : List ByteArray) :
    ∃ accV' : Int,
      PackedRep (17 * (PNat * PNat)) (evalPolyEF3 (s.drop (16 * g)) u) accV' ∧
      RunsTo 95
        { ops, ip := base, codeSep := cs,
          stack := encodeScriptNum (pack17 (evalPolyEF3 (s.drop (16 * (g + 1))) u)) ::
                   (uPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest),
          altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
        { ops, ip := base + 95, codeSep := cs,
          stack := encodeScriptNum accV' ::
                   (uPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest),
          altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsHead := hslice.left
  have hsz5 : (#[.opOver, .opMul, pushPosNat (17 + 16 * g), .opPick, .opAdd] : Array Opcode).size = 5 := rfl
  have hsMac : SliceAt ops (fn104_macRange (17 + 16 * g) 1 15) (base + 5) := by
    simpa [hsz5] using hslice.right
  let prevE := evalPolyEF3 (s.drop (16 * (g + 1))) u
  have hprevCanon : prevE.canonical := evalPolyEF3_canonical _ _
  let u16 := fpPow u 16
  have hu16Canon : FpCanon u16 := fpPow_canon u 16
  let c0 := s.getD (16 * g) EF3.zero
  have hc0Lt : 16 * g < 128 := by omega
  have hc0Eq : c0 = s[16 * g]'(by omega) := by simp [c0, List.getD, hsLen, hc0Lt]
  have hc0Canon : c0.canonical := by rw [hc0Eq]; exact hsCanon _ (List.getElem_mem _)
  let tail := uPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest
  have htailHead : tail = encodeScriptNum u16 :: (uPowStack u 15 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest) := rfl
  have hmulRep : PackedRep (PNat * PNat) (EF3.scale prevE u16) (pack17 prevE * u16) :=
    packedRep_mul_fp prevE u16 hprevCanon hu16Canon
  have hc0Rep : PackedRep (PNat * PNat) c0 (pack17 c0) :=
    packedRep_mono (by decide : PNat ≤ PNat * PNat) (pack17_packedRep c0 hc0Canon)
  have haddRep : PackedRep (2 * (PNat * PNat)) (EF3.add (EF3.scale prevE u16) c0) (pack17 prevE * u16 + pack17 c0) := by
    have h := packedRep_add hmulRep hc0Rep
    have h2 : PNat * PNat + PNat * PNat = 2 * (PNat * PNat) := by omega
    rwa [h2] at h
  have hpickC0 : (encodeScriptNum (pack17 prevE * u16) :: tail)[17 + 16 * g]? = some (encodeScriptNum (pack17 c0)) := by
    have h17 : 17 + 16 * g = (16 + 16 * g) + 1 := by omega
    rw [h17, List.getElem?_cons_succ]
    simp only [tail, List.append_assoc]
    rw [List.getElem?_append_right (by rw [uPowStack_length]; omega)]
    rw [uPowStack_length, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simp [hsLen, hc0Lt])]
    simp [List.getElem?_map, hsLen, hc0Lt, hc0Eq]
  have hP128 : PNat ≤ 128 * 256 ^ 16 := by decide
  have h1lim : PNat * PNat ≤ 128 * 256 ^ 16 := by decide
  have h2lim : 2 * (PNat * PNat) ≤ 128 * 256 ^ 16 := by decide
  have hle5 := hsHead.1
  rw [hsz5] at hle5
  have hrunHead : RunsTo 5
      { ops, ip := base, codeSep := cs, stack := encodeScriptNum (pack17 prevE) :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := base + 5, codeSep := cs, stack := encodeScriptNum (pack17 prevE * u16 + pack17 c0) :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + 0)))) = 5)
    rw [htailHead]
    apply rt_over hact
      (by omega) (hsHead.get (i := 0) (by rw [hsz5]; omega))
    apply rt_mul hcfg hact
      (by omega) (hsHead.get (i := 1) (by rw [hsz5]; omega))
      (packedRep_fitsNum hP128 (pack17_packedRep prevE hprevCanon)) (fitsNum_canon hu16Canon)
      (packedRep_fitsNum h1lim hmulRep)
    rw [← htailHead]
    apply rt_pushPosNat (17 + 16 * g) (by omega) (by omega) hcfg hact
      (by omega) (hsHead.get (i := 2) (by rw [hsz5]; omega))
    apply rt_pick hcfg hact
      (by omega) (hsHead.get (i := 3) (by rw [hsz5]; omega))
      (fitsNum_small (17 + 16 * g) (by omega)) hpickC0
    apply rt_add hcfg hact
      (by omega) (hsHead.get (i := 4) (by rw [hsz5]; omega))
      (packedRep_fitsNum h1lim hmulRep) (packedRep_fitsNum h1lim hc0Rep)
      (packedRep_fitsNum h2lim haddRep)
    exact runsTo_refl _
  obtain ⟨accV', haccRep, hrunMac⟩ :=
    run_fn104_macRange ops (base + 5) (16 * g) 1 15 (by omega) (by omega) (by omega) hsMac
      tx idx cfg hcfg fn cs ctrl hact s hsLen hsCanon u 2 _ _ haddRep (by omega) rest alt
  rw [macAccum_group_eq s g u hsLen hg hu] at haccRep
  refine ⟨accV', haccRep, ?_⟩
  have htot := runsTo_trans hrunHead hrunMac
  have hip : base + 5 + 6 * 15 = base + 95 := by omega
  rw [hip] at htot
  exact rt_cast_cost (by omega : 5 + 6 * 15 = 95) htot

/-- Parameterized giant Horner group `g ∈ {1..6}` (`fn104_groupOps g`, 97 ops, cost 120):
    ends with `CANON17` (`fn 6`). -/
private theorem run_fn104_group_canon (ops : Array Opcode) (base g : Nat) (hg1 : 1 ≤ g) (hg2 : g < 7)
    (hslice : SliceAt ops (fn104_groupOps g) base)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (s : List EF3) (hsLen : s.length = 128) (hsCanon : ∀ c ∈ s, c.canonical)
    (u : Int) (hu : FpCanon u) (rest alt : List ByteArray) :
    RunsTo 120
      { ops, ip := base, codeSep := cs,
        stack := encodeScriptNum (pack17 (evalPolyEF3 (s.drop (16 * (g + 1))) u)) ::
                 (uPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := base + 97, codeSep := cs,
        stack := encodeScriptNum (pack17 (evalPolyEF3 (s.drop (16 * g)) u)) ::
                 (uPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hlk6 := v2FnLookup_of_hasTable htbl v2FnLookup_6
  have hgpos : g > 0 := by omega
  have hslice' : SliceAt ops
      ((#[.opOver, .opMul, pushPosNat (17 + 16 * g), .opPick, .opAdd] ++ fn104_macRange (17 + 16 * g) 1 15) ++
       #[.opSmallInt 6, .opInvoke]) base := by
    simpa [fn104_groupOps, hgpos] using hslice
  have hsTail : SliceAt ops #[.opSmallInt 6, .opInvoke] (base + 95) := by
    have hsz95 : (#[.opOver, .opMul, pushPosNat (17 + 16 * g), .opPick, .opAdd] ++
                  fn104_macRange (17 + 16 * g) 1 15).size = 95 := by
      rw [Array.size_append, fn104_macRange_size]; rfl
    simpa [hsz95] using hslice'.right
  obtain ⟨accV', haccRep, hrunBody⟩ :=
    run_fn104_group_body ops base g hg2 hslice'.left tx idx cfg hcfg fn cs ctrl hact s hsLen hsCanon u hu rest alt
  rcases haccRep with ⟨x0, x1, x2, hx0, hx1, hx2, hvEq, heEq⟩
  have h17lim : 17 * (PNat * PNat) ≤ 128 * 256 ^ 16 := by decide
  let tail := uPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest
  have hrunTail : RunsTo 25
      { ops, ip := base + 95, codeSep := cs, stack := encodeScriptNum accV' :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := base + 97, codeSep := cs,
        stack := encodeScriptNum (pack17 (evalPolyEF3 (s.drop (16 * g)) u)) :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + 23 + 0) = 25)
    apply rt_smallInt 6 hact
      (by have := hsTail.1; simp at this; omega) (hsTail.get (i := 0) (by decide))
    apply rt_invoke (sout := encodeScriptNum (pack17 (evalPolyEF3 (s.drop (16 * g)) u)) :: tail)
      cert_v2_fn6_CANON17 hact
      (by have := hsTail.1; simp at this; omega) (hsTail.get (i := 1) (by decide)) hlk6 decode_v2FnBody_6
      ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, tail, by omega, by omega, by omega, by rw [hvEq], by rw [heEq]⟩
    exact runsTo_refl _
  exact rt_cast_cost (by omega : 95 + 25 = 120) (runsTo_trans hrunBody hrunTail)

/-- Final group `g = 0` (`fn104_groupOps 0`, 97 ops, cost 116):
    ends with `UNPK_SK` (`fn 4`), outputting `[e.c2, e.c1, e.c0]` where `e = evalPolyEF3 s u`. -/
private theorem run_fn104_group0_unpk (ops : Array Opcode) (base : Nat)
    (hslice : SliceAt ops (fn104_groupOps 0) base)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (s : List EF3) (hsLen : s.length = 128) (hsCanon : ∀ c ∈ s, c.canonical)
    (u : Int) (hu : FpCanon u) (rest alt : List ByteArray) :
    let e := evalPolyEF3 s u
    RunsTo 116
      { ops, ip := base, codeSep := cs,
        stack := encodeScriptNum (pack17 (evalPolyEF3 (s.drop 16) u)) ::
                 (uPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := base + 97, codeSep := cs,
        stack := encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 ::
                 (uPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hlk4 := v2FnLookup_of_hasTable htbl v2FnLookup_4
  have hslice' : SliceAt ops
      ((#[.opOver, .opMul, pushPosNat (17 + 16 * 0), .opPick, .opAdd] ++ fn104_macRange (17 + 16 * 0) 1 15) ++
       #[.opSmallInt 4, .opInvoke]) base := by
    simpa [fn104_groupOps] using hslice
  have hsTail : SliceAt ops #[.opSmallInt 4, .opInvoke] (base + 95) := by
    have hsz95 : (#[.opOver, .opMul, pushPosNat (17 + 16 * 0), .opPick, .opAdd] ++
                  fn104_macRange (17 + 16 * 0) 1 15).size = 95 := by
      rw [Array.size_append, fn104_macRange_size]; rfl
    simpa [hsz95] using hslice'.right
  obtain ⟨accV', haccRep, hrunBody⟩ :=
    run_fn104_group_body ops base 0 (by omega) hslice'.left tx idx cfg hcfg fn cs ctrl hact s hsLen hsCanon u hu rest alt
  rcases haccRep with ⟨x0, x1, x2, hx0, hx1, hx2, hvEq, heEq⟩
  have h17lim : 17 * (PNat * PNat) ≤ 128 * 256 ^ 16 := by decide
  have heDrop : evalPolyEF3 (s.drop (16 * 0)) u = evalPolyEF3 s u := by simp
  rw [heDrop] at heEq
  let e := evalPolyEF3 s u
  have he0 : Int.ofNat x0 % P = e.c0 := by dsimp only [e]; rw [heEq]
  have he1 : Int.ofNat x1 % P = e.c1 := by dsimp only [e]; rw [heEq]
  have he2 : Int.ofNat x2 % P = e.c2 := by dsimp only [e]; rw [heEq]
  let tail := uPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest
  have hrunTail : RunsTo 21
      { ops, ip := base + 95, codeSep := cs, stack := encodeScriptNum accV' :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := base + 97, codeSep := cs,
        stack := encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + 19 + 0) = 21)
    apply rt_smallInt 4 hact
      (by have := hsTail.1; simp at this; omega) (hsTail.get (i := 0) (by decide))
    apply rt_invoke (sout := encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: tail)
      cert_v2_fn4_UNPK_SK hact
      (by have := hsTail.1; simp at this; omega) (hsTail.get (i := 1) (by decide)) hlk4 decode_v2FnBody_4
      ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, tail, by omega, by omega, by omega, by rw [hvEq], by rw [he0, he1, he2]⟩
    exact runsTo_refl _
  exact rt_cast_cost (by omega : 95 + 21 = 116) (runsTo_trans hrunBody hrunTail)

/-- Suffix (`fn104_sufOps`, 26 ops, cost 38): computes `u^127 mod P = u^15 · (u^16)^7`,
    drops `u^1..u^14`, and restores `[e.c2, e.c1, e.c0, u^127 mod P]` on top of the 128 packed coefficients. -/
private theorem run_fn104_suf (ops : Array Opcode) (base : Nat)
    (hslice : SliceAt ops fn104_sufOps base)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (e : EF3) (u : Int) (tail alt : List ByteArray) :
    RunsTo 38
      { ops, ip := base, codeSep := cs,
        stack := encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 ::
                 (uPowStack u 16 ++ tail),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := base + 26, codeSep := cs,
        stack := encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 ::
                 encodeScriptNum ((u ^ 127) % P) :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hlk89 := v2FnLookup_of_hasTable htbl v2FnLookup_89
  have hu16 := fpPow_canon u 16
  have hu15 := fpPow_canon u 15
  have h32 : (fpPow u 16 * fpPow u 16) % P = fpPow u 32 := fpPow_add u 16 16
  have htm32 : Int.tmod (fpPow u 16 * fpPow u 16) P = fpPow u 32 := by
    rw [tmod_eq_emod_of_nonneg _ _ (Int.mul_nonneg hu16.1 hu16.1) (by decide), h32]
  have hu32 := fpPow_canon u 32
  have h64 : (fpPow u 32 * fpPow u 32) % P = fpPow u 64 := fpPow_add u 32 32
  have h96 : (fpPow u 32 * ((fpPow u 32 * fpPow u 32) % P)) % P = fpPow u 96 := by
    rw [h64]; exact fpPow_add u 32 64
  have hu96 := fpPow_canon u 96
  have h112 : (fpPow u 16 * fpPow u 96) % P = fpPow u 112 := fpPow_add u 16 96
  have h127 : (fpPow u 15 * ((fpPow u 16 * fpPow u 96) % P)) % P = (u ^ 127) % P := by
    rw [h112, fpPow_add u 15 112, fpPow_eq_pow_mod]
  have hrunA : RunsTo 27
      { ops, ip := base, codeSep := cs,
        stack := encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 ::
                 (uPowStack u 16 ++ tail),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := base + 15, codeSep := cs,
        stack := uPowStack u 14 ++ tail,
        altStack := encodeScriptNum ((u ^ 127) % P) :: encodeScriptNum e.c0 :: encodeScriptNum e.c1 :: encodeScriptNum e.c2 :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (by omega :
      1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 6 + (1 + (1 + 6 + (1 + 0)))))))))))))) = 27)
    apply rt_toAlt hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 0) (by decide))
    apply rt_toAlt hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 1) (by decide))
    apply rt_toAlt hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 2) (by decide))
    have hu16Step : uPowStack u 16 ++ tail =
        encodeScriptNum (fpPow u 16) :: encodeScriptNum (fpPow u 15) :: (uPowStack u 14 ++ tail) := rfl
    rw [hu16Step]
    apply rt_dup hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 3) (by decide))
    apply rt_dup hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 4) (by decide))
    apply rt_mul hcfg hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 5) (by decide))
      (fitsNum_canon hu16) (fitsNum_canon hu16) (fitsNum_fpMul_local hu16 hu16)
    apply rt_push (.direct 9) pGoldilocksBytes hcfg hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 6) (by decide)) (by decide) (by decide)
    rw [← encodeScriptNum_pGoldilocks]
    apply rt_mod hcfg hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 7) (by decide))
      (fitsNum_fpMul_local hu16 hu16) fitsNum_P pGoldilocks_ne_zero (by rw [htm32]; exact fitsNum_canon hu32)
    rw [htm32]
    apply rt_dup hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 8) (by decide))
    apply rt_dup hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 9) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x59]) hcfg hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 10) (by decide)) (by decide) (by decide)
    apply rt_invoke (sout := encodeScriptNum (fpPow u 96) :: encodeScriptNum (fpPow u 16) :: encodeScriptNum (fpPow u 15) :: (uPowStack u 14 ++ tail))
      cert_v2_fn89_MUL2_MOD_P hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 11) (by decide)) hlk89 decode_v2FnBody_89
      ⟨hcfg, rfl, rfl, rfl, fpPow u 32, fpPow u 32, fpPow u 32,
       encodeScriptNum (fpPow u 16) :: encodeScriptNum (fpPow u 15) :: (uPowStack u 14 ++ tail),
       hu32, hu32, hu32, rfl, by rw [h96]⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x59]) hcfg hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 12) (by decide)) (by decide) (by decide)
    apply rt_invoke (sout := encodeScriptNum ((u ^ 127) % P) :: (uPowStack u 14 ++ tail))
      cert_v2_fn89_MUL2_MOD_P hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 13) (by decide)) hlk89 decode_v2FnBody_89
      ⟨hcfg, rfl, rfl, rfl, fpPow u 15, fpPow u 16, fpPow u 96, uPowStack u 14 ++ tail,
       hu15, hu16, hu96, rfl, by rw [h127]⟩
    apply rt_toAlt hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 14) (by decide))
    exact runsTo_refl _
  have hrunB : RunsTo 11
      { ops, ip := base + 15, codeSep := cs,
        stack := uPowStack u 14 ++ tail,
        altStack := encodeScriptNum ((u ^ 127) % P) :: encodeScriptNum e.c0 :: encodeScriptNum e.c1 :: encodeScriptNum e.c2 :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := base + 26, codeSep := cs,
        stack := encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 ::
                 encodeScriptNum ((u ^ 127) % P) :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))) = 11)
    dsimp only [uPowStack, List.cons_append, List.nil_append]
    apply rt_2drop hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 15) (by decide))
    apply rt_2drop hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 16) (by decide))
    apply rt_2drop hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 17) (by decide))
    apply rt_2drop hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 18) (by decide))
    apply rt_2drop hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 19) (by decide))
    apply rt_2drop hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 20) (by decide))
    apply rt_2drop hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 21) (by decide))
    apply rt_fromAlt hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 22) (by decide))
    apply rt_fromAlt hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 23) (by decide))
    apply rt_fromAlt hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 24) (by decide))
    apply rt_fromAlt hact (by have := hslice.1; simp [fn104_sufOps] at this; omega) (hslice.get (i := 25) (by decide))
    exact runsTo_refl _
  exact rt_cast_cost (by omega : 27 + 11 = 38) (runsTo_trans hrunA hrunB)

/-! ## Section 5: Main Theorem `cert_v2_fn104_FINAL_EVAL` -/

private theorem fn104_group7Ops_size : fn104_group7Ops.size = 94 := by
  simp only [fn104_group7Ops, Array.size_append, fn104_macRange_size]; rfl

private theorem fn104_groupOps_size (g : Nat) : (fn104_groupOps g).size = 97 := by
  simp only [fn104_groupOps, Array.size_append, fn104_macRange_size]; rfl

private theorem fn104_preOps_size : fn104_preOps.size = 8 := rfl

private theorem fn104_sufOps_size : fn104_sufOps.size = 26 := rfl

/-- **Certified `v2FnBody_104` (`FINAL_EVAL`, 974 B, 807 ops, cost 1119):**
    evaluates the 128-coefficient `F_{p³}` polynomial `coeffs` (stacked top-to-bottom as
    `coeffs.reverse.map (encodeScriptNum ∘ pack17)`, matching `PACK_FP` `fn 103`) at base-field
    point `u ∈ F_p`, returning `WhirD13V2Spec.finalEvalSpec coeffs u = (∑_{j=0}^{127} coeffs[127-j] · u^j, u^127 mod P)`
    as `[e.c2, e.c1, e.c0, u^127 mod P]` while preserving all 128 packed coefficients on the stack! -/
theorem cert_v2_fn104_FINAL_EVAL :
    FnSpec v2FnOps_104 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 1119 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (coeffs : List EF3) (u : Int) (rest : List ByteArray),
        coeffs.length = 128 ∧
        (∀ c ∈ coeffs, c.canonical) ∧
        FpCanon u ∧
        let (e, u127) := WhirD13V2Spec.finalEvalSpec coeffs u
        let coeffStk := coeffs.reverse.map (fun c => encodeScriptNum (pack17 c))
        sin = encodeScriptNum u :: coeffStk ++ rest ∧
        sout = encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 ::
               encodeScriptNum u127 :: coeffStk ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, coeffs, u, rest, hlen, hcanon, hu, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let s := coeffs.reverse
  have hsLen : s.length = 128 := by simp [s, hlen]
  have hsCanon : ∀ c ∈ s, c.canonical := fun c hc => hcanon c (List.mem_reverse.mp hc)
  have hall : SliceAt v2FnOps_104 v2FnOps_104 0 := SliceAt.self v2FnOps_104
  -- Peel all 10 slices cleanly in O(1) without touching concrete opcode arrays!
  unfold v2FnOps_104 at hall
  have hS_suf : SliceAt v2FnOps_104 fn104_sufOps 781 := by
    have h := hall.right
    simp only [Array.size_append, fn104_preOps_size, fn104_group7Ops_size, fn104_groupOps_size] at h
    exact h
  have hall8 := hall.left
  have hS_g0 : SliceAt v2FnOps_104 (fn104_groupOps 0) 684 := by
    have h := hall8.right
    simp only [Array.size_append, fn104_preOps_size, fn104_group7Ops_size, fn104_groupOps_size] at h
    exact h
  have hall7 := hall8.left
  have hS_g1 : SliceAt v2FnOps_104 (fn104_groupOps 1) 587 := by
    have h := hall7.right
    simp only [Array.size_append, fn104_preOps_size, fn104_group7Ops_size, fn104_groupOps_size] at h
    exact h
  have hall6 := hall7.left
  have hS_g2 : SliceAt v2FnOps_104 (fn104_groupOps 2) 490 := by
    have h := hall6.right
    simp only [Array.size_append, fn104_preOps_size, fn104_group7Ops_size, fn104_groupOps_size] at h
    exact h
  have hall5 := hall6.left
  have hS_g3 : SliceAt v2FnOps_104 (fn104_groupOps 3) 393 := by
    have h := hall5.right
    simp only [Array.size_append, fn104_preOps_size, fn104_group7Ops_size, fn104_groupOps_size] at h
    exact h
  have hall4 := hall5.left
  have hS_g4 : SliceAt v2FnOps_104 (fn104_groupOps 4) 296 := by
    have h := hall4.right
    simp only [Array.size_append, fn104_preOps_size, fn104_group7Ops_size, fn104_groupOps_size] at h
    exact h
  have hall3 := hall4.left
  have hS_g5 : SliceAt v2FnOps_104 (fn104_groupOps 5) 199 := by
    have h := hall3.right
    simp only [Array.size_append, fn104_preOps_size, fn104_group7Ops_size, fn104_groupOps_size] at h
    exact h
  have hall2 := hall3.left
  have hS_g6 : SliceAt v2FnOps_104 (fn104_groupOps 6) 102 := by
    have h := hall2.right
    simp only [Array.size_append, fn104_preOps_size, fn104_group7Ops_size, fn104_groupOps_size] at h
    exact h
  have hall1 := hall2.left
  have hS_g7 : SliceAt v2FnOps_104 fn104_group7Ops 8 := by
    have h := hall1.right
    simp only [fn104_preOps_size] at h
    exact h
  have hS_pre : SliceAt v2FnOps_104 fn104_preOps 0 := hall1.left
  -- Compose the 10 phases!
  let coeffStk := s.map (fun c => encodeScriptNum (pack17 c))
  have h0 := run_fn104_pre v2FnOps_104 0 hS_pre tx idx cfg hcfg fnOut htbl cs ctrl hact u hu (coeffStk ++ rest) altOut
  have h1 := run_fn104_group7 v2FnOps_104 8 hS_g7 tx idx cfg hcfg fnOut htbl cs ctrl hact s hsLen hsCanon u hu rest altOut
  have h2 := run_fn104_group_canon v2FnOps_104 102 6 (by omega) (by omega) hS_g6 tx idx cfg hcfg fnOut htbl cs ctrl hact s hsLen hsCanon u hu rest altOut
  have h3 := run_fn104_group_canon v2FnOps_104 199 5 (by omega) (by omega) hS_g5 tx idx cfg hcfg fnOut htbl cs ctrl hact s hsLen hsCanon u hu rest altOut
  have h4 := run_fn104_group_canon v2FnOps_104 296 4 (by omega) (by omega) hS_g4 tx idx cfg hcfg fnOut htbl cs ctrl hact s hsLen hsCanon u hu rest altOut
  have h5 := run_fn104_group_canon v2FnOps_104 393 3 (by omega) (by omega) hS_g3 tx idx cfg hcfg fnOut htbl cs ctrl hact s hsLen hsCanon u hu rest altOut
  have h6 := run_fn104_group_canon v2FnOps_104 490 2 (by omega) (by omega) hS_g2 tx idx cfg hcfg fnOut htbl cs ctrl hact s hsLen hsCanon u hu rest altOut
  have h7 := run_fn104_group_canon v2FnOps_104 587 1 (by omega) (by omega) hS_g1 tx idx cfg hcfg fnOut htbl cs ctrl hact s hsLen hsCanon u hu rest altOut
  have h8 := run_fn104_group0_unpk v2FnOps_104 684 hS_g0 tx idx cfg hcfg fnOut htbl cs ctrl hact s hsLen hsCanon u hu rest altOut
  have h9 := run_fn104_suf v2FnOps_104 781 hS_suf tx idx cfg hcfg fnOut htbl cs ctrl hact (evalPolyEF3 s u) u (coeffStk ++ rest) altOut
  have h0' : RunsTo 128
      { ops := v2FnOps_104, ip := 0, codeSep := cs, stack := encodeScriptNum u :: (coeffStk ++ rest),
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx, inputIndex := idx, cfg, error := none }
      { ops := v2FnOps_104, ip := 8, codeSep := cs, stack := uPowStack u 16 ++ coeffStk ++ rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx, inputIndex := idx, cfg, error := none } := by
    simpa [List.append_assoc] using h0
  have h9' : RunsTo 38
      { ops := v2FnOps_104, ip := 781, codeSep := cs,
        stack := encodeScriptNum (evalPolyEF3 s u).c2 :: encodeScriptNum (evalPolyEF3 s u).c1 ::
                 encodeScriptNum (evalPolyEF3 s u).c0 :: (uPowStack u 16 ++ coeffStk ++ rest),
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx, inputIndex := idx, cfg, error := none }
      { ops := v2FnOps_104, ip := 807, codeSep := cs,
        stack := encodeScriptNum (evalPolyEF3 s u).c2 :: encodeScriptNum (evalPolyEF3 s u).c1 ::
                 encodeScriptNum (evalPolyEF3 s u).c0 :: encodeScriptNum ((u ^ 127) % P) :: (coeffStk ++ rest),
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx, inputIndex := idx, cfg, error := none } := by
    simpa [List.append_assoc] using h9
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0' h1) h2) h3) h4
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h5 h6) h7) h8) h9'
  have hAll := rt_cast_cost (by decide : 128 + 117 + 120 + 120 + 120 + (120 + 120 + 120 + 116 + 38) = 1119) (runsTo_trans hA hB)
  have hsz : v2FnOps_104.size = 807 := by
    simp only [v2FnOps_104, Array.size_append, fn104_preOps_size, fn104_group7Ops_size,
               fn104_groupOps_size, fn104_sufOps_size]
  simpa only [WhirD13V2Spec.finalEvalSpec, evalPoly128EF3, s, coeffStk, hsz, List.cons_append] using hAll

end CashVM.WhirD13V2Cert
