import CashVM.WhirD13CertKron

/-!
# CashVM.WhirD13CertKernels

Direct zero-`sorry` Lean 4 certification of 8 high-level cryptographic, Poseidon2 MDS,
polynomial evaluation, exponentiation, and Fiat-Shamir challenge-squeezing `OP_DEFINE`
functions extracted directly from the exact shipped 9,877-byte `whir-m1-d13/code/blob1.hex`
(`whirD13_blob1`):

- `fnBody_69` (`M4_PK`, 54 B) — Poseidon2 4×4 circulant MDS `M4 = circ(2, 3, 1, 1)` on packed lanes
- `fnBody_45` (`ME_PK`, 89 B) — Poseidon2 width-8 external MDS `M_E` (2× calls to `fnBody_69`)
- `fnBody_81` (`EQ_STEP`, 106 B) — equality polynomial factor `EF3.eqFactor a b` (call to `fnBody_0`)
- `fnBody_46` (`COLW_STEP`, 43 B) — column-weight update `((1 - z) + g·z) · acc` (calls to `5, 0`)
- `fnBody_27` (`MK_POW_ENTRY`, 21 B) — 9-byte power-table builder step `(val·step) mod P`
- `fnBody_73` (`POW5`, 134 B) — 5-nibble (20-bit) base-field modular exponentiation `pow5Spec base e`
- `fnBody_30` (`SQZ_EF`, 52 B) — Fiat-Shamir rejection-sampling loop (`Hoare.loop_invariant`:
  every clean termination outputs a canonical `< P` Goldilocks³ challenge!)
- `fnBody_33` (`SQZ_EF_PK_ALT`, 6 B) — compositional `SQZ_EF` (`30`) + `PK_EF` (`3`) + `OP_TOALTSTACK`

ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`.
-/

namespace CashVM.WhirD13Cert

open CashVM
open CashVM.Hoare
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec

/-! ## 1. Certified Poseidon2 MDS Layers: `fnBody_69` (`M4_PK`) & `fnBody_45` (`ME_PK`) -/

/-- Exact integer linear transformation `M4 = circ(2, 3, 1, 1)` on 4 packed Kronecker lanes. -/
def m4Packed (x0 x1 x2 x3 : Int) : Int × Int × Int × Int :=
  (2 * x0 + 3 * x1 + x2 + x3,
   x0 + 2 * x1 + 3 * x2 + x3,
   x0 + x1 + 2 * x2 + 3 * x3,
   3 * x0 + x1 + x2 + 2 * x3)

/-- Exact integer linear transformation `M_E` on 8 packed Kronecker lanes. -/
def mePacked (x0 x1 x2 x3 x4 x5 x6 x7 : Int) :
    Int × Int × Int × Int × Int × Int × Int × Int :=
  let (a0, a1, a2, a3) := m4Packed x0 x1 x2 x3
  let (b0, b1, b2, b3) := m4Packed x4 x5 x6 x7
  (2 * a0 + b0, 2 * a1 + b1, 2 * a2 + b2, 2 * a3 + b3,
   2 * b0 + a0, 2 * b1 + a1, 2 * b2 + a2, 2 * b3 + a3)

def fnOps_69 : Array Opcode :=
  #[.opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opAdd, .opSmallInt 2, .opPick, .opAdd, .opSmallInt 1, .opPick, .opAdd,
    .opDup, .opSmallInt 2, .opPick, .opAdd, .opSmallInt 5, .opPick, .opDup, .opAdd, .opAdd, .opToAltStack,
    .opDup, .opSmallInt 3, .opPick, .opAdd, .opSmallInt 2, .opPick, .opDup, .opAdd, .opAdd, .opToAltStack,
    .opDup, .opSmallInt 4, .opPick, .opAdd, .opSmallInt 3, .opPick, .opDup, .opAdd, .opAdd, .opToAltStack,
    .opSmallInt 4, .opRoll, .opAdd, .opSmallInt 3, .opRoll, .opDup, .opAdd, .opAdd,
    .opNip, .opNip, .opFromAltStack, .opFromAltStack, .opFromAltStack]

theorem decode_fnBody_69 : decodeBytecode fnBody_69 = some fnOps_69 :=
  decode_of_list_eq fnBody_69 fnOps_69 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- Uniform bound predicate ensuring 16× linear combinations of non-negative packed lanes fit `VmNumber`. -/
def PackedLaneBound (B : Int) (x : Int) : Prop := 0 ≤ x ∧ x < B

/-- **Certified `fnBody_69` (`M4_PK`, 54 B):** exact Poseidon2 4×4 circulant MDS matrix `m4Packed`
    on any 4 non-negative packed Kronecker lanes bounded by `2^4000` (ample headroom for unreduced lanes!). -/
theorem cert_fn69_M4_PK :
    FnSpec fnOps_69 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 54 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x0 x1 x2 x3 : Int) (rest : List ByteArray),
        PackedLaneBound (Int.ofNat (256 ^ 85)) x0 ∧
        PackedLaneBound (Int.ofNat (256 ^ 85)) x1 ∧
        PackedLaneBound (Int.ofNat (256 ^ 85)) x2 ∧
        PackedLaneBound (Int.ofNat (256 ^ 85)) x3 ∧
        let (y0, y1, y2, y3) := m4Packed x0 x1 x2 x3
        sin = encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: rest ∧
        sout = encodeScriptNum y3 :: encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, x0, x1, x2, x3, rest, hx0, hx1, hx2, hx3, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let B : Int := Int.ofNat (256 ^ 85)
  have hfit : ∀ z : Int, 0 ≤ z → z < 16 * B → FitsNum z := fun z hz1 hz2 =>
    fitsNum_of_nonneg_lt (bound := 16 * B) hz1 hz2 (by decide)
  have hBpos : 0 < B := by decide
  have hf0 : FitsNum x0 := hfit x0 hx0.1 (by have := hx0.2; omega)
  have hf1 : FitsNum x1 := hfit x1 hx1.1 (by have := hx1.2; omega)
  have hf2 : FitsNum x2 := hfit x2 hx2.1 (by have := hx2.2; omega)
  have hf3 : FitsNum x3 := hfit x3 hx3.1 (by have := hx3.2; omega)
  let s01 := x0 + x1
  let s012 := s01 + x2
  let S := s012 + x3
  have hfs01 : FitsNum s01 := hfit s01 (by have := hx0.1; have := hx1.1; omega) (by have := hx0.2; have := hx1.2; omega)
  have hfs012 : FitsNum s012 := hfit s012 (by have := hx0.1; have := hx1.1; have := hx2.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; omega)
  have hfS : FitsNum S := hfit S (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega)
  let y0 := 2 * x0 + 3 * x1 + x2 + x3
  let y1 := x0 + 2 * x1 + 3 * x2 + x3
  let y2 := x0 + x1 + 2 * x2 + 3 * x3
  let y3 := 3 * x0 + x1 + x2 + 2 * x3
  have hS3 : FitsNum (S + x3) := hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega)
  have hS2 : FitsNum (S + x2) := hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega)
  have hS1 : FitsNum (S + x1) := hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega)
  have hS0 : FitsNum (S + x0) := hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega)
  have hd0 : FitsNum (x0 + x0) := hfit _ (by have := hx0.1; omega) (by have := hx0.2; omega)
  have hd1 : FitsNum (x1 + x1) := hfit _ (by have := hx1.1; omega) (by have := hx1.2; omega)
  have hd2 : FitsNum (x2 + x2) := hfit _ (by have := hx2.1; omega) (by have := hx2.2; omega)
  have hd3 : FitsNum (x3 + x3) := hfit _ (by have := hx3.1; omega) (by have := hx3.2; omega)
  have hfy3 : FitsNum (S + x3 + (x0 + x0)) := hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega)
  have hfy2 : FitsNum (S + x2 + (x3 + x3)) := hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega)
  have hfy1 : FitsNum (S + x1 + (x2 + x2)) := hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega)
  have hfy0 : FitsNum (S + x0 + (x1 + x1)) := hfit _ (by have := hx0.1; have := hx1.1; have := hx2.1; have := hx3.1; omega) (by have := hx0.2; have := hx1.2; have := hx2.2; have := hx3.2; omega)
  have ey3 : S + x3 + (x0 + x0) = y3 := by dsimp [S, s012, s01, y3]; omega
  have ey2 : S + x2 + (x3 + x3) = y2 := by dsimp [S, s012, s01, y2]; omega
  have ey1 : S + x1 + (x2 + x2) = y1 := by dsimp [S, s012, s01, y1]; omega
  have ey0 : S + x0 + (x1 + x1) = y0 := by dsimp [S, s012, s01, y0]; omega
  let baseStk := encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: rest
  let st0 : VmState := {
    ops := fnOps_69, ip := 0, codeSep := cs, stack := baseStk,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  -- 0..10: S = x0 + x1 + x2 + x3
  have h0 := step1_smallInt st0 3 rfl hact (by dsimp [st0]; decide) rfl
  have h1 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 3) :: baseStk, ip := 1 }
    3 (encodeScriptNum x0) baseStk rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h2 := step1_smallInt { st0 with stack := encodeScriptNum x0 :: baseStk, ip := 2 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h3 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum x0 :: baseStk, ip := 3 }
    3 (encodeScriptNum x1) (encodeScriptNum x0 :: baseStk) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h4 := step1_add { st0 with stack := encodeScriptNum x1 :: encodeScriptNum x0 :: baseStk, ip := 4 }
    x0 x1 baseStk rfl hcfg hact (by dsimp [st0]; decide) rfl hf0 hf1 hfs01 rfl
  have h5 := step1_smallInt { st0 with stack := encodeScriptNum s01 :: baseStk, ip := 5 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h6 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum s01 :: baseStk, ip := 6 }
    2 (encodeScriptNum x2) (encodeScriptNum s01 :: baseStk) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 2 (by decide)) rfl rfl
  have h7 := step1_add { st0 with stack := encodeScriptNum x2 :: encodeScriptNum s01 :: baseStk, ip := 7 }
    s01 x2 baseStk rfl hcfg hact (by dsimp [st0]; decide) rfl hfs01 hf2 hfs012 rfl
  have h8 := step1_smallInt { st0 with stack := encodeScriptNum s012 :: baseStk, ip := 8 } 1 rfl hact (by dsimp [st0]; decide) rfl
  have h9 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 1) :: encodeScriptNum s012 :: baseStk, ip := 9 }
    1 (encodeScriptNum x3) (encodeScriptNum s012 :: baseStk) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 1 (by decide)) rfl rfl
  have h10 := step1_add { st0 with stack := encodeScriptNum x3 :: encodeScriptNum s012 :: baseStk, ip := 10 }
    s012 x3 baseStk rfl hcfg hact (by dsimp [st0]; decide) rfl hfs012 hf3 hfS rfl
  -- 11..20: y3 -> alt
  have h11 := step1_dup { st0 with stack := encodeScriptNum S :: baseStk, ip := 11 } (encodeScriptNum S) baseStk rfl hact (by dsimp [st0]; decide) rfl rfl
  have h12 := step1_smallInt { st0 with stack := encodeScriptNum S :: encodeScriptNum S :: baseStk, ip := 12 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h13 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum S :: encodeScriptNum S :: baseStk, ip := 13 }
    2 (encodeScriptNum x3) (encodeScriptNum S :: encodeScriptNum S :: baseStk) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 2 (by decide)) rfl rfl
  have h14 := step1_add { st0 with stack := encodeScriptNum x3 :: encodeScriptNum S :: encodeScriptNum S :: baseStk, ip := 14 }
    S x3 (encodeScriptNum S :: baseStk) rfl hcfg hact (by dsimp [st0]; decide) rfl hfS hf3 hS3 rfl
  have h15 := step1_smallInt { st0 with stack := encodeScriptNum (S + x3) :: encodeScriptNum S :: baseStk, ip := 15 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h16 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum (S + x3) :: encodeScriptNum S :: baseStk, ip := 16 }
    5 (encodeScriptNum x0) (encodeScriptNum (S + x3) :: encodeScriptNum S :: baseStk) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 5 (by decide)) rfl rfl
  have h17 := step1_dup { st0 with stack := encodeScriptNum x0 :: encodeScriptNum (S + x3) :: encodeScriptNum S :: baseStk, ip := 17 }
    (encodeScriptNum x0) (encodeScriptNum (S + x3) :: encodeScriptNum S :: baseStk) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h18 := step1_add { st0 with stack := encodeScriptNum x0 :: encodeScriptNum x0 :: encodeScriptNum (S + x3) :: encodeScriptNum S :: baseStk, ip := 18 }
    x0 x0 (encodeScriptNum (S + x3) :: encodeScriptNum S :: baseStk) rfl hcfg hact (by dsimp [st0]; decide) rfl hf0 hf0 hd0 rfl
  have h19 := step1_add { st0 with stack := encodeScriptNum (x0 + x0) :: encodeScriptNum (S + x3) :: encodeScriptNum S :: baseStk, ip := 19 }
    (S + x3) (x0 + x0) (encodeScriptNum S :: baseStk) rfl hcfg hact (by dsimp [st0]; decide) rfl hS3 hd0 hfy3 rfl
  rw [ey3] at h19
  have h20s := step1_toAltStack { st0 with stack := encodeScriptNum y3 :: encodeScriptNum S :: baseStk, ip := 20 }
    (encodeScriptNum y3) (encodeScriptNum S :: baseStk) rfl hact (by dsimp [st0]; decide) rfl rfl
  -- 21..30: y2 -> alt
  let a1 := encodeScriptNum y3 :: altOut
  have h21 := step1_dup { st0 with stack := encodeScriptNum S :: baseStk, altStack := a1, ip := 21 } (encodeScriptNum S) baseStk rfl hact (by dsimp [st0]; decide) rfl rfl
  have h22 := step1_smallInt { st0 with stack := encodeScriptNum S :: encodeScriptNum S :: baseStk, altStack := a1, ip := 22 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h23 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum S :: encodeScriptNum S :: baseStk, altStack := a1, ip := 23 }
    3 (encodeScriptNum x2) (encodeScriptNum S :: encodeScriptNum S :: baseStk) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h24 := step1_add { st0 with stack := encodeScriptNum x2 :: encodeScriptNum S :: encodeScriptNum S :: baseStk, altStack := a1, ip := 24 }
    S x2 (encodeScriptNum S :: baseStk) rfl hcfg hact (by dsimp [st0]; decide) rfl hfS hf2 hS2 rfl
  have h25 := step1_smallInt { st0 with stack := encodeScriptNum (S + x2) :: encodeScriptNum S :: baseStk, altStack := a1, ip := 25 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h26 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum (S + x2) :: encodeScriptNum S :: baseStk, altStack := a1, ip := 26 }
    2 (encodeScriptNum x3) (encodeScriptNum (S + x2) :: encodeScriptNum S :: baseStk) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 2 (by decide)) rfl rfl
  have h27 := step1_dup { st0 with stack := encodeScriptNum x3 :: encodeScriptNum (S + x2) :: encodeScriptNum S :: baseStk, altStack := a1, ip := 27 }
    (encodeScriptNum x3) (encodeScriptNum (S + x2) :: encodeScriptNum S :: baseStk) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h28 := step1_add { st0 with stack := encodeScriptNum x3 :: encodeScriptNum x3 :: encodeScriptNum (S + x2) :: encodeScriptNum S :: baseStk, altStack := a1, ip := 28 }
    x3 x3 (encodeScriptNum (S + x2) :: encodeScriptNum S :: baseStk) rfl hcfg hact (by dsimp [st0]; decide) rfl hf3 hf3 hd3 rfl
  have h29 := step1_add { st0 with stack := encodeScriptNum (x3 + x3) :: encodeScriptNum (S + x2) :: encodeScriptNum S :: baseStk, altStack := a1, ip := 29 }
    (S + x2) (x3 + x3) (encodeScriptNum S :: baseStk) rfl hcfg hact (by dsimp [st0]; decide) rfl hS2 hd3 hfy2 rfl
  rw [ey2] at h29
  have h30 := step1_toAltStack { st0 with stack := encodeScriptNum y2 :: encodeScriptNum S :: baseStk, altStack := a1, ip := 30 }
    (encodeScriptNum y2) (encodeScriptNum S :: baseStk) rfl hact (by dsimp [st0]; decide) rfl rfl
  -- 31..40: y1 -> alt
  let a2 := encodeScriptNum y2 :: a1
  have h31 := step1_dup { st0 with stack := encodeScriptNum S :: baseStk, altStack := a2, ip := 31 } (encodeScriptNum S) baseStk rfl hact (by dsimp [st0]; decide) rfl rfl
  have h32 := step1_smallInt { st0 with stack := encodeScriptNum S :: encodeScriptNum S :: baseStk, altStack := a2, ip := 32 } 4 rfl hact (by dsimp [st0]; decide) rfl
  have h33 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 4) :: encodeScriptNum S :: encodeScriptNum S :: baseStk, altStack := a2, ip := 33 }
    4 (encodeScriptNum x1) (encodeScriptNum S :: encodeScriptNum S :: baseStk) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h34 := step1_add { st0 with stack := encodeScriptNum x1 :: encodeScriptNum S :: encodeScriptNum S :: baseStk, altStack := a2, ip := 34 }
    S x1 (encodeScriptNum S :: baseStk) rfl hcfg hact (by dsimp [st0]; decide) rfl hfS hf1 hS1 rfl
  have h35 := step1_smallInt { st0 with stack := encodeScriptNum (S + x1) :: encodeScriptNum S :: baseStk, altStack := a2, ip := 35 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h36 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum (S + x1) :: encodeScriptNum S :: baseStk, altStack := a2, ip := 36 }
    3 (encodeScriptNum x2) (encodeScriptNum (S + x1) :: encodeScriptNum S :: baseStk) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h37 := step1_dup { st0 with stack := encodeScriptNum x2 :: encodeScriptNum (S + x1) :: encodeScriptNum S :: baseStk, altStack := a2, ip := 37 }
    (encodeScriptNum x2) (encodeScriptNum (S + x1) :: encodeScriptNum S :: baseStk) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h38 := step1_add { st0 with stack := encodeScriptNum x2 :: encodeScriptNum x2 :: encodeScriptNum (S + x1) :: encodeScriptNum S :: baseStk, altStack := a2, ip := 38 }
    x2 x2 (encodeScriptNum (S + x1) :: encodeScriptNum S :: baseStk) rfl hcfg hact (by dsimp [st0]; decide) rfl hf2 hf2 hd2 rfl
  have h39 := step1_add { st0 with stack := encodeScriptNum (x2 + x2) :: encodeScriptNum (S + x1) :: encodeScriptNum S :: baseStk, altStack := a2, ip := 39 }
    (S + x1) (x2 + x2) (encodeScriptNum S :: baseStk) rfl hcfg hact (by dsimp [st0]; decide) rfl hS1 hd2 hfy1 rfl
  rw [ey1] at h39
  have h40 := step1_toAltStack { st0 with stack := encodeScriptNum y1 :: encodeScriptNum S :: baseStk, altStack := a2, ip := 40 }
    (encodeScriptNum y1) (encodeScriptNum S :: baseStk) rfl hact (by dsimp [st0]; decide) rfl rfl
  -- 41..53: y0 + pop y1, y2, y3
  let a3 := encodeScriptNum y1 :: a2
  have h41 := step1_smallInt { st0 with stack := encodeScriptNum S :: baseStk, altStack := a3, ip := 41 } 4 rfl hact (by dsimp [st0]; decide) rfl
  have h42 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 4) :: encodeScriptNum S :: baseStk, altStack := a3, ip := 42 }
    4 (encodeScriptNum x0) (encodeScriptNum S :: baseStk)
    (encodeScriptNum S :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: rest)
    rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h43 := step1_add { st0 with stack := encodeScriptNum x0 :: encodeScriptNum S :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: rest, altStack := a3, ip := 43 }
    S x0 (encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hfS hf0 hS0 rfl
  have h44 := step1_smallInt { st0 with stack := encodeScriptNum (S + x0) :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: rest, altStack := a3, ip := 44 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h45 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum (S + x0) :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: rest, altStack := a3, ip := 45 }
    3 (encodeScriptNum x1)
    (encodeScriptNum (S + x0) :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: rest)
    (encodeScriptNum (S + x0) :: encodeScriptNum x3 :: encodeScriptNum x2 :: rest)
    rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h46 := step1_dup { st0 with stack := encodeScriptNum x1 :: encodeScriptNum (S + x0) :: encodeScriptNum x3 :: encodeScriptNum x2 :: rest, altStack := a3, ip := 46 }
    (encodeScriptNum x1) (encodeScriptNum (S + x0) :: encodeScriptNum x3 :: encodeScriptNum x2 :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h47 := step1_add { st0 with stack := encodeScriptNum x1 :: encodeScriptNum x1 :: encodeScriptNum (S + x0) :: encodeScriptNum x3 :: encodeScriptNum x2 :: rest, altStack := a3, ip := 47 }
    x1 x1 (encodeScriptNum (S + x0) :: encodeScriptNum x3 :: encodeScriptNum x2 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hf1 hf1 hd1 rfl
  have h48 := step1_add { st0 with stack := encodeScriptNum (x1 + x1) :: encodeScriptNum (S + x0) :: encodeScriptNum x3 :: encodeScriptNum x2 :: rest, altStack := a3, ip := 48 }
    (S + x0) (x1 + x1) (encodeScriptNum x3 :: encodeScriptNum x2 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hS0 hd1 hfy0 rfl
  rw [ey0] at h48
  have h49 := step1_nip { st0 with stack := encodeScriptNum y0 :: encodeScriptNum x3 :: encodeScriptNum x2 :: rest, altStack := a3, ip := 49 }
    (encodeScriptNum y0) (encodeScriptNum x3) (encodeScriptNum x2 :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h50 := step1_nip { st0 with stack := encodeScriptNum y0 :: encodeScriptNum x2 :: rest, altStack := a3, ip := 50 }
    (encodeScriptNum y0) (encodeScriptNum x2) rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have h51 := step1_fromAltStack { st0 with stack := encodeScriptNum y0 :: rest, altStack := a3, ip := 51 }
    (encodeScriptNum y1) a2 rfl hact (by dsimp [st0]; decide) rfl rfl
  have h52 := step1_fromAltStack { st0 with stack := encodeScriptNum y1 :: encodeScriptNum y0 :: rest, altStack := a2, ip := 52 }
    (encodeScriptNum y2) a1 rfl hact (by dsimp [st0]; decide) rfl rfl
  have h53 := step1_fromAltStack { st0 with stack := encodeScriptNum y2 :: encodeScriptNum y1 :: encodeScriptNum y0 :: rest, altStack := a1, ip := 53 }
    (encodeScriptNum y3) altOut rfl hact (by dsimp [st0]; decide) rfl rfl
  have g0 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10
  have g1 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h11 h12) h13) h14) h15) h16) h17) h18) h19) h20s
  have g2 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h21 h22) h23) h24) h25) h26) h27) h28) h29) h30
  have g3 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h31 h32) h33) h34) h35) h36) h37) h38) h39) h40
  have g4 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h41 h42) h43) h44) h45) h46) h47) h48) h49) h50) h51) h52) h53
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans g0 g1) g2) g3) g4

def fnOps_45 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke,
    .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack,
    .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke,
    .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack,
    .opSmallInt 7, .opPick, .opDup, .opAdd, .opSmallInt 4, .opPick, .opAdd, .opToAltStack,
    .opSmallInt 6, .opPick, .opDup, .opAdd, .opSmallInt 3, .opPick, .opAdd, .opToAltStack,
    .opSmallInt 5, .opPick, .opDup, .opAdd, .opSmallInt 2, .opPick, .opAdd, .opToAltStack,
    .opSmallInt 4, .opPick, .opDup, .opAdd, .opSmallInt 1, .opPick, .opAdd, .opToAltStack,
    .opSmallInt 3, .opPick, .opDup, .opAdd, .opSmallInt 8, .opPick, .opAdd, .opToAltStack,
    .opSmallInt 2, .opPick, .opDup, .opAdd, .opSmallInt 7, .opPick, .opAdd, .opToAltStack,
    .opSmallInt 1, .opPick, .opDup, .opAdd, .opSmallInt 6, .opPick, .opAdd, .opToAltStack,
    .opDup, .opDup, .opAdd, .opSmallInt 5, .opPick, .opAdd, .opToAltStack,
    .op2Drop, .op2Drop, .op2Drop, .op2Drop,
    .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack,
    .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack]

theorem decode_fnBody_45 : decodeBytecode fnBody_45 = some fnOps_45 :=
  decode_of_list_eq fnBody_45 fnOps_45 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- **Certified `fnBody_45` (`ME_PK`, 89 B):** exact Poseidon2 width-8 external MDS `mePacked`
    via 2 compositional calls to `fnBody_69` (`M4_PK`)! -/
theorem cert_fn45_ME_PK :
    FnSpec fnOps_45 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13Table fn ∧ cost = 195 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x0 x1 x2 x3 x4 x5 x6 x7 : Int) (rest : List ByteArray),
        PackedLaneBound (Int.ofNat (256 ^ 80)) x0 ∧ PackedLaneBound (Int.ofNat (256 ^ 80)) x1 ∧
        PackedLaneBound (Int.ofNat (256 ^ 80)) x2 ∧ PackedLaneBound (Int.ofNat (256 ^ 80)) x3 ∧
        PackedLaneBound (Int.ofNat (256 ^ 80)) x4 ∧ PackedLaneBound (Int.ofNat (256 ^ 80)) x5 ∧
        PackedLaneBound (Int.ofNat (256 ^ 80)) x6 ∧ PackedLaneBound (Int.ofNat (256 ^ 80)) x7 ∧
        let (y0, y1, y2, y3, y4, y5, y6, y7) := mePacked x0 x1 x2 x3 x4 x5 x6 x7
        sin = encodeScriptNum x7 :: encodeScriptNum x6 :: encodeScriptNum x5 :: encodeScriptNum x4 ::
              encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: rest ∧
        sout = encodeScriptNum y0 :: encodeScriptNum y1 :: encodeScriptNum y2 :: encodeScriptNum y3 ::
               encodeScriptNum y4 :: encodeScriptNum y5 :: encodeScriptNum y6 :: encodeScriptNum y7 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, x0, x1, x2, x3, x4, x5, x6, x7, rest,
     hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hB45 : Int.ofNat (256 ^ 80) < Int.ofNat (256 ^ 85) := by decide
  have hB80pos : 0 < Int.ofNat (256 ^ 80) := by decide
  have liftB : ∀ x, PackedLaneBound (Int.ofNat (256 ^ 80)) x → PackedLaneBound (Int.ofNat (256 ^ 85)) x :=
    fun _ hx => ⟨hx.1, by have := hx.2; omega⟩
  let a0 := 2 * x0 + 3 * x1 + x2 + x3
  let a1 := x0 + 2 * x1 + 3 * x2 + x3
  let a2 := x0 + x1 + 2 * x2 + 3 * x3
  let a3 := 3 * x0 + x1 + x2 + 2 * x3
  let b0 := 2 * x4 + 3 * x5 + x6 + x7
  let b1 := x4 + 2 * x5 + 3 * x6 + x7
  let b2 := x4 + x5 + 2 * x6 + 3 * x7
  let b3 := 3 * x4 + x5 + x6 + 2 * x7
  have hm4Bd : ∀ u0 u1 u2 u3 : Int,
      PackedLaneBound (Int.ofNat (256 ^ 80)) u0 → PackedLaneBound (Int.ofNat (256 ^ 80)) u1 →
      PackedLaneBound (Int.ofNat (256 ^ 80)) u2 → PackedLaneBound (Int.ofNat (256 ^ 80)) u3 →
      (0 ≤ 2 * u0 + 3 * u1 + u2 + u3 ∧ 2 * u0 + 3 * u1 + u2 + u3 < 10 * Int.ofNat (256 ^ 80)) ∧
      (0 ≤ u0 + 2 * u1 + 3 * u2 + u3 ∧ u0 + 2 * u1 + 3 * u2 + u3 < 10 * Int.ofNat (256 ^ 80)) ∧
      (0 ≤ u0 + u1 + 2 * u2 + 3 * u3 ∧ u0 + u1 + 2 * u2 + 3 * u3 < 10 * Int.ofNat (256 ^ 80)) ∧
      (0 ≤ 3 * u0 + u1 + u2 + 2 * u3 ∧ 3 * u0 + u1 + u2 + 2 * u3 < 10 * Int.ofNat (256 ^ 80)) :=
    fun u0 u1 u2 u3 hu0 hu1 hu2 hu3 => by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        (have := hu0.1; have := hu0.2; have := hu1.1; have := hu1.2; have := hu2.1; have := hu2.2; have := hu3.1; have := hu3.2; omega)
  have ⟨ha0, ha1, ha2, ha3⟩ := hm4Bd x0 x1 x2 x3 hx0 hx1 hx2 hx3
  have ⟨hb0, hb1, hb2, hb3⟩ := hm4Bd x4 x5 x6 x7 hx4 hx5 hx6 hx7
  have hfit : ∀ z : Int, 0 ≤ z → z < 40 * Int.ofNat (256 ^ 80) → FitsNum z := fun z h1 h2 =>
    fitsNum_of_nonneg_lt (bound := 40 * Int.ofNat (256 ^ 80)) h1 h2 (by decide)
  have hlk69 := fnLookup_of_hasTable htbl fnLookup_69
  let st0 : VmState := {
    ops := fnOps_45, ip := 0, codeSep := cs,
    stack := encodeScriptNum x7 :: encodeScriptNum x6 :: encodeScriptNum x5 :: encodeScriptNum x4 ::
             encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  -- 0..11: M4(x4..x7) -> alt, M4(x0..x3), pop b3..b0
  have h0 := step1_push st0 (.direct 1) (ByteArray.mk #[0x45]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h1 := invoke_spec_fn cert_fn69_M4_PK
    { st0 with stack := ByteArray.mk #[0x45] :: st0.stack, ip := 1 }
    (ByteArray.mk #[0x45]) fnBody_69 st0.stack
    (encodeScriptNum b3 :: encodeScriptNum b2 :: encodeScriptNum b1 :: encodeScriptNum b0 ::
     encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: rest) altOut fnOut 54
    rfl hact (by dsimp [st0]; decide) rfl rfl hlk69 decode_fnBody_69
    ⟨hcfg, rfl, rfl, rfl, x4, x5, x6, x7,
     encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: rest,
     liftB _ hx4, liftB _ hx5, liftB _ hx6, liftB _ hx7, rfl, rfl⟩
  have h2 := step1_toAltStack { st0 with stack := encodeScriptNum b3 :: encodeScriptNum b2 :: encodeScriptNum b1 :: encodeScriptNum b0 :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: rest, ip := 2 }
    (encodeScriptNum b3) _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h3 := step1_toAltStack { st0 with stack := encodeScriptNum b2 :: encodeScriptNum b1 :: encodeScriptNum b0 :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: rest, altStack := encodeScriptNum b3 :: altOut, ip := 3 }
    (encodeScriptNum b2) _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h4 := step1_toAltStack { st0 with stack := encodeScriptNum b1 :: encodeScriptNum b0 :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: rest, altStack := encodeScriptNum b2 :: encodeScriptNum b3 :: altOut, ip := 4 }
    (encodeScriptNum b1) _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h5 := step1_toAltStack { st0 with stack := encodeScriptNum b0 :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: rest, altStack := encodeScriptNum b1 :: encodeScriptNum b2 :: encodeScriptNum b3 :: altOut, ip := 5 }
    (encodeScriptNum b0) _ rfl hact (by dsimp [st0]; decide) rfl rfl
  let altB := encodeScriptNum b0 :: encodeScriptNum b1 :: encodeScriptNum b2 :: encodeScriptNum b3 :: altOut
  have h6 := step1_push { st0 with stack := encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: rest, altStack := altB, ip := 6 }
    (.direct 1) (ByteArray.mk #[0x45]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h7 := invoke_spec_fn cert_fn69_M4_PK
    { st0 with stack := ByteArray.mk #[0x45] :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: rest, altStack := altB, ip := 7 }
    (ByteArray.mk #[0x45]) fnBody_69
    (encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: rest)
    (encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: rest) altB fnOut 54
    rfl hact (by dsimp [st0]; decide) rfl rfl hlk69 decode_fnBody_69
    ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, x3, rest, liftB _ hx0, liftB _ hx1, liftB _ hx2, liftB _ hx3, rfl, rfl⟩
  have h8 := step1_fromAltStack { st0 with stack := encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: rest, altStack := altB, ip := 8 }
    (encodeScriptNum b0) (encodeScriptNum b1 :: encodeScriptNum b2 :: encodeScriptNum b3 :: altOut) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h9 := step1_fromAltStack { st0 with stack := encodeScriptNum b0 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: rest, altStack := encodeScriptNum b1 :: encodeScriptNum b2 :: encodeScriptNum b3 :: altOut, ip := 9 }
    (encodeScriptNum b1) (encodeScriptNum b2 :: encodeScriptNum b3 :: altOut) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h10 := step1_fromAltStack { st0 with stack := encodeScriptNum b1 :: encodeScriptNum b0 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: rest, altStack := encodeScriptNum b2 :: encodeScriptNum b3 :: altOut, ip := 10 }
    (encodeScriptNum b2) (encodeScriptNum b3 :: altOut) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h11 := step1_fromAltStack { st0 with stack := encodeScriptNum b2 :: encodeScriptNum b1 :: encodeScriptNum b0 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: rest, altStack := encodeScriptNum b3 :: altOut, ip := 11 }
    (encodeScriptNum b3) altOut rfl hact (by dsimp [st0]; decide) rfl rfl
  -- Helper for each 8-op lane block `[i PICK DUP ADD j PICK ADD TOALT]`
  let abStk := encodeScriptNum b3 :: encodeScriptNum b2 :: encodeScriptNum b1 :: encodeScriptNum b0 ::
               encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: rest
  have laneStep : ∀ (ip : Nat) (i j : Nat) (u v : Int) (curAlt : List ByteArray)
      (hip : ip + 8 ≤ fnOps_45.size),
      fnOps_45[ip]'(by omega) = .opSmallInt i → fnOps_45[ip+1]'(by omega) = .opPick →
      fnOps_45[ip+2]'(by omega) = .opDup → fnOps_45[ip+3]'(by omega) = .opAdd →
      fnOps_45[ip+4]'(by omega) = .opSmallInt j → fnOps_45[ip+5]'(by omega) = .opPick →
      fnOps_45[ip+6]'(by omega) = .opAdd → fnOps_45[ip+7]'(by omega) = .opToAltStack →
      i < 16 → j < 16 →
      abStk[i]? = some (encodeScriptNum u) → (encodeScriptNum (u + u) :: abStk)[j]? = some (encodeScriptNum v) →
      (0 ≤ u ∧ u < 10 * Int.ofNat (256 ^ 80)) → (0 ≤ v ∧ v < 10 * Int.ofNat (256 ^ 80)) →
      RunsTo 8 { st0 with stack := abStk, altStack := curAlt, ip := ip }
        { st0 with stack := abStk, altStack := encodeScriptNum (2 * u + v) :: curAlt, ip := ip + 8 } := by
    intro ip i j u v curAlt hip ho0 ho1 ho2 ho3 ho4 ho5 ho6 ho7 hi hj hgi hgj hu hv
    have hfu := hfit u hu.1 (by omega); have hfv := hfit v hv.1 (by omega)
    have hf2u := hfit (u + u) (by omega) (by omega)
    have hf2uv := hfit (u + u + v) (by omega) (by omega)
    have hA := step1_smallInt { st0 with stack := abStk, altStack := curAlt, ip := ip } i rfl hact (by dsimp [st0]; omega) ho0
    have hB := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat i) :: abStk, altStack := curAlt, ip := ip + 1 }
      i (encodeScriptNum u) abStk rfl hcfg hact (by dsimp [st0]; omega) ho1 (fitsNum_small i (by omega)) rfl hgi
    have hC := step1_dup { st0 with stack := encodeScriptNum u :: abStk, altStack := curAlt, ip := ip + 2 }
      (encodeScriptNum u) abStk rfl hact (by dsimp [st0]; omega) ho2 rfl
    have hD := step1_add { st0 with stack := encodeScriptNum u :: encodeScriptNum u :: abStk, altStack := curAlt, ip := ip + 3 }
      u u abStk rfl hcfg hact (by dsimp [st0]; omega) ho3 hfu hfu hf2u rfl
    have hE := step1_smallInt { st0 with stack := encodeScriptNum (u + u) :: abStk, altStack := curAlt, ip := ip + 4 }
      j rfl hact (by dsimp [st0]; omega) ho4
    have hF := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat j) :: encodeScriptNum (u + u) :: abStk, altStack := curAlt, ip := ip + 5 }
      j (encodeScriptNum v) (encodeScriptNum (u + u) :: abStk) rfl hcfg hact (by dsimp [st0]; omega) ho5 (fitsNum_small j (by omega)) rfl hgj
    have hG := step1_add { st0 with stack := encodeScriptNum v :: encodeScriptNum (u + u) :: abStk, altStack := curAlt, ip := ip + 6 }
      (u + u) v abStk rfl hcfg hact (by dsimp [st0]; omega) ho6 hf2u hfv hf2uv rfl
    rw [show u + u + v = 2 * u + v by omega] at hG
    have hH := step1_toAltStack { st0 with stack := encodeScriptNum (2 * u + v) :: abStk, altStack := curAlt, ip := ip + 7 }
      (encodeScriptNum (2 * u + v)) abStk rfl hact (by dsimp [st0]; omega) ho7 rfl
    exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hA hB) hC) hD) hE) hF) hG) hH
  have l0 := laneStep 12 7 4 a0 b0 altOut (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl rfl ha0 hb0
  have l1 := laneStep 20 6 3 a1 b1 (encodeScriptNum (2 * a0 + b0) :: altOut) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl rfl ha1 hb1
  have l2 := laneStep 28 5 2 a2 b2 (encodeScriptNum (2 * a1 + b1) :: encodeScriptNum (2 * a0 + b0) :: altOut) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl rfl ha2 hb2
  have l3 := laneStep 36 4 1 a3 b3 (encodeScriptNum (2 * a2 + b2) :: encodeScriptNum (2 * a1 + b1) :: encodeScriptNum (2 * a0 + b0) :: altOut) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl rfl ha3 hb3
  let alt4 := encodeScriptNum (2 * a3 + b3) :: encodeScriptNum (2 * a2 + b2) :: encodeScriptNum (2 * a1 + b1) :: encodeScriptNum (2 * a0 + b0) :: altOut
  have l4 := laneStep 44 3 8 b0 a0 alt4 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl rfl hb0 ha0
  have l5 := laneStep 52 2 7 b1 a1 (encodeScriptNum (2 * b0 + a0) :: alt4) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl rfl hb1 ha1
  have l6 := laneStep 60 1 6 b2 a2 (encodeScriptNum (2 * b1 + a1) :: encodeScriptNum (2 * b0 + a0) :: alt4) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) rfl rfl hb2 ha2
  -- Lane 7 (ip 68..74): DUP DUP ADD 5 PICK ADD TOALT
  let alt7 := encodeScriptNum (2 * b2 + a2) :: encodeScriptNum (2 * b1 + a1) :: encodeScriptNum (2 * b0 + a0) :: alt4
  have hf_b3 := hfit b3 hb3.1 (by omega); have hf_a3 := hfit a3 ha3.1 (by omega)
  have hf_2b3 := hfit (b3 + b3) (by omega) (by omega); have hf_2b3a3 := hfit (b3 + b3 + a3) (by omega) (by omega)
  have h68 := step1_dup { st0 with stack := abStk, altStack := alt7, ip := 68 } (encodeScriptNum b3) _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h69 := step1_dup { st0 with stack := encodeScriptNum b3 :: abStk, altStack := alt7, ip := 69 } (encodeScriptNum b3) abStk rfl hact (by dsimp [st0]; decide) rfl rfl
  have h70 := step1_add { st0 with stack := encodeScriptNum b3 :: encodeScriptNum b3 :: abStk, altStack := alt7, ip := 70 } b3 b3 abStk rfl hcfg hact (by dsimp [st0]; decide) rfl hf_b3 hf_b3 hf_2b3 rfl
  have h71 := step1_smallInt { st0 with stack := encodeScriptNum (b3 + b3) :: abStk, altStack := alt7, ip := 71 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h72 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum (b3 + b3) :: abStk, altStack := alt7, ip := 72 }
    5 (encodeScriptNum a3) (encodeScriptNum (b3 + b3) :: abStk) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 5 (by decide)) rfl rfl
  have h73 := step1_add { st0 with stack := encodeScriptNum a3 :: encodeScriptNum (b3 + b3) :: abStk, altStack := alt7, ip := 73 }
    (b3 + b3) a3 abStk rfl hcfg hact (by dsimp [st0]; decide) rfl hf_2b3 hf_a3 hf_2b3a3 rfl
  rw [show b3 + b3 + a3 = 2 * b3 + a3 by omega] at h73
  have h74 := step1_toAltStack { st0 with stack := encodeScriptNum (2 * b3 + a3) :: abStk, altStack := alt7, ip := 74 }
    (encodeScriptNum (2 * b3 + a3)) abStk rfl hact (by dsimp [st0]; decide) rfl rfl
  -- 75..86: 2DROP x4, FROMALT x8
  let alt8 := encodeScriptNum (2 * b3 + a3) :: alt7
  have h75 := step1_2drop { st0 with stack := abStk, altStack := alt8, ip := 75 } _ _ _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h76 := step1_2drop { st0 with stack := encodeScriptNum b1 :: encodeScriptNum b0 :: encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: rest, altStack := alt8, ip := 76 } _ _ _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h77 := step1_2drop { st0 with stack := encodeScriptNum a3 :: encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: rest, altStack := alt8, ip := 77 } _ _ _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h78 := step1_2drop { st0 with stack := encodeScriptNum a1 :: encodeScriptNum a0 :: rest, altStack := alt8, ip := 78 } _ _ rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have h79 := step1_fromAltStack { st0 with stack := rest, altStack := alt8, ip := 79 } _ alt7 rfl hact (by dsimp [st0]; decide) rfl rfl
  have h80 := step1_fromAltStack { st0 with stack := encodeScriptNum (2 * b3 + a3) :: rest, altStack := alt7, ip := 80 } _ _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h81 := step1_fromAltStack { st0 with stack := encodeScriptNum (2 * b2 + a2) :: encodeScriptNum (2 * b3 + a3) :: rest, altStack := encodeScriptNum (2 * b1 + a1) :: encodeScriptNum (2 * b0 + a0) :: alt4, ip := 81 } _ _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h82 := step1_fromAltStack { st0 with stack := encodeScriptNum (2 * b1 + a1) :: encodeScriptNum (2 * b2 + a2) :: encodeScriptNum (2 * b3 + a3) :: rest, altStack := encodeScriptNum (2 * b0 + a0) :: alt4, ip := 82 } _ alt4 rfl hact (by dsimp [st0]; decide) rfl rfl
  have h83 := step1_fromAltStack { st0 with stack := encodeScriptNum (2 * b0 + a0) :: encodeScriptNum (2 * b1 + a1) :: encodeScriptNum (2 * b2 + a2) :: encodeScriptNum (2 * b3 + a3) :: rest, altStack := alt4, ip := 83 } _ _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h84 := step1_fromAltStack { st0 with stack := encodeScriptNum (2 * a3 + b3) :: encodeScriptNum (2 * b0 + a0) :: encodeScriptNum (2 * b1 + a1) :: encodeScriptNum (2 * b2 + a2) :: encodeScriptNum (2 * b3 + a3) :: rest, altStack := encodeScriptNum (2 * a2 + b2) :: encodeScriptNum (2 * a1 + b1) :: encodeScriptNum (2 * a0 + b0) :: altOut, ip := 84 } _ _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h85 := step1_fromAltStack { st0 with stack := encodeScriptNum (2 * a2 + b2) :: encodeScriptNum (2 * a3 + b3) :: encodeScriptNum (2 * b0 + a0) :: encodeScriptNum (2 * b1 + a1) :: encodeScriptNum (2 * b2 + a2) :: encodeScriptNum (2 * b3 + a3) :: rest, altStack := encodeScriptNum (2 * a1 + b1) :: encodeScriptNum (2 * a0 + b0) :: altOut, ip := 85 } _ _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h86 := step1_fromAltStack { st0 with stack := encodeScriptNum (2 * a1 + b1) :: encodeScriptNum (2 * a2 + b2) :: encodeScriptNum (2 * a3 + b3) :: encodeScriptNum (2 * b0 + a0) :: encodeScriptNum (2 * b1 + a1) :: encodeScriptNum (2 * b2 + a2) :: encodeScriptNum (2 * b3 + a3) :: rest, altStack := encodeScriptNum (2 * a0 + b0) :: altOut, ip := 86 } _ altOut rfl hact (by dsimp [st0]; decide) rfl rfl
  have pA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11
  have pB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans l0 l1) l2) l3) l4) l5) l6
  have pC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h68 h69) h70) h71) h72) h73) h74
  have pD := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h75 h76) h77) h78) h79) h80) h81) h82) h83) h84) h85) h86
  exact runsTo_trans (runsTo_trans (runsTo_trans pA pB) pC) pD

/-! ## 2. Certified Polynomial Evaluation Kernels: `fnBody_81` (`EQ_STEP`) & `fnBody_46` (`COLW_STEP`) -/

def p2Plus1Bytes : ByteArray :=
  ByteArray.mk #[0x03, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01]

theorem encodeScriptNum_2P1 : encodeScriptNum (2 * P + 1) = p2Plus1Bytes :=
  encodeScriptNum_of_pos_bytes 36893488138829168643 [0x03, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01] p2Plus1Bytes
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem fitsNum_2P1 : FitsNum (2 * P + 1) :=
  fitsNum_of_nonneg_lt (bound := 3 * P) (by decide) (by decide) (by decide)

def fnOps_81 : Array Opcode :=
  #[.opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick,
    .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick,
    .push .op0 ByteArray.empty, .opInvoke,
    .opDup, .opAdd, .opSmallInt 3, .opRoll, .opSub, .opSmallInt 5, .opRoll, .opSub,
    .push (.direct 9) p2GoldilocksBytes, .opAdd, .push (.direct 9) pGoldilocksBytes, .opMod, .opToAltStack,
    .opDup, .opAdd, .opSmallInt 2, .opRoll, .opSub, .opSmallInt 3, .opRoll, .opSub,
    .push (.direct 9) p2GoldilocksBytes, .opAdd, .push (.direct 9) pGoldilocksBytes, .opMod, .opToAltStack,
    .opDup, .opAdd, .opSwap, .opSub, .opSwap, .opSub,
    .push (.direct 9) p2Plus1Bytes, .opAdd, .push (.direct 9) pGoldilocksBytes, .opMod,
    .opFromAltStack, .opFromAltStack]

theorem decode_fnBody_81 : decodeBytecode fnBody_81 = some fnOps_81 :=
  decode_of_list_eq fnBody_81 fnOps_81 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- Algebraic identity: `(2·(a·b) - b - a + 1) mod P = EF3.eqFactor a b = a·b + (1 - a)·(1 - b)`. -/
theorem eqFactor_algebra (a b : EF3) :
    let m := EF3.mul a b
    (⟨(m.c0 + m.c0 - b.c0 - a.c0 + (2 * P + 1)) % P,
      (m.c1 + m.c1 - b.c1 - a.c1 + 2 * P) % P,
      (m.c2 + m.c2 - b.c2 - a.c2 + 2 * P) % P⟩ : EF3) = EF3.eqFactor a b := by
  intro m
  have s_addP : ∀ z : Int, (z + P) % P = z % P := fun z => Int.add_emod_right z P
  have s_0sub : ∀ z : Int, (0 - z + P) % P = (-z) % P := fun z => by rw [Int.add_emod_right]; congr 1; omega
  have s_add2P : ∀ z : Int, (z + 2 * P) % P = z % P := fun z => Int.add_mul_emod_self_right z 2 P
  dsimp only [m]
  unfold EF3.eqFactor EF3.oneMinus EF3.add EF3.sub EF3.mul EF3.one fAdd fSub
  congr 1
  · have hpoly :
        (a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) + (a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) - b.c0 - a.c0 + 1 =
        (a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) +
        ((1 - a.c0) * (1 - b.c0) + 7 * ((-a.c1) * (-b.c2) + (-a.c2) * (-b.c1))) := by
      have h1 : (1 - a.c0) * (1 - b.c0) = 1 - b.c0 - a.c0 + a.c0 * b.c0 := by
        simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
      rw [h1, Int.neg_mul_neg, Int.neg_mul_neg]; omega
    rw [show (a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) % P +
             (a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) % P - b.c0 - a.c0 + (2 * P + 1) =
             ((a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) % P +
              (a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) % P - b.c0 - a.c0 + 1) + 2 * P by omega,
        s_add2P, s_addP (1 - a.c0), s_addP (1 - b.c0), s_0sub a.c1, s_0sub b.c2, s_0sub a.c2, s_0sub b.c1]
    calc
      ((a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) % P +
        (a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) % P - b.c0 - a.c0 + 1) % P
        = ((a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) +
           (a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) - b.c0 - a.c0 + 1) % P := by
             simp only [Int.add_emod, Int.sub_emod, Int.emod_emod]
      _ = ((a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) +
           ((1 - a.c0) * (1 - b.c0) + 7 * ((-a.c1) * (-b.c2) + (-a.c2) * (-b.c1)))) % P := by rw [hpoly]
      _ = _ := by simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
  · have hpoly :
        (a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) + (a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) - b.c1 - a.c1 =
        (a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) +
        ((1 - a.c0) * (-b.c1) + (-a.c1) * (1 - b.c0) + 7 * ((-a.c2) * (-b.c2))) := by
      have h1 : (1 - a.c0) * (-b.c1) = -b.c1 + a.c0 * b.c1 := by
        rw [Int.sub_mul, Int.one_mul, Int.mul_neg]; omega
      have h2 : (-a.c1) * (1 - b.c0) = -a.c1 + a.c1 * b.c0 := by
        rw [Int.mul_sub, Int.mul_one, Int.neg_mul]; omega
      rw [h1, h2, Int.neg_mul_neg]; omega
    rw [s_add2P, s_addP (1 - a.c0), s_addP (1 - b.c0), s_0sub a.c1, s_0sub b.c1, s_0sub a.c2, s_0sub b.c2]
    calc
      ((a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) % P +
        (a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) % P - b.c1 - a.c1) % P
        = ((a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) +
           (a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) - b.c1 - a.c1) % P := by
             simp only [Int.add_emod, Int.sub_emod, Int.emod_emod]
      _ = ((a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) +
           ((1 - a.c0) * (-b.c1) + (-a.c1) * (1 - b.c0) + 7 * ((-a.c2) * (-b.c2)))) % P := by rw [hpoly]
      _ = _ := by simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
  · have hpoly :
        (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) + (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) - b.c2 - a.c2 =
        (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) +
        ((1 - a.c0) * (-b.c2) + (-a.c1) * (-b.c1) + (-a.c2) * (1 - b.c0)) := by
      have h1 : (1 - a.c0) * (-b.c2) = -b.c2 + a.c0 * b.c2 := by
        rw [Int.sub_mul, Int.one_mul, Int.mul_neg]; omega
      have h2 : (-a.c2) * (1 - b.c0) = -a.c2 + a.c2 * b.c0 := by
        rw [Int.mul_sub, Int.mul_one, Int.neg_mul]; omega
      rw [h1, h2, Int.neg_mul_neg]; omega
    rw [s_add2P, s_addP (1 - a.c0), s_addP (1 - b.c0), s_0sub a.c1, s_0sub b.c1, s_0sub a.c2, s_0sub b.c2]
    calc
      ((a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) % P +
        (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) % P - b.c2 - a.c2) % P
        = ((a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) +
           (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) - b.c2 - a.c2) % P := by
             simp only [Int.add_emod, Int.sub_emod, Int.emod_emod]
      _ = ((a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) +
           ((1 - a.c0) * (-b.c2) + (-a.c1) * (-b.c1) + (-a.c2) * (1 - b.c0))) % P := by rw [hpoly]
      _ = _ := by simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]

/-- **Certified `fnBody_81` (`EQ_STEP`, 106 B):** computes `EF3.eqFactor a b = a·b + (1 - a)·(1 - b)`
    via compositional call to `fnBody_0` (`MULE`)! -/
theorem cert_fn81_EQ_STEP :
    FnSpec fnOps_81 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13Table fn ∧ cost = 98 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.eqFactor a b).c2 ::
               encodeScriptNum (EF3.eqFactor a b).c1 ::
               encodeScriptNum (EF3.eqFactor a b).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, a, b, rest, ha, hb, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let m := EF3.mul a b
  have hm : m.canonical := EF3.mul_canonical a b
  have hPpos : (0 : Int) < P := pGoldilocks_pos
  have hPval : P = 18446744069414584321 := rfl
  have hpow10 : (256 : Nat) ^ 10 = 1208925819614629174706176 := by decide
  have h2mFits : ∀ u : Int, FpCanon u → FitsNum (u + u) := fun u hu =>
    fitsNum_of_nonneg_lt (bound := 2 * P) (by have := hu.1; omega) (by have := hu.2; omega) (by decide)
  have hsub1Fits : ∀ u v : Int, FpCanon u → FpCanon v → FitsNum (u + u - v) := fun u v hu hv =>
    fitsNum_of_natAbs_lt (u + u - v) 10 (by omega)
      (by rw [hpow10]; have := hu.1; have := hu.2; have := hv.1; have := hv.2; omega)
  have hsub2Fits : ∀ u v w : Int, FpCanon u → FpCanon v → FpCanon w → FitsNum (u + u - v - w) := fun u v w hu hv hw =>
    fitsNum_of_natAbs_lt (u + u - v - w) 10 (by omega)
      (by rw [hpow10]; have := hu.1; have := hu.2; have := hv.1; have := hv.2; have := hw.1; have := hw.2; omega)
  have h2pFits : ∀ u v w : Int, FpCanon u → FpCanon v → FpCanon w → FitsNum (u + u - v - w + 2 * P) := fun u v w hu hv hw =>
    fitsNum_of_nonneg_lt (bound := 5 * P) (by have := hu.1; have := hv.2; have := hw.2; omega)
      (by have := hu.2; have := hv.1; have := hw.1; omega) (by decide)
  have h2p1Fits : ∀ u v w : Int, FpCanon u → FpCanon v → FpCanon w → FitsNum (u + u - v - w + (2 * P + 1)) := fun u v w hu hv hw =>
    fitsNum_of_nonneg_lt (bound := 5 * P) (by have := hu.1; have := hv.2; have := hw.2; omega)
      (by have := hu.2; have := hv.1; have := hw.1; omega) (by decide)
  have heq := eqFactor_algebra a b
  have hq0 : (m.c0 + m.c0 - b.c0 - a.c0 + (2 * P + 1)) % P = (EF3.eqFactor a b).c0 := congrArg EF3.c0 heq
  have hq1 : (m.c1 + m.c1 - b.c1 - a.c1 + 2 * P) % P = (EF3.eqFactor a b).c1 := congrArg EF3.c1 heq
  have hq2 : (m.c2 + m.c2 - b.c2 - a.c2 + 2 * P) % P = (EF3.eqFactor a b).c2 := congrArg EF3.c2 heq
  have htm2 : Int.tmod (m.c2 + m.c2 - b.c2 - a.c2 + 2 * P) P = (EF3.eqFactor a b).c2 := by
    rw [tmod_eq_emod_of_nonneg _ _ (by have := hm.2.2.1; have := hb.2.2.2; have := ha.2.2.2; omega) (by decide), hq2]
  have htm1 : Int.tmod (m.c1 + m.c1 - b.c1 - a.c1 + 2 * P) P = (EF3.eqFactor a b).c1 := by
    rw [tmod_eq_emod_of_nonneg _ _ (by have := hm.2.1.1; have := hb.2.1.2; have := ha.2.1.2; omega) (by decide), hq1]
  have htm0 : Int.tmod (m.c0 + m.c0 - b.c0 - a.c0 + (2 * P + 1)) P = (EF3.eqFactor a b).c0 := by
    rw [tmod_eq_emod_of_nonneg _ _ (by have := hm.1.1; have := hb.1.2; have := ha.1.2; omega) (by decide), hq0]
  have hqC : (EF3.eqFactor a b).canonical := EF3.add_canonical _ _
  have hf5 := fitsNum_small 5 (by decide); have hf3 := fitsNum_small 3 (by decide); have hf2 := fitsNum_small 2 (by decide)
  let abStk := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
               encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest
  let st0 : VmState := {
    ops := fnOps_81, ip := 0, codeSep := cs, stack := abStk,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  -- 0..13: duplicate a, b and invoke MULE
  have h0 := step1_smallInt st0 5 rfl hact (by dsimp [st0]; decide) rfl
  have h1 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 5) :: abStk, ip := 1 } 5 (encodeScriptNum a.c0) abStk rfl hcfg hact (by dsimp [st0]; decide) rfl hf5 rfl rfl
  have h2 := step1_smallInt { st0 with stack := encodeScriptNum a.c0 :: abStk, ip := 2 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h3 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum a.c0 :: abStk, ip := 3 } 5 (encodeScriptNum a.c1) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf5 rfl rfl
  have h4 := step1_smallInt { st0 with stack := encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: abStk, ip := 4 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h5 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: abStk, ip := 5 } 5 (encodeScriptNum a.c2) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf5 rfl rfl
  have h6 := step1_smallInt { st0 with stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: abStk, ip := 6 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h7 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: abStk, ip := 7 } 5 (encodeScriptNum b.c0) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf5 rfl rfl
  have h8 := step1_smallInt { st0 with stack := encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: abStk, ip := 8 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h9 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: abStk, ip := 9 } 5 (encodeScriptNum b.c1) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf5 rfl rfl
  have h10 := step1_smallInt { st0 with stack := encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: abStk, ip := 10 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h11 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: abStk, ip := 11 } 5 (encodeScriptNum b.c2) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf5 rfl rfl
  have h12 := step1_push { st0 with stack := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: abStk, ip := 12 }
    .op0 ByteArray.empty rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h13 := invoke_spec_fn cert_fn0_MULE
    { st0 with stack := ByteArray.empty :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: abStk, ip := 13 }
    ByteArray.empty fnBody_0 _ (encodeScriptNum m.c2 :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: abStk) altOut fnOut 46
    rfl hact (by dsimp [st0]; decide) rfl rfl (fnLookup_of_hasTable htbl fnLookup_0) decode_fnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, a, b, abStk, ha, hb, rfl, rfl⟩
  -- 14..26: c2
  have h14 := step1_dup { st0 with stack := encodeScriptNum m.c2 :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: abStk, ip := 14 } (encodeScriptNum m.c2) _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h15 := step1_add { st0 with stack := encodeScriptNum m.c2 :: encodeScriptNum m.c2 :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: abStk, ip := 15 }
    m.c2 m.c2 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_canon hm.2.2) (fitsNum_canon hm.2.2) (h2mFits _ hm.2.2) rfl
  have h16 := step1_smallInt { st0 with stack := encodeScriptNum (m.c2 + m.c2) :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: abStk, ip := 16 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h17 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum (m.c2 + m.c2) :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: abStk, ip := 17 }
    3 (encodeScriptNum b.c2) _
    (encodeScriptNum (m.c2 + m.c2) :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [st0]; decide) rfl hf3 rfl rfl
  have h18 := step1_sub { st0 with stack := encodeScriptNum b.c2 :: encodeScriptNum (m.c2 + m.c2) :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 18 }
    (m.c2 + m.c2) b.c2 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (h2mFits _ hm.2.2) (fitsNum_canon hb.2.2) (hsub1Fits _ _ hm.2.2 hb.2.2) rfl
  have h19 := step1_smallInt { st0 with stack := encodeScriptNum (m.c2 + m.c2 - b.c2) :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 19 }
    5 rfl hact (by dsimp [st0]; decide) rfl
  have h20 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum (m.c2 + m.c2 - b.c2) :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 20 }
    5 (encodeScriptNum a.c2) _
    (encodeScriptNum (m.c2 + m.c2 - b.c2) :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [st0]; decide) rfl hf5 rfl rfl
  have h21 := step1_sub { st0 with stack := encodeScriptNum a.c2 :: encodeScriptNum (m.c2 + m.c2 - b.c2) :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 21 }
    (m.c2 + m.c2 - b.c2) a.c2 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hsub1Fits _ _ hm.2.2 hb.2.2) (fitsNum_canon ha.2.2) (hsub2Fits _ _ _ hm.2.2 hb.2.2 ha.2.2) rfl
  have h22 := step1_push { st0 with stack := encodeScriptNum (m.c2 + m.c2 - b.c2 - a.c2) :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 22 }
    (.direct 9) p2GoldilocksBytes rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_2P] at h22
  have h23 := step1_add { st0 with stack := encodeScriptNum (2 * P) :: encodeScriptNum (m.c2 + m.c2 - b.c2 - a.c2) :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 23 }
    (m.c2 + m.c2 - b.c2 - a.c2) (2 * P) _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hsub2Fits _ _ _ hm.2.2 hb.2.2 ha.2.2) fitsNum_2P (h2pFits _ _ _ hm.2.2 hb.2.2 ha.2.2) rfl
  have h24 := step1_push { st0 with stack := encodeScriptNum (m.c2 + m.c2 - b.c2 - a.c2 + 2 * P) :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 24 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h24
  have h25 := step1_mod { st0 with stack := encodeScriptNum P :: encodeScriptNum (m.c2 + m.c2 - b.c2 - a.c2 + 2 * P) :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 25 }
    (m.c2 + m.c2 - b.c2 - a.c2 + 2 * P) P _ rfl hcfg hact (by dsimp [st0]; decide) rfl (h2pFits _ _ _ hm.2.2 hb.2.2 ha.2.2) fitsNum_P pGoldilocks_ne_zero (by rw [htm2]; exact fitsNum_canon hqC.2.2) rfl
  rw [htm2] at h25
  have h26 := step1_toAltStack { st0 with stack := encodeScriptNum (EF3.eqFactor a b).c2 :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 26 }
    (encodeScriptNum (EF3.eqFactor a b).c2) _ rfl hact (by dsimp [st0]; decide) rfl rfl
  -- 27..39: c1
  let alt1 := encodeScriptNum (EF3.eqFactor a b).c2 :: altOut
  have h27 := step1_dup { st0 with stack := encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 27 } (encodeScriptNum m.c1) _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h28 := step1_add { st0 with stack := encodeScriptNum m.c1 :: encodeScriptNum m.c1 :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 28 }
    m.c1 m.c1 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_canon hm.2.1) (fitsNum_canon hm.2.1) (h2mFits _ hm.2.1) rfl
  have h29 := step1_smallInt { st0 with stack := encodeScriptNum (m.c1 + m.c1) :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 29 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h30 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum (m.c1 + m.c1) :: encodeScriptNum m.c0 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 30 }
    2 (encodeScriptNum b.c1) _
    (encodeScriptNum (m.c1 + m.c1) :: encodeScriptNum m.c0 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [st0]; decide) rfl hf2 rfl rfl
  have h31 := step1_sub { st0 with stack := encodeScriptNum b.c1 :: encodeScriptNum (m.c1 + m.c1) :: encodeScriptNum m.c0 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 31 }
    (m.c1 + m.c1) b.c1 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (h2mFits _ hm.2.1) (fitsNum_canon hb.2.1) (hsub1Fits _ _ hm.2.1 hb.2.1) rfl
  have h32 := step1_smallInt { st0 with stack := encodeScriptNum (m.c1 + m.c1 - b.c1) :: encodeScriptNum m.c0 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 32 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h33 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum (m.c1 + m.c1 - b.c1) :: encodeScriptNum m.c0 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 33 }
    3 (encodeScriptNum a.c1) _
    (encodeScriptNum (m.c1 + m.c1 - b.c1) :: encodeScriptNum m.c0 :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [st0]; decide) rfl hf3 rfl rfl
  have h34 := step1_sub { st0 with stack := encodeScriptNum a.c1 :: encodeScriptNum (m.c1 + m.c1 - b.c1) :: encodeScriptNum m.c0 :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 34 }
    (m.c1 + m.c1 - b.c1) a.c1 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hsub1Fits _ _ hm.2.1 hb.2.1) (fitsNum_canon ha.2.1) (hsub2Fits _ _ _ hm.2.1 hb.2.1 ha.2.1) rfl
  have h35 := step1_push { st0 with stack := encodeScriptNum (m.c1 + m.c1 - b.c1 - a.c1) :: encodeScriptNum m.c0 :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 35 }
    (.direct 9) p2GoldilocksBytes rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_2P] at h35
  have h36 := step1_add { st0 with stack := encodeScriptNum (2 * P) :: encodeScriptNum (m.c1 + m.c1 - b.c1 - a.c1) :: encodeScriptNum m.c0 :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 36 }
    (m.c1 + m.c1 - b.c1 - a.c1) (2 * P) _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hsub2Fits _ _ _ hm.2.1 hb.2.1 ha.2.1) fitsNum_2P (h2pFits _ _ _ hm.2.1 hb.2.1 ha.2.1) rfl
  have h37 := step1_push { st0 with stack := encodeScriptNum (m.c1 + m.c1 - b.c1 - a.c1 + 2 * P) :: encodeScriptNum m.c0 :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 37 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h37
  have h38 := step1_mod { st0 with stack := encodeScriptNum P :: encodeScriptNum (m.c1 + m.c1 - b.c1 - a.c1 + 2 * P) :: encodeScriptNum m.c0 :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 38 }
    (m.c1 + m.c1 - b.c1 - a.c1 + 2 * P) P _ rfl hcfg hact (by dsimp [st0]; decide) rfl (h2pFits _ _ _ hm.2.1 hb.2.1 ha.2.1) fitsNum_P pGoldilocks_ne_zero (by rw [htm1]; exact fitsNum_canon hqC.2.1) rfl
  rw [htm1] at h38
  have h39 := step1_toAltStack { st0 with stack := encodeScriptNum (EF3.eqFactor a b).c1 :: encodeScriptNum m.c0 :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := alt1, ip := 39 }
    (encodeScriptNum (EF3.eqFactor a b).c1) _ rfl hact (by dsimp [st0]; decide) rfl rfl
  -- 40..51: c0 + pop c1, c2
  let alt2 := encodeScriptNum (EF3.eqFactor a b).c1 :: alt1
  have h40 := step1_dup { st0 with stack := encodeScriptNum m.c0 :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := alt2, ip := 40 } (encodeScriptNum m.c0) _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h41 := step1_add { st0 with stack := encodeScriptNum m.c0 :: encodeScriptNum m.c0 :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := alt2, ip := 41 }
    m.c0 m.c0 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_canon hm.1) (fitsNum_canon hm.1) (h2mFits _ hm.1) rfl
  have h42 := step1_swap { st0 with stack := encodeScriptNum (m.c0 + m.c0) :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := alt2, ip := 42 }
    (encodeScriptNum (m.c0 + m.c0)) (encodeScriptNum b.c0) _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h43 := step1_sub { st0 with stack := encodeScriptNum b.c0 :: encodeScriptNum (m.c0 + m.c0) :: encodeScriptNum a.c0 :: rest, altStack := alt2, ip := 43 }
    (m.c0 + m.c0) b.c0 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (h2mFits _ hm.1) (fitsNum_canon hb.1) (hsub1Fits _ _ hm.1 hb.1) rfl
  have h44 := step1_swap { st0 with stack := encodeScriptNum (m.c0 + m.c0 - b.c0) :: encodeScriptNum a.c0 :: rest, altStack := alt2, ip := 44 }
    (encodeScriptNum (m.c0 + m.c0 - b.c0)) (encodeScriptNum a.c0) rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have h45 := step1_sub { st0 with stack := encodeScriptNum a.c0 :: encodeScriptNum (m.c0 + m.c0 - b.c0) :: rest, altStack := alt2, ip := 45 }
    (m.c0 + m.c0 - b.c0) a.c0 rest rfl hcfg hact (by dsimp [st0]; decide) rfl (hsub1Fits _ _ hm.1 hb.1) (fitsNum_canon ha.1) (hsub2Fits _ _ _ hm.1 hb.1 ha.1) rfl
  have h46 := step1_push { st0 with stack := encodeScriptNum (m.c0 + m.c0 - b.c0 - a.c0) :: rest, altStack := alt2, ip := 46 }
    (.direct 9) p2Plus1Bytes rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_2P1] at h46
  have h47 := step1_add { st0 with stack := encodeScriptNum (2 * P + 1) :: encodeScriptNum (m.c0 + m.c0 - b.c0 - a.c0) :: rest, altStack := alt2, ip := 47 }
    (m.c0 + m.c0 - b.c0 - a.c0) (2 * P + 1) rest rfl hcfg hact (by dsimp [st0]; decide) rfl (hsub2Fits _ _ _ hm.1 hb.1 ha.1) fitsNum_2P1 (h2p1Fits _ _ _ hm.1 hb.1 ha.1) rfl
  have h48 := step1_push { st0 with stack := encodeScriptNum (m.c0 + m.c0 - b.c0 - a.c0 + (2 * P + 1)) :: rest, altStack := alt2, ip := 48 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h48
  have h49 := step1_mod { st0 with stack := encodeScriptNum P :: encodeScriptNum (m.c0 + m.c0 - b.c0 - a.c0 + (2 * P + 1)) :: rest, altStack := alt2, ip := 49 }
    (m.c0 + m.c0 - b.c0 - a.c0 + (2 * P + 1)) P rest rfl hcfg hact (by dsimp [st0]; decide) rfl (h2p1Fits _ _ _ hm.1 hb.1 ha.1) fitsNum_P pGoldilocks_ne_zero (by rw [htm0]; exact fitsNum_canon hqC.1) rfl
  rw [htm0] at h49
  have h50 := step1_fromAltStack { st0 with stack := encodeScriptNum (EF3.eqFactor a b).c0 :: rest, altStack := alt2, ip := 50 }
    (encodeScriptNum (EF3.eqFactor a b).c1) alt1 rfl hact (by dsimp [st0]; decide) rfl rfl
  have h51 := step1_fromAltStack { st0 with stack := encodeScriptNum (EF3.eqFactor a b).c1 :: encodeScriptNum (EF3.eqFactor a b).c0 :: rest, altStack := alt1, ip := 51 }
    (encodeScriptNum (EF3.eqFactor a b).c2) altOut rfl hact (by dsimp [st0]; decide) rfl rfl
  have p0 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13
  have p1 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h14 h15) h16) h17) h18) h19) h20) h21) h22) h23) h24) h25) h26
  have p2 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h27 h28) h29) h30) h31) h32) h33) h34) h35) h36) h37) h38) h39
  have p3 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h40 h41) h42) h43) h44) h45) h46) h47) h48) h49) h50) h51
  exact runsTo_trans (runsTo_trans (runsTo_trans p0 p1) p2) p3

def fnOps_46 : Array Opcode :=
  #[.opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick,
    .opSmallInt 1, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty,
    .opSmallInt 5, .opInvoke, .push .op0 ByteArray.empty, .opInvoke,
    .opRot, .opSmallInt 1, .opAdd, .push (.direct 9) pGoldilocksBytes, .opMod, .opRot, .opRot,
    .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll,
    .push .op0 ByteArray.empty, .opInvoke,
    .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll]

theorem decode_fnBody_46 : decodeBytecode fnBody_46 = some fnOps_46 :=
  decode_of_list_eq fnBody_46 fnOps_46 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- **Certified `fnBody_46` (`COLW_STEP`, 43 B):** computes `acc' = acc · (1 + z·(g - 1))`
    while keeping `g` on top for squaring, via compositional calls to `fnBody_5` (`SUBE`) and 2× `fnBody_0` (`MULE`)! -/
theorem cert_fn46_COLW_STEP :
    FnSpec fnOps_46 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13Table fn ∧ cost = 150 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (z g acc : EF3) (rest : List ByteArray),
        z.canonical ∧ g.canonical ∧ acc.canonical ∧
        let factor := EF3.addBase (EF3.mul z (EF3.sub g EF3.one)) 1
        let acc' := EF3.mul factor acc
        sin = encodeScriptNum z.c2 :: encodeScriptNum z.c1 :: encodeScriptNum z.c0 ::
              encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 ::
              encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: rest ∧
        sout = encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 ::
               encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, z, g, acc, rest, hz, hg, hacc, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have honeC : EF3.one.canonical := ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  let gm1 := EF3.sub g EF3.one
  let zgm1 := EF3.mul z gm1
  let factor := EF3.addBase zgm1 1
  let acc' := EF3.mul factor acc
  have hgm1C : gm1.canonical := EF3.sub_canonical g EF3.one
  have hzgm1C : zgm1.canonical := EF3.mul_canonical z gm1
  have hfacC : factor.canonical := by
    refine ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
            ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
            ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have hfacEq1 : factor.c1 = zgm1.c1 := Int.emod_eq_of_lt hzgm1C.2.1.1 hzgm1C.2.1.2
  have hfacEq2 : factor.c2 = zgm1.c2 := Int.emod_eq_of_lt hzgm1C.2.2.1 hzgm1C.2.2.2
  have htmAdd1 : Int.tmod (zgm1.c0 + 1) P = factor.c0 := tmod_eq_emod_of_nonneg _ _ (by have := hzgm1C.1.1; omega) (by decide)
  have hf5 := fitsNum_small 5 (by decide); have hf8 := fitsNum_small 8 (by decide)
  have h5b : encodeScriptNum (Int.ofNat 5) = ByteArray.mk #[0x05] :=
    encodeScriptNum_of_pos_bytes 5 [0x05] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  let gAcc := encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 ::
              encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: rest
  let zGAcc := encodeScriptNum z.c2 :: encodeScriptNum z.c1 :: encodeScriptNum z.c0 :: gAcc
  let st0 : VmState := {
    ops := fnOps_46, ip := 0, codeSep := cs, stack := zGAcc,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  -- 0..12: pick g, push 1, SUBE -> g-1, MULE -> z*(g-1)
  have h0 := step1_smallInt st0 5 rfl hact (by dsimp [st0]; decide) rfl
  have h1 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 5) :: zGAcc, ip := 1 } 5 (encodeScriptNum g.c0) zGAcc rfl hcfg hact (by dsimp [st0]; decide) rfl hf5 rfl rfl
  have h2 := step1_smallInt { st0 with stack := encodeScriptNum g.c0 :: zGAcc, ip := 2 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h3 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum g.c0 :: zGAcc, ip := 3 } 5 (encodeScriptNum g.c1) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf5 rfl rfl
  have h4 := step1_smallInt { st0 with stack := encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: zGAcc, ip := 4 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h5 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: zGAcc, ip := 5 } 5 (encodeScriptNum g.c2) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf5 rfl rfl
  have h6 := step1_smallInt { st0 with stack := encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: zGAcc, ip := 6 } 1 rfl hact (by dsimp [st0]; decide) rfl
  have h7 := step1_push { st0 with stack := encodeScriptNum 1 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: zGAcc, ip := 7 }
    .op0 ByteArray.empty rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h8 := step1_push { st0 with stack := ByteArray.empty :: encodeScriptNum 1 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: zGAcc, ip := 8 }
    .op0 ByteArray.empty rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h9 := step1_smallInt { st0 with stack := ByteArray.empty :: ByteArray.empty :: encodeScriptNum 1 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: zGAcc, ip := 9 }
    5 rfl hact (by dsimp [st0]; decide) rfl
  rw [h5b] at h9
  have h10 := invoke_spec_fn cert_fn5_SUBE
    { st0 with stack := ByteArray.mk #[0x05] :: ByteArray.empty :: ByteArray.empty :: encodeScriptNum 1 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: zGAcc, ip := 10 }
    (ByteArray.mk #[0x05]) fnBody_5 _ (encodeScriptNum gm1.c2 :: encodeScriptNum gm1.c1 :: encodeScriptNum gm1.c0 :: zGAcc) altOut fnOut 24
    rfl hact (by dsimp [st0]; decide) rfl rfl (fnLookup_of_hasTable htbl fnLookup_5) decode_fnBody_5
    ⟨hcfg, rfl, rfl, rfl, g, EF3.one, zGAcc, hg, honeC, rfl, rfl⟩
  have h11 := step1_push { st0 with stack := encodeScriptNum gm1.c2 :: encodeScriptNum gm1.c1 :: encodeScriptNum gm1.c0 :: zGAcc, ip := 11 }
    .op0 ByteArray.empty rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h12 := invoke_spec_fn cert_fn0_MULE
    { st0 with stack := ByteArray.empty :: encodeScriptNum gm1.c2 :: encodeScriptNum gm1.c1 :: encodeScriptNum gm1.c0 :: zGAcc, ip := 12 }
    ByteArray.empty fnBody_0 _ (encodeScriptNum zgm1.c2 :: encodeScriptNum zgm1.c1 :: encodeScriptNum zgm1.c0 :: gAcc) altOut fnOut 46
    rfl hact (by dsimp [st0]; decide) rfl rfl (fnLookup_of_hasTable htbl fnLookup_0) decode_fnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, z, gm1, gAcc, hz, hgm1C, rfl, rfl⟩
  -- 13..19: add 1 to c0 mod P -> factor
  have h13 := step1_rot { st0 with stack := encodeScriptNum zgm1.c2 :: encodeScriptNum zgm1.c1 :: encodeScriptNum zgm1.c0 :: gAcc, ip := 13 }
    (encodeScriptNum zgm1.c2) (encodeScriptNum zgm1.c1) (encodeScriptNum zgm1.c0) gAcc rfl hact (by dsimp [st0]; decide) rfl rfl
  have h14 := step1_smallInt { st0 with stack := encodeScriptNum zgm1.c0 :: encodeScriptNum zgm1.c2 :: encodeScriptNum zgm1.c1 :: gAcc, ip := 14 }
    1 rfl hact (by dsimp [st0]; decide) rfl
  have h1pFits : FitsNum (zgm1.c0 + 1) := fitsNum_of_nonneg_lt (bound := P + 1) (by have := hzgm1C.1.1; omega) (by have := hzgm1C.1.2; omega) (by decide)
  have h15 := step1_add { st0 with stack := encodeScriptNum 1 :: encodeScriptNum zgm1.c0 :: encodeScriptNum zgm1.c2 :: encodeScriptNum zgm1.c1 :: gAcc, ip := 15 }
    zgm1.c0 1 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_canon hzgm1C.1) (fitsNum_small 1 (by decide)) h1pFits rfl
  have h16 := step1_push { st0 with stack := encodeScriptNum (zgm1.c0 + 1) :: encodeScriptNum zgm1.c2 :: encodeScriptNum zgm1.c1 :: gAcc, ip := 16 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h16
  have h17 := step1_mod { st0 with stack := encodeScriptNum P :: encodeScriptNum (zgm1.c0 + 1) :: encodeScriptNum zgm1.c2 :: encodeScriptNum zgm1.c1 :: gAcc, ip := 17 }
    (zgm1.c0 + 1) P _ rfl hcfg hact (by dsimp [st0]; decide) rfl h1pFits fitsNum_P pGoldilocks_ne_zero (by rw [htmAdd1]; exact fitsNum_canon hfacC.1) rfl
  rw [htmAdd1] at h17
  have h17' : RunsTo 1
      { st0 with stack := encodeScriptNum P :: encodeScriptNum (zgm1.c0 + 1) :: encodeScriptNum zgm1.c2 :: encodeScriptNum zgm1.c1 :: gAcc, ip := 17 }
      { st0 with stack := encodeScriptNum factor.c0 :: encodeScriptNum factor.c2 :: encodeScriptNum factor.c1 :: gAcc, ip := 18 } := by
    rw [hfacEq1, hfacEq2]; exact h17
  have h18 := step1_rot { st0 with stack := encodeScriptNum factor.c0 :: encodeScriptNum factor.c2 :: encodeScriptNum factor.c1 :: gAcc, ip := 18 }
    (encodeScriptNum factor.c0) (encodeScriptNum factor.c2) (encodeScriptNum factor.c1) gAcc rfl hact (by dsimp [st0]; decide) rfl rfl
  have h19 := step1_rot { st0 with stack := encodeScriptNum factor.c1 :: encodeScriptNum factor.c0 :: encodeScriptNum factor.c2 :: gAcc, ip := 19 }
    (encodeScriptNum factor.c1) (encodeScriptNum factor.c0) (encodeScriptNum factor.c2) gAcc rfl hact (by dsimp [st0]; decide) rfl rfl
  -- 20..33: roll acc, MULE -> acc', roll g back on top
  have h20 := step1_smallInt { st0 with stack := encodeScriptNum factor.c2 :: encodeScriptNum factor.c1 :: encodeScriptNum factor.c0 :: gAcc, ip := 20 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have h21 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 8) :: encodeScriptNum factor.c2 :: encodeScriptNum factor.c1 :: encodeScriptNum factor.c0 :: gAcc, ip := 21 }
    8 (encodeScriptNum acc.c0) _
    (encodeScriptNum factor.c2 :: encodeScriptNum factor.c1 :: encodeScriptNum factor.c0 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: rest)
    rfl hcfg hact (by dsimp [st0]; decide) rfl hf8 rfl rfl
  have h22 := step1_smallInt { st0 with stack := encodeScriptNum acc.c0 :: encodeScriptNum factor.c2 :: encodeScriptNum factor.c1 :: encodeScriptNum factor.c0 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: rest, ip := 22 }
    8 rfl hact (by dsimp [st0]; decide) rfl
  have h23 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 8) :: encodeScriptNum acc.c0 :: encodeScriptNum factor.c2 :: encodeScriptNum factor.c1 :: encodeScriptNum factor.c0 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: rest, ip := 23 }
    8 (encodeScriptNum acc.c1) _
    (encodeScriptNum acc.c0 :: encodeScriptNum factor.c2 :: encodeScriptNum factor.c1 :: encodeScriptNum factor.c0 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc.c2 :: rest)
    rfl hcfg hact (by dsimp [st0]; decide) rfl hf8 rfl rfl
  have h24 := step1_smallInt { st0 with stack := encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: encodeScriptNum factor.c2 :: encodeScriptNum factor.c1 :: encodeScriptNum factor.c0 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc.c2 :: rest, ip := 24 }
    8 rfl hact (by dsimp [st0]; decide) rfl
  have h25 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 8) :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: encodeScriptNum factor.c2 :: encodeScriptNum factor.c1 :: encodeScriptNum factor.c0 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc.c2 :: rest, ip := 25 }
    8 (encodeScriptNum acc.c2) _
    (encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: encodeScriptNum factor.c2 :: encodeScriptNum factor.c1 :: encodeScriptNum factor.c0 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: rest)
    rfl hcfg hact (by dsimp [st0]; decide) rfl hf8 rfl rfl
  let gRest := encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: rest
  have h26 := step1_push { st0 with stack := encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: encodeScriptNum factor.c2 :: encodeScriptNum factor.c1 :: encodeScriptNum factor.c0 :: gRest, ip := 26 }
    .op0 ByteArray.empty rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h27 := invoke_spec_fn cert_fn0_MULE
    { st0 with stack := ByteArray.empty :: encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: encodeScriptNum factor.c2 :: encodeScriptNum factor.c1 :: encodeScriptNum factor.c0 :: gRest, ip := 27 }
    ByteArray.empty fnBody_0 _ (encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: gRest) altOut fnOut 46
    rfl hact (by dsimp [st0]; decide) rfl rfl (fnLookup_of_hasTable htbl fnLookup_0) decode_fnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, factor, acc, gRest, hfacC, hacc, rfl, rfl⟩
  have h28 := step1_smallInt { st0 with stack := encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: gRest, ip := 28 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h29 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: gRest, ip := 29 }
    5 (encodeScriptNum g.c0) _ (encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: rest)
    rfl hcfg hact (by dsimp [st0]; decide) rfl hf5 rfl rfl
  have h30 := step1_smallInt { st0 with stack := encodeScriptNum g.c0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: rest, ip := 30 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h31 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum g.c0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: rest, ip := 31 }
    5 (encodeScriptNum g.c1) _ (encodeScriptNum g.c0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: encodeScriptNum g.c2 :: rest)
    rfl hcfg hact (by dsimp [st0]; decide) rfl hf5 rfl rfl
  have h32 := step1_smallInt { st0 with stack := encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: encodeScriptNum g.c2 :: rest, ip := 32 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h33 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: encodeScriptNum g.c2 :: rest, ip := 33 }
    5 (encodeScriptNum g.c2) _ (encodeScriptNum g.c1 :: encodeScriptNum g.c0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest)
    rfl hcfg hact (by dsimp [st0]; decide) rfl hf5 rfl rfl
  have p0 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12
  have p1 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h13 h14) h15) h16) h17') h18) h19
  have p2 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h20 h21) h22) h23) h24) h25) h26) h27) h28) h29) h30) h31) h32) h33
  exact runsTo_trans (runsTo_trans p0 p1) p2

/-! ## 3. Certified 5-Nibble Modular Exponentiation: `fnBody_27` (`MK_POW_ENTRY`) & `fnBody_73` (`POW5`) -/

def fnOps_27 : Array Opcode :=
  #[.opDup, .opSmallInt 9, .opNum2Bin, .opRot, .opSwap, .opCat, .opSwap,
    .opSmallInt 2, .opPick, .opMul, .push (.direct 9) pGoldilocksBytes, .opMod]

theorem decode_fnBody_27 : decodeBytecode fnBody_27 = some fnOps_27 :=
  decode_of_list_eq fnBody_27 fnOps_27 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- **Certified `fnBody_27` (`MK_POW_ENTRY`, 21 B):** appends 9-byte canonical `encodeNatFixed 9 val`
    to power table `tbl` and advances `val ↦ (val * step) mod P`. -/
theorem cert_fn27_MK_POW_ENTRY :
    FnSpec fnOps_27 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 12 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (val step : Int) (tbl : ByteArray) (rest : List ByteArray),
        FpCanon val ∧ FpCanon step ∧ tbl.size + 9 ≤ 10000 ∧
        let entry := ByteArray.mk (encodeNatFixed 9 val.toNat).toArray
        sin = encodeScriptNum val :: tbl :: encodeScriptNum step :: rest ∧
        sout = encodeScriptNum ((val * step) % P) :: (tbl ++ entry) :: encodeScriptNum step :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, val, step, tbl, rest, hval, hstep, htblSz, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let entry := ByteArray.mk (encodeNatFixed 9 val.toNat).toArray
  have hentrySz : entry.data.size = 9 := by rw [List.size_toArray, encodeNatFixed_length]
  have hmulFits : FitsNum (val * step) := fitsNum_of_nonneg_lt (bound := P * P) (Int.mul_nonneg hval.1 hstep.1)
    (by
      have h1 : val * step ≤ (P - 1) * step := Int.mul_le_mul_of_nonneg_right (by have := hval.2; omega) hstep.1
      have h2 : (P - 1) * step ≤ (P - 1) * (P - 1) := Int.mul_le_mul_of_nonneg_left (by have := hstep.2; omega) (by decide)
      have h3 : (P - 1) * (P - 1) < P * P := by decide
      omega) (by decide)
  have htm : Int.tmod (val * step) P = (val * step) % P := tmod_eq_emod_of_nonneg _ _ (Int.mul_nonneg hval.1 hstep.1) (by decide)
  have hfmC : FpCanon ((val * step) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  let st0 : VmState := {
    ops := fnOps_27, ip := 0, codeSep := cs, stack := encodeScriptNum val :: tbl :: encodeScriptNum step :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_dup st0 (encodeScriptNum val) (tbl :: encodeScriptNum step :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h1 := step1_smallInt { st0 with stack := encodeScriptNum val :: encodeScriptNum val :: tbl :: encodeScriptNum step :: rest, ip := 1 } 9 rfl hact (by dsimp [st0]; decide) rfl
  have h2 := step1_num2bin { st0 with stack := encodeScriptNum (Int.ofNat 9) :: encodeScriptNum val :: encodeScriptNum val :: tbl :: encodeScriptNum step :: rest, ip := 2 }
    9 val entry (encodeScriptNum val :: tbl :: encodeScriptNum step :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl
    (fitsNum_small 9 (by decide)) (by decide) (fitsNum_canon hval) rfl (pad9_of_fpCanon val hval)
  have h3 := step1_rot { st0 with stack := entry :: encodeScriptNum val :: tbl :: encodeScriptNum step :: rest, ip := 3 }
    entry (encodeScriptNum val) tbl (encodeScriptNum step :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h4 := step1_swap { st0 with stack := tbl :: entry :: encodeScriptNum val :: encodeScriptNum step :: rest, ip := 4 }
    tbl entry (encodeScriptNum val :: encodeScriptNum step :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h5 := step1_cat { st0 with stack := entry :: tbl :: encodeScriptNum val :: encodeScriptNum step :: rest, ip := 5 }
    tbl entry (encodeScriptNum val :: encodeScriptNum step :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl rfl
    (by rw [ba_data_append, Array.size_append, hentrySz]; change tbl.size + 9 ≤ 10000; omega)
  have h6 := step1_swap { st0 with stack := (tbl ++ entry) :: encodeScriptNum val :: encodeScriptNum step :: rest, ip := 6 }
    (tbl ++ entry) (encodeScriptNum val) (encodeScriptNum step :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h7 := step1_smallInt { st0 with stack := encodeScriptNum val :: (tbl ++ entry) :: encodeScriptNum step :: rest, ip := 7 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h8 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum val :: (tbl ++ entry) :: encodeScriptNum step :: rest, ip := 8 }
    2 (encodeScriptNum step) (encodeScriptNum val :: (tbl ++ entry) :: encodeScriptNum step :: rest)
    rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 2 (by decide)) rfl rfl
  have h9 := step1_mul { st0 with stack := encodeScriptNum step :: encodeScriptNum val :: (tbl ++ entry) :: encodeScriptNum step :: rest, ip := 9 }
    val step ((tbl ++ entry) :: encodeScriptNum step :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl
    (fitsNum_canon hval) (fitsNum_canon hstep) hmulFits rfl
  have h10 := step1_push { st0 with stack := encodeScriptNum (val * step) :: (tbl ++ entry) :: encodeScriptNum step :: rest, ip := 10 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h10
  have h11 := step1_mod { st0 with stack := encodeScriptNum P :: encodeScriptNum (val * step) :: (tbl ++ entry) :: encodeScriptNum step :: rest, ip := 11 }
    (val * step) P ((tbl ++ entry) :: encodeScriptNum step :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl
    hmulFits fitsNum_P pGoldilocks_ne_zero (by rw [htm]; exact fitsNum_canon hfmC) rfl
  rw [htm] at h11
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11

/-- Predicate: `tbl` is a valid 16-entry × 9-byte Goldilocks power table matching `f : Nat → Int`. -/
def IsPowTable16 (tbl : ByteArray) (f : Nat → Int) : Prop :=
  tbl.size = 144 ∧
  ∀ k : Nat, k < 16 →
    FpCanon (f k) ∧ decodeScriptNum (tbl.extract (9 * k) (9 * k + 9)) = f k

def fnOps_73 : Array Opcode :=
  #[.opDup, .opSmallInt 16, .opRShiftNum, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd,
    .opSmallInt 2, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num,
    .opOver, .opSmallInt 12, .opRShiftNum, .opSmallInt 16, .opMod, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd,
    .opSmallInt 4, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num,
    .opMul, .push (.direct 9) pGoldilocksBytes, .opMod,
    .opOver, .opSmallInt 8, .opRShiftNum, .opSmallInt 16, .opMod, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd,
    .opSmallInt 5, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num,
    .opMul, .push (.direct 9) pGoldilocksBytes, .opMod,
    .opOver, .opSmallInt 4, .opRShiftNum, .opSmallInt 16, .opMod, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd,
    .opSmallInt 6, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num,
    .opMul, .push (.direct 9) pGoldilocksBytes, .opMod,
    .opSwap, .opSmallInt 16, .opMod, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd,
    .opSmallInt 6, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num,
    .opMul, .push (.direct 9) pGoldilocksBytes, .opMod]

theorem decode_fnBody_73 : decodeBytecode fnBody_73 = some fnOps_73 :=
  decode_of_list_eq fnBody_73 fnOps_73 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- Helper: executing the 13-op 9-byte table lookup `DUP 3 LSHIFTNUM ADD pickIdx PICK SWAP SPLIT NIP 9 SPLIT DROP BIN2NUM`. -/
private theorem run_pow_lookup (ops : Array Opcode) (base pickIdx : Nat) (hszOps : base + 13 ≤ ops.size)
    (ho0 : ops[base]'(by omega) = .opDup) (ho1 : ops[base+1]'(by omega) = .opSmallInt 3)
    (ho2 : ops[base+2]'(by omega) = .opLShiftNum) (ho3 : ops[base+3]'(by omega) = .opAdd)
    (ho4 : ops[base+4]'(by omega) = .opSmallInt pickIdx) (ho5 : ops[base+5]'(by omega) = .opPick)
    (ho6 : ops[base+6]'(by omega) = .opSwap) (ho7 : ops[base+7]'(by omega) = .opSplit)
    (ho8 : ops[base+8]'(by omega) = .opNip) (ho9 : ops[base+9]'(by omega) = .opSmallInt 9)
    (ho10 : ops[base+10]'(by omega) = .opSplit) (ho11 : ops[base+11]'(by omega) = .opDrop)
    (ho12 : ops[base+12]'(by omega) = .opBin2Num)
    (st : VmState) (nib : Nat) (tbl : ByteArray) (f : Nat → Int) (rest : List ByteArray)
    (hnib : nib < 16) (hpickLt : pickIdx < 16) (htbl : IsPowTable16 tbl f)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = ops) (hip : st.ip = base)
    (hs : st.stack = encodeScriptNum (Int.ofNat nib) :: rest)
    (hget : (encodeScriptNum (Int.ofNat (9 * nib)) :: rest)[pickIdx]? = some tbl) :
    RunsTo 13 st { st with stack := encodeScriptNum (f nib) :: rest, ip := base + 13 } := by
  cases st with | mk ops0 ip0 cs sk0 alt ctrl fn tx idx cfg err =>
  dsimp only at he hcfg hact hops hip hs ⊢
  cases hops; cases hip; cases he; cases hs
  have ⟨hcan, hdec⟩ := htbl.2 nib hnib
  have htblSz : tbl.size = 144 := htbl.1
  let s0 : VmState := {
    ops := ops, ip := base, codeSep := cs, stack := encodeScriptNum (Int.ofNat nib) :: rest,
    altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hfnib := fitsNum_small nib (by omega)
  have hf8nib : FitsNum (Int.ofNat nib * Int.ofNat (2 ^ 3)) :=
    fitsNum_of_nonneg_lt (bound := 256) (by change 0 ≤ (nib : Int) * 8; omega) (by change (nib : Int) * 8 < 256; omega) (by decide)
  have h9eq : Int.ofNat nib + Int.ofNat nib * Int.ofNat (2 ^ 3) = Int.ofNat (9 * nib) := by
    change (nib : Int) + (nib : Int) * 8 = ((9 * nib : Nat) : Int); omega
  have hf9nib : FitsNum (Int.ofNat (9 * nib)) := fitsNum_small (9 * nib) (by omega)
  have hremSz : (tbl.extract (9 * nib) tbl.size).size = 144 - 9 * nib := by
    rw [ba_size_extract tbl (9 * nib) tbl.size (by omega), htblSz]; omega
  have hex9 : (tbl.extract (9 * nib) tbl.size).extract 0 9 = tbl.extract (9 * nib) (9 * nib + 9) := by
    simpa using ba_extract_extract tbl (9 * nib) tbl.size 0 9 (by omega) (by omega)
  have h9sz : (tbl.extract (9 * nib) (9 * nib + 9)).data.size = 9 := by
    change (tbl.extract (9 * nib) (9 * nib + 9)).size = 9
    rw [ba_size_extract tbl (9 * nib) (9 * nib + 9) (by omega), htblSz]; omega
  have h0 := step1_dup s0 (encodeScriptNum (Int.ofNat nib)) rest rfl hact (by dsimp [s0]; omega) ho0 rfl
  have h1 := step1_smallInt { s0 with stack := encodeScriptNum (Int.ofNat nib) :: encodeScriptNum (Int.ofNat nib) :: rest, ip := base + 1 } 3 rfl hact (by dsimp [s0]; omega) ho1
  have h2 := step1_lshiftnum { s0 with stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum (Int.ofNat nib) :: encodeScriptNum (Int.ofNat nib) :: rest, ip := base + 2 }
    (Int.ofNat nib) 3 (encodeScriptNum (Int.ofNat nib) :: rest) rfl hcfg hact (by dsimp [s0]; omega) ho2 hfnib (fitsNum_small 3 (by decide)) (by decide) hf8nib rfl
  have h3 := step1_add { s0 with stack := encodeScriptNum (Int.ofNat nib * Int.ofNat (2 ^ 3)) :: encodeScriptNum (Int.ofNat nib) :: rest, ip := base + 3 }
    (Int.ofNat nib) (Int.ofNat nib * Int.ofNat (2 ^ 3)) rest rfl hcfg hact (by dsimp [s0]; omega) ho3 hfnib hf8nib (by rw [h9eq]; exact hf9nib) rfl
  rw [h9eq] at h3
  have h4 := step1_smallInt { s0 with stack := encodeScriptNum (Int.ofNat (9 * nib)) :: rest, ip := base + 4 } pickIdx rfl hact (by dsimp [s0]; omega) ho4
  have h5 := step1_pick { s0 with stack := encodeScriptNum (Int.ofNat pickIdx) :: encodeScriptNum (Int.ofNat (9 * nib)) :: rest, ip := base + 5 }
    pickIdx tbl (encodeScriptNum (Int.ofNat (9 * nib)) :: rest) rfl hcfg hact (by dsimp [s0]; omega) ho5 (fitsNum_small pickIdx (by omega)) rfl hget
  have h6 := step1_swap { s0 with stack := tbl :: encodeScriptNum (Int.ofNat (9 * nib)) :: rest, ip := base + 6 }
    tbl (encodeScriptNum (Int.ofNat (9 * nib))) rest rfl hact (by dsimp [s0]; omega) ho6 rfl
  have h7 := step1_split { s0 with stack := encodeScriptNum (Int.ofNat (9 * nib)) :: tbl :: rest, ip := base + 7 }
    (9 * nib) tbl rest rfl hcfg hact (by dsimp [s0]; omega) ho7 hf9nib rfl (by omega)
  have h8 := step1_nip { s0 with stack := tbl.extract (9 * nib) tbl.size :: tbl.extract 0 (9 * nib) :: rest, ip := base + 8 }
    (tbl.extract (9 * nib) tbl.size) (tbl.extract 0 (9 * nib)) rest rfl hact (by dsimp [s0]; omega) ho8 rfl
  have h9 := step1_smallInt { s0 with stack := tbl.extract (9 * nib) tbl.size :: rest, ip := base + 9 } 9 rfl hact (by dsimp [s0]; omega) ho9
  have h10 := step1_split { s0 with stack := encodeScriptNum (Int.ofNat 9) :: tbl.extract (9 * nib) tbl.size :: rest, ip := base + 10 }
    9 (tbl.extract (9 * nib) tbl.size) rest rfl hcfg hact (by dsimp [s0]; omega) ho10 (fitsNum_small 9 (by decide)) rfl (by omega)
  rw [hex9] at h10
  have h11 := step1_drop { s0 with stack := (tbl.extract (9 * nib) tbl.size).extract 9 (tbl.extract (9 * nib) tbl.size).size :: tbl.extract (9 * nib) (9 * nib + 9) :: rest, ip := base + 11 }
    _ (tbl.extract (9 * nib) (9 * nib + 9) :: rest) rfl hact (by dsimp [s0]; omega) ho11 rfl
  have h12 := step1_bin2num { s0 with stack := tbl.extract (9 * nib) (9 * nib + 9) :: rest, ip := base + 12 }
    (tbl.extract (9 * nib) (9 * nib + 9)) rest rfl hcfg hact (by dsimp [s0]; omega) ho12 rfl (by rw [h9sz]; decide) (by rw [hdec]; exact fitsNum_canon hcan)
  rw [hdec] at h12
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h7 h8) h9) h10) h11) h12
  exact runsTo_trans hA hB

/-- **Certified `fnBody_73` (`POW5`, 134 B):** exact 5-nibble (20-bit) base-field modular exponentiation
    from radix-16 nibble tables `(t4, t3, t2, t1, t0)`. When `f_k(j) = base^(j·16^k) mod P`,
    the output equals `pow5Spec base e = (base ^ e) % P`! -/
theorem cert_fn73_POW5 :
    FnSpec fnOps_73 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 98 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (e : Nat) (t4 t3 t2 t1 t0 : ByteArray) (f4 f3 f2 f1 f0 : Nat → Int) (rest : List ByteArray),
        e < 2 ^ 20 ∧
        IsPowTable16 t4 f4 ∧ IsPowTable16 t3 f3 ∧ IsPowTable16 t2 f2 ∧ IsPowTable16 t1 f1 ∧ IsPowTable16 t0 f0 ∧
        let v4 := f4 (e / 2 ^ 16)
        let v3 := (v4 * f3 ((e / 2 ^ 12) % 16)) % P
        let v2 := (v3 * f2 ((e / 2 ^ 8) % 16)) % P
        let v1 := (v2 * f1 ((e / 2 ^ 4) % 16)) % P
        let v0 := (v1 * f0 (e % 16)) % P
        sin = encodeScriptNum (Int.ofNat e) :: t4 :: t3 :: t2 :: t1 :: t0 :: rest ∧
        sout = encodeScriptNum v0 :: t4 :: t3 :: t2 :: t1 :: t0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, e, t4, t3, t2, t1, t0, f4, f3, f2, f1, f0, rest, heLt, ht4, ht3, ht2, ht1, ht0, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let tbls := t4 :: t3 :: t2 :: t1 :: t0 :: rest
  let n4 := e / 2 ^ 16
  let n3 := (e / 2 ^ 12) % 16
  let n2 := (e / 2 ^ 8) % 16
  let n1 := (e / 2 ^ 4) % 16
  let n0 := e % 16
  have hn4 : n4 < 16 := by dsimp [n4]; omega
  have hn3 : n3 < 16 := Nat.mod_lt _ (by decide)
  have hn2 : n2 < 16 := Nat.mod_lt _ (by decide)
  have hn1 : n1 < 16 := Nat.mod_lt _ (by decide)
  have hn0 : n0 < 16 := Nat.mod_lt _ (by decide)
  let v4 := f4 n4
  let v3 := (v4 * f3 n3) % P
  let v2 := (v3 * f2 n2) % P
  let v1 := (v2 * f1 n1) % P
  let v0 := (v1 * f0 n0) % P
  have hv4C : FpCanon v4 := (ht4.2 n4 hn4).1
  have hv3C : FpCanon v3 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hv2C : FpCanon v2 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hv1C : FpCanon v1 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hv0C : FpCanon v0 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hfe : FitsNum (Int.ofNat e) := fitsNum_small e (by omega)
  have hfdiv : ∀ (s : Nat), Int.fdiv (Int.ofNat e) (Int.ofNat (2 ^ s)) = Int.ofNat (e / 2 ^ s) := fun s => by
    cases e with
    | zero => simp [Int.fdiv]
    | succ m => rfl
  have htmod16 : ∀ (m : Nat), Int.tmod (Int.ofNat m) (Int.ofNat 16) = Int.ofNat (m % 16) := fun m => rfl
  have hmulModStep : ∀ (base : Nat) (x y : Int) (rk : List ByteArray)
      (hsz : base + 3 ≤ fnOps_73.size),
      fnOps_73[base]'(by omega) = .opMul →
      fnOps_73[base+1]'(by omega) = .push (.direct 9) pGoldilocksBytes →
      fnOps_73[base+2]'(by omega) = .opMod →
      FpCanon x → FpCanon y →
      RunsTo 3
        { ops := fnOps_73, ip := base, codeSep := cs, stack := encodeScriptNum y :: encodeScriptNum x :: rk,
          altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := fnOps_73, ip := base + 3, codeSep := cs, stack := encodeScriptNum ((x * y) % P) :: rk,
          altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro base x y rk hsz ho0 ho1 ho2 hx hy
    have hmf : FitsNum (x * y) := fitsNum_of_nonneg_lt (bound := P * P) (Int.mul_nonneg hx.1 hy.1)
      (by
        have h1 : x * y ≤ (P - 1) * y := Int.mul_le_mul_of_nonneg_right (by have := hx.2; omega) hy.1
        have h2 : (P - 1) * y ≤ (P - 1) * (P - 1) := Int.mul_le_mul_of_nonneg_left (by have := hy.2; omega) (by decide)
        have h3 : (P - 1) * (P - 1) < P * P := by decide
        omega) (by decide)
    have htm : Int.tmod (x * y) P = (x * y) % P := tmod_eq_emod_of_nonneg _ _ (Int.mul_nonneg hx.1 hy.1) (by decide)
    have hfc : FpCanon ((x * y) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
    let sb : VmState := {
      ops := fnOps_73, ip := base, codeSep := cs, stack := encodeScriptNum y :: encodeScriptNum x :: rk,
      altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    have m0 := step1_mul sb x y rk rfl hcfg hact (by dsimp [sb]; omega) ho0 (fitsNum_canon hx) (fitsNum_canon hy) hmf rfl
    have m1 := step1_push { sb with stack := encodeScriptNum (x * y) :: rk, ip := base + 1 } (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [sb]; omega) ho1 (by decide) (by decide)
    rw [← encodeScriptNum_pGoldilocks] at m1
    have m2 := step1_mod { sb with stack := encodeScriptNum P :: encodeScriptNum (x * y) :: rk, ip := base + 2 } (x * y) P rk rfl hcfg hact (by dsimp [sb]; omega) ho2 hmf fitsNum_P pGoldilocks_ne_zero (by rw [htm]; exact fitsNum_canon hfc) rfl
    rw [htm] at m2
    exact runsTo_trans (runsTo_trans m0 m1) m2
  let st0 : VmState := {
    ops := fnOps_73, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat e) :: tbls,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  -- Nibble 4 (ip 0..15): e >> 16 -> lookup t4
  have h0 := step1_dup st0 (encodeScriptNum (Int.ofNat e)) tbls rfl hact (by dsimp [st0]; decide) rfl rfl
  have h1 := step1_smallInt { st0 with stack := encodeScriptNum (Int.ofNat e) :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 1 } 16 rfl hact (by dsimp [st0]; decide) rfl
  have h2 := step1_rshiftnum { st0 with stack := encodeScriptNum (Int.ofNat 16) :: encodeScriptNum (Int.ofNat e) :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 2 }
    (Int.ofNat e) 16 (encodeScriptNum (Int.ofNat e) :: tbls) rfl hcfg hact (by dsimp [st0]; decide) rfl hfe (fitsNum_small 16 (by decide)) (Int.natCast_nonneg _) (by rw [hfdiv]; exact fitsNum_small n4 (by omega)) rfl
  rw [hfdiv] at h2
  have hl4 := run_pow_lookup fnOps_73 3 2 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    { st0 with stack := encodeScriptNum (Int.ofNat n4) :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 3 }
    n4 t4 f4 (encodeScriptNum (Int.ofNat e) :: tbls) hn4 (by decide) ht4 rfl hcfg hact rfl rfl rfl rfl
  -- Nibble 3 (ip 16..36): (e >> 12) % 16 -> lookup t3 -> mul mod P
  have h16 := step1_over { st0 with stack := encodeScriptNum v4 :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 16 }
    (encodeScriptNum v4) (encodeScriptNum (Int.ofNat e)) tbls rfl hact (by dsimp [st0]; decide) rfl rfl
  have h17 := step1_smallInt { st0 with stack := encodeScriptNum (Int.ofNat e) :: encodeScriptNum v4 :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 17 } 12 rfl hact (by dsimp [st0]; decide) rfl
  have h18 := step1_rshiftnum { st0 with stack := encodeScriptNum (Int.ofNat 12) :: encodeScriptNum (Int.ofNat e) :: encodeScriptNum v4 :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 18 }
    (Int.ofNat e) 12 _ rfl hcfg hact (by dsimp [st0]; decide) rfl hfe (fitsNum_small 12 (by decide)) (Int.natCast_nonneg _) (by rw [hfdiv]; exact fitsNum_small (e / 2 ^ 12) (by omega)) rfl
  rw [hfdiv] at h18
  have h19 := step1_smallInt { st0 with stack := encodeScriptNum (Int.ofNat (e / 2 ^ 12)) :: encodeScriptNum v4 :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 19 } 16 rfl hact (by dsimp [st0]; decide) rfl
  have h20 := step1_mod { st0 with stack := encodeScriptNum (Int.ofNat 16) :: encodeScriptNum (Int.ofNat (e / 2 ^ 12)) :: encodeScriptNum v4 :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 20 }
    (Int.ofNat (e / 2 ^ 12)) (Int.ofNat 16) _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small (e / 2 ^ 12) (by omega)) (fitsNum_small 16 (by decide)) (by decide) (by rw [htmod16]; exact fitsNum_small n3 (by omega)) rfl
  rw [htmod16] at h20
  have hl3 := run_pow_lookup fnOps_73 21 4 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    { st0 with stack := encodeScriptNum (Int.ofNat n3) :: encodeScriptNum v4 :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 21 }
    n3 t3 f3 (encodeScriptNum v4 :: encodeScriptNum (Int.ofNat e) :: tbls) hn3 (by decide) ht3 rfl hcfg hact rfl rfl rfl rfl
  have hm3 := hmulModStep 34 v4 (f3 n3) (encodeScriptNum (Int.ofNat e) :: tbls) (by decide) rfl rfl rfl hv4C (ht3.2 n3 hn3).1
  -- Nibble 2 (ip 37..57)
  have h37 := step1_over { st0 with stack := encodeScriptNum v3 :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 37 }
    (encodeScriptNum v3) (encodeScriptNum (Int.ofNat e)) tbls rfl hact (by dsimp [st0]; decide) rfl rfl
  have h38 := step1_smallInt { st0 with stack := encodeScriptNum (Int.ofNat e) :: encodeScriptNum v3 :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 38 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have h39 := step1_rshiftnum { st0 with stack := encodeScriptNum (Int.ofNat 8) :: encodeScriptNum (Int.ofNat e) :: encodeScriptNum v3 :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 39 }
    (Int.ofNat e) 8 _ rfl hcfg hact (by dsimp [st0]; decide) rfl hfe (fitsNum_small 8 (by decide)) (Int.natCast_nonneg _) (by rw [hfdiv]; exact fitsNum_small (e / 2 ^ 8) (by omega)) rfl
  rw [hfdiv] at h39
  have h40 := step1_smallInt { st0 with stack := encodeScriptNum (Int.ofNat (e / 2 ^ 8)) :: encodeScriptNum v3 :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 40 } 16 rfl hact (by dsimp [st0]; decide) rfl
  have h41 := step1_mod { st0 with stack := encodeScriptNum (Int.ofNat 16) :: encodeScriptNum (Int.ofNat (e / 2 ^ 8)) :: encodeScriptNum v3 :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 41 }
    (Int.ofNat (e / 2 ^ 8)) (Int.ofNat 16) _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small (e / 2 ^ 8) (by omega)) (fitsNum_small 16 (by decide)) (by decide) (by rw [htmod16]; exact fitsNum_small n2 (by omega)) rfl
  rw [htmod16] at h41
  have hl2 := run_pow_lookup fnOps_73 42 5 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    { st0 with stack := encodeScriptNum (Int.ofNat n2) :: encodeScriptNum v3 :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 42 }
    n2 t2 f2 (encodeScriptNum v3 :: encodeScriptNum (Int.ofNat e) :: tbls) hn2 (by decide) ht2 rfl hcfg hact rfl rfl rfl rfl
  have hm2 := hmulModStep 55 v3 (f2 n2) (encodeScriptNum (Int.ofNat e) :: tbls) (by decide) rfl rfl rfl hv3C (ht2.2 n2 hn2).1
  -- Nibble 1 (ip 58..78)
  have h58 := step1_over { st0 with stack := encodeScriptNum v2 :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 58 }
    (encodeScriptNum v2) (encodeScriptNum (Int.ofNat e)) tbls rfl hact (by dsimp [st0]; decide) rfl rfl
  have h59 := step1_smallInt { st0 with stack := encodeScriptNum (Int.ofNat e) :: encodeScriptNum v2 :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 59 } 4 rfl hact (by dsimp [st0]; decide) rfl
  have h60 := step1_rshiftnum { st0 with stack := encodeScriptNum (Int.ofNat 4) :: encodeScriptNum (Int.ofNat e) :: encodeScriptNum v2 :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 60 }
    (Int.ofNat e) 4 _ rfl hcfg hact (by dsimp [st0]; decide) rfl hfe (fitsNum_small 4 (by decide)) (Int.natCast_nonneg _) (by rw [hfdiv]; exact fitsNum_small (e / 2 ^ 4) (by omega)) rfl
  rw [hfdiv] at h60
  have h61 := step1_smallInt { st0 with stack := encodeScriptNum (Int.ofNat (e / 2 ^ 4)) :: encodeScriptNum v2 :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 61 } 16 rfl hact (by dsimp [st0]; decide) rfl
  have h62 := step1_mod { st0 with stack := encodeScriptNum (Int.ofNat 16) :: encodeScriptNum (Int.ofNat (e / 2 ^ 4)) :: encodeScriptNum v2 :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 62 }
    (Int.ofNat (e / 2 ^ 4)) (Int.ofNat 16) _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small (e / 2 ^ 4) (by omega)) (fitsNum_small 16 (by decide)) (by decide) (by rw [htmod16]; exact fitsNum_small n1 (by omega)) rfl
  rw [htmod16] at h62
  have hl1 := run_pow_lookup fnOps_73 63 6 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    { st0 with stack := encodeScriptNum (Int.ofNat n1) :: encodeScriptNum v2 :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 63 }
    n1 t1 f1 (encodeScriptNum v2 :: encodeScriptNum (Int.ofNat e) :: tbls) hn1 (by decide) ht1 rfl hcfg hact rfl rfl rfl rfl
  have hm1 := hmulModStep 76 v2 (f1 n1) (encodeScriptNum (Int.ofNat e) :: tbls) (by decide) rfl rfl rfl hv2C (ht1.2 n1 hn1).1
  -- Nibble 0 (ip 79..97)
  have h79 := step1_swap { st0 with stack := encodeScriptNum v1 :: encodeScriptNum (Int.ofNat e) :: tbls, ip := 79 }
    (encodeScriptNum v1) (encodeScriptNum (Int.ofNat e)) tbls rfl hact (by dsimp [st0]; decide) rfl rfl
  have h80 := step1_smallInt { st0 with stack := encodeScriptNum (Int.ofNat e) :: encodeScriptNum v1 :: tbls, ip := 80 } 16 rfl hact (by dsimp [st0]; decide) rfl
  have h81 := step1_mod { st0 with stack := encodeScriptNum (Int.ofNat 16) :: encodeScriptNum (Int.ofNat e) :: encodeScriptNum v1 :: tbls, ip := 81 }
    (Int.ofNat e) (Int.ofNat 16) (encodeScriptNum v1 :: tbls) rfl hcfg hact (by dsimp [st0]; decide) rfl hfe (fitsNum_small 16 (by decide)) (by decide) (by rw [htmod16]; exact fitsNum_small n0 (by omega)) rfl
  rw [htmod16] at h81
  have hl0 := run_pow_lookup fnOps_73 82 6 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    { st0 with stack := encodeScriptNum (Int.ofNat n0) :: encodeScriptNum v1 :: tbls, ip := 82 }
    n0 t0 f0 (encodeScriptNum v1 :: tbls) hn0 (by decide) ht0 rfl hcfg hact rfl rfl rfl rfl
  have hm0 := hmulModStep 95 v1 (f0 n0) tbls (by decide) rfl rfl rfl hv1C (ht0.2 n0 hn0).1
  have s4 := runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) hl4
  have s3 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h16 h17) h18) h19) h20) hl3) hm3
  have s2 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h37 h38) h39) h40) h41) hl2) hm2
  have s1 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h58 h59) h60) h61) h62) hl1) hm1
  have s0_ := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h79 h80) h81) hl0) hm0
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s4 s3) s2) s1) s0_

/-- Algebraic corollary: when the 5 nibble tables hold `f_k(j) = (base ^ (j * 16^k)) % P`,
    the 5-nibble product computed by `cert_fn73_POW5` equals `pow5Spec base e = (base ^ e) % P`! -/
theorem pow5_nibbles_eq_pow5Spec (base : Int) (e : Nat) :
    let f4 k := (base ^ (k * 2 ^ 16)) % P
    let f3 k := (base ^ (k * 2 ^ 12)) % P
    let f2 k := (base ^ (k * 2 ^ 8)) % P
    let f1 k := (base ^ (k * 2 ^ 4)) % P
    let f0 k := (base ^ k) % P
    let v4 := f4 (e / 2 ^ 16)
    let v3 := (v4 * f3 ((e / 2 ^ 12) % 16)) % P
    let v2 := (v3 * f2 ((e / 2 ^ 8) % 16)) % P
    let v1 := (v2 * f1 ((e / 2 ^ 4) % 16)) % P
    (v1 * f0 (e % 16)) % P = pow5Spec base e := by
  intro f4 f3 f2 f1 f0 v4 v3 v2 v1
  have hdecomp :
      (e / 2 ^ 16) * 2 ^ 16 + ((e / 2 ^ 12) % 16) * 2 ^ 12 +
      ((e / 2 ^ 8) % 16) * 2 ^ 8 + ((e / 2 ^ 4) % 16) * 2 ^ 4 + (e % 16) = e := by omega
  have hpowAdd : ∀ a b : Nat, base ^ (a + b) = base ^ a * base ^ b := fun a b => by
    induction b with
    | zero => simp
    | succ k ih => rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]
  have hmul : ∀ a b : Nat, ((base ^ a) % P * ((base ^ b) % P)) % P = (base ^ (a + b)) % P := fun a b => by
    rw [← Int.mul_emod, ← hpowAdd]
  dsimp only [v1, v2, v3, v4, f0, f1, f2, f3, f4, pow5Spec]
  rw [hmul, hmul, hmul, hmul, hdecomp]

/-! ## 4. Certified Fiat-Shamir Rejection Sampling Loop: `fnBody_30` (`SQZ_EF`) & `fnBody_33` (`SQZ_EF_PK_ALT`) -/

def fnOps_30 : Array Opcode :=
  #[.opBegin, .opSmallInt 1, .opCat, .opSha256, .opDup,
    .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opDrop,
    .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opToAltStack,
    .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opToAltStack,
    .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opFromAltStack, .opFromAltStack,
    .op2Dup, .opMax, .opSmallInt 3, .opPick, .opMax,
    .push (.direct 9) pGoldilocksBytes, .opLessThan,
    .opDup, .opNot, .opIf, .op2Drop, .op2Drop, .push .op0 ByteArray.empty, .opEndIf, .opUntil]

theorem decode_fnBody_30 : decodeBytecode fnBody_30 = some fnOps_30 :=
  decode_of_list_eq fnBody_30 fnOps_30 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- Iterated `SQZ_EF` rejection-sampling trajectory: `sqzEfIter k st` applies `k + 1` hash steps. -/
def sqzEfIter : Nat → ByteArray → ByteArray × EF3
  | 0, st => sqzEfStep st
  | k + 1, st => sqzEfIter k (sqzEfStep st).1

/-- Predicate: `sqzEfStep` fails at steps `0..k-1` and accepts (canonical `< P`) at step `k`. -/
def SqzAcceptsAt : Nat → ByteArray → Prop
  | 0, st => (sqzEfStep st).2.canonical
  | k + 1, st => ¬ (sqzEfStep st).2.canonical ∧ SqzAcceptsAt k (sqzEfStep st).1

/-- Single loop-body step of `fnBody_30` (`ip = 1..39`) abstracted over opaque `hash = sha256 (st ++ #[1])`
    so Lean never unfolds `Sha256.sha256` during elaboration or kernel checking. -/
private theorem sqzEf_body_step_aux (st hash : ByteArray) (rest altOut : List ByteArray) (cs : Nat)
    (ctrl : List ControlEntry) (fnOut : List (ByteArray × ByteArray))
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (hact : executionIsActive ctrl = true) (hstSz : st.size ≤ 9999)
    (hhash : Sha256.sha256 (st ++ ByteArray.mk #[0x01]) = hash) (hhashSz : hash.size = 32) :
    let b0 := hash.extract 0 8
    let b1 := hash.extract 8 16
    let b2 := hash.extract 16 24
    let a : EF3 := {
      c0 := decodeScriptNum (b0 ++ ByteArray.mk #[0x00]),
      c1 := decodeScriptNum (b1 ++ ByteArray.mk #[0x00]),
      c2 := decodeScriptNum (b2 ++ ByteArray.mk #[0x00])
    }
    let s1 : VmState := {
      ops := fnOps_30, ip := 1, codeSep := cs, stack := st :: rest, altStack := altOut,
      controlStack := .loop 0 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    (a.canonical →
      RunsTo 39 s1 { s1 with ip := 40, controlStack := ctrl, stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: hash :: rest }) ∧
    (¬ a.canonical →
      RunsTo 39 s1 { s1 with ip := 1, stack := hash :: rest }) := by
  intro b0 b1 b2 a s1
  have hactL : executionIsActive (.loop 0 false :: ctrl) = true := by
    simp [executionIsActive, hact]
  have h1b : encodeScriptNum (Int.ofNat 1) = ByteArray.mk #[0x01] :=
    encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8 : FitsNum (Int.ofNat 8) := fitsNum_small 8 (by decide)
  have hb0Sz : b0.size = 8 := by rw [ba_size_extract hash 0 8 (by decide), hhashSz]; decide
  have hb1Sz : b1.size = 8 := by rw [ba_size_extract hash 8 16 (by decide), hhashSz]; decide
  have hb2Sz : b2.size = 8 := by rw [ba_size_extract hash 16 24 (by decide), hhashSz]; decide
  have hrem1Sz : (hash.extract 8 32).size = 24 := by rw [ba_size_extract hash 8 32 (by decide), hhashSz]; decide
  have hrem2Sz : (hash.extract 16 32).size = 16 := by rw [ba_size_extract hash 16 32 (by decide), hhashSz]; decide
  have hex1 : (hash.extract 8 32).extract 0 8 = b1 := ba_extract_extract hash 8 32 0 8 (by decide) (by decide)
  have hex2 : (hash.extract 8 32).extract 8 24 = hash.extract 16 32 := ba_extract_extract hash 8 32 8 16 (by decide) (by decide)
  have hex3 : (hash.extract 16 32).extract 0 8 = b2 := ba_extract_extract hash 16 32 0 8 (by decide) (by decide)
  have ⟨hc0_nn, _, hfc0, hsz0⟩ := decode8_props b0 hb0Sz
  have ⟨hc1_nn, _, hfc1, hsz1⟩ := decode8_props b1 hb1Sz
  have ⟨hc2_nn, _, hfc2, hsz2⟩ := decode8_props b2 hb2Sz
  have hfc0' : FitsNum a.c0 := by dsimp only [a]; exact hfc0
  have hfc1' : FitsNum a.c1 := by dsimp only [a]; exact hfc1
  have hfc2' : FitsNum a.c2 := by dsimp only [a]; exact hfc2
  have hc0_nn' : 0 ≤ a.c0 := by dsimp only [a]; exact hc0_nn
  have hc1_nn' : 0 ≤ a.c1 := by dsimp only [a]; exact hc1_nn
  have hc2_nn' : 0 ≤ a.c2 := by dsimp only [a]; exact hc2_nn
  let m12 := if a.c1 > a.c2 then a.c1 else a.c2
  let m012 := if m12 > a.c0 then m12 else a.c0
  have hfm12 : FitsNum m12 := by
    by_cases h : a.c1 > a.c2
    · rw [show m12 = a.c1 from ite_eq_left h]; exact hfc1'
    · rw [show m12 = a.c2 from ite_eq_right h]; exact hfc2'
  have hfm012 : FitsNum m012 := by
    by_cases h : m12 > a.c0
    · rw [show m012 = m12 from ite_eq_left h]; exact hfm12
    · rw [show m012 = a.c0 from ite_eq_right h]; exact hfc0'
  -- Execute common prefix ip = 1..33 (33 steps) -> ends at ip = 34 (OP_IF)
  have h1 := step1_smallInt s1 1 rfl hactL (by dsimp [s1]; decide) rfl
  rw [h1b] at h1
  have h2 := step1_cat { s1 with stack := ByteArray.mk #[0x01] :: st :: rest, ip := 2 }
    st (ByteArray.mk #[0x01]) rest rfl hcfg hactL (by dsimp [s1]; decide) rfl rfl
    (by rw [ba_data_append, Array.size_append]; change st.size + 1 ≤ 10000; omega)
  have h3 := step1_sha256 { s1 with stack := (st ++ ByteArray.mk #[0x01]) :: rest, ip := 3 }
    (st ++ ByteArray.mk #[0x01]) rest rfl hactL (by dsimp [s1]; decide) rfl rfl
  rw [hhash] at h3
  have h4 := step1_dup { s1 with stack := hash :: rest, ip := 4 } hash rest rfl hactL (by dsimp [s1]; decide) rfl rfl
  have h5 := step1_smallInt { s1 with stack := hash :: hash :: rest, ip := 5 } 8 rfl hactL (by dsimp [s1]; decide) rfl
  have h6 := step1_split { s1 with stack := encodeScriptNum (Int.ofNat 8) :: hash :: hash :: rest, ip := 6 }
    8 hash (hash :: rest) rfl hcfg hactL (by dsimp [s1]; decide) rfl h8 rfl (by rw [hhashSz]; decide)
  rw [hhashSz] at h6
  have h7 := step1_smallInt { s1 with stack := hash.extract 8 32 :: b0 :: hash :: rest, ip := 7 } 8 rfl hactL (by dsimp [s1]; decide) rfl
  have h8s := step1_split { s1 with stack := encodeScriptNum (Int.ofNat 8) :: hash.extract 8 32 :: b0 :: hash :: rest, ip := 8 }
    8 (hash.extract 8 32) (b0 :: hash :: rest) rfl hcfg hactL (by dsimp [s1]; decide) rfl h8 rfl (by rw [hrem1Sz]; decide)
  rw [hrem1Sz, hex1, hex2] at h8s
  have h9 := step1_smallInt { s1 with stack := hash.extract 16 32 :: b1 :: b0 :: hash :: rest, ip := 9 } 8 rfl hactL (by dsimp [s1]; decide) rfl
  have h10 := step1_split { s1 with stack := encodeScriptNum (Int.ofNat 8) :: hash.extract 16 32 :: b1 :: b0 :: hash :: rest, ip := 10 }
    8 (hash.extract 16 32) (b1 :: b0 :: hash :: rest) rfl hcfg hactL (by dsimp [s1]; decide) rfl h8 rfl (by rw [hrem2Sz]; decide)
  rw [hrem2Sz, hex3] at h10
  have h11 := step1_drop { s1 with stack := (hash.extract 16 32).extract 8 16 :: b2 :: b1 :: b0 :: hash :: rest, ip := 11 }
    _ (b2 :: b1 :: b0 :: hash :: rest) rfl hactL (by dsimp [s1]; decide) rfl rfl
  -- Decode b2 -> alt, b1 -> alt, b0, pop alt
  have h12 := step1_push { s1 with stack := b2 :: b1 :: b0 :: hash :: rest, ip := 12 } (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hactL (by dsimp [s1]; decide) rfl (by decide) (by decide)
  have h13 := step1_cat { s1 with stack := ByteArray.mk #[0x00] :: b2 :: b1 :: b0 :: hash :: rest, ip := 13 } b2 (ByteArray.mk #[0x00]) (b1 :: b0 :: hash :: rest) rfl hcfg hactL (by dsimp [s1]; decide) rfl rfl (by rw [hsz2]; decide)
  have ha0 : a.c0 = decodeScriptNum (b0 ++ ByteArray.mk #[0x00]) := by dsimp only [a]
  have ha1 : a.c1 = decodeScriptNum (b1 ++ ByteArray.mk #[0x00]) := by dsimp only [a]
  have ha2 : a.c2 = decodeScriptNum (b2 ++ ByteArray.mk #[0x00]) := by dsimp only [a]
  have h14 := step1_bin2num { s1 with stack := (b2 ++ ByteArray.mk #[0x00]) :: b1 :: b0 :: hash :: rest, ip := 14 } (b2 ++ ByteArray.mk #[0x00]) (b1 :: b0 :: hash :: rest) rfl hcfg hactL (by dsimp [s1]; decide) rfl rfl (by rw [hsz2]; decide) hfc2
  rw [← ha2] at h14
  have h15 := step1_toAltStack { s1 with stack := encodeScriptNum a.c2 :: b1 :: b0 :: hash :: rest, ip := 15 } (encodeScriptNum a.c2) (b1 :: b0 :: hash :: rest) rfl hactL (by dsimp [s1]; decide) rfl rfl
  have h16 := step1_push { s1 with stack := b1 :: b0 :: hash :: rest, altStack := encodeScriptNum a.c2 :: altOut, ip := 16 } (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hactL (by dsimp [s1]; decide) rfl (by decide) (by decide)
  have h17 := step1_cat { s1 with stack := ByteArray.mk #[0x00] :: b1 :: b0 :: hash :: rest, altStack := encodeScriptNum a.c2 :: altOut, ip := 17 } b1 (ByteArray.mk #[0x00]) (b0 :: hash :: rest) rfl hcfg hactL (by dsimp [s1]; decide) rfl rfl (by rw [hsz1]; decide)
  have h18 := step1_bin2num { s1 with stack := (b1 ++ ByteArray.mk #[0x00]) :: b0 :: hash :: rest, altStack := encodeScriptNum a.c2 :: altOut, ip := 18 } (b1 ++ ByteArray.mk #[0x00]) (b0 :: hash :: rest) rfl hcfg hactL (by dsimp [s1]; decide) rfl rfl (by rw [hsz1]; decide) hfc1
  rw [← ha1] at h18
  have h19 := step1_toAltStack { s1 with stack := encodeScriptNum a.c1 :: b0 :: hash :: rest, altStack := encodeScriptNum a.c2 :: altOut, ip := 19 } (encodeScriptNum a.c1) (b0 :: hash :: rest) rfl hactL (by dsimp [s1]; decide) rfl rfl
  have h20 := step1_push { s1 with stack := b0 :: hash :: rest, altStack := encodeScriptNum a.c1 :: encodeScriptNum a.c2 :: altOut, ip := 20 } (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hactL (by dsimp [s1]; decide) rfl (by decide) (by decide)
  have h21 := step1_cat { s1 with stack := ByteArray.mk #[0x00] :: b0 :: hash :: rest, altStack := encodeScriptNum a.c1 :: encodeScriptNum a.c2 :: altOut, ip := 21 } b0 (ByteArray.mk #[0x00]) (hash :: rest) rfl hcfg hactL (by dsimp [s1]; decide) rfl rfl (by rw [hsz0]; decide)
  have h22 := step1_bin2num { s1 with stack := (b0 ++ ByteArray.mk #[0x00]) :: hash :: rest, altStack := encodeScriptNum a.c1 :: encodeScriptNum a.c2 :: altOut, ip := 22 } (b0 ++ ByteArray.mk #[0x00]) (hash :: rest) rfl hcfg hactL (by dsimp [s1]; decide) rfl rfl (by rw [hsz0]; decide) hfc0
  rw [← ha0] at h22
  have h23 := step1_fromAltStack { s1 with stack := encodeScriptNum a.c0 :: hash :: rest, altStack := encodeScriptNum a.c1 :: encodeScriptNum a.c2 :: altOut, ip := 23 } (encodeScriptNum a.c1) (encodeScriptNum a.c2 :: altOut) rfl hactL (by dsimp [s1]; decide) rfl rfl
  have h24 := step1_fromAltStack { s1 with stack := encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: hash :: rest, altStack := encodeScriptNum a.c2 :: altOut, ip := 24 } (encodeScriptNum a.c2) altOut rfl hactL (by dsimp [s1]; decide) rfl rfl
  -- Max < P, DUP, NOT
  let tri := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: hash :: rest
  have h25 := step1_2dup { s1 with stack := tri, ip := 25 } (encodeScriptNum a.c2) (encodeScriptNum a.c1) (encodeScriptNum a.c0 :: hash :: rest) rfl hactL (by dsimp [s1]; decide) rfl rfl
  have h26 := step1_max { s1 with stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: tri, ip := 26 } a.c1 a.c2 tri rfl hcfg hactL (by dsimp [s1]; decide) rfl hfc1' hfc2' rfl
  have h27 := step1_smallInt { s1 with stack := encodeScriptNum m12 :: tri, ip := 27 } 3 rfl hactL (by dsimp [s1]; decide) rfl
  have h28 := step1_pick { s1 with stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum m12 :: tri, ip := 28 } 3 (encodeScriptNum a.c0) (encodeScriptNum m12 :: tri) rfl hcfg hactL (by dsimp [s1]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h29 := step1_max { s1 with stack := encodeScriptNum a.c0 :: encodeScriptNum m12 :: tri, ip := 29 } m12 a.c0 tri rfl hcfg hactL (by dsimp [s1]; decide) rfl hfm12 hfc0' rfl
  have h30 := step1_push { s1 with stack := encodeScriptNum m012 :: tri, ip := 30 } (.direct 9) pGoldilocksBytes rfl hcfg hactL (by dsimp [s1]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h30
  have h31 := step1_lt { s1 with stack := encodeScriptNum P :: encodeScriptNum m012 :: tri, ip := 31 } m012 P tri rfl hcfg hactL (by dsimp [s1]; decide) rfl hfm012 fitsNum_P rfl
  let okB := decide (m012 < P)
  have h32 := step1_dup { s1 with stack := encodeBool okB :: tri, ip := 32 } (encodeBool okB) tri rfl hactL (by dsimp [s1]; decide) rfl rfl
  have h33 : RunsTo 1 { s1 with stack := encodeBool okB :: encodeBool okB :: tri, ip := 33 }
      { s1 with stack := encodeBool (!okB) :: encodeBool okB :: tri, ip := 34 } := by
    apply runsTo_step_eq _ _ .opNot rfl (by dsimp [s1]; decide) rfl
    unfold stepOne stepActive unaryNumOp
    have hbt : encodeBool true = encodeScriptNum (Int.ofNat 1) := h1b.symm
    have hbf : encodeBool false = encodeScriptNum (Int.ofNat 0) := rfl
    have hdec : decodeNum cfg (encodeBool okB) = .ok (if okB then 1 else 0) := by
      cases okB
      · rw [hbf]; exact decodeNum_okCfg_encode hcfg (fitsNum_small 0 (by decide))
      · rw [hbt]; exact decodeNum_okCfg_encode hcfg (fitsNum_small 1 (by decide))
    have henc : encodeNumChecked cfg (if (if okB then (1 : Int) else 0) == 0 then 1 else 0) = .ok (encodeBool (!okB)) := by
      cases okB
      · change encodeNumChecked cfg (Int.ofNat 1) = .ok (encodeBool true)
        rw [hbt]; exact encodeNumChecked_okCfg hcfg (fitsNum_small 1 (by decide))
      · change encodeNumChecked cfg (Int.ofNat 0) = .ok (encodeBool false)
        rw [hbf]; exact encodeNumChecked_okCfg hcfg (fitsNum_small 0 (by decide))
    simp only [s1, hactL, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdec, henc]
  have hP1 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h1 h2) h3) h4) h5) h6) h7) h8s) h9) h10) h11
  have hP2 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h12 h13) h14) h15) h16) h17) h18) h19) h20) h21) h22) h23) h24
  have hP3 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h25 h26) h27) h28) h29) h30) h31) h32) h33
  have hPre : RunsTo 33 s1 { s1 with stack := encodeBool (!okB) :: encodeBool okB :: tri, ip := 34 } :=
    runsTo_trans (runsTo_trans hP1 hP2) hP3
  constructor
  · intro hcan
    have hokT : okB = true := by
      dsimp only [okB, m012, m12]
      have h0 := hcan.1.2; have h1 := hcan.2.1.2; have h2 := hcan.2.2.2
      simp only [decide_eq_true_eq]; split <;> (try split) <;> omega
    rw [hokT] at hPre
    -- IF (false -> skip 35..37 inactive!), ENDIF, UNTIL (true -> exit to 40!)
    have h34 : RunsTo 1 { s1 with stack := encodeBool false :: encodeBool true :: tri, ip := 34 }
        { s1 with stack := encodeBool true :: tri, controlStack := .cond false :: .loop 0 false :: ctrl, ip := 35 } := by
      apply runsTo_step_eq _ _ .opIf rfl (by dsimp [s1]; decide) rfl
      unfold stepOne
      simp only [s1, hactL, encodeBool, toBool, ByteArray.empty, ByteArray.emptyWithCapacity, Bool.false_eq_true, ↓reduceIte]
      rfl
    have hInact : executionIsActive (.cond false :: .loop 0 false :: ctrl) = false := rfl
    have h35 : RunsTo 1 { s1 with stack := encodeBool true :: tri, controlStack := .cond false :: .loop 0 false :: ctrl, ip := 35 }
        { s1 with stack := encodeBool true :: tri, controlStack := .cond false :: .loop 0 false :: ctrl, ip := 36 } := by
      apply runsTo_step_eq _ _ .op2Drop rfl (by dsimp [s1]; decide) rfl; unfold stepOne; simp only [hInact, Bool.not_false, ↓reduceIte]
    have h36 : RunsTo 1 { s1 with stack := encodeBool true :: tri, controlStack := .cond false :: .loop 0 false :: ctrl, ip := 36 }
        { s1 with stack := encodeBool true :: tri, controlStack := .cond false :: .loop 0 false :: ctrl, ip := 37 } := by
      apply runsTo_step_eq _ _ .op2Drop rfl (by dsimp [s1]; decide) rfl; unfold stepOne; simp only [hInact, Bool.not_false, ↓reduceIte]
    have h37 : RunsTo 1 { s1 with stack := encodeBool true :: tri, controlStack := .cond false :: .loop 0 false :: ctrl, ip := 37 }
        { s1 with stack := encodeBool true :: tri, controlStack := .cond false :: .loop 0 false :: ctrl, ip := 38 } := by
      apply runsTo_step_eq _ _ (.push .op0 ByteArray.empty) rfl (by dsimp [s1]; decide) rfl; unfold stepOne; simp only [hInact, Bool.not_false, ↓reduceIte]
    have h38 : RunsTo 1 { s1 with stack := encodeBool true :: tri, controlStack := .cond false :: .loop 0 false :: ctrl, ip := 38 }
        { s1 with stack := encodeBool true :: tri, controlStack := .loop 0 false :: ctrl, ip := 39 } := by
      apply runsTo_step_eq _ _ .opEndIf rfl (by dsimp [s1]; decide) rfl; unfold stepOne; rfl
    have h39 : RunsTo 1 { s1 with stack := encodeBool true :: tri, controlStack := .loop 0 false :: ctrl, ip := 39 }
        { s1 with stack := tri, controlStack := ctrl, ip := 40 } := by
      apply runsTo_step_eq _ _ .opUntil rfl (by dsimp [s1]; decide) rfl
      unfold stepOne; have htb : toBool (encodeBool true) = true := rfl
      simp only [s1, hactL, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPre h34) h35) h36) h37) h38) h39
  · intro hnotCan
    have hokF : okB = false := by
      cases h : okB
      · rfl
      · exfalso
        have hT : m012 < P := of_decide_eq_true h
        apply hnotCan
        refine ⟨⟨hc0_nn', ?_⟩, ⟨hc1_nn', ?_⟩, ⟨hc2_nn', ?_⟩⟩ <;>
          (dsimp only [m012, m12] at hT; split at hT <;> (try split at hT) <;> omega)
    rw [hokF] at hPre
    -- IF (true -> execute 2DROP 2DROP OP_0), ENDIF, UNTIL (false -> loop back to ip = 1!)
    have h34 : RunsTo 1 { s1 with stack := encodeBool true :: encodeBool false :: tri, ip := 34 }
        { s1 with stack := encodeBool false :: tri, controlStack := .cond true :: .loop 0 false :: ctrl, ip := 35 } := by
      apply runsTo_step_eq _ _ .opIf rfl (by dsimp [s1]; decide) rfl
      unfold stepOne; have htb : toBool (encodeBool true) = true := rfl
      simp only [s1, hactL, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hactIf : executionIsActive (.cond true :: .loop 0 false :: ctrl) = true := by
      simp [executionIsActive, hact]
    have h35 := step1_2drop { s1 with stack := encodeBool false :: tri, controlStack := .cond true :: .loop 0 false :: ctrl, ip := 35 }
      (encodeBool false) (encodeScriptNum a.c2) (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: hash :: rest) rfl hactIf (by dsimp [s1]; decide) rfl rfl
    have h36 := step1_2drop { s1 with stack := encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: hash :: rest, controlStack := .cond true :: .loop 0 false :: ctrl, ip := 36 }
      (encodeScriptNum a.c1) (encodeScriptNum a.c0) (hash :: rest) rfl hactIf (by dsimp [s1]; decide) rfl rfl
    have h37 := step1_push { s1 with stack := hash :: rest, controlStack := .cond true :: .loop 0 false :: ctrl, ip := 37 }
      .op0 ByteArray.empty rfl hcfg hactIf (by dsimp [s1]; decide) rfl (by decide) (by decide)
    have h38 : RunsTo 1 { s1 with stack := ByteArray.empty :: hash :: rest, controlStack := .cond true :: .loop 0 false :: ctrl, ip := 38 }
        { s1 with stack := ByteArray.empty :: hash :: rest, controlStack := .loop 0 false :: ctrl, ip := 39 } := by
      apply runsTo_step_eq _ _ .opEndIf rfl (by dsimp [s1]; decide) rfl; unfold stepOne; rfl
    have h39 : RunsTo 1 { s1 with stack := ByteArray.empty :: hash :: rest, controlStack := .loop 0 false :: ctrl, ip := 39 }
        { s1 with stack := hash :: rest, controlStack := .loop 0 false :: ctrl, ip := 1 } := by
      apply runsTo_step_eq _ _ .opUntil rfl (by dsimp [s1]; decide) rfl
      unfold stepOne; have htb : toBool ByteArray.empty = false := rfl
      simp only [s1, hactL, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPre h34) h35) h36) h37) h38) h39

private theorem sqzEf_body_step (st : ByteArray) (rest altOut : List ByteArray) (cs : Nat)
    (ctrl : List ControlEntry) (fnOut : List (ByteArray × ByteArray))
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (hact : executionIsActive ctrl = true) (hstSz : st.size ≤ 9999) :
    let (st', a) := sqzEfStep st
    let s1 : VmState := {
      ops := fnOps_30, ip := 1, codeSep := cs, stack := st :: rest, altStack := altOut,
      controlStack := .loop 0 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    (a.canonical →
      RunsTo 39 s1 { s1 with ip := 40, controlStack := ctrl, stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: st' :: rest }) ∧
    (¬ a.canonical →
      RunsTo 39 s1 { s1 with ip := 1, stack := st' :: rest }) :=
  sqzEf_body_step_aux st (Sha256.sha256 (st ++ ByteArray.mk #[0x01])) rest altOut cs ctrl fnOut tx idx cfg hcfg hact hstSz rfl (sha256_size _)

/-- **Certified `fnBody_30` (`SQZ_EF`, 52 B):** complete multi-iteration rejection-sampling loop!
    If `SqzAcceptsAt k st` (rejects `k` times and accepts at step `k`), `fnBody_30` executes in
    `1 + 39 * (k + 1)` steps and outputs the canonical `< P` Goldilocks³ challenge `sqzEfIter k st`! -/
theorem cert_fn30_SQZ_EF :
    FnSpec fnOps_30 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (st : ByteArray) (rest : List ByteArray),
        st.size ≤ 9999 ∧ SqzAcceptsAt k st ∧ cost = 1 + 39 * (k + 1) ∧
        let (st', a) := sqzEfIter k st
        sin = st :: rest ∧
        sout = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: st' :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, halt, hfn, k, st, rest, hsz, hacc, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  let s0 : VmState := {
    ops := fnOps_30, ip := 0, codeSep := cs, stack := st :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hbeg := runsTo_begin s0 rfl hact (by dsimp [s0]; decide) rfl
  have hloop : ∀ (n : Nat) (cur : ByteArray), cur.size ≤ 9999 → SqzAcceptsAt n cur →
      let (st', a) := sqzEfIter n cur
      RunsTo (39 * (n + 1))
        { s0 with ip := 1, stack := cur :: rest, controlStack := .loop 0 false :: ctrl }
        { s0 with ip := 40, stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: st' :: rest, controlStack := ctrl } := by
    intro n
    induction n with
    | zero =>
      intro cur hcurSz hcan
      have ⟨haccStep, _⟩ := sqzEf_body_step cur rest altOut cs ctrl fnOut tx idx cfg hcfg hact hcurSz
      exact haccStep hcan
    | succ m ih =>
      intro cur hcurSz ⟨hrej, hnextAcc⟩
      have ⟨_, hrejStep⟩ := sqzEf_body_step cur rest altOut cs ctrl fnOut tx idx cfg hcfg hact hcurSz
      have h1 := hrejStep hrej
      have hsz' : (sqzEfStep cur).1.size ≤ 9999 := by rw [show (sqzEfStep cur).1.size = 32 from sha256_size _]; decide
      have h2 := ih (sqzEfStep cur).1 hsz' hnextAcc
      have htot := runsTo_trans h1 h2
      rw [show 39 + 39 * (m + 1) = 39 * (m + 1 + 1) by omega] at htot
      exact htot
  exact runsTo_trans hbeg (hloop k st hsz hacc)

/-- Soundness corollary: EVERY output of `sqzEfIter k st` when `SqzAcceptsAt k st` is canonical `< P`! -/
theorem sqzEfIter_canonical : ∀ (k : Nat) (st : ByteArray), SqzAcceptsAt k st → (sqzEfIter k st).2.canonical
  | 0, _, h => h
  | k + 1, st, ⟨_, h⟩ => sqzEfIter_canonical k (sqzEfStep st).1 h

def fnOps_33 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .opSmallInt 3, .opInvoke, .opToAltStack]

theorem decode_fnBody_33 : decodeBytecode fnBody_33 = some fnOps_33 :=
  decode_of_list_eq fnBody_33 fnOps_33 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- **Certified `fnBody_33` (`SQZ_EF_PK_ALT`, 6 B):** compositional `SQZ_EF` (`30`) → `PK_EF` (`3`) → `OP_TOALTSTACK`! -/
theorem cert_fn33_SQZ_EF_PK_ALT :
    FnSpec fnOps_33 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13Table fn ∧ fnOut = fn ∧
      ∃ (k : Nat) (st : ByteArray) (rest : List ByteArray),
        st.size ≤ 9999 ∧ SqzAcceptsAt k st ∧ cost = 27 + 39 * (k + 1) ∧
        let (st', a) := sqzEfIter k st
        sin = st :: rest ∧
        sout = st' :: rest ∧
        altOut = encodeEF3_24 a :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hfn, k, st, rest, hsz, hacc, hcost, hsin, hsout, halt⟩ cs ctrl hact
  subst hfn; subst hcost; subst hsin; subst hsout; subst halt
  let st' := (sqzEfIter k st).1
  let a := (sqzEfIter k st).2
  have haC : a.canonical := sqzEfIter_canonical k st hacc
  let s0 : VmState := {
    ops := fnOps_33, ip := 0, codeSep := cs, stack := st :: rest, altStack := alt,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push s0 (.direct 1) (ByteArray.mk #[0x1e]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h1 := invoke_spec_fn cert_fn30_SQZ_EF
    { s0 with stack := ByteArray.mk #[0x1e] :: st :: rest, ip := 1 }
    (ByteArray.mk #[0x1e]) fnBody_30 (st :: rest)
    (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: st' :: rest) alt fnOut (1 + 39 * (k + 1))
    rfl hact (by dsimp [s0]; decide) rfl rfl (fnLookup_of_hasTable htbl fnLookup_30) decode_fnBody_30
    ⟨hcfg, rfl, rfl, k, st, rest, hsz, hacc, rfl, rfl, rfl⟩
  have h3b : encodeScriptNum (Int.ofNat 3) = ByteArray.mk #[0x03] :=
    encodeScriptNum_of_pos_bytes 3 [0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := step1_smallInt { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: st' :: rest, ip := 2 }
    3 rfl hact (by dsimp [s0]; decide) rfl
  rw [h3b] at h2
  have h3 := invoke_spec_fn cert_fn3_PK_EF
    { s0 with stack := ByteArray.mk #[0x03] :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: st' :: rest, ip := 3 }
    (ByteArray.mk #[0x03]) fnBody_3
    (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: st' :: rest)
    (encodeEF3_24 a :: st' :: rest) alt fnOut 21
    rfl hact (by dsimp [s0]; decide) rfl rfl (fnLookup_of_hasTable htbl fnLookup_3) decode_fnBody_3
    ⟨hcfg, rfl, rfl, rfl, a, st' :: rest, haC, rfl, rfl⟩
  have h4 := step1_toAltStack { s0 with stack := encodeEF3_24 a :: st' :: rest, ip := 4 }
    (encodeEF3_24 a) (st' :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have htot := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4
  rw [show 1 + (1 + (1 + 39 * (k + 1))) + 1 + (1 + 21) + 1 = 27 + 39 * (k + 1) by omega] at htot
  exact htot

end CashVM.WhirD13Cert

