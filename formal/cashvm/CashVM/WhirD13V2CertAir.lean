import CashVM.HoareStep
import CashVM.WhirD13V2Spec
import CashVM.WhirD13V2CertEqMle

/-!
# CashVM.WhirD13V2CertAir

Direct zero-`sorry` Lean 4 bytecode certification of shipped `v2FnBody_113`
(`EVAL_AIR`, 1,750 B, 776 ops, 4 loops, 0 `OP_IF`s) from `whir-m1-d13-v2/code/blob1.hex`:

- Genuine mathematical specification `evalAirV2Spec` of the 109-constraint, 32-S-box,
  3-phase Poseidon2 AIR (49 Phase-0 + 32 Phase-1 + 28 Phase-2 degree-7 constraints)
  with Phase-0 linear `M_E⁻¹` input recovery (`ME_INV_SPLIT` + `M4_INV35_P` + `inv105`).
- Exact algebraic equivalence theorem `evalAirV2Block_eq_evalAirV2Spec` proving that
  the block-Horner compressed evaluation equals the flat 109-constraint Horner sum.
- Pure-kernel chunked bytecode decoding `decode_v2FnBody_113` via `decode_of_chunks_eq`
  (24 chunks, zero monolithic `decide`).
- Complete end-to-end Hoare certification `cert_v2_fn113_EVAL_AIR` (exact VM cost `31,844`).

**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**.
-/

/-! ## Part 1: Mathematical Specification (`evalAirV2Spec`) & Algebraic Bridges -/

set_option maxRecDepth 2000

namespace CashVM.WhirD13V2Spec

open CashVM
open CashVM.WhirLayer2
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Cert

/-- v2 phase-indexed round-constant table `RCT[phase][col]` (`3 × 32`):
    includes `RCT[0][0..7] = RC_INIT[0]` so all 32 S-boxes share a single loop. -/
def rcPhaseV2 (phase col : Nat) : Int :=
  match phase with
  | 0 => if col < 8 then (RC_INIT.getD 0 #[]).getD col 0
         else if col < 16 then (RC_INIT.getD 1 #[]).getD (col - 8) 0
         else if col < 24 then (RC_INIT.getD 2 #[]).getD (col - 16) 0
         else 0
  | 1 => if col < 8 then (RC_INIT.getD 3 #[]).getD col 0
         else if col < 30 then RC_INT.getD (col - 8) 0
         else 0
  | 2 => (RC_FINAL.getD (col / 8) #[]).getD (col % 8) 0
  | _ => 0

/-- One cyclic row of `35 · M4⁻¹`: `17·d + 3·b - 4·a - 11·c` in `EF3`. -/
def m4Inv35RowSpec (a b c d : EF3) : EF3 :=
  EF3.sub (EF3.sub (EF3.add (EF3.scale d 17) (EF3.scale b 3)) (EF3.scale a 4)) (EF3.scale c 11)

/-- `35 · M4⁻¹` on 4 `EF3` lanes. -/
def m4Inv35Spec (x0 x1 x2 x3 : EF3) : EF3 × EF3 × EF3 × EF3 :=
  (m4Inv35RowSpec x0 x1 x2 x3,
   m4Inv35RowSpec x1 x2 x3 x0,
   m4Inv35RowSpec x2 x3 x0 x1,
   m4Inv35RowSpec x3 x0 x1 x2)

/-- Exact Poseidon2 width-8 inverse external matrix `M_E⁻¹` on 8 `EF3` lanes:
    `M_E⁻¹ = (1/105) · (35·M4⁻¹ ⊕ 35·M4⁻¹) · [[2I, -I], [-I, 2I]]`. -/
def meInvSpec (c : Array EF3) : Array EF3 :=
  let getC i := c.getD i EF3.zero
  let u0 := EF3.sub (EF3.scale (getC 0) 2) (getC 4)
  let u1 := EF3.sub (EF3.scale (getC 1) 2) (getC 5)
  let u2 := EF3.sub (EF3.scale (getC 2) 2) (getC 6)
  let u3 := EF3.sub (EF3.scale (getC 3) 2) (getC 7)
  let v0 := EF3.sub (EF3.scale (getC 4) 2) (getC 0)
  let v1 := EF3.sub (EF3.scale (getC 5) 2) (getC 1)
  let v2 := EF3.sub (EF3.scale (getC 6) 2) (getC 2)
  let v3 := EF3.sub (EF3.scale (getC 7) 2) (getC 3)
  let (ru0, ru1, ru2, ru3) := m4Inv35Spec u0 u1 u2 u3
  let (rv0, rv1, rv2, rv3) := m4Inv35Spec v0 v1 v2 v3
  #[EF3.scale ru0 inv105, EF3.scale ru1 inv105, EF3.scale ru2 inv105, EF3.scale ru3 inv105,
    EF3.scale rv0 inv105, EF3.scale rv1 inv105, EF3.scale rv2 inv105, EF3.scale rv3 inv105]

/-- Genuine 3-phase 32-S-box Poseidon2 AIR evaluator (`whir-m1-d13-v2` `EVAL_AIR`, `fn 113`):
    evaluates all 109 degree-7 constraints (49 Phase 0 + 32 Phase 1 + 28 Phase 2)
    compressed in Horner order with challenge `alpha`. -/
def evalAirV2Spec (r col nxt : Array EF3) (nf : Array Int) (alpha : EF3) : EF3 :=
  let getR i := r.getD i EF3.zero
  let getC i := col.getD i EF3.zero
  let getN i := nxt.getD i EF3.zero
  let sel0 := EF3.mul (EF3.oneMinus (getR 5)) (EF3.oneMinus (getR 6))
  let sel1 := EF3.mul (getR 5) (EF3.oneMinus (getR 6))
  let sel2 := EF3.mul (EF3.oneMinus (getR 5)) (getR 6)
  let tail0 := (List.range 4).foldl (fun acc k => EF3.mul acc (EF3.oneMinus (getR (k + 1)))) EF3.one
  let isSlot0 := EF3.mul (EF3.oneMinus (getR 0)) tail0
  let isSlot1 := EF3.mul (getR 0) tail0
  let notSlot0 := EF3.oneMinus isSlot0
  let y : Array EF3 := Array.ofFn (n := 32) fun c =>
    let rc := EF3.add (EF3.add (EF3.scale sel0 (rcPhaseV2 0 c.val)) (EF3.scale sel1 (rcPhaseV2 1 c.val)))
                      (EF3.scale sel2 (rcPhaseV2 2 c.val))
    EF3.sbox7 (EF3.add (getC c.val) rc)
  let sIn := meInvSpec (Array.ofFn (n := 8) fun i => getC i.val)
  let push (acc c : EF3) := EF3.add (EF3.mul acc alpha) c
  -- Phase 0 (49 constraints)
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
  let p0Acc := p0Cs.foldl push EF3.zero
  let acc0 := EF3.mul sel0 p0Acc
  -- Phase 1 (32 constraints)
  let st0 := meY0
  let (stFin, p1Mid) := (List.range 22).foldl
    (fun (st, acc) rIdx =>
      let acc' := push acc (EF3.sub (getC (8 + rIdx)) (st.getD 0 EF3.zero))
      let st' := miSpec (st.set! 0 (y.getD (8 + rIdx) EF3.zero))
      (st', acc'))
    (st0, EF3.zero)
  let p1Tail : List EF3 :=
    (List.range 8).map (fun j => EF3.sub (getN j) (stFin.getD j EF3.zero)) ++ [getC 30, getC 31]
  let p1Acc := p1Tail.foldl push p1Mid
  let acc1 := EF3.add (EF3.mul acc0 (EF3.pow alpha 32)) (EF3.mul sel1 p1Acc)
  -- Phase 2 (28 constraints)
  let meY3 := meSpec (Array.ofFn (n := 8) fun i => y.getD (24 + i.val) EF3.zero)
  let p2Cs : List EF3 :=
    (List.range 8).map (fun j => EF3.sub (getC (8 + j)) (meY0.getD j EF3.zero)) ++
    (List.range 8).map (fun j => EF3.sub (getC (16 + j)) (meY1.getD j EF3.zero)) ++
    (List.range 8).map (fun j => EF3.sub (getC (24 + j)) (meY2.getD j EF3.zero)) ++
    (List.range 4).map (fun j => EF3.sub (getN (8 + j)) (meY3.getD j EF3.zero))
  let p2Acc := p2Cs.foldl push EF3.zero
  EF3.add (EF3.mul acc1 (EF3.pow alpha 28)) (EF3.mul sel2 p2Acc)

/-- Block-Horner factored form matching the exact algebraic schedule executed by `v2FnBody_113`. -/
def evalAirV2BlockSpec (r col nxt : Array EF3) (nf : Array Int) (alpha : EF3) : EF3 :=
  let getR i := r.getD i EF3.zero
  let getC i := col.getD i EF3.zero
  let getN i := nxt.getD i EF3.zero
  let sel0 := EF3.mul (EF3.oneMinus (getR 5)) (EF3.oneMinus (getR 6))
  let sel1 := EF3.mul (getR 5) (EF3.oneMinus (getR 6))
  let sel2 := EF3.mul (EF3.oneMinus (getR 5)) (getR 6)
  let tail0 := (List.range 4).foldl (fun acc k => EF3.mul acc (EF3.oneMinus (getR (k + 1)))) EF3.one
  let isSlot0 := EF3.mul (EF3.oneMinus (getR 0)) tail0
  let isSlot1 := EF3.mul (getR 0) tail0
  let notSlot0 := EF3.oneMinus isSlot0
  let y : Array EF3 := Array.ofFn (n := 32) fun c =>
    let rc := EF3.add (EF3.add (EF3.scale sel0 (rcPhaseV2 0 c.val)) (EF3.scale sel1 (rcPhaseV2 1 c.val)))
                      (EF3.scale sel2 (rcPhaseV2 2 c.val))
    EF3.sbox7 (EF3.add (getC c.val) rc)
  let sIn := meInvSpec (Array.ofFn (n := 8) fun i => getC i.val)
  let H := EF3.horner alpha
  let h4s0 := H ((List.range 4).map fun j => sIn.getD j EF3.zero)
  let h4s4 := H ((List.range 4).map fun j => sIn.getD (4 + j) EF3.zero)
  let a2 := EF3.sq alpha
  let a3 := EF3.mul a2 alpha
  let a4 := EF3.sq a2
  let a8 := EF3.sq a4
  let a16 := EF3.sq a8
  let a32 := EF3.sq a16
  let a28 := EF3.mul a4 (EF3.mul a8 a16)
  let h4po := H ((List.range 4).map fun j => getC (24 + j))
  let h8nx := H ((List.range 8).map fun j => getN j)
  let hc8  := H ((List.range 8).map fun j => getC (8 + j))
  let hc16 := H ((List.range 8).map fun j => getC (16 + j))
  let meY0 := meSpec (Array.ofFn (n := 8) fun i => y.getD i.val EF3.zero)
  let meY1 := meSpec (Array.ofFn (n := 8) fun i => y.getD (8 + i.val) EF3.zero)
  let meY2 := meSpec (Array.ofFn (n := 8) fun i => y.getD (16 + i.val) EF3.zero)
  let meY3 := meSpec (Array.ofFn (n := 8) fun i => y.getD (24 + i.val) EF3.zero)
  let hmy0 := H ((List.range 8).map fun j => meY0.getD j EF3.zero)
  let hmy1 := H ((List.range 8).map fun j => meY1.getD j EF3.zero)
  let hmy2 := H ((List.range 8).map fun j => meY2.getD j EF3.zero)
  let bit := getC 28
  -- Phase 0
  let p0_0 := EF3.sub hc8 hmy0
  let p0_1 := EF3.add (EF3.mul p0_0 a8) (EF3.sub hc16 hmy1)
  let p0_2 := EF3.add (EF3.mul p0_1 a8) (EF3.sub h8nx hmy2)
  let p0_3 := EF3.add (EF3.mul p0_2 a4) (EF3.mul (EF3.mul notSlot0 (EF3.oneMinus bit)) (EF3.sub h4s0 h4po))
  let p0_4 := EF3.add (EF3.mul p0_3 a4) (EF3.mul (EF3.mul notSlot0 bit) (EF3.sub h4s4 h4po))
  let p0_5 := EF3.add (EF3.mul p0_4 alpha) (EF3.mul bit (EF3.sub bit EF3.one))
  let p0_6 := EF3.add (EF3.mul p0_5 alpha) (EF3.mul (EF3.add isSlot0 isSlot1) bit)
  let p0_7 := EF3.add (EF3.mul p0_6 a4) (EF3.mul (EF3.sub h4s4 (EF3.ofBase (IV_NF.getD 3 0))) isSlot0)
  let hRoot := H ((List.range 4).map fun j => EF3.ofBase (ROOT_T0.getD j 0))
  let p0_8 := EF3.add (EF3.mul p0_7 a4) (EF3.mul (EF3.sub h4po hRoot) isSlot0)
  let hNf := H ((List.range 4).map fun j => EF3.ofBase (nf.getD j 0))
  let p0_9 := EF3.add (EF3.mul p0_8 a4) (EF3.mul (EF3.sub h4po hNf) isSlot1)
  let p0_10 := EF3.add (EF3.mul p0_9 a3) (H [getC 29, getC 30, getC 31])
  let acc0 := EF3.mul p0_10 sel0
  -- Phase 1
  let (stFin, p1Mid) := (List.range 22).foldl
    (fun (st, acc) rIdx =>
      let acc' := EF3.add (EF3.mul acc alpha) (EF3.sub (getC (8 + rIdx)) (st.getD 0 EF3.zero))
      let st' := miSpec (st.set! 0 (y.getD (8 + rIdx) EF3.zero))
      (st', acc'))
    (meY0, EF3.zero)
  let hStFin := H ((List.range 8).map fun j => stFin.getD j EF3.zero)
  let p1_1 := EF3.add (EF3.sub h8nx hStFin) (EF3.mul p1Mid a8)
  let p1_2 := EF3.add (EF3.mul p1_1 a2) (H [getC 30, getC 31])
  let acc1 := EF3.add (EF3.mul acc0 a32) (EF3.mul p1_2 sel1)
  -- Phase 2
  let p2_0 := EF3.sub hc8 hmy0
  let p2_1 := EF3.add (EF3.mul p2_0 a8) (EF3.sub hc16 hmy1)
  let hc24 := H ((List.range 8).map fun j => getC (24 + j))
  let p2_2 := EF3.add (EF3.mul p2_1 a8) (EF3.sub hc24 hmy2)
  let h4nx8 := H ((List.range 4).map fun j => getN (8 + j))
  let hmy3 := H ((List.range 4).map fun j => meY3.getD j EF3.zero)
  let p2_3 := EF3.add (EF3.mul p2_2 a4) (EF3.sub h4nx8 hmy3)
  EF3.add (EF3.mul acc1 a28) (EF3.mul p2_3 sel2)

/-! ### `EF3` Ring & Horner Linearity Lemmas -/

private theorem ef3_add_comm (a b : EF3) : EF3.add a b = EF3.add b a := by
  unfold EF3.add fAdd; congr 1 <;> (congr 1; omega)

private theorem ef3_add_assoc (a b c : EF3) : EF3.add (EF3.add a b) c = EF3.add a (EF3.add b c) := by
  unfold EF3.add fAdd
  congr 1 <;> (rw [Int.add_emod (_ % P), Int.emod_emod, ← Int.add_emod];
               conv => rhs; rw [Int.add_emod _ (_ % P), Int.emod_emod, ← Int.add_emod]
               congr 1; omega)

private theorem ef3_add_zero (a : EF3) (ha : a.canonical) : EF3.add a EF3.zero = a := by
  cases a with | mk c0 c1 c2 =>
  unfold EF3.add EF3.zero fAdd
  simp only [Int.add_zero]
  congr 1
  · exact Int.emod_eq_of_lt ha.1.1 ha.1.2
  · exact Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2
  · exact Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2

private theorem ef3_zero_add (a : EF3) (ha : a.canonical) : EF3.add EF3.zero a = a := by
  rw [ef3_add_comm]; exact ef3_add_zero a ha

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

private theorem ef3_mul_add (a b c : EF3) :
    EF3.mul a (EF3.add b c) = EF3.add (EF3.mul a b) (EF3.mul a c) := by
  unfold EF3.mul EF3.add fAdd
  have push3 : ∀ x y z : Int, (x % P + y % P) % P = (x + y) % P := fun x y _ => by
    rw [Int.add_emod (x % P), Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  have pushMul : ∀ x y : Int, (x * (y % P)) % P = (x * y) % P := fun x y => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  congr 1
  · rw [push3 _ _ 0]
    have h1 : (a.c0 * ((b.c0 + c.c0) % P) + 7 * (a.c1 * ((b.c2 + c.c2) % P) + a.c2 * ((b.c1 + c.c1) % P))) % P =
              (a.c0 * (b.c0 + c.c0) + 7 * (a.c1 * (b.c2 + c.c2) + a.c2 * (b.c1 + c.c1))) % P := by
      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
    rw [h1]; congr 1; simp only [Int.mul_add]; omega
  · rw [push3 _ _ 0]
    have h1 : (a.c0 * ((b.c1 + c.c1) % P) + a.c1 * ((b.c0 + c.c0) % P) + 7 * (a.c2 * ((b.c2 + c.c2) % P))) % P =
              (a.c0 * (b.c1 + c.c1) + a.c1 * (b.c0 + c.c0) + 7 * (a.c2 * (b.c2 + c.c2))) % P := by
      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
    rw [h1]; congr 1; simp only [Int.mul_add]; omega
  · rw [push3 _ _ 0]
    have h1 : (a.c0 * ((b.c2 + c.c2) % P) + a.c1 * ((b.c1 + c.c1) % P) + a.c2 * ((b.c0 + c.c0) % P)) % P =
              (a.c0 * (b.c2 + c.c2) + a.c1 * (b.c1 + c.c1) + a.c2 * (b.c0 + c.c0)) % P := by
      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
    rw [h1]; congr 1; simp only [Int.mul_add]; omega

private theorem ef3_add_mul (a b c : EF3) :
    EF3.mul (EF3.add a b) c = EF3.add (EF3.mul a c) (EF3.mul b c) := by
  rw [EF3.mul_comm, ef3_mul_add, EF3.mul_comm c a, EF3.mul_comm c b]

private theorem ef3_mul_sub (a b c : EF3) :
    EF3.mul a (EF3.sub b c) = EF3.sub (EF3.mul a b) (EF3.mul a c) := by
  unfold EF3.mul EF3.sub fSub
  have hmodSub : ∀ x y : Int, (x % P - y % P + P) % P = (x - y) % P := fun x y => by
    simp only [Int.add_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
  congr 1
  · rw [hmodSub]
    have h1 : (a.c0 * ((b.c0 - c.c0 + P) % P) + 7 * (a.c1 * ((b.c2 - c.c2 + P) % P) + a.c2 * ((b.c1 - c.c1 + P) % P))) % P =
              (a.c0 * (b.c0 - c.c0) + 7 * (a.c1 * (b.c2 - c.c2) + a.c2 * (b.c1 - c.c1))) % P := by
      simp only [Int.add_emod, Int.sub_emod, Int.mul_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
    rw [h1]; congr 1; simp only [Int.mul_sub, Int.mul_add]; omega
  · rw [hmodSub]
    have h1 : (a.c0 * ((b.c1 - c.c1 + P) % P) + a.c1 * ((b.c0 - c.c0 + P) % P) + 7 * (a.c2 * ((b.c2 - c.c2 + P) % P))) % P =
              (a.c0 * (b.c1 - c.c1) + a.c1 * (b.c0 - c.c0) + 7 * (a.c2 * (b.c2 - c.c2))) % P := by
      simp only [Int.add_emod, Int.sub_emod, Int.mul_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
    rw [h1]; congr 1; simp only [Int.mul_sub, Int.mul_add]; omega
  · rw [hmodSub]
    have h1 : (a.c0 * ((b.c2 - c.c2 + P) % P) + a.c1 * ((b.c1 - c.c1 + P) % P) + a.c2 * ((b.c0 - c.c0 + P) % P)) % P =
              (a.c0 * (b.c2 - c.c2) + a.c1 * (b.c1 - c.c1) + a.c2 * (b.c0 - c.c0)) % P := by
      simp only [Int.add_emod, Int.sub_emod, Int.mul_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
    rw [h1]; congr 1; simp only [Int.mul_sub, Int.mul_add]; omega

private theorem ef3_sub_mul (a b c : EF3) :
    EF3.mul (EF3.sub a b) c = EF3.sub (EF3.mul a c) (EF3.mul b c) := by
  rw [EF3.mul_comm, ef3_mul_sub, EF3.mul_comm c a, EF3.mul_comm c b]

private theorem ef3_sub_add_sub (a b c d : EF3) :
    EF3.add (EF3.sub a b) (EF3.sub c d) = EF3.sub (EF3.add a c) (EF3.add b d) := by
  unfold EF3.add EF3.sub fAdd fSub
  have h : ∀ u v w t : Int, ((u - v + P) % P + (w - t + P) % P) % P = ((u + w) % P - (v + t) % P + P) % P := by
    intro u v w t
    have hL : ((u - v + P) % P + (w - t + P) % P) % P = (u - v + (w - t)) % P := by
      simp only [Int.add_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
    have hR : ((u + w) % P - (v + t) % P + P) % P = (u + w - (v + t)) % P := by
      simp only [Int.add_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
    rw [hL, hR]; congr 1; omega
  congr 1 <;> exact h _ _ _ _

private theorem ef3_mul_assoc (a b c : EF3) :
    EF3.mul (EF3.mul a b) c = EF3.mul a (EF3.mul b c) := by
  unfold EF3.mul
  congr 1
  · have hL : (((a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) % P) * c.c0 +
        7 * (((a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) % P) * c.c2 +
             ((a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) % P) * c.c1)) % P =
        ((a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) * c.c0 +
        7 * ((a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) * c.c2 +
             (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) * c.c1)) % P := by
      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
    have hR : (a.c0 * ((b.c0 * c.c0 + 7 * (b.c1 * c.c2 + b.c2 * c.c1)) % P) +
        7 * (a.c1 * ((b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0) % P) +
             a.c2 * ((b.c0 * c.c1 + b.c1 * c.c0 + 7 * (b.c2 * c.c2)) % P))) % P =
        (a.c0 * (b.c0 * c.c0 + 7 * (b.c1 * c.c2 + b.c2 * c.c1)) +
        7 * (a.c1 * (b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0) +
             a.c2 * (b.c0 * c.c1 + b.c1 * c.c0 + 7 * (b.c2 * c.c2)))) % P := by
      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
    rw [hL, hR]; congr 1
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have t1 : ∀ x y : Int, 7 * x * y = 7 * (x * y) := fun x y => Int.mul_assoc 7 x y
    have t2 : ∀ x y : Int, x * (7 * y) = 7 * (x * y) := fun x y => by rw [← Int.mul_assoc, Int.mul_comm x 7, Int.mul_assoc]
    simp only [t1, t2]; omega
  · have hL : (((a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) % P) * c.c1 +
        ((a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) % P) * c.c0 +
        7 * (((a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) % P) * c.c2)) % P =
        ((a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) * c.c1 +
        (a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) * c.c0 +
        7 * ((a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) * c.c2)) % P := by
      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
    have hR : (a.c0 * ((b.c0 * c.c1 + b.c1 * c.c0 + 7 * (b.c2 * c.c2)) % P) +
        a.c1 * ((b.c0 * c.c0 + 7 * (b.c1 * c.c2 + b.c2 * c.c1)) % P) +
        7 * (a.c2 * ((b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0) % P))) % P =
        (a.c0 * (b.c0 * c.c1 + b.c1 * c.c0 + 7 * (b.c2 * c.c2)) +
        a.c1 * (b.c0 * c.c0 + 7 * (b.c1 * c.c2 + b.c2 * c.c1)) +
        7 * (a.c2 * (b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0))) % P := by
      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
    rw [hL, hR]; congr 1
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have t1 : ∀ x y : Int, 7 * x * y = 7 * (x * y) := fun x y => Int.mul_assoc 7 x y
    have t2 : ∀ x y : Int, x * (7 * y) = 7 * (x * y) := fun x y => by rw [← Int.mul_assoc, Int.mul_comm x 7, Int.mul_assoc]
    simp only [t1, t2]; omega
  · have hL : (((a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) % P) * c.c2 +
        ((a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) % P) * c.c1 +
        ((a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) % P) * c.c0) % P =
        ((a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) * c.c2 +
        (a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) * c.c1 +
        (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) * c.c0) % P := by
      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
    have hR : (a.c0 * ((b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0) % P) +
        a.c1 * ((b.c0 * c.c1 + b.c1 * c.c0 + 7 * (b.c2 * c.c2)) % P) +
        a.c2 * ((b.c0 * c.c0 + 7 * (b.c1 * c.c2 + b.c2 * c.c1)) % P)) % P =
        (a.c0 * (b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0) +
        a.c1 * (b.c0 * c.c1 + b.c1 * c.c0 + 7 * (b.c2 * c.c2)) +
        a.c2 * (b.c0 * c.c0 + 7 * (b.c1 * c.c2 + b.c2 * c.c1))) % P := by
      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
    rw [hL, hR]; congr 1
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have t1 : ∀ x y : Int, 7 * x * y = 7 * (x * y) := fun x y => Int.mul_assoc 7 x y
    have t2 : ∀ x y : Int, x * (7 * y) = 7 * (x * y) := fun x y => by rw [← Int.mul_assoc, Int.mul_comm x 7, Int.mul_assoc]
    simp only [t1, t2]; omega

private theorem ef3_pow_add (a : EF3) (m n : Nat) (_ha : a.canonical) :
    EF3.mul (EF3.pow a m) (EF3.pow a n) = EF3.pow a (m + n) := by
  induction m with
  | zero =>
    have hc : (EF3.pow a n).canonical := by
      cases n with
      | zero => unfold EF3.pow EF3.one EF3.canonical FpCanon P; decide
      | succ _ => exact EF3.mul_canonical _ _
    simp only [EF3.pow, Nat.zero_add]; rw [EF3.mul_comm]; exact ef3_mul_one _ hc
  | succ k ih =>
    simp only [EF3.pow, Nat.succ_add]
    rw [ef3_mul_assoc, ih]

private theorem ef3_foldl_push_shift (α acc : EF3) (cs : List EF3) (hacc : acc.canonical) :
    cs.foldl (fun a c => EF3.add (EF3.mul a α) c) acc =
      EF3.add (EF3.mul acc (EF3.pow α cs.length)) (EF3.horner α cs) := by
  induction cs generalizing acc with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, EF3.pow, EF3.horner]
    rw [ef3_mul_one acc hacc, ef3_add_zero acc hacc]
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons, EF3.horner]
    rw [ih (EF3.add (EF3.mul acc α) x) (EF3.add_canonical _ _)]
    rw [ih (EF3.add (EF3.mul EF3.zero α) x) (EF3.add_canonical _ _)]
    rw [ef3_zero_mul, ef3_add_mul, ef3_mul_assoc, ef3_add_assoc]
    have hpow : EF3.mul α (EF3.pow α xs.length) = EF3.pow α (xs.length + 1) := rfl
    rw [hpow]
    have hzx : EF3.add EF3.zero x = EF3.add EF3.zero x := rfl
    -- Simplify `mul (add zero x) p = mul x p`
    have hmulZ : EF3.mul (EF3.add EF3.zero x) (EF3.pow α xs.length) = EF3.mul x (EF3.pow α xs.length) := by
      rw [ef3_add_mul, ef3_zero_mul, ef3_zero_add _ (EF3.mul_canonical _ _)]
    rw [hmulZ]

private theorem ef3_horner_sub (α : EF3) (as bs : List EF3) (hlen : as.length = bs.length) :
    EF3.horner α (List.zipWith EF3.sub as bs) = EF3.sub (EF3.horner α as) (EF3.horner α bs) := by
  suffices h : ∀ (accA accB : EF3),
      (List.zipWith EF3.sub as bs).foldl (fun a c => EF3.add (EF3.mul a α) c) (EF3.sub accA accB) =
        EF3.sub (as.foldl (fun a c => EF3.add (EF3.mul a α) c) accA)
                (bs.foldl (fun a c => EF3.add (EF3.mul a α) c) accB) by
    have h0 : EF3.sub EF3.zero EF3.zero = EF3.zero := by
      unfold EF3.sub EF3.zero fSub P; decide
    have := h EF3.zero EF3.zero; rw [h0] at this; exact this
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => intro accA accB; rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      intro accA accB
      simp only [List.zipWith_cons_cons, List.foldl_cons]
      rw [ef3_sub_mul, ef3_sub_add_sub]
      exact ih bs (by simpa using hlen) _ _

private theorem ef3_horner_mul_left (α g : EF3) (cs : List EF3) :
    EF3.horner α (cs.map (EF3.mul g)) = EF3.mul g (EF3.horner α cs) := by
  suffices h : ∀ (acc : EF3),
      (cs.map (EF3.mul g)).foldl (fun a c => EF3.add (EF3.mul a α) c) (EF3.mul g acc) =
        EF3.mul g (cs.foldl (fun a c => EF3.add (EF3.mul a α) c) acc) by
    have := h EF3.zero; rw [ef3_mul_zero] at this; exact this
  induction cs with
  | nil => intro acc; rfl
  | cons c cs ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons]
    rw [ef3_mul_assoc, ← ef3_mul_add]
    exact ih _

private theorem ef3_horner_iv_nf (α : EF3) :
    EF3.horner α ((List.range 4).map fun k => EF3.ofBase (IV_NF.getD k 0)) =
      EF3.ofBase (IV_NF.getD 3 0) := by
  have hr : List.range 4 = [0, 1, 2, 3] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, EF3.horner, List.foldl_cons, List.foldl_nil]
  have h0 : EF3.ofBase (IV_NF.getD 0 0) = EF3.zero := by decide
  have h1 : EF3.ofBase (IV_NF.getD 1 0) = EF3.zero := by decide
  have h2 : EF3.ofBase (IV_NF.getD 2 0) = EF3.zero := by decide
  have hc3 : (EF3.ofBase (IV_NF.getD 3 0)).canonical := by
    unfold EF3.ofBase IV_NF EF3.canonical FpCanon P; decide
  rw [h0, h1, h2]
  have hz : EF3.zero.canonical := by unfold EF3.zero EF3.canonical FpCanon P; decide
  simp only [ef3_zero_mul, ef3_zero_add _ hz, ef3_zero_add _ hc3]

private theorem zipWith_range_map {α β γ : Type} (f : Nat → α) (g : Nat → β) (h : α → β → γ) (n : Nat) :
    List.zipWith h ((List.range n).map f) ((List.range n).map g) =
      (List.range n).map (fun i => h (f i) (g i)) := by
  have aux : ∀ l : List Nat, List.zipWith h (l.map f) (l.map g) = l.map (fun i => h (f i) (g i)) := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]
  exact aux (List.range n)

/-- **Algebraic Equivalence:** the block-Horner compressed evaluator `evalAirV2BlockSpec`
    equals the flat 109-constraint Poseidon2 AIR specification `evalAirV2Spec` for every
    canonical challenge `alpha`. -/
theorem evalAirV2Block_eq_evalAirV2Spec (r col nxt : Array EF3) (nf : Array Int) (alpha : EF3)
    (hAlpha : alpha.canonical) :
    evalAirV2BlockSpec r col nxt nf alpha = evalAirV2Spec r col nxt nf alpha := by
  have ha2 : EF3.sq alpha = EF3.pow alpha 2 := by
    change EF3.mul alpha alpha = EF3.mul alpha (EF3.mul alpha EF3.one)
    rw [ef3_mul_one alpha hAlpha]
  have ha3 : EF3.mul (EF3.sq alpha) alpha = EF3.pow alpha 3 := by
    rw [ha2, EF3.mul_comm]; rfl
  have ha4 : EF3.sq (EF3.sq alpha) = EF3.pow alpha 4 := by
    change EF3.mul (EF3.sq alpha) (EF3.sq alpha) = EF3.pow alpha 4
    rw [ha2, ef3_pow_add alpha 2 2 hAlpha]
  have ha8 : EF3.sq (EF3.sq (EF3.sq alpha)) = EF3.pow alpha 8 := by
    change EF3.mul (EF3.sq (EF3.sq alpha)) (EF3.sq (EF3.sq alpha)) = EF3.pow alpha 8
    rw [ha4, ef3_pow_add alpha 4 4 hAlpha]
  have ha16 : EF3.sq (EF3.sq (EF3.sq (EF3.sq alpha))) = EF3.pow alpha 16 := by
    change EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq (EF3.sq (EF3.sq alpha))) = EF3.pow alpha 16
    rw [ha8, ef3_pow_add alpha 8 8 hAlpha]
  have ha32 : EF3.sq (EF3.sq (EF3.sq (EF3.sq (EF3.sq alpha)))) = EF3.pow alpha 32 := by
    change EF3.mul (EF3.sq (EF3.sq (EF3.sq (EF3.sq alpha)))) (EF3.sq (EF3.sq (EF3.sq (EF3.sq alpha)))) = EF3.pow alpha 32
    rw [ha16, ef3_pow_add alpha 16 16 hAlpha]
  have ha28 : EF3.mul (EF3.sq (EF3.sq alpha))
      (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq (EF3.sq (EF3.sq (EF3.sq alpha))))) =
      EF3.pow alpha 28 := by
    rw [ha16, ha8, ha4, ef3_pow_add alpha 8 16 hAlpha, ef3_pow_add alpha 4 24 hAlpha]
  have hPushApp : ∀ (acc : EF3) (l1 l2 : List EF3),
      (l1 ++ l2).foldl (fun a c => EF3.add (EF3.mul a alpha) c) acc =
        l2.foldl (fun a c => EF3.add (EF3.mul a alpha) c)
          (l1.foldl (fun a c => EF3.add (EF3.mul a alpha) c) acc) := fun _ _ _ => List.foldl_append
  have hHSub : ∀ (n : Nat) (f g : Nat → EF3),
      EF3.sub (EF3.horner alpha ((List.range n).map f)) (EF3.horner alpha ((List.range n).map g)) =
        EF3.horner alpha ((List.range n).map fun j => EF3.sub (f j) (g j)) := fun n f g => by
    rw [← ef3_horner_sub alpha _ _ (by simp), zipWith_range_map]
  have hHScaleSub : ∀ (n : Nat) (s : EF3) (f g : Nat → EF3),
      EF3.mul s (EF3.sub (EF3.horner alpha ((List.range n).map f)) (EF3.horner alpha ((List.range n).map g))) =
        EF3.horner alpha ((List.range n).map fun j => EF3.mul s (EF3.sub (f j) (g j))) := fun n s f g => by
    rw [hHSub, ← ef3_horner_mul_left, List.map_map]; rfl
  have hStepN : ∀ (n : Nat) (acc : EF3) (cs : List EF3), cs.length = n → acc.canonical →
      EF3.add (EF3.mul acc (EF3.pow alpha n)) (EF3.horner alpha cs) =
        cs.foldl (fun a c => EF3.add (EF3.mul a alpha) c) acc := fun n acc cs hn h => by
    subst hn; exact (ef3_foldl_push_shift alpha acc cs h).symm
  have hCanF : ∀ (l : List EF3) (a : EF3), a.canonical →
      (l.foldl (fun x c => EF3.add (EF3.mul x alpha) c) a).canonical := by
    intro l; induction l with
    | nil => intro a ha; exact ha
    | cons _ _ ih => intro a _; exact ih _ (EF3.add_canonical _ _)
  have hCanH : ∀ (l : List EF3), (EF3.horner alpha l).canonical := fun l =>
    hCanF l EF3.zero (by unfold EF3.zero EF3.canonical FpCanon P; decide)
  have hP0 : ∀ (sIn meY0 meY1 meY2 : Array EF3) (isSlot0 isSlot1 notSlot0 : EF3),
      let getC i := col.getD i EF3.zero
      let getN i := nxt.getD i EF3.zero
      let h4s0 := EF3.horner alpha ((List.range 4).map fun j => sIn.getD j EF3.zero)
      let h4s4 := EF3.horner alpha ((List.range 4).map fun j => sIn.getD (4 + j) EF3.zero)
      let h4po := EF3.horner alpha ((List.range 4).map fun j => getC (24 + j))
      let h8nx := EF3.horner alpha ((List.range 8).map fun j => getN j)
      let hc8  := EF3.horner alpha ((List.range 8).map fun j => getC (8 + j))
      let hc16 := EF3.horner alpha ((List.range 8).map fun j => getC (16 + j))
      let hmy0 := EF3.horner alpha ((List.range 8).map fun j => meY0.getD j EF3.zero)
      let hmy1 := EF3.horner alpha ((List.range 8).map fun j => meY1.getD j EF3.zero)
      let hmy2 := EF3.horner alpha ((List.range 8).map fun j => meY2.getD j EF3.zero)
      let bit := getC 28
      let p0_0 := EF3.sub hc8 hmy0
      let p0_1 := EF3.add (EF3.mul p0_0 (EF3.pow alpha 8)) (EF3.sub hc16 hmy1)
      let p0_2 := EF3.add (EF3.mul p0_1 (EF3.pow alpha 8)) (EF3.sub h8nx hmy2)
      let p0_3 := EF3.add (EF3.mul p0_2 (EF3.pow alpha 4)) (EF3.mul (EF3.mul notSlot0 (EF3.oneMinus bit)) (EF3.sub h4s0 h4po))
      let p0_4 := EF3.add (EF3.mul p0_3 (EF3.pow alpha 4)) (EF3.mul (EF3.mul notSlot0 bit) (EF3.sub h4s4 h4po))
      let p0_5 := EF3.add (EF3.mul p0_4 alpha) (EF3.mul bit (EF3.sub bit EF3.one))
      let p0_6 := EF3.add (EF3.mul p0_5 alpha) (EF3.mul (EF3.add isSlot0 isSlot1) bit)
      let p0_7 := EF3.add (EF3.mul p0_6 (EF3.pow alpha 4)) (EF3.mul (EF3.sub h4s4 (EF3.ofBase (IV_NF.getD 3 0))) isSlot0)
      let hRoot := EF3.horner alpha ((List.range 4).map fun j => EF3.ofBase (ROOT_T0.getD j 0))
      let p0_8 := EF3.add (EF3.mul p0_7 (EF3.pow alpha 4)) (EF3.mul (EF3.sub h4po hRoot) isSlot0)
      let hNf := EF3.horner alpha ((List.range 4).map fun j => EF3.ofBase (nf.getD j 0))
      let p0_9 := EF3.add (EF3.mul p0_8 (EF3.pow alpha 4)) (EF3.mul (EF3.sub h4po hNf) isSlot1)
      let p0_10 := EF3.add (EF3.mul p0_9 (EF3.pow alpha 3)) (EF3.horner alpha [getC 29, getC 30, getC 31])
      p0_10 =
        ((List.range 8).map (fun j => EF3.sub (getC (8 + j)) (meY0.getD j EF3.zero)) ++
         (List.range 8).map (fun j => EF3.sub (getC (16 + j)) (meY1.getD j EF3.zero)) ++
         (List.range 8).map (fun j => EF3.sub (getN j) (meY2.getD j EF3.zero)) ++
         (List.range 4).map (fun j => EF3.mul (EF3.mul notSlot0 (EF3.oneMinus bit)) (EF3.sub (sIn.getD j EF3.zero) (getC (24 + j)))) ++
         (List.range 4).map (fun j => EF3.mul (EF3.mul notSlot0 bit) (EF3.sub (sIn.getD (4 + j) EF3.zero) (getC (24 + j)))) ++
         [ EF3.mul bit (EF3.sub bit EF3.one), EF3.mul (EF3.add isSlot0 isSlot1) bit ] ++
         (List.range 4).map (fun k => EF3.mul isSlot0 (EF3.sub (sIn.getD (4 + k) EF3.zero) (EF3.ofBase (IV_NF.getD k 0)))) ++
         (List.range 4).map (fun j => EF3.mul isSlot0 (EF3.sub (getC (24 + j)) (EF3.ofBase (ROOT_T0.getD j 0)))) ++
         (List.range 4).map (fun j => EF3.mul isSlot1 (EF3.sub (getC (24 + j)) (EF3.ofBase (nf.getD j 0)))) ++
         [ getC 29, getC 30, getC 31 ]).foldl (fun a c => EF3.add (EF3.mul a alpha) c) EF3.zero := by
    intro sIn meY0 meY1 meY2 isSlot0 isSlot1 notSlot0
    dsimp only
    simp only [hPushApp]
    rw [hHSub 8, hHSub 8, hHSub 8, hHScaleSub 4, hHScaleSub 4]
    rw [EF3.mul_comm (EF3.sub _ (EF3.ofBase (IV_NF.getD 3 0))), ← ef3_horner_iv_nf alpha, hHScaleSub 4]
    rw [EF3.mul_comm (EF3.sub _ (EF3.horner alpha ((List.range 4).map fun j => EF3.ofBase (ROOT_T0.getD j 0)))), hHScaleSub 4]
    rw [EF3.mul_comm (EF3.sub _ (EF3.horner alpha ((List.range 4).map fun j => EF3.ofBase (nf.getD j 0)))), hHScaleSub 4]
    rw [hStepN 8 _ _ (by simp) (hCanH _)]
    rw [hStepN 8 _ _ (by simp) (hCanF _ _ (hCanH _))]
    rw [hStepN 4 _ _ (by simp) (hCanF _ _ (hCanF _ _ (hCanH _)))]
    rw [hStepN 4 _ _ (by simp) (hCanF _ _ (hCanF _ _ (hCanF _ _ (hCanH _))))]
    have h2 : ∀ (acc x y : EF3),
        EF3.add (EF3.mul (EF3.add (EF3.mul acc alpha) x) alpha) y =
          ([x, y]).foldl (fun a c => EF3.add (EF3.mul a alpha) c) acc := fun _ _ _ => rfl
    rw [h2]
    rw [hStepN 4 _ _ (by simp) (hCanF _ _ (hCanF _ _ (hCanF _ _ (hCanF _ _ (hCanF _ _ (hCanH _))))))]
    rw [hStepN 4 _ _ (by simp) (hCanF _ _ (hCanF _ _ (hCanF _ _ (hCanF _ _ (hCanF _ _ (hCanF _ _ (hCanH _)))))))]
    rw [hStepN 4 _ _ (by simp) (hCanF _ _ (hCanF _ _ (hCanF _ _ (hCanF _ _ (hCanF _ _ (hCanF _ _ (hCanF _ _ (hCanH _))))))))]
    rw [hStepN 3 _ _ rfl (hCanF _ _ (hCanF _ _ (hCanF _ _ (hCanF _ _ (hCanF _ _ (hCanF _ _ (hCanF _ _ (hCanF _ _ (hCanH _)))))))))]
    rfl
  have hP1 : ∀ (stFin : Array EF3) (p1Mid : EF3), p1Mid.canonical →
      EF3.add
        (EF3.mul
          (EF3.add
            (EF3.sub (EF3.horner alpha ((List.range 8).map fun j => nxt.getD j EF3.zero))
                     (EF3.horner alpha ((List.range 8).map fun j => stFin.getD j EF3.zero)))
            (EF3.mul p1Mid (EF3.pow alpha 8)))
          (EF3.pow alpha 2))
        (EF3.horner alpha [col.getD 30 EF3.zero, col.getD 31 EF3.zero]) =
      ((List.range 8).map (fun j => EF3.sub (nxt.getD j EF3.zero) (stFin.getD j EF3.zero)) ++
       [col.getD 30 EF3.zero, col.getD 31 EF3.zero]).foldl (fun a c => EF3.add (EF3.mul a alpha) c) p1Mid := by
    intro stFin p1Mid hp1
    rw [hPushApp, ef3_add_comm (EF3.sub _ _), hHSub 8]
    rw [hStepN 8 _ _ (by simp) hp1, hStepN 2 _ _ rfl (hCanF _ _ hp1)]
  have hP2 : ∀ (meY0 meY1 meY2 meY3 : Array EF3),
      let hc8  := EF3.horner alpha ((List.range 8).map fun j => col.getD (8 + j) EF3.zero)
      let hc16 := EF3.horner alpha ((List.range 8).map fun j => col.getD (16 + j) EF3.zero)
      let hc24 := EF3.horner alpha ((List.range 8).map fun j => col.getD (24 + j) EF3.zero)
      let hmy0 := EF3.horner alpha ((List.range 8).map fun j => meY0.getD j EF3.zero)
      let hmy1 := EF3.horner alpha ((List.range 8).map fun j => meY1.getD j EF3.zero)
      let hmy2 := EF3.horner alpha ((List.range 8).map fun j => meY2.getD j EF3.zero)
      let h4nx8 := EF3.horner alpha ((List.range 4).map fun j => nxt.getD (8 + j) EF3.zero)
      let hmy3 := EF3.horner alpha ((List.range 4).map fun j => meY3.getD j EF3.zero)
      let p2_0 := EF3.sub hc8 hmy0
      let p2_1 := EF3.add (EF3.mul p2_0 (EF3.pow alpha 8)) (EF3.sub hc16 hmy1)
      let p2_2 := EF3.add (EF3.mul p2_1 (EF3.pow alpha 8)) (EF3.sub hc24 hmy2)
      EF3.add (EF3.mul p2_2 (EF3.pow alpha 4)) (EF3.sub h4nx8 hmy3) =
      ((List.range 8).map (fun j => EF3.sub (col.getD (8 + j) EF3.zero) (meY0.getD j EF3.zero)) ++
       (List.range 8).map (fun j => EF3.sub (col.getD (16 + j) EF3.zero) (meY1.getD j EF3.zero)) ++
       (List.range 8).map (fun j => EF3.sub (col.getD (24 + j) EF3.zero) (meY2.getD j EF3.zero)) ++
       (List.range 4).map (fun j => EF3.sub (nxt.getD (8 + j) EF3.zero) (meY3.getD j EF3.zero))).foldl
        (fun a c => EF3.add (EF3.mul a alpha) c) EF3.zero := by
    intro meY0 meY1 meY2 meY3
    dsimp only
    simp only [hPushApp]
    rw [hHSub 8, hHSub 8, hHSub 8, hHSub 4]
    rw [hStepN 8 _ _ (by simp) (hCanH _)]
    rw [hStepN 8 _ _ (by simp) (hCanF _ _ (hCanH _))]
    rw [hStepN 4 _ _ (by simp) (hCanF _ _ (hCanF _ _ (hCanH _)))]
    rfl
  have hp1MidCan : ∀ (st0 y : Array EF3),
      ((List.range 22).foldl
        (fun (st, acc) rIdx =>
          let acc' := EF3.add (EF3.mul acc alpha) (EF3.sub (col.getD (8 + rIdx) EF3.zero) (st.getD 0 EF3.zero))
          let st' := miSpec (st.set! 0 (y.getD (8 + rIdx) EF3.zero))
          (st', acc'))
        (st0, EF3.zero)).2.canonical := by
    intro st0 y
    have hgen : ∀ (l : List Nat) (st : Array EF3) (acc : EF3), acc.canonical →
        (l.foldl (fun (st, acc) rIdx =>
          (miSpec (st.set! 0 (y.getD (8 + rIdx) EF3.zero)),
           EF3.add (EF3.mul acc alpha) (EF3.sub (col.getD (8 + rIdx) EF3.zero) (st.getD 0 EF3.zero))))
          (st, acc)).2.canonical := by
      intro l; induction l with
      | nil => intro _ _ ha; exact ha
      | cons _ _ ih => intro _ _ _; exact ih _ _ (EF3.add_canonical _ _)
    exact hgen _ _ _ (by unfold EF3.zero EF3.canonical FpCanon P; decide)
  unfold evalAirV2BlockSpec evalAirV2Spec
  dsimp only
  rw [ha32, ha28, ha8, ha4, ha3, ha2]
  rw [hP0, hP1 _ _ (hp1MidCan _ _), hP2]
  rw [EF3.mul_comm _ (EF3.mul (EF3.oneMinus (r.getD 5 EF3.zero)) (EF3.oneMinus (r.getD 6 EF3.zero)))]
  rw [EF3.mul_comm _ (EF3.mul (r.getD 5 EF3.zero) (EF3.oneMinus (r.getD 6 EF3.zero)))]
  rw [EF3.mul_comm _ (EF3.mul (EF3.oneMinus (r.getD 5 EF3.zero)) (r.getD 6 EF3.zero))]

end CashVM.WhirD13V2Spec


/-! ## Part 2: Chunked Bytecode Definition (`v2FnOps_113`), `decode_v2FnBody_113`, and `v2RcPhaseBlob` -/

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

private def rcPhaseEntry24 (c : Nat) : List UInt8 :=
  encodeNatFixed 8 (rcPhaseV2 0 c).toNat ++
  encodeNatFixed 8 (rcPhaseV2 1 c).toNat ++
  encodeNatFixed 8 (rcPhaseV2 2 c).toNat

/-- Exact 768-byte phase round-constant table embedded at bytes `[98..866)` of `v2FnBody_113`. -/
def v2RcPhaseBlob : ByteArray :=
  ByteArray.mk (((List.range 32).map rcPhaseEntry24).flatten).toArray

private theorem rcPhaseV2_canon (p c : Nat) (hp : p < 3) (hc : c < 32) :
    FpCanon (rcPhaseV2 p c) := by
  have h : ∀ (p : Fin 3) (c : Fin 32), 0 ≤ rcPhaseV2 p.val c.val ∧ rcPhaseV2 p.val c.val < P := by decide
  exact h ⟨p, hp⟩ ⟨c, hc⟩

theorem v2RcPhaseBlob_toList_eq :
    v2RcPhaseBlob.data.toList = ((List.range 32).map rcPhaseEntry24).flatten := rfl

private theorem rcPhaseEntry24_len (k : Nat) : (rcPhaseEntry24 k).length = 24 := by
  unfold rcPhaseEntry24; simp only [List.length_append, encodeNatFixed_length]

private theorem rcPhaseRange_len (n : Nat) : (((List.range n).map rcPhaseEntry24).flatten).length = 24 * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, rcPhaseEntry24_len]
    omega

theorem v2RcPhaseBlob_size : v2RcPhaseBlob.data.size = 768 := by
  change (((List.range 32).map rcPhaseEntry24).flatten).toArray.size = 768
  rw [List.size_toArray, rcPhaseRange_len]

theorem v2RcPhaseBlob_entry_eq (c : Nat) (hc : c < 32) :
    (v2RcPhaseBlob.extract (24 * c) (24 * c + 24)).data.toList = rcPhaseEntry24 c := by
  rw [ba_data_extract v2RcPhaseBlob (24 * c) (24 * c + 24) (by omega)]
  simp only [Array.toList_extract, List.extract_eq_take_drop, show 24 * c + 24 - 24 * c = 24 by omega]
  rw [v2RcPhaseBlob_toList_eq]
  have hsplit : List.range 32 = List.range c ++ (c :: (List.range (31 - c)).map (c + 1 + ·)) := by
    have h1 : 32 = c + (1 + (31 - c)) := by omega
    rw [h1, List.range_add]
    have h2 : List.range (1 + (31 - c)) = 0 :: (List.range (31 - c)).map (1 + ·) := by
      rw [Nat.add_comm, List.range_succ_eq_map]; simp only [Nat.add_comm]
    rw [h2, List.map_cons, List.map_map, Nat.add_zero]
    congr 2; apply List.map_congr_left; intro x _; simp only [Function.comp_def]; omega
  rw [hsplit]
  simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons]
  have hpreLen := rcPhaseRange_len c
  rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
  rw [List.take_append_of_le_length (by rw [rcPhaseEntry24_len]; exact Nat.le_refl _)]
  exact List.take_of_length_le (by rw [rcPhaseEntry24_len]; exact Nat.le_refl _)

private theorem decodeNatLE_encodeNatFixed_lt (k n : Nat) (hn : n < 256 ^ k) :
    decodeNatLE (encodeNatFixed k n) = n := by
  induction k generalizing n with
  | zero => simp [encodeNatFixed, decodeNatLE]; omega
  | succ m ih =>
    simp only [encodeNatFixed, decodeNatLE]
    have hdiv : n / 256 < 256 ^ m := by
      have hp : 256 ^ (m + 1) = 256 ^ m * 256 := Nat.pow_succ 256 m
      omega
    rw [ih (n / 256) hdiv]
    have hu : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
      have h := uint8_ofNat_toNat_mod (n % 256)
      rw [h, Nat.mod_mod]
    rw [hu]; omega

theorem v2RcPhaseBlob_decode_lanes (c : Nat) (hc : c < 32) :
    let chunk := v2RcPhaseBlob.extract (24 * c) (24 * c + 24)
    decodeNatLE (chunk.extract 0 8).data.toList = (rcPhaseV2 0 c).toNat ∧
    decodeNatLE (chunk.extract 8 16).data.toList = (rcPhaseV2 1 c).toNat ∧
    decodeNatLE (chunk.extract 16 24).data.toList = (rcPhaseV2 2 c).toNat := by
  dsimp only
  have hchunk := v2RcPhaseBlob_entry_eq c hc
  have h0c := rcPhaseV2_canon 0 c (by decide) hc
  have h1c := rcPhaseV2_canon 1 c (by decide) hc
  have h2c := rcPhaseV2_canon 2 c (by decide) hc
  have hlt0 : (rcPhaseV2 0 c).toNat < 256 ^ 8 := fpCanon_toNat_lt_256_8 _ h0c
  have hlt1 : (rcPhaseV2 1 c).toNat < 256 ^ 8 := fpCanon_toNat_lt_256_8 _ h1c
  have hlt2 : (rcPhaseV2 2 c).toNat < 256 ^ 8 := fpCanon_toNat_lt_256_8 _ h2c
  have hlen : ∀ n, (encodeNatFixed 8 n).length = 8 := fun n => encodeNatFixed_length 8 n
  have hex0 : ((v2RcPhaseBlob.extract (24 * c) (24 * c + 24)).extract 0 8).data.toList =
      encodeNatFixed 8 (rcPhaseV2 0 c).toNat := by
    rw [ba_data_extract _ 0 8 (by decide)]
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, hchunk, rcPhaseEntry24, List.append_assoc]
    rw [List.take_append_of_le_length (by rw [hlen]; exact Nat.le_refl _), List.take_of_length_le (by rw [hlen]; exact Nat.le_refl _)]
  have hex1 : ((v2RcPhaseBlob.extract (24 * c) (24 * c + 24)).extract 8 16).data.toList =
      encodeNatFixed 8 (rcPhaseV2 1 c).toNat := by
    rw [ba_data_extract _ 8 16 (by decide)]
    simp only [Array.toList_extract, List.extract_eq_take_drop, hchunk, rcPhaseEntry24, List.append_assoc]
    rw [List.drop_append_of_le_length (by rw [hlen]; exact Nat.le_refl _),
        List.drop_eq_nil_of_le (by rw [hlen]; exact Nat.le_refl _), List.nil_append]
    rw [List.take_append_of_le_length (by rw [hlen]; decide), List.take_of_length_le (by rw [hlen]; decide)]
  have hex2 : ((v2RcPhaseBlob.extract (24 * c) (24 * c + 24)).extract 16 24).data.toList =
      encodeNatFixed 8 (rcPhaseV2 2 c).toNat := by
    rw [ba_data_extract _ 16 24 (by decide)]
    simp only [Array.toList_extract, List.extract_eq_take_drop, hchunk, rcPhaseEntry24]
    have h16 : (encodeNatFixed 8 (rcPhaseV2 0 c).toNat ++ encodeNatFixed 8 (rcPhaseV2 1 c).toNat).length = 16 := by
      rw [List.length_append, hlen, hlen]
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
    exact List.take_of_length_le (by rw [hlen]; decide)
  rw [hex0, hex1, hex2]
  exact ⟨decodeNatLE_encodeNatFixed_lt 8 _ hlt0, decodeNatLE_encodeNatFixed_lt 8 _ hlt1, decodeNatLE_encodeNatFixed_lt 8 _ hlt2⟩

/-! ### 24 Chunked Opcode Arrays & Pure-Kernel `decode_v2FnBody_113` -/

private def v2FnOps_113_c0 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opSmallInt 7, .opPick, .push (.direct 1) (ByteArray.mk #[0x78]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opDrop
]
private def v2FnBytes_113_c0 : List UInt8 := [0x01, 0x12, 0x8a, 0x52, 0x8a, 0x53, 0x7a, 0x53, 0x7a, 0x53, 0x7a, 0x01, 0x17, 0x8a, 0x57, 0x79, 0x01, 0x78, 0x7f, 0x77, 0x01, 0x33, 0x8a, 0x75]
private def v2FnOps_113_c1 : Array Opcode := #[
  .opSmallInt 1, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opSmallInt 13, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opDrop, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 12, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop
]
private def v2FnBytes_113_c1 : List UInt8 := [0x51, 0x00, 0x00, 0x5d, 0x79, 0x01, 0x18, 0x7f, 0x77, 0x01, 0x60, 0x7f, 0x75, 0x65, 0x01, 0x18, 0x7f, 0x6b, 0x5c, 0x8a, 0x01, 0x18, 0x8a, 0x00, 0x8a, 0x6c, 0x82, 0x91, 0x66, 0x75]
private def v2FnOps_113_c2 : Array Opcode := #[
  .opSmallInt 13, .opSmallInt 3, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opSmallInt 2, .opInvoke, .opToAltStack, .opSmallInt 2, .opInvoke, .opFromAltStack, .opFromAltStack, .opSwap, .opCat, .opCat
]
private def v2FnBytes_113_c2 : List UInt8 := [0x5d, 0x53, 0x8a, 0x01, 0x12, 0x8a, 0x58, 0x79, 0x58, 0x79, 0x58, 0x79, 0x00, 0x8a, 0x52, 0x8a, 0x6b, 0x01, 0x18, 0x8a, 0x00, 0x8a, 0x01, 0x12, 0x8a, 0x01, 0x18, 0x8a, 0x52, 0x8a, 0x6b, 0x52, 0x8a, 0x6c, 0x6c, 0x7c, 0x7e, 0x7e]
private def v2FnOps_113_c3 : Array Opcode := #[
  .push .op0 ByteArray.empty, .opSmallInt 11, .opPick
]
private def v2FnBytes_113_c3 : List UInt8 := [0x00, 0x5b, 0x79]
private def v2FnOps_113_c4 : Array Opcode := #[
  .push .pushData2 v2RcPhaseBlob
]
private def v2FnBytes_113_c4 : List UInt8 := [0x4d, 0x00, 0x03] ++ v2RcPhaseBlob.data.toList
private def v2FnOps_113_c5 : Array Opcode := #[
  .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opSmallInt 7, .opInvoke, .opSmallInt 6, .opPick, .opMul, .opSwap, .opSmallInt 7, .opInvoke, .opSmallInt 7, .opPick, .opMul, .opAdd, .opSwap, .opSmallInt 7, .opInvoke, .opSmallInt 7, .opPick, .opMul, .opAdd, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke, .opAdd, .opSmallInt 6, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6c]), .opInvoke
]
private def v2FnBytes_113_c5 : List UInt8 := [0x65, 0x01, 0x18, 0x7f, 0x6b, 0x58, 0x7f, 0x58, 0x7f, 0x57, 0x8a, 0x56, 0x79, 0x95, 0x7c, 0x57, 0x8a, 0x57, 0x79, 0x95, 0x93, 0x7c, 0x57, 0x8a, 0x57, 0x79, 0x95, 0x93, 0x7c, 0x01, 0x18, 0x7f, 0x01, 0x32, 0x8a, 0x93, 0x56, 0x8a, 0x01, 0x6c, 0x8a]
private def v2FnOps_113_c6 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opSmallInt 8, .opSplit, .opDrop, .opToAltStack, .opSmallInt 8, .opSplit, .opDrop, .opToAltStack, .opSmallInt 8, .opSplit, .opDrop, .opFromAltStack, .opCat, .opFromAltStack, .opCat, .opCat, .opFromAltStack, .opFromAltStack, .opSize, .opNot, .opUntil, .op2Drop
]
private def v2FnBytes_113_c6 : List UInt8 := [0x01, 0x33, 0x80, 0x01, 0x11, 0x7f, 0x01, 0x11, 0x7f, 0x58, 0x7f, 0x75, 0x6b, 0x58, 0x7f, 0x75, 0x6b, 0x58, 0x7f, 0x75, 0x6c, 0x7e, 0x6c, 0x7e, 0x7e, 0x6c, 0x6c, 0x82, 0x91, 0x66, 0x6d]
private def v2FnOps_113_c7 : Array Opcode := #[
  .opSmallInt 11, .opPick, .opSmallInt 14, .opInvoke, .opDrop, .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x5e]), .opInvoke, .opSmallInt 4, .opSmallInt 16, .opPick, .opSmallInt 16, .opPick, .opSmallInt 16, .push (.direct 1) (ByteArray.mk #[0x51]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x5e]), .opInvoke, .opSmallInt 4, .opSmallInt 12, .opPick, .opSmallInt 12, .opPick, .opSmallInt 12, .push (.direct 1) (ByteArray.mk #[0x51]), .opInvoke, .opFromAltStack
]
private def v2FnBytes_113_c7 : List UInt8 := [0x5b, 0x79, 0x5e, 0x8a, 0x75, 0x01, 0x20, 0x8a, 0x01, 0x11, 0x8a, 0x01, 0x6a, 0x8a, 0x01, 0x11, 0x8a, 0x01, 0x5e, 0x8a, 0x54, 0x60, 0x79, 0x60, 0x79, 0x60, 0x01, 0x51, 0x8a, 0x6b, 0x01, 0x11, 0x8a, 0x01, 0x5e, 0x8a, 0x54, 0x5c, 0x79, 0x5c, 0x79, 0x5c, 0x01, 0x51, 0x8a, 0x6c]
private def v2FnOps_113_c8 : Array Opcode := #[
  .opSmallInt 10, .opSmallInt 3, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x37]), .opInvoke, .opSmallInt 16, .opSmallInt 15, .opInvoke, .opSmallInt 2, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x37]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x37]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .opSmallInt 2, .opInvoke, .opToAltStack, .push .op0 ByteArray.empty, .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .opFromAltStack, .opCat, .opFromAltStack, .opSwap, .opCat, .opFromAltStack, .opSwap, .opCat, .opFromAltStack, .opSwap, .opCat, .opFromAltStack, .opSwap, .opCat
]
private def v2FnBytes_113_c8 : List UInt8 := [0x5a, 0x53, 0x8a, 0x01, 0x37, 0x8a, 0x60, 0x5f, 0x8a, 0x52, 0x8a, 0x6b, 0x01, 0x37, 0x8a, 0x01, 0x37, 0x8a, 0x01, 0x1e, 0x8a, 0x01, 0x12, 0x8a, 0x01, 0x1e, 0x8a, 0x52, 0x8a, 0x6b, 0x00, 0x8a, 0x00, 0x8a, 0x52, 0x8a, 0x6c, 0x7e, 0x6c, 0x7c, 0x7e, 0x6c, 0x7c, 0x7e, 0x6c, 0x7c, 0x7e, 0x6c, 0x7c, 0x7e]
private def v2FnOps_113_c9 : Array Opcode := #[
  .opSmallInt 14, .opPick, .push (.direct 2) (ByteArray.mk #[0x40, 0x02]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 4, .opSmallInt 15, .opPick, .opSmallInt 15, .opPick, .opSmallInt 15, .opPick, .opSmallInt 13, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 14, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 13, .opInvoke, .opSmallInt 2, .opInvoke
]
private def v2FnBytes_113_c9 : List UInt8 := [0x5e, 0x79, 0x02, 0x40, 0x02, 0x7f, 0x77, 0x01, 0x60, 0x7f, 0x75, 0x01, 0x2a, 0x8a, 0x54, 0x5f, 0x79, 0x5f, 0x79, 0x5f, 0x79, 0x5d, 0x8a, 0x52, 0x8a, 0x5e, 0x79, 0x01, 0x30, 0x8a, 0x01, 0x14, 0x79, 0x01, 0x14, 0x79, 0x01, 0x14, 0x79, 0x5d, 0x8a, 0x52, 0x8a]
private def v2FnOps_113_c10 : Array Opcode := #[
  .opSmallInt 16, .opPick, .opSmallInt 14, .opInvoke, .opNip, .push (.direct 1) (ByteArray.mk #[0x30]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 13, .opInvoke, .opSmallInt 2, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x30]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opSmallInt 13, .opInvoke, .opSmallInt 2, .opInvoke
]
private def v2FnBytes_113_c10 : List UInt8 := [0x60, 0x79, 0x5e, 0x8a, 0x77, 0x01, 0x30, 0x8a, 0x01, 0x15, 0x79, 0x01, 0x15, 0x79, 0x01, 0x15, 0x79, 0x5d, 0x8a, 0x52, 0x8a, 0x01, 0x11, 0x79, 0x02, 0x80, 0x01, 0x7f, 0x77, 0x01, 0x30, 0x8a, 0x01, 0x16, 0x79, 0x01, 0x16, 0x79, 0x01, 0x16, 0x79, 0x5d, 0x8a, 0x52, 0x8a]
private def v2FnOps_113_c11 : Array Opcode := #[
  .opSmallInt 7, .opPick, .opSmallInt 14, .opInvoke, .opDrop, .opSmallInt 15, .opPick, .opSmallInt 15, .opPick, .opSmallInt 15, .opPick, .push (.direct 1) (ByteArray.mk #[0x44]), .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 8, .opPick, .opSmallInt 14, .opInvoke, .opNip, .opSmallInt 14, .opInvoke, .opDrop, .opSmallInt 16, .opPick, .opSmallInt 16, .opPick, .opSmallInt 16, .opPick, .push (.direct 1) (ByteArray.mk #[0x44]), .opInvoke, .opSmallInt 2, .opInvoke
]
private def v2FnBytes_113_c11 : List UInt8 := [0x57, 0x79, 0x5e, 0x8a, 0x75, 0x5f, 0x79, 0x5f, 0x79, 0x5f, 0x79, 0x01, 0x44, 0x8a, 0x52, 0x8a, 0x58, 0x79, 0x5e, 0x8a, 0x77, 0x5e, 0x8a, 0x75, 0x60, 0x79, 0x60, 0x79, 0x60, 0x79, 0x01, 0x44, 0x8a, 0x52, 0x8a]
private def v2FnOps_113_c12 : Array Opcode := #[
  .opSmallInt 9, .opPick, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opSplit, .opNip, .opSmallInt 14, .opInvoke, .opDrop, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x44]), .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 4, .opSmallInt 3, .opInvoke, .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opSmallInt 10, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .opSmallInt 6, .opSmallInt 3, .opInvoke, .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 10, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke
]
private def v2FnBytes_113_c12 : List UInt8 := [0x59, 0x79, 0x02, 0x80, 0x01, 0x7f, 0x77, 0x5e, 0x8a, 0x75, 0x01, 0x11, 0x79, 0x01, 0x11, 0x79, 0x01, 0x11, 0x79, 0x01, 0x44, 0x8a, 0x52, 0x8a, 0x54, 0x53, 0x8a, 0x55, 0x01, 0x14, 0x8a, 0x5a, 0x01, 0x19, 0x8a, 0x56, 0x53, 0x8a, 0x57, 0x01, 0x14, 0x8a, 0x51, 0x8a, 0x5a, 0x01, 0x19, 0x8a]
private def v2FnOps_113_c13 : Array Opcode := #[
  .opSmallInt 8, .opSmallInt 3, .opInvoke, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opSmallInt 14, .opSmallInt 3, .opInvoke, .opSmallInt 15, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4d]), .opInvoke, .opSmallInt 11, .opInvoke, .opSmallInt 15, .opSmallInt 3, .opInvoke, .opSmallInt 15, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opSmallInt 15, .opInvoke
]
private def v2FnBytes_113_c13 : List UInt8 := [0x58, 0x53, 0x8a, 0x56, 0x01, 0x14, 0x8a, 0x01, 0x4d, 0x8a, 0x01, 0x15, 0x8a, 0x5e, 0x53, 0x8a, 0x5f, 0x01, 0x14, 0x8a, 0x00, 0x8a, 0x01, 0x4d, 0x8a, 0x5b, 0x8a, 0x5f, 0x53, 0x8a, 0x5f, 0x01, 0x14, 0x8a, 0x00, 0x8a, 0x51, 0x8a, 0x01, 0x15, 0x5f, 0x8a]
private def v2FnOps_113_c14 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .opSmallInt 16, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 1, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opSmallInt 8, .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opSmallInt 15, .opInvoke, .opSmallInt 14, .opSmallInt 3, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSmallInt 16, .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke
]
private def v2FnBytes_113_c14 : List UInt8 := [0x01, 0x18, 0x79, 0x02, 0xa0, 0x02, 0x60, 0x8a, 0x01, 0x12, 0x8a, 0x51, 0x00, 0x00, 0x58, 0x8a, 0x00, 0x8a, 0x51, 0x8a, 0x01, 0x15, 0x5f, 0x8a, 0x5e, 0x53, 0x8a, 0x01, 0x11, 0x79, 0x01, 0x18, 0x60, 0x8a, 0x51, 0x8a, 0x01, 0x1b, 0x79, 0x02, 0xa0, 0x02, 0x5b, 0x8a, 0x01, 0x40, 0x8a]
private def v2FnOps_113_c15 : Array Opcode := #[
  .opSmallInt 12, .opSmallInt 3, .opInvoke, .push (.direct 8) (ByteArray.mk #[0x31, 0x30, 0x76, 0x66, 0x6e, 0x2e, 0x63, 0x76]), .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x49]), .opInvoke, .push (.direct 9) (ByteArray.mk #[0x56, 0x12, 0x64, 0x23, 0xf7, 0xa9, 0x2e, 0xb7, 0x00]), .push (.direct 9) (ByteArray.mk #[0x90, 0xba, 0x9e, 0xfe, 0x3f, 0xd0, 0x71, 0xd9, 0x00]), .push (.direct 9) (ByteArray.mk #[0x0f, 0x7b, 0x8a, 0x2a, 0x70, 0x86, 0xbb, 0xca, 0x00]), .push (.direct 8) (ByteArray.mk #[0x24, 0x97, 0x55, 0x08, 0x83, 0x3b, 0x89, 0x32]), .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x49]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 16, .opSplit, .opSwap, .opSmallInt 8, .opSplit, .opSwap, .opSmallInt 7, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x3f]), .opInvoke, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .opSmallInt 8, .opInvoke
]
private def v2FnBytes_113_c15 : List UInt8 := [0x5c, 0x53, 0x8a, 0x08, 0x31, 0x30, 0x76, 0x66, 0x6e, 0x2e, 0x63, 0x76, 0x00, 0x00, 0x01, 0x49, 0x8a, 0x09, 0x56, 0x12, 0x64, 0x23, 0xf7, 0xa9, 0x2e, 0xb7, 0x00, 0x09, 0x90, 0xba, 0x9e, 0xfe, 0x3f, 0xd0, 0x71, 0xd9, 0x00, 0x09, 0x0f, 0x7b, 0x8a, 0x2a, 0x70, 0x86, 0xbb, 0xca, 0x00, 0x08, 0x24, 0x97, 0x55, 0x08, 0x83, 0x3b, 0x89, 0x32, 0x01, 0x3b, 0x8a, 0x01, 0x49, 0x8a, 0x01, 0x19, 0x79, 0x01, 0x18, 0x7f, 0x7c, 0x60, 0x7f, 0x7c, 0x58, 0x7f, 0x7c, 0x57, 0x8a, 0x6b, 0x01, 0x3f, 0x8a, 0x6c, 0x01, 0x3b, 0x8a, 0x58, 0x8a]
private def v2FnOps_113_c16 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSmallInt 11, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 10, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x48]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .opSmallInt 13, .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 4, .opInvoke, .push .op0 ByteArray.empty, .opInvoke
]
private def v2FnBytes_113_c16 : List UInt8 := [0x01, 0x11, 0x79, 0x01, 0x18, 0x5b, 0x8a, 0x51, 0x8a, 0x5a, 0x79, 0x01, 0x18, 0x5b, 0x8a, 0x01, 0x18, 0x79, 0x02, 0xb8, 0x02, 0x7f, 0x77, 0x01, 0x48, 0x7f, 0x75, 0x01, 0x2a, 0x8a, 0x53, 0x01, 0x18, 0x79, 0x01, 0x18, 0x79, 0x01, 0x18, 0x79, 0x5d, 0x8a, 0x51, 0x8a, 0x01, 0x11, 0x79, 0x54, 0x8a, 0x00, 0x8a]
private def v2FnOps_113_c17 : Array Opcode := #[
  .opSmallInt 13, .opPick, .opSmallInt 14, .opInvoke, .opDrop, .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x43]), .opInvoke, .opSmallInt 8, .opToAltStack, .opBegin, .opSmallInt 6, .opInvoke, .opSmallInt 7, .opRoll, .opFromAltStack, .op1Sub, .opDup, .opToAltStack, .opNot, .opUntil, .opFromAltStack, .opDrop, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x21]), .opPick, .opSmallInt 14, .opInvoke, .opNip, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .opSmallInt 14, .opInvoke, .opNip, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .opSplit, .opDrop
]
private def v2FnBytes_113_c17 : List UInt8 := [0x5d, 0x79, 0x5e, 0x8a, 0x75, 0x01, 0x20, 0x8a, 0x01, 0x43, 0x8a, 0x58, 0x6b, 0x65, 0x56, 0x8a, 0x57, 0x7a, 0x6c, 0x8c, 0x76, 0x6b, 0x91, 0x66, 0x6c, 0x75, 0x00, 0x01, 0x21, 0x79, 0x5e, 0x8a, 0x77, 0x02, 0x10, 0x02, 0x7f, 0x75, 0x01, 0x17, 0x79, 0x5e, 0x8a, 0x77, 0x02, 0x10, 0x02, 0x7f, 0x75]
private def v2FnOps_113_c18 : Array Opcode := #[
  .opBegin, .push (.direct 1) (ByteArray.mk #[0x52]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x57]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6d]), .opInvoke, .opFromAltStack, .opFromAltStack, .opSwap, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x52]), .opInvoke, .opSmallInt 12, .opMul, .push (.direct 1) (ByteArray.mk #[0x57]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6e]), .opInvoke, .opFromAltStack, .opFromAltStack, .opSwap, .opFromAltStack, .opSize, .opNot, .opUntil, .op2Drop
]
private def v2FnBytes_113_c18 : List UInt8 := [0x65, 0x01, 0x52, 0x8a, 0x01, 0x57, 0x8a, 0x01, 0x6d, 0x8a, 0x6c, 0x6c, 0x7c, 0x6c, 0x01, 0x52, 0x8a, 0x5c, 0x95, 0x01, 0x57, 0x8a, 0x01, 0x6e, 0x8a, 0x6c, 0x6c, 0x7c, 0x6c, 0x82, 0x91, 0x66, 0x6d]
private def v2FnOps_113_c19 : Array Opcode := #[
  .opSmallInt 4, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 8, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .opSmallInt 13, .opInvoke, .opSmallInt 11, .opSmallInt 3, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2b]), .opInvoke, .opSmallInt 8, .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 1, .opInvoke, .opSmallInt 13, .opSmallInt 15, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opDrop
]
private def v2FnBytes_113_c19 : List UInt8 := [0x54, 0x8a, 0x01, 0x15, 0x01, 0x19, 0x8a, 0x6b, 0x6b, 0x6b, 0x58, 0x01, 0x1d, 0x79, 0x01, 0x1d, 0x79, 0x01, 0x1d, 0x79, 0x5d, 0x8a, 0x5b, 0x53, 0x8a, 0x01, 0x2b, 0x8a, 0x58, 0x8a, 0x6c, 0x6c, 0x6c, 0x51, 0x8a, 0x5d, 0x5f, 0x8a, 0x01, 0x1b, 0x79, 0x02, 0xd0, 0x02, 0x7f, 0x77, 0x01, 0x30, 0x7f, 0x75]
private def v2FnOps_113_c20 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 2, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .opSmallInt 13, .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 4, .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 10, .opPick, .push (.direct 1) (ByteArray.mk #[0x78]), .opSmallInt 11, .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 1, .opInvoke
]
private def v2FnBytes_113_c20 : List UInt8 := [0x01, 0x2a, 0x8a, 0x52, 0x01, 0x1a, 0x79, 0x01, 0x1a, 0x79, 0x01, 0x1a, 0x79, 0x5d, 0x8a, 0x51, 0x8a, 0x01, 0x13, 0x79, 0x54, 0x8a, 0x00, 0x8a, 0x6b, 0x6b, 0x6b, 0x5a, 0x79, 0x01, 0x78, 0x5b, 0x8a, 0x6c, 0x6c, 0x6c, 0x51, 0x8a]
private def v2FnOps_113_c21 : Array Opcode := #[
  .opSmallInt 7, .opSmallInt 3, .opInvoke, .opSmallInt 8, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opSmallInt 13, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .opSmallInt 9, .opSmallInt 3, .opInvoke, .opSmallInt 10, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 13, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .push (.direct 2) (ByteArray.mk #[0x40, 0x02]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x30]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .opSmallInt 13, .opInvoke, .opSmallInt 9, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opSmallInt 1, .opInvoke
]
private def v2FnBytes_113_c21 : List UInt8 := [0x57, 0x53, 0x8a, 0x58, 0x01, 0x14, 0x8a, 0x5d, 0x01, 0x19, 0x8a, 0x59, 0x53, 0x8a, 0x5a, 0x01, 0x14, 0x8a, 0x51, 0x8a, 0x5d, 0x01, 0x19, 0x8a, 0x01, 0x1b, 0x79, 0x02, 0x40, 0x02, 0x7f, 0x77, 0x01, 0x30, 0x8a, 0x01, 0x20, 0x79, 0x01, 0x20, 0x79, 0x01, 0x20, 0x79, 0x5d, 0x8a, 0x59, 0x01, 0x14, 0x8a, 0x51, 0x8a]
private def v2FnOps_113_c22 : Array Opcode := #[
  .opSmallInt 13, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .opSmallInt 14, .opInvoke, .opNip, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 2) (ByteArray.mk #[0x40, 0x02]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x43]), .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 4, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1f])
]
private def v2FnBytes_113_c22 : List UInt8 := [0x5d, 0x79, 0x01, 0x30, 0x5b, 0x8a, 0x01, 0x1a, 0x79, 0x5e, 0x8a, 0x77, 0x01, 0x60, 0x7f, 0x75, 0x01, 0x2a, 0x8a, 0x01, 0x3b, 0x8a, 0x01, 0x13, 0x79, 0x02, 0x40, 0x02, 0x7f, 0x77, 0x01, 0x20, 0x8a, 0x01, 0x43, 0x8a, 0x6b, 0x6b, 0x6b, 0x6b, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x6c, 0x54, 0x01, 0x1f, 0x79, 0x01, 0x1f]
private def v2FnOps_113_c23 : Array Opcode := #[
  .opPick, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .opSmallInt 13, .opInvoke, .opSmallInt 8, .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opSmallInt 4, .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 10, .opPick, .push (.direct 1) (ByteArray.mk #[0x60]), .opSmallInt 11, .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 1, .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x3a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x3a]), .opInvoke, .opDrop, .opFromAltStack, .opFromAltStack, .opFromAltStack
]
private def v2FnBytes_113_c23 : List UInt8 := [0x79, 0x01, 0x1f, 0x79, 0x5d, 0x8a, 0x58, 0x8a, 0x51, 0x8a, 0x01, 0x12, 0x79, 0x54, 0x8a, 0x00, 0x8a, 0x6b, 0x6b, 0x6b, 0x5a, 0x79, 0x01, 0x60, 0x5b, 0x8a, 0x6c, 0x6c, 0x6c, 0x51, 0x8a, 0x6b, 0x6b, 0x6b, 0x01, 0x3a, 0x8a, 0x01, 0x3a, 0x8a, 0x75, 0x6c, 0x6c, 0x6c]

private def v2FnOps_113_g0a : Array Opcode := (v2FnOps_113_c0 ++ v2FnOps_113_c1) ++ v2FnOps_113_c2
private def v2FnOps_113_g0b : Array Opcode := (v2FnOps_113_c3 ++ v2FnOps_113_c4) ++ v2FnOps_113_c5
private def v2FnOps_113_g1a : Array Opcode := (v2FnOps_113_c6 ++ v2FnOps_113_c7) ++ v2FnOps_113_c8
private def v2FnOps_113_g1b : Array Opcode := (v2FnOps_113_c9 ++ v2FnOps_113_c10) ++ v2FnOps_113_c11
private def v2FnOps_113_g2a : Array Opcode := (v2FnOps_113_c12 ++ v2FnOps_113_c13) ++ v2FnOps_113_c14
private def v2FnOps_113_g2b : Array Opcode := (v2FnOps_113_c15 ++ v2FnOps_113_c16) ++ v2FnOps_113_c17
private def v2FnOps_113_g3a : Array Opcode := (v2FnOps_113_c18 ++ v2FnOps_113_c19) ++ v2FnOps_113_c20
private def v2FnOps_113_g3b : Array Opcode := (v2FnOps_113_c21 ++ v2FnOps_113_c22) ++ v2FnOps_113_c23
private def v2FnOps_113_g0 : Array Opcode := v2FnOps_113_g0a ++ v2FnOps_113_g0b
private def v2FnOps_113_g1 : Array Opcode := v2FnOps_113_g1a ++ v2FnOps_113_g1b
private def v2FnOps_113_g2 : Array Opcode := v2FnOps_113_g2a ++ v2FnOps_113_g2b
private def v2FnOps_113_g3 : Array Opcode := v2FnOps_113_g3a ++ v2FnOps_113_g3b

def v2FnOps_113 : Array Opcode := (v2FnOps_113_g0 ++ v2FnOps_113_g1) ++ (v2FnOps_113_g2 ++ v2FnOps_113_g3)

private theorem v2FnOps_113_g0a_size : v2FnOps_113_g0a.size = 80 := by simp only [v2FnOps_113_g0a, Array.size_append]; decide
private theorem v2FnOps_113_g0b_size : v2FnOps_113_g0b.size = 41 := by simp only [v2FnOps_113_g0b, Array.size_append]; decide
private theorem v2FnOps_113_g1a_size : v2FnOps_113_g1a.size = 109 := by simp only [v2FnOps_113_g1a, Array.size_append]; decide
private theorem v2FnOps_113_g1b_size : v2FnOps_113_g1b.size = 102 := by simp only [v2FnOps_113_g1b, Array.size_append]; decide
private theorem v2FnOps_113_g2a_size : v2FnOps_113_g2a.size = 109 := by simp only [v2FnOps_113_g2a, Array.size_append]; decide
private theorem v2FnOps_113_g2b_size : v2FnOps_113_g2b.size = 117 := by simp only [v2FnOps_113_g2b, Array.size_append]; decide
private theorem v2FnOps_113_g3a_size : v2FnOps_113_g3a.size = 99 := by simp only [v2FnOps_113_g3a, Array.size_append]; decide
private theorem v2FnOps_113_g3b_size : v2FnOps_113_g3b.size = 119 := by simp only [v2FnOps_113_g3b, Array.size_append]; decide
private theorem v2FnOps_113_g0_size : v2FnOps_113_g0.size = 121 := by rw [v2FnOps_113_g0, Array.size_append, v2FnOps_113_g0a_size, v2FnOps_113_g0b_size]
private theorem v2FnOps_113_g1_size : v2FnOps_113_g1.size = 211 := by rw [v2FnOps_113_g1, Array.size_append, v2FnOps_113_g1a_size, v2FnOps_113_g1b_size]
private theorem v2FnOps_113_g2_size : v2FnOps_113_g2.size = 226 := by rw [v2FnOps_113_g2, Array.size_append, v2FnOps_113_g2a_size, v2FnOps_113_g2b_size]
private theorem v2FnOps_113_g3_size : v2FnOps_113_g3.size = 218 := by rw [v2FnOps_113_g3, Array.size_append, v2FnOps_113_g3a_size, v2FnOps_113_g3b_size]

theorem v2FnOps_113_size : v2FnOps_113.size = 776 := by
  rw [v2FnOps_113, Array.size_append, Array.size_append, Array.size_append,
      v2FnOps_113_g0_size, v2FnOps_113_g1_size, v2FnOps_113_g2_size, v2FnOps_113_g3_size]

private theorem encodePush_pd2_air (body : ByteArray) (n : Nat) (hsz : body.data.size = n) :
    (encodeOpcode (.push .pushData2 body)).data.toList =
      [0x4d, UInt8.ofNat (n % 256), UInt8.ofNat ((n / 256) % 256)] ++ body.data.toList := by
  simp only [encodeOpcode, ByteArray.size, hsz, ba_data_append, Array.toList_append]

private def v2Fn113_bChunks : List (List UInt8) := [
  v2FnBytes_113_c0, v2FnBytes_113_c1, v2FnBytes_113_c2, v2FnBytes_113_c3, v2FnBytes_113_c4, v2FnBytes_113_c5,
  v2FnBytes_113_c6, v2FnBytes_113_c7, v2FnBytes_113_c8, v2FnBytes_113_c9, v2FnBytes_113_c10, v2FnBytes_113_c11,
  v2FnBytes_113_c12, v2FnBytes_113_c13, v2FnBytes_113_c14, v2FnBytes_113_c15, v2FnBytes_113_c16, v2FnBytes_113_c17,
  v2FnBytes_113_c18, v2FnBytes_113_c19, v2FnBytes_113_c20, v2FnBytes_113_c21, v2FnBytes_113_c22, v2FnBytes_113_c23
]

private def v2Fn113_oChunks : List (Array Opcode) := [
  v2FnOps_113_c0, v2FnOps_113_c1, v2FnOps_113_c2, v2FnOps_113_c3, v2FnOps_113_c4, v2FnOps_113_c5,
  v2FnOps_113_c6, v2FnOps_113_c7, v2FnOps_113_c8, v2FnOps_113_c9, v2FnOps_113_c10, v2FnOps_113_c11,
  v2FnOps_113_c12, v2FnOps_113_c13, v2FnOps_113_c14, v2FnOps_113_c15, v2FnOps_113_c16, v2FnOps_113_c17,
  v2FnOps_113_c18, v2FnOps_113_c19, v2FnOps_113_c20, v2FnOps_113_c21, v2FnOps_113_c22, v2FnOps_113_c23
]

private def eq8 : List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | a0::a1::a2::a3::a4::a5::a6::a7::as, b0::b1::b2::b3::b4::b5::b6::b7::bs =>
    if a0==b0 && a1==b1 && a2==b2 && a3==b3 && a4==b4 && a5==b5 && a6==b6 && a7==b7 then some (as, bs) else none
  | _, _ => none

private theorem eq8_sound {xs ys xs' ys' : List UInt8} (h : eq8 xs ys = some (xs', ys')) (ht : xs' = ys') :
    xs = ys := by
  unfold eq8 at h
  split at h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
      injection h with hp; injection hp with hx hy
      rw [eq_of_beq h0, eq_of_beq h1, eq_of_beq h2, eq_of_beq h3,
          eq_of_beq h4, eq_of_beq h5, eq_of_beq h6, eq_of_beq h7, hx, hy, ht]
    · cases h
  · cases h

private def beqU8Fast (fuel : Nat) (xs ys : List UInt8) : Bool :=
  match fuel with
  | 0 => false
  | k + 1 =>
    match eq8 xs ys with
    | some (xs', ys') => beqU8Fast k xs' ys'
    | none =>
      match xs, ys with
      | [], [] => true
      | a :: as, b :: bs => if a == b then beqU8Fast k as bs else false
      | _, _ => false

private theorem beqU8Fast_succ (k : Nat) (xs ys : List UInt8) :
    beqU8Fast (k + 1) xs ys =
      match eq8 xs ys with
      | some (xs', ys') => beqU8Fast k xs' ys'
      | none =>
        match xs, ys with
        | [], [] => true
        | a :: as, b :: bs => if a == b then beqU8Fast k as bs else false
        | _, _ => false := rfl

private theorem beqU8Fast_eq : ∀ fuel xs ys, beqU8Fast fuel xs ys = true → xs = ys
  | 0, _, _, h => Bool.noConfusion h
  | k + 1, xs, ys, h => by
    rw [beqU8Fast_succ] at h
    cases he : eq8 xs ys with
    | some p =>
      rw [he] at h; exact eq8_sound he (beqU8Fast_eq k p.1 p.2 h)
    | none =>
      rw [he] at h
      cases xs with
      | nil => cases ys with | nil => rfl | cons _ _ => exact Bool.noConfusion h
      | cons a as => cases ys with
        | nil => exact Bool.noConfusion h
        | cons b bs =>
          dsimp only at h
          split at h
          · rename_i hab; rw [eq_of_beq hab, beqU8Fast_eq k as bs h]
          · exact Bool.noConfusion h

private theorem v2FnBody_113_eq_bChunks : v2FnBody_113.data.toList = v2Fn113_bChunks.flatten :=
  beqU8Fast_eq 240 _ _ (by decide)

theorem decode_v2FnBody_113 : decodeBytecode v2FnBody_113 = some v2FnOps_113 := by
  apply decode_of_chunks_eq v2FnBody_113 v2FnOps_113 v2Fn113_bChunks v2Fn113_oChunks
  · exact v2FnBody_113_eq_bChunks
  · simp only [v2FnOps_113, v2FnOps_113_g0, v2FnOps_113_g1, v2FnOps_113_g2, v2FnOps_113_g3,
               v2FnOps_113_g0a, v2FnOps_113_g0b, v2FnOps_113_g1a, v2FnOps_113_g1b,
               v2FnOps_113_g2a, v2FnOps_113_g2b, v2FnOps_113_g3a, v2FnOps_113_g3b,
               v2Fn113_oChunks, Array.toList_append, List.map_cons, List.map_nil,
               List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 _ => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
              i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
              i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by
      simp only [v2Fn113_bChunks, List.length_cons, List.length_nil] at h1; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : v2FnBytes_113_c0 = ((v2FnOps_113_c0.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c1 = ((v2FnOps_113_c1.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c2 = ((v2FnOps_113_c2.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c3 = ((v2FnOps_113_c3.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · change v2FnBytes_113_c4 = ((v2FnOps_113_c4.toList).map (fun o => (encodeOpcode o).data.toList)).flatten
      simp only [v2FnBytes_113_c4, v2FnOps_113_c4, List.toList_toArray, List.map_cons, List.map_nil,
                 List.flatten_cons, List.flatten_nil, List.append_nil,
                 encodePush_pd2_air v2RcPhaseBlob 768 v2RcPhaseBlob_size]
      rfl
    · exact (by decide : v2FnBytes_113_c5 = ((v2FnOps_113_c5.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c6 = ((v2FnOps_113_c6.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c7 = ((v2FnOps_113_c7.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c8 = ((v2FnOps_113_c8.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c9 = ((v2FnOps_113_c9.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c10 = ((v2FnOps_113_c10.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c11 = ((v2FnOps_113_c11.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c12 = ((v2FnOps_113_c12.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c13 = ((v2FnOps_113_c13.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c14 = ((v2FnOps_113_c14.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c15 = ((v2FnOps_113_c15.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c16 = ((v2FnOps_113_c16.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c17 = ((v2FnOps_113_c17.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c18 = ((v2FnOps_113_c18.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c19 = ((v2FnOps_113_c19.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c20 = ((v2FnOps_113_c20.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c21 = ((v2FnOps_113_c21.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c22 = ((v2FnOps_113_c22.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2FnBytes_113_c23 = ((v2FnOps_113_c23.toList).map (fun o => (encodeOpcode o).data.toList)).flatten)
  · intro o ho
    simp only [v2Fn113_oChunks, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · rw [Array.all_eq_true]
      intro j hj
      have hj0 : j = 0 := by simp only [v2FnOps_113_c4, List.size_toArray, List.length_cons, List.length_nil] at hj; omega
      subst hj0
      change validOpEncoding (.push .pushData2 v2RcPhaseBlob) = true
      unfold validOpEncoding
      rw [v2RcPhaseBlob_size]; decide
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
    · exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)

theorem v2FnLookup_113 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x71]) = some v2FnBody_113 := rfl

/-! ### O(1) Chunk Indexing Helpers (Zero Unfolding of `v2FnOps_113`) -/

private theorem getL {a b : Array Opcode} {i : Nat} (hi : i < a.size) :
    (a ++ b)[i]'(by rw [Array.size_append]; omega) = a[i]'hi := Array.getElem_append_left hi

private theorem getR {a b : Array Opcode} {i : Nat} (hi : i < b.size) :
    (a ++ b)[a.size + i]'(by rw [Array.size_append]; omega) = b[i]'hi := by
  rw [Array.getElem_append_right (by omega)]; simp only [Nat.add_sub_cancel_left]

private theorem get_tri0 {a b c : Array Opcode} {i : Nat} (hi : i < a.size) :
    ((a ++ b) ++ c)[i]'(by simp only [Array.size_append]; omega) = a[i]'hi := by
  rw [getL (by rw [Array.size_append]; omega), getL hi]

private theorem get_tri1 {a b c : Array Opcode} {i : Nat} (hi : i < b.size) :
    ((a ++ b) ++ c)[a.size + i]'(by simp only [Array.size_append]; omega) = b[i]'hi := by
  rw [getL (by rw [Array.size_append]; omega), getR hi]

private theorem get_tri2 {a b c : Array Opcode} {i : Nat} (hi : i < c.size) :
    ((a ++ b) ++ c)[a.size + b.size + i]'(by simp only [Array.size_append]; omega) = c[i]'hi := by
  have heq : (a ++ b).size + i = a.size + b.size + i := by rw [Array.size_append]
  have h := getR (a := a ++ b) (b := c) hi
  simpa only [heq] using h

private theorem op113_g0 {i : Nat} (hi : i < 121) :
    v2FnOps_113[i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_g0[i]'(by rw [v2FnOps_113_g0_size]; omega) := by
  simp only [v2FnOps_113]
  rw [getL (by rw [Array.size_append, v2FnOps_113_g0_size, v2FnOps_113_g1_size]; omega)]
  exact getL (by rw [v2FnOps_113_g0_size]; omega)

private theorem op113_g1 {i : Nat} (hi : i < 211) :
    v2FnOps_113[121 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_g1[i]'(by rw [v2FnOps_113_g1_size]; omega) := by
  simp only [v2FnOps_113]
  rw [getL (by rw [Array.size_append, v2FnOps_113_g0_size, v2FnOps_113_g1_size]; omega)]
  have h := getR (a := v2FnOps_113_g0) (b := v2FnOps_113_g1) (by rw [v2FnOps_113_g1_size]; omega : i < v2FnOps_113_g1.size)
  simpa only [v2FnOps_113_g0_size] using h

private theorem op113_g2 {i : Nat} (hi : i < 226) :
    v2FnOps_113[332 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_g2[i]'(by rw [v2FnOps_113_g2_size]; omega) := by
  simp only [v2FnOps_113]
  have hsz : (v2FnOps_113_g0 ++ v2FnOps_113_g1).size = 332 := by
    rw [Array.size_append, v2FnOps_113_g0_size, v2FnOps_113_g1_size]
  have h := getR (a := v2FnOps_113_g0 ++ v2FnOps_113_g1) (b := v2FnOps_113_g2 ++ v2FnOps_113_g3)
    (by rw [Array.size_append, v2FnOps_113_g2_size, v2FnOps_113_g3_size]; omega : i < (v2FnOps_113_g2 ++ v2FnOps_113_g3).size)
  have h2 := getL (a := v2FnOps_113_g2) (b := v2FnOps_113_g3) (by rw [v2FnOps_113_g2_size]; omega : i < v2FnOps_113_g2.size)
  simpa only [hsz, h2] using h

private theorem op113_g3 {i : Nat} (hi : i < 218) :
    v2FnOps_113[558 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_g3[i]'(by rw [v2FnOps_113_g3_size]; omega) := by
  simp only [v2FnOps_113]
  have hsz : (v2FnOps_113_g0 ++ v2FnOps_113_g1).size = 332 := by
    rw [Array.size_append, v2FnOps_113_g0_size, v2FnOps_113_g1_size]
  have h := getR (a := v2FnOps_113_g0 ++ v2FnOps_113_g1) (b := v2FnOps_113_g2 ++ v2FnOps_113_g3)
    (i := 226 + i) (by rw [Array.size_append, v2FnOps_113_g2_size, v2FnOps_113_g3_size]; omega)
  have h2 := getR (a := v2FnOps_113_g2) (b := v2FnOps_113_g3) (by rw [v2FnOps_113_g3_size]; omega : i < v2FnOps_113_g3.size)
  simp only [v2FnOps_113_g2_size] at h2
  have h332 : 332 + (226 + i) = 558 + i := by omega
  simpa only [hsz, h2, h332] using h

private theorem arr_idx_eq {α : Type} (a : Array α) {i j : Nat} (hij : i = j) (hi : i < a.size) (hj : j < a.size) :
    a[i]'hi = a[j]'hj := by subst hij; rfl

private theorem op113_c0 (i : Nat) (hi : i < 20) : v2FnOps_113[i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c0[i]'hi := by
  rw [op113_g0 (by omega)]; simp only [v2FnOps_113_g0]
  rw [getL (by rw [v2FnOps_113_g0a_size]; omega)]; simp only [v2FnOps_113_g0a]; exact get_tri0 hi
private theorem op113_c1 (i : Nat) (hi : i < 26) : v2FnOps_113[20 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c1[i]'hi := by
  rw [op113_g0 (by omega)]; simp only [v2FnOps_113_g0]
  rw [getL (by rw [v2FnOps_113_g0a_size]; omega)]; simp only [v2FnOps_113_g0a]; exact get_tri1 hi
private theorem op113_c2 (i : Nat) (hi : i < 34) : v2FnOps_113[46 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c2[i]'hi := by
  rw [op113_g0 (by omega)]; simp only [v2FnOps_113_g0]
  rw [getL (by rw [v2FnOps_113_g0a_size]; omega)]; simp only [v2FnOps_113_g0a]; exact get_tri2 hi
private theorem op113_c3 (i : Nat) (hi : i < 3) : v2FnOps_113[80 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c3[i]'hi := by
  rw [op113_g0 (by omega)]; simp only [v2FnOps_113_g0]
  have h := getR (a := v2FnOps_113_g0a) (b := v2FnOps_113_g0b) (by rw [v2FnOps_113_g0b_size]; omega : i < v2FnOps_113_g0b.size)
  simp only [v2FnOps_113_g0a_size] at h; rw [h]; exact get_tri0 hi
private theorem op113_c4 (i : Nat) (hi : i < 1) : v2FnOps_113[83 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c4[i]'hi := by
  rw [op113_g0 (by omega)]; simp only [v2FnOps_113_g0]
  rw [arr_idx_eq _ (show 83 + i = 80 + (3 + i) by omega) _ (by rw [Array.size_append, v2FnOps_113_g0a_size, v2FnOps_113_g0b_size]; omega)]
  have h := getR (a := v2FnOps_113_g0a) (b := v2FnOps_113_g0b) (i := 3 + i) (by rw [v2FnOps_113_g0b_size]; omega)
  simp only [v2FnOps_113_g0a_size] at h; rw [h]; exact get_tri1 hi
private theorem op113_c5 (i : Nat) (hi : i < 37) : v2FnOps_113[84 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c5[i]'hi := by
  rw [op113_g0 (by omega)]; simp only [v2FnOps_113_g0]
  rw [arr_idx_eq _ (show 84 + i = 80 + (4 + i) by omega) _ (by rw [Array.size_append, v2FnOps_113_g0a_size, v2FnOps_113_g0b_size]; omega)]
  have h := getR (a := v2FnOps_113_g0a) (b := v2FnOps_113_g0b) (i := 4 + i) (by rw [v2FnOps_113_g0b_size]; omega)
  simp only [v2FnOps_113_g0a_size] at h; rw [h]; exact get_tri2 hi
private theorem op113_c6 (i : Nat) (hi : i < 28) : v2FnOps_113[121 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c6[i]'hi := by
  rw [op113_g1 (by omega)]; simp only [v2FnOps_113_g1]
  rw [getL (by rw [v2FnOps_113_g1a_size]; omega)]; simp only [v2FnOps_113_g1a]; exact get_tri0 hi
private theorem op113_c7 (i : Nat) (hi : i < 37) : v2FnOps_113[149 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c7[i]'hi := by
  rw [arr_idx_eq v2FnOps_113 (show 149 + i = 121 + (28 + i) by omega) _ (by rw [v2FnOps_113_size]; omega), op113_g1 (by omega)]
  simp only [v2FnOps_113_g1]; rw [getL (by rw [v2FnOps_113_g1a_size]; omega)]; simp only [v2FnOps_113_g1a]; exact get_tri1 hi
private theorem op113_c8 (i : Nat) (hi : i < 44) : v2FnOps_113[186 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c8[i]'hi := by
  rw [arr_idx_eq v2FnOps_113 (show 186 + i = 121 + (65 + i) by omega) _ (by rw [v2FnOps_113_size]; omega), op113_g1 (by omega)]
  simp only [v2FnOps_113_g1]; rw [getL (by rw [v2FnOps_113_g1a_size]; omega)]; simp only [v2FnOps_113_g1a]; exact get_tri2 hi
private theorem op113_c9 (i : Nat) (hi : i < 35) : v2FnOps_113[230 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c9[i]'hi := by
  rw [arr_idx_eq v2FnOps_113 (show 230 + i = 121 + (109 + i) by omega) _ (by rw [v2FnOps_113_size]; omega), op113_g1 (by omega)]
  simp only [v2FnOps_113_g1]
  have h := getR (a := v2FnOps_113_g1a) (b := v2FnOps_113_g1b) (by rw [v2FnOps_113_g1b_size]; omega : i < v2FnOps_113_g1b.size)
  simp only [v2FnOps_113_g1a_size] at h; rw [h]; exact get_tri0 hi
private theorem op113_c10 (i : Nat) (hi : i < 34) : v2FnOps_113[265 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c10[i]'hi := by
  rw [arr_idx_eq v2FnOps_113 (show 265 + i = 121 + (109 + (35 + i)) by omega) _ (by rw [v2FnOps_113_size]; omega), op113_g1 (by omega)]
  simp only [v2FnOps_113_g1]
  have h := getR (a := v2FnOps_113_g1a) (b := v2FnOps_113_g1b) (i := 35 + i) (by rw [v2FnOps_113_g1b_size]; omega)
  simp only [v2FnOps_113_g1a_size] at h; rw [h]; exact get_tri1 hi
private theorem op113_c11 (i : Nat) (hi : i < 33) : v2FnOps_113[299 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c11[i]'hi := by
  rw [arr_idx_eq v2FnOps_113 (show 299 + i = 121 + (109 + (69 + i)) by omega) _ (by rw [v2FnOps_113_size]; omega), op113_g1 (by omega)]
  simp only [v2FnOps_113_g1]
  have h := getR (a := v2FnOps_113_g1a) (b := v2FnOps_113_g1b) (i := 69 + i) (by rw [v2FnOps_113_g1b_size]; omega)
  simp only [v2FnOps_113_g1a_size] at h; rw [h]; exact get_tri2 hi
private theorem op113_c12 (i : Nat) (hi : i < 38) : v2FnOps_113[332 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c12[i]'hi := by
  rw [op113_g2 (by omega)]; simp only [v2FnOps_113_g2]
  rw [getL (by rw [v2FnOps_113_g2a_size]; omega)]; simp only [v2FnOps_113_g2a]; exact get_tri0 hi
private theorem op113_c13 (i : Nat) (hi : i < 35) : v2FnOps_113[370 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c13[i]'hi := by
  rw [arr_idx_eq v2FnOps_113 (show 370 + i = 332 + (38 + i) by omega) _ (by rw [v2FnOps_113_size]; omega), op113_g2 (by omega)]
  simp only [v2FnOps_113_g2]; rw [getL (by rw [v2FnOps_113_g2a_size]; omega)]; simp only [v2FnOps_113_g2a]; exact get_tri1 hi
private theorem op113_c14 (i : Nat) (hi : i < 36) : v2FnOps_113[405 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c14[i]'hi := by
  rw [arr_idx_eq v2FnOps_113 (show 405 + i = 332 + (73 + i) by omega) _ (by rw [v2FnOps_113_size]; omega), op113_g2 (by omega)]
  simp only [v2FnOps_113_g2]; rw [getL (by rw [v2FnOps_113_g2a_size]; omega)]; simp only [v2FnOps_113_g2a]; exact get_tri2 hi
private theorem op113_c15 (i : Nat) (hi : i < 37) : v2FnOps_113[441 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c15[i]'hi := by
  rw [arr_idx_eq v2FnOps_113 (show 441 + i = 332 + (109 + i) by omega) _ (by rw [v2FnOps_113_size]; omega), op113_g2 (by omega)]
  simp only [v2FnOps_113_g2]
  have h := getR (a := v2FnOps_113_g2a) (b := v2FnOps_113_g2b) (by rw [v2FnOps_113_g2b_size]; omega : i < v2FnOps_113_g2b.size)
  simp only [v2FnOps_113_g2a_size] at h; rw [h]; exact get_tri0 hi
private theorem op113_c16 (i : Nat) (hi : i < 39) : v2FnOps_113[478 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c16[i]'hi := by
  rw [arr_idx_eq v2FnOps_113 (show 478 + i = 332 + (109 + (37 + i)) by omega) _ (by rw [v2FnOps_113_size]; omega), op113_g2 (by omega)]
  simp only [v2FnOps_113_g2]
  have h := getR (a := v2FnOps_113_g2a) (b := v2FnOps_113_g2b) (i := 37 + i) (by rw [v2FnOps_113_g2b_size]; omega)
  simp only [v2FnOps_113_g2a_size] at h; rw [h]; exact get_tri1 hi
private theorem op113_c17 (i : Nat) (hi : i < 41) : v2FnOps_113[517 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c17[i]'hi := by
  rw [arr_idx_eq v2FnOps_113 (show 517 + i = 332 + (109 + (76 + i)) by omega) _ (by rw [v2FnOps_113_size]; omega), op113_g2 (by omega)]
  simp only [v2FnOps_113_g2]
  have h := getR (a := v2FnOps_113_g2a) (b := v2FnOps_113_g2b) (i := 76 + i) (by rw [v2FnOps_113_g2b_size]; omega)
  simp only [v2FnOps_113_g2a_size] at h; rw [h]; exact get_tri2 hi
private theorem op113_c18 (i : Nat) (hi : i < 27) : v2FnOps_113[558 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c18[i]'hi := by
  rw [op113_g3 (by omega)]; simp only [v2FnOps_113_g3]
  rw [getL (by rw [v2FnOps_113_g3a_size]; omega)]; simp only [v2FnOps_113_g3a]; exact get_tri0 hi
private theorem op113_c19 (i : Nat) (hi : i < 40) : v2FnOps_113[585 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c19[i]'hi := by
  rw [arr_idx_eq v2FnOps_113 (show 585 + i = 558 + (27 + i) by omega) _ (by rw [v2FnOps_113_size]; omega), op113_g3 (by omega)]
  simp only [v2FnOps_113_g3]; rw [getL (by rw [v2FnOps_113_g3a_size]; omega)]; simp only [v2FnOps_113_g3a]; exact get_tri1 hi
private theorem op113_c20 (i : Nat) (hi : i < 32) : v2FnOps_113[625 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c20[i]'hi := by
  rw [arr_idx_eq v2FnOps_113 (show 625 + i = 558 + (67 + i) by omega) _ (by rw [v2FnOps_113_size]; omega), op113_g3 (by omega)]
  simp only [v2FnOps_113_g3]; rw [getL (by rw [v2FnOps_113_g3a_size]; omega)]; simp only [v2FnOps_113_g3a]; exact get_tri2 hi
private theorem op113_c21 (i : Nat) (hi : i < 40) : v2FnOps_113[657 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c21[i]'hi := by
  rw [arr_idx_eq v2FnOps_113 (show 657 + i = 558 + (99 + i) by omega) _ (by rw [v2FnOps_113_size]; omega), op113_g3 (by omega)]
  simp only [v2FnOps_113_g3]
  have h := getR (a := v2FnOps_113_g3a) (b := v2FnOps_113_g3b) (by rw [v2FnOps_113_g3b_size]; omega : i < v2FnOps_113_g3b.size)
  simp only [v2FnOps_113_g3a_size] at h; rw [h]; exact get_tri0 hi
private theorem op113_c22 (i : Nat) (hi : i < 40) : v2FnOps_113[697 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c22[i]'hi := by
  rw [arr_idx_eq v2FnOps_113 (show 697 + i = 558 + (99 + (40 + i)) by omega) _ (by rw [v2FnOps_113_size]; omega), op113_g3 (by omega)]
  simp only [v2FnOps_113_g3]
  have h := getR (a := v2FnOps_113_g3a) (b := v2FnOps_113_g3b) (i := 40 + i) (by rw [v2FnOps_113_g3b_size]; omega)
  simp only [v2FnOps_113_g3a_size] at h; rw [h]; exact get_tri1 hi
private theorem op113_c23 (i : Nat) (hi : i < 39) : v2FnOps_113[737 + i]'(by rw [v2FnOps_113_size]; omega) = v2FnOps_113_c23[i]'hi := by
  rw [arr_idx_eq v2FnOps_113 (show 737 + i = 558 + (99 + (80 + i)) by omega) _ (by rw [v2FnOps_113_size]; omega), op113_g3 (by omega)]
  simp only [v2FnOps_113_g3]
  have h := getR (a := v2FnOps_113_g3a) (b := v2FnOps_113_g3b) (i := 80 + i) (by rw [v2FnOps_113_g3b_size]; omega)
  simp only [v2FnOps_113_g3a_size] at h; rw [h]; exact get_tri2 hi

/-! ## Part 3: Packed-Kronecker Algebraic Bridges (`hornerPack17`, `mePacked`, `meInvSpec`, `miSpec`, `expandEqSpec`) -/

private theorem packedBound_isPack17 {M : Nat} {v : Int} (hM : M ≤ 128 * 256 ^ 16) (h : PackedBound M v) :
    IsPack17 v := by
  rcases h with ⟨x0, x1, x2, h0, h1, h2, hv⟩
  exact ⟨x0, x1, x2, by omega, by omega, by omega, hv⟩

private theorem packedBound_laneBound {M : Nat} {v : Int} (hM : M ≤ 128 * 256 ^ 16) (h : PackedBound M v) :
    PackedLaneBound (Int.ofNat (256 ^ 80)) v := by
  have hnn := packedBound_nonneg h
  have hlt := packedBound_lt_256_51 hM h
  have h51 : Int.ofNat (256 ^ 51) < Int.ofNat (256 ^ 80) := by decide
  exact ⟨hnn, by omega⟩

private theorem packedBound_lt_65 {M : Nat} {v : Int} (hM : M ≤ 128 * 256 ^ 16) (h : PackedBound M v) :
    0 ≤ v ∧ v < Int.ofNat (256 ^ 65) := by
  have hnn := packedBound_nonneg h
  have hlt := packedBound_lt_256_51 hM h
  have h51 : Int.ofNat (256 ^ 51) < Int.ofNat (256 ^ 65) := by decide
  exact ⟨hnn, by omega⟩

private theorem packedBound_signed_75 {M : Nat} {v : Int} (hM : M ≤ 128 * 256 ^ 16) (h : PackedBound M v) :
    -Int.ofNat (256 ^ 75) < v ∧ v < Int.ofNat (256 ^ 75) := by
  have hnn := packedBound_nonneg h
  have hlt := packedBound_lt_256_51 hM h
  have h51 : Int.ofNat (256 ^ 51) < Int.ofNat (256 ^ 75) := by decide
  exact ⟨by omega, by omega⟩

private theorem packedBound_signed_80 {M : Nat} {v : Int} (hM : M ≤ 128 * 256 ^ 16) (h : PackedBound M v) :
    -Int.ofNat (256 ^ 80) < v ∧ v < Int.ofNat (256 ^ 80) := by
  have hnn := packedBound_nonneg h
  have hlt := packedBound_lt_256_51 hM h
  have h51 : Int.ofNat (256 ^ 51) < Int.ofNat (256 ^ 80) := by decide
  exact ⟨by omega, by omega⟩

private theorem unpack17EF3_eq_unpack17_of_packed {x0 x1 x2 : Nat}
    (h0 : x0 < 128 * 256 ^ 16) (h1 : x1 < 128 * 256 ^ 16) (h2 : x2 < 128 * 256 ^ 16) :
    unpack17EF3 (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) =
      unpack17 (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) := by
  have hlt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  rw [unpack17EF3_of_slots x0 x1 x2 h0 h1 h2, unpack17_of_packed (by omega) (by omega) (by omega)]

private theorem unpack17EF3_pack17 (a : EF3) (ha : a.canonical) :
    unpack17EF3 (pack17 a) = a := by
  have hb := pack17_packedBound a ha
  rcases hb with ⟨x0, x1, x2, h0, h1, h2, hv⟩
  have hp : PNat ≤ 128 * 256 ^ 16 := by decide
  rw [hv, unpack17EF3_eq_unpack17_of_packed (by omega) (by omega) (by omega), ← hv]
  exact unpack17_pack17 a ha

private theorem unpack17EF3_canonical (v : Int) : (unpack17EF3 v).canonical := by
  unfold unpack17EF3 EF3.canonical FpCanon
  exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem packedBound_add {M1 M2 : Nat} {u v : Int}
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) :
    PackedBound (M1 + M2) (u + v) := by
  rcases hu with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  rcases hv with ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  refine ⟨a0 + b0, a1 + b1, a2 + b2, by omega, by omega, by omega, ?_⟩
  change Int.ofNat ((a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) + (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) =
         Int.ofNat ((a0 + b0) + 256 ^ 17 * ((a1 + b1) + 256 ^ 17 * (a2 + b2)))
  congr 1; simp only [Nat.mul_add]; omega

private theorem packedBound_add_unpack {M1 M2 : Nat} {u v : Int}
    (hM : M1 + M2 ≤ 128 * 256 ^ 16) (hu : PackedBound M1 u) (hv : PackedBound M2 v) :
    unpack17EF3 (u + v) = EF3.add (unpack17EF3 u) (unpack17EF3 v) := by
  rcases hu with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  rcases hv with ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  have hsum : Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) +
              Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) =
              Int.ofNat ((a0 + b0) + 256 ^ 17 * ((a1 + b1) + 256 ^ 17 * (a2 + b2))) := by
    change Int.ofNat ((a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) + (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) = _
    congr 1; simp only [Nat.mul_add]; omega
  rw [hsum, unpack17EF3_of_slots (a0 + b0) (a1 + b1) (a2 + b2) (by omega) (by omega) (by omega),
      unpack17EF3_of_slots a0 a1 a2 (by omega) (by omega) (by omega),
      unpack17EF3_of_slots b0 b1 b2 (by omega) (by omega) (by omega)]
  unfold EF3.add fAdd
  congr 1 <;> (simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.add_emod, Int.emod_emod])

private theorem packedBound_mul_nat {M C : Nat} {v : Int} {c : Nat}
    (hC : 1 ≤ C) (hc : c ≤ C) (hv : PackedBound M v) :
    PackedBound (C * M) (v * Int.ofNat c) := by
  rcases hv with ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  have hmul_lt : ∀ x, x < M → x * c < C * M := fun x hx => by
    have h1 : x * c ≤ x * C := Nat.mul_le_mul_left x hc
    have h2 : x * C < M * C := Nat.mul_lt_mul_of_pos_right hx (by omega)
    rw [Nat.mul_comm M C] at h2; omega
  refine ⟨x0 * c, x1 * c, x2 * c, hmul_lt x0 h0, hmul_lt x1 h1, hmul_lt x2 h2, ?_⟩
  change Int.ofNat ((x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) * c) =
         Int.ofNat (x0 * c + 256 ^ 17 * (x1 * c + 256 ^ 17 * (x2 * c)))
  congr 1; simp only [Nat.add_mul, Nat.mul_assoc]

private theorem packedBound_mul_nat_unpack {M : Nat} {v : Int} {c : Nat}
    (hM : M ≤ 128 * 256 ^ 16) (hcM : c * M ≤ 128 * 256 ^ 16) (hv : PackedBound M v) :
    unpack17EF3 (v * Int.ofNat c) = EF3.scale (unpack17EF3 v) (Int.ofNat c) := by
  rcases hv with ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  have hlt : ∀ x, x < M → x * c < 128 * 256 ^ 16 := fun x hx => by
    by_cases hc0 : c = 0
    · subst hc0; simp
    · have h1 : x * c < M * c := Nat.mul_lt_mul_of_pos_right hx (by omega)
      rw [Nat.mul_comm M c] at h1; omega
  have heq : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) * Int.ofNat c =
             Int.ofNat (x0 * c + 256 ^ 17 * (x1 * c + 256 ^ 17 * (x2 * c))) := by
    change Int.ofNat ((x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) * c) = _
    congr 1; simp only [Nat.add_mul, Nat.mul_assoc]
  rw [heq, unpack17EF3_of_slots (x0 * c) (x1 * c) (x2 * c) (hlt x0 h0) (hlt x1 h1) (hlt x2 h2),
      unpack17EF3_of_slots x0 x1 x2 (by omega) (by omega) (by omega)]
  unfold EF3.scale fMul
  congr 1 <;> (simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_emod, Int.emod_emod])

private theorem pPacked_eq_nat :
    P_PACKED = Int.ofNat (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) := by decide

private theorem packedBound_sub_bias_P {M1 M2 : Nat} {u v : Int} (k : Nat)
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) (hk : M2 ≤ k * PNat) :
    PackedBound (M1 + k * PNat) (u - v + P_PACKED * Int.ofNat k) := by
  rcases hu with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  rcases hv with ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  refine ⟨a0 + k * PNat - b0, a1 + k * PNat - b1, a2 + k * PNat - b2, by omega, by omega, by omega, ?_⟩
  rw [pPacked_eq_nat]
  have hnat : ∀ (B : Nat),
      (a0 + B * (a1 + B * a2)) + (PNat + B * (PNat + B * PNat)) * k =
      (b0 + B * (b1 + B * b2)) +
      ((a0 + k * PNat - b0) + B * ((a1 + k * PNat - b1) + B * (a2 + k * PNat - b2))) := by
    intro B
    have e0 : b0 + (a0 + k * PNat - b0) = a0 + k * PNat := by omega
    have e1 : b1 + (a1 + k * PNat - b1) = a1 + k * PNat := by omega
    have e2 : b2 + (a2 + k * PNat - b2) = a2 + k * PNat := by omega
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    have c1 : PNat * k = k * PNat := Nat.mul_comm _ _
    rw [c1]
    have g1 : B * b1 + B * (a1 + k * PNat - b1) = B * a1 + B * (k * PNat) := by rw [← Nat.mul_add, e1, Nat.mul_add]
    have g2 : B * (B * b2) + B * (B * (a2 + k * PNat - b2)) = B * (B * a2) + B * (B * (k * PNat)) := by
      rw [← Nat.mul_add, ← Nat.mul_add, e2, Nat.mul_add, Nat.mul_add]
    omega
  have hcast := congrArg Int.ofNat (hnat (256 ^ 17))
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hcast ⊢
  omega

private theorem packedBound_sub_bias_P_unpack {M1 M2 : Nat} {u v : Int} (k : Nat)
    (hM : M1 + k * PNat ≤ 128 * 256 ^ 16) (hk : M2 ≤ k * PNat)
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) :
    unpack17EF3 (u - v + P_PACKED * Int.ofNat k) = EF3.sub (unpack17EF3 u) (unpack17EF3 v) := by
  have hsub := packedBound_sub_bias_P k hu hv hk
  rcases hu with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  rcases hv with ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  have hPeq : Int.ofNat PNat = P := by decide
  have heq : Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) -
             Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) + P_PACKED * Int.ofNat k =
             Int.ofNat ((a0 + k * PNat - b0) + 256 ^ 17 * ((a1 + k * PNat - b1) + 256 ^ 17 * (a2 + k * PNat - b2))) := by
    rw [pPacked_eq_nat]
    have hnat : ∀ (B : Nat),
        (a0 + B * (a1 + B * a2)) + (PNat + B * (PNat + B * PNat)) * k =
        (b0 + B * (b1 + B * b2)) +
        ((a0 + k * PNat - b0) + B * ((a1 + k * PNat - b1) + B * (a2 + k * PNat - b2))) := by
      intro B
      have e0 : b0 + (a0 + k * PNat - b0) = a0 + k * PNat := by omega
      have e1 : b1 + (a1 + k * PNat - b1) = a1 + k * PNat := by omega
      have e2 : b2 + (a2 + k * PNat - b2) = a2 + k * PNat := by omega
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      have c1 : PNat * k = k * PNat := Nat.mul_comm _ _
      rw [c1]
      have g1 : B * b1 + B * (a1 + k * PNat - b1) = B * a1 + B * (k * PNat) := by rw [← Nat.mul_add, e1, Nat.mul_add]
      have g2 : B * (B * b2) + B * (B * (a2 + k * PNat - b2)) = B * (B * a2) + B * (B * (k * PNat)) := by
        rw [← Nat.mul_add, ← Nat.mul_add, e2, Nat.mul_add, Nat.mul_add]
      omega
    have hcast := congrArg Int.ofNat (hnat (256 ^ 17))
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hcast ⊢
    omega
  rw [heq, unpack17EF3_of_slots _ _ _ (by omega) (by omega) (by omega),
      unpack17EF3_of_slots a0 a1 a2 (by omega) (by omega) (by omega),
      unpack17EF3_of_slots b0 b1 b2 (by omega) (by omega) (by omega)]
  unfold EF3.sub fSub
  have hmod : ∀ x y : Nat, y ≤ k * PNat →
      Int.ofNat (x + k * PNat - y) % P = (Int.ofNat x % P - Int.ofNat y % P + P) % P := fun x y hy => by
    have hsubI : Int.ofNat (x + k * PNat - y) = Int.ofNat x - Int.ofNat y + Int.ofNat k * P := by
      have hc : Int.ofNat (x + k * PNat - y) + Int.ofNat y = Int.ofNat x + Int.ofNat k * P := by
        rw [← hPeq]; change Int.ofNat ((x + k * PNat - y) + y) = Int.ofNat (x + k * PNat); congr 1; omega
      omega
    rw [hsubI, Int.add_mul_emod_self_right]
    simp only [Int.add_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
  congr 1 <;> exact hmod _ _ (by omega)

private theorem packedBound_mulCol17Pk (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    PackedBound (3 * PNat * PNat) (mulCol17Pk (colsk a) b) := by
  let w1 := ((7 * a.c1) % P).toNat
  let w2 := ((7 * a.c2) % P).toNat
  have hw1 : FpCanon ((7 * a.c1) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw2 : FpCanon ((7 * a.c2) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have ha0 := fpCanon_toNat_lt ha.1; have ha1 := fpCanon_toNat_lt ha.2.1; have ha2 := fpCanon_toNat_lt ha.2.2
  have hb0 := fpCanon_toNat_lt hb.1; have hb1 := fpCanon_toNat_lt hb.2.1; have hb2 := fpCanon_toNat_lt hb.2.2
  have hw1lt := fpCanon_toNat_lt hw1; have hw2lt := fpCanon_toNat_lt hw2
  have hpp : ∀ u v : Nat, u < PNat → v < PNat → u * v < PNat * PNat := fun u v hu hv => by
    have h1 : u * v ≤ (PNat - 1) * v := Nat.mul_le_mul_right v (by omega)
    have h2 : (PNat - 1) * v ≤ (PNat - 1) * (PNat - 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (PNat - 1) * (PNat - 1) < PNat * PNat := by decide
    omega
  have h3p : 3 * PNat * PNat = 3 * (PNat * PNat) := Nat.mul_assoc 3 PNat PNat
  refine ⟨b.c0.toNat * a.c0.toNat + b.c1.toNat * w2 + b.c2.toNat * w1,
          b.c0.toNat * a.c1.toNat + b.c1.toNat * a.c0.toNat + b.c2.toNat * w2,
          b.c0.toNat * a.c2.toNat + b.c1.toNat * a.c1.toNat + b.c2.toNat * a.c0.toNat,
          ?_, ?_, ?_, ?_⟩
  · have h1 : b.c0.toNat * a.c0.toNat < PNat * PNat := hpp _ _ hb0 ha0
    have h2 : b.c1.toNat * w2 < PNat * PNat := hpp _ _ hb1 hw2lt
    have h3 : b.c2.toNat * w1 < PNat * PNat := hpp _ _ hb2 hw1lt
    omega
  · have h1 : b.c0.toNat * a.c1.toNat < PNat * PNat := hpp _ _ hb0 ha1
    have h2 : b.c1.toNat * a.c0.toNat < PNat * PNat := hpp _ _ hb1 ha0
    have h3 : b.c2.toNat * w2 < PNat * PNat := hpp _ _ hb2 hw2lt
    omega
  · have h1 : b.c0.toNat * a.c2.toNat < PNat * PNat := hpp _ _ hb0 ha2
    have h2 : b.c1.toNat * a.c1.toNat < PNat * PNat := hpp _ _ hb1 ha1
    have h3 : b.c2.toNat * a.c0.toNat < PNat * PNat := hpp _ _ hb2 ha0
    omega
  · unfold mulCol17Pk colsk
    have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
    have hw1eq : (7 * a.c1) % P = Int.ofNat w1 := (ofNat_toNat_eq hw1.1).symm
    have hw2eq : (7 * a.c2) % P = Int.ofNat w2 := (ofNat_toNat_eq hw2.1).symm
    rw [hB1, hB2, hw1eq, hw2eq,
        ← ofNat_toNat_eq ha.1.1, ← ofNat_toNat_eq ha.2.1.1, ← ofNat_toNat_eq ha.2.2.1,
        ← ofNat_toNat_eq hb.1.1, ← ofNat_toNat_eq hb.2.1.1, ← ofNat_toNat_eq hb.2.2.1]
    generalize (256 ^ 17 : Nat) = B
    have hnat : ∀ (a0 a1 a2 u1 u2 y0 y1 y2 : Nat),
        y0 * (a0 + a1 * B + a2 * (B * B)) + y1 * (u2 + a0 * B + a1 * (B * B)) + y2 * (u1 + u2 * B + a0 * (B * B)) =
        (y0 * a0 + y1 * u2 + y2 * u1) + B * ((y0 * a1 + y1 * a0 + y2 * u2) + B * (y0 * a2 + y1 * a1 + y2 * a0)) := by
      intro a0 a1 a2 u1 u2 y0 y1 y2
      have h1 : ∀ u v : Nat, u * (v * B) = B * (u * v) := fun u v => by rw [← Nat.mul_assoc, Nat.mul_comm]
      have h2 : ∀ u v : Nat, u * (v * (B * B)) = B * (B * (u * v)) := fun u v => by
        rw [← Nat.mul_assoc, Nat.mul_comm _ (B * B), Nat.mul_assoc]
      simp only [Nat.mul_add]; rw [h1 y0 a1, h2 y0 a2, h1 y1 a0, h2 y1 a1, h1 y2 u2, h2 y2 a0]; omega
    have hc := congrArg Int.ofNat (hnat a.c0.toNat a.c1.toNat a.c2.toNat w1 w2 b.c0.toNat b.c1.toNat b.c2.toNat)
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hc ⊢
    exact hc

private theorem unpack17EF3_mulCol17Pk (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    unpack17EF3 (mulCol17Pk (colsk a) b) = EF3.mul a b := by
  have hbd := packedBound_mulCol17Pk a b ha hb
  rcases hbd with ⟨x0, x1, x2, h0, h1, h2, hv⟩
  have hlt : 3 * PNat * PNat ≤ 128 * 256 ^ 16 := by decide
  rw [hv, unpack17EF3_eq_unpack17_of_packed (by omega) (by omega) (by omega), ← hv]
  exact unpack17_mulCol17Pk a b ha hb

private theorem hornerValid_of_packedBound (a : EF3) (ha : a.canonical) (M0 Mc : Nat)
    (hM0 : M0 ≤ 128 * 256 ^ 16) (hStep : 3 * PNat * PNat + Mc ≤ 128 * 256 ^ 16)
    (c0 : Int) (cs : List Int) (hc0 : PackedBound M0 c0) (hcs : ∀ c ∈ cs, PackedBound Mc c) :
    HornerValid a c0 cs ∧
    unpack17EF3 (hornerPack17 a c0 cs) =
      (cs.map unpack17EF3).foldl (fun acc x => EF3.add (EF3.mul acc a) x) (unpack17EF3 c0) := by
  induction cs generalizing c0 M0 with
  | nil =>
    exact ⟨packedBound_isPack17 hM0 hc0, rfl⟩
  | cons c rest ih =>
    have hc : PackedBound Mc c := hcs c (by simp)
    have hrest : ∀ x ∈ rest, PackedBound Mc x := fun x hx => hcs x (by simp [hx])
    have hprod := packedBound_mulCol17Pk a (unpack17EF3 c0) ha (unpack17EF3_canonical c0)
    have hnext := packedBound_add hprod hc
    have ⟨hV, hU⟩ := ih (3 * PNat * PNat + Mc) hStep (mulCol17Pk (colsk a) (unpack17EF3 c0) + c) hnext hrest
    refine ⟨⟨packedBound_isPack17 hM0 hc0, packedBound_fitsNum (by omega) hc, hV⟩, ?_⟩
    simp only [hornerPack17, List.map_cons, List.foldl_cons]
    rw [hU, packedBound_add_unpack hStep hprod hc, unpack17EF3_mulCol17Pk a _ ha (unpack17EF3_canonical c0), EF3.mul_comm]

private theorem hornerPack17_eq_ef3Horner (a : EF3) (ha : a.canonical) (M0 Mc : Nat)
    (hM0 : M0 ≤ 128 * 256 ^ 16) (hStep : 3 * PNat * PNat + Mc ≤ 128 * 256 ^ 16)
    (c0 : Int) (cs : List Int) (hc0 : PackedBound M0 c0) (hcs : ∀ c ∈ cs, PackedBound Mc c) :
    HornerValid a c0 cs ∧
    unpack17EF3 (hornerPack17 a c0 cs) = EF3.horner a (unpack17EF3 c0 :: cs.map unpack17EF3) := by
  have ⟨hV, hU⟩ := hornerValid_of_packedBound a ha M0 Mc hM0 hStep c0 cs hc0 hcs
  refine ⟨hV, ?_⟩
  rw [hU]
  unfold EF3.horner
  simp only [List.foldl_cons]
  have hz : EF3.add (EF3.mul EF3.zero a) (unpack17EF3 c0) = unpack17EF3 c0 := by
    have hzm : EF3.mul EF3.zero a = EF3.zero := by unfold EF3.mul EF3.zero; simp
    rw [hzm]
    have hc := unpack17EF3_canonical c0
    cases h : unpack17EF3 c0 with | mk x0 x1 x2 =>
    rw [h] at hc; unfold EF3.add EF3.zero fAdd; simp only [Int.zero_add]
    congr 1
    · exact Int.emod_eq_of_lt hc.1.1 hc.1.2
    · exact Int.emod_eq_of_lt hc.2.1.1 hc.2.1.2
    · exact Int.emod_eq_of_lt hc.2.2.1 hc.2.2.2
  rw [hz]

private theorem mePacked_props (x0 x1 x2 x3 x4 x5 x6 x7 : EF3)
    (h0 : x0.canonical) (h1 : x1.canonical) (h2 : x2.canonical) (h3 : x3.canonical)
    (h4 : x4.canonical) (h5 : x5.canonical) (h6 : x6.canonical) (h7 : x7.canonical) :
    let (z0, z1, z2, z3, z4, z5, z6, z7) :=
      mePacked (pack17 x0) (pack17 x1) (pack17 x2) (pack17 x3)
               (pack17 x4) (pack17 x5) (pack17 x6) (pack17 x7)
    let me := meSpec #[x0, x1, x2, x3, x4, x5, x6, x7]
    PackedBound (21 * PNat) z0 ∧ PackedBound (21 * PNat) z1 ∧
    PackedBound (21 * PNat) z2 ∧ PackedBound (21 * PNat) z3 ∧
    PackedBound (21 * PNat) z4 ∧ PackedBound (21 * PNat) z5 ∧
    PackedBound (21 * PNat) z6 ∧ PackedBound (21 * PNat) z7 ∧
    unpack17EF3 z0 = me.getD 0 EF3.zero ∧ unpack17EF3 z1 = me.getD 1 EF3.zero ∧
    unpack17EF3 z2 = me.getD 2 EF3.zero ∧ unpack17EF3 z3 = me.getD 3 EF3.zero ∧
    unpack17EF3 z4 = me.getD 4 EF3.zero ∧ unpack17EF3 z5 = me.getD 5 EF3.zero ∧
    unpack17EF3 z6 = me.getD 6 EF3.zero ∧ unpack17EF3 z7 = me.getD 7 EF3.zero := by
  have h21 : 21 * PNat ≤ 128 * 256 ^ 16 := by decide
  have hm4 : ∀ (u0 u1 u2 u3 : EF3), u0.canonical → u1.canonical → u2.canonical → u3.canonical →
      let (a0, a1, a2, a3) := m4Packed (pack17 u0) (pack17 u1) (pack17 u2) (pack17 u3)
      let (e0, e1, e2, e3) := m4Spec u0 u1 u2 u3
      PackedBound (7 * PNat) a0 ∧ PackedBound (7 * PNat) a1 ∧
      PackedBound (7 * PNat) a2 ∧ PackedBound (7 * PNat) a3 ∧
      unpack17EF3 a0 = e0 ∧ unpack17EF3 a1 = e1 ∧ unpack17EF3 a2 = e2 ∧ unpack17EF3 a3 = e3 := by
    intro u0 u1 u2 u3 hu0 hu1 hu2 hu3
    have hb0 := pack17_packedBound u0 hu0; have hb1 := pack17_packedBound u1 hu1
    have hb2 := pack17_packedBound u2 hu2; have hb3 := pack17_packedBound u3 hu3
    have h2 : ∀ {w : Int}, PackedBound PNat w → PackedBound (2 * PNat) (2 * w) := fun hw => by
      rw [Int.mul_comm]; exact packedBound_mul_nat (by decide) (by decide : 2 ≤ 2) hw
    have h3 : ∀ {w : Int}, PackedBound PNat w → PackedBound (3 * PNat) (3 * w) := fun hw => by
      rw [Int.mul_comm]; exact packedBound_mul_nat (by decide) (by decide : 3 ≤ 3) hw
    have h2u : ∀ {u : EF3}, u.canonical → unpack17EF3 (2 * pack17 u) = EF3.scale u 2 := fun {u} hu => by
      rw [Int.mul_comm]
      have h := packedBound_mul_nat_unpack (c := 2) (by decide) (by decide) (pack17_packedBound u hu)
      rw [unpack17EF3_pack17 u hu] at h; exact h
    have h3u : ∀ {u : EF3}, u.canonical → unpack17EF3 (3 * pack17 u) = EF3.scale u 3 := fun {u} hu => by
      rw [Int.mul_comm]
      have h := packedBound_mul_nat_unpack (c := 3) (by decide) (by decide) (pack17_packedBound u hu)
      rw [unpack17EF3_pack17 u hu] at h; exact h
    unfold m4Packed m4Spec; dsimp only
    have hp0 : 2 * pack17 u0 + 3 * pack17 u1 + pack17 u2 + pack17 u3 =
               (2 * pack17 u0 + 3 * pack17 u1) + (pack17 u2 + pack17 u3) := by omega
    have hp1 : pack17 u0 + 2 * pack17 u1 + 3 * pack17 u2 + pack17 u3 =
               (pack17 u0 + 2 * pack17 u1) + (3 * pack17 u2 + pack17 u3) := by omega
    have hp2 : pack17 u0 + pack17 u1 + 2 * pack17 u2 + 3 * pack17 u3 =
               (pack17 u0 + pack17 u1) + (2 * pack17 u2 + 3 * pack17 u3) := by omega
    have hp3 : 3 * pack17 u0 + pack17 u1 + pack17 u2 + 2 * pack17 u3 =
               (3 * pack17 u0 + pack17 u1) + (pack17 u2 + 2 * pack17 u3) := by omega
    have hba0 : PackedBound (7 * PNat) ((2 * pack17 u0 + 3 * pack17 u1) + (pack17 u2 + pack17 u3)) :=
      packedBound_mono (by omega) (packedBound_add (packedBound_add (h2 hb0) (h3 hb1)) (packedBound_add hb2 hb3))
    have hba1 : PackedBound (7 * PNat) ((pack17 u0 + 2 * pack17 u1) + (3 * pack17 u2 + pack17 u3)) :=
      packedBound_mono (by omega) (packedBound_add (packedBound_add hb0 (h2 hb1)) (packedBound_add (h3 hb2) hb3))
    have hba2 : PackedBound (7 * PNat) ((pack17 u0 + pack17 u1) + (2 * pack17 u2 + 3 * pack17 u3)) :=
      packedBound_mono (by omega) (packedBound_add (packedBound_add hb0 hb1) (packedBound_add (h2 hb2) (h3 hb3)))
    have hba3 : PackedBound (7 * PNat) ((3 * pack17 u0 + pack17 u1) + (pack17 u2 + 2 * pack17 u3)) :=
      packedBound_mono (by omega) (packedBound_add (packedBound_add (h3 hb0) hb1) (packedBound_add hb2 (h2 hb3)))
    refine ⟨hp0 ▸ hba0, hp1 ▸ hba1, hp2 ▸ hba2, hp3 ▸ hba3, ?_, ?_, ?_, ?_⟩
    · rw [hp0, packedBound_add_unpack (by decide) (packedBound_add (h2 hb0) (h3 hb1)) (packedBound_add hb2 hb3),
          packedBound_add_unpack (by decide) (h2 hb0) (h3 hb1), packedBound_add_unpack (by decide) hb2 hb3,
          h2u hu0, h3u hu1, unpack17EF3_pack17 u2 hu2, unpack17EF3_pack17 u3 hu3]
    · rw [hp1, packedBound_add_unpack (by decide) (packedBound_add hb0 (h2 hb1)) (packedBound_add (h3 hb2) hb3),
          packedBound_add_unpack (by decide) hb0 (h2 hb1), packedBound_add_unpack (by decide) (h3 hb2) hb3,
          unpack17EF3_pack17 u0 hu0, h2u hu1, h3u hu2, unpack17EF3_pack17 u3 hu3]
    · rw [hp2, packedBound_add_unpack (by decide) (packedBound_add hb0 hb1) (packedBound_add (h2 hb2) (h3 hb3)),
          packedBound_add_unpack (by decide) hb0 hb1, packedBound_add_unpack (by decide) (h2 hb2) (h3 hb3),
          unpack17EF3_pack17 u0 hu0, unpack17EF3_pack17 u1 hu1, h2u hu2, h3u hu3]
    · rw [hp3, packedBound_add_unpack (by decide) (packedBound_add (h3 hb0) hb1) (packedBound_add hb2 (h2 hb3)),
          packedBound_add_unpack (by decide) (h3 hb0) hb1, packedBound_add_unpack (by decide) hb2 (h2 hb3),
          h3u hu0, unpack17EF3_pack17 u1 hu1, unpack17EF3_pack17 u2 hu2, h2u hu3]
  have ⟨ha0, ha1, ha2, ha3, hua0, hua1, hua2, hua3⟩ := hm4 x0 x1 x2 x3 h0 h1 h2 h3
  have ⟨hb0, hb1, hb2, hb3, hub0, hub1, hub2, hub3⟩ := hm4 x4 x5 x6 x7 h4 h5 h6 h7
  have hstep : ∀ (a b : Int) (ea eb : EF3),
      PackedBound (7 * PNat) a → PackedBound (7 * PNat) b →
      unpack17EF3 a = ea → unpack17EF3 b = eb →
      PackedBound (21 * PNat) (2 * a + b) ∧ unpack17EF3 (2 * a + b) = EF3.add ea (EF3.add ea eb) := by
    intro a b ea eb ha hb hua hub
    have h2a : PackedBound (14 * PNat) (2 * a) := by
      rw [Int.mul_comm]; exact packedBound_mono (by omega) (packedBound_mul_nat (by decide) (by decide : 2 ≤ 2) ha)
    have hadd : PackedBound (21 * PNat) (2 * a + b) := packedBound_mono (by omega) (packedBound_add h2a hb)
    refine ⟨hadd, ?_⟩
    have heq : 2 * a + b = a + (a + b) := by omega
    rw [heq, packedBound_add_unpack (by decide) ha (packedBound_add ha hb),
        packedBound_add_unpack (by decide) ha hb, hua, hub]
  unfold mePacked meSpec; dsimp only
  have s0 := hstep _ _ _ _ ha0 hb0 hua0 hub0
  have s1 := hstep _ _ _ _ ha1 hb1 hua1 hub1
  have s2 := hstep _ _ _ _ ha2 hb2 hua2 hub2
  have s3 := hstep _ _ _ _ ha3 hb3 hua3 hub3
  have s4 := hstep _ _ _ _ hb0 ha0 hub0 hua0
  have s5 := hstep _ _ _ _ hb1 ha1 hub1 hua1
  have s6 := hstep _ _ _ _ hb2 ha2 hub2 hua2
  have s7 := hstep _ _ _ _ hb3 ha3 hub3 hua3
  have hcomm : ∀ u v : EF3, EF3.add u v = EF3.add v u := fun u v => by
    unfold EF3.add fAdd; congr 1 <;> (congr 1; omega)
  refine ⟨s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1,
          s0.2, s1.2, s2.2, s3.2, ?_, ?_, ?_, ?_⟩
  · change unpack17EF3 _ = EF3.add (m4Spec x4 x5 x6 x7).1 (EF3.add (m4Spec x0 x1 x2 x3).1 (m4Spec x4 x5 x6 x7).1)
    rw [hcomm (m4Spec x0 x1 x2 x3).1]; exact s4.2
  · change unpack17EF3 _ = EF3.add (m4Spec x4 x5 x6 x7).2.1 (EF3.add (m4Spec x0 x1 x2 x3).2.1 (m4Spec x4 x5 x6 x7).2.1)
    rw [hcomm (m4Spec x0 x1 x2 x3).2.1]; exact s5.2
  · change unpack17EF3 _ = EF3.add (m4Spec x4 x5 x6 x7).2.2.1 (EF3.add (m4Spec x0 x1 x2 x3).2.2.1 (m4Spec x4 x5 x6 x7).2.2.1)
    rw [hcomm (m4Spec x0 x1 x2 x3).2.2.1]; exact s6.2
  · change unpack17EF3 _ = EF3.add (m4Spec x4 x5 x6 x7).2.2.2 (EF3.add (m4Spec x0 x1 x2 x3).2.2.2 (m4Spec x4 x5 x6 x7).2.2.2)
    rw [hcomm (m4Spec x0 x1 x2 x3).2.2.2]; exact s7.2

private theorem lagrangeLin_props (u0 u1 u2 u3 : Int)
    (hu0 : PackedBound (3 * PNat) u0) (hu1 : PackedBound (3 * PNat) u1)
    (hu2 : PackedBound (3 * PNat) u2) (hu3 : PackedBound (3 * PNat) u3) :
    PackedBound (105 * PNat) (lagrangeLin u0 u1 u2 u3 (P_PACKED * 45)) ∧
    unpack17EF3 (lagrangeLin u0 u1 u2 u3 (P_PACKED * 45)) =
      m4Inv35RowSpec (unpack17EF3 u0) (unpack17EF3 u1) (unpack17EF3 u2) (unpack17EF3 u3) := by
  have h17 : PackedBound (51 * PNat) (17 * u3) := by
    rw [Int.mul_comm]; exact packedBound_mono (by omega) (packedBound_mul_nat (by decide) (by decide : 17 ≤ 17) hu3)
  have h3 : PackedBound (9 * PNat) (3 * u1) := by
    rw [Int.mul_comm]; exact packedBound_mono (by omega) (packedBound_mul_nat (by decide) (by decide : 3 ≤ 3) hu1)
  have h4 : PackedBound (12 * PNat) (4 * u0) := by
    rw [Int.mul_comm]; exact packedBound_mono (by omega) (packedBound_mul_nat (by decide) (by decide : 4 ≤ 4) hu0)
  have h11 : PackedBound (33 * PNat) (11 * u2) := by
    rw [Int.mul_comm]; exact packedBound_mono (by omega) (packedBound_mul_nat (by decide) (by decide : 11 ≤ 11) hu2)
  have hpos : PackedBound (60 * PNat) (17 * u3 + 3 * u1) := packedBound_mono (by omega) (packedBound_add h17 h3)
  have hneg : PackedBound (45 * PNat) (4 * u0 + 11 * u2) := packedBound_mono (by omega) (packedBound_add h4 h11)
  have hrew : lagrangeLin u0 u1 u2 u3 (P_PACKED * 45) =
      (17 * u3 + 3 * u1) - (4 * u0 + 11 * u2) + P_PACKED * Int.ofNat 45 := by
    unfold lagrangeLin; change _ = _ + P_PACKED * 45; omega
  rw [hrew]
  refine ⟨packedBound_mono (by omega) (packedBound_sub_bias_P 45 hpos hneg (by omega)), ?_⟩
  rw [packedBound_sub_bias_P_unpack 45 (by decide) (by omega) hpos hneg]
  have huPos : unpack17EF3 (17 * u3 + 3 * u1) =
      EF3.add (EF3.scale (unpack17EF3 u3) 17) (EF3.scale (unpack17EF3 u1) 3) := by
    have h17u : unpack17EF3 (17 * u3) = EF3.scale (unpack17EF3 u3) 17 := by
      rw [Int.mul_comm]; exact packedBound_mul_nat_unpack (c := 17) (by decide) (by decide) hu3
    have h3u : unpack17EF3 (3 * u1) = EF3.scale (unpack17EF3 u1) 3 := by
      rw [Int.mul_comm]; exact packedBound_mul_nat_unpack (c := 3) (by decide) (by decide) hu1
    rw [packedBound_add_unpack (by decide) h17 h3, h17u, h3u]
  have huNeg : unpack17EF3 (4 * u0 + 11 * u2) =
      EF3.add (EF3.scale (unpack17EF3 u0) 4) (EF3.scale (unpack17EF3 u2) 11) := by
    have h4u : unpack17EF3 (4 * u0) = EF3.scale (unpack17EF3 u0) 4 := by
      rw [Int.mul_comm]; exact packedBound_mul_nat_unpack (c := 4) (by decide) (by decide) hu0
    have h11u : unpack17EF3 (11 * u2) = EF3.scale (unpack17EF3 u2) 11 := by
      rw [Int.mul_comm]; exact packedBound_mul_nat_unpack (c := 11) (by decide) (by decide) hu2
    rw [packedBound_add_unpack (by decide) h4 h11, h4u, h11u]
  rw [huPos, huNeg]
  unfold m4Inv35RowSpec EF3.sub EF3.add fSub fAdd
  have hsub2 : ∀ a b c : Int, (a - (b + c) % P + P) % P = ((a - b + P) % P - c + P) % P := fun a b c => by
    have hL : (a - (b + c) % P + P) % P = (a - b - c) % P := by
      have : (a - (b + c) % P + P) % P = (a - (b + c)) % P := by
        simp only [Int.add_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
      rw [this]; congr 1; omega
    have hR : ((a - b + P) % P - c + P) % P = (a - b - c) % P := by
      simp only [Int.add_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
    rw [hL, hR]
  congr 1 <;> exact hsub2 _ _ _

private theorem ef3_scale_horner (α : EF3) (s : Int) (cs : List EF3) :
    EF3.scale (EF3.horner α cs) s = EF3.horner α (cs.map (fun x => EF3.scale x s)) := by
  have hscaleAdd : ∀ a b : EF3, EF3.scale (EF3.add a b) s = EF3.add (EF3.scale a s) (EF3.scale b s) := by
    intro a b; unfold EF3.scale EF3.add fMul fAdd
    congr 1 <;> (rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.add_mul, Int.add_emod])
  have hscaleMul : ∀ a b : EF3, EF3.scale (EF3.mul a b) s = EF3.mul (EF3.scale a s) b := by
    intro a b; unfold EF3.scale EF3.mul fMul
    have hL0 : ((a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) % P * s) % P =
               ((a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) * s) % P := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have hR0 : ((a.c0 * s) % P * b.c0 + 7 * ((a.c1 * s) % P * b.c2 + (a.c2 * s) % P * b.c1)) % P =
               (a.c0 * s * b.c0 + 7 * (a.c1 * s * b.c2 + a.c2 * s * b.c1)) % P := by
      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
    have hL1 : ((a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) % P * s) % P =
               ((a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) * s) % P := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have hR1 : ((a.c0 * s) % P * b.c1 + (a.c1 * s) % P * b.c0 + 7 * ((a.c2 * s) % P * b.c2)) % P =
               (a.c0 * s * b.c1 + a.c1 * s * b.c0 + 7 * (a.c2 * s * b.c2)) % P := by
      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
    have hL2 : ((a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) % P * s) % P =
               ((a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) * s) % P := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have hR2 : ((a.c0 * s) % P * b.c2 + (a.c1 * s) % P * b.c1 + (a.c2 * s) % P * b.c0) % P =
               (a.c0 * s * b.c2 + a.c1 * s * b.c1 + a.c2 * s * b.c0) % P := by
      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
    have hc : ∀ u v : Int, u * v * s = u * s * v := fun u v => by
      rw [Int.mul_assoc, Int.mul_comm v s, ← Int.mul_assoc]
    congr 1
    · rw [hL0, hR0]; congr 1; simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; rw [Int.mul_comm b.c0 s, Int.mul_comm b.c2 s, Int.mul_comm b.c1 s]
    · rw [hL1, hR1]; congr 1; simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; rw [Int.mul_comm b.c1 s, Int.mul_comm b.c0 s, Int.mul_comm b.c2 s]
    · rw [hL2, hR2]; congr 1; simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; rw [Int.mul_comm b.c2 s, Int.mul_comm b.c1 s, Int.mul_comm b.c0 s]
  suffices h : ∀ acc, EF3.scale (cs.foldl (fun a c => EF3.add (EF3.mul a α) c) acc) s =
      (cs.map (fun x => EF3.scale x s)).foldl (fun a c => EF3.add (EF3.mul a α) c) (EF3.scale acc s) by
    have hz : EF3.scale EF3.zero s = EF3.zero := by unfold EF3.scale EF3.zero fMul; simp
    have := h EF3.zero; rw [hz] at this; exact this
  induction cs with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons]
    rw [ih, hscaleAdd, hscaleMul]

private theorem expandEqSpec_k2 (r5 r6 : EF3) (_h5 : r5.canonical) (h6 : r6.canonical) :
    ∃ s3 s2 s1 s0 : Int,
      expandEqSpec [r5, r6] = [s3, s2, s1, s0] ∧
      PackedBound (3 * PNat) s0 ∧ PackedBound PNat s1 ∧ PackedBound (2 * PNat) s2 ∧
      unpack17EF3 s0 = EF3.mul (EF3.oneMinus r5) (EF3.oneMinus r6) ∧
      unpack17EF3 s1 = EF3.mul r5 (EF3.oneMinus r6) ∧
      unpack17EF3 s2 = EF3.mul (EF3.oneMinus r5) r6 := by
  let v1 := pack17 r6
  let v0 := P_PACKED + 1 - v1
  let prod1 := pack17 (EF3.mul r5 (unpack17 v1))
  let comp1 := v1 - prod1 + P_PACKED
  let prod0 := pack17 (EF3.mul r5 (unpack17 v0))
  let comp0 := v0 - prod0 + P_PACKED
  have hv1b : PackedBound PNat v1 := pack17_packedBound r6 h6
  have hv0eq : v0 = pack17 EF3.one - v1 + P_PACKED * Int.ofNat 1 := by
    dsimp [v0, pack17, EF3.one]; simp; omega
  have honeC : EF3.one.canonical := by unfold EF3.one EF3.canonical FpCanon P; decide
  have hv0b : PackedBound (2 * PNat) v0 := by
    rw [hv0eq]; exact packedBound_mono (by omega) (packedBound_sub_bias_P 1 (pack17_packedBound EF3.one honeC) hv1b (by omega))
  have hv0u : unpack17 v0 = EF3.oneMinus r6 := by
    have h1 : unpack17EF3 v0 = EF3.oneMinus r6 := by
      rw [hv0eq, packedBound_sub_bias_P_unpack 1 (by decide) (by omega) (pack17_packedBound EF3.one honeC) hv1b,
          unpack17EF3_pack17 EF3.one honeC, unpack17EF3_pack17 r6 h6]; rfl
    rcases hv0b with ⟨x0, x1, x2, hx0, hx1, hx2, hx⟩
    have h2p : 2 * PNat ≤ 128 * 256 ^ 16 := by decide
    rw [← h1, hx, unpack17EF3_eq_unpack17_of_packed (by omega) (by omega) (by omega)]
  have hv1u : unpack17 v1 = r6 := unpack17_pack17 r6 h6
  have hp1b : PackedBound PNat prod1 := pack17_packedBound _ (EF3.mul_canonical _ _)
  have hp0b : PackedBound PNat prod0 := pack17_packedBound _ (EF3.mul_canonical _ _)
  have hcomp1Eq : comp1 = v1 - prod1 + P_PACKED * Int.ofNat 1 := by dsimp [comp1]; simp
  have hcomp0Eq : comp0 = v0 - prod0 + P_PACKED * Int.ofNat 1 := by dsimp [comp0]; simp
  have hc1b : PackedBound (2 * PNat) comp1 := by
    rw [hcomp1Eq]; exact packedBound_mono (by omega) (packedBound_sub_bias_P 1 hv1b hp1b (by omega))
  have hc0b : PackedBound (3 * PNat) comp0 := by
    rw [hcomp0Eq]; exact packedBound_mono (by omega) (packedBound_sub_bias_P 1 hv0b hp0b (by omega))
  have hsubOneM : ∀ (a b : EF3), b.canonical → EF3.sub b (EF3.mul a b) = EF3.mul (EF3.oneMinus a) b := fun a b hb => by
    unfold EF3.oneMinus EF3.sub EF3.mul EF3.one fSub
    have h1 : EF3.mul (EF3.sub EF3.one a) b = EF3.sub (EF3.mul EF3.one b) (EF3.mul a b) := by
      have hsm : ∀ x y z : EF3, EF3.mul (EF3.sub x y) z = EF3.sub (EF3.mul x z) (EF3.mul y z) := by
        intro x y z; rw [EF3.mul_comm, EF3.mul_comm x z, EF3.mul_comm y z]
        unfold EF3.mul EF3.sub fSub
        have hmodSub : ∀ u v : Int, (u % P - v % P + P) % P = (u - v) % P := fun u v => by
          simp only [Int.add_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
        congr 1
        · rw [hmodSub]
          have : (z.c0 * ((x.c0 - y.c0 + P) % P) + 7 * (z.c1 * ((x.c2 - y.c2 + P) % P) + z.c2 * ((x.c1 - y.c1 + P) % P))) % P =
                 (z.c0 * (x.c0 - y.c0) + 7 * (z.c1 * (x.c2 - y.c2) + z.c2 * (x.c1 - y.c1))) % P := by
            simp only [Int.add_emod, Int.sub_emod, Int.mul_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
          rw [this]; congr 1; simp only [Int.mul_sub, Int.mul_add]; omega
        · rw [hmodSub]
          have : (z.c0 * ((x.c1 - y.c1 + P) % P) + z.c1 * ((x.c0 - y.c0 + P) % P) + 7 * (z.c2 * ((x.c2 - y.c2 + P) % P))) % P =
                 (z.c0 * (x.c1 - y.c1) + z.c1 * (x.c0 - y.c0) + 7 * (z.c2 * (x.c2 - y.c2))) % P := by
            simp only [Int.add_emod, Int.sub_emod, Int.mul_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
          rw [this]; congr 1; simp only [Int.mul_sub, Int.mul_add]; omega
        · rw [hmodSub]
          have : (z.c0 * ((x.c2 - y.c2 + P) % P) + z.c1 * ((x.c1 - y.c1 + P) % P) + z.c2 * ((x.c0 - y.c0 + P) % P)) % P =
                 (z.c0 * (x.c2 - y.c2) + z.c1 * (x.c1 - y.c1) + z.c2 * (x.c0 - y.c0)) % P := by
            simp only [Int.add_emod, Int.sub_emod, Int.mul_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
          rw [this]; congr 1; simp only [Int.mul_sub, Int.mul_add]; omega
      exact hsm EF3.one a b
    have h1b : EF3.mul EF3.one b = b := by
      cases b with | mk c0 c1 c2 =>
      unfold EF3.mul EF3.one; simp only [Int.one_mul, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add]
      congr 1
      · exact Int.emod_eq_of_lt hb.1.1 hb.1.2
      · exact Int.emod_eq_of_lt hb.2.1.1 hb.2.1.2
      · exact Int.emod_eq_of_lt hb.2.2.1 hb.2.2.2
    rw [h1b] at h1; exact h1.symm
  refine ⟨prod1, comp1, prod0, comp0, rfl, hc0b, hp0b, hc1b, ?_, ?_, ?_⟩
  · rw [hcomp0Eq, packedBound_sub_bias_P_unpack 1 (by decide) (by omega) hv0b hp0b,
        unpack17EF3_pack17 _ (EF3.mul_canonical _ _), hv0u]
    have hv0u' : unpack17EF3 v0 = EF3.oneMinus r6 := by
      rcases hv0b with ⟨x0, x1, x2, hx0, hx1, hx2, hx⟩
      have h2p : 2 * PNat ≤ 128 * 256 ^ 16 := by decide
      rw [hx, unpack17EF3_eq_unpack17_of_packed (by omega) (by omega) (by omega), ← hx, hv0u]
    rw [hv0u']; exact hsubOneM r5 (EF3.oneMinus r6) (EF3.sub_canonical _ _)
  · rw [unpack17EF3_pack17 _ (EF3.mul_canonical _ _), hv0u]
  · rw [hcomp1Eq, packedBound_sub_bias_P_unpack 1 (by decide) (by omega) hv1b hp1b,
        unpack17EF3_pack17 _ h6, unpack17EF3_pack17 _ (EF3.mul_canonical _ _), hv1u]
    exact hsubOneM r5 r6 h6

private theorem p2IntMat_bounds_and_spec
    (x0 x1 x2 x3 x4 x5 x6 x7 : Int) (M : Nat) (hM : M ≤ 12 * PNat)
    (h0 : PackedBound M x0) (h1 : PackedBound M x1) (h2 : PackedBound M x2)
    (h3 : PackedBound PNat x3) (h4 : PackedBound M x4) (h5 : PackedBound PNat x5)
    (h6 : PackedBound M x6) (h7 : PackedBound M x7) :
    let s := x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7
    let mi := miSpec #[unpack17EF3 x0, unpack17EF3 x1, unpack17EF3 x2, unpack17EF3 x3,
                       unpack17EF3 x4, unpack17EF3 x5, unpack17EF3 x6, unpack17EF3 x7]
    (M ≤ PNat →
      IsPack17 (s + x3 * inv2) ∧ IsPack17 (s + x5 * negInv2) ∧
      let (y0, y1, y2, y3, y4, y5, y6, y7) := p2IntMatRaw x0 x1 x2 x3 x4 x5 x6 x7
      PackedBound (12 * PNat) y0 ∧ PackedBound (12 * PNat) y1 ∧ PackedBound (12 * PNat) y2 ∧
      PackedBound PNat y3 ∧ PackedBound (12 * PNat) y4 ∧ PackedBound PNat y5 ∧
      PackedBound (12 * PNat) y6 ∧ PackedBound (12 * PNat) y7 ∧
      unpack17EF3 y0 = mi.getD 0 EF3.zero ∧ unpack17EF3 y1 = mi.getD 1 EF3.zero ∧
      unpack17EF3 y2 = mi.getD 2 EF3.zero ∧ unpack17EF3 y3 = mi.getD 3 EF3.zero ∧
      unpack17EF3 y4 = mi.getD 4 EF3.zero ∧ unpack17EF3 y5 = mi.getD 5 EF3.zero ∧
      unpack17EF3 y6 = mi.getD 6 EF3.zero ∧ unpack17EF3 y7 = mi.getD 7 EF3.zero) ∧
    (IsPack17 (s - 2 * x0 + P_PACKED * 24) ∧ IsPack17 (s + x1) ∧ IsPack17 (s + 2 * x2) ∧
     IsPack17 (s + x3 * inv2) ∧ IsPack17 (s + x4 * 3) ∧ IsPack17 (s + x5 * negInv2) ∧
     IsPack17 (s - x6 * 3 + P_PACKED * 36) ∧ IsPack17 (s - x7 * 4 + P_PACKED * 48) ∧
     let (z0, z1, z2, z3, z4, z5, z6, z7) := p2IntMatCanon x0 x1 x2 x3 x4 x5 x6 x7
     PackedBound PNat z0 ∧ PackedBound PNat z1 ∧ PackedBound PNat z2 ∧ PackedBound PNat z3 ∧
     PackedBound PNat z4 ∧ PackedBound PNat z5 ∧ PackedBound PNat z6 ∧ PackedBound PNat z7 ∧
     unpack17EF3 z0 = mi.getD 0 EF3.zero ∧ unpack17EF3 z1 = mi.getD 1 EF3.zero ∧
     unpack17EF3 z2 = mi.getD 2 EF3.zero ∧ unpack17EF3 z3 = mi.getD 3 EF3.zero ∧
     unpack17EF3 z4 = mi.getD 4 EF3.zero ∧ unpack17EF3 z5 = mi.getD 5 EF3.zero ∧
     unpack17EF3 z6 = mi.getD 6 EF3.zero ∧ unpack17EF3 z7 = mi.getD 7 EF3.zero) := by
  have h5m : PackedBound (12 * PNat) x5 := packedBound_mono (by omega) h5
  have h0' := packedBound_mono hM h0; have h1' := packedBound_mono hM h1
  have h2' := packedBound_mono hM h2; have h3' : PackedBound (12 * PNat) x3 := packedBound_mono (by omega) h3
  have h4' := packedBound_mono hM h4; have h6' := packedBound_mono hM h6; have h7' := packedBound_mono hM h7
  have hsB : PackedBound (96 * PNat) (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) := by
    have s1 := packedBound_add h0' h1'; have s2 := packedBound_add s1 h2'; have s3 := packedBound_add s2 h3'
    have s4 := packedBound_add s3 h4'; have s5 := packedBound_add s4 h5m; have s6 := packedBound_add s5 h6'
    exact packedBound_mono (by omega) (packedBound_add s6 h7')
  have hsU : unpack17EF3 (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) =
      (List.range 8).foldl (fun acc i => EF3.add acc (#[unpack17EF3 x0, unpack17EF3 x1, unpack17EF3 x2,
        unpack17EF3 x3, unpack17EF3 x4, unpack17EF3 x5, unpack17EF3 x6, unpack17EF3 x7].getD i EF3.zero)) EF3.zero := by
    have s1 := packedBound_add h0' h1'; have s2 := packedBound_add s1 h2'; have s3 := packedBound_add s2 h3'
    have s4 := packedBound_add s3 h4'; have s5 := packedBound_add s4 h5m; have s6 := packedBound_add s5 h6'
    rw [packedBound_add_unpack (by decide) s6 h7', packedBound_add_unpack (by decide) s5 h6',
        packedBound_add_unpack (by decide) s4 h5m, packedBound_add_unpack (by decide) s3 h4',
        packedBound_add_unpack (by decide) s2 h3', packedBound_add_unpack (by decide) s1 h2',
        packedBound_add_unpack (by decide) h0' h1']
    have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
    rw [hr8]; simp only [List.foldl_cons, List.foldl_nil]
    have hz : EF3.add EF3.zero (unpack17EF3 x0) = unpack17EF3 x0 := by
      have hc := unpack17EF3_canonical x0
      cases h : unpack17EF3 x0 with | mk a0 a1 a2 =>
      rw [h] at hc; unfold EF3.add EF3.zero fAdd; simp only [Int.zero_add]
      congr 1
      · exact Int.emod_eq_of_lt hc.1.1 hc.1.2
      · exact Int.emod_eq_of_lt hc.2.1.1 hc.2.1.2
      · exact Int.emod_eq_of_lt hc.2.2.1 hc.2.2.2
    have get8 : ∀ i : Nat, i < 8 →
        (#[unpack17EF3 x0, unpack17EF3 x1, unpack17EF3 x2, unpack17EF3 x3,
           unpack17EF3 x4, unpack17EF3 x5, unpack17EF3 x6, unpack17EF3 x7].getD i EF3.zero) =
        match i with
        | 0 => unpack17EF3 x0 | 1 => unpack17EF3 x1 | 2 => unpack17EF3 x2 | 3 => unpack17EF3 x3
        | 4 => unpack17EF3 x4 | 5 => unpack17EF3 x5 | 6 => unpack17EF3 x6 | _ => unpack17EF3 x7 := fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
      | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
    rw [get8 0 (by decide), get8 1 (by decide), get8 2 (by decide), get8 3 (by decide),
        get8 4 (by decide), get8 5 (by decide), get8 6 (by decide), get8 7 (by decide)]
    simp only; rw [hz]
  let s := x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7
  have hinv2Eq : inv2 = Int.ofNat 9223372034707292161 := rfl
  have hnegInv2Eq : negInv2 = Int.ofNat 9223372034707292160 := rfl
  have h3invB : PackedBound (PNat * PNat) (x3 * inv2) := by
    rw [hinv2Eq]; exact packedBound_mul_nat (by decide) (by decide : 9223372034707292161 ≤ PNat) h3
  have h5invB : PackedBound (PNat * PNat) (x5 * negInv2) := by
    rw [hnegInv2Eq]; exact packedBound_mul_nat (by decide) (by decide : 9223372034707292160 ≤ PNat) h5
  have hs3B : PackedBound (96 * PNat + PNat * PNat) (s + x3 * inv2) := packedBound_add hsB h3invB
  have hs5B : PackedBound (96 * PNat + PNat * PNat) (s + x5 * negInv2) := packedBound_add hsB h5invB
  have h2x0B : PackedBound (24 * PNat) (2 * x0) := by
    rw [Int.mul_comm]; exact packedBound_mono (by omega) (packedBound_mul_nat (by decide) (by decide : 2 ≤ 2) h0')
  have h2x2B : PackedBound (24 * PNat) (2 * x2) := by
    rw [Int.mul_comm]; exact packedBound_mono (by omega) (packedBound_mul_nat (by decide) (by decide : 2 ≤ 2) h2')
  have h3x4B : PackedBound (36 * PNat) (x4 * 3) :=
    packedBound_mono (by omega) (packedBound_mul_nat (by decide) (by decide : 3 ≤ 3) h4')
  have h3x6B : PackedBound (36 * PNat) (x6 * 3) :=
    packedBound_mono (by omega) (packedBound_mul_nat (by decide) (by decide : 3 ≤ 3) h6')
  have h4x7B : PackedBound (48 * PNat) (x7 * 4) :=
    packedBound_mono (by omega) (packedBound_mul_nat (by decide) (by decide : 4 ≤ 4) h7')
  have haddComm : ∀ u v : EF3, EF3.add u v = EF3.add v u := fun u v => by
    unfold EF3.add fAdd; congr 1 <;> (congr 1; omega)
  have hsubNeg : ∀ (u v : EF3) (k : Int),
      EF3.sub v (EF3.scale u k) = EF3.add (EF3.scale u (P - k)) v := fun u v k => by
    unfold EF3.sub EF3.add EF3.scale fSub fAdd fMul
    have h : ∀ a b : Int, (b - (a * k) % P + P) % P = ((a * (P - k)) % P + b) % P := fun a b => by
      have hL : (b - (a * k) % P + P) % P = (b - a * k) % P := by
        simp only [Int.add_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
      have hR : ((a * (P - k)) % P + b) % P = (b - a * k) % P := by
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
        have heq : a * (P - k) + b = (b - a * k) + a * P := by
          rw [Int.mul_sub]; omega
        rw [heq, Int.add_mul_emod_self_right]
      rw [hL, hR]
    congr 1 <;> exact h _ _
  have hDiag : ∀ (j : Nat) (hj : j < 8),
      (miSpec #[unpack17EF3 x0, unpack17EF3 x1, unpack17EF3 x2, unpack17EF3 x3,
                unpack17EF3 x4, unpack17EF3 x5, unpack17EF3 x6, unpack17EF3 x7]).getD j EF3.zero =
      EF3.add (EF3.scale (#[unpack17EF3 x0, unpack17EF3 x1, unpack17EF3 x2, unpack17EF3 x3,
                unpack17EF3 x4, unpack17EF3 x5, unpack17EF3 x6, unpack17EF3 x7].getD j EF3.zero)
                (MATRIX_DIAG_8.getD j 0)) (unpack17EF3 s) := fun j hj => by
    unfold miSpec; dsimp only; rw [← hsU]; simp [Array.getD, hj]; rfl
  have hScale1 : ∀ u : EF3, u.canonical → EF3.scale u 1 = u := fun u hu => by
    cases u with | mk a0 a1 a2 =>
    unfold EF3.scale fMul; simp only [Int.mul_one]
    congr 1
    · exact Int.emod_eq_of_lt hu.1.1 hu.1.2
    · exact Int.emod_eq_of_lt hu.2.1.1 hu.2.1.2
    · exact Int.emod_eq_of_lt hu.2.2.1 hu.2.2.2
  have hu3 : unpack17EF3 (s + x3 * inv2) =
      (miSpec #[unpack17EF3 x0, unpack17EF3 x1, unpack17EF3 x2, unpack17EF3 x3,
                unpack17EF3 x4, unpack17EF3 x5, unpack17EF3 x6, unpack17EF3 x7]).getD 3 EF3.zero := by
    rw [hDiag 3 (by decide), haddComm, packedBound_add_unpack (by decide) hsB h3invB,
        hinv2Eq, packedBound_mul_nat_unpack (by decide) (by decide) h3]; rfl
  have hu5 : unpack17EF3 (s + x5 * negInv2) =
      (miSpec #[unpack17EF3 x0, unpack17EF3 x1, unpack17EF3 x2, unpack17EF3 x3,
                unpack17EF3 x4, unpack17EF3 x5, unpack17EF3 x6, unpack17EF3 x7]).getD 5 EF3.zero := by
    rw [hDiag 5 (by decide), haddComm, packedBound_add_unpack (by decide) hsB h5invB,
        hnegInv2Eq, packedBound_mul_nat_unpack (by decide) (by decide) h5]; rfl
  have hu1 : unpack17EF3 (s + x1) =
      (miSpec #[unpack17EF3 x0, unpack17EF3 x1, unpack17EF3 x2, unpack17EF3 x3,
                unpack17EF3 x4, unpack17EF3 x5, unpack17EF3 x6, unpack17EF3 x7]).getD 1 EF3.zero := by
    rw [hDiag 1 (by decide), haddComm, packedBound_add_unpack (by decide) hsB h1']
    change EF3.add (unpack17EF3 s) (unpack17EF3 x1) = EF3.add (unpack17EF3 s) (EF3.scale (unpack17EF3 x1) 1)
    rw [hScale1 _ (unpack17EF3_canonical x1)]
  have hu2 : unpack17EF3 (s + 2 * x2) =
      (miSpec #[unpack17EF3 x0, unpack17EF3 x1, unpack17EF3 x2, unpack17EF3 x3,
                unpack17EF3 x4, unpack17EF3 x5, unpack17EF3 x6, unpack17EF3 x7]).getD 2 EF3.zero := by
    have hmul : unpack17EF3 (2 * x2) = EF3.scale (unpack17EF3 x2) 2 := by
      rw [Int.mul_comm]; exact packedBound_mul_nat_unpack (c := 2) (by decide) (by decide) h2'
    rw [hDiag 2 (by decide), haddComm, packedBound_add_unpack (by decide) hsB h2x2B, hmul]; rfl
  have hu4 : unpack17EF3 (s + x4 * 3) =
      (miSpec #[unpack17EF3 x0, unpack17EF3 x1, unpack17EF3 x2, unpack17EF3 x3,
                unpack17EF3 x4, unpack17EF3 x5, unpack17EF3 x6, unpack17EF3 x7]).getD 4 EF3.zero := by
    have hmul : unpack17EF3 (x4 * 3) = EF3.scale (unpack17EF3 x4) 3 :=
      packedBound_mul_nat_unpack (c := 3) (by decide) (by decide) h4'
    rw [hDiag 4 (by decide), haddComm, packedBound_add_unpack (by decide) hsB h3x4B, hmul]; rfl
  have hu0c : unpack17EF3 (s - 2 * x0 + P_PACKED * 24) =
      (miSpec #[unpack17EF3 x0, unpack17EF3 x1, unpack17EF3 x2, unpack17EF3 x3,
                unpack17EF3 x4, unpack17EF3 x5, unpack17EF3 x6, unpack17EF3 x7]).getD 0 EF3.zero := by
    have hsub := packedBound_sub_bias_P_unpack 24 (by decide) (by omega) hsB h2x0B
    have hmul : unpack17EF3 (2 * x0) = EF3.scale (unpack17EF3 x0) 2 := by
      rw [Int.mul_comm]; exact packedBound_mul_nat_unpack (c := 2) (by decide) (by decide) h0'
    rw [hDiag 0 (by decide)]; change unpack17EF3 (s - 2 * x0 + P_PACKED * Int.ofNat 24) = _
    rw [hsub, hmul, hsubNeg _ _ 2]
    have : MATRIX_DIAG_8.getD 0 0 = P - 2 := by decide
    rw [this]; rfl
  have hu6c : unpack17EF3 (s - x6 * 3 + P_PACKED * 36) =
      (miSpec #[unpack17EF3 x0, unpack17EF3 x1, unpack17EF3 x2, unpack17EF3 x3,
                unpack17EF3 x4, unpack17EF3 x5, unpack17EF3 x6, unpack17EF3 x7]).getD 6 EF3.zero := by
    have hsub := packedBound_sub_bias_P_unpack 36 (by decide) (by omega) hsB h3x6B
    have hmul : unpack17EF3 (x6 * 3) = EF3.scale (unpack17EF3 x6) 3 :=
      packedBound_mul_nat_unpack (c := 3) (by decide) (by decide) h6'
    rw [hDiag 6 (by decide)]; change unpack17EF3 (s - x6 * 3 + P_PACKED * Int.ofNat 36) = _
    rw [hsub, hmul, hsubNeg _ _ 3]
    have : MATRIX_DIAG_8.getD 6 0 = P - 3 := by decide
    rw [this]; rfl
  have hu7c : unpack17EF3 (s - x7 * 4 + P_PACKED * 48) =
      (miSpec #[unpack17EF3 x0, unpack17EF3 x1, unpack17EF3 x2, unpack17EF3 x3,
                unpack17EF3 x4, unpack17EF3 x5, unpack17EF3 x6, unpack17EF3 x7]).getD 7 EF3.zero := by
    have hsub := packedBound_sub_bias_P_unpack 48 (by decide) (by omega) hsB h4x7B
    have hmul : unpack17EF3 (x7 * 4) = EF3.scale (unpack17EF3 x7) 4 :=
      packedBound_mul_nat_unpack (c := 4) (by decide) (by decide) h7'
    rw [hDiag 7 (by decide)]; change unpack17EF3 (s - x7 * 4 + P_PACKED * Int.ofNat 48) = _
    rw [hsub, hmul, hsubNeg _ _ 4]
    have : MATRIX_DIAG_8.getD 7 0 = P - 4 := by decide
    rw [this]; rfl
  have hCanU : ∀ v : Int, unpack17EF3 (canon17Int v) = unpack17EF3 v := fun v =>
    unpack17EF3_pack17 _ (unpack17EF3_canonical v)
  have hCanB : ∀ v : Int, PackedBound PNat (canon17Int v) := fun v =>
    pack17_packedBound _ (unpack17EF3_canonical v)
  constructor
  · intro hMP
    have h0p := packedBound_mono hMP h0; have h1p := packedBound_mono hMP h1
    have h2p := packedBound_mono hMP h2; have h4p := packedBound_mono hMP h4
    have h6p := packedBound_mono hMP h6; have h7p := packedBound_mono hMP h7
    have hsP : PackedBound (8 * PNat) s := by
      have s1 := packedBound_add h0p h1p; have s2 := packedBound_add s1 h2p; have s3 := packedBound_add s2 h3
      have s4 := packedBound_add s3 h4p; have s5 := packedBound_add s4 h5; have s6 := packedBound_add s5 h6p
      exact packedBound_mono (by omega) (packedBound_add s6 h7p)
    have h2x0p : PackedBound (2 * PNat) (2 * x0) := by
      rw [Int.mul_comm]; exact packedBound_mono (by omega) (packedBound_mul_nat (by decide) (by decide : 2 ≤ 2) h0p)
    have h2x2p : PackedBound (2 * PNat) (2 * x2) := by
      rw [Int.mul_comm]; exact packedBound_mono (by omega) (packedBound_mul_nat (by decide) (by decide : 2 ≤ 2) h2p)
    have h3x4p : PackedBound (3 * PNat) (x4 * 3) :=
      packedBound_mono (by omega) (packedBound_mul_nat (by decide) (by decide : 3 ≤ 3) h4p)
    have h3x6p : PackedBound (3 * PNat) (x6 * 3) :=
      packedBound_mono (by omega) (packedBound_mul_nat (by decide) (by decide : 3 ≤ 3) h6p)
    have h4x7p : PackedBound (4 * PNat) (x7 * 4) :=
      packedBound_mono (by omega) (packedBound_mul_nat (by decide) (by decide : 4 ≤ 4) h7p)
    have h2PP : 2 * P_PACKED = P_PACKED * Int.ofNat 2 := Int.mul_comm 2 P_PACKED
    refine ⟨packedBound_isPack17 (by decide) hs3B, packedBound_isPack17 (by decide) hs5B, ?_⟩
    unfold p2IntMatRaw; dsimp only
    refine ⟨by rw [h2PP]; exact packedBound_mono (by omega) (packedBound_sub_bias_P 2 hsP h2x0p (by omega)),
            packedBound_mono (by omega) (packedBound_add hsP h1p),
            packedBound_mono (by omega) (packedBound_add hsP h2x2p),
            hCanB _, packedBound_mono (by omega) (packedBound_add hsP h3x4p), hCanB _,
            packedBound_mono (by omega) (packedBound_sub_bias_P 3 hsP h3x6p (by omega)),
            packedBound_mono (by omega) (packedBound_sub_bias_P 4 hsP h4x7p (by omega)),
            ?_, hu1, hu2, by rw [hCanU, hu3], hu4, by rw [hCanU, hu5], ?_, ?_⟩
    · have hsub := packedBound_sub_bias_P_unpack 2 (by decide) (by omega) hsP h2x0p
      have hmul : unpack17EF3 (2 * x0) = EF3.scale (unpack17EF3 x0) 2 := by
        rw [Int.mul_comm]; exact packedBound_mul_nat_unpack (c := 2) (by decide) (by decide) h0p
      rw [h2PP, hDiag 0 (by decide)]; change unpack17EF3 (s - 2 * x0 + P_PACKED * Int.ofNat 2) = _
      rw [hsub, hmul, hsubNeg _ _ 2]
      have : MATRIX_DIAG_8.getD 0 0 = P - 2 := by decide
      rw [this]; rfl
    · have hsub := packedBound_sub_bias_P_unpack 3 (by decide) (by omega) hsP h3x6p
      have hmul : unpack17EF3 (x6 * 3) = EF3.scale (unpack17EF3 x6) 3 :=
        packedBound_mul_nat_unpack (c := 3) (by decide) (by decide) h6p
      rw [hDiag 6 (by decide)]; change unpack17EF3 (s - x6 * 3 + P_PACKED * Int.ofNat 3) = _
      rw [hsub, hmul, hsubNeg _ _ 3]
      have : MATRIX_DIAG_8.getD 6 0 = P - 3 := by decide
      rw [this]; rfl
    · have hsub := packedBound_sub_bias_P_unpack 4 (by decide) (by omega) hsP h4x7p
      have hmul : unpack17EF3 (x7 * 4) = EF3.scale (unpack17EF3 x7) 4 :=
        packedBound_mul_nat_unpack (c := 4) (by decide) (by decide) h7p
      rw [hDiag 7 (by decide)]; change unpack17EF3 (s - x7 * 4 + P_PACKED * Int.ofNat 4) = _
      rw [hsub, hmul, hsubNeg _ _ 4]
      have : MATRIX_DIAG_8.getD 7 0 = P - 4 := by decide
      rw [this]; rfl
  · refine ⟨packedBound_isPack17 (by decide) (packedBound_sub_bias_P 24 hsB h2x0B (by omega)),
            packedBound_isPack17 (by decide) (packedBound_add hsB h1'),
            packedBound_isPack17 (by decide) (packedBound_add hsB h2x2B),
            packedBound_isPack17 (by decide) hs3B,
            packedBound_isPack17 (by decide) (packedBound_add hsB h3x4B),
            packedBound_isPack17 (by decide) hs5B,
            packedBound_isPack17 (by decide) (packedBound_sub_bias_P 36 hsB h3x6B (by omega)),
            packedBound_isPack17 (by decide) (packedBound_sub_bias_P 48 hsB h4x7B (by omega)), ?_⟩
    unfold p2IntMatCanon; dsimp only
    exact ⟨hCanB _, hCanB _, hCanB _, hCanB _, hCanB _, hCanB _, hCanB _, hCanB _,
           by rw [hCanU, hu0c], by rw [hCanU, hu1], by rw [hCanU, hu2], by rw [hCanU, hu3],
           by rw [hCanU, hu4], by rw [hCanU, hu5], by rw [hCanU, hu6c], by rw [hCanU, hu7c]⟩

/-!
================================================================================
## Part 4: VM Helpers & Step 2 (`ops 0..186`: Setup, Slot Selectors, S-boxes, `M_E⁻¹`)
================================================================================
-/

private theorem ip113 (i : Nat) (h : i < 776) : i < v2FnOps_113.size := by
  rw [v2FnOps_113_size]; exact h

private theorem rt_cost {c1 c2 : Nat} {st1 st2 : VmState} (h : RunsTo c1 st1 st2) (heq : c1 = c2) :
    RunsTo c2 st1 st2 := heq ▸ h

private theorem air_enc_0 : encodeScriptNum 0 = ByteArray.empty := rfl
private theorem air_enc_1 : encodeScriptNum (Int.ofNat 1) = ByteArray.mk #[0x01] :=
  encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_12 : encodeScriptNum (Int.ofNat 12) = ByteArray.mk #[0x0c] :=
  encodeScriptNum_of_pos_bytes 12 [0x0c] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_17 : encodeScriptNum (Int.ofNat 17) = ByteArray.mk #[0x11] :=
  encodeScriptNum_of_pos_bytes 17 [0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_18 : encodeScriptNum (Int.ofNat 18) = ByteArray.mk #[0x12] :=
  encodeScriptNum_of_pos_bytes 18 [0x12] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_19 : encodeScriptNum (Int.ofNat 19) = ByteArray.mk #[0x13] :=
  encodeScriptNum_of_pos_bytes 19 [0x13] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_20 : encodeScriptNum (Int.ofNat 20) = ByteArray.mk #[0x14] :=
  encodeScriptNum_of_pos_bytes 20 [0x14] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_21 : encodeScriptNum (Int.ofNat 21) = ByteArray.mk #[0x15] :=
  encodeScriptNum_of_pos_bytes 21 [0x15] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_22 : encodeScriptNum (Int.ofNat 22) = ByteArray.mk #[0x16] :=
  encodeScriptNum_of_pos_bytes 22 [0x16] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_23 : encodeScriptNum (Int.ofNat 23) = ByteArray.mk #[0x17] :=
  encodeScriptNum_of_pos_bytes 23 [0x17] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_24 : encodeScriptNum (Int.ofNat 24) = ByteArray.mk #[0x18] :=
  encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_25 : encodeScriptNum (Int.ofNat 25) = ByteArray.mk #[0x19] :=
  encodeScriptNum_of_pos_bytes 25 [0x19] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_26 : encodeScriptNum (Int.ofNat 26) = ByteArray.mk #[0x1a] :=
  encodeScriptNum_of_pos_bytes 26 [0x1a] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_27 : encodeScriptNum (Int.ofNat 27) = ByteArray.mk #[0x1b] :=
  encodeScriptNum_of_pos_bytes 27 [0x1b] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_29 : encodeScriptNum (Int.ofNat 29) = ByteArray.mk #[0x1d] :=
  encodeScriptNum_of_pos_bytes 29 [0x1d] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_31 : encodeScriptNum (Int.ofNat 31) = ByteArray.mk #[0x1f] :=
  encodeScriptNum_of_pos_bytes 31 [0x1f] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_32 : encodeScriptNum (Int.ofNat 32) = ByteArray.mk #[0x20] :=
  encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_33 : encodeScriptNum (Int.ofNat 33) = ByteArray.mk #[0x21] :=
  encodeScriptNum_of_pos_bytes 33 [0x21] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_48 : encodeScriptNum (Int.ofNat 48) = ByteArray.mk #[0x30] :=
  encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_72 : encodeScriptNum (Int.ofNat 72) = ByteArray.mk #[0x48] :=
  encodeScriptNum_of_pos_bytes 72 [0x48] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_96 : encodeScriptNum (Int.ofNat 96) = ByteArray.mk #[0x60] :=
  encodeScriptNum_of_pos_bytes 96 [0x60] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_120 : encodeScriptNum (Int.ofNat 120) = ByteArray.mk #[0x78] :=
  encodeScriptNum_of_pos_bytes 120 [0x78] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_384 : encodeScriptNum (Int.ofNat 384) = ByteArray.mk #[0x80, 0x01] :=
  encodeScriptNum_of_pos_bytes 384 [0x80, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_528 : encodeScriptNum (Int.ofNat 528) = ByteArray.mk #[0x10, 0x02] :=
  encodeScriptNum_of_pos_bytes 528 [0x10, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_576 : encodeScriptNum (Int.ofNat 576) = ByteArray.mk #[0x40, 0x02] :=
  encodeScriptNum_of_pos_bytes 576 [0x40, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_672 : encodeScriptNum (Int.ofNat 672) = ByteArray.mk #[0xa0, 0x02] :=
  encodeScriptNum_of_pos_bytes 672 [0xa0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_696 : encodeScriptNum (Int.ofNat 696) = ByteArray.mk #[0xb8, 0x02] :=
  encodeScriptNum_of_pos_bytes 696 [0xb8, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem air_enc_720 : encodeScriptNum (Int.ofNat 720) = ByteArray.mk #[0xd0, 0x02] :=
  encodeScriptNum_of_pos_bytes 720 [0xd0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem air_toBool_0 : toBool (encodeScriptNum 0) = false := by rw [air_enc_0]; decide
private theorem air_toBool_1 : toBool (encodeScriptNum 1) = true := by
  change toBool (encodeScriptNum (Int.ofNat 1)) = true; rw [air_enc_1]; decide

private theorem air_ba_eq_empty_of_size_zero (bs : ByteArray) (h : bs.size = 0) :
    bs = ByteArray.empty := by
  apply ba_ext; apply Array.toList_inj.mp
  change bs.data.toList = []
  exact List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact h)

private theorem air_ba_extract_extract (bs : ByteArray) (a b c d : Nat)
    (hab : a ≤ b) (hb : b ≤ bs.size) (hcd : c ≤ d) (hd : d ≤ b - a) :
    (bs.extract a b).extract c d = bs.extract (a + c) (a + d) := by
  apply ba_ext
  have hsz1 : (bs.extract a b).size = b - a := by rw [ba_size_extract bs a b hab, Nat.min_eq_left hb]
  rw [ba_data_extract _ c d hcd, ba_data_extract bs a b hab, ba_data_extract bs (a + c) (a + d) (by omega)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_take, List.drop_drop,
             List.take_take]
  rw [show min (d - c) (b - a - c) = d - c by omega,
      show a + d - (a + c) = d - c by omega,
      Nat.add_comm a c]

private theorem air_ba_extract_size (bs : ByteArray) (a b : Nat) (hab : a ≤ b) (hb : b ≤ bs.size) :
    (bs.extract a b).size = b - a := by
  rw [ba_size_extract bs a b hab, Nat.min_eq_left hb]

private theorem air_ba_append_empty_left (bs : ByteArray) : ByteArray.empty ++ bs = bs := by
  apply ba_ext; rw [ba_data_append]; exact Array.empty_append

private theorem air_ba_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ba_ext; simp only [ba_data_append, Array.append_assoc]

private theorem air_ba_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  change (a ++ b).data.size = a.data.size + b.data.size
  rw [ba_data_append, Array.size_append]

private theorem air_ba_extract_append_left (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  apply ba_ext
  rw [ba_data_extract _ 0 a.size (Nat.zero_le _), ba_data_append]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero,
             Array.toList_append]
  have ha : a.size = a.data.toList.length := rfl
  rw [ha, List.take_left]

private theorem air_ba_extract_append_right (a b : ByteArray) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  apply ba_ext
  have hsz : (a ++ b).size = a.size + b.size := air_ba_size_append a b
  rw [ba_data_extract _ a.size (a ++ b).size (by omega), ba_data_append]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, Array.toList_append, hsz]
  have ha : a.size = a.data.toList.length := rfl
  have hb : b.size = b.data.toList.length := rfl
  rw [show a.size + b.size - a.size = b.size by omega, ha, List.drop_left, hb, List.take_length]

private theorem air_ba_extract_append_mid (a b c : ByteArray) :
    (a ++ (b ++ c)).extract a.size (a.size + b.size) = b := by
  apply ba_ext
  rw [ba_data_extract _ a.size (a.size + b.size) (by omega), ba_data_append, ba_data_append]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, Array.toList_append]
  have ha : a.size = a.data.toList.length := rfl
  have hb : b.size = b.data.toList.length := rfl
  rw [show a.size + b.size - a.size = b.size by omega, ha, List.drop_left, hb, List.take_left]

private theorem air_list_range_succ_eq (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ m ihm =>
    have hL : List.range (m + 1 + 1) = List.range (m + 1) ++ [m + 1] := List.range_succ
    have hR : (List.range (m + 1)).map (· + 1) = (List.range m).map (· + 1) ++ [m + 1] := by
      rw [List.range_succ, List.map_append]; rfl
    rw [hL, hR, ihm]; rfl

private theorem air_concatBytes_chunks24 (bs : ByteArray) (off k : Nat) (hsz : off + 24 * k ≤ bs.size) :
    bs.extract off (off + 24 * k) =
      concatBytes ((List.range k).map (fun i => bs.extract (off + 24 * i) (off + 24 * (i + 1)))) := by
  induction k generalizing off with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil, concatBytes]
    exact air_ba_eq_empty_of_size_zero _ (by rw [air_ba_extract_size bs off off (Nat.le_refl _) (by omega)]; omega)
  | succ k ih =>
    rw [air_list_range_succ_eq k, List.map_cons, List.map_map]
    simp only [Nat.mul_zero, Nat.add_zero, concatBytes, Function.comp_def]
    have hmap : (List.range k).map (fun i => bs.extract (off + 24 * (i + 1)) (off + 24 * (i + 1 + 1))) =
                (List.range k).map (fun i => bs.extract (off + 24 + 24 * i) (off + 24 + 24 * (i + 1))) := by
      apply List.map_congr_left; intro i _; congr 1 <;> omega
    rw [hmap, ← ih (off + 24) (by omega)]
    apply ba_ext
    rw [ba_data_append, ba_data_extract bs off (off + 24 * (k + 1)) (by omega),
        ba_data_extract bs off (off + 24) (by omega),
        ba_data_extract bs (off + 24) (off + 24 + 24 * k) (by omega)]
    apply Array.toList_inj.mp
    simp only [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop]
    rw [show off + 24 - off = 24 by omega,
        show off + 24 + 24 * k - (off + 24) = 24 * k by omega,
        show off + 24 * (k + 1) - off = 24 + 24 * k by omega]
    have hdrop : bs.data.toList.drop (off + 24) = (bs.data.toList.drop off).drop 24 := by
      rw [List.drop_drop, Nat.add_comm]
    rw [hdrop, List.take_add]

private theorem air_extract8_encodeNatFixed17 (n : Nat) (hn : n < 256 ^ 8) :
    (ByteArray.mk (encodeNatFixed 17 n).toArray).extract 0 8 =
      ByteArray.mk (encodeNatFixed 8 n).toArray := by
  have h17 : encodeNatFixed 17 n = encodeNatFixed 8 n ++ encodeNatFixed 9 0 := by
    simpa using encodeNatFixed_add 8 9 n 0 hn
  have hlen8 : (encodeNatFixed 8 n).length = 8 := encodeNatFixed_length 8 n
  apply ba_ext
  rw [ba_data_extract _ 0 8 (by decide)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.toList_toArray,
             List.drop_zero, Nat.sub_zero, h17]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- Inline 21-op `pk17 -> 24B` conversion at `ops 121..142` inside Loop 2. -/
private theorem air_pk17To24 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (a : EF3) (ha : a.canonical)
    (rest alt : List ByteArray) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true) :
    RunsTo 21
      { ops := v2FnOps_113, ip := 121, codeSep := cs,
        stack := encodeScriptNum (pack17 a) :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 142, codeSep := cs,
        stack := encodeEF3_24 a :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have h0lt : a.c0.toNat < 256 ^ 8 := fpCanon_toNat_lt_256_8 a.c0 ha.1
  have h1lt : a.c1.toNat < 256 ^ 8 := fpCanon_toNat_lt_256_8 a.c1 ha.2.1
  have h2lt : a.c2.toNat < 256 ^ 8 := fpCanon_toNat_lt_256_8 a.c2 ha.2.2
  have h256 : 256 ^ 8 < 128 * 256 ^ 16 := by decide
  have hpkEq : pack17 a = Int.ofNat (a.c0.toNat + 256 ^ 17 * (a.c1.toNat + 256 ^ 17 * a.c2.toNat)) := by
    have ⟨x0, x1, x2, _, _, _, hx⟩ := pack17_packedBound a ha
    have hB : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
    unfold pack17
    rw [hB, hB2, ← ofNat_toNat_eq ha.1.1, ← ofNat_toNat_eq ha.2.1.1, ← ofNat_toNat_eq ha.2.2.1]
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
    have hnat : ∀ B : Nat, a.c0.toNat + a.c1.toNat * B + a.c2.toNat * (B * B) =
        a.c0.toNat + B * (a.c1.toNat + B * a.c2.toNat) := fun B => by
      simp only [Nat.mul_add, Nat.mul_assoc]
      rw [Nat.mul_comm a.c1.toNat B, Nat.mul_comm a.c2.toNat (B * B), Nat.mul_assoc]; omega
    exact congrArg Int.ofNat (hnat (256 ^ 17))
  have hpref : ∀ k : Nat, (hk : k < 6) → v2FnOps_113[121 + k]'(by rw [v2FnOps_113_size]; omega) = split51PrefixOps[k]'hk := by
    intro k hk
    match k, hk with
    | 0, _ => exact op113_c6 0 (by decide)
    | 1, _ => exact op113_c6 1 (by decide)
    | 2, _ => exact op113_c6 2 (by decide)
    | 3, _ => exact op113_c6 3 (by decide)
    | 4, _ => exact op113_c6 4 (by decide)
    | 5, _ => exact op113_c6 5 (by decide)
  have hPre := run_split51_prefix v2FnOps_113 121 (by rw [v2FnOps_113_size]; decide) hpref
    { ops := v2FnOps_113, ip := 121, codeSep := cs,
      stack := encodeScriptNum (pack17 a) :: rest, altStack := alt,
      controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    a.c0.toNat a.c1.toNat a.c2.toNat rest (by omega) (by omega) (by omega)
    rfl hcfg hact rfl rfl (by rw [hpkEq])
  have hSz17 : ∀ n : Nat, (ByteArray.mk (encodeNatFixed 17 n).toArray).size = 17 := fun n => by
    change (encodeNatFixed 17 n).toArray.size = 17
    rw [List.size_toArray, encodeNatFixed_length]
  have hPost : RunsTo 15
      { ops := v2FnOps_113, ip := 127, codeSep := cs,
        stack := ByteArray.mk (encodeNatFixed 17 a.c2.toNat).toArray ::
                 ByteArray.mk (encodeNatFixed 17 a.c1.toNat).toArray ::
                 ByteArray.mk (encodeNatFixed 17 a.c0.toNat).toArray :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 142, codeSep := cs,
        stack := encodeEF3_24 a :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))) (by decide)
    apply rt_smallInt 8 hact (ip113 127 (by decide)) (op113_c6 6 (by decide))
    apply rt_split hcfg hact (ip113 128 (by decide)) (op113_c6 7 (by decide)) (fitsNum_small 8 (by decide)) (by rw [hSz17]; decide)
    rw [air_extract8_encodeNatFixed17 a.c2.toNat h2lt]
    apply rt_drop hact (ip113 129 (by decide)) (op113_c6 8 (by decide))
    apply rt_toAlt hact (ip113 130 (by decide)) (op113_c6 9 (by decide))
    apply rt_smallInt 8 hact (ip113 131 (by decide)) (op113_c6 10 (by decide))
    apply rt_split hcfg hact (ip113 132 (by decide)) (op113_c6 11 (by decide)) (fitsNum_small 8 (by decide)) (by rw [hSz17]; decide)
    rw [air_extract8_encodeNatFixed17 a.c1.toNat h1lt]
    apply rt_drop hact (ip113 133 (by decide)) (op113_c6 12 (by decide))
    apply rt_toAlt hact (ip113 134 (by decide)) (op113_c6 13 (by decide))
    apply rt_smallInt 8 hact (ip113 135 (by decide)) (op113_c6 14 (by decide))
    apply rt_split hcfg hact (ip113 136 (by decide)) (op113_c6 15 (by decide)) (fitsNum_small 8 (by decide)) (by rw [hSz17]; decide)
    rw [air_extract8_encodeNatFixed17 a.c0.toNat h0lt]
    apply rt_drop hact (ip113 137 (by decide)) (op113_c6 16 (by decide))
    apply rt_fromAlt hact (ip113 138 (by decide)) (op113_c6 17 (by decide))
    apply rt_cat hcfg hact (ip113 139 (by decide)) (op113_c6 18 (by decide))
      (by change (encodeFp8 a.c0 ++ encodeFp8 a.c1).size ≤ 10000; rw [air_ba_size_append, encodeFp8_size, encodeFp8_size]; decide)
    apply rt_fromAlt hact (ip113 140 (by decide)) (op113_c6 19 (by decide))
    apply rt_cat hcfg hact (ip113 141 (by decide)) (op113_c6 20 (by decide))
      (by change (encodeFp8 a.c0 ++ encodeFp8 a.c1 ++ encodeFp8 a.c2).size ≤ 10000
          rw [air_ba_size_append, air_ba_size_append, encodeFp8_size, encodeFp8_size, encodeFp8_size]; decide)
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans hPre hPost)

/-- **Phase 0 Setup (`ops 0..20`, cost 459):** packs `alpha`, computes `colsk alpha = (A0, A1, A2)`,
    and expands `r[5..6]` into `s0, s1, s2` via `EXPAND_EQ` (`fn 51`). -/
private theorem air_phase_setup (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat)
    (r col nxt nf : ByteArray) (alpha : EF3) (rest alt : List ByteArray)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (halpha : alpha.canonical) (hrSz : r.size = 168)
    (hr5C : (decodeEF3_24 (r.extract 120 144)).canonical)
    (hr6C : (decodeEF3_24 (r.extract 144 168)).canonical) :
    ∃ s2 s1 s0 : Int,
      PackedBound (3 * PNat) s0 ∧ PackedBound PNat s1 ∧ PackedBound (2 * PNat) s2 ∧
      unpack17EF3 s0 = EF3.mul (EF3.oneMinus (decodeEF3_24 (r.extract 120 144)))
                               (EF3.oneMinus (decodeEF3_24 (r.extract 144 168))) ∧
      unpack17EF3 s1 = EF3.mul (decodeEF3_24 (r.extract 120 144))
                               (EF3.oneMinus (decodeEF3_24 (r.extract 144 168))) ∧
      unpack17EF3 s2 = EF3.mul (EF3.oneMinus (decodeEF3_24 (r.extract 120 144)))
                               (decodeEF3_24 (r.extract 144 168)) ∧
      RunsTo 459
        { ops := v2FnOps_113, ip := 0, codeSep := cs,
          stack := encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 ::
                   nf :: nxt :: col :: r :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_113, ip := 20, codeSep := cs,
          stack := encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                   encodeScriptNum (colsk alpha).1 :: encodeEF3_24 alpha ::
                   nf :: nxt :: col :: r :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk18 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x12]) = some v2FnBody_18 from rfl)
  have hlk2 := v2FnLookup_of_hasTable htbl v2FnLookup_2
  have hlk23 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x17]) = some v2FnBody_23 from rfl)
  have hlk51 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x33]) = some v2FnBody_51 from rfl)
  let r56 := r.extract 120 168
  have hr56Sz : r56.size = 48 := by rw [air_ba_extract_size r 120 168 (by decide) (by omega)]
  have hr56Ex0 : r56.extract 0 24 = r.extract 120 144 := by
    exact air_ba_extract_extract r 120 168 0 24 (by decide) (by omega) (by decide) (by decide)
  have hr56Ex1 : r56.extract 24 48 = r.extract 144 168 := by
    exact air_ba_extract_extract r 120 168 24 48 (by decide) (by omega) (by decide) (by decide)
  have hr56Canon : ∀ i < 2, (decodeEF3_24 (r56.extract (24 * i) (24 * (i + 1)))).canonical := by
    intro i hi
    match i, hi with
    | 0, _ => simpa [hr56Ex0] using hr5C
    | 1, _ => simpa [hr56Ex1] using hr6C
  have hdecList : decodeEF3List r56 2 = [decodeEF3_24 (r.extract 120 144), decodeEF3_24 (r.extract 144 168)] := by
    simp only [decodeEF3List, List.nil_append, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
    change [decodeEF3_24 (r56.extract 0 24), decodeEF3_24 (r56.extract 24 48)] = _
    rw [hr56Ex0, hr56Ex1]
  have ⟨s3, s2, s1, s0, hexp, hb0, hb1, hb2, hu0, hu1, hu2⟩ :=
    expandEqSpec_k2 (decodeEF3_24 (r.extract 120 144)) (decodeEF3_24 (r.extract 144 168)) hr5C hr6C
  refine ⟨s2, s1, s0, hb0, hb1, hb2, hu0, hu1, hu2, ?_⟩
  apply rt_cost
  · apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (ip113 0 (by decide)) (op113_c0 0 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_v2_fn18_DUP3_TOP hact (ip113 1 (by decide)) (op113_c0 1 (by decide)) hlk18 decode_v2FnBody_18
      ⟨hcfg, rfl, rfl, rfl, _, _, _, _, rfl, rfl⟩
    apply rt_smallInt 2 hact (ip113 2 (by decide)) (op113_c0 2 (by decide))
    apply rt_invoke cert_v2_fn2_PK_EF hact (ip113 3 (by decide)) (op113_c0 3 (by decide)) hlk2 decode_v2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, alpha, _, halpha, rfl, rfl⟩
    apply rt_smallInt 3 hact (ip113 4 (by decide)) (op113_c0 4 (by decide))
    apply rt_roll hcfg hact (ip113 5 (by decide)) (op113_c0 5 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 3 hact (ip113 6 (by decide)) (op113_c0 6 (by decide))
    apply rt_roll hcfg hact (ip113 7 (by decide)) (op113_c0 7 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 3 hact (ip113 8 (by decide)) (op113_c0 8 (by decide))
    apply rt_roll hcfg hact (ip113 9 (by decide)) (op113_c0 9 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x17]) hcfg hact (ip113 10 (by decide)) (op113_c0 10 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_v2_fn23_COLSK hact (ip113 11 (by decide)) (op113_c0 11 (by decide)) hlk23 decode_v2FnBody_23
      ⟨hcfg, htbl, rfl, rfl, rfl, alpha, _, halpha, rfl, rfl⟩
    apply rt_smallInt 7 hact (ip113 12 (by decide)) (op113_c0 12 (by decide))
    apply rt_pick hcfg hact (ip113 13 (by decide)) (op113_c0 13 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x78]) hcfg hact (ip113 14 (by decide)) (op113_c0 14 (by decide)) (by decide) (by decide)
    rw [← air_enc_120]
    apply rt_split hcfg hact (ip113 15 (by decide)) (op113_c0 15 (by decide)) (fitsNum_small 120 (by decide)) (by omega)
    apply rt_nip hact (ip113 16 (by decide)) (op113_c0 16 (by decide))
    rw [hrSz]
    apply rt_push (.direct 1) (ByteArray.mk #[0x33]) hcfg hact (ip113 17 (by decide)) (op113_c0 17 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_v2_fn51_EXPAND_EQ hact (ip113 18 (by decide)) (op113_c0 18 (by decide)) hlk51 decode_v2FnBody_51
      ⟨hcfg, htbl, rfl, rfl, 2, r56, _, by decide, by decide, hr56Sz, hr56Canon, rfl, rfl, rfl⟩
    rw [hdecList, hexp]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    apply rt_drop hact (ip113 19 (by decide)) (op113_c0 19 (by decide))
    exact runsTo_refl _
  · decide

private theorem list_foldl_congr {α β : Type} (f g : β → α → β) (l : List α) (a : β)
    (h : ∀ x ∈ l, ∀ y, f y x = g y x) : l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp) a]
    exact ih _ (fun y hy => h y (by simp [hy]))

/-- Loop 1 (`ops 32..45`, 4 iterations, cost `110 * k`): multiplies `acc` by `∏_{i < k} (1 - chunk[i])`. -/
private theorem air_ssl_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat)
    (k : Nat) (hk : 1 ≤ k) (hkMax : k ≤ 16) :
    ∀ (buf : ByteArray) (acc : EF3) (rest alt : List ByteArray)
      (ctrl : List ControlEntry), executionIsActive ctrl = true →
      buf.size = 24 * k → acc.canonical →
      (∀ i < k, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) →
      let res := (List.range k).foldl (fun a i => EF3.mul a (EF3.oneMinus (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))))) acc
      RunsTo (110 * k)
        { ops := v2FnOps_113, ip := 32, codeSep := cs,
          stack := buf :: encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: rest,
          altStack := alt, controlStack := .loop 31 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_113, ip := 45, codeSep := cs,
          stack := ByteArray.empty :: encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest,
          altStack := alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk12 := v2FnLookup_of_hasTable htbl v2FnLookup_12
  have hlk24 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x18]) = some v2FnBody_24 from rfl)
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  induction k with
  | zero => omega
  | succ m ih =>
    intro buf acc rest alt ctrl hact hsz hacc hcan
    have hactL : executionIsActive (.loop 31 false :: ctrl) = true := by simp [executionIsActive, hact]
    let head := buf.extract 0 24
    let tail := buf.extract 24 buf.size
    let headEF := decodeEF3_24 head
    let acc' := EF3.mul acc (EF3.sub EF3.one headEF)
    have hheadSz : head.size = 24 := air_ba_extract_size buf 0 24 (by decide) (by omega)
    have hheadC : headEF.canonical := by simpa [headEF, head] using hcan 0 (by omega)
    have htailSz : tail.size = 24 * m := by rw [air_ba_extract_size buf 24 buf.size (by omega) (Nat.le_refl _), hsz]; omega
    have hstep : RunsTo 109
        { ops := v2FnOps_113, ip := 32, codeSep := cs,
          stack := buf :: encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: rest,
          altStack := alt, controlStack := .loop 31 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_113, ip := 44, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat tail.data.size) == 0 then 1 else 0) ::
                   tail :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest,
          altStack := alt, controlStack := .loop 31 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + (1 + 0)))))))))))) (by decide)
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hactL (ip113 32 (by decide)) (op113_c1 12 (by decide)) (by decide) (by decide)
      rw [← encodeScriptNum_24]
      apply rt_split hcfg hactL (ip113 33 (by decide)) (op113_c1 13 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
      apply rt_toAlt hactL (ip113 34 (by decide)) (op113_c1 14 (by decide))
      apply rt_smallInt 12 hactL (ip113 35 (by decide)) (op113_c1 15 (by decide))
      apply rt_invoke cert_v2_fn12_UNPF_FAST hactL (ip113 36 (by decide)) (op113_c1 16 (by decide)) hlk12 decode_v2FnBody_12
        ⟨hcfg, htbl, rfl, rfl, rfl, head, _, hheadSz, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hactL (ip113 37 (by decide)) (op113_c1 17 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn24_ONE_M hactL (ip113 38 (by decide)) (op113_c1 18 (by decide)) hlk24 decode_v2FnBody_24
        ⟨hcfg, htbl, rfl, rfl, rfl, headEF, _, hheadC, rfl, rfl⟩
      apply rt_push .op0 ByteArray.empty hcfg hactL (ip113 39 (by decide)) (op113_c1 19 (by decide)) (by decide) (by decide)
      rw [← air_enc_0]
      apply rt_invoke cert_v2_fn0_MULE hactL (ip113 40 (by decide)) (op113_c1 20 (by decide)) hlk0 decode_v2FnBody_0
        ⟨hcfg, htbl, rfl, rfl, rfl, acc, EF3.sub EF3.one headEF, rest, hacc, EF3.sub_canonical _ _, rfl, rfl⟩
      apply rt_fromAlt hactL (ip113 41 (by decide)) (op113_c1 21 (by decide))
      apply rt_size hactL (ip113 42 (by decide)) (op113_c1 22 (by decide))
      apply rt_not hcfg hactL (ip113 43 (by decide)) (op113_c1 23 (by decide))
        (fitsNum_small tail.data.size (by have : tail.data.size = 24 * m := htailSz; omega))
      exact runsTo_refl _
    have hfold : (List.range (m + 1)).foldl
        (fun a i => EF3.mul a (EF3.oneMinus (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))))) acc =
        (List.range m).foldl
        (fun a i => EF3.mul a (EF3.oneMinus (decodeEF3_24 (tail.extract (24 * i) (24 * (i + 1)))))) acc' := by
      rw [air_list_range_succ_eq m, List.foldl_cons, List.foldl_map]
      simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
      apply list_foldl_congr _ _ (List.range m) acc'
      intro j hj y
      have hjm : j < m := List.mem_range.mp hj
      have hex : tail.extract (24 * j) (24 * (j + 1)) = buf.extract (24 * (j + 1)) (24 * (j + 1 + 1)) := by
        have h := air_ba_extract_extract buf 24 buf.size (24 * j) (24 * (j + 1)) (by omega) (Nat.le_refl _) (by omega) (by omega)
        rw [show 24 + 24 * j = 24 * (j + 1) by omega, show 24 + 24 * (j + 1) = 24 * (j + 1 + 1) by omega] at h
        exact h
      rw [hex]
    match m with
    | 0 =>
      have htailEmpty : tail = ByteArray.empty := air_ba_eq_empty_of_size_zero tail (by omega)
      have hnot1 : (if (Int.ofNat tail.data.size) == 0 then (1 : Int) else 0) = 1 := by
        have : tail.data.size = 0 := htailSz
        rw [this]; rfl
      rw [hnot1, htailEmpty] at hstep
      have hexit : RunsTo 1
          { ops := v2FnOps_113, ip := 44, codeSep := cs,
            stack := encodeScriptNum 1 :: ByteArray.empty :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest,
            altStack := alt, controlStack := .loop 31 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_113, ip := 45, codeSep := cs,
            stack := ByteArray.empty :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest,
            altStack := alt, controlStack := ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        runsTo_until_exit _ 31 ctrl (encodeScriptNum 1) _ rfl hact (ip113 44 (by decide)) (op113_c1 24 (by decide)) rfl rfl air_toBool_1
      dsimp only; rw [hfold]; simp only [List.range_zero, List.foldl_nil]
      exact rt_cast_cost (by decide) (runsTo_trans hstep hexit)
    | m' + 1 =>
      have hnot0 : (if (Int.ofNat tail.data.size) == 0 then (1 : Int) else 0) = 0 := by
        have hpos : tail.data.size ≠ 0 := by change tail.size ≠ 0; omega
        have : (Int.ofNat tail.data.size == 0) = false := by
          cases hszd : tail.data.size with
          | zero => exact absurd hszd hpos
          | succ _ => rfl
        rw [this]; rfl
      rw [hnot0] at hstep
      have hcont : RunsTo 1
          { ops := v2FnOps_113, ip := 44, codeSep := cs,
            stack := encodeScriptNum 0 :: tail :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest,
            altStack := alt, controlStack := .loop 31 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_113, ip := 32, codeSep := cs,
            stack := tail :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest,
            altStack := alt, controlStack := .loop 31 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        runsTo_until_continue _ 31 ctrl (encodeScriptNum 0) _ rfl hact (ip113 44 (by decide)) (op113_c1 24 (by decide)) rfl rfl air_toBool_0
      have htailCan : ∀ i < m' + 1, (decodeEF3_24 (tail.extract (24 * i) (24 * (i + 1)))).canonical := by
        intro i hi
        have hex : tail.extract (24 * i) (24 * (i + 1)) = buf.extract (24 * (i + 1)) (24 * (i + 1 + 1)) := by
          have h := air_ba_extract_extract buf 24 buf.size (24 * i) (24 * (i + 1)) (by omega) (Nat.le_refl _) (by omega) (by omega)
          rw [show 24 + 24 * i = 24 * (i + 1) by omega, show 24 + 24 * (i + 1) = 24 * (i + 1 + 1) by omega] at h
          exact h
        rw [hex]; exact hcan (i + 1) (by omega)
      have hrec := ih (by omega) (by omega) tail acc' rest alt ctrl hact htailSz (EF3.mul_canonical _ _) htailCan
      dsimp only at hrec ⊢; rw [hfold]
      exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hstep hcont) hrec)

/-- **Phase 0 Slot Selectors `ssl` (`ops 20..80`, cost 744):** computes
    `ssl = encodeEF3_24 isSlot0 ++ encodeEF3_24 isSlot1 ++ encodeEF3_24 notSlot0` (72 B). -/
private theorem air_phase_ssl (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat)
    (s2 s1 s0 a2 a1 a0 al nf nxt col r : ByteArray) (rest alt : List ByteArray)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (hrSz : r.size = 168)
    (hrCanon : ∀ i < 5, (decodeEF3_24 (r.extract (24 * i) (24 * (i + 1)))).canonical) :
    let r0 := decodeEF3_24 (r.extract 0 24)
    let r1 := decodeEF3_24 (r.extract 24 48)
    let r2 := decodeEF3_24 (r.extract 48 72)
    let r3 := decodeEF3_24 (r.extract 72 96)
    let r4 := decodeEF3_24 (r.extract 96 120)
    let tail0 := EF3.mul (EF3.mul (EF3.mul (EF3.mul EF3.one (EF3.oneMinus r1)) (EF3.oneMinus r2)) (EF3.oneMinus r3)) (EF3.oneMinus r4)
    let isSlot0 := EF3.mul tail0 (EF3.oneMinus r0)
    let isSlot1 := EF3.mul r0 tail0
    let notSlot0 := EF3.oneMinus isSlot0
    let ssl := encodeEF3_24 isSlot0 ++ (encodeEF3_24 isSlot1 ++ encodeEF3_24 notSlot0)
    RunsTo 744
      { ops := v2FnOps_113, ip := 20, codeSep := cs,
        stack := s2 :: s1 :: s0 :: a2 :: a1 :: a0 :: al :: nf :: nxt :: col :: r :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 80, codeSep := cs,
        stack := ssl :: s2 :: s1 :: s0 :: a2 :: a1 :: a0 :: al :: nf :: nxt :: col :: r :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk3 := v2FnLookup_of_hasTable htbl v2FnLookup_3
  have hlk18 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x12]) = some v2FnBody_18 from rfl)
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hlk2 := v2FnLookup_of_hasTable htbl v2FnLookup_2
  have hlk24 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x18]) = some v2FnBody_24 from rfl)
  let base := s2 :: s1 :: s0 :: a2 :: a1 :: a0 :: al :: nf :: nxt :: col :: r :: rest
  let r14 := r.extract 24 120
  have hr14Sz : r14.size = 24 * 4 := air_ba_extract_size r 24 120 (by decide) (by omega)
  have hr14Ex : ∀ i < 4, r14.extract (24 * i) (24 * (i + 1)) = r.extract (24 * (i + 1)) (24 * (i + 2)) := by
    intro i hi
    have h := air_ba_extract_extract r 24 120 (24 * i) (24 * (i + 1)) (by decide) (by omega) (by omega) (by omega)
    rw [h]; congr 1 <;> omega
  have hr14C : ∀ i < 4, (decodeEF3_24 (r14.extract (24 * i) (24 * (i + 1)))).canonical := by
    intro i hi; rw [hr14Ex i hi]; exact hrCanon (i + 1) (by omega)
  have honeC : EF3.one.canonical := by unfold EF3.one EF3.canonical FpCanon P; decide
  have hPre : RunsTo 12
      { ops := v2FnOps_113, ip := 20, codeSep := cs, stack := base, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 32, codeSep := cs,
        stack := r14 :: encodeScriptNum EF3.one.c2 :: encodeScriptNum EF3.one.c1 :: encodeScriptNum EF3.one.c0 :: base,
        altStack := alt, controlStack := .loop 31 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_smallInt 1 hact (ip113 20 (by decide)) (op113_c1 0 (by decide))
      apply rt_push .op0 ByteArray.empty hcfg hact (ip113 21 (by decide)) (op113_c1 1 (by decide)) (by decide) (by decide)
      apply rt_push .op0 ByteArray.empty hcfg hact (ip113 22 (by decide)) (op113_c1 2 (by decide)) (by decide) (by decide)
      apply rt_smallInt 13 hact (ip113 23 (by decide)) (op113_c1 3 (by decide))
      apply rt_pick hcfg hact (ip113 24 (by decide)) (op113_c1 4 (by decide)) (fitsNum_small 13 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip113 25 (by decide)) (op113_c1 5 (by decide)) (by decide) (by decide)
      rw [← encodeScriptNum_24]
      apply rt_split hcfg hact (ip113 26 (by decide)) (op113_c1 6 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
      apply rt_nip hact (ip113 27 (by decide)) (op113_c1 7 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hact (ip113 28 (by decide)) (op113_c1 8 (by decide)) (by decide) (by decide)
      rw [← air_enc_96]
      apply rt_split hcfg hact (ip113 29 (by decide)) (op113_c1 9 (by decide)) (fitsNum_small 96 (by decide))
        (by rw [air_ba_extract_size r 24 r.size (by omega) (Nat.le_refl _)]; omega)
      apply rt_drop hact (ip113 30 (by decide)) (op113_c1 10 (by decide))
      rw [air_ba_extract_extract r 24 r.size 0 96 (by omega) (Nat.le_refl _) (by decide) (by omega)]
      exact runsTo_begin _ rfl hact (ip113 31 (by decide)) (op113_c1 11 (by decide))
    · decide
  have hLoop := air_ssl_loop tx idx cfg fn hcfg htbl cs 4 (by decide) (by decide) r14 EF3.one base alt ctrl hact hr14Sz honeC hr14C
  let r0 := decodeEF3_24 (r.extract 0 24)
  let r1 := decodeEF3_24 (r.extract 24 48)
  let r2 := decodeEF3_24 (r.extract 48 72)
  let r3 := decodeEF3_24 (r.extract 72 96)
  let r4 := decodeEF3_24 (r.extract 96 120)
  let tail0 := EF3.mul (EF3.mul (EF3.mul (EF3.mul EF3.one (EF3.oneMinus r1)) (EF3.oneMinus r2)) (EF3.oneMinus r3)) (EF3.oneMinus r4)
  have htailEq : (List.range 4).foldl (fun a i => EF3.mul a (EF3.oneMinus (decodeEF3_24 (r14.extract (24 * i) (24 * (i + 1)))))) EF3.one = tail0 := by
    have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
    rw [hr4]; simp only [List.foldl_cons, List.foldl_nil]
    rw [hr14Ex 0 (by decide), hr14Ex 1 (by decide), hr14Ex 2 (by decide), hr14Ex 3 (by decide)]
  dsimp only at hLoop; rw [htailEq] at hLoop
  have hr0C : r0.canonical := hrCanon 0 (by decide)
  have htailC : tail0.canonical := EF3.mul_canonical _ _
  let isSlot0 := EF3.mul tail0 (EF3.oneMinus r0)
  let isSlot1 := EF3.mul r0 tail0
  let notSlot0 := EF3.oneMinus isSlot0
  have hPost : RunsTo 292
      { ops := v2FnOps_113, ip := 45, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum tail0.c2 :: encodeScriptNum tail0.c1 :: encodeScriptNum tail0.c0 :: base,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 80, codeSep := cs,
        stack := (encodeEF3_24 isSlot0 ++ (encodeEF3_24 isSlot1 ++ encodeEF3_24 notSlot0)) :: base,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_drop hact (ip113 45 (by decide)) (op113_c1 25 (by decide))
      apply rt_smallInt 13 hact (ip113 46 (by decide)) (op113_c2 0 (by decide))
      apply rt_smallInt 3 hact (ip113 47 (by decide)) (op113_c2 1 (by decide))
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (ip113 48 (by decide)) (op113_c2 2 (by decide)) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 13, r, _, fitsNum_small 13 (by decide), rfl, by omega, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (ip113 49 (by decide)) (op113_c2 3 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn18_DUP3_TOP hact (ip113 50 (by decide)) (op113_c2 4 (by decide)) hlk18 decode_v2FnBody_18
        ⟨hcfg, rfl, rfl, rfl, _, _, _, _, rfl, rfl⟩
      apply rt_smallInt 8 hact (ip113 51 (by decide)) (op113_c2 5 (by decide))
      apply rt_pick hcfg hact (ip113 52 (by decide)) (op113_c2 6 (by decide)) (fitsNum_small 8 (by decide)) rfl
      apply rt_smallInt 8 hact (ip113 53 (by decide)) (op113_c2 7 (by decide))
      apply rt_pick hcfg hact (ip113 54 (by decide)) (op113_c2 8 (by decide)) (fitsNum_small 8 (by decide)) rfl
      apply rt_smallInt 8 hact (ip113 55 (by decide)) (op113_c2 9 (by decide))
      apply rt_pick hcfg hact (ip113 56 (by decide)) (op113_c2 10 (by decide)) (fitsNum_small 8 (by decide)) rfl
      apply rt_push .op0 ByteArray.empty hcfg hact (ip113 57 (by decide)) (op113_c2 11 (by decide)) (by decide) (by decide)
      rw [← air_enc_0]
      apply rt_invoke cert_v2_fn0_MULE hact (ip113 58 (by decide)) (op113_c2 12 (by decide)) hlk0 decode_v2FnBody_0
        ⟨hcfg, htbl, rfl, rfl, rfl, r0, tail0, _, hr0C, htailC, rfl, rfl⟩
      apply rt_smallInt 2 hact (ip113 59 (by decide)) (op113_c2 13 (by decide))
      apply rt_invoke cert_v2_fn2_PK_EF hact (ip113 60 (by decide)) (op113_c2 14 (by decide)) hlk2 decode_v2FnBody_2
        ⟨hcfg, rfl, rfl, rfl, isSlot1, _, EF3.mul_canonical _ _, rfl, rfl⟩
      apply rt_toAlt hact (ip113 61 (by decide)) (op113_c2 15 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip113 62 (by decide)) (op113_c2 16 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn24_ONE_M hact (ip113 63 (by decide)) (op113_c2 17 (by decide)) hlk24 decode_v2FnBody_24
        ⟨hcfg, htbl, rfl, rfl, rfl, r0, _, hr0C, rfl, rfl⟩
      apply rt_push .op0 ByteArray.empty hcfg hact (ip113 64 (by decide)) (op113_c2 18 (by decide)) (by decide) (by decide)
      rw [← air_enc_0]
      apply rt_invoke cert_v2_fn0_MULE hact (ip113 65 (by decide)) (op113_c2 19 (by decide)) hlk0 decode_v2FnBody_0
        ⟨hcfg, htbl, rfl, rfl, rfl, tail0, EF3.sub EF3.one r0, base, htailC, EF3.sub_canonical _ _, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (ip113 66 (by decide)) (op113_c2 20 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn18_DUP3_TOP hact (ip113 67 (by decide)) (op113_c2 21 (by decide)) hlk18 decode_v2FnBody_18
        ⟨hcfg, rfl, rfl, rfl, _, _, _, _, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip113 68 (by decide)) (op113_c2 22 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn24_ONE_M hact (ip113 69 (by decide)) (op113_c2 23 (by decide)) hlk24 decode_v2FnBody_24
        ⟨hcfg, htbl, rfl, rfl, rfl, isSlot0, _, EF3.mul_canonical _ _, rfl, rfl⟩
      apply rt_smallInt 2 hact (ip113 70 (by decide)) (op113_c2 24 (by decide))
      apply rt_invoke cert_v2_fn2_PK_EF hact (ip113 71 (by decide)) (op113_c2 25 (by decide)) hlk2 decode_v2FnBody_2
        ⟨hcfg, rfl, rfl, rfl, notSlot0, _, EF3.sub_canonical _ _, rfl, rfl⟩
      apply rt_toAlt hact (ip113 72 (by decide)) (op113_c2 26 (by decide))
      apply rt_smallInt 2 hact (ip113 73 (by decide)) (op113_c2 27 (by decide))
      apply rt_invoke cert_v2_fn2_PK_EF hact (ip113 74 (by decide)) (op113_c2 28 (by decide)) hlk2 decode_v2FnBody_2
        ⟨hcfg, rfl, rfl, rfl, isSlot0, _, EF3.mul_canonical _ _, rfl, rfl⟩
      apply rt_fromAlt hact (ip113 75 (by decide)) (op113_c2 29 (by decide))
      apply rt_fromAlt hact (ip113 76 (by decide)) (op113_c2 30 (by decide))
      apply rt_swap hact (ip113 77 (by decide)) (op113_c2 31 (by decide))
      apply rt_cat hcfg hact (ip113 78 (by decide)) (op113_c2 32 (by decide))
        (by change (encodeEF3_24 isSlot1 ++ encodeEF3_24 notSlot0).size ≤ 10000
            rw [air_ba_size_append, encodeEF3_24_size, encodeEF3_24_size]; decide)
      apply rt_cat hcfg hact (ip113 79 (by decide)) (op113_c2 33 (by decide))
        (by change (encodeEF3_24 isSlot0 ++ (encodeEF3_24 isSlot1 ++ encodeEF3_24 notSlot0)).size ≤ 10000
            rw [air_ba_size_append, air_ba_size_append, encodeEF3_24_size, encodeEF3_24_size, encodeEF3_24_size]; decide)
      exact runsTo_refl _
    · decide
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

/-- Single iteration (`ops 85..147`, cost 265 before `OP_UNTIL`) of Loop 2 (32 shared S-boxes). -/
private theorem air_sbox_iter (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat)
    (c : Nat) (hc : c < 32)
    (rcRem colRem ybAcc ssl : ByteArray) (s2 s1 s0 : Int) (rest alt : List ByteArray)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (hrcSz : 24 ≤ rcRem.size) (hrcSzMax : rcRem.size ≤ 768)
    (hrcHead : rcRem.extract 0 24 = v2RcPhaseBlob.extract (24 * c) (24 * (c + 1)))
    (hcolSz : 24 ≤ colRem.size) (hybSz : ybAcc.size ≤ 744)
    (hcolC : (decodeEF3_24 (colRem.extract 0 24)).canonical)
    (hs0B : PackedBound (3 * PNat) s0) (hs1B : PackedBound PNat s1) (hs2B : PackedBound (2 * PNat) s2) :
    let sel0 := unpack17EF3 s0
    let sel1 := unpack17EF3 s1
    let sel2 := unpack17EF3 s2
    let rc := EF3.add (EF3.add (EF3.scale sel2 (rcPhaseV2 2 c)) (EF3.scale sel1 (rcPhaseV2 1 c)))
                      (EF3.scale sel0 (rcPhaseV2 0 c))
    let yc := EF3.sbox7 (EF3.add rc (decodeEF3_24 (colRem.extract 0 24)))
    let rcRem' := rcRem.extract 24 rcRem.size
    let colRem' := colRem.extract 24 colRem.size
    RunsTo 265
      { ops := v2FnOps_113, ip := 85, codeSep := cs,
        stack := rcRem :: colRem :: ybAcc :: ssl :: encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 147, codeSep := cs,
        stack := encodeScriptNum (if (Int.ofNat rcRem'.data.size) == 0 then 1 else 0) ::
                 rcRem' :: colRem' :: (ybAcc ++ encodeEF3_24 yc) :: ssl ::
                 encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk7 := v2FnLookup_of_hasTable htbl v2FnLookup_7
  have hlk50 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x32]) = some v2FnBody_50 from rfl)
  have hlk6 := v2FnLookup_of_hasTable htbl v2FnLookup_6
  have hlk108 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x6c]) = some v2FnBody_108 from rfl)
  let rc24 := rcRem.extract 0 24
  let rcRem' := rcRem.extract 24 rcRem.size
  let col24 := colRem.extract 0 24
  let colRem' := colRem.extract 24 colRem.size
  have hrc24Sz : rc24.size = 24 := air_ba_extract_size rcRem 0 24 (by decide) hrcSz
  have hcol24Sz : col24.size = 24 := air_ba_extract_size colRem 0 24 (by decide) hcolSz
  have hrcHead' : rcRem.extract 0 24 = v2RcPhaseBlob.extract (24 * c) (24 * c + 24) := by
    rw [hrcHead, show 24 * (c + 1) = 24 * c + 24 by omega]
  have hLanes := v2RcPhaseBlob_decode_lanes c hc
  rw [← hrcHead'] at hLanes
  dsimp only at hLanes
  have hl0 := rcPhaseV2_canon 0 c (by decide) hc
  have hl1 := rcPhaseV2_canon 1 c (by decide) hc
  have hl2 := rcPhaseV2_canon 2 c (by decide) hc
  have hd0 : Int.ofNat (decodeNatLE (rc24.extract 0 8).data.toList) = rcPhaseV2 0 c := by
    change Int.ofNat (decodeNatLE ((rcRem.extract 0 24).extract 0 8).data.toList) = _
    rw [hLanes.1, ofNat_toNat_eq hl0.1]
  have hd1 : Int.ofNat (decodeNatLE (rc24.extract 8 16).data.toList) = rcPhaseV2 1 c := by
    change Int.ofNat (decodeNatLE ((rcRem.extract 0 24).extract 8 16).data.toList) = _
    rw [hLanes.2.1, ofNat_toNat_eq hl1.1]
  have hd2 : Int.ofNat (decodeNatLE (rc24.extract 16 24).data.toList) = rcPhaseV2 2 c := by
    change Int.ofNat (decodeNatLE ((rcRem.extract 0 24).extract 16 24).data.toList) = _
    rw [hLanes.2.2, ofNat_toNat_eq hl2.1]
  have hb0Sz : (rc24.extract 0 8).size = 8 := air_ba_extract_size rc24 0 8 (by decide) (by omega)
  have hb12Sz : (rc24.extract 8 24).size = 16 := air_ba_extract_size rc24 8 24 (by decide) (by omega)
  have hb1Eq : (rc24.extract 8 24).extract 0 8 = rc24.extract 8 16 :=
    air_ba_extract_extract rc24 8 24 0 8 (by decide) (by omega) (by decide) (by decide)
  have hb2Eq : (rc24.extract 8 24).extract 8 16 = rc24.extract 16 24 :=
    air_ba_extract_extract rc24 8 24 8 16 (by decide) (by omega) (by decide) (by decide)
  have hb1Sz : (rc24.extract 8 16).size = 8 := air_ba_extract_size rc24 8 16 (by decide) (by omega)
  have hb2Sz : (rc24.extract 16 24).size = 8 := air_ba_extract_size rc24 16 24 (by decide) (by omega)
  let r0n := decodeNatLE (rc24.extract 0 8).data.toList
  let r1n := decodeNatLE (rc24.extract 8 16).data.toList
  let r2n := decodeNatLE (rc24.extract 16 24).data.toList
  have hr0lt : r0n < PNat := Int.ofNat_lt.mp (by change Int.ofNat (decodeNatLE (rc24.extract 0 8).data.toList) < P; rw [hd0]; exact hl0.2)
  have hr1lt : r1n < PNat := Int.ofNat_lt.mp (by change Int.ofNat (decodeNatLE (rc24.extract 8 16).data.toList) < P; rw [hd1]; exact hl1.2)
  have hr2lt : r2n < PNat := Int.ofNat_lt.mp (by change Int.ofNat (decodeNatLE (rc24.extract 16 24).data.toList) < P; rw [hd2]; exact hl2.2)
  have hPN : 1 ≤ PNat := by decide
  have hm2B : PackedBound (2 * PNat * PNat) (Int.ofNat r2n * s2) := by
    rw [Int.mul_comm]
    exact packedBound_mono (by rw [Nat.mul_comm PNat (2 * PNat), Nat.mul_assoc]; omega)
      (packedBound_mul_nat hPN (by omega) hs2B)
  have hm1B : PackedBound (PNat * PNat) (Int.ofNat r1n * s1) := by
    rw [Int.mul_comm]
    exact packedBound_mul_nat hPN (by omega) hs1B
  have hm0B : PackedBound (3 * PNat * PNat) (Int.ofNat r0n * s0) := by
    rw [Int.mul_comm]
    exact packedBound_mono (by rw [Nat.mul_comm PNat (3 * PNat), Nat.mul_assoc]; omega)
      (packedBound_mul_nat hPN (by omega) hs0B)
  have ha21B : PackedBound (3 * PNat * PNat) (Int.ofNat r2n * s2 + Int.ofNat r1n * s1) :=
    packedBound_mono (by rw [Nat.mul_assoc 2 PNat PNat, Nat.mul_assoc 3 PNat PNat]; omega) (packedBound_add hm2B hm1B)
  have hrcB : PackedBound (6 * PNat * PNat) (Int.ofNat r2n * s2 + Int.ofNat r1n * s1 + Int.ofNat r0n * s0) :=
    packedBound_mono (by rw [Nat.mul_assoc 3 PNat PNat, Nat.mul_assoc 6 PNat PNat]; omega) (packedBound_add ha21B hm0B)
  have hcolB : PackedBound PNat (pack17 (decodeEF3_24 col24)) := pack17_packedBound _ hcolC
  have htotB : PackedBound (6 * PNat * PNat + PNat)
      (Int.ofNat r2n * s2 + Int.ofNat r1n * s1 + Int.ofNat r0n * s0 + pack17 (decodeEF3_24 col24)) :=
    packedBound_add hrcB hcolB
  have htotLim : 6 * PNat * PNat + PNat ≤ 128 * 256 ^ 16 := by decide
  have hUnpTot : unpack17EF3 (Int.ofNat r2n * s2 + Int.ofNat r1n * s1 + Int.ofNat r0n * s0 + pack17 (decodeEF3_24 col24)) =
      EF3.add (EF3.add (EF3.add (EF3.scale (unpack17EF3 s2) (rcPhaseV2 2 c))
                                (EF3.scale (unpack17EF3 s1) (rcPhaseV2 1 c)))
                       (EF3.scale (unpack17EF3 s0) (rcPhaseV2 0 c)))
              (decodeEF3_24 col24) := by
    have h2lim : r2n * (2 * PNat) ≤ 128 * 256 ^ 16 := by
      have h1 : r2n * (2 * PNat) ≤ PNat * (2 * PNat) := Nat.mul_le_mul_right _ (by omega)
      have h2 : PNat * (2 * PNat) ≤ 128 * 256 ^ 16 := by decide
      omega
    have h1lim : r1n * PNat ≤ 128 * 256 ^ 16 := by
      have h1 : r1n * PNat ≤ PNat * PNat := Nat.mul_le_mul_right _ (by omega)
      have h2 : PNat * PNat ≤ 128 * 256 ^ 16 := by decide
      omega
    have h0lim : r0n * (3 * PNat) ≤ 128 * 256 ^ 16 := by
      have h1 : r0n * (3 * PNat) ≤ PNat * (3 * PNat) := Nat.mul_le_mul_right _ (by omega)
      have h2 : PNat * (3 * PNat) ≤ 128 * 256 ^ 16 := by decide
      omega
    have hm2U : unpack17EF3 (Int.ofNat r2n * s2) = EF3.scale (unpack17EF3 s2) (rcPhaseV2 2 c) := by
      rw [Int.mul_comm, packedBound_mul_nat_unpack (by decide) h2lim hs2B]; exact congrArg (EF3.scale (unpack17EF3 s2)) hd2
    have hm1U : unpack17EF3 (Int.ofNat r1n * s1) = EF3.scale (unpack17EF3 s1) (rcPhaseV2 1 c) := by
      rw [Int.mul_comm, packedBound_mul_nat_unpack (by decide) h1lim hs1B]; exact congrArg (EF3.scale (unpack17EF3 s1)) hd1
    have hm0U : unpack17EF3 (Int.ofNat r0n * s0) = EF3.scale (unpack17EF3 s0) (rcPhaseV2 0 c) := by
      rw [Int.mul_comm, packedBound_mul_nat_unpack (by decide) h0lim hs0B]; exact congrArg (EF3.scale (unpack17EF3 s0)) hd0
    rw [packedBound_add_unpack htotLim hrcB hcolB,
        packedBound_add_unpack (by decide) ha21B hm0B,
        packedBound_add_unpack (by decide) hm2B hm1B,
        hm2U, hm1U, hm0U, unpack17EF3_pack17 _ hcolC]
  -- Split into Part A (ops 85..117, cost 63) + Part B (ops 117..147, cost 202)
  let tot := Int.ofNat r2n * s2 + Int.ofNat r1n * s1 + Int.ofNat r0n * s0 + pack17 (decodeEF3_24 col24)
  have hA : RunsTo 63
      { ops := v2FnOps_113, ip := 85, codeSep := cs,
        stack := rcRem :: colRem :: ybAcc :: ssl :: encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 117, codeSep := cs,
        stack := encodeScriptNum tot :: ybAcc :: ssl :: encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 :: rest,
        altStack := colRem' :: rcRem' :: alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip113 85 (by decide)) (op113_c5 1 (by decide)) (by decide) (by decide)
      rw [← encodeScriptNum_24]
      apply rt_split hcfg hact (ip113 86 (by decide)) (op113_c5 2 (by decide)) (fitsNum_small 24 (by decide)) hrcSz
      apply rt_toAlt hact (ip113 87 (by decide)) (op113_c5 3 (by decide))
      apply rt_smallInt 8 hact (ip113 88 (by decide)) (op113_c5 4 (by decide))
      apply rt_split hcfg hact (ip113 89 (by decide)) (op113_c5 5 (by decide)) (fitsNum_small 8 (by decide))
        (by rw [show (rcRem.extract 0 24).size = 24 from hrc24Sz]; decide)
      rw [show (rcRem.extract 0 24).size = 24 from hrc24Sz]
      apply rt_smallInt 8 hact (ip113 90 (by decide)) (op113_c5 6 (by decide))
      apply rt_split hcfg hact (ip113 91 (by decide)) (op113_c5 7 (by decide)) (fitsNum_small 8 (by decide))
        (by rw [show ((rcRem.extract 0 24).extract 8 24).size = 16 from hb12Sz]; decide)
      rw [show ((rcRem.extract 0 24).extract 8 24).size = 16 from hb12Sz, hb1Eq, hb2Eq]
      apply rt_smallInt 7 hact (ip113 92 (by decide)) (op113_c5 8 (by decide))
      apply rt_invoke cert_v2_fn7_UNP_U64_RAW hact (ip113 93 (by decide)) (op113_c5 9 (by decide)) hlk7 decode_v2FnBody_7
        ⟨hcfg, rfl, rfl, rfl, rc24.extract 16 24, _, by omega, rfl, rfl⟩
      apply rt_smallInt 6 hact (ip113 94 (by decide)) (op113_c5 10 (by decide))
      apply rt_pick hcfg hact (ip113 95 (by decide)) (op113_c5 11 (by decide)) (fitsNum_small 6 (by decide)) rfl
      apply rt_mul hcfg hact (ip113 96 (by decide)) (op113_c5 12 (by decide))
        (by rw [hd2]; exact fitsNum_canon hl2)
        (packedBound_fitsNum (by decide) hs2B) (packedBound_fitsNum (by decide) hm2B)
      apply rt_swap hact (ip113 97 (by decide)) (op113_c5 13 (by decide))
      apply rt_smallInt 7 hact (ip113 98 (by decide)) (op113_c5 14 (by decide))
      apply rt_invoke cert_v2_fn7_UNP_U64_RAW hact (ip113 99 (by decide)) (op113_c5 15 (by decide)) hlk7 decode_v2FnBody_7
        ⟨hcfg, rfl, rfl, rfl, rc24.extract 8 16, _, by omega, rfl, rfl⟩
      apply rt_smallInt 7 hact (ip113 100 (by decide)) (op113_c5 16 (by decide))
      apply rt_pick hcfg hact (ip113 101 (by decide)) (op113_c5 17 (by decide)) (fitsNum_small 7 (by decide)) rfl
      apply rt_mul hcfg hact (ip113 102 (by decide)) (op113_c5 18 (by decide))
        (by rw [hd1]; exact fitsNum_canon hl1)
        (packedBound_fitsNum (by decide) hs1B) (packedBound_fitsNum (by decide) hm1B)
      apply rt_add hcfg hact (ip113 103 (by decide)) (op113_c5 19 (by decide))
        (packedBound_fitsNum (by decide) hm2B) (packedBound_fitsNum (by decide) hm1B) (packedBound_fitsNum (by decide) ha21B)
      apply rt_swap hact (ip113 104 (by decide)) (op113_c5 20 (by decide))
      apply rt_smallInt 7 hact (ip113 105 (by decide)) (op113_c5 21 (by decide))
      apply rt_invoke cert_v2_fn7_UNP_U64_RAW hact (ip113 106 (by decide)) (op113_c5 22 (by decide)) hlk7 decode_v2FnBody_7
        ⟨hcfg, rfl, rfl, rfl, rc24.extract 0 8, _, by omega, rfl, rfl⟩
      apply rt_smallInt 7 hact (ip113 107 (by decide)) (op113_c5 23 (by decide))
      apply rt_pick hcfg hact (ip113 108 (by decide)) (op113_c5 24 (by decide)) (fitsNum_small 7 (by decide)) rfl
      apply rt_mul hcfg hact (ip113 109 (by decide)) (op113_c5 25 (by decide))
        (by rw [hd0]; exact fitsNum_canon hl0)
        (packedBound_fitsNum (by decide) hs0B) (packedBound_fitsNum (by decide) hm0B)
      apply rt_add hcfg hact (ip113 110 (by decide)) (op113_c5 26 (by decide))
        (packedBound_fitsNum (by decide) ha21B) (packedBound_fitsNum (by decide) hm0B) (packedBound_fitsNum (by decide) hrcB)
      apply rt_swap hact (ip113 111 (by decide)) (op113_c5 27 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip113 112 (by decide)) (op113_c5 28 (by decide)) (by decide) (by decide)
      rw [← encodeScriptNum_24]
      apply rt_split hcfg hact (ip113 113 (by decide)) (op113_c5 29 (by decide)) (fitsNum_small 24 (by decide)) hcolSz
      apply rt_push (.direct 1) (ByteArray.mk #[0x32]) hcfg hact (ip113 114 (by decide)) (op113_c5 30 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn50_PK24_TO_17_ALT hact (ip113 115 (by decide)) (op113_c5 31 (by decide)) hlk50 decode_v2FnBody_50
        ⟨hcfg, htbl, rfl, rfl, colRem', col24, _, hcol24Sz, rfl, rfl, rfl⟩
      apply rt_add hcfg hact (ip113 116 (by decide)) (op113_c5 32 (by decide))
        (packedBound_fitsNum (by decide) hrcB) (packedBound_fitsNum (by decide) hcolB) (packedBound_fitsNum (by decide) htotB)
      exact runsTo_refl _
    · decide
  rcases htotB with ⟨x0, x1, x2, hx0, hx1, hx2, htotEq⟩
  have htotUnpEq : (⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ : EF3) = unpack17EF3 tot := by
    dsimp only [tot]; rw [htotEq, unpack17EF3_of_slots x0 x1 x2 (by omega) (by omega) (by omega)]
  have htotC : (unpack17EF3 tot).canonical := unpack17EF3_canonical tot
  let yc := EF3.sbox7 (unpack17EF3 tot)
  have hB1 : RunsTo 176
      { ops := v2FnOps_113, ip := 117, codeSep := cs,
        stack := encodeScriptNum tot :: ybAcc :: ssl :: encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 :: rest,
        altStack := colRem' :: rcRem' :: alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 121, codeSep := cs,
        stack := encodeScriptNum (pack17 yc) :: ybAcc :: ssl :: encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 :: rest,
        altStack := colRem' :: rcRem' :: alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_smallInt 6 hact (ip113 117 (by decide)) (op113_c5 33 (by decide))
      apply rt_invoke cert_v2_fn6_CANON17 hact (ip113 118 (by decide)) (op113_c5 34 (by decide)) hlk6 decode_v2FnBody_6
        ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, _, by omega, by omega, by omega, by dsimp only [tot]; rw [htotEq], rfl⟩
      rw [htotUnpEq]
      apply rt_push (.direct 1) (ByteArray.mk #[0x6c]) hcfg hact (ip113 119 (by decide)) (op113_c5 35 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn108_SBOX7_PK hact (ip113 120 (by decide)) (op113_c5 36 (by decide)) hlk108 decode_v2FnBody_108
        ⟨hcfg, htbl, rfl, rfl, rfl, unpack17EF3 tot, _, htotC, rfl, rfl⟩
      exact runsTo_refl _
    · decide
  have hB2 := air_pk17To24 tx idx cfg fn hcfg cs yc (EF3.sbox7_canonical _)
    (ybAcc :: ssl :: encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 :: rest)
    (colRem' :: rcRem' :: alt) ctrl hact
  have hB3 : RunsTo 5
      { ops := v2FnOps_113, ip := 142, codeSep := cs,
        stack := encodeEF3_24 yc :: ybAcc :: ssl :: encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 :: rest,
        altStack := colRem' :: rcRem' :: alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 147, codeSep := cs,
        stack := encodeScriptNum (if (Int.ofNat rcRem'.data.size) == 0 then 1 else 0) ::
                 rcRem' :: colRem' :: (ybAcc ++ encodeEF3_24 yc) :: ssl ::
                 encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_cat hcfg hact (ip113 142 (by decide)) (op113_c6 21 (by decide))
      (by change (ybAcc ++ encodeEF3_24 yc).size ≤ 10000; rw [air_ba_size_append, encodeEF3_24_size]; omega)
    apply rt_fromAlt hact (ip113 143 (by decide)) (op113_c6 22 (by decide))
    apply rt_fromAlt hact (ip113 144 (by decide)) (op113_c6 23 (by decide))
    apply rt_size hact (ip113 145 (by decide)) (op113_c6 24 (by decide))
    apply rt_not hcfg hact (ip113 146 (by decide)) (op113_c6 25 (by decide))
      (fitsNum_small rcRem'.data.size (by have h : rcRem'.data.size = rcRem.size - 24 := air_ba_extract_size rcRem 24 rcRem.size hrcSz (Nat.le_refl _); omega))
    exact runsTo_refl _
  have hycEq : yc = EF3.sbox7 (EF3.add (EF3.add (EF3.add (EF3.scale (unpack17EF3 s2) (rcPhaseV2 2 c))
                                                         (EF3.scale (unpack17EF3 s1) (rcPhaseV2 1 c)))
                                                (EF3.scale (unpack17EF3 s0) (rcPhaseV2 0 c)))
                                       (decodeEF3_24 (colRem.extract 0 24))) := by
    dsimp only [yc]; rw [hUnpTot]
  have htotRun := runsTo_trans (runsTo_trans hA hB1) (runsTo_trans hB2 hB3)
  rw [hycEq] at htotRun
  exact rt_cast_cost (by decide) htotRun

/-- **Phase 0 Shared S-boxes `yb` (`ops 80..149`, cost 8518):** computes all 32 shared S-box outputs
    `yb = concatBytes (List.range 32 |>.map (fun c => encodeEF3_24 (sbox7 (col[c] + rc(c)))))` (768 B). -/
private theorem air_phase_sbox (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat)
    (ssl : ByteArray) (s2 s1 s0 : Int) (a2 a1 a0 al nf nxt col r : ByteArray) (rest alt : List ByteArray)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (hcolSz : col.size = 768)
    (hcolCanon : ∀ c < 32, (decodeEF3_24 (col.extract (24 * c) (24 * (c + 1)))).canonical)
    (hs0B : PackedBound (3 * PNat) s0) (hs1B : PackedBound PNat s1) (hs2B : PackedBound (2 * PNat) s2) :
    let sel0 := unpack17EF3 s0
    let sel1 := unpack17EF3 s1
    let sel2 := unpack17EF3 s2
    let yFn := fun c =>
      let rc := EF3.add (EF3.add (EF3.scale sel2 (rcPhaseV2 2 c)) (EF3.scale sel1 (rcPhaseV2 1 c)))
                        (EF3.scale sel0 (rcPhaseV2 0 c))
      EF3.sbox7 (EF3.add rc (decodeEF3_24 (col.extract (24 * c) (24 * (c + 1)))))
    let yb := concatBytes ((List.range 32).map (fun c => encodeEF3_24 (yFn c)))
    RunsTo 8518
      { ops := v2FnOps_113, ip := 80, codeSep := cs,
        stack := ssl :: encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 ::
                 a2 :: a1 :: a0 :: al :: nf :: nxt :: col :: r :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 149, codeSep := cs,
        stack := yb :: ssl :: encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 ::
                 a2 :: a1 :: a0 :: al :: nf :: nxt :: col :: r :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let tailRest := a2 :: a1 :: a0 :: al :: nf :: nxt :: col :: r :: rest
  let sel0 := unpack17EF3 s0
  let sel1 := unpack17EF3 s1
  let sel2 := unpack17EF3 s2
  let yFn := fun c =>
    let rc := EF3.add (EF3.add (EF3.scale sel2 (rcPhaseV2 2 c)) (EF3.scale sel1 (rcPhaseV2 1 c)))
                      (EF3.scale sel0 (rcPhaseV2 0 c))
    EF3.sbox7 (EF3.add rc (decodeEF3_24 (col.extract (24 * c) (24 * (c + 1)))))
  have hPre : RunsTo 5
      { ops := v2FnOps_113, ip := 80, codeSep := cs,
        stack := ssl :: encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 :: tailRest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 85, codeSep := cs,
        stack := v2RcPhaseBlob :: col :: ByteArray.empty :: ssl ::
                 encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 :: tailRest,
        altStack := alt, controlStack := .loop 84 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_push .op0 ByteArray.empty hcfg hact (ip113 80 (by decide)) (op113_c3 0 (by decide)) (by decide) (by decide)
      apply rt_smallInt 11 hact (ip113 81 (by decide)) (op113_c3 1 (by decide))
      apply rt_pick hcfg hact (ip113 82 (by decide)) (op113_c3 2 (by decide)) (fitsNum_small 11 (by decide)) rfl
      apply rt_push .pushData2 v2RcPhaseBlob hcfg hact (ip113 83 (by decide)) (op113_c4 0 (by decide))
        (by unfold isMinimalPush; dsimp only; rw [v2RcPhaseBlob_size]; decide)
        (by rw [v2RcPhaseBlob_size]; decide)
      exact runsTo_begin _ rfl hact (ip113 84 (by decide)) (op113_c5 0 (by decide))
    · decide
  have hrcBlobSz : v2RcPhaseBlob.size = 768 := v2RcPhaseBlob_size
  have hLoop : ∀ (rem : Nat), 1 ≤ rem → rem ≤ 32 →
      ∀ (ybAcc : ByteArray), ybAcc.size = 24 * (32 - rem) →
        let c0 := 32 - rem
        let rcRem := v2RcPhaseBlob.extract (24 * c0) 768
        let colRem := col.extract (24 * c0) 768
        let suf := concatBytes ((List.range rem).map (fun j => encodeEF3_24 (yFn (c0 + j))))
        RunsTo (266 * rem)
          { ops := v2FnOps_113, ip := 85, codeSep := cs,
            stack := rcRem :: colRem :: ybAcc :: ssl ::
                     encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 :: tailRest,
            altStack := alt, controlStack := .loop 84 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_113, ip := 148, codeSep := cs,
            stack := ByteArray.empty :: ByteArray.empty :: (ybAcc ++ suf) :: ssl ::
                     encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 :: tailRest,
            altStack := alt, controlStack := ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro rem
    induction rem with
    | zero => intro h1; omega
    | succ m ih =>
      intro _ hle ybAcc hybSz
      have hactL : executionIsActive (.loop 84 false :: ctrl) = true := by simp [executionIsActive, hact]
      let c0 := 32 - (m + 1)
      let rcRem := v2RcPhaseBlob.extract (24 * c0) 768
      let colRem := col.extract (24 * c0) 768
      have hrcRemSz : rcRem.size = 24 * (m + 1) := by
        have h := air_ba_extract_size v2RcPhaseBlob (24 * c0) 768 (by omega) (by omega)
        change rcRem.size = 768 - 24 * c0 at h; omega
      have hcolRemSz : colRem.size = 24 * (m + 1) := by
        have h := air_ba_extract_size col (24 * c0) 768 (by omega) (by omega)
        change colRem.size = 768 - 24 * c0 at h; omega
      have hrcHead : rcRem.extract 0 24 = v2RcPhaseBlob.extract (24 * c0) (24 * (c0 + 1)) := by
        have h := air_ba_extract_extract v2RcPhaseBlob (24 * c0) 768 0 24 (by omega) (by omega) (by decide) (by omega)
        rw [show 24 * c0 + 0 = 24 * c0 by omega, show 24 * c0 + 24 = 24 * (c0 + 1) by omega] at h
        exact h
      have hcolHead : colRem.extract 0 24 = col.extract (24 * c0) (24 * (c0 + 1)) := by
        have h := air_ba_extract_extract col (24 * c0) 768 0 24 (by omega) (by omega) (by decide) (by omega)
        rw [show 24 * c0 + 0 = 24 * c0 by omega, show 24 * c0 + 24 = 24 * (c0 + 1) by omega] at h
        exact h
      have hiter := air_sbox_iter tx idx cfg fn hcfg htbl cs c0 (by omega) rcRem colRem ybAcc ssl s2 s1 s0 tailRest alt
        (.loop 84 false :: ctrl) hactL (by omega) (by omega) hrcHead (by omega) (by omega)
        (by rw [hcolHead]; exact hcolCanon c0 (by omega)) hs0B hs1B hs2B
      rw [hcolHead] at hiter
      let rcRem' := rcRem.extract 24 rcRem.size
      let colRem' := colRem.extract 24 colRem.size
      have hrcRem'Eq : rcRem' = v2RcPhaseBlob.extract (24 * (c0 + 1)) 768 := by
        have h := air_ba_extract_extract v2RcPhaseBlob (24 * c0) 768 24 rcRem.size (by omega) (by omega) (by omega) (by omega)
        rw [show 24 * c0 + 24 = 24 * (c0 + 1) by omega, show 24 * c0 + rcRem.size = 768 by omega] at h
        exact h
      have hcolRem'Eq : colRem' = col.extract (24 * (c0 + 1)) 768 := by
        have h := air_ba_extract_extract col (24 * c0) 768 24 colRem.size (by omega) (by omega) (by omega) (by omega)
        rw [show 24 * c0 + 24 = 24 * (c0 + 1) by omega, show 24 * c0 + colRem.size = 768 by omega] at h
        exact h
      cases m with
      | zero =>
        have hrc0 : rcRem' = ByteArray.empty :=
          air_ba_eq_empty_of_size_zero rcRem' (by rw [air_ba_extract_size rcRem 24 rcRem.size (by omega) (Nat.le_refl _)]; omega)
        have hcol0 : colRem' = ByteArray.empty :=
          air_ba_eq_empty_of_size_zero colRem' (by rw [air_ba_extract_size colRem 24 colRem.size (by omega) (Nat.le_refl _)]; omega)
        have hnot1 : (if (Int.ofNat (rcRem.extract 24 rcRem.size).data.size) == 0 then (1 : Int) else 0) = 1 := by
          have : (rcRem.extract 24 rcRem.size).data.size = 0 := by change rcRem'.size = 0; rw [hrc0]; rfl
          rw [this]; rfl
        have hrc0' : rcRem.extract 24 rcRem.size = ByteArray.empty := hrc0
        have hcol0' : colRem.extract 24 colRem.size = ByteArray.empty := hcol0
        dsimp only at hiter; rw [hnot1, hrc0', hcol0'] at hiter
        have hexit : RunsTo 1
            { ops := v2FnOps_113, ip := 147, codeSep := cs,
              stack := encodeScriptNum 1 :: ByteArray.empty :: ByteArray.empty ::
                       (ybAcc ++ encodeEF3_24 (yFn c0)) :: ssl ::
                       encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 :: tailRest,
              altStack := alt, controlStack := .loop 84 false :: ctrl,
              fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := v2FnOps_113, ip := 148, codeSep := cs,
              stack := ByteArray.empty :: ByteArray.empty :: (ybAcc ++ encodeEF3_24 (yFn c0)) :: ssl ::
                       encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 :: tailRest,
              altStack := alt, controlStack := ctrl,
              fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
          runsTo_until_exit _ 84 ctrl (encodeScriptNum 1) _ rfl hact (ip113 147 (by decide)) (op113_c6 26 (by decide)) rfl rfl air_toBool_1
        have hsuf1 : concatBytes ((List.range 1).map (fun j => encodeEF3_24 (yFn (32 - 1 + j)))) = encodeEF3_24 (yFn c0) := by
          simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, Nat.add_zero, concatBytes]
          apply ba_ext; rw [ba_data_append]; exact Array.append_empty
        dsimp only; rw [hsuf1]
        exact rt_cast_cost (by decide) (runsTo_trans hiter hexit)
      | succ m' =>
        have hrcSz' : rcRem'.size = 24 * (m' + 1) := by
          rw [air_ba_extract_size rcRem 24 rcRem.size (by omega) (Nat.le_refl _)]; omega
        have hnot0 : (if (Int.ofNat (rcRem.extract 24 rcRem.size).data.size) == 0 then (1 : Int) else 0) = 0 := by
          have hpos : (rcRem.extract 24 rcRem.size).data.size ≠ 0 := by change rcRem'.size ≠ 0; omega
          have : (Int.ofNat (rcRem.extract 24 rcRem.size).data.size == 0) = false := by
            cases hszd : (rcRem.extract 24 rcRem.size).data.size with
            | zero => exact absurd hszd hpos
            | succ _ => rfl
          rw [this]; rfl
        have hrcRem'Eq' : rcRem.extract 24 rcRem.size = v2RcPhaseBlob.extract (24 * (c0 + 1)) 768 := hrcRem'Eq
        have hcolRem'Eq' : colRem.extract 24 colRem.size = col.extract (24 * (c0 + 1)) 768 := hcolRem'Eq
        dsimp only at hiter; rw [hnot0, hrcRem'Eq', hcolRem'Eq'] at hiter
        have hcont : RunsTo 1
            { ops := v2FnOps_113, ip := 147, codeSep := cs,
              stack := encodeScriptNum 0 :: v2RcPhaseBlob.extract (24 * (c0 + 1)) 768 ::
                       col.extract (24 * (c0 + 1)) 768 :: (ybAcc ++ encodeEF3_24 (yFn c0)) :: ssl ::
                       encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 :: tailRest,
              altStack := alt, controlStack := .loop 84 false :: ctrl,
              fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := v2FnOps_113, ip := 85, codeSep := cs,
              stack := v2RcPhaseBlob.extract (24 * (c0 + 1)) 768 ::
                       col.extract (24 * (c0 + 1)) 768 :: (ybAcc ++ encodeEF3_24 (yFn c0)) :: ssl ::
                       encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 :: tailRest,
              altStack := alt, controlStack := .loop 84 false :: ctrl,
              fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
          runsTo_until_continue _ 84 ctrl (encodeScriptNum 0) _ rfl hact (ip113 147 (by decide)) (op113_c6 26 (by decide)) rfl rfl air_toBool_0
        have hc0eq : 32 - (m' + 1) = c0 + 1 := by dsimp only [c0]; omega
        have hrec := ih (by omega) (by omega) (ybAcc ++ encodeEF3_24 (yFn c0))
          (by rw [air_ba_size_append, encodeEF3_24_size]; omega)
        dsimp only at hrec; rw [hc0eq] at hrec
        have hsufStep : (ybAcc ++ encodeEF3_24 (yFn c0)) ++
            concatBytes ((List.range (m' + 1)).map (fun j => encodeEF3_24 (yFn (c0 + 1 + j)))) =
            ybAcc ++ concatBytes ((List.range (m' + 1 + 1)).map (fun j => encodeEF3_24 (yFn (c0 + j)))) := by
          rw [air_list_range_succ_eq (m' + 1), List.map_cons, List.map_map]
          simp only [Nat.add_zero, concatBytes, Function.comp_def]
          have hcongr : (List.range (m' + 1)).map (fun x => encodeEF3_24 (yFn (c0 + (x + 1)))) =
                        (List.range (m' + 1)).map (fun j => encodeEF3_24 (yFn (c0 + 1 + j))) := by
            apply List.map_congr_left; intro j _; rw [show c0 + (j + 1) = c0 + 1 + j by omega]
          rw [hcongr, air_ba_append_assoc]
        rw [hsufStep] at hrec
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hiter hcont) hrec)
  have hLoop32 := hLoop 32 (by decide) (by decide) ByteArray.empty (by decide)
  dsimp only at hLoop32
  simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add] at hLoop32
  have hbaFull : ∀ (bs : ByteArray) (n : Nat), bs.size = n → bs.extract 0 n = bs := fun bs n hsz => by
    apply ba_ext; rw [ba_data_extract bs 0 n (Nat.zero_le n)]
    apply Array.toList_inj.mp
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
    exact List.take_of_length_le (by rw [Array.length_toList]; exact Nat.le_of_eq hsz)
  have hrcFull : v2RcPhaseBlob.extract 0 768 = v2RcPhaseBlob := hbaFull v2RcPhaseBlob 768 hrcBlobSz
  have hcolFull : col.extract 0 768 = col := hbaFull col 768 hcolSz
  rw [hrcFull, hcolFull, air_ba_append_empty_left] at hLoop32
  have hPost : RunsTo 1
      { ops := v2FnOps_113, ip := 148, codeSep := cs,
        stack := ByteArray.empty :: ByteArray.empty ::
                 concatBytes ((List.range 32).map (fun c => encodeEF3_24 (yFn c))) ::
                 ssl :: encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 :: tailRest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 149, codeSep := cs,
        stack := concatBytes ((List.range 32).map (fun c => encodeEF3_24 (yFn c))) ::
                 ssl :: encodeScriptNum s2 :: encodeScriptNum s1 :: encodeScriptNum s0 :: tailRest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
    rt_cast_cost (by decide) (rt_2drop hact (ip113 148 (by decide)) (op113_c6 27 (by decide)) (runsTo_refl _))
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre hLoop32) hPost)

/-- **Phase 0 `M_E⁻¹` Recovery (`ops 149..186`, cost 1035):** recovers `sIn = meInvSpec col[0..8]`
    and computes `h4s0 = H4(sIn[0..4])` and `h4s4 = H4(sIn[4..8])` packed as 24B blobs. -/
private theorem air_phase_meInv (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat)
    (yb ssl s2 s1 s0 : ByteArray) (alpha : EF3) (al nf nxt col r : ByteArray) (rest alt : List ByteArray)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (halpha : alpha.canonical) (hcolSz : col.size = 768)
    (hcolC : ∀ i < 8, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical) :
    let col8 := Array.ofFn (n := 8) fun i => decodeEF3_24 (col.extract (24 * i.val) (24 * (i.val + 1)))
    let sIn := meInvSpec col8
    let h4s0 := EF3.horner alpha [sIn.getD 0 EF3.zero, sIn.getD 1 EF3.zero, sIn.getD 2 EF3.zero, sIn.getD 3 EF3.zero]
    let h4s4 := EF3.horner alpha [sIn.getD 4 EF3.zero, sIn.getD 5 EF3.zero, sIn.getD 6 EF3.zero, sIn.getD 7 EF3.zero]
    RunsTo 1035
      { ops := v2FnOps_113, ip := 149, codeSep := cs,
        stack := yb :: ssl :: s2 :: s1 :: s0 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 186, codeSep := cs,
        stack := encodeEF3_24 h4s0 :: encodeEF3_24 h4s4 :: yb :: ssl :: s2 :: s1 :: s0 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk14 := v2FnLookup_of_hasTable htbl v2FnLookup_14
  have hlk32 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x20]) = some v2FnBody_32 from rfl)
  have hlk17 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x11]) = some v2FnBody_17 from rfl)
  have hlk106 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x6a]) = some v2FnBody_106 from rfl)
  have hlk94 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x5e]) = some v2FnBody_94 from rfl)
  have hlk81 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x51]) = some v2FnBody_81 from rfl)
  let base := yb :: ssl :: s2 :: s1 :: s0 ::
              encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
              encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest
  let cB := fun i : Nat => col.extract (24 * i) (24 * (i + 1))
  let cE := fun i : Nat => decodeEF3_24 (cB i)
  let cP := fun i : Nat => pack17 (cE i)
  let chunks := [cB 0, cB 1, cB 2, cB 3, cB 4, cB 5, cB 6, cB 7]
  have hcol192 : col.extract 0 192 = concatBytes chunks := by
    have h := air_concatBytes_chunks24 col 0 8 (by omega)
    have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
    rw [hr8] at h; simpa [chunks, cB] using h
  have hchunksSz : ∀ b ∈ chunks, b.size = 24 := by
    intro b hb
    simp only [chunks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact air_ba_extract_size col _ _ (by decide) (by omega)
  have hcBnd : ∀ i < 8, PackedBound PNat (cP i) := fun i hi => pack17_packedBound (cE i) (hcolC i hi)
  have hP80 : -Int.ofNat (256 ^ 80) < P_PACKED ∧ P_PACKED < Int.ofNat (256 ^ 80) := by decide
  have hc80 : ∀ i < 8, -Int.ofNat (256 ^ 80) < cP i ∧ cP i < Int.ofNat (256 ^ 80) := fun i hi =>
    packedBound_signed_80 (by decide) (hcBnd i hi)
  -- Diff elements u_i = 2*cP i + P_PACKED - cP (i+4), v_i = 2*cP (i+4) + P_PACKED - cP i
  have hDiffProps : ∀ (a b : EF3), a.canonical → b.canonical →
      PackedBound (3 * PNat) (2 * pack17 a + P_PACKED - pack17 b) ∧
      unpack17EF3 (2 * pack17 a + P_PACKED - pack17 b) = EF3.sub (EF3.scale a 2) b := fun a b ha hb => by
    have hpa := pack17_packedBound a ha; have hpb := pack17_packedBound b hb
    have h2a : PackedBound (2 * PNat) (2 * pack17 a) := by
      rw [Int.mul_comm]; exact packedBound_mul_nat (by decide) (by decide : 2 ≤ 2) hpa
    have heq : 2 * pack17 a + P_PACKED - pack17 b = 2 * pack17 a - pack17 b + P_PACKED * Int.ofNat 1 := by
      change _ = _ + P_PACKED * 1; omega
    rw [heq]
    refine ⟨packedBound_mono (by omega) (packedBound_sub_bias_P 1 h2a hpb (by omega)), ?_⟩
    rw [packedBound_sub_bias_P_unpack 1 (by decide) (by omega) h2a hpb, unpack17EF3_pack17 b hb]
    have h2u : unpack17EF3 (2 * pack17 a) = EF3.scale a 2 := by
      rw [Int.mul_comm]
      have h := packedBound_mul_nat_unpack (c := 2) (by decide) (by decide) hpa
      rw [unpack17EF3_pack17 a ha] at h; exact h
    rw [h2u]
  let u0 := 2 * cP 0 + P_PACKED - cP 4; let u1 := 2 * cP 1 + P_PACKED - cP 5
  let u2 := 2 * cP 2 + P_PACKED - cP 6; let u3 := 2 * cP 3 + P_PACKED - cP 7
  let v0 := 2 * cP 4 + P_PACKED - cP 0; let v1 := 2 * cP 5 + P_PACKED - cP 1
  let v2 := 2 * cP 6 + P_PACKED - cP 2; let v3 := 2 * cP 7 + P_PACKED - cP 3
  have hu0P := hDiffProps (cE 0) (cE 4) (hcolC 0 (by decide)) (hcolC 4 (by decide))
  have hu1P := hDiffProps (cE 1) (cE 5) (hcolC 1 (by decide)) (hcolC 5 (by decide))
  have hu2P := hDiffProps (cE 2) (cE 6) (hcolC 2 (by decide)) (hcolC 6 (by decide))
  have hu3P := hDiffProps (cE 3) (cE 7) (hcolC 3 (by decide)) (hcolC 7 (by decide))
  have hv0P := hDiffProps (cE 4) (cE 0) (hcolC 4 (by decide)) (hcolC 0 (by decide))
  have hv1P := hDiffProps (cE 5) (cE 1) (hcolC 5 (by decide)) (hcolC 1 (by decide))
  have hv2P := hDiffProps (cE 6) (cE 2) (hcolC 6 (by decide)) (hcolC 2 (by decide))
  have hv3P := hDiffProps (cE 7) (cE 3) (hcolC 7 (by decide)) (hcolC 3 (by decide))
  have hP75 : -Int.ofNat (256 ^ 75) < P_PACKED ∧ P_PACKED < Int.ofNat (256 ^ 75) := by decide
  have hlagHelper : ∀ (x0 x1 x2 x3 : Int) (e0 e1 e2 e3 : EF3),
      PackedBound (3 * PNat) x0 → PackedBound (3 * PNat) x1 →
      PackedBound (3 * PNat) x2 → PackedBound (3 * PNat) x3 →
      unpack17EF3 x0 = e0 → unpack17EF3 x1 = e1 → unpack17EF3 x2 = e2 → unpack17EF3 x3 = e3 →
      let z := P_PACKED * 45
      let l0 := lagrangeLin x0 x1 x2 x3 z
      let l1 := lagrangeLin x1 x2 x3 x0 z
      let l2 := lagrangeLin x2 x3 x0 x1 z
      let l3 := lagrangeLin x3 x0 x1 x2 z
      HornerValid alpha l0 [l1, l2, l3] ∧
      EF3.scale (unpack17EF3 (hornerPack17 alpha l0 [l1, l2, l3])) inv105 =
        let (r0, r1, r2, r3) := m4Inv35Spec e0 e1 e2 e3
        EF3.horner alpha [EF3.scale r0 inv105, EF3.scale r1 inv105, EF3.scale r2 inv105, EF3.scale r3 inv105] := by
    intro x0 x1 x2 x3 e0 e1 e2 e3 hx0 hx1 hx2 hx3 he0 he1 he2 he3
    have hl0 := lagrangeLin_props x0 x1 x2 x3 hx0 hx1 hx2 hx3
    have hl1 := lagrangeLin_props x1 x2 x3 x0 hx1 hx2 hx3 hx0
    have hl2 := lagrangeLin_props x2 x3 x0 x1 hx2 hx3 hx0 hx1
    have hl3 := lagrangeLin_props x3 x0 x1 x2 hx3 hx0 hx1 hx2
    have hcs : ∀ c ∈ [lagrangeLin x1 x2 x3 x0 (P_PACKED * 45),
                      lagrangeLin x2 x3 x0 x1 (P_PACKED * 45),
                      lagrangeLin x3 x0 x1 x2 (P_PACKED * 45)], PackedBound (105 * PNat) c := by
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact hl1.1
      · exact hl2.1
      · exact hl3.1
    have ⟨hV, hU⟩ := hornerPack17_eq_ef3Horner alpha halpha (105 * PNat) (105 * PNat) (by decide) (by decide)
      (lagrangeLin x0 x1 x2 x3 (P_PACKED * 45))
      [lagrangeLin x1 x2 x3 x0 (P_PACKED * 45), lagrangeLin x2 x3 x0 x1 (P_PACKED * 45), lagrangeLin x3 x0 x1 x2 (P_PACKED * 45)]
      hl0.1 hcs
    refine ⟨hV, ?_⟩
    rw [hU, ef3_scale_horner]
    simp only [List.map_cons, List.map_nil, hl0.2, hl1.2, hl2.2, hl3.2, he0, he1, he2, he3, m4Inv35Spec]
  have hU_lag := hlagHelper u0 u1 u2 u3 _ _ _ _ hu0P.1 hu1P.1 hu2P.1 hu3P.1 hu0P.2 hu1P.2 hu2P.2 hu3P.2
  have hV_lag := hlagHelper v0 v1 v2 v3 _ _ _ _ hv0P.1 hv1P.1 hv2P.1 hv3P.1 hv0P.2 hv1P.2 hv2P.2 hv3P.2
  -- Split into Part A (149..160, cost 311) + Part B (160..173, cost 362) + Part C (173..186, cost 362)
  have hA : RunsTo 311
      { ops := v2FnOps_113, ip := 149, codeSep := cs, stack := base, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 160, codeSep := cs,
        stack := encodeScriptNum u3 :: encodeScriptNum u2 :: encodeScriptNum u1 :: encodeScriptNum u0 ::
                 encodeScriptNum v3 :: encodeScriptNum v2 :: encodeScriptNum v1 :: encodeScriptNum v0 :: base,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_smallInt 11 hact (ip113 149 (by decide)) (op113_c7 0 (by decide))
      apply rt_pick hcfg hact (ip113 150 (by decide)) (op113_c7 1 (by decide)) (fitsNum_small 11 (by decide)) rfl
      apply rt_smallInt 14 hact (ip113 151 (by decide)) (op113_c7 2 (by decide))
      apply rt_invoke cert_v2_fn14_SPLIT_192 hact (ip113 152 (by decide)) (op113_c7 3 (by decide)) hlk14 decode_v2FnBody_14
        ⟨hcfg, rfl, rfl, rfl, col, base, by omega, rfl, rfl⟩
      apply rt_drop hact (ip113 153 (by decide)) (op113_c7 4 (by decide))
      rw [hcol192]
      apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip113 154 (by decide)) (op113_c7 5 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn32_PK24_HEAD_LOOP hact (ip113 155 (by decide)) (op113_c7 6 (by decide)) hlk32 decode_v2FnBody_32
        ⟨hcfg, rfl, rfl, chunks, base, by simp [chunks], hchunksSz, by simp [chunks], rfl, rfl, rfl⟩
      simp only [chunks, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
                 List.cons_append, List.map_cons, List.map_nil]
      apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (ip113 156 (by decide)) (op113_c7 7 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn17_P_PK hact (ip113 157 (by decide)) (op113_c7 8 (by decide)) hlk17 decode_v2FnBody_17
        ⟨hcfg, rfl, rfl, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x6a]) hcfg hact (ip113 158 (by decide)) (op113_c7 9 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn106_P2_M8_DIFF hact (ip113 159 (by decide)) (op113_c7 10 (by decide)) hlk106 decode_v2FnBody_106
        ⟨hcfg, htbl, rfl, rfl, rfl, P_PACKED, cP 7, cP 6, cP 5, cP 4, cP 3, cP 2, cP 1, cP 0, base,
         hP80.1, hP80.2, (hc80 7 (by decide)).1, (hc80 7 (by decide)).2,
         (hc80 6 (by decide)).1, (hc80 6 (by decide)).2, (hc80 5 (by decide)).1, (hc80 5 (by decide)).2,
         (hc80 4 (by decide)).1, (hc80 4 (by decide)).2, (hc80 3 (by decide)).1, (hc80 3 (by decide)).2,
         (hc80 2 (by decide)).1, (hc80 2 (by decide)).2, (hc80 1 (by decide)).1, (hc80 1 (by decide)).2,
         (hc80 0 (by decide)).1, (hc80 0 (by decide)).2, rfl, rfl⟩
      exact runsTo_refl _
    · simp [chunks]
  let col8 := Array.ofFn (n := 8) fun i => decodeEF3_24 (col.extract (24 * i.val) (24 * (i.val + 1)))
  let sIn := meInvSpec col8
  let h4s0 := EF3.horner alpha [sIn.getD 0 EF3.zero, sIn.getD 1 EF3.zero, sIn.getD 2 EF3.zero, sIn.getD 3 EF3.zero]
  let h4s4 := EF3.horner alpha [sIn.getD 4 EF3.zero, sIn.getD 5 EF3.zero, sIn.getD 6 EF3.zero, sIn.getD 7 EF3.zero]
  have hcol8Get : ∀ i : Nat, i < 8 → col8.getD i EF3.zero = cE i := fun i hi => by
    unfold col8 Array.getD; simp [hi]; rfl
  have hh4s0Eq : EF3.scale (unpack17EF3 (hornerPack17 alpha
      (lagrangeLin u0 u1 u2 u3 (P_PACKED * 45))
      [lagrangeLin u1 u2 u3 u0 (P_PACKED * 45), lagrangeLin u2 u3 u0 u1 (P_PACKED * 45),
       lagrangeLin u3 u0 u1 u2 (P_PACKED * 45)])) inv105 = h4s0 := by
    rw [hU_lag.2]
    dsimp only [h4s0, sIn, meInvSpec]
    rw [hcol8Get 0 (by decide), hcol8Get 1 (by decide), hcol8Get 2 (by decide), hcol8Get 3 (by decide),
        hcol8Get 4 (by decide), hcol8Get 5 (by decide), hcol8Get 6 (by decide), hcol8Get 7 (by decide)]
    rfl
  have hh4s4Eq : EF3.scale (unpack17EF3 (hornerPack17 alpha
      (lagrangeLin v0 v1 v2 v3 (P_PACKED * 45))
      [lagrangeLin v1 v2 v3 v0 (P_PACKED * 45), lagrangeLin v2 v3 v0 v1 (P_PACKED * 45),
       lagrangeLin v3 v0 v1 v2 (P_PACKED * 45)])) inv105 = h4s4 := by
    rw [hV_lag.2]
    dsimp only [h4s4, sIn, meInvSpec]
    rw [hcol8Get 0 (by decide), hcol8Get 1 (by decide), hcol8Get 2 (by decide), hcol8Get 3 (by decide),
        hcol8Get 4 (by decide), hcol8Get 5 (by decide), hcol8Get 6 (by decide), hcol8Get 7 (by decide)]
    rfl
  have hB : RunsTo 362
      { ops := v2FnOps_113, ip := 160, codeSep := cs,
        stack := encodeScriptNum u3 :: encodeScriptNum u2 :: encodeScriptNum u1 :: encodeScriptNum u0 ::
                 encodeScriptNum v3 :: encodeScriptNum v2 :: encodeScriptNum v1 :: encodeScriptNum v0 :: base,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 173, codeSep := cs,
        stack := encodeScriptNum v3 :: encodeScriptNum v2 :: encodeScriptNum v1 :: encodeScriptNum v0 :: base,
        altStack := encodeEF3_24 h4s0 :: alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (ip113 160 (by decide)) (op113_c7 11 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn17_P_PK hact (ip113 161 (by decide)) (op113_c7 12 (by decide)) hlk17 decode_v2FnBody_17
        ⟨hcfg, rfl, rfl, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x5e]) hcfg hact (ip113 162 (by decide)) (op113_c7 13 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn94_LAGRANGE_BLOCK hact (ip113 163 (by decide)) (op113_c7 14 (by decide)) hlk94 decode_v2FnBody_94
        ⟨hcfg, htbl, rfl, rfl, rfl, u0, u1, u2, u3, P_PACKED, _,
         (packedBound_signed_75 (by decide) hu0P.1).1, (packedBound_signed_75 (by decide) hu0P.1).2,
         (packedBound_signed_75 (by decide) hu1P.1).1, (packedBound_signed_75 (by decide) hu1P.1).2,
         (packedBound_signed_75 (by decide) hu2P.1).1, (packedBound_signed_75 (by decide) hu2P.1).2,
         (packedBound_signed_75 (by decide) hu3P.1).1, (packedBound_signed_75 (by decide) hu3P.1).2,
         hP75.1, hP75.2, rfl, rfl⟩
      apply rt_smallInt 4 hact (ip113 164 (by decide)) (op113_c7 15 (by decide))
      apply rt_smallInt 16 hact (ip113 165 (by decide)) (op113_c7 16 (by decide))
      apply rt_pick hcfg hact (ip113 166 (by decide)) (op113_c7 17 (by decide)) (fitsNum_small 16 (by decide)) rfl
      apply rt_smallInt 16 hact (ip113 167 (by decide)) (op113_c7 18 (by decide))
      apply rt_pick hcfg hact (ip113 168 (by decide)) (op113_c7 19 (by decide)) (fitsNum_small 16 (by decide)) rfl
      apply rt_smallInt 16 hact (ip113 169 (by decide)) (op113_c7 20 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x51]) hcfg hact (ip113 170 (by decide)) (op113_c7 21 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn81_EVAL_INV105_PACK hact (ip113 171 (by decide)) (op113_c7 22 (by decide)) hlk81 decode_v2FnBody_81
        ⟨hcfg, htbl, rfl, rfl, 16, alpha, lagrangeLin u0 u1 u2 u3 (P_PACKED * 45),
         [lagrangeLin u1 u2 u3 u0 (P_PACKED * 45), lagrangeLin u2 u3 u0 u1 (P_PACKED * 45),
          lagrangeLin u3 u0 u1 u2 (P_PACKED * 45)],
         encodeScriptNum v3 :: encodeScriptNum v2 :: encodeScriptNum v1 :: encodeScriptNum v0 :: base,
         fitsNum_small 16 (by decide), halpha, by simp, by simp, hU_lag.1, rfl, rfl, rfl, rfl⟩
      rw [hh4s0Eq]
      apply rt_toAlt hact (ip113 172 (by decide)) (op113_c7 23 (by decide))
      exact runsTo_refl _
    · simp
  have hC : RunsTo 362
      { ops := v2FnOps_113, ip := 173, codeSep := cs,
        stack := encodeScriptNum v3 :: encodeScriptNum v2 :: encodeScriptNum v1 :: encodeScriptNum v0 :: base,
        altStack := encodeEF3_24 h4s0 :: alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 186, codeSep := cs,
        stack := encodeEF3_24 h4s0 :: encodeEF3_24 h4s4 :: base,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (ip113 173 (by decide)) (op113_c7 24 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn17_P_PK hact (ip113 174 (by decide)) (op113_c7 25 (by decide)) hlk17 decode_v2FnBody_17
        ⟨hcfg, rfl, rfl, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x5e]) hcfg hact (ip113 175 (by decide)) (op113_c7 26 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn94_LAGRANGE_BLOCK hact (ip113 176 (by decide)) (op113_c7 27 (by decide)) hlk94 decode_v2FnBody_94
        ⟨hcfg, htbl, rfl, rfl, rfl, v0, v1, v2, v3, P_PACKED, base,
         (packedBound_signed_75 (by decide) hv0P.1).1, (packedBound_signed_75 (by decide) hv0P.1).2,
         (packedBound_signed_75 (by decide) hv1P.1).1, (packedBound_signed_75 (by decide) hv1P.1).2,
         (packedBound_signed_75 (by decide) hv2P.1).1, (packedBound_signed_75 (by decide) hv2P.1).2,
         (packedBound_signed_75 (by decide) hv3P.1).1, (packedBound_signed_75 (by decide) hv3P.1).2,
         hP75.1, hP75.2, rfl, rfl⟩
      apply rt_smallInt 4 hact (ip113 177 (by decide)) (op113_c7 28 (by decide))
      apply rt_smallInt 12 hact (ip113 178 (by decide)) (op113_c7 29 (by decide))
      apply rt_pick hcfg hact (ip113 179 (by decide)) (op113_c7 30 (by decide)) (fitsNum_small 12 (by decide)) rfl
      apply rt_smallInt 12 hact (ip113 180 (by decide)) (op113_c7 31 (by decide))
      apply rt_pick hcfg hact (ip113 181 (by decide)) (op113_c7 32 (by decide)) (fitsNum_small 12 (by decide)) rfl
      apply rt_smallInt 12 hact (ip113 182 (by decide)) (op113_c7 33 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x51]) hcfg hact (ip113 183 (by decide)) (op113_c7 34 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn81_EVAL_INV105_PACK hact (ip113 184 (by decide)) (op113_c7 35 (by decide)) hlk81 decode_v2FnBody_81
        ⟨hcfg, htbl, rfl, rfl, 12, alpha, lagrangeLin v0 v1 v2 v3 (P_PACKED * 45),
         [lagrangeLin v1 v2 v3 v0 (P_PACKED * 45), lagrangeLin v2 v3 v0 v1 (P_PACKED * 45),
          lagrangeLin v3 v0 v1 v2 (P_PACKED * 45)],
         base,
         fitsNum_small 12 (by decide), halpha, by simp, by simp, hV_lag.1, rfl, rfl, rfl, rfl⟩
      rw [hh4s4Eq]
      apply rt_fromAlt hact (ip113 185 (by decide)) (op113_c7 36 (by decide))
      exact runsTo_refl _
    · simp
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hA hB) hC)

/-!
================================================================================
## Part 5: Step 3 (`ops 186..517`: Alpha Powers `ap`, 7 Cached Horners, Phase 0)
================================================================================
-/

private theorem air_enc_ivNf3 :
    encodeScriptNum (Int.ofNat 8530713170870153265) =
      ByteArray.mk #[0x31, 0x30, 0x76, 0x66, 0x6e, 0x2e, 0x63, 0x76] :=
  encodeScriptNum_of_pos_bytes 8530713170870153265 [0x31, 0x30, 0x76, 0x66, 0x6e, 0x2e, 0x63, 0x76] _
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem air_enc_rootT0_3 :
    encodeScriptNum (Int.ofNat 13199674436785279574) =
      ByteArray.mk #[0x56, 0x12, 0x64, 0x23, 0xf7, 0xa9, 0x2e, 0xb7, 0x00] :=
  encodeScriptNum_of_pos_bytes 13199674436785279574 [0x56, 0x12, 0x64, 0x23, 0xf7, 0xa9, 0x2e, 0xb7] _
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem air_enc_rootT0_2 :
    encodeScriptNum (Int.ofNat 15668533551871998608) =
      ByteArray.mk #[0x90, 0xba, 0x9e, 0xfe, 0x3f, 0xd0, 0x71, 0xd9, 0x00] :=
  encodeScriptNum_of_pos_bytes 15668533551871998608 [0x90, 0xba, 0x9e, 0xfe, 0x3f, 0xd0, 0x71, 0xd9] _
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem air_enc_rootT0_1 :
    encodeScriptNum (Int.ofNat 14608417632614513423) =
      ByteArray.mk #[0x0f, 0x7b, 0x8a, 0x2a, 0x70, 0x86, 0xbb, 0xca, 0x00] :=
  encodeScriptNum_of_pos_bytes 14608417632614513423 [0x0f, 0x7b, 0x8a, 0x2a, 0x70, 0x86, 0xbb, 0xca] _
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem air_enc_rootT0_0 :
    encodeScriptNum (Int.ofNat 3641507207672338212) =
      ByteArray.mk #[0x24, 0x97, 0x55, 0x08, 0x83, 0x3b, 0x89, 0x32] :=
  encodeScriptNum_of_pos_bytes 3641507207672338212 [0x24, 0x97, 0x55, 0x08, 0x83, 0x3b, 0x89, 0x32] _
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem packedBound_ofFp (x : Nat) (hx : x < PNat) :
    PackedBound PNat (Int.ofNat x) ∧ unpack17EF3 (Int.ofNat x) = EF3.ofBase (Int.ofNat x) := by
  have hB : PackedBound PNat (Int.ofNat x) :=
    ⟨x, 0, 0, hx, by decide, by decide, by simp⟩
  refine ⟨hB, ?_⟩
  have hlt : PNat < 128 * 256 ^ 16 := by decide
  have heq : Int.ofNat x = Int.ofNat (x + 256 ^ 17 * (0 + 256 ^ 17 * 0)) := by simp
  rw [heq, unpack17EF3_of_slots x 0 0 (by omega) (by decide) (by decide)]
  unfold EF3.ofBase; simp

private theorem air_ba_extract_24_full (a : EF3) :
    (encodeEF3_24 a).extract 0 24 = encodeEF3_24 a := by
  apply ba_ext; rw [ba_data_extract _ 0 24 (by decide)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  exact List.take_of_length_le (by rw [Array.length_toList]; exact Nat.le_of_eq (encodeEF3_24_size a))

private theorem air_decode_encodeEF3_24_extract0 (a : EF3) (ha : a.canonical) :
    decodeEF3_24 ((encodeEF3_24 a).extract 0 24) = a := by
  rw [air_ba_extract_24_full a]; exact decodeEF3_24_encodeEF3_24 a ha

private theorem air_ssl_extracts (s0 s1 s2 : EF3) (h0 : s0.canonical) (h1 : s1.canonical) (h2 : s2.canonical) :
    let ssl := encodeEF3_24 s0 ++ (encodeEF3_24 s1 ++ encodeEF3_24 s2)
    ssl.size = 72 ∧
    decodeEF3_24 (ssl.extract 0 24) = s0 ∧
    decodeEF3_24 (ssl.extract 24 48) = s1 ∧
    decodeEF3_24 (ssl.extract 48 72) = s2 := by
  dsimp only
  have hs0 := encodeEF3_24_size s0; have hs1 := encodeEF3_24_size s1; have hs2 := encodeEF3_24_size s2
  have hsz : (encodeEF3_24 s0 ++ (encodeEF3_24 s1 ++ encodeEF3_24 s2)).size = 72 := by
    rw [air_ba_size_append, air_ba_size_append, hs0, hs1, hs2]
  have he0 : (encodeEF3_24 s0 ++ (encodeEF3_24 s1 ++ encodeEF3_24 s2)).extract 0 24 = encodeEF3_24 s0 := by
    rw [← hs0]; exact air_ba_extract_append_left (encodeEF3_24 s0) (encodeEF3_24 s1 ++ encodeEF3_24 s2)
  have he1 : (encodeEF3_24 s0 ++ (encodeEF3_24 s1 ++ encodeEF3_24 s2)).extract 24 48 = encodeEF3_24 s1 := by
    have h := air_ba_extract_append_mid (encodeEF3_24 s0) (encodeEF3_24 s1) (encodeEF3_24 s2)
    rw [hs0, hs1] at h; exact h
  have he2 : (encodeEF3_24 s0 ++ (encodeEF3_24 s1 ++ encodeEF3_24 s2)).extract 48 72 = encodeEF3_24 s2 := by
    rw [← air_ba_append_assoc]
    have hsz01 : (encodeEF3_24 s0 ++ encodeEF3_24 s1).size = 48 := by rw [air_ba_size_append, hs0, hs1]
    have hszAll : ((encodeEF3_24 s0 ++ encodeEF3_24 s1) ++ encodeEF3_24 s2).size = 72 := by rw [air_ba_size_append, hsz01, hs2]
    rw [← hsz01, ← hszAll]; exact air_ba_extract_append_right (encodeEF3_24 s0 ++ encodeEF3_24 s1) (encodeEF3_24 s2)
  exact ⟨hsz, by rw [he0, decodeEF3_24_encodeEF3_24 s0 h0],
              by rw [he1, decodeEF3_24_encodeEF3_24 s1 h1],
              by rw [he2, decodeEF3_24_encodeEF3_24 s2 h2]⟩

private theorem air_ap_extracts (a2 a3 a4 a8 a28 a32 : EF3)
    (h2 : a2.canonical) (h3 : a3.canonical) (h4 : a4.canonical)
    (h8 : a8.canonical) (h28 : a28.canonical) (h32 : a32.canonical) :
    let ap := encodeEF3_24 a2 ++ (encodeEF3_24 a3 ++ (encodeEF3_24 a4 ++ (encodeEF3_24 a8 ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32))))
    ap.size = 144 ∧
    decodeEF3_24 (ap.extract 0 24) = a2 ∧
    decodeEF3_24 (ap.extract 24 48) = a3 ∧
    decodeEF3_24 (ap.extract 48 72) = a4 ∧
    decodeEF3_24 (ap.extract 72 96) = a8 ∧
    decodeEF3_24 (ap.extract 96 120) = a28 ∧
    decodeEF3_24 (ap.extract 120 144) = a32 := by
  dsimp only
  have s2 := encodeEF3_24_size a2; have s3 := encodeEF3_24_size a3; have s4 := encodeEF3_24_size a4
  have s8 := encodeEF3_24_size a8; have s28 := encodeEF3_24_size a28; have s32 := encodeEF3_24_size a32
  let t28 := encodeEF3_24 a28 ++ encodeEF3_24 a32
  let t8 := encodeEF3_24 a8 ++ t28
  let t4 := encodeEF3_24 a4 ++ t8
  let t3 := encodeEF3_24 a3 ++ t4
  let ap := encodeEF3_24 a2 ++ t3
  have hsz : ap.size = 144 := by simp only [ap, t3, t4, t8, t28, air_ba_size_append, s2, s3, s4, s8, s28, s32]
  have he2 : ap.extract 0 24 = encodeEF3_24 a2 := by
    rw [← s2]; exact air_ba_extract_append_left (encodeEF3_24 a2) t3
  have he3 : ap.extract 24 48 = encodeEF3_24 a3 := by
    have h := air_ba_extract_append_mid (encodeEF3_24 a2) (encodeEF3_24 a3) t4
    rw [s2, s3] at h; exact h
  have he4 : ap.extract 48 72 = encodeEF3_24 a4 := by
    have hap : ap = (encodeEF3_24 a2 ++ encodeEF3_24 a3) ++ (encodeEF3_24 a4 ++ t8) := by
      simp only [ap, t3, t4, air_ba_append_assoc]
    have h := air_ba_extract_append_mid (encodeEF3_24 a2 ++ encodeEF3_24 a3) (encodeEF3_24 a4) t8
    rw [air_ba_size_append, s2, s3, s4] at h; rw [hap]; exact h
  have he8 : ap.extract 72 96 = encodeEF3_24 a8 := by
    have hap : ap = (encodeEF3_24 a2 ++ encodeEF3_24 a3 ++ encodeEF3_24 a4) ++ (encodeEF3_24 a8 ++ t28) := by
      simp only [ap, t3, t4, t8, air_ba_append_assoc]
    have h := air_ba_extract_append_mid (encodeEF3_24 a2 ++ encodeEF3_24 a3 ++ encodeEF3_24 a4) (encodeEF3_24 a8) t28
    rw [air_ba_size_append, air_ba_size_append, s2, s3, s4, s8] at h; rw [hap]; exact h
  have he28 : ap.extract 96 120 = encodeEF3_24 a28 := by
    have hap : ap = (encodeEF3_24 a2 ++ encodeEF3_24 a3 ++ encodeEF3_24 a4 ++ encodeEF3_24 a8) ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32) := by
      simp only [ap, t3, t4, t8, t28, air_ba_append_assoc]
    have h := air_ba_extract_append_mid (encodeEF3_24 a2 ++ encodeEF3_24 a3 ++ encodeEF3_24 a4 ++ encodeEF3_24 a8) (encodeEF3_24 a28) (encodeEF3_24 a32)
    rw [air_ba_size_append, air_ba_size_append, air_ba_size_append, s2, s3, s4, s8, s28] at h; rw [hap]; exact h
  have he32 : ap.extract 120 144 = encodeEF3_24 a32 := by
    let pre := encodeEF3_24 a2 ++ encodeEF3_24 a3 ++ encodeEF3_24 a4 ++ encodeEF3_24 a8 ++ encodeEF3_24 a28
    have hap : ap = pre ++ encodeEF3_24 a32 := by simp only [ap, pre, t3, t4, t8, t28, air_ba_append_assoc]
    have hpre : pre.size = 120 := by simp only [pre, air_ba_size_append, s2, s3, s4, s8, s28]
    have h := air_ba_extract_append_right pre (encodeEF3_24 a32)
    rw [← hap, hpre, hsz] at h; exact h
  exact ⟨hsz, by rw [he2, decodeEF3_24_encodeEF3_24 a2 h2], by rw [he3, decodeEF3_24_encodeEF3_24 a3 h3],
              by rw [he4, decodeEF3_24_encodeEF3_24 a4 h4], by rw [he8, decodeEF3_24_encodeEF3_24 a8 h8],
              by rw [he28, decodeEF3_24_encodeEF3_24 a28 h28], by rw [he32, decodeEF3_24_encodeEF3_24 a32 h32]⟩

/-- **Alpha Powers Blob `ap` (`ops 186..230`, cost 646):** builds the 144B blob
    `ap = enc(a2) ++ enc(a3) ++ enc(a4) ++ enc(a8) ++ enc(a28) ++ enc(a32)`. -/
private theorem air_phase_alphaPow (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat)
    (h4s0 h4s4 yb ssl s2 s1 s0 a2k a1k a0k : ByteArray) (alpha : EF3) (nf nxt col r : ByteArray)
    (rest alt : List ByteArray) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (halpha : alpha.canonical) :
    let a2 := EF3.sq alpha
    let a3 := EF3.mul a2 alpha
    let a4 := EF3.sq a2
    let a8 := EF3.sq a4
    let a16 := EF3.sq a8
    let a32 := EF3.sq a16
    let a28 := EF3.mul a4 (EF3.mul a8 a16)
    let ap := encodeEF3_24 a2 ++ (encodeEF3_24 a3 ++ (encodeEF3_24 a4 ++ (encodeEF3_24 a8 ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32))))
    RunsTo 646
      { ops := v2FnOps_113, ip := 186, codeSep := cs,
        stack := h4s0 :: h4s4 :: yb :: ssl :: s2 :: s1 :: s0 :: a2k :: a1k :: a0k :: encodeEF3_24 alpha :: nf :: nxt :: col :: r :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 230, codeSep := cs,
        stack := ap :: h4s0 :: h4s4 :: yb :: ssl :: s2 :: s1 :: s0 :: a2k :: a1k :: a0k :: encodeEF3_24 alpha :: nf :: nxt :: col :: r :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk3 := v2FnLookup_of_hasTable htbl v2FnLookup_3
  have hlk55 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x37]) = some v2FnBody_55 from rfl)
  have hlk15 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (encodeScriptNum 15) = some v2FnBody_15 from v2FnLookup_15)
  have hlk2 := v2FnLookup_of_hasTable htbl v2FnLookup_2
  have hlk30 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x1e]) = some v2FnBody_30 from rfl)
  have hlk18 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x12]) = some v2FnBody_18 from rfl)
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  let base := h4s0 :: h4s4 :: yb :: ssl :: s2 :: s1 :: s0 :: a2k :: a1k :: a0k :: encodeEF3_24 alpha :: nf :: nxt :: col :: r :: rest
  let a2 := EF3.sq alpha
  let a3 := EF3.mul a2 alpha
  let a4 := EF3.sq a2
  let a8 := EF3.sq a4
  let a16 := EF3.sq a8
  let a32 := EF3.sq a16
  let a28 := EF3.mul a4 (EF3.mul a8 a16)
  have ha2C : a2.canonical := EF3.sq_canonical _
  have ha3C : a3.canonical := EF3.mul_canonical _ _
  have ha4C : a4.canonical := EF3.sq_canonical _
  have ha8C : a8.canonical := EF3.sq_canonical _
  have ha16C : a16.canonical := EF3.sq_canonical _
  have ha32C : a32.canonical := EF3.sq_canonical _
  have ha28C : a28.canonical := EF3.mul_canonical _ _
  have halDec : decodeEF3_24 ((encodeEF3_24 alpha).extract 0 24) = alpha := air_decode_encodeEF3_24_extract0 alpha halpha
  have halSz : 24 ≤ (encodeEF3_24 alpha).size := by rw [encodeEF3_24_size]; decide
  have hA : RunsTo 632
      { ops := v2FnOps_113, ip := 186, codeSep := cs, stack := base, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 216, codeSep := cs, stack := encodeEF3_24 a28 :: base,
        altStack := encodeEF3_24 a32 :: encodeEF3_24 a8 :: encodeEF3_24 a4 :: encodeEF3_24 a3 :: encodeEF3_24 a2 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_smallInt 10 hact (ip113 186 (by decide)) (op113_c8 0 (by decide))
      apply rt_smallInt 3 hact (ip113 187 (by decide)) (op113_c8 1 (by decide))
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (ip113 188 (by decide)) (op113_c8 2 (by decide)) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 10, encodeEF3_24 alpha, base, fitsNum_small 10 (by decide), rfl, halSz, rfl, rfl⟩
      rw [halDec]
      apply rt_push (.direct 1) (ByteArray.mk #[0x37]) hcfg hact (ip113 189 (by decide)) (op113_c8 3 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn55_SQE_DUP3_PK_ALT hact (ip113 190 (by decide)) (op113_c8 4 (by decide)) hlk55 decode_v2FnBody_55
        ⟨hcfg, htbl, rfl, rfl, alpha, base, halpha, rfl, rfl, rfl⟩
      apply rt_smallInt 16 hact (ip113 191 (by decide)) (op113_c8 5 (by decide))
      apply rt_smallInt 15 hact (ip113 192 (by decide)) (op113_c8 6 (by decide))
      apply rt_invoke cert_v2_fn15_PICK0_MULE hact (ip113 193 (by decide)) (op113_c8 7 (by decide)) hlk15 decode_v2FnBody_15
        ⟨hcfg, htbl, rfl, rfl, rfl, 16, encodeEF3_24 alpha, a2, _, fitsNum_small 16 (by decide), ha2C, rfl, halSz, by rw [halDec]; exact halpha, rfl, rfl⟩
      rw [halDec]
      apply rt_smallInt 2 hact (ip113 194 (by decide)) (op113_c8 8 (by decide))
      apply rt_invoke cert_v2_fn2_PK_EF hact (ip113 195 (by decide)) (op113_c8 9 (by decide)) hlk2 decode_v2FnBody_2
        ⟨hcfg, rfl, rfl, rfl, a3, _, ha3C, rfl, rfl⟩
      apply rt_toAlt hact (ip113 196 (by decide)) (op113_c8 10 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x37]) hcfg hact (ip113 197 (by decide)) (op113_c8 11 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn55_SQE_DUP3_PK_ALT hact (ip113 198 (by decide)) (op113_c8 12 (by decide)) hlk55 decode_v2FnBody_55
        ⟨hcfg, htbl, rfl, rfl, a2, base, ha2C, rfl, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x37]) hcfg hact (ip113 199 (by decide)) (op113_c8 13 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn55_SQE_DUP3_PK_ALT hact (ip113 200 (by decide)) (op113_c8 14 (by decide)) hlk55 decode_v2FnBody_55
        ⟨hcfg, htbl, rfl, rfl, a4, _, ha4C, rfl, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x1e]) hcfg hact (ip113 201 (by decide)) (op113_c8 15 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn30_SQE hact (ip113 202 (by decide)) (op113_c8 16 (by decide)) hlk30 decode_v2FnBody_30
        ⟨hcfg, htbl, rfl, rfl, rfl, a8, _, ha8C, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (ip113 203 (by decide)) (op113_c8 17 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn18_DUP3_TOP hact (ip113 204 (by decide)) (op113_c8 18 (by decide)) hlk18 decode_v2FnBody_18
        ⟨hcfg, rfl, rfl, rfl, _, _, _, _, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x1e]) hcfg hact (ip113 205 (by decide)) (op113_c8 19 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn30_SQE hact (ip113 206 (by decide)) (op113_c8 20 (by decide)) hlk30 decode_v2FnBody_30
        ⟨hcfg, htbl, rfl, rfl, rfl, a16, _, ha16C, rfl, rfl⟩
      apply rt_smallInt 2 hact (ip113 207 (by decide)) (op113_c8 21 (by decide))
      apply rt_invoke cert_v2_fn2_PK_EF hact (ip113 208 (by decide)) (op113_c8 22 (by decide)) hlk2 decode_v2FnBody_2
        ⟨hcfg, rfl, rfl, rfl, a32, _, ha32C, rfl, rfl⟩
      apply rt_toAlt hact (ip113 209 (by decide)) (op113_c8 23 (by decide))
      apply rt_push .op0 ByteArray.empty hcfg hact (ip113 210 (by decide)) (op113_c8 24 (by decide)) (by decide) (by decide)
      rw [← air_enc_0]
      apply rt_invoke cert_v2_fn0_MULE hact (ip113 211 (by decide)) (op113_c8 25 (by decide)) hlk0 decode_v2FnBody_0
        ⟨hcfg, htbl, rfl, rfl, rfl, a8, a16, _, ha8C, ha16C, rfl, rfl⟩
      apply rt_push .op0 ByteArray.empty hcfg hact (ip113 212 (by decide)) (op113_c8 26 (by decide)) (by decide) (by decide)
      rw [← air_enc_0]
      apply rt_invoke cert_v2_fn0_MULE hact (ip113 213 (by decide)) (op113_c8 27 (by decide)) hlk0 decode_v2FnBody_0
        ⟨hcfg, htbl, rfl, rfl, rfl, a4, EF3.mul a8 a16, base, ha4C, EF3.mul_canonical _ _, rfl, rfl⟩
      apply rt_smallInt 2 hact (ip113 214 (by decide)) (op113_c8 28 (by decide))
      apply rt_invoke cert_v2_fn2_PK_EF hact (ip113 215 (by decide)) (op113_c8 29 (by decide)) hlk2 decode_v2FnBody_2
        ⟨hcfg, rfl, rfl, rfl, a28, base, ha28C, rfl, rfl⟩
      exact runsTo_refl _
    · decide
  have hB : RunsTo 14
      { ops := v2FnOps_113, ip := 216, codeSep := cs, stack := encodeEF3_24 a28 :: base,
        altStack := encodeEF3_24 a32 :: encodeEF3_24 a8 :: encodeEF3_24 a4 :: encodeEF3_24 a3 :: encodeEF3_24 a2 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 230, codeSep := cs,
        stack := (encodeEF3_24 a2 ++ (encodeEF3_24 a3 ++ (encodeEF3_24 a4 ++ (encodeEF3_24 a8 ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32))))) :: base,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_fromAlt hact (ip113 216 (by decide)) (op113_c8 30 (by decide))
      apply rt_cat hcfg hact (ip113 217 (by decide)) (op113_c8 31 (by decide))
        (by change (encodeEF3_24 a28 ++ encodeEF3_24 a32).size ≤ 10000; simp [air_ba_size_append, encodeEF3_24_size])
      apply rt_fromAlt hact (ip113 218 (by decide)) (op113_c8 32 (by decide))
      apply rt_swap hact (ip113 219 (by decide)) (op113_c8 33 (by decide))
      apply rt_cat hcfg hact (ip113 220 (by decide)) (op113_c8 34 (by decide))
        (by change (encodeEF3_24 a8 ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32)).size ≤ 10000; simp [air_ba_size_append, encodeEF3_24_size])
      apply rt_fromAlt hact (ip113 221 (by decide)) (op113_c8 35 (by decide))
      apply rt_swap hact (ip113 222 (by decide)) (op113_c8 36 (by decide))
      apply rt_cat hcfg hact (ip113 223 (by decide)) (op113_c8 37 (by decide))
        (by change (encodeEF3_24 a4 ++ (encodeEF3_24 a8 ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32))).size ≤ 10000; simp [air_ba_size_append, encodeEF3_24_size])
      apply rt_fromAlt hact (ip113 224 (by decide)) (op113_c8 38 (by decide))
      apply rt_swap hact (ip113 225 (by decide)) (op113_c8 39 (by decide))
      apply rt_cat hcfg hact (ip113 226 (by decide)) (op113_c8 40 (by decide))
        (by change (encodeEF3_24 a3 ++ (encodeEF3_24 a4 ++ (encodeEF3_24 a8 ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32)))).size ≤ 10000; simp [air_ba_size_append, encodeEF3_24_size])
      apply rt_fromAlt hact (ip113 227 (by decide)) (op113_c8 41 (by decide))
      apply rt_swap hact (ip113 228 (by decide)) (op113_c8 42 (by decide))
      apply rt_cat hcfg hact (ip113 229 (by decide)) (op113_c8 43 (by decide))
        (by change (encodeEF3_24 a2 ++ (encodeEF3_24 a3 ++ (encodeEF3_24 a4 ++ (encodeEF3_24 a8 ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32))))).size ≤ 10000; simp [air_ba_size_append, encodeEF3_24_size])
      exact runsTo_refl _
    · decide
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

/-- Helper: `hornerPack17` on a list of packed canonical `EF3` elements gives `EF3.horner`. -/
private theorem air_horner_pack17_canon (alpha : EF3) (ha : alpha.canonical) (x0 : EF3) (xs : List EF3)
    (hx0 : x0.canonical) (hxs : ∀ x ∈ xs, x.canonical) :
    HornerValid alpha (pack17 x0) (xs.map pack17) ∧
    unpack17EF3 (hornerPack17 alpha (pack17 x0) (xs.map pack17)) = EF3.horner alpha (x0 :: xs) := by
  have hcs : ∀ c ∈ xs.map pack17, PackedBound PNat c := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
    exact pack17_packedBound x (hxs x hx)
  have ⟨hV, hU⟩ := hornerPack17_eq_ef3Horner alpha ha PNat PNat (by decide) (by decide)
    (pack17 x0) (xs.map pack17) (pack17_packedBound x0 hx0) hcs
  refine ⟨hV, ?_⟩
  rw [hU, unpack17EF3_pack17 x0 hx0]
  have hmapGen : ∀ l : List EF3, (∀ x ∈ l, x.canonical) → (l.map pack17).map unpack17EF3 = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons]
      rw [unpack17EF3_pack17 y (hl y (by simp)), ih (fun z hz => hl z (by simp [hz]))]
  rw [hmapGen xs hxs]

/-- Helper: `SPLIT192_PK24_LOOP` decomposition of `bs` (size `≥ 192`) into 8 chunks + tail. -/
private theorem air_split192_chunks8 (bs : ByteArray) (hsz : 192 ≤ bs.size) :
    let ch := (List.range 8).map (fun i => bs.extract (24 * i) (24 * (i + 1)))
    bs = concatBytes ch ++ bs.extract 192 bs.size := by
  dsimp only
  have hL := air_concatBytes_chunks24 bs 0 8 (by omega)
  simp only [Nat.zero_add] at hL
  rw [← hL]
  apply ba_ext
  rw [ba_data_append, ba_data_extract bs 0 192 (by decide), ba_data_extract bs 192 bs.size (by omega)]
  apply Array.toList_inj.mp
  simp only [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  have hdrop : List.take (bs.size - 192) (List.drop 192 bs.data.toList) = List.drop 192 bs.data.toList :=
    List.take_of_length_le (by rw [List.length_drop, Array.length_toList]; simp only [ByteArray.size]; omega)
  rw [hdrop, List.take_append_drop]

/-- **Cached Horner Blocks 1–4 (`ops 230..299`, cost 2419):** pushes
    `hc16 :: hc8 :: h8nx :: h4po` (all 24B packed) onto `base16`. -/
private theorem air_phase_cache4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat)
    (ap h4s0 h4s4 yb ssl s2 s1 s0 : ByteArray) (alpha : EF3) (al nf nxt col r : ByteArray)
    (rest alt : List ByteArray) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (halpha : alpha.canonical) (hcolSz : col.size = 768) (hnxtSz : nxt.size = 288)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical)
    (hnxtC : ∀ i < 8, (decodeEF3_24 (nxt.extract (24 * i) (24 * (i + 1)))).canonical) :
    let getC := fun i => decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))
    let getN := fun i => decodeEF3_24 (nxt.extract (24 * i) (24 * (i + 1)))
    let h4po := EF3.horner alpha ((List.range 4).map fun j => getC (24 + j))
    let h8nx := EF3.horner alpha ((List.range 8).map fun j => getN j)
    let hc8 := EF3.horner alpha ((List.range 8).map fun j => getC (8 + j))
    let hc16 := EF3.horner alpha ((List.range 8).map fun j => getC (16 + j))
    RunsTo 2419
      { ops := v2FnOps_113, ip := 230, codeSep := cs,
        stack := ap :: h4s0 :: h4s4 :: yb :: ssl :: s2 :: s1 :: s0 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 299, codeSep := cs,
        stack := encodeEF3_24 hc16 :: encodeEF3_24 hc8 :: encodeEF3_24 h8nx :: encodeEF3_24 h4po ::
                 ap :: h4s0 :: h4s4 :: yb :: ssl :: s2 :: s1 :: s0 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk42 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x2a]) = some v2FnBody_42 from rfl)
  have hlk13 := v2FnLookup_of_hasTable htbl v2FnLookup_13
  have hlk2 := v2FnLookup_of_hasTable htbl v2FnLookup_2
  have hlk48 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x30]) = some v2FnBody_48 from rfl)
  have hlk14 := v2FnLookup_of_hasTable htbl v2FnLookup_14
  let base := ap :: h4s0 :: h4s4 :: yb :: ssl :: s2 :: s1 :: s0 ::
              encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
              encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest
  let getC := fun i => decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))
  let getN := fun i => decodeEF3_24 (nxt.extract (24 * i) (24 * (i + 1)))
  let h4po := EF3.horner alpha ((List.range 4).map fun j => getC (24 + j))
  let h8nx := EF3.horner alpha ((List.range 8).map fun j => getN j)
  let hc8 := EF3.horner alpha ((List.range 8).map fun j => getC (8 + j))
  let hc16 := EF3.horner alpha ((List.range 8).map fun j => getC (16 + j))
  -- Block 1 (230..251, cost 356): h4po = H4(col[24..28])
  have h1 : RunsTo 356
      { ops := v2FnOps_113, ip := 230, codeSep := cs, stack := base, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 251, codeSep := cs, stack := encodeEF3_24 h4po :: base, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    let ch := (List.range 4).map (fun i => col.extract (576 + 24 * i) (576 + 24 * (i + 1)))
    have hslice : (col.extract 576 col.size).extract 0 96 = concatBytes ch := by
      rw [air_ba_extract_extract col 576 col.size 0 96 (by omega) (Nat.le_refl _) (by decide) (by omega)]
      simpa [ch] using air_concatBytes_chunks24 col 576 4 (by omega)
    have hchSz : ∀ b ∈ ch, b.size = 24 := by
      intro b hb; rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
      have hi4 := List.mem_range.mp hi
      have h := air_ba_extract_size col (576 + 24 * i) (576 + 24 * (i + 1)) (by omega) (by omega)
      omega
    have hchEq : ∀ i < 4, col.extract (576 + 24 * i) (576 + 24 * (i + 1)) = col.extract (24 * (24 + i)) (24 * (24 + i + 1)) := by
      intro i _; congr 1 <;> omega
    have ⟨hV, hU⟩ := air_horner_pack17_canon alpha halpha (getC 24) [getC 25, getC 26, getC 27]
      (hcolC 24 (by decide)) (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> exact hcolC _ (by decide))
    have h4poEq : unpack17EF3 (hornerPack17 alpha (pack17 (getC 24)) ([getC 25, getC 26, getC 27].map pack17)) = h4po := by
      rw [hU]; rfl
    apply rt_cost
    · apply rt_smallInt 14 hact (ip113 230 (by decide)) (op113_c9 0 (by decide))
      apply rt_pick hcfg hact (ip113 231 (by decide)) (op113_c9 1 (by decide)) (fitsNum_small 14 (by decide)) rfl
      apply rt_push (.direct 2) (ByteArray.mk #[0x40, 0x02]) hcfg hact (ip113 232 (by decide)) (op113_c9 2 (by decide)) (by decide) (by decide)
      rw [← air_enc_576]
      apply rt_split hcfg hact (ip113 233 (by decide)) (op113_c9 3 (by decide)) (fitsNum_small 576 (by decide)) (by omega)
      apply rt_nip hact (ip113 234 (by decide)) (op113_c9 4 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hact (ip113 235 (by decide)) (op113_c9 5 (by decide)) (by decide) (by decide)
      rw [← air_enc_96]
      apply rt_split hcfg hact (ip113 236 (by decide)) (op113_c9 6 (by decide)) (fitsNum_small 96 (by decide))
        (by rw [air_ba_extract_size col 576 col.size (by omega) (Nat.le_refl _)]; omega)
      apply rt_drop hact (ip113 237 (by decide)) (op113_c9 7 (by decide))
      rw [hslice]
      apply rt_push (.direct 1) (ByteArray.mk #[0x2a]) hcfg hact (ip113 238 (by decide)) (op113_c9 8 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn42_PK24_TAIL_LOOP hact (ip113 239 (by decide)) (op113_c9 9 (by decide)) hlk42 decode_v2FnBody_42
        ⟨hcfg, htbl, rfl, rfl, ch, base, by simp [ch], hchSz, by simp [ch], rfl, rfl, rfl⟩
      simp only [ch, show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      rw [hchEq 0 (by decide), hchEq 1 (by decide), hchEq 2 (by decide), hchEq 3 (by decide)]
      apply rt_smallInt 4 hact (ip113 240 (by decide)) (op113_c9 10 (by decide))
      apply rt_smallInt 15 hact (ip113 241 (by decide)) (op113_c9 11 (by decide))
      apply rt_pick hcfg hact (ip113 242 (by decide)) (op113_c9 12 (by decide)) (fitsNum_small 15 (by decide)) rfl
      apply rt_smallInt 15 hact (ip113 243 (by decide)) (op113_c9 13 (by decide))
      apply rt_pick hcfg hact (ip113 244 (by decide)) (op113_c9 14 (by decide)) (fitsNum_small 15 (by decide)) rfl
      apply rt_smallInt 15 hact (ip113 245 (by decide)) (op113_c9 15 (by decide))
      apply rt_pick hcfg hact (ip113 246 (by decide)) (op113_c9 16 (by decide)) (fitsNum_small 15 (by decide)) rfl
      apply rt_smallInt 13 hact (ip113 247 (by decide)) (op113_c9 17 (by decide))
      apply rt_invoke cert_v2_fn13_ACCUM_COL17_LOOP hact (ip113 248 (by decide)) (op113_c9 18 (by decide)) hlk13 decode_v2FnBody_13
        ⟨hcfg, htbl, rfl, rfl, alpha, pack17 (getC 24), [getC 25, getC 26, getC 27].map pack17, base,
         halpha, by simp, by simp, hV, rfl, rfl, rfl⟩
      rw [h4poEq]
      apply rt_smallInt 2 hact (ip113 249 (by decide)) (op113_c9 19 (by decide))
      apply rt_invoke cert_v2_fn2_PK_EF hact (ip113 250 (by decide)) (op113_c9 20 (by decide)) hlk2 decode_v2FnBody_2
        ⟨hcfg, rfl, rfl, rfl, h4po, base, by rw [← h4poEq]; exact unpack17EF3_canonical _, rfl, rfl⟩
      exact runsTo_refl _
    · simp [ch]
  -- Block 2 (251..265, cost 685): h8nx = H8(nxt[0..8])
  have h2 : RunsTo 685
      { ops := v2FnOps_113, ip := 251, codeSep := cs, stack := encodeEF3_24 h4po :: base, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 265, codeSep := cs, stack := encodeEF3_24 h8nx :: encodeEF3_24 h4po :: base, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    let ch := (List.range 8).map (fun i => nxt.extract (24 * i) (24 * (i + 1)))
    have hchSz : ∀ b ∈ ch, b.size = 24 := by
      intro b hb; rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
      have hi8 := List.mem_range.mp hi
      have h := air_ba_extract_size nxt (24 * i) (24 * (i + 1)) (by omega) (by omega)
      omega
    have hsplit := air_split192_chunks8 nxt (by omega)
    have ⟨hV, hU⟩ := air_horner_pack17_canon alpha halpha (getN 0) [getN 1, getN 2, getN 3, getN 4, getN 5, getN 6, getN 7]
      (hnxtC 0 (by decide)) (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hnxtC _ (by decide))
    have h8nxEq : unpack17EF3 (hornerPack17 alpha (pack17 (getN 0)) ([getN 1, getN 2, getN 3, getN 4, getN 5, getN 6, getN 7].map pack17)) = h8nx := by
      rw [hU]; rfl
    apply rt_cost
    · apply rt_smallInt 14 hact (ip113 251 (by decide)) (op113_c9 21 (by decide))
      apply rt_pick hcfg hact (ip113 252 (by decide)) (op113_c9 22 (by decide)) (fitsNum_small 14 (by decide)) rfl
      rw [hsplit]
      apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (ip113 253 (by decide)) (op113_c9 23 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn48_SPLIT192_PK24_LOOP hact (ip113 254 (by decide)) (op113_c9 24 (by decide)) hlk48 decode_v2FnBody_48
        ⟨hcfg, htbl, rfl, rfl, rfl, ch, nxt.extract 192 nxt.size, _, by simp [ch], hchSz, rfl, rfl⟩
      simp only [ch, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (ip113 255 (by decide)) (op113_c9 25 (by decide)) (by decide) (by decide)
      rw [← air_enc_20]
      apply rt_pick hcfg hact (ip113 256 (by decide)) (op113_c9 26 (by decide)) (fitsNum_small 20 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (ip113 257 (by decide)) (op113_c9 27 (by decide)) (by decide) (by decide)
      rw [← air_enc_20]
      apply rt_pick hcfg hact (ip113 258 (by decide)) (op113_c9 28 (by decide)) (fitsNum_small 20 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (ip113 259 (by decide)) (op113_c9 29 (by decide)) (by decide) (by decide)
      rw [← air_enc_20]
      apply rt_pick hcfg hact (ip113 260 (by decide)) (op113_c9 30 (by decide)) (fitsNum_small 20 (by decide)) rfl
      apply rt_smallInt 13 hact (ip113 261 (by decide)) (op113_c9 31 (by decide))
      apply rt_invoke cert_v2_fn13_ACCUM_COL17_LOOP hact (ip113 262 (by decide)) (op113_c9 32 (by decide)) hlk13 decode_v2FnBody_13
        ⟨hcfg, htbl, rfl, rfl, alpha, pack17 (getN 0), [getN 1, getN 2, getN 3, getN 4, getN 5, getN 6, getN 7].map pack17, _,
         halpha, by simp, by simp, hV, rfl, rfl, rfl⟩
      rw [h8nxEq]
      apply rt_smallInt 2 hact (ip113 263 (by decide)) (op113_c9 33 (by decide))
      apply rt_invoke cert_v2_fn2_PK_EF hact (ip113 264 (by decide)) (op113_c9 34 (by decide)) hlk2 decode_v2FnBody_2
        ⟨hcfg, rfl, rfl, rfl, h8nx, _, by rw [← h8nxEq]; exact unpack17EF3_canonical _, rfl, rfl⟩
      exact runsTo_refl _
    · simp
  -- Block 3 (265..282, cost 690): hc8 = H8(col[8..16])
  have h3 : RunsTo 690
      { ops := v2FnOps_113, ip := 265, codeSep := cs, stack := encodeEF3_24 h8nx :: encodeEF3_24 h4po :: base, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 282, codeSep := cs, stack := encodeEF3_24 hc8 :: encodeEF3_24 h8nx :: encodeEF3_24 h4po :: base, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    let cTail := col.extract 192 col.size
    have hcTailSz : cTail.size = 576 := by rw [air_ba_extract_size col 192 col.size (by omega) (Nat.le_refl _)]; omega
    let ch := (List.range 8).map (fun i => cTail.extract (24 * i) (24 * (i + 1)))
    have hchSz : ∀ b ∈ ch, b.size = 24 := by
      intro b hb; rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
      have hi8 := List.mem_range.mp hi
      have h := air_ba_extract_size cTail (24 * i) (24 * (i + 1)) (by omega) (by omega)
      omega
    have hchEq : ∀ i < 8, cTail.extract (24 * i) (24 * (i + 1)) = col.extract (24 * (8 + i)) (24 * (8 + i + 1)) := by
      intro i hi
      have h := air_ba_extract_extract col 192 col.size (24 * i) (24 * (i + 1)) (by omega) (Nat.le_refl _) (by omega) (by omega)
      rw [show 192 + 24 * i = 24 * (8 + i) by omega, show 192 + 24 * (i + 1) = 24 * (8 + i + 1) by omega] at h; exact h
    have hsplit := air_split192_chunks8 cTail (by omega)
    have ⟨hV, hU⟩ := air_horner_pack17_canon alpha halpha (getC 8) [getC 9, getC 10, getC 11, getC 12, getC 13, getC 14, getC 15]
      (hcolC 8 (by decide)) (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hcolC _ (by decide))
    have hc8Eq : unpack17EF3 (hornerPack17 alpha (pack17 (getC 8)) ([getC 9, getC 10, getC 11, getC 12, getC 13, getC 14, getC 15].map pack17)) = hc8 := by
      rw [hU]; rfl
    apply rt_cost
    · apply rt_smallInt 16 hact (ip113 265 (by decide)) (op113_c10 0 (by decide))
      apply rt_pick hcfg hact (ip113 266 (by decide)) (op113_c10 1 (by decide)) (fitsNum_small 16 (by decide)) rfl
      apply rt_smallInt 14 hact (ip113 267 (by decide)) (op113_c10 2 (by decide))
      apply rt_invoke cert_v2_fn14_SPLIT_192 hact (ip113 268 (by decide)) (op113_c10 3 (by decide)) hlk14 decode_v2FnBody_14
        ⟨hcfg, rfl, rfl, rfl, col, _, by omega, rfl, rfl⟩
      apply rt_nip hact (ip113 269 (by decide)) (op113_c10 4 (by decide))
      rw [show col.extract 192 col.size = concatBytes ch ++ cTail.extract 192 cTail.size from hsplit]
      apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (ip113 270 (by decide)) (op113_c10 5 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn48_SPLIT192_PK24_LOOP hact (ip113 271 (by decide)) (op113_c10 6 (by decide)) hlk48 decode_v2FnBody_48
        ⟨hcfg, htbl, rfl, rfl, rfl, ch, cTail.extract 192 cTail.size, _, by simp [ch], hchSz, rfl, rfl⟩
      simp only [ch, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      rw [hchEq 0 (by decide), hchEq 1 (by decide), hchEq 2 (by decide), hchEq 3 (by decide),
          hchEq 4 (by decide), hchEq 5 (by decide), hchEq 6 (by decide), hchEq 7 (by decide)]
      apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (ip113 272 (by decide)) (op113_c10 7 (by decide)) (by decide) (by decide)
      rw [← air_enc_21]
      apply rt_pick hcfg hact (ip113 273 (by decide)) (op113_c10 8 (by decide)) (fitsNum_small 21 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (ip113 274 (by decide)) (op113_c10 9 (by decide)) (by decide) (by decide)
      rw [← air_enc_21]
      apply rt_pick hcfg hact (ip113 275 (by decide)) (op113_c10 10 (by decide)) (fitsNum_small 21 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (ip113 276 (by decide)) (op113_c10 11 (by decide)) (by decide) (by decide)
      rw [← air_enc_21]
      apply rt_pick hcfg hact (ip113 277 (by decide)) (op113_c10 12 (by decide)) (fitsNum_small 21 (by decide)) rfl
      apply rt_smallInt 13 hact (ip113 278 (by decide)) (op113_c10 13 (by decide))
      apply rt_invoke cert_v2_fn13_ACCUM_COL17_LOOP hact (ip113 279 (by decide)) (op113_c10 14 (by decide)) hlk13 decode_v2FnBody_13
        ⟨hcfg, htbl, rfl, rfl, alpha, pack17 (getC 8), [getC 9, getC 10, getC 11, getC 12, getC 13, getC 14, getC 15].map pack17, _,
         halpha, by simp, by simp, hV, rfl, rfl, rfl⟩
      rw [hc8Eq]
      apply rt_smallInt 2 hact (ip113 280 (by decide)) (op113_c10 15 (by decide))
      apply rt_invoke cert_v2_fn2_PK_EF hact (ip113 281 (by decide)) (op113_c10 16 (by decide)) hlk2 decode_v2FnBody_2
        ⟨hcfg, rfl, rfl, rfl, hc8, _, by rw [← hc8Eq]; exact unpack17EF3_canonical _, rfl, rfl⟩
      exact runsTo_refl _
    · simp
  -- Block 4 (282..299, cost 688): hc16 = H8(col[16..24])
  have h4 : RunsTo 688
      { ops := v2FnOps_113, ip := 282, codeSep := cs, stack := encodeEF3_24 hc8 :: encodeEF3_24 h8nx :: encodeEF3_24 h4po :: base, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 299, codeSep := cs, stack := encodeEF3_24 hc16 :: encodeEF3_24 hc8 :: encodeEF3_24 h8nx :: encodeEF3_24 h4po :: base, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    let cTail := col.extract 384 col.size
    have hcTailSz : cTail.size = 384 := by rw [air_ba_extract_size col 384 col.size (by omega) (Nat.le_refl _)]; omega
    let ch := (List.range 8).map (fun i => cTail.extract (24 * i) (24 * (i + 1)))
    have hchSz : ∀ b ∈ ch, b.size = 24 := by
      intro b hb; rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
      have hi8 := List.mem_range.mp hi
      have h := air_ba_extract_size cTail (24 * i) (24 * (i + 1)) (by omega) (by omega)
      omega
    have hchEq : ∀ i < 8, cTail.extract (24 * i) (24 * (i + 1)) = col.extract (24 * (16 + i)) (24 * (16 + i + 1)) := by
      intro i hi
      have h := air_ba_extract_extract col 384 col.size (24 * i) (24 * (i + 1)) (by omega) (Nat.le_refl _) (by omega) (by omega)
      rw [show 384 + 24 * i = 24 * (16 + i) by omega, show 384 + 24 * (i + 1) = 24 * (16 + i + 1) by omega] at h; exact h
    have hsplit := air_split192_chunks8 cTail (by omega)
    have ⟨hV, hU⟩ := air_horner_pack17_canon alpha halpha (getC 16) [getC 17, getC 18, getC 19, getC 20, getC 21, getC 22, getC 23]
      (hcolC 16 (by decide)) (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hcolC _ (by decide))
    have hc16Eq : unpack17EF3 (hornerPack17 alpha (pack17 (getC 16)) ([getC 17, getC 18, getC 19, getC 20, getC 21, getC 22, getC 23].map pack17)) = hc16 := by
      rw [hU]; rfl
    apply rt_cost
    · apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (ip113 282 (by decide)) (op113_c10 17 (by decide)) (by decide) (by decide)
      rw [← air_enc_17]
      apply rt_pick hcfg hact (ip113 283 (by decide)) (op113_c10 18 (by decide)) (fitsNum_small 17 (by decide)) rfl
      apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x01]) hcfg hact (ip113 284 (by decide)) (op113_c10 19 (by decide)) (by decide) (by decide)
      rw [← air_enc_384]
      apply rt_split hcfg hact (ip113 285 (by decide)) (op113_c10 20 (by decide)) (fitsNum_small 384 (by decide)) (by omega)
      apply rt_nip hact (ip113 286 (by decide)) (op113_c10 21 (by decide))
      rw [show col.extract 384 col.size = concatBytes ch ++ cTail.extract 192 cTail.size from hsplit]
      apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (ip113 287 (by decide)) (op113_c10 22 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn48_SPLIT192_PK24_LOOP hact (ip113 288 (by decide)) (op113_c10 23 (by decide)) hlk48 decode_v2FnBody_48
        ⟨hcfg, htbl, rfl, rfl, rfl, ch, cTail.extract 192 cTail.size, _, by simp [ch], hchSz, rfl, rfl⟩
      simp only [ch, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      rw [hchEq 0 (by decide), hchEq 1 (by decide), hchEq 2 (by decide), hchEq 3 (by decide),
          hchEq 4 (by decide), hchEq 5 (by decide), hchEq 6 (by decide), hchEq 7 (by decide)]
      apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (ip113 289 (by decide)) (op113_c10 24 (by decide)) (by decide) (by decide)
      rw [← air_enc_22]
      apply rt_pick hcfg hact (ip113 290 (by decide)) (op113_c10 25 (by decide)) (fitsNum_small 22 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (ip113 291 (by decide)) (op113_c10 26 (by decide)) (by decide) (by decide)
      rw [← air_enc_22]
      apply rt_pick hcfg hact (ip113 292 (by decide)) (op113_c10 27 (by decide)) (fitsNum_small 22 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (ip113 293 (by decide)) (op113_c10 28 (by decide)) (by decide) (by decide)
      rw [← air_enc_22]
      apply rt_pick hcfg hact (ip113 294 (by decide)) (op113_c10 29 (by decide)) (fitsNum_small 22 (by decide)) rfl
      apply rt_smallInt 13 hact (ip113 295 (by decide)) (op113_c10 30 (by decide))
      apply rt_invoke cert_v2_fn13_ACCUM_COL17_LOOP hact (ip113 296 (by decide)) (op113_c10 31 (by decide)) hlk13 decode_v2FnBody_13
        ⟨hcfg, htbl, rfl, rfl, alpha, pack17 (getC 16), [getC 17, getC 18, getC 19, getC 20, getC 21, getC 22, getC 23].map pack17, _,
         halpha, by simp, by simp, hV, rfl, rfl, rfl⟩
      rw [hc16Eq]
      apply rt_smallInt 2 hact (ip113 297 (by decide)) (op113_c10 32 (by decide))
      apply rt_invoke cert_v2_fn2_PK_EF hact (ip113 298 (by decide)) (op113_c10 33 (by decide)) hlk2 decode_v2FnBody_2
        ⟨hcfg, rfl, rfl, rfl, hc16, _, by rw [← hc16Eq]; exact unpack17EF3_canonical _, rfl, rfl⟩
      exact runsTo_refl _
    · simp
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans h1 h2) (runsTo_trans h3 h4))

/-- Helper: `mePacked` + `hornerPack17` equals `EF3.horner alpha (meSpec #[x0..x7])`. -/
private theorem air_me_horner_helper (alpha : EF3) (ha : alpha.canonical)
    (b0 b1 b2 b3 b4 b5 b6 b7 : ByteArray)
    (h0 : (decodeEF3_24 b0).canonical) (h1 : (decodeEF3_24 b1).canonical)
    (h2 : (decodeEF3_24 b2).canonical) (h3 : (decodeEF3_24 b3).canonical)
    (h4 : (decodeEF3_24 b4).canonical) (h5 : (decodeEF3_24 b5).canonical)
    (h6 : (decodeEF3_24 b6).canonical) (h7 : (decodeEF3_24 b7).canonical) :
    let x0 := decodeEF3_24 b0; let x1 := decodeEF3_24 b1; let x2 := decodeEF3_24 b2; let x3 := decodeEF3_24 b3
    let x4 := decodeEF3_24 b4; let x5 := decodeEF3_24 b5; let x6 := decodeEF3_24 b6; let x7 := decodeEF3_24 b7
    let (y0, y1, y2, y3, y4, y5, y6, y7) :=
      mePacked (pack17 x0) (pack17 x1) (pack17 x2) (pack17 x3)
               (pack17 x4) (pack17 x5) (pack17 x6) (pack17 x7)
    let me := meSpec #[x0, x1, x2, x3, x4, x5, x6, x7]
    HornerValid alpha y0 [y1, y2, y3, y4, y5, y6, y7] ∧
    unpack17EF3 (hornerPack17 alpha y0 [y1, y2, y3, y4, y5, y6, y7]) =
      EF3.horner alpha ((List.range 8).map fun j => me.getD j EF3.zero) := by
  have hme := mePacked_props (decodeEF3_24 b0) (decodeEF3_24 b1) (decodeEF3_24 b2) (decodeEF3_24 b3)
                             (decodeEF3_24 b4) (decodeEF3_24 b5) (decodeEF3_24 b6) (decodeEF3_24 b7)
                             h0 h1 h2 h3 h4 h5 h6 h7
  dsimp only at hme ⊢
  generalize mePacked (pack17 (decodeEF3_24 b0)) (pack17 (decodeEF3_24 b1)) (pack17 (decodeEF3_24 b2))
                      (pack17 (decodeEF3_24 b3)) (pack17 (decodeEF3_24 b4)) (pack17 (decodeEF3_24 b5))
                      (pack17 (decodeEF3_24 b6)) (pack17 (decodeEF3_24 b7)) = m at hme ⊢
  rcases hme with ⟨b0B, b1B, b2B, b3B, b4B, b5B, b6B, b7B, u0, u1, u2, u3, u4, u5, u6, u7⟩
  have hcs : ∀ c ∈ [m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2.1, m.2.2.2.2.2.2.1, m.2.2.2.2.2.2.2],
      PackedBound (21 * PNat) c := by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have ⟨hV, hU⟩ := hornerPack17_eq_ef3Horner alpha ha (21 * PNat) (21 * PNat) (by decide) (by decide)
    m.1 [m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2.1, m.2.2.2.2.2.2.1, m.2.2.2.2.2.2.2] b0B hcs
  refine ⟨hV, ?_⟩
  rw [hU]
  simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil]
  rw [u0, u1, u2, u3, u4, u5, u6, u7]

/-- **Cached `M_E`-Horner Blocks `hmy0, hmy1, hmy2` (`ops 299..350`, cost 2501):** pushes
    `hmy2 :: hmy1 :: hmy0` (all 24B packed) onto `base20`, completing `frame23`. -/
private theorem air_phase_cache_hmy (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat)
    (hc16 hc8 h8nx h4po ap h4s0 h4s4 yb ssl s2 s1 s0 : ByteArray) (alpha : EF3) (al nf nxt col r : ByteArray)
    (rest alt : List ByteArray) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (halpha : alpha.canonical) (hybSz : yb.size = 768)
    (hybC : ∀ i < 24, (decodeEF3_24 (yb.extract (24 * i) (24 * (i + 1)))).canonical) :
    let getY := fun i => decodeEF3_24 (yb.extract (24 * i) (24 * (i + 1)))
    let meY0 := meSpec (Array.ofFn (n := 8) fun i => getY i.val)
    let meY1 := meSpec (Array.ofFn (n := 8) fun i => getY (8 + i.val))
    let meY2 := meSpec (Array.ofFn (n := 8) fun i => getY (16 + i.val))
    let hmy0 := EF3.horner alpha ((List.range 8).map fun j => meY0.getD j EF3.zero)
    let hmy1 := EF3.horner alpha ((List.range 8).map fun j => meY1.getD j EF3.zero)
    let hmy2 := EF3.horner alpha ((List.range 8).map fun j => meY2.getD j EF3.zero)
    RunsTo 2501
      { ops := v2FnOps_113, ip := 299, codeSep := cs,
        stack := hc16 :: hc8 :: h8nx :: h4po :: ap :: h4s0 :: h4s4 :: yb :: ssl :: s2 :: s1 :: s0 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 350, codeSep := cs,
        stack := encodeEF3_24 hmy2 :: encodeEF3_24 hmy1 :: encodeEF3_24 hmy0 ::
                 hc16 :: hc8 :: h8nx :: h4po :: ap :: h4s0 :: h4s4 :: yb :: ssl :: s2 :: s1 :: s0 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk14 := v2FnLookup_of_hasTable htbl v2FnLookup_14
  have hlk68 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x44]) = some v2FnBody_68 from rfl)
  have hlk2 := v2FnLookup_of_hasTable htbl v2FnLookup_2
  let base := hc16 :: hc8 :: h8nx :: h4po :: ap :: h4s0 :: h4s4 :: yb :: ssl :: s2 :: s1 :: s0 ::
              encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
              encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest
  let yB := fun i => yb.extract (24 * i) (24 * (i + 1))
  let getY := fun i => decodeEF3_24 (yB i)
  have hyBSz : ∀ i < 24, (yB i).size = 24 := fun i hi => by
    have h := air_ba_extract_size yb (24 * i) (24 * (i + 1)) (by omega) (by omega)
    dsimp only [yB]; omega
  have hybSlice : ∀ (k : Nat), k ≤ 16 →
      yb.extract (24 * k) (24 * k + 192) = concatBytes [yB k, yB (k+1), yB (k+2), yB (k+3), yB (k+4), yB (k+5), yB (k+6), yB (k+7)] := by
    intro k hk
    have h := air_concatBytes_chunks24 yb (24 * k) 8 (by omega)
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] at h
    simp only [List.map_cons, List.map_nil] at h
    have heq : ∀ j : Nat, yb.extract (24 * k + 24 * j) (24 * k + 24 * (j + 1)) = yB (k + j) := fun j => by
      dsimp only [yB]; congr 1 <;> omega
    rw [heq 0, heq 1, heq 2, heq 3, heq 4, heq 5, heq 6, heq 7] at h
    simpa [Nat.add_zero] using h
  have hArr8 : ∀ (f : Nat → EF3),
      Array.ofFn (n := 8) (fun i => f i.val) = #[f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7] := fun f => rfl
  let meY0 := meSpec (Array.ofFn (n := 8) fun i => getY i.val)
  let meY1 := meSpec (Array.ofFn (n := 8) fun i => getY (8 + i.val))
  let meY2 := meSpec (Array.ofFn (n := 8) fun i => getY (16 + i.val))
  let hmy0 := EF3.horner alpha ((List.range 8).map fun j => meY0.getD j EF3.zero)
  let hmy1 := EF3.horner alpha ((List.range 8).map fun j => meY1.getD j EF3.zero)
  let hmy2 := EF3.horner alpha ((List.range 8).map fun j => meY2.getD j EF3.zero)
  -- Block 1 (299..314, cost 831): hmy0
  have h1 : RunsTo 831
      { ops := v2FnOps_113, ip := 299, codeSep := cs, stack := base, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 314, codeSep := cs, stack := encodeEF3_24 hmy0 :: base, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have ⟨hV, hU⟩ := air_me_horner_helper alpha halpha (yB 0) (yB 1) (yB 2) (yB 3) (yB 4) (yB 5) (yB 6) (yB 7)
      (hybC 0 (by decide)) (hybC 1 (by decide)) (hybC 2 (by decide)) (hybC 3 (by decide))
      (hybC 4 (by decide)) (hybC 5 (by decide)) (hybC 6 (by decide)) (hybC 7 (by decide))
    have hme0Eq : EF3.horner alpha ((List.range 8).map fun j =>
        (meSpec #[getY 0, getY 1, getY 2, getY 3, getY 4, getY 5, getY 6, getY 7]).getD j EF3.zero) = hmy0 := by
      dsimp only [hmy0, meY0]; rw [hArr8 (fun i => getY i)]
    rw [hme0Eq] at hU
    apply rt_cost
    · apply rt_smallInt 7 hact (ip113 299 (by decide)) (op113_c11 0 (by decide))
      apply rt_pick hcfg hact (ip113 300 (by decide)) (op113_c11 1 (by decide)) (fitsNum_small 7 (by decide)) rfl
      apply rt_smallInt 14 hact (ip113 301 (by decide)) (op113_c11 2 (by decide))
      apply rt_invoke cert_v2_fn14_SPLIT_192 hact (ip113 302 (by decide)) (op113_c11 3 (by decide)) hlk14 decode_v2FnBody_14
        ⟨hcfg, rfl, rfl, rfl, yb, base, by omega, rfl, rfl⟩
      apply rt_drop hact (ip113 303 (by decide)) (op113_c11 4 (by decide))
      rw [show yb.extract 0 192 = concatBytes [yB 0, yB 1, yB 2, yB 3, yB 4, yB 5, yB 6, yB 7] from hybSlice 0 (by decide)]
      apply rt_smallInt 15 hact (ip113 304 (by decide)) (op113_c11 5 (by decide))
      apply rt_pick hcfg hact (ip113 305 (by decide)) (op113_c11 6 (by decide)) (fitsNum_small 15 (by decide)) rfl
      apply rt_smallInt 15 hact (ip113 306 (by decide)) (op113_c11 7 (by decide))
      apply rt_pick hcfg hact (ip113 307 (by decide)) (op113_c11 8 (by decide)) (fitsNum_small 15 (by decide)) rfl
      apply rt_smallInt 15 hact (ip113 308 (by decide)) (op113_c11 9 (by decide))
      apply rt_pick hcfg hact (ip113 309 (by decide)) (op113_c11 10 (by decide)) (fitsNum_small 15 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x44]) hcfg hact (ip113 310 (by decide)) (op113_c11 11 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn68_ME_AND_ACCUM hact (ip113 311 (by decide)) (op113_c11 12 (by decide)) hlk68 decode_v2FnBody_68
        ⟨hcfg, htbl, rfl, rfl, rfl, alpha, yB 0, yB 1, yB 2, yB 3, yB 4, yB 5, yB 6, yB 7, base, halpha,
         hyBSz 0 (by decide), hyBSz 1 (by decide), hyBSz 2 (by decide), hyBSz 3 (by decide),
         hyBSz 4 (by decide), hyBSz 5 (by decide), hyBSz 6 (by decide), hyBSz 7 (by decide), hV, rfl, rfl⟩
      rw [hU]
      apply rt_smallInt 2 hact (ip113 312 (by decide)) (op113_c11 13 (by decide))
      apply rt_invoke cert_v2_fn2_PK_EF hact (ip113 313 (by decide)) (op113_c11 14 (by decide)) hlk2 decode_v2FnBody_2
        ⟨hcfg, rfl, rfl, rfl, hmy0, base, by rw [← hU]; exact unpack17EF3_canonical _, rfl, rfl⟩
      exact runsTo_refl _
    · decide
  -- Block 2 (314..332, cost 836): hmy1
  have h2 : RunsTo 836
      { ops := v2FnOps_113, ip := 314, codeSep := cs, stack := encodeEF3_24 hmy0 :: base, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 332, codeSep := cs, stack := encodeEF3_24 hmy1 :: encodeEF3_24 hmy0 :: base, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have ⟨hV, hU⟩ := air_me_horner_helper alpha halpha (yB 8) (yB 9) (yB 10) (yB 11) (yB 12) (yB 13) (yB 14) (yB 15)
      (hybC 8 (by decide)) (hybC 9 (by decide)) (hybC 10 (by decide)) (hybC 11 (by decide))
      (hybC 12 (by decide)) (hybC 13 (by decide)) (hybC 14 (by decide)) (hybC 15 (by decide))
    have hme1Eq : EF3.horner alpha ((List.range 8).map fun j =>
        (meSpec #[getY 8, getY 9, getY 10, getY 11, getY 12, getY 13, getY 14, getY 15]).getD j EF3.zero) = hmy1 := by
      dsimp only [hmy1, meY1]; rw [hArr8 (fun i => getY (8 + i))]
    rw [hme1Eq] at hU
    have h192 : (yb.extract 192 yb.size).extract 0 192 = concatBytes [yB 8, yB 9, yB 10, yB 11, yB 12, yB 13, yB 14, yB 15] := by
      rw [air_ba_extract_extract yb 192 yb.size 0 192 (by omega) (Nat.le_refl _) (by decide) (by omega)]
      exact hybSlice 8 (by decide)
    apply rt_cost
    · apply rt_smallInt 8 hact (ip113 314 (by decide)) (op113_c11 15 (by decide))
      apply rt_pick hcfg hact (ip113 315 (by decide)) (op113_c11 16 (by decide)) (fitsNum_small 8 (by decide)) rfl
      apply rt_smallInt 14 hact (ip113 316 (by decide)) (op113_c11 17 (by decide))
      apply rt_invoke cert_v2_fn14_SPLIT_192 hact (ip113 317 (by decide)) (op113_c11 18 (by decide)) hlk14 decode_v2FnBody_14
        ⟨hcfg, rfl, rfl, rfl, yb, _, by omega, rfl, rfl⟩
      apply rt_nip hact (ip113 318 (by decide)) (op113_c11 19 (by decide))
      apply rt_smallInt 14 hact (ip113 319 (by decide)) (op113_c11 20 (by decide))
      apply rt_invoke cert_v2_fn14_SPLIT_192 hact (ip113 320 (by decide)) (op113_c11 21 (by decide)) hlk14 decode_v2FnBody_14
        ⟨hcfg, rfl, rfl, rfl, yb.extract 192 yb.size, _, by rw [air_ba_extract_size yb 192 yb.size (by omega) (Nat.le_refl _)]; omega, rfl, rfl⟩
      apply rt_drop hact (ip113 321 (by decide)) (op113_c11 22 (by decide))
      rw [h192]
      apply rt_smallInt 16 hact (ip113 322 (by decide)) (op113_c11 23 (by decide))
      apply rt_pick hcfg hact (ip113 323 (by decide)) (op113_c11 24 (by decide)) (fitsNum_small 16 (by decide)) rfl
      apply rt_smallInt 16 hact (ip113 324 (by decide)) (op113_c11 25 (by decide))
      apply rt_pick hcfg hact (ip113 325 (by decide)) (op113_c11 26 (by decide)) (fitsNum_small 16 (by decide)) rfl
      apply rt_smallInt 16 hact (ip113 326 (by decide)) (op113_c11 27 (by decide))
      apply rt_pick hcfg hact (ip113 327 (by decide)) (op113_c11 28 (by decide)) (fitsNum_small 16 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x44]) hcfg hact (ip113 328 (by decide)) (op113_c11 29 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn68_ME_AND_ACCUM hact (ip113 329 (by decide)) (op113_c11 30 (by decide)) hlk68 decode_v2FnBody_68
        ⟨hcfg, htbl, rfl, rfl, rfl, alpha, yB 8, yB 9, yB 10, yB 11, yB 12, yB 13, yB 14, yB 15, _, halpha,
         hyBSz 8 (by decide), hyBSz 9 (by decide), hyBSz 10 (by decide), hyBSz 11 (by decide),
         hyBSz 12 (by decide), hyBSz 13 (by decide), hyBSz 14 (by decide), hyBSz 15 (by decide), hV, rfl, rfl⟩
      rw [hU]
      apply rt_smallInt 2 hact (ip113 330 (by decide)) (op113_c11 31 (by decide))
      apply rt_invoke cert_v2_fn2_PK_EF hact (ip113 331 (by decide)) (op113_c11 32 (by decide)) hlk2 decode_v2FnBody_2
        ⟨hcfg, rfl, rfl, rfl, hmy1, _, by rw [← hU]; exact unpack17EF3_canonical _, rfl, rfl⟩
      exact runsTo_refl _
    · decide
  -- Block 3 (332..350, cost 834): hmy2
  have h3 : RunsTo 834
      { ops := v2FnOps_113, ip := 332, codeSep := cs, stack := encodeEF3_24 hmy1 :: encodeEF3_24 hmy0 :: base, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 350, codeSep := cs, stack := encodeEF3_24 hmy2 :: encodeEF3_24 hmy1 :: encodeEF3_24 hmy0 :: base, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have ⟨hV, hU⟩ := air_me_horner_helper alpha halpha (yB 16) (yB 17) (yB 18) (yB 19) (yB 20) (yB 21) (yB 22) (yB 23)
      (hybC 16 (by decide)) (hybC 17 (by decide)) (hybC 18 (by decide)) (hybC 19 (by decide))
      (hybC 20 (by decide)) (hybC 21 (by decide)) (hybC 22 (by decide)) (hybC 23 (by decide))
    have hme2Eq : EF3.horner alpha ((List.range 8).map fun j =>
        (meSpec #[getY 16, getY 17, getY 18, getY 19, getY 20, getY 21, getY 22, getY 23]).getD j EF3.zero) = hmy2 := by
      dsimp only [hmy2, meY2]; rw [hArr8 (fun i => getY (16 + i))]
    rw [hme2Eq] at hU
    have h384 : (yb.extract 384 yb.size).extract 0 192 = concatBytes [yB 16, yB 17, yB 18, yB 19, yB 20, yB 21, yB 22, yB 23] := by
      rw [air_ba_extract_extract yb 384 yb.size 0 192 (by omega) (Nat.le_refl _) (by decide) (by omega)]
      exact hybSlice 16 (by decide)
    apply rt_cost
    · apply rt_smallInt 9 hact (ip113 332 (by decide)) (op113_c12 0 (by decide))
      apply rt_pick hcfg hact (ip113 333 (by decide)) (op113_c12 1 (by decide)) (fitsNum_small 9 (by decide)) rfl
      apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x01]) hcfg hact (ip113 334 (by decide)) (op113_c12 2 (by decide)) (by decide) (by decide)
      rw [← air_enc_384]
      apply rt_split hcfg hact (ip113 335 (by decide)) (op113_c12 3 (by decide)) (fitsNum_small 384 (by decide)) (by omega)
      apply rt_nip hact (ip113 336 (by decide)) (op113_c12 4 (by decide))
      apply rt_smallInt 14 hact (ip113 337 (by decide)) (op113_c12 5 (by decide))
      apply rt_invoke cert_v2_fn14_SPLIT_192 hact (ip113 338 (by decide)) (op113_c12 6 (by decide)) hlk14 decode_v2FnBody_14
        ⟨hcfg, rfl, rfl, rfl, yb.extract 384 yb.size, _, by rw [air_ba_extract_size yb 384 yb.size (by omega) (Nat.le_refl _)]; omega, rfl, rfl⟩
      apply rt_drop hact (ip113 339 (by decide)) (op113_c12 7 (by decide))
      rw [h384]
      apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (ip113 340 (by decide)) (op113_c12 8 (by decide)) (by decide) (by decide)
      rw [← air_enc_17]
      apply rt_pick hcfg hact (ip113 341 (by decide)) (op113_c12 9 (by decide)) (fitsNum_small 17 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (ip113 342 (by decide)) (op113_c12 10 (by decide)) (by decide) (by decide)
      rw [← air_enc_17]
      apply rt_pick hcfg hact (ip113 343 (by decide)) (op113_c12 11 (by decide)) (fitsNum_small 17 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (ip113 344 (by decide)) (op113_c12 12 (by decide)) (by decide) (by decide)
      rw [← air_enc_17]
      apply rt_pick hcfg hact (ip113 345 (by decide)) (op113_c12 13 (by decide)) (fitsNum_small 17 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x44]) hcfg hact (ip113 346 (by decide)) (op113_c12 14 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn68_ME_AND_ACCUM hact (ip113 347 (by decide)) (op113_c12 15 (by decide)) hlk68 decode_v2FnBody_68
        ⟨hcfg, htbl, rfl, rfl, rfl, alpha, yB 16, yB 17, yB 18, yB 19, yB 20, yB 21, yB 22, yB 23, _, halpha,
         hyBSz 16 (by decide), hyBSz 17 (by decide), hyBSz 18 (by decide), hyBSz 19 (by decide),
         hyBSz 20 (by decide), hyBSz 21 (by decide), hyBSz 22 (by decide), hyBSz 23 (by decide), hV, rfl, rfl⟩
      rw [hU]
      apply rt_smallInt 2 hact (ip113 348 (by decide)) (op113_c12 16 (by decide))
      apply rt_invoke cert_v2_fn2_PK_EF hact (ip113 349 (by decide)) (op113_c12 17 (by decide)) hlk2 decode_v2FnBody_2
        ⟨hcfg, rfl, rfl, rfl, hmy2, _, by rw [← hU]; exact unpack17EF3_canonical _, rfl, rfl⟩
      exact runsTo_refl _
    · decide
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans h1 h2) h3)

/-- **Phase 0 Part A (`ops 350..405`, cost 1283):** evaluates the first 32 Phase-0 constraints
    (3 full external rounds + 2×4 Merkle routing constraints). -/
private theorem air_phase0_a (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat)
    (hmy2 hmy1 hmy0 hc16 hc8 h8nx h4po a2 a3 a4 a8 a28 a32 h4s0 h4s4 isSlot0 isSlot1 notSlot0 alpha : EF3)
    (yb s2 s1 s0 a2k a1k a0k nf nxt col r : ByteArray)
    (rest alt : List ByteArray) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (hmy2C : hmy2.canonical) (hmy1C : hmy1.canonical) (hmy0C : hmy0.canonical)
    (hc16C : hc16.canonical) (hc8C : hc8.canonical) (h8nxC : h8nx.canonical) (h4poC : h4po.canonical)
    (ha2C : a2.canonical) (ha3C : a3.canonical) (ha4C : a4.canonical)
    (ha8C : a8.canonical) (ha28C : a28.canonical) (ha32C : a32.canonical)
    (h4s0C : h4s0.canonical) (h4s4C : h4s4.canonical)
    (hs0C : isSlot0.canonical) (hs1C : isSlot1.canonical) (hns0C : notSlot0.canonical) (halpha : alpha.canonical)
    (hcolSz : col.size = 768) (hcol28C : (decodeEF3_24 (col.extract 672 696)).canonical) :
    let ap := encodeEF3_24 a2 ++ (encodeEF3_24 a3 ++ (encodeEF3_24 a4 ++ (encodeEF3_24 a8 ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32))))
    let ssl := encodeEF3_24 isSlot0 ++ (encodeEF3_24 isSlot1 ++ encodeEF3_24 notSlot0)
    let frame := encodeEF3_24 hmy2 :: encodeEF3_24 hmy1 :: encodeEF3_24 hmy0 ::
                 encodeEF3_24 hc16 :: encodeEF3_24 hc8 :: encodeEF3_24 h8nx :: encodeEF3_24 h4po ::
                 ap :: encodeEF3_24 h4s0 :: encodeEF3_24 h4s4 :: yb :: ssl ::
                 s2 :: s1 :: s0 :: a2k :: a1k :: a0k :: encodeEF3_24 alpha :: nf :: nxt :: col :: r :: rest
    let c28 := decodeEF3_24 (col.extract 672 696)
    let p0 := EF3.mul (EF3.sub hc8 hmy0) a8
    let p0 := EF3.mul (EF3.add p0 (EF3.sub hc16 hmy1)) a8
    let p0 := EF3.mul (EF3.add p0 (EF3.sub h8nx hmy2)) a4
    let p0 := EF3.mul (EF3.add p0 (EF3.mul (EF3.mul notSlot0 (EF3.oneMinus c28)) (EF3.sub h4s0 h4po))) a4
    let p0 := EF3.mul (EF3.add p0 (EF3.mul (EF3.mul notSlot0 c28) (EF3.sub h4s4 h4po))) alpha
    RunsTo 1407
      { ops := v2FnOps_113, ip := 350, codeSep := cs, stack := frame, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 405, codeSep := cs,
        stack := encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk3 := v2FnLookup_of_hasTable htbl v2FnLookup_3
  have hlk20 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x14]) = some v2FnBody_20 from rfl)
  have hlk25 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x19]) = some v2FnBody_25 from rfl)
  have hlk1 := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hlk77 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x4d]) = some v2FnBody_77 from rfl)
  have hlk21 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x15]) = some v2FnBody_21 from rfl)
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hlk11 := v2FnLookup_of_hasTable htbl v2FnLookup_11
  have hlk15 := v2FnLookup_of_hasTable htbl v2FnLookup_15
  have ⟨hapSz, _, _, hap4, hap8, _, _⟩ := air_ap_extracts a2 a3 a4 a8 a28 a32 ha2C ha3C ha4C ha8C ha28C ha32C
  have ⟨hsslSz, _, _, hsslNs0⟩ := air_ssl_extracts isSlot0 isSlot1 notSlot0 hs0C hs1C hns0C
  let ap := encodeEF3_24 a2 ++ (encodeEF3_24 a3 ++ (encodeEF3_24 a4 ++ (encodeEF3_24 a8 ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32))))
  let ssl := encodeEF3_24 isSlot0 ++ (encodeEF3_24 isSlot1 ++ encodeEF3_24 notSlot0)
  have hapSz' : ap.size = 144 := hapSz
  have hsslSz' : ssl.size = 72 := hsslSz
  let frame := encodeEF3_24 hmy2 :: encodeEF3_24 hmy1 :: encodeEF3_24 hmy0 ::
               encodeEF3_24 hc16 :: encodeEF3_24 hc8 :: encodeEF3_24 h8nx :: encodeEF3_24 h4po ::
               ap :: encodeEF3_24 h4s0 :: encodeEF3_24 h4s4 :: yb :: ssl ::
               s2 :: s1 :: s0 :: a2k :: a1k :: a0k :: encodeEF3_24 alpha :: nf :: nxt :: col :: r :: rest
  let c28 := decodeEF3_24 (col.extract 672 696)
  let p1 := EF3.mul (EF3.sub hc8 hmy0) a8
  let p2 := EF3.mul (EF3.add p1 (EF3.sub hc16 hmy1)) a8
  let p3 := EF3.mul (EF3.add p2 (EF3.sub h8nx hmy2)) a4
  let p4 := EF3.mul (EF3.add p3 (EF3.mul (EF3.mul notSlot0 (EF3.oneMinus c28)) (EF3.sub h4s0 h4po))) a4
  let p5 := EF3.mul (EF3.add p4 (EF3.mul (EF3.mul notSlot0 c28) (EF3.sub h4s4 h4po))) alpha
  have hsz24 : ∀ x : EF3, 24 ≤ (encodeEF3_24 x).size := fun x => by rw [encodeEF3_24_size]; decide
  -- ops 350..370 (cost 402)
  have hA : RunsTo 402
      { ops := v2FnOps_113, ip := 350, codeSep := cs, stack := frame, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 370, codeSep := cs,
        stack := encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_smallInt 4 hact (ip113 350 (by decide)) (op113_c12 18 (by decide))
      apply rt_smallInt 3 hact (ip113 351 (by decide)) (op113_c12 19 (by decide))
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (ip113 352 (by decide)) (op113_c12 20 (by decide)) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 4, encodeEF3_24 hc8, frame, fitsNum_small 4 (by decide), rfl, hsz24 _, rfl, rfl⟩
      rw [air_decode_encodeEF3_24_extract0 hc8 hc8C]
      apply rt_smallInt 5 hact (ip113 353 (by decide)) (op113_c12 21 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (ip113 354 (by decide)) (op113_c12 22 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn20_PICK0_SUBE hact (ip113 355 (by decide)) (op113_c12 23 (by decide)) hlk20 decode_v2FnBody_20
        ⟨hcfg, htbl, rfl, rfl, rfl, 5, encodeEF3_24 hmy0, hc8, frame, fitsNum_small 5 (by decide), hc8C, rfl, hsz24 _,
         by rw [air_decode_encodeEF3_24_extract0 hmy0 hmy0C]; exact hmy0C, rfl, rfl⟩
      rw [air_decode_encodeEF3_24_extract0 hmy0 hmy0C]
      apply rt_smallInt 10 hact (ip113 356 (by decide)) (op113_c12 24 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (ip113 357 (by decide)) (op113_c12 25 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn25_PICK_OFF72_MULE hact (ip113 358 (by decide)) (op113_c12 26 (by decide)) hlk25 decode_v2FnBody_25
        ⟨hcfg, htbl, rfl, rfl, rfl, 10, ap, EF3.sub hc8 hmy0, frame, fitsNum_small 10 (by decide), EF3.sub_canonical _ _, rfl, by omega,
         by rw [hap8]; exact ha8C, rfl, rfl⟩
      rw [hap8]
      apply rt_smallInt 6 hact (ip113 359 (by decide)) (op113_c12 27 (by decide))
      apply rt_smallInt 3 hact (ip113 360 (by decide)) (op113_c12 28 (by decide))
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (ip113 361 (by decide)) (op113_c12 29 (by decide)) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 6, encodeEF3_24 hc16, _, fitsNum_small 6 (by decide), rfl, hsz24 _, rfl, rfl⟩
      rw [air_decode_encodeEF3_24_extract0 hc16 hc16C]
      apply rt_smallInt 7 hact (ip113 362 (by decide)) (op113_c12 30 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (ip113 363 (by decide)) (op113_c12 31 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn20_PICK0_SUBE hact (ip113 364 (by decide)) (op113_c12 32 (by decide)) hlk20 decode_v2FnBody_20
        ⟨hcfg, htbl, rfl, rfl, rfl, 7, encodeEF3_24 hmy1, hc16, _, fitsNum_small 7 (by decide), hc16C, rfl, hsz24 _,
         by rw [air_decode_encodeEF3_24_extract0 hmy1 hmy1C]; exact hmy1C, rfl, rfl⟩
      rw [air_decode_encodeEF3_24_extract0 hmy1 hmy1C]
      apply rt_smallInt 1 hact (ip113 365 (by decide)) (op113_c12 33 (by decide))
      apply rt_invoke cert_v2_fn1_ADDE hact (ip113 366 (by decide)) (op113_c12 34 (by decide)) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, p1, EF3.sub hc16 hmy1, frame, EF3.mul_canonical _ _, EF3.sub_canonical _ _, rfl, rfl⟩
      apply rt_smallInt 10 hact (ip113 367 (by decide)) (op113_c12 35 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (ip113 368 (by decide)) (op113_c12 36 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn25_PICK_OFF72_MULE hact (ip113 369 (by decide)) (op113_c12 37 (by decide)) hlk25 decode_v2FnBody_25
        ⟨hcfg, htbl, rfl, rfl, rfl, 10, ap, EF3.add p1 (EF3.sub hc16 hmy1), frame, fitsNum_small 10 (by decide), EF3.add_canonical _ _, rfl, by omega,
         by rw [hap8]; exact ha8C, rfl, rfl⟩
      rw [hap8]
      exact runsTo_refl _
    · decide
  -- ops 370..405 (cost 1005)
  have hB : RunsTo 1005
      { ops := v2FnOps_113, ip := 370, codeSep := cs,
        stack := encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 405, codeSep := cs,
        stack := encodeScriptNum p5.c2 :: encodeScriptNum p5.c1 :: encodeScriptNum p5.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_smallInt 8 hact (ip113 370 (by decide)) (op113_c13 0 (by decide))
      apply rt_smallInt 3 hact (ip113 371 (by decide)) (op113_c13 1 (by decide))
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (ip113 372 (by decide)) (op113_c13 2 (by decide)) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 8, encodeEF3_24 h8nx, _, fitsNum_small 8 (by decide), rfl, hsz24 _, rfl, rfl⟩
      rw [air_decode_encodeEF3_24_extract0 h8nx h8nxC]
      apply rt_smallInt 6 hact (ip113 373 (by decide)) (op113_c13 3 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (ip113 374 (by decide)) (op113_c13 4 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn20_PICK0_SUBE hact (ip113 375 (by decide)) (op113_c13 5 (by decide)) hlk20 decode_v2FnBody_20
        ⟨hcfg, htbl, rfl, rfl, rfl, 6, encodeEF3_24 hmy2, h8nx, _, fitsNum_small 6 (by decide), h8nxC, rfl, hsz24 _,
         by rw [air_decode_encodeEF3_24_extract0 hmy2 hmy2C]; exact hmy2C, rfl, rfl⟩
      rw [air_decode_encodeEF3_24_extract0 hmy2 hmy2C]
      apply rt_push (.direct 1) (ByteArray.mk #[0x4d]) hcfg hact (ip113 376 (by decide)) (op113_c13 6 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn77_COMBO_64_16_PICK hact (ip113 377 (by decide)) (op113_c13 7 (by decide)) hlk77 decode_v2FnBody_77
        ⟨hcfg, htbl, rfl, rfl, rfl, p2, EF3.sub h8nx hmy2, ap, ssl, col, frame,
         EF3.mul_canonical _ _, EF3.sub_canonical _ _, rfl, by omega, by rw [hap4]; exact ha4C,
         rfl, by omega, rfl, rfl, rfl⟩
      rw [hap4, hsslNs0, ← air_enc_672]
      apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (ip113 378 (by decide)) (op113_c13 8 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn21_GET_ONE_M_MULE hact (ip113 379 (by decide)) (op113_c13 9 (by decide)) hlk21 decode_v2FnBody_21
        ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, notSlot0, _, fitsNum_small 672 (by decide), by omega, hns0C, hcol28C, rfl, rfl⟩
      apply rt_smallInt 14 hact (ip113 380 (by decide)) (op113_c13 10 (by decide))
      apply rt_smallInt 3 hact (ip113 381 (by decide)) (op113_c13 11 (by decide))
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (ip113 382 (by decide)) (op113_c13 12 (by decide)) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 14, encodeEF3_24 h4s0, _, fitsNum_small 14 (by decide), rfl, hsz24 _, rfl, rfl⟩
      rw [air_decode_encodeEF3_24_extract0 h4s0 h4s0C]
      apply rt_smallInt 15 hact (ip113 383 (by decide)) (op113_c13 13 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (ip113 384 (by decide)) (op113_c13 14 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn20_PICK0_SUBE hact (ip113 385 (by decide)) (op113_c13 15 (by decide)) hlk20 decode_v2FnBody_20
        ⟨hcfg, htbl, rfl, rfl, rfl, 15, encodeEF3_24 h4po, h4s0, _, fitsNum_small 15 (by decide), h4s0C, rfl, hsz24 _,
         by rw [air_decode_encodeEF3_24_extract0 h4po h4poC]; exact h4poC, rfl, rfl⟩
      rw [air_decode_encodeEF3_24_extract0 h4po h4poC]
      apply rt_push .op0 ByteArray.empty hcfg hact (ip113 386 (by decide)) (op113_c13 16 (by decide)) (by decide) (by decide)
      rw [← air_enc_0]
      apply rt_invoke cert_v2_fn0_MULE hact (ip113 387 (by decide)) (op113_c13 17 (by decide)) hlk0 decode_v2FnBody_0
        ⟨hcfg, htbl, rfl, rfl, rfl, EF3.mul notSlot0 (EF3.sub EF3.one c28), EF3.sub h4s0 h4po, _,
         EF3.mul_canonical _ _, EF3.sub_canonical _ _, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x4d]) hcfg hact (ip113 388 (by decide)) (op113_c13 18 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn77_COMBO_64_16_PICK hact (ip113 389 (by decide)) (op113_c13 19 (by decide)) hlk77 decode_v2FnBody_77
        ⟨hcfg, htbl, rfl, rfl, rfl, p3, EF3.mul (EF3.mul notSlot0 (EF3.oneMinus c28)) (EF3.sub h4s0 h4po), ap, ssl, col, frame,
         EF3.mul_canonical _ _, EF3.mul_canonical _ _, rfl, by omega, by rw [hap4]; exact ha4C,
         rfl, by omega, rfl, rfl, rfl⟩
      rw [hap4, hsslNs0, ← air_enc_672]
      apply rt_smallInt 11 hact (ip113 390 (by decide)) (op113_c13 20 (by decide))
      apply rt_invoke cert_v2_fn11_GET_EF_MULE hact (ip113 391 (by decide)) (op113_c13 21 (by decide)) hlk11 decode_v2FnBody_11
        ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, notSlot0, _, fitsNum_small 672 (by decide), by omega, hns0C, hcol28C, rfl, rfl⟩
      apply rt_smallInt 15 hact (ip113 392 (by decide)) (op113_c13 22 (by decide))
      apply rt_smallInt 3 hact (ip113 393 (by decide)) (op113_c13 23 (by decide))
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (ip113 394 (by decide)) (op113_c13 24 (by decide)) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 15, encodeEF3_24 h4s4, _, fitsNum_small 15 (by decide), rfl, hsz24 _, rfl, rfl⟩
      rw [air_decode_encodeEF3_24_extract0 h4s4 h4s4C]
      apply rt_smallInt 15 hact (ip113 395 (by decide)) (op113_c13 25 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (ip113 396 (by decide)) (op113_c13 26 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn20_PICK0_SUBE hact (ip113 397 (by decide)) (op113_c13 27 (by decide)) hlk20 decode_v2FnBody_20
        ⟨hcfg, htbl, rfl, rfl, rfl, 15, encodeEF3_24 h4po, h4s4, _, fitsNum_small 15 (by decide), h4s4C, rfl, hsz24 _,
         by rw [air_decode_encodeEF3_24_extract0 h4po h4poC]; exact h4poC, rfl, rfl⟩
      rw [air_decode_encodeEF3_24_extract0 h4po h4poC]
      apply rt_push .op0 ByteArray.empty hcfg hact (ip113 398 (by decide)) (op113_c13 28 (by decide)) (by decide) (by decide)
      rw [← air_enc_0]
      apply rt_invoke cert_v2_fn0_MULE hact (ip113 399 (by decide)) (op113_c13 29 (by decide)) hlk0 decode_v2FnBody_0
        ⟨hcfg, htbl, rfl, rfl, rfl, EF3.mul notSlot0 c28, EF3.sub h4s4 h4po, _,
         EF3.mul_canonical _ _, EF3.sub_canonical _ _, rfl, rfl⟩
      apply rt_smallInt 1 hact (ip113 400 (by decide)) (op113_c13 30 (by decide))
      apply rt_invoke cert_v2_fn1_ADDE hact (ip113 401 (by decide)) (op113_c13 31 (by decide)) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, p4, EF3.mul (EF3.mul notSlot0 c28) (EF3.sub h4s4 h4po), frame,
         EF3.mul_canonical _ _, EF3.mul_canonical _ _, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (ip113 402 (by decide)) (op113_c13 32 (by decide)) (by decide) (by decide)
      rw [← air_enc_21]
      apply rt_smallInt 15 hact (ip113 403 (by decide)) (op113_c13 33 (by decide))
      apply rt_invoke cert_v2_fn15_PICK0_MULE hact (ip113 404 (by decide)) (op113_c13 34 (by decide)) hlk15 decode_v2FnBody_15
        ⟨hcfg, htbl, rfl, rfl, rfl, 21, encodeEF3_24 alpha, EF3.add p4 (EF3.mul (EF3.mul notSlot0 c28) (EF3.sub h4s4 h4po)), frame,
         fitsNum_small 21 (by decide), EF3.add_canonical _ _, rfl, hsz24 _,
         by rw [air_decode_encodeEF3_24_extract0 alpha halpha]; exact halpha, rfl, rfl⟩
      rw [air_decode_encodeEF3_24_extract0 alpha halpha]
      exact runsTo_refl _
    · decide
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

/-- **Phase 0 Part B (`ops 405..457`, cost 1280):** evaluates bit booleanity, slot0/1 zero-bit,
    `IV_NF` boundary, and `ROOT_T0` boundary constraints. -/
private theorem air_phase0_b (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat)
    (pIn hmy2 hmy1 hmy0 hc16 hc8 h8nx h4po a2 a3 a4 a8 a28 a32 h4s0 h4s4 isSlot0 isSlot1 notSlot0 alpha : EF3)
    (yb s2 s1 s0 nf nxt col r : ByteArray)
    (rest alt : List ByteArray) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (hpInC : pIn.canonical) (h4poC : h4po.canonical)
    (ha2C : a2.canonical) (ha3C : a3.canonical) (ha4C : a4.canonical)
    (ha8C : a8.canonical) (ha28C : a28.canonical) (ha32C : a32.canonical)
    (h4s4C : h4s4.canonical) (hs0C : isSlot0.canonical) (hs1C : isSlot1.canonical) (hns0C : notSlot0.canonical)
    (halpha : alpha.canonical) (hcolSz : col.size = 768) (hcol28C : (decodeEF3_24 (col.extract 672 696)).canonical) :
    let ap := encodeEF3_24 a2 ++ (encodeEF3_24 a3 ++ (encodeEF3_24 a4 ++ (encodeEF3_24 a8 ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32))))
    let ssl := encodeEF3_24 isSlot0 ++ (encodeEF3_24 isSlot1 ++ encodeEF3_24 notSlot0)
    let frame := encodeEF3_24 hmy2 :: encodeEF3_24 hmy1 :: encodeEF3_24 hmy0 ::
                 encodeEF3_24 hc16 :: encodeEF3_24 hc8 :: encodeEF3_24 h8nx :: encodeEF3_24 h4po ::
                 ap :: encodeEF3_24 h4s0 :: encodeEF3_24 h4s4 :: yb :: ssl ::
                 s2 :: s1 :: s0 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: encodeEF3_24 alpha :: nf :: nxt :: col :: r :: rest
    let c28 := decodeEF3_24 (col.extract 672 696)
    let p6 := EF3.mul (EF3.add pIn (EF3.mul c28 (EF3.sub c28 EF3.one))) alpha
    let p7 := EF3.mul (EF3.add p6 (EF3.mul (EF3.add isSlot0 isSlot1) c28)) a4
    let p8 := EF3.mul (EF3.add p7 (EF3.mul (EF3.sub h4s4 (EF3.ofBase (IV_NF.getD 3 0))) isSlot0)) a4
    let h4Root := EF3.horner alpha ((List.range 4).map fun j => EF3.ofBase (ROOT_T0.getD j 0))
    let p9 := EF3.mul (EF3.add p8 (EF3.mul (EF3.sub h4po h4Root) isSlot0)) a4
    RunsTo 1260
      { ops := v2FnOps_113, ip := 405, codeSep := cs,
        stack := encodeScriptNum pIn.c2 :: encodeScriptNum pIn.c1 :: encodeScriptNum pIn.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 457, codeSep := cs,
        stack := encodeScriptNum h4po.c2 :: encodeScriptNum h4po.c1 :: encodeScriptNum h4po.c0 ::
                 encodeScriptNum p9.c2 :: encodeScriptNum p9.c1 :: encodeScriptNum p9.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk16 := v2FnLookup_of_hasTable htbl v2FnLookup_16
  have hlk18 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x12]) = some v2FnBody_18 from rfl)
  have hlk8 := v2FnLookup_of_hasTable htbl v2FnLookup_8
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hlk1 := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hlk15 := v2FnLookup_of_hasTable htbl v2FnLookup_15
  have hlk3 := v2FnLookup_of_hasTable htbl v2FnLookup_3
  have hlk11 := v2FnLookup_of_hasTable htbl v2FnLookup_11
  have hlk64 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x40]) = some v2FnBody_64 from rfl)
  have hlk73 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x49]) = some v2FnBody_73 from rfl)
  have hlk59 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x3b]) = some v2FnBody_59 from rfl)
  have ⟨hapSz, _, _, hap4, _, _, _⟩ := air_ap_extracts a2 a3 a4 a8 a28 a32 ha2C ha3C ha4C ha8C ha28C ha32C
  have ⟨hsslSz, hsslS0, hsslS1, _⟩ := air_ssl_extracts isSlot0 isSlot1 notSlot0 hs0C hs1C hns0C
  let ap := encodeEF3_24 a2 ++ (encodeEF3_24 a3 ++ (encodeEF3_24 a4 ++ (encodeEF3_24 a8 ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32))))
  let ssl := encodeEF3_24 isSlot0 ++ (encodeEF3_24 isSlot1 ++ encodeEF3_24 notSlot0)
  have hapSz' : ap.size = 144 := hapSz
  have hsslSz' : ssl.size = 72 := hsslSz
  let frame := encodeEF3_24 hmy2 :: encodeEF3_24 hmy1 :: encodeEF3_24 hmy0 ::
               encodeEF3_24 hc16 :: encodeEF3_24 hc8 :: encodeEF3_24 h8nx :: encodeEF3_24 h4po ::
               ap :: encodeEF3_24 h4s0 :: encodeEF3_24 h4s4 :: yb :: ssl ::
               s2 :: s1 :: s0 ::
               encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
               encodeScriptNum (colsk alpha).1 :: encodeEF3_24 alpha :: nf :: nxt :: col :: r :: rest
  let c28 := decodeEF3_24 (col.extract 672 696)
  let p6 := EF3.mul (EF3.add pIn (EF3.mul c28 (EF3.sub c28 EF3.one))) alpha
  let p7 := EF3.mul (EF3.add p6 (EF3.mul (EF3.add isSlot0 isSlot1) c28)) a4
  let p8 := EF3.mul (EF3.add p7 (EF3.mul (EF3.sub h4s4 (EF3.ofBase (IV_NF.getD 3 0))) isSlot0)) a4
  let h4Root := EF3.horner alpha ((List.range 4).map fun j => EF3.ofBase (ROOT_T0.getD j 0))
  let p9 := EF3.mul (EF3.add p8 (EF3.mul (EF3.sub h4po h4Root) isSlot0)) a4
  have hsz24 : ∀ x : EF3, 24 ≤ (encodeEF3_24 x).size := fun x => by rw [encodeEF3_24_size]; decide
  have honeC : EF3.one.canonical := by unfold EF3.one EF3.canonical FpCanon P; decide
  have hiv3C : (EF3.ofBase (IV_NF.getD 3 0)).canonical := by unfold EF3.ofBase IV_NF EF3.canonical FpCanon P; decide
  -- ops 405..441 (cost 511)
  have hA : RunsTo 511
      { ops := v2FnOps_113, ip := 405, codeSep := cs,
        stack := encodeScriptNum pIn.c2 :: encodeScriptNum pIn.c1 :: encodeScriptNum pIn.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 441, codeSep := cs,
        stack := encodeScriptNum p7.c2 :: encodeScriptNum p7.c1 :: encodeScriptNum p7.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip113 405 (by decide)) (op113_c14 0 (by decide)) (by decide) (by decide)
      rw [← air_enc_24]
      apply rt_pick hcfg hact (ip113 406 (by decide)) (op113_c14 1 (by decide)) (fitsNum_small 24 (by decide)) rfl
      apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (ip113 407 (by decide)) (op113_c14 2 (by decide)) (by decide) (by decide)
      rw [← air_enc_672]
      apply rt_smallInt 16 hact (ip113 408 (by decide)) (op113_c14 3 (by decide))
      apply rt_invoke cert_v2_fn16_GET_EF hact (ip113 409 (by decide)) (op113_c14 4 (by decide)) hlk16 decode_v2FnBody_16
        ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, _, fitsNum_small 672 (by decide), by omega, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (ip113 410 (by decide)) (op113_c14 5 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn18_DUP3_TOP hact (ip113 411 (by decide)) (op113_c14 6 (by decide)) hlk18 decode_v2FnBody_18
        ⟨hcfg, rfl, rfl, rfl, _, _, _, _, rfl, rfl⟩
      apply rt_smallInt 1 hact (ip113 412 (by decide)) (op113_c14 7 (by decide))
      apply rt_push .op0 ByteArray.empty hcfg hact (ip113 413 (by decide)) (op113_c14 8 (by decide)) (by decide) (by decide)
      apply rt_push .op0 ByteArray.empty hcfg hact (ip113 414 (by decide)) (op113_c14 9 (by decide)) (by decide) (by decide)
      apply rt_smallInt 8 hact (ip113 415 (by decide)) (op113_c14 10 (by decide))
      apply rt_invoke cert_v2_fn8_SUBE hact (ip113 416 (by decide)) (op113_c14 11 (by decide)) hlk8 decode_v2FnBody_8
        ⟨hcfg, rfl, rfl, rfl, c28, EF3.one, _, hcol28C, honeC, rfl, rfl⟩
      apply rt_push .op0 ByteArray.empty hcfg hact (ip113 417 (by decide)) (op113_c14 12 (by decide)) (by decide) (by decide)
      rw [← air_enc_0]
      apply rt_invoke cert_v2_fn0_MULE hact (ip113 418 (by decide)) (op113_c14 13 (by decide)) hlk0 decode_v2FnBody_0
        ⟨hcfg, htbl, rfl, rfl, rfl, c28, EF3.sub c28 EF3.one, _, hcol28C, EF3.sub_canonical _ _, rfl, rfl⟩
      apply rt_smallInt 1 hact (ip113 419 (by decide)) (op113_c14 14 (by decide))
      apply rt_invoke cert_v2_fn1_ADDE hact (ip113 420 (by decide)) (op113_c14 15 (by decide)) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, pIn, EF3.mul c28 (EF3.sub c28 EF3.one), frame, hpInC, EF3.mul_canonical _ _, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (ip113 421 (by decide)) (op113_c14 16 (by decide)) (by decide) (by decide)
      rw [← air_enc_21]
      apply rt_smallInt 15 hact (ip113 422 (by decide)) (op113_c14 17 (by decide))
      apply rt_invoke cert_v2_fn15_PICK0_MULE hact (ip113 423 (by decide)) (op113_c14 18 (by decide)) hlk15 decode_v2FnBody_15
        ⟨hcfg, htbl, rfl, rfl, rfl, 21, encodeEF3_24 alpha, EF3.add pIn (EF3.mul c28 (EF3.sub c28 EF3.one)), frame,
         fitsNum_small 21 (by decide), EF3.add_canonical _ _, rfl, hsz24 _,
         by rw [air_decode_encodeEF3_24_extract0 alpha halpha]; exact halpha, rfl, rfl⟩
      rw [air_decode_encodeEF3_24_extract0 alpha halpha]
      apply rt_smallInt 14 hact (ip113 424 (by decide)) (op113_c14 19 (by decide))
      apply rt_smallInt 3 hact (ip113 425 (by decide)) (op113_c14 20 (by decide))
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (ip113 426 (by decide)) (op113_c14 21 (by decide)) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 14, ssl, _, fitsNum_small 14 (by decide), rfl, by omega, rfl, rfl⟩
      rw [hsslS0]
      apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (ip113 427 (by decide)) (op113_c14 22 (by decide)) (by decide) (by decide)
      rw [← air_enc_17]
      apply rt_pick hcfg hact (ip113 428 (by decide)) (op113_c14 23 (by decide)) (fitsNum_small 17 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip113 429 (by decide)) (op113_c14 24 (by decide)) (by decide) (by decide)
      rw [← encodeScriptNum_24]
      apply rt_smallInt 16 hact (ip113 430 (by decide)) (op113_c14 25 (by decide))
      apply rt_invoke cert_v2_fn16_GET_EF hact (ip113 431 (by decide)) (op113_c14 26 (by decide)) hlk16 decode_v2FnBody_16
        ⟨hcfg, htbl, rfl, rfl, rfl, ssl, 24, _, fitsNum_small 24 (by decide), by omega, rfl, rfl⟩
      rw [hsslS1]
      apply rt_smallInt 1 hact (ip113 432 (by decide)) (op113_c14 27 (by decide))
      apply rt_invoke cert_v2_fn1_ADDE hact (ip113 433 (by decide)) (op113_c14 28 (by decide)) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, isSlot0, isSlot1, _, hs0C, hs1C, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x1b]) hcfg hact (ip113 434 (by decide)) (op113_c14 29 (by decide)) (by decide) (by decide)
      rw [← air_enc_27]
      apply rt_pick hcfg hact (ip113 435 (by decide)) (op113_c14 30 (by decide)) (fitsNum_small 27 (by decide)) rfl
      apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (ip113 436 (by decide)) (op113_c14 31 (by decide)) (by decide) (by decide)
      rw [← air_enc_672]
      apply rt_smallInt 11 hact (ip113 437 (by decide)) (op113_c14 32 (by decide))
      apply rt_invoke cert_v2_fn11_GET_EF_MULE hact (ip113 438 (by decide)) (op113_c14 33 (by decide)) hlk11 decode_v2FnBody_11
        ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, EF3.add isSlot0 isSlot1, _, fitsNum_small 672 (by decide), by omega, EF3.add_canonical _ _, hcol28C, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x40]) hcfg hact (ip113 439 (by decide)) (op113_c14 34 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn64_ADDE_PICK10_OFF48_MULE hact (ip113 440 (by decide)) (op113_c14 35 (by decide)) hlk64 decode_v2FnBody_64
        ⟨hcfg, htbl, rfl, rfl, rfl, p6, EF3.mul (EF3.add isSlot0 isSlot1) c28, ap, frame,
         EF3.mul_canonical _ _, EF3.mul_canonical _ _, rfl, by omega, by rw [hap4]; exact ha4C, rfl, rfl⟩
      rw [hap4]
      exact runsTo_refl _
    · decide
  -- ops 441..457 (cost 749)
  have hrt0 := packedBound_ofFp 3641507207672338212 (by decide)
  have hrt1 := packedBound_ofFp 14608417632614513423 (by decide)
  have hrt2 := packedBound_ofFp 15668533551871998608 (by decide)
  have hrt3 := packedBound_ofFp 13199674436785279574 (by decide)
  have hrtCs : ∀ c ∈ [Int.ofNat 14608417632614513423, Int.ofNat 15668533551871998608, Int.ofNat 13199674436785279574], PackedBound PNat c := by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact hrt1.1
    · exact hrt2.1
    · exact hrt3.1
  have ⟨hrtV, hrtU⟩ := hornerPack17_eq_ef3Horner alpha halpha PNat PNat (by decide) (by decide)
    (Int.ofNat 3641507207672338212) [Int.ofNat 14608417632614513423, Int.ofNat 15668533551871998608, Int.ofNat 13199674436785279574]
    hrt0.1 hrtCs
  have hh4RootEq : unpack17EF3 (hornerPack17 alpha (Int.ofNat 3641507207672338212)
      [Int.ofNat 14608417632614513423, Int.ofNat 15668533551871998608, Int.ofNat 13199674436785279574]) = h4Root := by
    rw [hrtU]; simp only [List.map_cons, List.map_nil, hrt0.2, hrt1.2, hrt2.2, hrt3.2]; rfl
  have hB : RunsTo 749
      { ops := v2FnOps_113, ip := 441, codeSep := cs,
        stack := encodeScriptNum p7.c2 :: encodeScriptNum p7.c1 :: encodeScriptNum p7.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 457, codeSep := cs,
        stack := encodeScriptNum h4po.c2 :: encodeScriptNum h4po.c1 :: encodeScriptNum h4po.c0 ::
                 encodeScriptNum p9.c2 :: encodeScriptNum p9.c1 :: encodeScriptNum p9.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_smallInt 12 hact (ip113 441 (by decide)) (op113_c15 0 (by decide))
      apply rt_smallInt 3 hact (ip113 442 (by decide)) (op113_c15 1 (by decide))
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (ip113 443 (by decide)) (op113_c15 2 (by decide)) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 12, encodeEF3_24 h4s4, _, fitsNum_small 12 (by decide), rfl, hsz24 _, rfl, rfl⟩
      rw [air_decode_encodeEF3_24_extract0 h4s4 h4s4C]
      apply rt_push (.direct 8) (ByteArray.mk #[0x31, 0x30, 0x76, 0x66, 0x6e, 0x2e, 0x63, 0x76]) hcfg hact
        (ip113 444 (by decide)) (op113_c15 3 (by decide)) (by decide) (by decide)
      rw [← air_enc_ivNf3]
      apply rt_push .op0 ByteArray.empty hcfg hact (ip113 445 (by decide)) (op113_c15 4 (by decide)) (by decide) (by decide)
      apply rt_push .op0 ByteArray.empty hcfg hact (ip113 446 (by decide)) (op113_c15 5 (by decide)) (by decide) (by decide)
      apply rt_push (.direct 1) (ByteArray.mk #[0x49]) hcfg hact (ip113 447 (by decide)) (op113_c15 6 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn73_SUBE_COMBO hact (ip113 448 (by decide)) (op113_c15 7 (by decide)) hlk73 decode_v2FnBody_73
        ⟨hcfg, htbl, rfl, rfl, rfl, p7, h4s4, EF3.ofBase (IV_NF.getD 3 0), ssl, ap, encodeEF3_24 h4po, frame,
         EF3.mul_canonical _ _, h4s4C, hiv3C, rfl, by omega, by rw [hsslS0]; exact hs0C,
         rfl, by omega, by rw [hap4]; exact ha4C, rfl, hsz24 _, rfl, rfl⟩
      rw [hsslS0, hap4, air_decode_encodeEF3_24_extract0 h4po h4poC]
      apply rt_push (.direct 9) (ByteArray.mk #[0x56, 0x12, 0x64, 0x23, 0xf7, 0xa9, 0x2e, 0xb7, 0x00]) hcfg hact
        (ip113 449 (by decide)) (op113_c15 8 (by decide)) (by decide) (by decide)
      rw [← air_enc_rootT0_3]
      apply rt_push (.direct 9) (ByteArray.mk #[0x90, 0xba, 0x9e, 0xfe, 0x3f, 0xd0, 0x71, 0xd9, 0x00]) hcfg hact
        (ip113 450 (by decide)) (op113_c15 9 (by decide)) (by decide) (by decide)
      rw [← air_enc_rootT0_2]
      apply rt_push (.direct 9) (ByteArray.mk #[0x0f, 0x7b, 0x8a, 0x2a, 0x70, 0x86, 0xbb, 0xca, 0x00]) hcfg hact
        (ip113 451 (by decide)) (op113_c15 10 (by decide)) (by decide) (by decide)
      rw [← air_enc_rootT0_1]
      apply rt_push (.direct 8) (ByteArray.mk #[0x24, 0x97, 0x55, 0x08, 0x83, 0x3b, 0x89, 0x32]) hcfg hact
        (ip113 452 (by decide)) (op113_c15 11 (by decide)) (by decide) (by decide)
      rw [← air_enc_rootT0_0]
      apply rt_push (.direct 1) (ByteArray.mk #[0x3b]) hcfg hact (ip113 453 (by decide)) (op113_c15 12 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn59_PICK28_3_ACCUM4 hact (ip113 454 (by decide)) (op113_c15 13 (by decide)) hlk59 decode_v2FnBody_59
        ⟨hcfg, htbl, rfl, rfl, rfl, alpha,
         Int.ofNat 3641507207672338212, Int.ofNat 14608417632614513423,
         Int.ofNat 15668533551871998608, Int.ofNat 13199674436785279574, _,
         halpha, hrtV, rfl, rfl, rfl, rfl, rfl⟩
      rw [hh4RootEq]
      apply rt_push (.direct 1) (ByteArray.mk #[0x49]) hcfg hact (ip113 455 (by decide)) (op113_c15 14 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn73_SUBE_COMBO hact (ip113 456 (by decide)) (op113_c15 15 (by decide)) hlk73 decode_v2FnBody_73
        ⟨hcfg, htbl, rfl, rfl, rfl, p8, h4po, h4Root, ssl, ap, encodeEF3_24 h4po, frame,
         EF3.mul_canonical _ _, h4poC, by rw [← hh4RootEq]; exact unpack17EF3_canonical _,
         rfl, by omega, by rw [hsslS0]; exact hs0C,
         rfl, by omega, by rw [hap4]; exact ha4C, rfl, hsz24 _, rfl, rfl⟩
      rw [hsslS0, hap4, air_decode_encodeEF3_24_extract0 h4po h4poC]
      exact runsTo_refl _
    · decide
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

/-- **Phase 0 Part C (`ops 457..517`, cost 884):** evaluates `nf` boundary, 3 unused-column
    constraints `col[29..32]`, and scales the entire Phase-0 accumulator by `sel0 = unpack17EF3 s0`. -/
private theorem air_phase0_c (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat)
    (pIn hmy2 hmy1 hmy0 hc16 hc8 h8nx h4po a2 a3 a4 a8 a28 a32 h4s0 h4s4 isSlot0 isSlot1 notSlot0 alpha : EF3)
    (yb s2 s1 : ByteArray) (s0 : Int) (nf nxt col r : ByteArray)
    (rest alt : List ByteArray) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (hpInC : pIn.canonical) (h4poC : h4po.canonical)
    (ha2C : a2.canonical) (ha3C : a3.canonical) (ha4C : a4.canonical)
    (ha8C : a8.canonical) (ha28C : a28.canonical) (ha32C : a32.canonical)
    (hs0C : isSlot0.canonical) (hs1C : isSlot1.canonical) (hns0C : notSlot0.canonical) (halpha : alpha.canonical)
    (hs0B : PackedBound (3 * PNat) s0) (hnfSz : nf.size = 32)
    (hnfC : ∀ j < 4, decodeNatLE (nf.extract (8 * j) (8 * (j + 1))).data.toList < PNat)
    (hcolSz : col.size = 768)
    (hcolC : ∀ i < 3, (decodeEF3_24 (col.extract (24 * (29 + i)) (24 * (29 + i + 1)))).canonical) :
    let ap := encodeEF3_24 a2 ++ (encodeEF3_24 a3 ++ (encodeEF3_24 a4 ++ (encodeEF3_24 a8 ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32))))
    let ssl := encodeEF3_24 isSlot0 ++ (encodeEF3_24 isSlot1 ++ encodeEF3_24 notSlot0)
    let frame := encodeEF3_24 hmy2 :: encodeEF3_24 hmy1 :: encodeEF3_24 hmy0 ::
                 encodeEF3_24 hc16 :: encodeEF3_24 hc8 :: encodeEF3_24 h8nx :: encodeEF3_24 h4po ::
                 ap :: encodeEF3_24 h4s0 :: encodeEF3_24 h4s4 :: yb :: ssl ::
                 s2 :: s1 :: encodeScriptNum s0 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: encodeEF3_24 alpha :: nf :: nxt :: col :: r :: rest
    let h4Nf := EF3.horner alpha ((List.range 4).map fun j => EF3.ofBase (Int.ofNat (decodeNatLE (nf.extract (8 * j) (8 * (j + 1))).data.toList)))
    let h3Un := EF3.horner alpha ((List.range 3).map fun j => decodeEF3_24 (col.extract (24 * (29 + j)) (24 * (29 + j + 1))))
    let p10 := EF3.mul (EF3.add pIn (EF3.mul (EF3.sub h4po h4Nf) isSlot1)) a3
    let acc0 := EF3.mul (EF3.add p10 h3Un) (unpack17EF3 s0)
    RunsTo 780
      { ops := v2FnOps_113, ip := 457, codeSep := cs,
        stack := encodeScriptNum h4po.c2 :: encodeScriptNum h4po.c1 :: encodeScriptNum h4po.c0 ::
                 encodeScriptNum pIn.c2 :: encodeScriptNum pIn.c1 :: encodeScriptNum pIn.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 517, codeSep := cs,
        stack := encodeScriptNum acc0.c2 :: encodeScriptNum acc0.c1 :: encodeScriptNum acc0.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk7 := v2FnLookup_of_hasTable htbl v2FnLookup_7
  have hlk63 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x3f]) = some v2FnBody_63 from rfl)
  have hlk59 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x3b]) = some v2FnBody_59 from rfl)
  have hlk8 := v2FnLookup_of_hasTable htbl v2FnLookup_8
  have hlk11 := v2FnLookup_of_hasTable htbl v2FnLookup_11
  have hlk1 := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hlk42 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x2a]) = some v2FnBody_42 from rfl)
  have hlk13 := v2FnLookup_of_hasTable htbl v2FnLookup_13
  have hlk4 := v2FnLookup_of_hasTable htbl v2FnLookup_4
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have ⟨hapSz, _, hap3, _, _, _, _⟩ := air_ap_extracts a2 a3 a4 a8 a28 a32 ha2C ha3C ha4C ha8C ha28C ha32C
  have ⟨hsslSz, _, hsslS1, _⟩ := air_ssl_extracts isSlot0 isSlot1 notSlot0 hs0C hs1C hns0C
  let ap := encodeEF3_24 a2 ++ (encodeEF3_24 a3 ++ (encodeEF3_24 a4 ++ (encodeEF3_24 a8 ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32))))
  let ssl := encodeEF3_24 isSlot0 ++ (encodeEF3_24 isSlot1 ++ encodeEF3_24 notSlot0)
  have hapSz' : ap.size = 144 := hapSz
  have hsslSz' : ssl.size = 72 := hsslSz
  let frame := encodeEF3_24 hmy2 :: encodeEF3_24 hmy1 :: encodeEF3_24 hmy0 ::
               encodeEF3_24 hc16 :: encodeEF3_24 hc8 :: encodeEF3_24 h8nx :: encodeEF3_24 h4po ::
               ap :: encodeEF3_24 h4s0 :: encodeEF3_24 h4s4 :: yb :: ssl ::
               s2 :: s1 :: encodeScriptNum s0 ::
               encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
               encodeScriptNum (colsk alpha).1 :: encodeEF3_24 alpha :: nf :: nxt :: col :: r :: rest
  let nf0n := decodeNatLE (nf.extract 0 8).data.toList
  let nf1n := decodeNatLE (nf.extract 8 16).data.toList
  let nf2n := decodeNatLE (nf.extract 16 24).data.toList
  let nf3n := decodeNatLE (nf.extract 24 32).data.toList
  have hnfP0 := packedBound_ofFp nf0n (hnfC 0 (by decide))
  have hnfP1 := packedBound_ofFp nf1n (hnfC 1 (by decide))
  have hnfP2 := packedBound_ofFp nf2n (hnfC 2 (by decide))
  have hnfP3 := packedBound_ofFp nf3n (hnfC 3 (by decide))
  have hnfCs : ∀ c ∈ [Int.ofNat nf1n, Int.ofNat nf2n, Int.ofNat nf3n], PackedBound PNat c := by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact hnfP1.1
    · exact hnfP2.1
    · exact hnfP3.1
  have ⟨hnfV, hnfU⟩ := hornerPack17_eq_ef3Horner alpha halpha PNat PNat (by decide) (by decide)
    (Int.ofNat nf0n) [Int.ofNat nf1n, Int.ofNat nf2n, Int.ofNat nf3n] hnfP0.1 hnfCs
  let h4Nf := EF3.horner alpha ((List.range 4).map fun j => EF3.ofBase (Int.ofNat (decodeNatLE (nf.extract (8 * j) (8 * (j + 1))).data.toList)))
  have hh4NfEq : unpack17EF3 (hornerPack17 alpha (Int.ofNat nf0n) [Int.ofNat nf1n, Int.ofNat nf2n, Int.ofNat nf3n]) = h4Nf := by
    rw [hnfU]; simp only [List.map_cons, List.map_nil, hnfP0.2, hnfP1.2, hnfP2.2, hnfP3.2]; rfl
  let p10 := EF3.mul (EF3.add pIn (EF3.mul (EF3.sub h4po h4Nf) isSlot1)) a3
  -- ops 457..490 (cost 439): p10
  have hA : RunsTo 439
      { ops := v2FnOps_113, ip := 457, codeSep := cs,
        stack := encodeScriptNum h4po.c2 :: encodeScriptNum h4po.c1 :: encodeScriptNum h4po.c0 ::
                 encodeScriptNum pIn.c2 :: encodeScriptNum pIn.c1 :: encodeScriptNum pIn.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 490, codeSep := cs,
        stack := encodeScriptNum p10.c2 :: encodeScriptNum p10.c1 :: encodeScriptNum p10.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hex024Sz : (nf.extract 0 24).size = 24 := air_ba_extract_size nf 0 24 (by decide) (by omega)
    have hex016Sz : (nf.extract 0 16).size = 16 := air_ba_extract_size nf 0 16 (by decide) (by omega)
    have hex08Sz : (nf.extract 0 8).size = 8 := air_ba_extract_size nf 0 8 (by decide) (by omega)
    have hex816Sz : (nf.extract 8 16).size = 8 := air_ba_extract_size nf 8 16 (by decide) (by omega)
    have hex1624Sz : (nf.extract 16 24).size = 8 := air_ba_extract_size nf 16 24 (by decide) (by omega)
    have hex2432Sz : (nf.extract 24 32).size = 8 := air_ba_extract_size nf 24 32 (by decide) (by omega)
    apply rt_cost
    · apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (ip113 457 (by decide)) (op113_c15 16 (by decide)) (by decide) (by decide)
      rw [← air_enc_25]
      apply rt_pick hcfg hact (ip113 458 (by decide)) (op113_c15 17 (by decide)) (fitsNum_small 25 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip113 459 (by decide)) (op113_c15 18 (by decide)) (by decide) (by decide)
      rw [← encodeScriptNum_24]
      apply rt_split hcfg hact (ip113 460 (by decide)) (op113_c15 19 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
      rw [hnfSz]
      apply rt_swap hact (ip113 461 (by decide)) (op113_c15 20 (by decide))
      apply rt_smallInt 16 hact (ip113 462 (by decide)) (op113_c15 21 (by decide))
      apply rt_split hcfg hact (ip113 463 (by decide)) (op113_c15 22 (by decide)) (fitsNum_small 16 (by decide)) (by omega)
      rw [hex024Sz, air_ba_extract_extract nf 0 24 0 16 (by decide) (by omega) (by decide) (by decide),
          air_ba_extract_extract nf 0 24 16 24 (by decide) (by omega) (by decide) (by decide)]
      simp only [Nat.zero_add]
      apply rt_swap hact (ip113 464 (by decide)) (op113_c15 23 (by decide))
      apply rt_smallInt 8 hact (ip113 465 (by decide)) (op113_c15 24 (by decide))
      apply rt_split hcfg hact (ip113 466 (by decide)) (op113_c15 25 (by decide)) (fitsNum_small 8 (by decide)) (by omega)
      rw [hex016Sz, air_ba_extract_extract nf 0 16 0 8 (by decide) (by omega) (by decide) (by decide),
          air_ba_extract_extract nf 0 16 8 16 (by decide) (by omega) (by decide) (by decide)]
      simp only [Nat.zero_add]
      apply rt_swap hact (ip113 467 (by decide)) (op113_c15 26 (by decide))
      apply rt_smallInt 7 hact (ip113 468 (by decide)) (op113_c15 27 (by decide))
      apply rt_invoke cert_v2_fn7_UNP_U64_RAW hact (ip113 469 (by decide)) (op113_c15 28 (by decide)) hlk7 decode_v2FnBody_7
        ⟨hcfg, rfl, rfl, rfl, nf.extract 0 8, _, by omega, rfl, rfl⟩
      apply rt_toAlt hact (ip113 470 (by decide)) (op113_c15 29 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x3f]) hcfg hact (ip113 471 (by decide)) (op113_c15 30 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn63_UNP_3X_U64_ALT hact (ip113 472 (by decide)) (op113_c15 31 (by decide)) hlk63 decode_v2FnBody_63
        ⟨hcfg, htbl, rfl, rfl, rfl, nf.extract 8 16, nf.extract 16 24, nf.extract 24 32, _, by omega, by omega, by omega, rfl, rfl⟩
      apply rt_fromAlt hact (ip113 473 (by decide)) (op113_c15 32 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x3b]) hcfg hact (ip113 474 (by decide)) (op113_c15 33 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn59_PICK28_3_ACCUM4 hact (ip113 475 (by decide)) (op113_c15 34 (by decide)) hlk59 decode_v2FnBody_59
        ⟨hcfg, htbl, rfl, rfl, rfl, alpha, Int.ofNat nf0n, Int.ofNat nf1n, Int.ofNat nf2n, Int.ofNat nf3n, _,
         halpha, hnfV, rfl, rfl, rfl, rfl, rfl⟩
      rw [hh4NfEq]
      apply rt_smallInt 8 hact (ip113 476 (by decide)) (op113_c15 35 (by decide))
      apply rt_invoke cert_v2_fn8_SUBE hact (ip113 477 (by decide)) (op113_c15 36 (by decide)) hlk8 decode_v2FnBody_8
        ⟨hcfg, rfl, rfl, rfl, h4po, h4Nf, _, h4poC, by rw [← hh4NfEq]; exact unpack17EF3_canonical _, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (ip113 478 (by decide)) (op113_c16 0 (by decide)) (by decide) (by decide)
      rw [← air_enc_17]
      apply rt_pick hcfg hact (ip113 479 (by decide)) (op113_c16 1 (by decide)) (fitsNum_small 17 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip113 480 (by decide)) (op113_c16 2 (by decide)) (by decide) (by decide)
      rw [← encodeScriptNum_24]
      apply rt_smallInt 11 hact (ip113 481 (by decide)) (op113_c16 3 (by decide))
      apply rt_invoke cert_v2_fn11_GET_EF_MULE hact (ip113 482 (by decide)) (op113_c16 4 (by decide)) hlk11 decode_v2FnBody_11
        ⟨hcfg, htbl, rfl, rfl, rfl, ssl, 24, EF3.sub h4po h4Nf, _, fitsNum_small 24 (by decide), by omega,
         EF3.sub_canonical _ _, by rw [hsslS1]; exact hs1C, rfl, rfl⟩
      rw [hsslS1]
      apply rt_smallInt 1 hact (ip113 483 (by decide)) (op113_c16 5 (by decide))
      apply rt_invoke cert_v2_fn1_ADDE hact (ip113 484 (by decide)) (op113_c16 6 (by decide)) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, pIn, EF3.mul (EF3.sub h4po h4Nf) isSlot1, frame, hpInC, EF3.mul_canonical _ _, rfl, rfl⟩
      apply rt_smallInt 10 hact (ip113 485 (by decide)) (op113_c16 7 (by decide))
      apply rt_pick hcfg hact (ip113 486 (by decide)) (op113_c16 8 (by decide)) (fitsNum_small 10 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip113 487 (by decide)) (op113_c16 9 (by decide)) (by decide) (by decide)
      rw [← encodeScriptNum_24]
      apply rt_smallInt 11 hact (ip113 488 (by decide)) (op113_c16 10 (by decide))
      apply rt_invoke cert_v2_fn11_GET_EF_MULE hact (ip113 489 (by decide)) (op113_c16 11 (by decide)) hlk11 decode_v2FnBody_11
        ⟨hcfg, htbl, rfl, rfl, rfl, ap, 24, EF3.add pIn (EF3.mul (EF3.sub h4po h4Nf) isSlot1), frame,
         fitsNum_small 24 (by decide), by omega, EF3.add_canonical _ _, by rw [hap3]; exact ha3C, rfl, rfl⟩
      rw [hap3]
      exact runsTo_refl _
    · decide
  -- ops 490..517 (cost 341): H3(col[29..32]), add to p10, multiply by sel0
  let getU := fun j => decodeEF3_24 (col.extract (24 * (29 + j)) (24 * (29 + j + 1)))
  let h3Un := EF3.horner alpha ((List.range 3).map fun j => getU j)
  let acc0 := EF3.mul (EF3.add p10 h3Un) (unpack17EF3 s0)
  have hB : RunsTo 341
      { ops := v2FnOps_113, ip := 490, codeSep := cs,
        stack := encodeScriptNum p10.c2 :: encodeScriptNum p10.c1 :: encodeScriptNum p10.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 517, codeSep := cs,
        stack := encodeScriptNum acc0.c2 :: encodeScriptNum acc0.c1 :: encodeScriptNum acc0.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    let ch := (List.range 3).map (fun i => col.extract (696 + 24 * i) (696 + 24 * (i + 1)))
    have hslice : (col.extract 696 col.size).extract 0 72 = concatBytes ch := by
      rw [air_ba_extract_extract col 696 col.size 0 72 (by omega) (Nat.le_refl _) (by decide) (by omega)]
      simpa [ch] using air_concatBytes_chunks24 col 696 3 (by omega)
    have hchSz : ∀ b ∈ ch, b.size = 24 := by
      intro b hb; rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
      have hi3 := List.mem_range.mp hi
      have h := air_ba_extract_size col (696 + 24 * i) (696 + 24 * (i + 1)) (by omega) (by omega)
      omega
    have hchEq : ∀ i < 3, col.extract (696 + 24 * i) (696 + 24 * (i + 1)) = col.extract (24 * (29 + i)) (24 * (29 + i + 1)) := by
      intro i _; rw [show 696 + 24 * i = 24 * (29 + i) by omega, show 696 + 24 * (i + 1) = 24 * (29 + i + 1) by omega]
    have ⟨hV, hU⟩ := air_horner_pack17_canon alpha halpha (getU 0) [getU 1, getU 2]
      (hcolC 0 (by decide)) (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact hcolC _ (by decide))
    have hh3Eq : unpack17EF3 (hornerPack17 alpha (pack17 (getU 0)) ([getU 1, getU 2].map pack17)) = h3Un := by
      rw [hU]; rfl
    rcases hs0B with ⟨x0, x1, x2, hx0, hx1, hx2, hs0Eq⟩
    have h3lim : 3 * PNat ≤ 128 * 256 ^ 16 := by decide
    have hs0Unp : (⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ : EF3) = unpack17EF3 s0 := by
      rw [hs0Eq, unpack17EF3_of_slots x0 x1 x2 (by omega) (by omega) (by omega)]
    have hs0Unp0 : Int.ofNat x0 % P = (unpack17EF3 s0).c0 := congrArg EF3.c0 hs0Unp
    have hs0Unp1 : Int.ofNat x1 % P = (unpack17EF3 s0).c1 := congrArg EF3.c1 hs0Unp
    have hs0Unp2 : Int.ofNat x2 % P = (unpack17EF3 s0).c2 := congrArg EF3.c2 hs0Unp
    apply rt_cost
    · apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip113 490 (by decide)) (op113_c16 12 (by decide)) (by decide) (by decide)
      rw [← air_enc_24]
      apply rt_pick hcfg hact (ip113 491 (by decide)) (op113_c16 13 (by decide)) (fitsNum_small 24 (by decide)) rfl
      apply rt_push (.direct 2) (ByteArray.mk #[0xb8, 0x02]) hcfg hact (ip113 492 (by decide)) (op113_c16 14 (by decide)) (by decide) (by decide)
      rw [← air_enc_696]
      apply rt_split hcfg hact (ip113 493 (by decide)) (op113_c16 15 (by decide)) (fitsNum_small 696 (by decide)) (by omega)
      apply rt_nip hact (ip113 494 (by decide)) (op113_c16 16 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x48]) hcfg hact (ip113 495 (by decide)) (op113_c16 17 (by decide)) (by decide) (by decide)
      rw [← air_enc_72]
      apply rt_split hcfg hact (ip113 496 (by decide)) (op113_c16 18 (by decide)) (fitsNum_small 72 (by decide))
        (by rw [air_ba_extract_size col 696 col.size (by omega) (Nat.le_refl _)]; omega)
      apply rt_drop hact (ip113 497 (by decide)) (op113_c16 19 (by decide))
      rw [hslice]
      apply rt_push (.direct 1) (ByteArray.mk #[0x2a]) hcfg hact (ip113 498 (by decide)) (op113_c16 20 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn42_PK24_TAIL_LOOP hact (ip113 499 (by decide)) (op113_c16 21 (by decide)) hlk42 decode_v2FnBody_42
        ⟨hcfg, htbl, rfl, rfl, ch, _, by simp [ch], hchSz, by simp [ch], rfl, rfl, rfl⟩
      simp only [ch, show List.range 3 = [0, 1, 2] from rfl, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      rw [hchEq 0 (by decide), hchEq 1 (by decide), hchEq 2 (by decide)]
      apply rt_smallInt 3 hact (ip113 500 (by decide)) (op113_c16 22 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip113 501 (by decide)) (op113_c16 23 (by decide)) (by decide) (by decide)
      rw [← air_enc_24]
      apply rt_pick hcfg hact (ip113 502 (by decide)) (op113_c16 24 (by decide)) (fitsNum_small 24 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip113 503 (by decide)) (op113_c16 25 (by decide)) (by decide) (by decide)
      rw [← air_enc_24]
      apply rt_pick hcfg hact (ip113 504 (by decide)) (op113_c16 26 (by decide)) (fitsNum_small 24 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip113 505 (by decide)) (op113_c16 27 (by decide)) (by decide) (by decide)
      rw [← air_enc_24]
      apply rt_pick hcfg hact (ip113 506 (by decide)) (op113_c16 28 (by decide)) (fitsNum_small 24 (by decide)) rfl
      apply rt_smallInt 13 hact (ip113 507 (by decide)) (op113_c16 29 (by decide))
      apply rt_invoke cert_v2_fn13_ACCUM_COL17_LOOP hact (ip113 508 (by decide)) (op113_c16 30 (by decide)) hlk13 decode_v2FnBody_13
        ⟨hcfg, htbl, rfl, rfl, alpha, pack17 (getU 0), [getU 1, getU 2].map pack17, _,
         halpha, by simp, by simp, hV, rfl, rfl, rfl⟩
      rw [hh3Eq]
      apply rt_smallInt 1 hact (ip113 509 (by decide)) (op113_c16 31 (by decide))
      apply rt_invoke cert_v2_fn1_ADDE hact (ip113 510 (by decide)) (op113_c16 32 (by decide)) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, p10, h3Un, frame, EF3.mul_canonical _ _, by rw [← hh3Eq]; exact unpack17EF3_canonical _, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (ip113 511 (by decide)) (op113_c16 33 (by decide)) (by decide) (by decide)
      rw [← air_enc_17]
      apply rt_pick hcfg hact (ip113 512 (by decide)) (op113_c16 34 (by decide)) (fitsNum_small 17 (by decide)) rfl
      apply rt_smallInt 4 hact (ip113 513 (by decide)) (op113_c16 35 (by decide))
      apply rt_invoke cert_v2_fn4_UNPK_SK hact (ip113 514 (by decide)) (op113_c16 36 (by decide)) hlk4 decode_v2FnBody_4
        ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, _, by omega, by omega, by omega, by rw [hs0Eq], rfl⟩
      rw [hs0Unp0, hs0Unp1, hs0Unp2]
      apply rt_push .op0 ByteArray.empty hcfg hact (ip113 515 (by decide)) (op113_c16 37 (by decide)) (by decide) (by decide)
      rw [← air_enc_0]
      apply rt_invoke cert_v2_fn0_MULE hact (ip113 516 (by decide)) (op113_c16 38 (by decide)) hlk0 decode_v2FnBody_0
        ⟨hcfg, htbl, rfl, rfl, rfl, EF3.add p10 h3Un, unpack17EF3 s0, frame, EF3.add_canonical _ _, unpack17EF3_canonical s0, rfl, rfl⟩
      exact runsTo_refl _
    · simp [ch]
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

/-!
================================================================================
## Part 6: Step 4 (`ops 517..776`: Phase 1, Phase 2, Cleanup, & Final Theorem)
================================================================================
-/

private theorem air_pack17_PPP_eq_P_PACKED : pack17 ⟨P, P, P⟩ = P_PACKED := by decide

private theorem air_fitsNum_sub_packed {M1 M2 : Nat} {u v : Int}
    (h1 : M1 ≤ 128 * 256 ^ 16) (h2 : M2 ≤ 128 * 256 ^ 16)
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) : FitsNum (u - v) := by
  have hu0 := packedBound_nonneg hu
  have hu1 := packedBound_lt_256_51 h1 hu
  have hv0 := packedBound_nonneg hv
  have hv1 := packedBound_lt_256_51 h2 hv
  have h51 : (u - v).natAbs < 256 ^ 51 := by
    change u < (256 ^ 51 : Int) at hu1
    change v < (256 ^ 51 : Int) at hv1
    omega
  exact fitsNum_of_natAbs_lt (u - v) 51 (by decide) h51

private theorem air_fitsNum_P_PACKED_12 : FitsNum (P_PACKED * 12) :=
  fitsNum_of_natAbs_lt (P_PACKED * 12) 45 (by decide) (by decide)

private theorem air_packedBound_zero :
    PackedBound (3 * PNat * PNat + 13 * PNat) 0 ∧ unpack17EF3 0 = EF3.zero := by
  refine ⟨⟨0, 0, 0, by decide, by decide, by decide, by simp⟩, ?_⟩
  have h0 : (0 : Int) = Int.ofNat (0 + 256 ^ 17 * (0 + 256 ^ 17 * 0)) := by simp
  rw [h0, unpack17EF3_of_slots 0 0 0 (by decide) (by decide) (by decide)]
  unfold EF3.zero; simp

private theorem air_concatBytes_size_24 : ∀ (chunks : List ByteArray),
    (∀ b ∈ chunks, b.size = 24) → (concatBytes chunks).size = 24 * chunks.length
  | [], _ => rfl
  | c :: cs, h => by
    simp only [concatBytes, List.length_cons]
    have hc : c.size = 24 := h c (by simp)
    have hcs : (concatBytes cs).size = 24 * cs.length :=
      air_concatBytes_size_24 cs (fun b hb => h b (by simp [hb]))
    rw [air_ba_size_append, hc, hcs]; omega

private theorem air_concatBytes_extract_24 : ∀ (chunks : List ByteArray),
    (∀ b ∈ chunks, b.size = 24) →
    ∀ (i : Nat) (hi : i < chunks.length),
      (concatBytes chunks).extract (24 * i) (24 * (i + 1)) = chunks[i]'hi
  | [], _, _, hi => by simp at hi
  | c :: cs, h, 0, _ => by
    simp only [concatBytes, Nat.mul_zero, Nat.zero_add, Nat.mul_one, List.getElem_cons_zero]
    have hc : c.size = 24 := h c (by simp)
    rw [← hc]; exact air_ba_extract_append_left c (concatBytes cs)
  | c :: cs, h, i + 1, hi => by
    simp only [concatBytes, List.getElem_cons_succ]
    have hc : c.size = 24 := h c (by simp)
    have hi' : i < cs.length := by simp only [List.length_cons] at hi; omega
    have hcs : ∀ b ∈ cs, b.size = 24 := fun b hb => h b (by simp [hb])
    have hsz : (concatBytes cs).size = 24 * cs.length := air_concatBytes_size_24 cs hcs
    have hR := air_ba_extract_append_right c (concatBytes cs)
    have hAppSz : (c ++ concatBytes cs).size = 24 + 24 * cs.length := by
      rw [air_ba_size_append, hc, hsz]
    have hE := air_ba_extract_extract (c ++ concatBytes cs) c.size (c ++ concatBytes cs).size
      (24 * i) (24 * (i + 1)) (by omega) (Nat.le_refl _) (by omega) (by omega)
    rw [hR, hc, show 24 + 24 * i = 24 * (i + 1) by omega,
        show 24 + 24 * (i + 1) = 24 * (i + 1 + 1) by omega] at hE
    rw [← hE]; exact air_concatBytes_extract_24 cs hcs i hi'

private theorem air_concatBytes_encodeEF3_props (f : Nat → EF3) (n : Nat)
    (hf : ∀ i < n, (f i).canonical) :
    let bs := concatBytes ((List.range n).map fun i => encodeEF3_24 (f i))
    bs.size = 24 * n ∧
    ∀ i < n, decodeEF3_24 (bs.extract (24 * i) (24 * (i + 1))) = f i := by
  dsimp only
  let chunks := (List.range n).map fun i => encodeEF3_24 (f i)
  have hlen : chunks.length = n := by simp [chunks]
  have hsz : ∀ b ∈ chunks, b.size = 24 := by
    intro b hb; rcases List.mem_map.mp hb with ⟨i, _, rfl⟩; exact encodeEF3_24_size (f i)
  refine ⟨by rw [air_concatBytes_size_24 chunks hsz, hlen], ?_⟩
  intro i hi
  have hi' : i < chunks.length := by omega
  rw [air_concatBytes_extract_24 chunks hsz i hi']
  have hget : chunks[i]'hi' = encodeEF3_24 (f i) := by
    simp only [chunks, List.getElem_map, List.getElem_range]
  rw [hget]; exact decodeEF3_24_encodeEF3_24 (f i) (hf i hi)

private theorem air_ef3_sbox7_canonical (x : EF3) : (EF3.sbox7 x).canonical := by
  unfold EF3.sbox7; exact EF3.mul_canonical _ _

/-- One iteration body of Loop 3 (`ops 529..538`, cost `32` before `OP_UNTIL`):
    canonicalizes TOS (`x`) via `fn 6 (CANON17)`, rotates `a7` to TOS via `7 ROLL`,
    and decrements the alt-stack counter `cnt`. -/
private theorem air_canon8_body (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat)
    (x : Int) (hxB : PackedBound (21 * PNat) x)
    (a1 a2 a3 a4 a5 a6 a7 : ByteArray) (rest alt : List ByteArray)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (cnt : Nat) (hcnt1 : 1 ≤ cnt) (hcnt8 : cnt ≤ 8) :
    RunsTo 32
      { ops := v2FnOps_113, ip := 529, codeSep := cs,
        stack := encodeScriptNum x :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest,
        altStack := encodeScriptNum (Int.ofNat cnt) :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 538, codeSep := cs,
        stack := encodeScriptNum (if Int.ofNat (cnt - 1) == 0 then 1 else 0) ::
                 a7 :: encodeScriptNum (pack17 (unpack17EF3 x)) :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: rest,
        altStack := encodeScriptNum (Int.ofNat (cnt - 1)) :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk6 := v2FnLookup_of_hasTable htbl v2FnLookup_6
  rcases hxB with ⟨x0, x1, x2, hx0, hx1, hx2, hxEq⟩
  have h21lim : 21 * PNat ≤ 128 * 256 ^ 16 := by decide
  have hunp : (⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ : EF3) = unpack17EF3 x := by
    rw [hxEq, unpack17EF3_of_slots x0 x1 x2 (by omega) (by omega) (by omega)]
  have hsubEq : Int.ofNat cnt - 1 = Int.ofNat (cnt - 1) := by
    cases cnt with | zero => omega | succ k => simp [Int.ofNat_eq_natCast]
  apply rt_cost
  · apply rt_smallInt 6 hact (ip113 529 (by decide)) (op113_c17 12 (by decide))
    apply rt_invoke cert_v2_fn6_CANON17 hact (ip113 530 (by decide)) (op113_c17 13 (by decide)) hlk6 decode_v2FnBody_6
      ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, _, by omega, by omega, by omega, by rw [hxEq], rfl⟩
    rw [hunp]
    apply rt_smallInt 7 hact (ip113 531 (by decide)) (op113_c17 14 (by decide))
    apply rt_roll hcfg hact (ip113 532 (by decide)) (op113_c17 15 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_fromAlt hact (ip113 533 (by decide)) (op113_c17 16 (by decide))
    apply rt_1sub hcfg hact (ip113 534 (by decide)) (op113_c17 17 (by decide))
      (fitsNum_small cnt (by omega)) (by rw [hsubEq]; exact fitsNum_small (cnt - 1) (by omega))
    rw [hsubEq]
    apply rt_dup hact (ip113 535 (by decide)) (op113_c17 18 (by decide))
    apply rt_toAlt hact (ip113 536 (by decide)) (op113_c17 19 (by decide))
    apply rt_not hcfg hact (ip113 537 (by decide)) (op113_c17 20 (by decide))
      (fitsNum_small (cnt - 1) (by omega))
    exact runsTo_refl _
  · decide

/-- **Phase 1 Init (`ops 517..559`, cost 722):** computes `meY0 = meSpec(yb[0..8])`,
    canonicalizes all 8 lanes via Loop 3 (`8 × CANON17 + 7 ROLL`), initializes `p1Acc = 0`,
    and slices `col[8..30]` and `yb[8..30]` (528 B each), entering Loop 4 (`OP_BEGIN` at 558). -/
private theorem air_phase1_init (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat)
    (acc0 : EF3)
    (hmy2 hmy1 hmy0 hc16 hc8 h8nx h4po ap h4s0 h4s4 yb ssl s2 s1 s0 a2k a1k a0k al nf nxt col r : ByteArray)
    (rest alt : List ByteArray) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (hybSz : yb.size = 768) (hcolSz : col.size = 768)
    (hybC : ∀ i < 8, (decodeEF3_24 (yb.extract (24 * i) (24 * (i + 1)))).canonical) :
    let frame := hmy2 :: hmy1 :: hmy0 :: hc16 :: hc8 :: h8nx :: h4po :: ap :: h4s0 :: h4s4 ::
                 yb :: ssl :: s2 :: s1 :: s0 :: a2k :: a1k :: a0k :: al :: nf :: nxt :: col :: r :: rest
    let meY0 := meSpec (Array.ofFn (n := 8) fun i => decodeEF3_24 (yb.extract (24 * i.val) (24 * (i.val + 1))))
    let c := fun j => pack17 (meY0.getD j EF3.zero)
    RunsTo 722
      { ops := v2FnOps_113, ip := 517, codeSep := cs,
        stack := encodeScriptNum acc0.c2 :: encodeScriptNum acc0.c1 :: encodeScriptNum acc0.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 559, codeSep := cs,
        stack := yb.extract 192 720 :: col.extract 192 720 :: encodeScriptNum 0 ::
                 encodeScriptNum (c 0) :: encodeScriptNum (c 1) :: encodeScriptNum (c 2) :: encodeScriptNum (c 3) ::
                 encodeScriptNum (c 4) :: encodeScriptNum (c 5) :: encodeScriptNum (c 6) :: encodeScriptNum (c 7) ::
                 encodeScriptNum acc0.c2 :: encodeScriptNum acc0.c1 :: encodeScriptNum acc0.c0 :: frame,
        altStack := alt, controlStack := .loop 558 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk14 := v2FnLookup_of_hasTable htbl v2FnLookup_14
  have hlk32 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x20]) = some v2FnBody_32 from rfl)
  have hlk67 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x43]) = some v2FnBody_67 from rfl)
  let frame := hmy2 :: hmy1 :: hmy0 :: hc16 :: hc8 :: h8nx :: h4po :: ap :: h4s0 :: h4s4 ::
               yb :: ssl :: s2 :: s1 :: s0 :: a2k :: a1k :: a0k :: al :: nf :: nxt :: col :: r :: rest
  let base := encodeScriptNum acc0.c2 :: encodeScriptNum acc0.c1 :: encodeScriptNum acc0.c0 :: frame
  let yB := fun i => yb.extract (24 * i) (24 * (i + 1))
  let getY := fun i => decodeEF3_24 (yB i)
  let ch := [yB 0, yB 1, yB 2, yB 3, yB 4, yB 5, yB 6, yB 7]
  have hyBSz : ∀ b ∈ ch, b.size = 24 := by
    intro b hb; simp only [ch, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact air_ba_extract_size yb _ _ (by decide) (by omega)
  have hyb192 : yb.extract 0 192 = concatBytes ch := by
    have h := air_concatBytes_chunks24 yb 0 8 (by omega)
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] at h
    simpa [ch, yB] using h
  have hme := mePacked_props (getY 0) (getY 1) (getY 2) (getY 3) (getY 4) (getY 5) (getY 6) (getY 7)
    (hybC 0 (by decide)) (hybC 1 (by decide)) (hybC 2 (by decide)) (hybC 3 (by decide))
    (hybC 4 (by decide)) (hybC 5 (by decide)) (hybC 6 (by decide)) (hybC 7 (by decide))
  let m := mePacked (pack17 (getY 0)) (pack17 (getY 1)) (pack17 (getY 2)) (pack17 (getY 3))
                    (pack17 (getY 4)) (pack17 (getY 5)) (pack17 (getY 6)) (pack17 (getY 7))
  have hmProps : PackedBound (21 * PNat) m.1 ∧ PackedBound (21 * PNat) m.2.1 ∧
      PackedBound (21 * PNat) m.2.2.1 ∧ PackedBound (21 * PNat) m.2.2.2.1 ∧
      PackedBound (21 * PNat) m.2.2.2.2.1 ∧ PackedBound (21 * PNat) m.2.2.2.2.2.1 ∧
      PackedBound (21 * PNat) m.2.2.2.2.2.2.1 ∧ PackedBound (21 * PNat) m.2.2.2.2.2.2.2 ∧
      unpack17EF3 m.1 = (meSpec #[getY 0, getY 1, getY 2, getY 3, getY 4, getY 5, getY 6, getY 7]).getD 0 EF3.zero ∧
      unpack17EF3 m.2.1 = (meSpec #[getY 0, getY 1, getY 2, getY 3, getY 4, getY 5, getY 6, getY 7]).getD 1 EF3.zero ∧
      unpack17EF3 m.2.2.1 = (meSpec #[getY 0, getY 1, getY 2, getY 3, getY 4, getY 5, getY 6, getY 7]).getD 2 EF3.zero ∧
      unpack17EF3 m.2.2.2.1 = (meSpec #[getY 0, getY 1, getY 2, getY 3, getY 4, getY 5, getY 6, getY 7]).getD 3 EF3.zero ∧
      unpack17EF3 m.2.2.2.2.1 = (meSpec #[getY 0, getY 1, getY 2, getY 3, getY 4, getY 5, getY 6, getY 7]).getD 4 EF3.zero ∧
      unpack17EF3 m.2.2.2.2.2.1 = (meSpec #[getY 0, getY 1, getY 2, getY 3, getY 4, getY 5, getY 6, getY 7]).getD 5 EF3.zero ∧
      unpack17EF3 m.2.2.2.2.2.2.1 = (meSpec #[getY 0, getY 1, getY 2, getY 3, getY 4, getY 5, getY 6, getY 7]).getD 6 EF3.zero ∧
      unpack17EF3 m.2.2.2.2.2.2.2 = (meSpec #[getY 0, getY 1, getY 2, getY 3, getY 4, getY 5, getY 6, getY 7]).getD 7 EF3.zero := hme
  rcases hmProps with ⟨b0, b1, b2, b3, b4, b5, b6, b7, u0, u1, u2, u3, u4, u5, u6, u7⟩
  let z0 := m.1; let z1 := m.2.1; let z2 := m.2.2.1; let z3 := m.2.2.2.1
  let z4 := m.2.2.2.2.1; let z5 := m.2.2.2.2.2.1; let z6 := m.2.2.2.2.2.2.1; let z7 := m.2.2.2.2.2.2.2
  have hL : ∀ j < 8, PackedLaneBound (Int.ofNat (256 ^ 80)) (pack17 (getY j)) :=
    fun j hj => packedBound_laneBound (by decide) (pack17_packedBound (getY j) (hybC j hj))
  -- Pre (517..529, cost 434)
  have hPre : RunsTo 434
      { ops := v2FnOps_113, ip := 517, codeSep := cs, stack := base, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 529, codeSep := cs,
        stack := encodeScriptNum z0 :: encodeScriptNum z1 :: encodeScriptNum z2 :: encodeScriptNum z3 ::
                 encodeScriptNum z4 :: encodeScriptNum z5 :: encodeScriptNum z6 :: encodeScriptNum z7 :: base,
        altStack := encodeScriptNum (Int.ofNat 8) :: alt, controlStack := .loop 528 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_smallInt 13 hact (ip113 517 (by decide)) (op113_c17 0 (by decide))
      apply rt_pick hcfg hact (ip113 518 (by decide)) (op113_c17 1 (by decide)) (fitsNum_small 13 (by decide)) rfl
      apply rt_smallInt 14 hact (ip113 519 (by decide)) (op113_c17 2 (by decide))
      apply rt_invoke cert_v2_fn14_SPLIT_192 hact (ip113 520 (by decide)) (op113_c17 3 (by decide)) hlk14 decode_v2FnBody_14
        ⟨hcfg, rfl, rfl, rfl, yb, base, by omega, rfl, rfl⟩
      apply rt_drop hact (ip113 521 (by decide)) (op113_c17 4 (by decide))
      rw [hyb192]
      apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip113 522 (by decide)) (op113_c17 5 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn32_PK24_HEAD_LOOP hact (ip113 523 (by decide)) (op113_c17 6 (by decide)) hlk32 decode_v2FnBody_32
        ⟨hcfg, rfl, rfl, ch, base, by simp [ch], hyBSz, by simp [ch], rfl, rfl, rfl⟩
      simp only [ch, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil]
      apply rt_push (.direct 1) (ByteArray.mk #[0x43]) hcfg hact (ip113 524 (by decide)) (op113_c17 7 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn67_ME_PK hact (ip113 525 (by decide)) (op113_c17 8 (by decide)) hlk67 decode_v2FnBody_67
        ⟨hcfg, htbl, rfl, rfl, rfl,
         pack17 (getY 0), pack17 (getY 1), pack17 (getY 2), pack17 (getY 3),
         pack17 (getY 4), pack17 (getY 5), pack17 (getY 6), pack17 (getY 7), base,
         hL 0 (by decide), hL 1 (by decide), hL 2 (by decide), hL 3 (by decide),
         hL 4 (by decide), hL 5 (by decide), hL 6 (by decide), hL 7 (by decide), rfl, rfl⟩
      apply rt_smallInt 8 hact (ip113 526 (by decide)) (op113_c17 9 (by decide))
      apply rt_toAlt hact (ip113 527 (by decide)) (op113_c17 10 (by decide))
      exact runsTo_begin _ rfl hact (ip113 528 (by decide)) (op113_c17 11 (by decide))
    · simp [ch]
  -- Loop 3 (529..539, 8 iters × 33 = 264)
  have hactL : executionIsActive (.loop 528 false :: ctrl) = true := by simp [executionIsActive, hact]
  let c0 := pack17 (unpack17EF3 z0); let c1 := pack17 (unpack17EF3 z1)
  let c2 := pack17 (unpack17EF3 z2); let c3 := pack17 (unpack17EF3 z3)
  let c4 := pack17 (unpack17EF3 z4); let c5 := pack17 (unpack17EF3 z5)
  let c6 := pack17 (unpack17EF3 z6); let c7 := pack17 (unpack17EF3 z7)
  have hLoop : RunsTo 264
      { ops := v2FnOps_113, ip := 529, codeSep := cs,
        stack := encodeScriptNum z0 :: encodeScriptNum z1 :: encodeScriptNum z2 :: encodeScriptNum z3 ::
                 encodeScriptNum z4 :: encodeScriptNum z5 :: encodeScriptNum z6 :: encodeScriptNum z7 :: base,
        altStack := encodeScriptNum (Int.ofNat 8) :: alt, controlStack := .loop 528 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 539, codeSep := cs,
        stack := encodeScriptNum c0 :: encodeScriptNum c1 :: encodeScriptNum c2 :: encodeScriptNum c3 ::
                 encodeScriptNum c4 :: encodeScriptNum c5 :: encodeScriptNum c6 :: encodeScriptNum c7 :: base,
        altStack := encodeScriptNum (Int.ofNat 0) :: alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have mkCont : ∀ (x : Int) (hxB : PackedBound (21 * PNat) x) (a1 a2 a3 a4 a5 a6 a7 : ByteArray)
        (cnt : Nat) (h1 : 2 ≤ cnt) (h8 : cnt ≤ 8),
        RunsTo 33
          { ops := v2FnOps_113, ip := 529, codeSep := cs,
            stack := encodeScriptNum x :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: base,
            altStack := encodeScriptNum (Int.ofNat cnt) :: alt, controlStack := .loop 528 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_113, ip := 529, codeSep := cs,
            stack := a7 :: encodeScriptNum (pack17 (unpack17EF3 x)) :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: base,
            altStack := encodeScriptNum (Int.ofNat (cnt - 1)) :: alt, controlStack := .loop 528 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      intro x hxB a1 a2 a3 a4 a5 a6 a7 cnt h1 h8
      have hbody := air_canon8_body tx idx cfg fn hcfg htbl cs x hxB a1 a2 a3 a4 a5 a6 a7 base alt
        (.loop 528 false :: ctrl) hactL cnt (by omega) h8
      have hcond : (if Int.ofNat (cnt - 1) == 0 then (1 : Int) else 0) = 0 := by
        cases hrem : (cnt - 1) with | zero => omega | succ _ => rfl
      rw [hcond] at hbody
      have hcont : RunsTo 1
          { ops := v2FnOps_113, ip := 538, codeSep := cs,
            stack := encodeScriptNum 0 :: a7 :: encodeScriptNum (pack17 (unpack17EF3 x)) ::
                     a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: base,
            altStack := encodeScriptNum (Int.ofNat (cnt - 1)) :: alt, controlStack := .loop 528 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_113, ip := 529, codeSep := cs,
            stack := a7 :: encodeScriptNum (pack17 (unpack17EF3 x)) :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: base,
            altStack := encodeScriptNum (Int.ofNat (cnt - 1)) :: alt, controlStack := .loop 528 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        runsTo_until_continue _ 528 ctrl (encodeScriptNum 0) _ rfl hact (ip113 538 (by decide)) (op113_c17 21 (by decide)) rfl rfl air_toBool_0
      exact rt_cast_cost (by decide) (runsTo_trans hbody hcont)
    have s8 := mkCont z0 b0 (encodeScriptNum z1) (encodeScriptNum z2) (encodeScriptNum z3)
      (encodeScriptNum z4) (encodeScriptNum z5) (encodeScriptNum z6) (encodeScriptNum z7) 8 (by decide) (by decide)
    have s7 := mkCont z7 b7 (encodeScriptNum c0) (encodeScriptNum z1) (encodeScriptNum z2)
      (encodeScriptNum z3) (encodeScriptNum z4) (encodeScriptNum z5) (encodeScriptNum z6) 7 (by decide) (by decide)
    have s6 := mkCont z6 b6 (encodeScriptNum c7) (encodeScriptNum c0) (encodeScriptNum z1)
      (encodeScriptNum z2) (encodeScriptNum z3) (encodeScriptNum z4) (encodeScriptNum z5) 6 (by decide) (by decide)
    have s5 := mkCont z5 b5 (encodeScriptNum c6) (encodeScriptNum c7) (encodeScriptNum c0)
      (encodeScriptNum z1) (encodeScriptNum z2) (encodeScriptNum z3) (encodeScriptNum z4) 5 (by decide) (by decide)
    have s4 := mkCont z4 b4 (encodeScriptNum c5) (encodeScriptNum c6) (encodeScriptNum c7)
      (encodeScriptNum c0) (encodeScriptNum z1) (encodeScriptNum z2) (encodeScriptNum z3) 4 (by decide) (by decide)
    have s3 := mkCont z3 b3 (encodeScriptNum c4) (encodeScriptNum c5) (encodeScriptNum c6)
      (encodeScriptNum c7) (encodeScriptNum c0) (encodeScriptNum z1) (encodeScriptNum z2) 3 (by decide) (by decide)
    have s2 := mkCont z2 b2 (encodeScriptNum c3) (encodeScriptNum c4) (encodeScriptNum c5)
      (encodeScriptNum c6) (encodeScriptNum c7) (encodeScriptNum c0) (encodeScriptNum z1) 2 (by decide) (by decide)
    have s1Body := air_canon8_body tx idx cfg fn hcfg htbl cs z1 b1
      (encodeScriptNum c2) (encodeScriptNum c3) (encodeScriptNum c4) (encodeScriptNum c5)
      (encodeScriptNum c6) (encodeScriptNum c7) (encodeScriptNum c0) base alt (.loop 528 false :: ctrl) hactL 1 (by decide) (by decide)
    have s1Exit : RunsTo 1
        { ops := v2FnOps_113, ip := 538, codeSep := cs,
          stack := encodeScriptNum 1 :: encodeScriptNum c0 :: encodeScriptNum c1 :: encodeScriptNum c2 ::
                   encodeScriptNum c3 :: encodeScriptNum c4 :: encodeScriptNum c5 :: encodeScriptNum c6 ::
                   encodeScriptNum c7 :: base,
          altStack := encodeScriptNum (Int.ofNat 0) :: alt, controlStack := .loop 528 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_113, ip := 539, codeSep := cs,
          stack := encodeScriptNum c0 :: encodeScriptNum c1 :: encodeScriptNum c2 :: encodeScriptNum c3 ::
                   encodeScriptNum c4 :: encodeScriptNum c5 :: encodeScriptNum c6 :: encodeScriptNum c7 :: base,
          altStack := encodeScriptNum (Int.ofNat 0) :: alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
      runsTo_until_exit _ 528 ctrl (encodeScriptNum 1) _ rfl hact (ip113 538 (by decide)) (op113_c17 21 (by decide)) rfl rfl air_toBool_1
    have s1 : RunsTo 33
        { ops := v2FnOps_113, ip := 529, codeSep := cs,
          stack := encodeScriptNum z1 :: encodeScriptNum c2 :: encodeScriptNum c3 :: encodeScriptNum c4 ::
                   encodeScriptNum c5 :: encodeScriptNum c6 :: encodeScriptNum c7 :: encodeScriptNum c0 :: base,
          altStack := encodeScriptNum (Int.ofNat 1) :: alt, controlStack := .loop 528 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_113, ip := 539, codeSep := cs,
          stack := encodeScriptNum c0 :: encodeScriptNum c1 :: encodeScriptNum c2 :: encodeScriptNum c3 ::
                   encodeScriptNum c4 :: encodeScriptNum c5 :: encodeScriptNum c6 :: encodeScriptNum c7 :: base,
          altStack := encodeScriptNum (Int.ofNat 0) :: alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
      rt_cast_cost (by decide) (runsTo_trans s1Body s1Exit)
    exact rt_cast_cost (by decide)
      (runsTo_trans (runsTo_trans (runsTo_trans s8 s7) (runsTo_trans s6 s5))
                    (runsTo_trans (runsTo_trans s4 s3) (runsTo_trans s2 s1)))
  -- Post (539..559, cost 24)
  have hcol528 : (col.extract 192 col.size).extract 0 528 = col.extract 192 720 :=
    air_ba_extract_extract col 192 col.size 0 528 (by omega) (Nat.le_refl _) (by decide) (by omega)
  have hyb528 : (yb.extract 192 yb.size).extract 0 528 = yb.extract 192 720 :=
    air_ba_extract_extract yb 192 yb.size 0 528 (by omega) (Nat.le_refl _) (by decide) (by omega)
  have hPost : RunsTo 24
      { ops := v2FnOps_113, ip := 539, codeSep := cs,
        stack := encodeScriptNum c0 :: encodeScriptNum c1 :: encodeScriptNum c2 :: encodeScriptNum c3 ::
                 encodeScriptNum c4 :: encodeScriptNum c5 :: encodeScriptNum c6 :: encodeScriptNum c7 :: base,
        altStack := encodeScriptNum (Int.ofNat 0) :: alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 559, codeSep := cs,
        stack := yb.extract 192 720 :: col.extract 192 720 :: encodeScriptNum 0 ::
                 encodeScriptNum c0 :: encodeScriptNum c1 :: encodeScriptNum c2 :: encodeScriptNum c3 ::
                 encodeScriptNum c4 :: encodeScriptNum c5 :: encodeScriptNum c6 :: encodeScriptNum c7 :: base,
        altStack := alt, controlStack := .loop 558 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_fromAlt hact (ip113 539 (by decide)) (op113_c17 22 (by decide))
      apply rt_drop hact (ip113 540 (by decide)) (op113_c17 23 (by decide))
      apply rt_push .op0 ByteArray.empty hcfg hact (ip113 541 (by decide)) (op113_c17 24 (by decide)) (by decide) (by decide)
      rw [← air_enc_0]
      apply rt_push (.direct 1) (ByteArray.mk #[0x21]) hcfg hact (ip113 542 (by decide)) (op113_c17 25 (by decide)) (by decide) (by decide)
      rw [← air_enc_33]
      apply rt_pick hcfg hact (ip113 543 (by decide)) (op113_c17 26 (by decide)) (fitsNum_small 33 (by decide)) rfl
      apply rt_smallInt 14 hact (ip113 544 (by decide)) (op113_c17 27 (by decide))
      apply rt_invoke cert_v2_fn14_SPLIT_192 hact (ip113 545 (by decide)) (op113_c17 28 (by decide)) hlk14 decode_v2FnBody_14
        ⟨hcfg, rfl, rfl, rfl, col, _, by omega, rfl, rfl⟩
      apply rt_nip hact (ip113 546 (by decide)) (op113_c17 29 (by decide))
      apply rt_push (.direct 2) (ByteArray.mk #[0x10, 0x02]) hcfg hact (ip113 547 (by decide)) (op113_c17 30 (by decide)) (by decide) (by decide)
      rw [← air_enc_528]
      apply rt_split hcfg hact (ip113 548 (by decide)) (op113_c17 31 (by decide)) (fitsNum_small 528 (by decide))
        (by rw [air_ba_extract_size col 192 col.size (by omega) (Nat.le_refl _)]; omega)
      apply rt_drop hact (ip113 549 (by decide)) (op113_c17 32 (by decide))
      rw [hcol528]
      apply rt_push (.direct 1) (ByteArray.mk #[0x17]) hcfg hact (ip113 550 (by decide)) (op113_c17 33 (by decide)) (by decide) (by decide)
      rw [← air_enc_23]
      apply rt_pick hcfg hact (ip113 551 (by decide)) (op113_c17 34 (by decide)) (fitsNum_small 23 (by decide)) rfl
      apply rt_smallInt 14 hact (ip113 552 (by decide)) (op113_c17 35 (by decide))
      apply rt_invoke cert_v2_fn14_SPLIT_192 hact (ip113 553 (by decide)) (op113_c17 36 (by decide)) hlk14 decode_v2FnBody_14
        ⟨hcfg, rfl, rfl, rfl, yb, _, by omega, rfl, rfl⟩
      apply rt_nip hact (ip113 554 (by decide)) (op113_c17 37 (by decide))
      apply rt_push (.direct 2) (ByteArray.mk #[0x10, 0x02]) hcfg hact (ip113 555 (by decide)) (op113_c17 38 (by decide)) (by decide) (by decide)
      rw [← air_enc_528]
      apply rt_split hcfg hact (ip113 556 (by decide)) (op113_c17 39 (by decide)) (fitsNum_small 528 (by decide))
        (by rw [air_ba_extract_size yb 192 yb.size (by omega) (Nat.le_refl _)]; omega)
      apply rt_drop hact (ip113 557 (by decide)) (op113_c17 40 (by decide))
      rw [hyb528]
      exact runsTo_begin _ rfl hact (ip113 558 (by decide)) (op113_c18 0 (by decide))
    · decide
  have hArr8 : Array.ofFn (n := 8) (fun i => decodeEF3_24 (yb.extract (24 * i.val) (24 * (i.val + 1)))) =
      #[getY 0, getY 1, getY 2, getY 3, getY 4, getY 5, getY 6, getY 7] := rfl
  have hAll : RunsTo 722
      { ops := v2FnOps_113, ip := 517, codeSep := cs, stack := base, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 559, codeSep := cs,
        stack := yb.extract 192 720 :: col.extract 192 720 :: encodeScriptNum 0 ::
                 encodeScriptNum c0 :: encodeScriptNum c1 :: encodeScriptNum c2 :: encodeScriptNum c3 ::
                 encodeScriptNum c4 :: encodeScriptNum c5 :: encodeScriptNum c6 :: encodeScriptNum c7 :: base,
        altStack := alt, controlStack := .loop 558 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
    rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre hLoop) hPost)
  dsimp only [c0, c1, c2, c3, c4, c5, c6, c7, z0, z1, z2, z3, z4, z5, z6, z7] at hAll
  rw [u0, u1, u2, u3, u4, u5, u6, u7, ← hArr8] at hAll
  exact hAll

/-- Single internal-round step of Phase 1 matching `evalAirV2BlockSpec`. -/
private def airMiStep (getC getY : Nat → EF3) (alpha : EF3) (p : Array EF3 × EF3) (rIdx : Nat) :
    Array EF3 × EF3 :=
  let (st, acc) := p
  (miSpec (st.set! 0 (getY (8 + rIdx))),
   EF3.add (EF3.mul acc alpha) (EF3.sub (getC (8 + rIdx)) (st.getD 0 EF3.zero)))

/-- One pair iteration body of Loop 4 (`ops 559..583`, cost `714` before `OP_UNTIL`):
    executes internal rounds `2*r` (raw `M_I`) and `2*r + 1` (canonical `M_I`). -/
private theorem air_phase1_mi_pair (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat)
    (acc0 alpha : EF3)
    (hmy2 hmy1 hmy0 hc16 hc8 h8nx h4po ap h4s0 h4s4 yb ssl s2 s1 s0 al nf nxt col r : ByteArray)
    (rest alt : List ByteArray) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (halpha : alpha.canonical) (hybSz : yb.size = 768) (hcolSz : col.size = 768)
    (hybC : ∀ i < 22, (decodeEF3_24 (yb.extract (24 * (8 + i)) (24 * (8 + i + 1)))).canonical)
    (hcolC : ∀ i < 22, (decodeEF3_24 (col.extract (24 * (8 + i)) (24 * (8 + i + 1)))).canonical)
    (rIdx : Nat) (hrIdx : rIdx < 11)
    (p1Acc st0 st1 st2 st3 st4 st5 st6 st7 : Int)
    (hp1B : PackedBound (3 * PNat * PNat + 13 * PNat) p1Acc)
    (hs0B : PackedBound PNat st0) (hs1B : PackedBound PNat st1) (hs2B : PackedBound PNat st2)
    (hs3B : PackedBound PNat st3) (hs4B : PackedBound PNat st4) (hs5B : PackedBound PNat st5)
    (hs6B : PackedBound PNat st6) (hs7B : PackedBound PNat st7) :
    let frame := hmy2 :: hmy1 :: hmy0 :: hc16 :: hc8 :: h8nx :: h4po :: ap :: h4s0 :: h4s4 ::
                 yb :: ssl :: s2 :: s1 :: s0 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest
    let base := encodeScriptNum acc0.c2 :: encodeScriptNum acc0.c1 :: encodeScriptNum acc0.c0 :: frame
    let getC := fun i => decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))
    let getY := fun i => decodeEF3_24 (yb.extract (24 * i) (24 * (i + 1)))
    let stIn : Array EF3 := #[unpack17EF3 st0, unpack17EF3 st1, unpack17EF3 st2, unpack17EF3 st3,
                              unpack17EF3 st4, unpack17EF3 st5, unpack17EF3 st6, unpack17EF3 st7]
    let (stOut, accOut) := airMiStep getC getY alpha (airMiStep getC getY alpha (stIn, unpack17EF3 p1Acc) (2 * rIdx)) (2 * rIdx + 1)
    ∃ (p1Acc' st0' st1' st2' st3' st4' st5' st6' st7' : Int),
      PackedBound (3 * PNat * PNat + 13 * PNat) p1Acc' ∧
      PackedBound PNat st0' ∧ PackedBound PNat st1' ∧ PackedBound PNat st2' ∧ PackedBound PNat st3' ∧
      PackedBound PNat st4' ∧ PackedBound PNat st5' ∧ PackedBound PNat st6' ∧ PackedBound PNat st7' ∧
      unpack17EF3 p1Acc' = accOut ∧
      unpack17EF3 st0' = stOut.getD 0 EF3.zero ∧ unpack17EF3 st1' = stOut.getD 1 EF3.zero ∧
      unpack17EF3 st2' = stOut.getD 2 EF3.zero ∧ unpack17EF3 st3' = stOut.getD 3 EF3.zero ∧
      unpack17EF3 st4' = stOut.getD 4 EF3.zero ∧ unpack17EF3 st5' = stOut.getD 5 EF3.zero ∧
      unpack17EF3 st6' = stOut.getD 6 EF3.zero ∧ unpack17EF3 st7' = stOut.getD 7 EF3.zero ∧
      RunsTo 714
        { ops := v2FnOps_113, ip := 559, codeSep := cs,
          stack := yb.extract (192 + 48 * rIdx) 720 :: col.extract (192 + 48 * rIdx) 720 ::
                   encodeScriptNum p1Acc ::
                   encodeScriptNum st0 :: encodeScriptNum st1 :: encodeScriptNum st2 :: encodeScriptNum st3 ::
                   encodeScriptNum st4 :: encodeScriptNum st5 :: encodeScriptNum st6 :: encodeScriptNum st7 :: base,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_113, ip := 583, codeSep := cs,
          stack := encodeScriptNum (if Int.ofNat (528 - 48 * (rIdx + 1)) == 0 then 1 else 0) ::
                   yb.extract (192 + 48 * (rIdx + 1)) 720 :: col.extract (192 + 48 * (rIdx + 1)) 720 ::
                   encodeScriptNum p1Acc' ::
                   encodeScriptNum st0' :: encodeScriptNum st1' :: encodeScriptNum st2' :: encodeScriptNum st3' ::
                   encodeScriptNum st4' :: encodeScriptNum st5' :: encodeScriptNum st6' :: encodeScriptNum st7' :: base,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk82 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x52]) = some v2FnBody_82 from rfl)
  have hlk87 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x57]) = some v2FnBody_87 from rfl)
  have hlk109 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x6d]) = some v2FnBody_109 from rfl)
  have hlk110 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x6e]) = some v2FnBody_110 from rfl)
  let frame := hmy2 :: hmy1 :: hmy0 :: hc16 :: hc8 :: h8nx :: h4po :: ap :: h4s0 :: h4s4 ::
               yb :: ssl :: s2 :: s1 :: s0 ::
               encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
               encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest
  let base := encodeScriptNum acc0.c2 :: encodeScriptNum acc0.c1 :: encodeScriptNum acc0.c0 :: frame
  let getC := fun i => decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))
  let getY := fun i => decodeEF3_24 (yb.extract (24 * i) (24 * (i + 1)))
  let off := 192 + 48 * rIdx
  -- Slice equalities for half-step A (off) and half-step B (off + 24)
  have hy0Sz : (yb.extract off 720).size = 528 - 48 * rIdx := by
    have h := air_ba_extract_size yb off 720 (by omega) (by omega); omega
  have hc0Sz : (col.extract off 720).size = 528 - 48 * rIdx := by
    have h := air_ba_extract_size col off 720 (by omega) (by omega); omega
  have hy0Head : (yb.extract off 720).extract 0 24 = yb.extract (24 * (8 + 2 * rIdx)) (24 * (8 + 2 * rIdx + 1)) := by
    rw [air_ba_extract_extract yb off 720 0 24 (by omega) (by omega) (by decide) (by omega)]
    rw [show off + 0 = 24 * (8 + 2 * rIdx) by omega, show off + 24 = 24 * (8 + 2 * rIdx + 1) by omega]
  have hc0Head : (col.extract off 720).extract 0 24 = col.extract (24 * (8 + 2 * rIdx)) (24 * (8 + 2 * rIdx + 1)) := by
    rw [air_ba_extract_extract col off 720 0 24 (by omega) (by omega) (by decide) (by omega)]
    rw [show off + 0 = 24 * (8 + 2 * rIdx) by omega, show off + 24 = 24 * (8 + 2 * rIdx + 1) by omega]
  have hy0Tail : (yb.extract off 720).extract 24 (yb.extract off 720).size = yb.extract (off + 24) 720 := by
    rw [hy0Sz, air_ba_extract_extract yb off 720 24 (528 - 48 * rIdx) (by omega) (by omega) (by omega) (by omega)]
    rw [show off + (528 - 48 * rIdx) = 720 by omega]
  have hc0Tail : (col.extract off 720).extract 24 (col.extract off 720).size = col.extract (off + 24) 720 := by
    rw [hc0Sz, air_ba_extract_extract col off 720 24 (528 - 48 * rIdx) (by omega) (by omega) (by omega) (by omega)]
    rw [show off + (528 - 48 * rIdx) = 720 by omega]
  have hy1Sz : (yb.extract (off + 24) 720).size = 504 - 48 * rIdx := by
    have h := air_ba_extract_size yb (off + 24) 720 (by omega) (by omega); omega
  have hc1Sz : (col.extract (off + 24) 720).size = 504 - 48 * rIdx := by
    have h := air_ba_extract_size col (off + 24) 720 (by omega) (by omega); omega
  have hy1Head : (yb.extract (off + 24) 720).extract 0 24 = yb.extract (24 * (8 + (2 * rIdx + 1))) (24 * (8 + (2 * rIdx + 1) + 1)) := by
    rw [air_ba_extract_extract yb (off + 24) 720 0 24 (by omega) (by omega) (by decide) (by omega), Nat.add_zero]
    rw [show off + 24 + 24 = 24 * (8 + (2 * rIdx + 1) + 1) by omega, show off + 24 = 24 * (8 + (2 * rIdx + 1)) by omega]
  have hc1Head : (col.extract (off + 24) 720).extract 0 24 = col.extract (24 * (8 + (2 * rIdx + 1))) (24 * (8 + (2 * rIdx + 1) + 1)) := by
    rw [air_ba_extract_extract col (off + 24) 720 0 24 (by omega) (by omega) (by decide) (by omega), Nat.add_zero]
    rw [show off + 24 + 24 = 24 * (8 + (2 * rIdx + 1) + 1) by omega, show off + 24 = 24 * (8 + (2 * rIdx + 1)) by omega]
  have hy1Tail : (yb.extract (off + 24) 720).extract 24 (yb.extract (off + 24) 720).size = yb.extract (192 + 48 * (rIdx + 1)) 720 := by
    rw [hy1Sz, air_ba_extract_extract yb (off + 24) 720 24 (504 - 48 * rIdx) (by omega) (by omega) (by omega) (by omega)]
    rw [show off + 24 + 24 = 192 + 48 * (rIdx + 1) by omega, show off + 24 + (504 - 48 * rIdx) = 720 by omega]
  have hc1Tail : (col.extract (off + 24) 720).extract 24 (col.extract (off + 24) 720).size = col.extract (192 + 48 * (rIdx + 1)) 720 := by
    rw [hc1Sz, air_ba_extract_extract col (off + 24) 720 24 (504 - 48 * rIdx) (by omega) (by omega) (by omega) (by omega)]
    rw [show off + 24 + 24 = 192 + 48 * (rIdx + 1) by omega, show off + 24 + (504 - 48 * rIdx) = 720 by omega]
  -- Half-step A algebra (round 2*rIdx)
  let yA := getY (8 + 2 * rIdx)
  let cA := getC (8 + 2 * rIdx)
  have hyAC : yA.canonical := hybC (2 * rIdx) (by omega)
  have hcAC : cA.canonical := hcolC (2 * rIdx) (by omega)
  have hyAB : PackedBound PNat (pack17 yA) := pack17_packedBound yA hyAC
  have hcAB : PackedBound PNat (pack17 cA) := pack17_packedBound cA hcAC
  have hDiffAEq : pack17 cA - st0 + P_PACKED = pack17 cA - st0 + P_PACKED * Int.ofNat 1 := by simp
  have hDiffAB : PackedBound (2 * PNat) (pack17 cA - st0 + P_PACKED) := by
    rw [hDiffAEq]; exact packedBound_mono (by omega) (packedBound_sub_bias_P 1 hcAB hs0B (by omega))
  have hDiffAU : unpack17EF3 (pack17 cA - st0 + P_PACKED) = EF3.sub cA (unpack17EF3 st0) := by
    rw [hDiffAEq, packedBound_sub_bias_P_unpack 1 (by decide) (by omega) hcAB hs0B, unpack17EF3_pack17 cA hcAC]
  have hAccLim : 3 * PNat * PNat + 13 * PNat ≤ 128 * 256 ^ 16 := by decide
  rcases hp1B with ⟨px0, px1, px2, hpx0, hpx1, hpx2, hp1Eq⟩
  have hp1Unp : (⟨Int.ofNat px0 % P, Int.ofNat px1 % P, Int.ofNat px2 % P⟩ : EF3) = unpack17EF3 p1Acc := by
    rw [hp1Eq, unpack17EF3_of_slots px0 px1 px2 (by omega) (by omega) (by omega)]
  let prodA := mulCol17Pk (colsk alpha) (unpack17EF3 p1Acc)
  have hprodAB : PackedBound (3 * PNat * PNat) prodA :=
    packedBound_mulCol17Pk alpha (unpack17EF3 p1Acc) halpha (unpack17EF3_canonical p1Acc)
  let p1Acc1 := (pack17 cA - st0) + P_PACKED + prodA
  have hp1Acc1B : PackedBound (3 * PNat * PNat + 2 * PNat) p1Acc1 :=
    packedBound_mono (by omega) (packedBound_add hDiffAB hprodAB)
  have hp1Acc1Fits : FitsNum p1Acc1 := packedBound_fitsNum (by decide) hp1Acc1B
  have hp1Acc1U : unpack17EF3 p1Acc1 = EF3.add (EF3.mul (unpack17EF3 p1Acc) alpha) (EF3.sub cA (unpack17EF3 st0)) := by
    dsimp only [p1Acc1]
    rw [packedBound_add_unpack (by decide) hDiffAB hprodAB, hDiffAU,
        unpack17EF3_mulCol17Pk alpha _ halpha (unpack17EF3_canonical p1Acc), EF3.mul_comm, ef3_add_comm]
  have hMiA := (p2IntMat_bounds_and_spec (pack17 yA) st1 st2 st3 st4 st5 st6 st7 PNat (by omega)
    hyAB hs1B hs2B hs3B hs4B hs5B hs6B hs7B).1 (Nat.le_refl _)
  dsimp only at hMiA
  let mA := p2IntMatRaw (pack17 yA) st1 st2 st3 st4 st5 st6 st7
  have hMiA' : IsPack17 (pack17 yA + st1 + st2 + st3 + st4 + st5 + st6 + st7 + st3 * inv2) ∧
      IsPack17 (pack17 yA + st1 + st2 + st3 + st4 + st5 + st6 + st7 + st5 * negInv2) ∧
      PackedBound (12 * PNat) mA.1 ∧ PackedBound (12 * PNat) mA.2.1 ∧ PackedBound (12 * PNat) mA.2.2.1 ∧
      PackedBound PNat mA.2.2.2.1 ∧ PackedBound (12 * PNat) mA.2.2.2.2.1 ∧ PackedBound PNat mA.2.2.2.2.2.1 ∧
      PackedBound (12 * PNat) mA.2.2.2.2.2.2.1 ∧ PackedBound (12 * PNat) mA.2.2.2.2.2.2.2 ∧
      unpack17EF3 mA.1 = (miSpec #[unpack17EF3 (pack17 yA), unpack17EF3 st1, unpack17EF3 st2, unpack17EF3 st3,
                                    unpack17EF3 st4, unpack17EF3 st5, unpack17EF3 st6, unpack17EF3 st7]).getD 0 EF3.zero ∧
      unpack17EF3 mA.2.1 = (miSpec #[unpack17EF3 (pack17 yA), unpack17EF3 st1, unpack17EF3 st2, unpack17EF3 st3,
                                      unpack17EF3 st4, unpack17EF3 st5, unpack17EF3 st6, unpack17EF3 st7]).getD 1 EF3.zero ∧
      unpack17EF3 mA.2.2.1 = (miSpec #[unpack17EF3 (pack17 yA), unpack17EF3 st1, unpack17EF3 st2, unpack17EF3 st3,
                                        unpack17EF3 st4, unpack17EF3 st5, unpack17EF3 st6, unpack17EF3 st7]).getD 2 EF3.zero ∧
      unpack17EF3 mA.2.2.2.1 = (miSpec #[unpack17EF3 (pack17 yA), unpack17EF3 st1, unpack17EF3 st2, unpack17EF3 st3,
                                          unpack17EF3 st4, unpack17EF3 st5, unpack17EF3 st6, unpack17EF3 st7]).getD 3 EF3.zero ∧
      unpack17EF3 mA.2.2.2.2.1 = (miSpec #[unpack17EF3 (pack17 yA), unpack17EF3 st1, unpack17EF3 st2, unpack17EF3 st3,
                                            unpack17EF3 st4, unpack17EF3 st5, unpack17EF3 st6, unpack17EF3 st7]).getD 4 EF3.zero ∧
      unpack17EF3 mA.2.2.2.2.2.1 = (miSpec #[unpack17EF3 (pack17 yA), unpack17EF3 st1, unpack17EF3 st2, unpack17EF3 st3,
                                              unpack17EF3 st4, unpack17EF3 st5, unpack17EF3 st6, unpack17EF3 st7]).getD 5 EF3.zero ∧
      unpack17EF3 mA.2.2.2.2.2.2.1 = (miSpec #[unpack17EF3 (pack17 yA), unpack17EF3 st1, unpack17EF3 st2, unpack17EF3 st3,
                                                unpack17EF3 st4, unpack17EF3 st5, unpack17EF3 st6, unpack17EF3 st7]).getD 6 EF3.zero ∧
      unpack17EF3 mA.2.2.2.2.2.2.2 = (miSpec #[unpack17EF3 (pack17 yA), unpack17EF3 st1, unpack17EF3 st2, unpack17EF3 st3,
                                                unpack17EF3 st4, unpack17EF3 st5, unpack17EF3 st6, unpack17EF3 st7]).getD 7 EF3.zero := hMiA
  rcases hMiA' with ⟨hAis3, hAis5, hmA0, hmA1, hmA2, hmA3, hmA4, hmA5, hmA6, hmA7,
                     umA0, umA1, umA2, umA3, umA4, umA5, umA6, umA7⟩
  let a0 := mA.1; let a1 := mA.2.1; let a2 := mA.2.2.1; let a3 := mA.2.2.2.1
  let a4 := mA.2.2.2.2.1; let a5 := mA.2.2.2.2.2.1; let a6 := mA.2.2.2.2.2.2.1; let a7 := mA.2.2.2.2.2.2.2
  -- Half-step B algebra (round 2*rIdx + 1)
  let yB := getY (8 + (2 * rIdx + 1))
  let cB := getC (8 + (2 * rIdx + 1))
  have hyBC : yB.canonical := hybC (2 * rIdx + 1) (by omega)
  have hcBC : cB.canonical := hcolC (2 * rIdx + 1) (by omega)
  have hyBB : PackedBound PNat (pack17 yB) := pack17_packedBound yB hyBC
  have hcBB : PackedBound PNat (pack17 cB) := pack17_packedBound cB hcBC
  have hDiffBEq : pack17 cB - a0 + P_PACKED * 12 = pack17 cB - a0 + P_PACKED * Int.ofNat 12 := rfl
  have hDiffBB : PackedBound (13 * PNat) (pack17 cB - a0 + P_PACKED * 12) := by
    rw [hDiffBEq]; exact packedBound_mono (by omega) (packedBound_sub_bias_P 12 hcBB hmA0 (by omega))
  have hDiffBU : unpack17EF3 (pack17 cB - a0 + P_PACKED * 12) = EF3.sub cB (unpack17EF3 a0) := by
    rw [hDiffBEq, packedBound_sub_bias_P_unpack 12 (by decide) (by omega) hcBB hmA0, unpack17EF3_pack17 cB hcBC]
  have hAcc1Lim : 3 * PNat * PNat + 2 * PNat ≤ 128 * 256 ^ 16 := by decide
  rcases hp1Acc1B with ⟨qx0, qx1, qx2, hqx0, hqx1, hqx2, hp1Acc1Eq⟩
  have hp1Acc1Unp : (⟨Int.ofNat qx0 % P, Int.ofNat qx1 % P, Int.ofNat qx2 % P⟩ : EF3) = unpack17EF3 p1Acc1 := by
    rw [hp1Acc1Eq, unpack17EF3_of_slots qx0 qx1 qx2 (by omega) (by omega) (by omega)]
  let prodB := mulCol17Pk (colsk alpha) (unpack17EF3 p1Acc1)
  have hprodBB : PackedBound (3 * PNat * PNat) prodB :=
    packedBound_mulCol17Pk alpha (unpack17EF3 p1Acc1) halpha (unpack17EF3_canonical p1Acc1)
  let p1Acc2 := (pack17 cB - a0) + P_PACKED * 12 + prodB
  have hp1Acc2B : PackedBound (3 * PNat * PNat + 13 * PNat) p1Acc2 :=
    packedBound_mono (by omega) (packedBound_add hDiffBB hprodBB)
  have hp1Acc2U : unpack17EF3 p1Acc2 = EF3.add (EF3.mul (unpack17EF3 p1Acc1) alpha) (EF3.sub cB (unpack17EF3 a0)) := by
    dsimp only [p1Acc2]
    rw [packedBound_add_unpack (by decide) hDiffBB hprodBB, hDiffBU,
        unpack17EF3_mulCol17Pk alpha _ halpha (unpack17EF3_canonical p1Acc1), EF3.mul_comm, ef3_add_comm]
  have hMiB := (p2IntMat_bounds_and_spec (pack17 yB) a1 a2 a3 a4 a5 a6 a7 (12 * PNat) (Nat.le_refl _)
    (packedBound_mono (by omega) hyBB) hmA1 hmA2 hmA3 hmA4 hmA5 hmA6 hmA7).2
  dsimp only at hMiB
  let mB := p2IntMatCanon (pack17 yB) a1 a2 a3 a4 a5 a6 a7
  have hMiB' : IsPack17 (pack17 yB + a1 + a2 + a3 + a4 + a5 + a6 + a7 - 2 * pack17 yB + P_PACKED * 24) ∧
      IsPack17 (pack17 yB + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a1) ∧
      IsPack17 (pack17 yB + a1 + a2 + a3 + a4 + a5 + a6 + a7 + 2 * a2) ∧
      IsPack17 (pack17 yB + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a3 * inv2) ∧
      IsPack17 (pack17 yB + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a4 * 3) ∧
      IsPack17 (pack17 yB + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a5 * negInv2) ∧
      IsPack17 (pack17 yB + a1 + a2 + a3 + a4 + a5 + a6 + a7 - a6 * 3 + P_PACKED * 36) ∧
      IsPack17 (pack17 yB + a1 + a2 + a3 + a4 + a5 + a6 + a7 - a7 * 4 + P_PACKED * 48) ∧
      PackedBound PNat mB.1 ∧ PackedBound PNat mB.2.1 ∧ PackedBound PNat mB.2.2.1 ∧
      PackedBound PNat mB.2.2.2.1 ∧ PackedBound PNat mB.2.2.2.2.1 ∧ PackedBound PNat mB.2.2.2.2.2.1 ∧
      PackedBound PNat mB.2.2.2.2.2.2.1 ∧ PackedBound PNat mB.2.2.2.2.2.2.2 ∧
      unpack17EF3 mB.1 = (miSpec #[unpack17EF3 (pack17 yB), unpack17EF3 a1, unpack17EF3 a2, unpack17EF3 a3,
                                    unpack17EF3 a4, unpack17EF3 a5, unpack17EF3 a6, unpack17EF3 a7]).getD 0 EF3.zero ∧
      unpack17EF3 mB.2.1 = (miSpec #[unpack17EF3 (pack17 yB), unpack17EF3 a1, unpack17EF3 a2, unpack17EF3 a3,
                                      unpack17EF3 a4, unpack17EF3 a5, unpack17EF3 a6, unpack17EF3 a7]).getD 1 EF3.zero ∧
      unpack17EF3 mB.2.2.1 = (miSpec #[unpack17EF3 (pack17 yB), unpack17EF3 a1, unpack17EF3 a2, unpack17EF3 a3,
                                        unpack17EF3 a4, unpack17EF3 a5, unpack17EF3 a6, unpack17EF3 a7]).getD 2 EF3.zero ∧
      unpack17EF3 mB.2.2.2.1 = (miSpec #[unpack17EF3 (pack17 yB), unpack17EF3 a1, unpack17EF3 a2, unpack17EF3 a3,
                                          unpack17EF3 a4, unpack17EF3 a5, unpack17EF3 a6, unpack17EF3 a7]).getD 3 EF3.zero ∧
      unpack17EF3 mB.2.2.2.2.1 = (miSpec #[unpack17EF3 (pack17 yB), unpack17EF3 a1, unpack17EF3 a2, unpack17EF3 a3,
                                            unpack17EF3 a4, unpack17EF3 a5, unpack17EF3 a6, unpack17EF3 a7]).getD 4 EF3.zero ∧
      unpack17EF3 mB.2.2.2.2.2.1 = (miSpec #[unpack17EF3 (pack17 yB), unpack17EF3 a1, unpack17EF3 a2, unpack17EF3 a3,
                                              unpack17EF3 a4, unpack17EF3 a5, unpack17EF3 a6, unpack17EF3 a7]).getD 5 EF3.zero ∧
      unpack17EF3 mB.2.2.2.2.2.2.1 = (miSpec #[unpack17EF3 (pack17 yB), unpack17EF3 a1, unpack17EF3 a2, unpack17EF3 a3,
                                                unpack17EF3 a4, unpack17EF3 a5, unpack17EF3 a6, unpack17EF3 a7]).getD 6 EF3.zero ∧
      unpack17EF3 mB.2.2.2.2.2.2.2 = (miSpec #[unpack17EF3 (pack17 yB), unpack17EF3 a1, unpack17EF3 a2, unpack17EF3 a3,
                                                unpack17EF3 a4, unpack17EF3 a5, unpack17EF3 a6, unpack17EF3 a7]).getD 7 EF3.zero := hMiB
  rcases hMiB' with ⟨hBis0, hBis1, hBis2, hBis3, hBis4, hBis5, hBis6, hBis7,
                     hmB0, hmB1, hmB2, hmB3, hmB4, hmB5, hmB6, hmB7,
                     umB0, umB1, umB2, umB3, umB4, umB5, umB6, umB7⟩
  -- Match unpack17EF3 outputs to airMiStep ∘ airMiStep
  let stIn : Array EF3 := #[unpack17EF3 st0, unpack17EF3 st1, unpack17EF3 st2, unpack17EF3 st3,
                            unpack17EF3 st4, unpack17EF3 st5, unpack17EF3 st6, unpack17EF3 st7]
  have hstInSet : stIn.set! 0 yA =
      #[unpack17EF3 (pack17 yA), unpack17EF3 st1, unpack17EF3 st2, unpack17EF3 st3,
        unpack17EF3 st4, unpack17EF3 st5, unpack17EF3 st6, unpack17EF3 st7] := by
    rw [unpack17EF3_pack17 yA hyAC]; rfl
  let stMid := miSpec (stIn.set! 0 yA)
  have hstMidSet : stMid.set! 0 yB =
      #[unpack17EF3 (pack17 yB), unpack17EF3 a1, unpack17EF3 a2, unpack17EF3 a3,
        unpack17EF3 a4, unpack17EF3 a5, unpack17EF3 a6, unpack17EF3 a7] := by
    rw [unpack17EF3_pack17 yB hyBC, umA1, umA2, umA3, umA4, umA5, umA6, umA7, ← hstInSet]
    dsimp only [stMid]; unfold miSpec; rfl
  have hstMid0 : stMid.getD 0 EF3.zero = unpack17EF3 a0 := by rw [umA0, ← hstInSet]
  -- Execute Half-step A (559..569, cost 280)
  have hRunA : RunsTo 280
      { ops := v2FnOps_113, ip := 559, codeSep := cs,
        stack := yb.extract off 720 :: col.extract off 720 :: encodeScriptNum p1Acc ::
                 encodeScriptNum st0 :: encodeScriptNum st1 :: encodeScriptNum st2 :: encodeScriptNum st3 ::
                 encodeScriptNum st4 :: encodeScriptNum st5 :: encodeScriptNum st6 :: encodeScriptNum st7 :: base,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 569, codeSep := cs,
        stack := yb.extract (off + 24) 720 :: col.extract (off + 24) 720 :: encodeScriptNum p1Acc1 ::
                 encodeScriptNum a0 :: encodeScriptNum a1 :: encodeScriptNum a2 :: encodeScriptNum a3 ::
                 encodeScriptNum a4 :: encodeScriptNum a5 :: encodeScriptNum a6 :: encodeScriptNum a7 :: base,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_push (.direct 1) (ByteArray.mk #[0x52]) hcfg hact (ip113 559 (by decide)) (op113_c18 1 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn82_SPLIT_PK24_DIFF_P hact (ip113 560 (by decide)) (op113_c18 2 (by decide)) hlk82 decode_v2FnBody_82
        ⟨hcfg, htbl, rfl, rfl, yb.extract off 720, col.extract off 720, encodeScriptNum p1Acc, st0, _,
         by omega, by omega, packedBound_fitsNum (by decide) hs0B,
         by rw [hc0Head]; exact air_fitsNum_sub_packed (by decide) (by decide) hcAB hs0B, rfl, rfl, rfl⟩
      rw [hc0Head, hy0Head, hc0Tail, hy0Tail, air_pack17_PPP_eq_P_PACKED]
      apply rt_push (.direct 1) (ByteArray.mk #[0x57]) hcfg hact (ip113 561 (by decide)) (op113_c18 3 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn87_ADD_PICK30_COL17_ALT hact (ip113 562 (by decide)) (op113_c18 4 (by decide)) hlk87 decode_v2FnBody_87
        ⟨hcfg, htbl, rfl, rfl, pack17 cA - st0, P_PACKED, alpha, px0, px1, px2, encodeScriptNum st0,
         col.extract (off + 24) 720, encodeScriptNum (pack17 yA),
         encodeScriptNum st1 :: encodeScriptNum st2 :: encodeScriptNum st3 :: encodeScriptNum st4 ::
           encodeScriptNum st5 :: encodeScriptNum st6 :: encodeScriptNum st7 :: base,
         yb.extract (off + 24) 720 :: alt,
         air_fitsNum_sub_packed (by decide) (by decide) hcAB hs0B, fitsNum_P_PACKED,
         packedBound_fitsNum (by decide) hDiffAB, halpha, by omega, by omega, by omega,
         by rw [hp1Unp]; exact hp1Acc1Fits,
         rfl, rfl, rfl, by rw [hp1Eq], rfl, rfl, rfl⟩
      rw [hp1Unp]
      apply rt_push (.direct 1) (ByteArray.mk #[0x6d]) hcfg hact (ip113 563 (by decide)) (op113_c18 5 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn109_P2_INT_MAT_RAW hact (ip113 564 (by decide)) (op113_c18 6 (by decide)) hlk109 decode_v2FnBody_109
        ⟨hcfg, htbl, rfl, rfl, rfl, pack17 yA, st1, st2, st3, st4, st5, st6, st7, base,
         (packedBound_lt_65 (by decide) hyAB).1, (packedBound_lt_65 (by decide) hyAB).2,
         (packedBound_lt_65 (by decide) hs1B).1, (packedBound_lt_65 (by decide) hs1B).2,
         (packedBound_lt_65 (by decide) hs2B).1, (packedBound_lt_65 (by decide) hs2B).2,
         (packedBound_lt_65 (by decide) hs3B).1, (packedBound_lt_65 (by decide) hs3B).2,
         (packedBound_lt_65 (by decide) hs4B).1, (packedBound_lt_65 (by decide) hs4B).2,
         (packedBound_lt_65 (by decide) hs5B).1, (packedBound_lt_65 (by decide) hs5B).2,
         (packedBound_lt_65 (by decide) hs6B).1, (packedBound_lt_65 (by decide) hs6B).2,
         (packedBound_lt_65 (by decide) hs7B).1, (packedBound_lt_65 (by decide) hs7B).2,
         hAis3, hAis5, rfl, rfl⟩
      apply rt_fromAlt hact (ip113 565 (by decide)) (op113_c18 7 (by decide))
      apply rt_fromAlt hact (ip113 566 (by decide)) (op113_c18 8 (by decide))
      apply rt_swap hact (ip113 567 (by decide)) (op113_c18 9 (by decide))
      apply rt_fromAlt hact (ip113 568 (by decide)) (op113_c18 10 (by decide))
      exact runsTo_refl _
    · decide
  -- Execute Half-step B (569..583, cost 434)
  have hy2Sz : (yb.extract (192 + 48 * (rIdx + 1)) 720).data.size = 528 - 48 * (rIdx + 1) := by
    have h := air_ba_extract_size yb (192 + 48 * (rIdx + 1)) 720 (by omega) (by omega)
    simp only [ByteArray.size] at h; omega
  have hRunB : RunsTo 434
      { ops := v2FnOps_113, ip := 569, codeSep := cs,
        stack := yb.extract (off + 24) 720 :: col.extract (off + 24) 720 :: encodeScriptNum p1Acc1 ::
                 encodeScriptNum a0 :: encodeScriptNum a1 :: encodeScriptNum a2 :: encodeScriptNum a3 ::
                 encodeScriptNum a4 :: encodeScriptNum a5 :: encodeScriptNum a6 :: encodeScriptNum a7 :: base,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 583, codeSep := cs,
        stack := encodeScriptNum (if Int.ofNat (528 - 48 * (rIdx + 1)) == 0 then 1 else 0) ::
                 yb.extract (192 + 48 * (rIdx + 1)) 720 :: col.extract (192 + 48 * (rIdx + 1)) 720 ::
                 encodeScriptNum p1Acc2 ::
                 encodeScriptNum mB.1 :: encodeScriptNum mB.2.1 :: encodeScriptNum mB.2.2.1 :: encodeScriptNum mB.2.2.2.1 ::
                 encodeScriptNum mB.2.2.2.2.1 :: encodeScriptNum mB.2.2.2.2.2.1 :: encodeScriptNum mB.2.2.2.2.2.2.1 ::
                 encodeScriptNum mB.2.2.2.2.2.2.2 :: base,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_push (.direct 1) (ByteArray.mk #[0x52]) hcfg hact (ip113 569 (by decide)) (op113_c18 11 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn82_SPLIT_PK24_DIFF_P hact (ip113 570 (by decide)) (op113_c18 12 (by decide)) hlk82 decode_v2FnBody_82
        ⟨hcfg, htbl, rfl, rfl, yb.extract (off + 24) 720, col.extract (off + 24) 720, encodeScriptNum p1Acc1, a0, _,
         by omega, by omega, packedBound_fitsNum (by decide) hmA0,
         by rw [hc1Head]; exact air_fitsNum_sub_packed (by decide) (by decide) hcBB hmA0, rfl, rfl, rfl⟩
      rw [hc1Head, hy1Head, hc1Tail, hy1Tail, air_pack17_PPP_eq_P_PACKED]
      apply rt_smallInt 12 hact (ip113 571 (by decide)) (op113_c18 13 (by decide))
      apply rt_mul hcfg hact (ip113 572 (by decide)) (op113_c18 14 (by decide))
        fitsNum_P_PACKED (fitsNum_small 12 (by decide)) air_fitsNum_P_PACKED_12
      apply rt_push (.direct 1) (ByteArray.mk #[0x57]) hcfg hact (ip113 573 (by decide)) (op113_c18 15 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn87_ADD_PICK30_COL17_ALT hact (ip113 574 (by decide)) (op113_c18 16 (by decide)) hlk87 decode_v2FnBody_87
        ⟨hcfg, htbl, rfl, rfl, pack17 cB - a0, P_PACKED * 12, alpha, qx0, qx1, qx2, encodeScriptNum a0,
         col.extract (192 + 48 * (rIdx + 1)) 720, encodeScriptNum (pack17 yB),
         encodeScriptNum a1 :: encodeScriptNum a2 :: encodeScriptNum a3 :: encodeScriptNum a4 ::
           encodeScriptNum a5 :: encodeScriptNum a6 :: encodeScriptNum a7 :: base,
         yb.extract (192 + 48 * (rIdx + 1)) 720 :: alt,
         air_fitsNum_sub_packed (by decide) (by decide) hcBB hmA0, air_fitsNum_P_PACKED_12,
         packedBound_fitsNum (by decide) hDiffBB, halpha, by omega, by omega, by omega,
         by rw [hp1Acc1Unp]; exact packedBound_fitsNum (by decide) hp1Acc2B,
         rfl, rfl, rfl, by rw [hp1Acc1Eq]; rfl, rfl, rfl, rfl⟩
      rw [hp1Acc1Unp]
      apply rt_push (.direct 1) (ByteArray.mk #[0x6e]) hcfg hact (ip113 575 (by decide)) (op113_c18 17 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn110_P2_INT_MAT_CANON hact (ip113 576 (by decide)) (op113_c18 18 (by decide)) hlk110 decode_v2FnBody_110
        ⟨hcfg, htbl, rfl, rfl, rfl, pack17 yB, a1, a2, a3, a4, a5, a6, a7, base,
         (packedBound_lt_65 (by decide) hyBB).1, (packedBound_lt_65 (by decide) hyBB).2,
         (packedBound_lt_65 (by decide) hmA1).1, (packedBound_lt_65 (by decide) hmA1).2,
         (packedBound_lt_65 (by decide) hmA2).1, (packedBound_lt_65 (by decide) hmA2).2,
         (packedBound_lt_65 (by decide) hmA3).1, (packedBound_lt_65 (by decide) hmA3).2,
         (packedBound_lt_65 (by decide) hmA4).1, (packedBound_lt_65 (by decide) hmA4).2,
         (packedBound_lt_65 (by decide) hmA5).1, (packedBound_lt_65 (by decide) hmA5).2,
         (packedBound_lt_65 (by decide) hmA6).1, (packedBound_lt_65 (by decide) hmA6).2,
         (packedBound_lt_65 (by decide) hmA7).1, (packedBound_lt_65 (by decide) hmA7).2,
         hBis0, hBis1, hBis2, hBis3, hBis4, hBis5, hBis6, hBis7, rfl, rfl⟩
      apply rt_fromAlt hact (ip113 577 (by decide)) (op113_c18 19 (by decide))
      apply rt_fromAlt hact (ip113 578 (by decide)) (op113_c18 20 (by decide))
      apply rt_swap hact (ip113 579 (by decide)) (op113_c18 21 (by decide))
      apply rt_fromAlt hact (ip113 580 (by decide)) (op113_c18 22 (by decide))
      apply rt_size hact (ip113 581 (by decide)) (op113_c18 23 (by decide))
      rw [hy2Sz]
      apply rt_not hcfg hact (ip113 582 (by decide)) (op113_c18 24 (by decide)) (fitsNum_small _ (by omega))
      exact runsTo_refl _
    · decide
  refine ⟨p1Acc2, mB.1, mB.2.1, mB.2.2.1, mB.2.2.2.1, mB.2.2.2.2.1, mB.2.2.2.2.2.1,
          mB.2.2.2.2.2.2.1, mB.2.2.2.2.2.2.2,
          hp1Acc2B, hmB0, hmB1, hmB2, hmB3, hmB4, hmB5, hmB6, hmB7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          rt_cast_cost (by decide) (runsTo_trans hRunA hRunB)⟩
  · rw [hp1Acc2U, hp1Acc1U, ← hstMid0]; rfl
  · rw [umB0, ← hstMidSet]
  · rw [umB1, ← hstMidSet]
  · rw [umB2, ← hstMidSet]
  · rw [umB3, ← hstMidSet]
  · rw [umB4, ← hstMidSet]
  · rw [umB5, ← hstMidSet]
  · rw [umB6, ← hstMidSet]
  · rw [umB7, ← hstMidSet]

/-- Helper: folding `2 * (k + 1)` internal rounds splits off the first pair `(m, m+1)`. -/
private theorem air_mi_foldl_pair (getC getY : Nat → EF3) (alpha : EF3) (init : Array EF3 × EF3)
    (m k : Nat) :
    (List.range (2 * (k + 1))).foldl (fun p j => airMiStep getC getY alpha p (m + j)) init =
      (List.range (2 * k)).foldl (fun p j => airMiStep getC getY alpha p (m + 2 + j))
        (airMiStep getC getY alpha (airMiStep getC getY alpha init m) (m + 1)) := by
  have hrange : List.range (2 * (k + 1)) = 0 :: 1 :: (List.range (2 * k)).map (· + 2) := by
    have h1 : ∀ n : Nat, List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ (n := n + 1)]
        conv => rhs; rw [List.range_succ (n := n)]
        rw [ih, List.map_append, List.map_singleton]; rfl
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, h1 (2 * k + 1), h1 (2 * k),
        List.map_cons, List.map_map]; rfl
  rw [hrange, List.foldl_cons, List.foldl_cons, List.foldl_map]
  simp only [Nat.add_zero]
  exact list_foldl_congr _ _ _ _ (fun j _ p => by rw [show m + (j + 2) = m + 2 + j by omega])

/-- Loop 4 induction (`k` remaining pairs, `1 ≤ k ≤ 11`, cost `715 * k`). -/
private theorem air_phase1_mi_loop_aux (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat)
    (acc0 alpha : EF3)
    (hmy2 hmy1 hmy0 hc16 hc8 h8nx h4po ap h4s0 h4s4 yb ssl s2 s1 s0 al nf nxt col r : ByteArray)
    (rest alt : List ByteArray) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (halpha : alpha.canonical) (hybSz : yb.size = 768) (hcolSz : col.size = 768)
    (hybC : ∀ i < 22, (decodeEF3_24 (yb.extract (24 * (8 + i)) (24 * (8 + i + 1)))).canonical)
    (hcolC : ∀ i < 22, (decodeEF3_24 (col.extract (24 * (8 + i)) (24 * (8 + i + 1)))).canonical) :
    ∀ (k : Nat), 1 ≤ k → k ≤ 11 →
    ∀ (p1Acc st0 st1 st2 st3 st4 st5 st6 st7 : Int),
      PackedBound (3 * PNat * PNat + 13 * PNat) p1Acc →
      PackedBound PNat st0 → PackedBound PNat st1 → PackedBound PNat st2 → PackedBound PNat st3 →
      PackedBound PNat st4 → PackedBound PNat st5 → PackedBound PNat st6 → PackedBound PNat st7 →
      let frame := hmy2 :: hmy1 :: hmy0 :: hc16 :: hc8 :: h8nx :: h4po :: ap :: h4s0 :: h4s4 ::
                   yb :: ssl :: s2 :: s1 :: s0 ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                   encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest
      let base := encodeScriptNum acc0.c2 :: encodeScriptNum acc0.c1 :: encodeScriptNum acc0.c0 :: frame
      let getC := fun i => decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))
      let getY := fun i => decodeEF3_24 (yb.extract (24 * i) (24 * (i + 1)))
      let stIn : Array EF3 := #[unpack17EF3 st0, unpack17EF3 st1, unpack17EF3 st2, unpack17EF3 st3,
                                unpack17EF3 st4, unpack17EF3 st5, unpack17EF3 st6, unpack17EF3 st7]
      let rIdx := 11 - k
      let miRes := (List.range (2 * k)).foldl (fun p j => airMiStep getC getY alpha p (2 * rIdx + j)) (stIn, unpack17EF3 p1Acc)
      ∃ (p1Fin f0 f1 f2 f3 f4 f5 f6 f7 : Int),
        PackedBound (3 * PNat * PNat + 13 * PNat) p1Fin ∧
        PackedBound PNat f0 ∧ PackedBound PNat f1 ∧ PackedBound PNat f2 ∧ PackedBound PNat f3 ∧
        PackedBound PNat f4 ∧ PackedBound PNat f5 ∧ PackedBound PNat f6 ∧ PackedBound PNat f7 ∧
        unpack17EF3 p1Fin = miRes.2 ∧
        unpack17EF3 f0 = miRes.1.getD 0 EF3.zero ∧ unpack17EF3 f1 = miRes.1.getD 1 EF3.zero ∧
        unpack17EF3 f2 = miRes.1.getD 2 EF3.zero ∧ unpack17EF3 f3 = miRes.1.getD 3 EF3.zero ∧
        unpack17EF3 f4 = miRes.1.getD 4 EF3.zero ∧ unpack17EF3 f5 = miRes.1.getD 5 EF3.zero ∧
        unpack17EF3 f6 = miRes.1.getD 6 EF3.zero ∧ unpack17EF3 f7 = miRes.1.getD 7 EF3.zero ∧
        RunsTo (715 * k)
          { ops := v2FnOps_113, ip := 559, codeSep := cs,
            stack := yb.extract (192 + 48 * rIdx) 720 :: col.extract (192 + 48 * rIdx) 720 ::
                     encodeScriptNum p1Acc ::
                     encodeScriptNum st0 :: encodeScriptNum st1 :: encodeScriptNum st2 :: encodeScriptNum st3 ::
                     encodeScriptNum st4 :: encodeScriptNum st5 :: encodeScriptNum st6 :: encodeScriptNum st7 :: base,
            altStack := alt, controlStack := .loop 558 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_113, ip := 584, codeSep := cs,
            stack := yb.extract 720 720 :: col.extract 720 720 ::
                     encodeScriptNum p1Fin ::
                     encodeScriptNum f0 :: encodeScriptNum f1 :: encodeScriptNum f2 :: encodeScriptNum f3 ::
                     encodeScriptNum f4 :: encodeScriptNum f5 :: encodeScriptNum f6 :: encodeScriptNum f7 :: base,
            altStack := alt, controlStack := ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro k
  induction k with
  | zero => intro hk1; omega
  | succ k ih =>
    intro _ hk11 p1Acc st0 st1 st2 st3 st4 st5 st6 st7 hp1B hs0B hs1B hs2B hs3B hs4B hs5B hs6B hs7B
    have hactL : executionIsActive (.loop 558 false :: ctrl) = true := by simp [executionIsActive, hact]
    let rIdx := 11 - (k + 1)
    have hrIdx : rIdx < 11 := by omega
    rcases air_phase1_mi_pair tx idx cfg fn hcfg htbl cs acc0 alpha
        hmy2 hmy1 hmy0 hc16 hc8 h8nx h4po ap h4s0 h4s4 yb ssl s2 s1 s0 al nf nxt col r rest alt
        (.loop 558 false :: ctrl) hactL halpha hybSz hcolSz hybC hcolC rIdx hrIdx
        p1Acc st0 st1 st2 st3 st4 st5 st6 st7 hp1B hs0B hs1B hs2B hs3B hs4B hs5B hs6B hs7B with
      ⟨p1', s0', s1', s2', s3', s4', s5', s6', s7',
       hp1'B, hs0'B, hs1'B, hs2'B, hs3'B, hs4'B, hs5'B, hs6'B, hs7'B,
       up1', us0', us1', us2', us3', us4', us5', us6', us7', hStep⟩
    cases k with
    | zero =>
      have hrEq : rIdx = 10 := by omega
      have hcond : (if Int.ofNat (528 - 48 * (rIdx + 1)) == 0 then (1 : Int) else 0) = 1 := by
        rw [hrEq]; decide
      have h720 : 192 + 48 * (rIdx + 1) = 720 := by omega
      rw [hcond, h720] at hStep
      have hExit : RunsTo 1
          { ops := v2FnOps_113, ip := 583, codeSep := cs,
            stack := encodeScriptNum 1 :: yb.extract 720 720 :: col.extract 720 720 ::
                     encodeScriptNum p1' ::
                     encodeScriptNum s0' :: encodeScriptNum s1' :: encodeScriptNum s2' :: encodeScriptNum s3' ::
                     encodeScriptNum s4' :: encodeScriptNum s5' :: encodeScriptNum s6' :: encodeScriptNum s7' ::
                     encodeScriptNum acc0.c2 :: encodeScriptNum acc0.c1 :: encodeScriptNum acc0.c0 ::
                     hmy2 :: hmy1 :: hmy0 :: hc16 :: hc8 :: h8nx :: h4po :: ap :: h4s0 :: h4s4 ::
                     yb :: ssl :: s2 :: s1 :: s0 ::
                     encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                     encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest,
            altStack := alt, controlStack := .loop 558 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_113, ip := 584, codeSep := cs,
            stack := yb.extract 720 720 :: col.extract 720 720 ::
                     encodeScriptNum p1' ::
                     encodeScriptNum s0' :: encodeScriptNum s1' :: encodeScriptNum s2' :: encodeScriptNum s3' ::
                     encodeScriptNum s4' :: encodeScriptNum s5' :: encodeScriptNum s6' :: encodeScriptNum s7' ::
                     encodeScriptNum acc0.c2 :: encodeScriptNum acc0.c1 :: encodeScriptNum acc0.c0 ::
                     hmy2 :: hmy1 :: hmy0 :: hc16 :: hc8 :: h8nx :: h4po :: ap :: h4s0 :: h4s4 ::
                     yb :: ssl :: s2 :: s1 :: s0 ::
                     encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                     encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest,
            altStack := alt, controlStack := ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        runsTo_until_exit _ 558 ctrl (encodeScriptNum 1) _ rfl hact (ip113 583 (by decide)) (op113_c18 25 (by decide)) rfl rfl air_toBool_1
      refine ⟨p1', s0', s1', s2', s3', s4', s5', s6', s7',
              hp1'B, hs0'B, hs1'B, hs2'B, hs3'B, hs4'B, hs5'B, hs6'B, hs7'B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
              rt_cast_cost (by omega) (runsTo_trans hStep hExit)⟩
      · exact up1'
      · exact us0'
      · exact us1'
      · exact us2'
      · exact us3'
      · exact us4'
      · exact us5'
      · exact us6'
      · exact us7'
    | succ k' =>
      have hpos : 528 - 48 * (rIdx + 1) ≠ 0 := by omega
      have hcond : (if Int.ofNat (528 - 48 * (rIdx + 1)) == 0 then (1 : Int) else 0) = 0 := by
        cases hrem : (528 - 48 * (rIdx + 1)) with
        | zero => omega
        | succ m => rfl
      have hrNext : rIdx + 1 = 11 - (k' + 1) := by omega
      rw [hcond, hrNext] at hStep
      have hCont : RunsTo 1
          { ops := v2FnOps_113, ip := 583, codeSep := cs,
            stack := encodeScriptNum 0 :: yb.extract (192 + 48 * (11 - (k' + 1))) 720 ::
                     col.extract (192 + 48 * (11 - (k' + 1))) 720 :: encodeScriptNum p1' ::
                     encodeScriptNum s0' :: encodeScriptNum s1' :: encodeScriptNum s2' :: encodeScriptNum s3' ::
                     encodeScriptNum s4' :: encodeScriptNum s5' :: encodeScriptNum s6' :: encodeScriptNum s7' ::
                     encodeScriptNum acc0.c2 :: encodeScriptNum acc0.c1 :: encodeScriptNum acc0.c0 ::
                     hmy2 :: hmy1 :: hmy0 :: hc16 :: hc8 :: h8nx :: h4po :: ap :: h4s0 :: h4s4 ::
                     yb :: ssl :: s2 :: s1 :: s0 ::
                     encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                     encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest,
            altStack := alt, controlStack := .loop 558 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_113, ip := 559, codeSep := cs,
            stack := yb.extract (192 + 48 * (11 - (k' + 1))) 720 ::
                     col.extract (192 + 48 * (11 - (k' + 1))) 720 :: encodeScriptNum p1' ::
                     encodeScriptNum s0' :: encodeScriptNum s1' :: encodeScriptNum s2' :: encodeScriptNum s3' ::
                     encodeScriptNum s4' :: encodeScriptNum s5' :: encodeScriptNum s6' :: encodeScriptNum s7' ::
                     encodeScriptNum acc0.c2 :: encodeScriptNum acc0.c1 :: encodeScriptNum acc0.c0 ::
                     hmy2 :: hmy1 :: hmy0 :: hc16 :: hc8 :: h8nx :: h4po :: ap :: h4s0 :: h4s4 ::
                     yb :: ssl :: s2 :: s1 :: s0 ::
                     encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                     encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest,
            altStack := alt, controlStack := .loop 558 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        runsTo_until_continue _ 558 ctrl (encodeScriptNum 0) _ rfl hact (ip113 583 (by decide)) (op113_c18 25 (by decide)) rfl rfl air_toBool_0
      rcases ih (by omega) (by omega) p1' s0' s1' s2' s3' s4' s5' s6' s7'
          hp1'B hs0'B hs1'B hs2'B hs3'B hs4'B hs5'B hs6'B hs7'B with
        ⟨p1F, f0, f1, f2, f3, f4, f5, f6, f7,
         hp1FB, hf0B, hf1B, hf2B, hf3B, hf4B, hf5B, hf6B, hf7B,
         up1F, uf0, uf1, uf2, uf3, uf4, uf5, uf6, uf7, hRec⟩
      let getC := fun i => decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))
      let getY := fun i => decodeEF3_24 (yb.extract (24 * i) (24 * (i + 1)))
      let stIn : Array EF3 := #[unpack17EF3 st0, unpack17EF3 st1, unpack17EF3 st2, unpack17EF3 st3,
                                unpack17EF3 st4, unpack17EF3 st5, unpack17EF3 st6, unpack17EF3 st7]
      have hMidArr : #[unpack17EF3 s0', unpack17EF3 s1', unpack17EF3 s2', unpack17EF3 s3',
                       unpack17EF3 s4', unpack17EF3 s5', unpack17EF3 s6', unpack17EF3 s7'] =
          (airMiStep getC getY alpha (airMiStep getC getY alpha (stIn, unpack17EF3 p1Acc) (2 * rIdx)) (2 * rIdx + 1)).1 := by
        rw [us0', us1', us2', us3', us4', us5', us6', us7']
        dsimp only [airMiStep]; unfold miSpec; rfl
      have hFoldEq : (List.range (2 * (k' + 1))).foldl
            (fun p j => airMiStep getC getY alpha p (2 * (11 - (k' + 1)) + j))
            (#[unpack17EF3 s0', unpack17EF3 s1', unpack17EF3 s2', unpack17EF3 s3',
               unpack17EF3 s4', unpack17EF3 s5', unpack17EF3 s6', unpack17EF3 s7'], unpack17EF3 p1') =
          (List.range (2 * (k' + 1 + 1))).foldl
            (fun p j => airMiStep getC getY alpha p (2 * rIdx + j))
            (stIn, unpack17EF3 p1Acc) := by
        rw [air_mi_foldl_pair getC getY alpha (stIn, unpack17EF3 p1Acc) (2 * rIdx) (k' + 1)]
        have hpair : (#[unpack17EF3 s0', unpack17EF3 s1', unpack17EF3 s2', unpack17EF3 s3',
                        unpack17EF3 s4', unpack17EF3 s5', unpack17EF3 s6', unpack17EF3 s7'], unpack17EF3 p1') =
            airMiStep getC getY alpha (airMiStep getC getY alpha (stIn, unpack17EF3 p1Acc) (2 * rIdx)) (2 * rIdx + 1) :=
          Prod.ext hMidArr up1'
        rw [hpair]
        exact list_foldl_congr _ _ _ _ (fun j _ p => by rw [show 2 * (11 - (k' + 1)) + j = 2 * rIdx + 2 + j by omega])
      refine ⟨p1F, f0, f1, f2, f3, f4, f5, f6, f7,
              hp1FB, hf0B, hf1B, hf2B, hf3B, hf4B, hf5B, hf6B, hf7B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
              rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hStep hCont) hRec)⟩
      · rw [← hFoldEq]; exact up1F
      · rw [← hFoldEq]; exact uf0
      · rw [← hFoldEq]; exact uf1
      · rw [← hFoldEq]; exact uf2
      · rw [← hFoldEq]; exact uf3
      · rw [← hFoldEq]; exact uf4
      · rw [← hFoldEq]; exact uf5
      · rw [← hFoldEq]; exact uf6
      · rw [← hFoldEq]; exact uf7

/-- **Phase 1 Loop 4 + `2DROP` (`ops 559..585`, cost 7866):** runs all 22 internal Poseidon2
    rounds in 11 unrolled pairs and drops the exhausted `yb`/`col` slices. -/
private theorem air_phase1_mi_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat)
    (acc0 alpha : EF3)
    (hmy2 hmy1 hmy0 hc16 hc8 h8nx h4po ap h4s0 h4s4 yb ssl s2 s1 s0 al nf nxt col r : ByteArray)
    (rest alt : List ByteArray) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (halpha : alpha.canonical) (hybSz : yb.size = 768) (hcolSz : col.size = 768)
    (hybC : ∀ i < 30, (decodeEF3_24 (yb.extract (24 * i) (24 * (i + 1)))).canonical)
    (hcolC : ∀ i < 30, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical) :
    let frame := hmy2 :: hmy1 :: hmy0 :: hc16 :: hc8 :: h8nx :: h4po :: ap :: h4s0 :: h4s4 ::
                 yb :: ssl :: s2 :: s1 :: s0 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest
    let base := encodeScriptNum acc0.c2 :: encodeScriptNum acc0.c1 :: encodeScriptNum acc0.c0 :: frame
    let getC := fun i => decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))
    let getY := fun i => decodeEF3_24 (yb.extract (24 * i) (24 * (i + 1)))
    let meY0 := meSpec (Array.ofFn (n := 8) fun i => getY i.val)
    let c := fun j => pack17 (meY0.getD j EF3.zero)
    let miRes := (List.range 22).foldl (fun p rIdx => airMiStep getC getY alpha p rIdx) (meY0, EF3.zero)
    ∃ (p1Fin f0 f1 f2 f3 f4 f5 f6 f7 : Int),
      PackedBound (3 * PNat * PNat + 13 * PNat) p1Fin ∧
      PackedBound PNat f0 ∧ PackedBound PNat f1 ∧ PackedBound PNat f2 ∧ PackedBound PNat f3 ∧
      PackedBound PNat f4 ∧ PackedBound PNat f5 ∧ PackedBound PNat f6 ∧ PackedBound PNat f7 ∧
      unpack17EF3 p1Fin = miRes.2 ∧
      unpack17EF3 f0 = miRes.1.getD 0 EF3.zero ∧ unpack17EF3 f1 = miRes.1.getD 1 EF3.zero ∧
      unpack17EF3 f2 = miRes.1.getD 2 EF3.zero ∧ unpack17EF3 f3 = miRes.1.getD 3 EF3.zero ∧
      unpack17EF3 f4 = miRes.1.getD 4 EF3.zero ∧ unpack17EF3 f5 = miRes.1.getD 5 EF3.zero ∧
      unpack17EF3 f6 = miRes.1.getD 6 EF3.zero ∧ unpack17EF3 f7 = miRes.1.getD 7 EF3.zero ∧
      RunsTo 7866
        { ops := v2FnOps_113, ip := 559, codeSep := cs,
          stack := yb.extract 192 720 :: col.extract 192 720 :: encodeScriptNum 0 ::
                   encodeScriptNum (c 0) :: encodeScriptNum (c 1) :: encodeScriptNum (c 2) :: encodeScriptNum (c 3) ::
                   encodeScriptNum (c 4) :: encodeScriptNum (c 5) :: encodeScriptNum (c 6) :: encodeScriptNum (c 7) :: base,
          altStack := alt, controlStack := .loop 558 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_113, ip := 585, codeSep := cs,
          stack := encodeScriptNum p1Fin ::
                   encodeScriptNum f0 :: encodeScriptNum f1 :: encodeScriptNum f2 :: encodeScriptNum f3 ::
                   encodeScriptNum f4 :: encodeScriptNum f5 :: encodeScriptNum f6 :: encodeScriptNum f7 :: base,
          altStack := alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let getY := fun i => decodeEF3_24 (yb.extract (24 * i) (24 * (i + 1)))
  let meY0 := meSpec (Array.ofFn (n := 8) fun i => getY i.val)
  have hmeC : ∀ j < 8, (meY0.getD j EF3.zero).canonical := by
    have hme := mePacked_props (getY 0) (getY 1) (getY 2) (getY 3) (getY 4) (getY 5) (getY 6) (getY 7)
      (hybC 0 (by decide)) (hybC 1 (by decide)) (hybC 2 (by decide)) (hybC 3 (by decide))
      (hybC 4 (by decide)) (hybC 5 (by decide)) (hybC 6 (by decide)) (hybC 7 (by decide))
    have hArr : Array.ofFn (n := 8) (fun i => getY i.val) =
        #[getY 0, getY 1, getY 2, getY 3, getY 4, getY 5, getY 6, getY 7] := rfl
    dsimp only [meY0]; rw [hArr]
    intro j hj
    match j, hj with
    | 0, _ => rw [← hme.2.2.2.2.2.2.2.2.1]; exact unpack17EF3_canonical _
    | 1, _ => rw [← hme.2.2.2.2.2.2.2.2.2.1]; exact unpack17EF3_canonical _
    | 2, _ => rw [← hme.2.2.2.2.2.2.2.2.2.2.1]; exact unpack17EF3_canonical _
    | 3, _ => rw [← hme.2.2.2.2.2.2.2.2.2.2.2.1]; exact unpack17EF3_canonical _
    | 4, _ => rw [← hme.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact unpack17EF3_canonical _
    | 5, _ => rw [← hme.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact unpack17EF3_canonical _
    | 6, _ => rw [← hme.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact unpack17EF3_canonical _
    | 7, _ => rw [← hme.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact unpack17EF3_canonical _
  have hcB : ∀ j < 8, PackedBound PNat (pack17 (meY0.getD j EF3.zero)) :=
    fun j hj => pack17_packedBound _ (hmeC j hj)
  rcases air_phase1_mi_loop_aux tx idx cfg fn hcfg htbl cs acc0 alpha
      hmy2 hmy1 hmy0 hc16 hc8 h8nx h4po ap h4s0 h4s4 yb ssl s2 s1 s0 al nf nxt col r rest alt ctrl hact
      halpha hybSz hcolSz (fun i hi => hybC (8 + i) (by omega)) (fun i hi => hcolC (8 + i) (by omega))
      11 (by decide) (by decide) 0
      (pack17 (meY0.getD 0 EF3.zero)) (pack17 (meY0.getD 1 EF3.zero))
      (pack17 (meY0.getD 2 EF3.zero)) (pack17 (meY0.getD 3 EF3.zero))
      (pack17 (meY0.getD 4 EF3.zero)) (pack17 (meY0.getD 5 EF3.zero))
      (pack17 (meY0.getD 6 EF3.zero)) (pack17 (meY0.getD 7 EF3.zero))
      air_packedBound_zero.1
      (hcB 0 (by decide)) (hcB 1 (by decide)) (hcB 2 (by decide)) (hcB 3 (by decide))
      (hcB 4 (by decide)) (hcB 5 (by decide)) (hcB 6 (by decide)) (hcB 7 (by decide)) with
    ⟨p1F, f0, f1, f2, f3, f4, f5, f6, f7,
     hp1FB, hf0B, hf1B, hf2B, hf3B, hf4B, hf5B, hf6B, hf7B,
     up1F, uf0, uf1, uf2, uf3, uf4, uf5, uf6, uf7, hRun⟩
  have hDrop : RunsTo 1
      { ops := v2FnOps_113, ip := 584, codeSep := cs,
        stack := yb.extract 720 720 :: col.extract 720 720 ::
                 encodeScriptNum p1F ::
                 encodeScriptNum f0 :: encodeScriptNum f1 :: encodeScriptNum f2 :: encodeScriptNum f3 ::
                 encodeScriptNum f4 :: encodeScriptNum f5 :: encodeScriptNum f6 :: encodeScriptNum f7 ::
                 encodeScriptNum acc0.c2 :: encodeScriptNum acc0.c1 :: encodeScriptNum acc0.c0 ::
                 hmy2 :: hmy1 :: hmy0 :: hc16 :: hc8 :: h8nx :: h4po :: ap :: h4s0 :: h4s4 ::
                 yb :: ssl :: s2 :: s1 :: s0 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 585, codeSep := cs,
        stack := encodeScriptNum p1F ::
                 encodeScriptNum f0 :: encodeScriptNum f1 :: encodeScriptNum f2 :: encodeScriptNum f3 ::
                 encodeScriptNum f4 :: encodeScriptNum f5 :: encodeScriptNum f6 :: encodeScriptNum f7 ::
                 encodeScriptNum acc0.c2 :: encodeScriptNum acc0.c1 :: encodeScriptNum acc0.c0 ::
                 hmy2 :: hmy1 :: hmy0 :: hc16 :: hc8 :: h8nx :: h4po :: ap :: h4s0 :: h4s4 ::
                 yb :: ssl :: s2 :: s1 :: s0 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
    rt_2drop hact (ip113 584 (by decide)) (op113_c18 26 (by decide)) (runsTo_refl _)
  have hInitArr : #[unpack17EF3 (pack17 (meY0.getD 0 EF3.zero)), unpack17EF3 (pack17 (meY0.getD 1 EF3.zero)),
                    unpack17EF3 (pack17 (meY0.getD 2 EF3.zero)), unpack17EF3 (pack17 (meY0.getD 3 EF3.zero)),
                    unpack17EF3 (pack17 (meY0.getD 4 EF3.zero)), unpack17EF3 (pack17 (meY0.getD 5 EF3.zero)),
                    unpack17EF3 (pack17 (meY0.getD 6 EF3.zero)), unpack17EF3 (pack17 (meY0.getD 7 EF3.zero))] = meY0 := by
    rw [unpack17EF3_pack17 _ (hmeC 0 (by decide)), unpack17EF3_pack17 _ (hmeC 1 (by decide)),
        unpack17EF3_pack17 _ (hmeC 2 (by decide)), unpack17EF3_pack17 _ (hmeC 3 (by decide)),
        unpack17EF3_pack17 _ (hmeC 4 (by decide)), unpack17EF3_pack17 _ (hmeC 5 (by decide)),
        unpack17EF3_pack17 _ (hmeC 6 (by decide)), unpack17EF3_pack17 _ (hmeC 7 (by decide))]
    dsimp only [meY0]; unfold meSpec; rfl
  have h22 : 2 * 11 = 22 := rfl
  have h00 : 11 - 11 = 0 := rfl
  rw [h22, h00, hInitArr, air_packedBound_zero.2] at up1F uf0 uf1 uf2 uf3 uf4 uf5 uf6 uf7
  have hfold0 : (List.range 22).foldl
      (fun p j => airMiStep (fun i => decodeEF3_24 (col.extract (24 * i) (24 * (i + 1))))
                            (fun i => decodeEF3_24 (yb.extract (24 * i) (24 * (i + 1)))) alpha p (2 * 0 + j))
      (meY0, EF3.zero) =
    (List.range 22).foldl
      (fun p rIdx => airMiStep (fun i => decodeEF3_24 (col.extract (24 * i) (24 * (i + 1))))
                               (fun i => decodeEF3_24 (yb.extract (24 * i) (24 * (i + 1)))) alpha p rIdx)
      (meY0, EF3.zero) :=
    list_foldl_congr _ _ _ _ (fun j _ p => by rw [Nat.mul_zero, Nat.zero_add])
  rw [hfold0] at up1F uf0 uf1 uf2 uf3 uf4 uf5 uf6 uf7
  rw [show 192 + 48 * (11 - 11) = 192 by decide] at hRun
  exact ⟨p1F, f0, f1, f2, f3, f4, f5, f6, f7,
         hp1FB, hf0B, hf1B, hf2B, hf3B, hf4B, hf5B, hf6B, hf7B,
         up1F, uf0, uf1, uf2, uf3, uf4, uf5, uf6, uf7,
         rt_cast_cost (by decide) (runsTo_trans hRun hDrop)⟩

/-- **Phase 1 Tail (`ops 585..657`, cost 1032):** unpacks `p1Mid`, computes `hStFin = H8(stFin)`,
    combines `p1_1 = (h8nx - hStFin) + p1Mid * a8`, adds `H2(col[30..32])`, scales by `sel1`,
    and folds into `acc1 = acc0 * a32 + p1_2 * sel1`. -/
private theorem air_phase1_tail (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat)
    (acc0 h8nx a2 a3 a4 a8 a28 a32 alpha : EF3)
    (hmy2 hmy1 hmy0 hc16 hc8 h4po h4s0 h4s4 yb ssl s2 s0 nf nxt col r : ByteArray)
    (s1 p1Fin f0 f1 f2 f3 f4 f5 f6 f7 : Int)
    (rest alt : List ByteArray) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (hacc0C : acc0.canonical) (hh8nxC : h8nx.canonical)
    (ha2C : a2.canonical) (ha3C : a3.canonical) (ha4C : a4.canonical)
    (ha8C : a8.canonical) (ha28C : a28.canonical) (ha32C : a32.canonical) (halpha : alpha.canonical)
    (hs1B : PackedBound PNat s1)
    (hp1B : PackedBound (3 * PNat * PNat + 13 * PNat) p1Fin)
    (hf0B : PackedBound PNat f0) (hf1B : PackedBound PNat f1) (hf2B : PackedBound PNat f2) (hf3B : PackedBound PNat f3)
    (hf4B : PackedBound PNat f4) (hf5B : PackedBound PNat f5) (hf6B : PackedBound PNat f6) (hf7B : PackedBound PNat f7)
    (hcolSz : col.size = 768)
    (hcol30C : (decodeEF3_24 (col.extract 720 744)).canonical)
    (hcol31C : (decodeEF3_24 (col.extract 744 768)).canonical) :
    let ap := encodeEF3_24 a2 ++ (encodeEF3_24 a3 ++ (encodeEF3_24 a4 ++ (encodeEF3_24 a8 ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32))))
    let frame := hmy2 :: hmy1 :: hmy0 :: hc16 :: hc8 :: encodeEF3_24 h8nx :: h4po ::
                 ap :: h4s0 :: h4s4 :: yb :: ssl :: s2 :: encodeScriptNum s1 :: s0 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: encodeEF3_24 alpha :: nf :: nxt :: col :: r :: rest
    let hStFin := EF3.horner alpha [unpack17EF3 f0, unpack17EF3 f1, unpack17EF3 f2, unpack17EF3 f3,
                                    unpack17EF3 f4, unpack17EF3 f5, unpack17EF3 f6, unpack17EF3 f7]
    let p1_1 := EF3.add (EF3.sub h8nx hStFin) (EF3.mul (unpack17EF3 p1Fin) a8)
    let h2Un := EF3.horner alpha [decodeEF3_24 (col.extract 720 744), decodeEF3_24 (col.extract 744 768)]
    let p1_2 := EF3.add (EF3.mul p1_1 a2) h2Un
    let acc1 := EF3.add (EF3.mul acc0 a32) (EF3.mul p1_2 (unpack17EF3 s1))
    RunsTo 1032
      { ops := v2FnOps_113, ip := 585, codeSep := cs,
        stack := encodeScriptNum p1Fin ::
                 encodeScriptNum f0 :: encodeScriptNum f1 :: encodeScriptNum f2 :: encodeScriptNum f3 ::
                 encodeScriptNum f4 :: encodeScriptNum f5 :: encodeScriptNum f6 :: encodeScriptNum f7 ::
                 encodeScriptNum acc0.c2 :: encodeScriptNum acc0.c1 :: encodeScriptNum acc0.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 657, codeSep := cs,
        stack := encodeScriptNum acc1.c2 :: encodeScriptNum acc1.c1 :: encodeScriptNum acc1.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk4 := v2FnLookup_of_hasTable htbl v2FnLookup_4
  have hlk25 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x19]) = some v2FnBody_25 from rfl)
  have hlk13 := v2FnLookup_of_hasTable htbl v2FnLookup_13
  have hlk3 := v2FnLookup_of_hasTable htbl v2FnLookup_3
  have hlk43 := v2FnLookup_of_hasTable htbl v2FnLookup_43
  have hlk8 := v2FnLookup_of_hasTable htbl v2FnLookup_8
  have hlk1 := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hlk15 := v2FnLookup_of_hasTable htbl v2FnLookup_15
  have hlk42 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x2a]) = some v2FnBody_42 from rfl)
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hlk11 := v2FnLookup_of_hasTable htbl v2FnLookup_11
  have ⟨hapSz, hap2, _, _, hap8, _, hap32⟩ := air_ap_extracts a2 a3 a4 a8 a28 a32 ha2C ha3C ha4C ha8C ha28C ha32C
  let ap := encodeEF3_24 a2 ++ (encodeEF3_24 a3 ++ (encodeEF3_24 a4 ++ (encodeEF3_24 a8 ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32))))
  have hapSz' : ap.size = 144 := hapSz
  let frame := hmy2 :: hmy1 :: hmy0 :: hc16 :: hc8 :: encodeEF3_24 h8nx :: h4po ::
               ap :: h4s0 :: h4s4 :: yb :: ssl :: s2 :: encodeScriptNum s1 :: s0 ::
               encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
               encodeScriptNum (colsk alpha).1 :: encodeEF3_24 alpha :: nf :: nxt :: col :: r :: rest
  let base := encodeScriptNum acc0.c2 :: encodeScriptNum acc0.c1 :: encodeScriptNum acc0.c0 :: frame
  let hStFin := EF3.horner alpha [unpack17EF3 f0, unpack17EF3 f1, unpack17EF3 f2, unpack17EF3 f3,
                                  unpack17EF3 f4, unpack17EF3 f5, unpack17EF3 f6, unpack17EF3 f7]
  let p1_1 := EF3.add (EF3.sub h8nx hStFin) (EF3.mul (unpack17EF3 p1Fin) a8)
  let h2Un := EF3.horner alpha [decodeEF3_24 (col.extract 720 744), decodeEF3_24 (col.extract 744 768)]
  let p1_2 := EF3.add (EF3.mul p1_1 a2) h2Un
  let acc1 := EF3.add (EF3.mul acc0 a32) (EF3.mul p1_2 (unpack17EF3 s1))
  have hsz24 : ∀ x : EF3, 24 ≤ (encodeEF3_24 x).size := fun x => by rw [encodeEF3_24_size]; decide
  -- Sub-block A (585..617, cost 663)
  have hAccLim : 3 * PNat * PNat + 13 * PNat ≤ 128 * 256 ^ 16 := by decide
  rcases hp1B with ⟨px0, px1, px2, hpx0, hpx1, hpx2, hp1Eq⟩
  have hp1Unp : (⟨Int.ofNat px0 % P, Int.ofNat px1 % P, Int.ofNat px2 % P⟩ : EF3) = unpack17EF3 p1Fin := by
    rw [hp1Eq, unpack17EF3_of_slots px0 px1 px2 (by omega) (by omega) (by omega)]
  have hp1U0 : Int.ofNat px0 % P = (unpack17EF3 p1Fin).c0 := congrArg EF3.c0 hp1Unp
  have hp1U1 : Int.ofNat px1 % P = (unpack17EF3 p1Fin).c1 := congrArg EF3.c1 hp1Unp
  have hp1U2 : Int.ofNat px2 % P = (unpack17EF3 p1Fin).c2 := congrArg EF3.c2 hp1Unp
  have hfCs : ∀ c ∈ [f1, f2, f3, f4, f5, f6, f7], PackedBound PNat c := by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have ⟨hfV, hfU⟩ := hornerPack17_eq_ef3Horner alpha halpha PNat PNat (by decide) (by decide) f0 [f1, f2, f3, f4, f5, f6, f7] hf0B hfCs
  have hhStEq : unpack17EF3 (hornerPack17 alpha f0 [f1, f2, f3, f4, f5, f6, f7]) = hStFin := by
    rw [hfU]; rfl
  have hA : RunsTo 663
      { ops := v2FnOps_113, ip := 585, codeSep := cs,
        stack := encodeScriptNum p1Fin ::
                 encodeScriptNum f0 :: encodeScriptNum f1 :: encodeScriptNum f2 :: encodeScriptNum f3 ::
                 encodeScriptNum f4 :: encodeScriptNum f5 :: encodeScriptNum f6 :: encodeScriptNum f7 :: base,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 617, codeSep := cs,
        stack := encodeScriptNum (EF3.mul p1_1 a2).c2 :: encodeScriptNum (EF3.mul p1_1 a2).c1 ::
                 encodeScriptNum (EF3.mul p1_1 a2).c0 :: base,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_smallInt 4 hact (ip113 585 (by decide)) (op113_c19 0 (by decide))
      apply rt_invoke cert_v2_fn4_UNPK_SK hact (ip113 586 (by decide)) (op113_c19 1 (by decide)) hlk4 decode_v2FnBody_4
        ⟨hcfg, rfl, rfl, rfl, px0, px1, px2, _, by omega, by omega, by omega, by rw [hp1Eq], rfl⟩
      rw [hp1U0, hp1U1, hp1U2]
      apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (ip113 587 (by decide)) (op113_c19 2 (by decide)) (by decide) (by decide)
      rw [← air_enc_21]
      apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (ip113 588 (by decide)) (op113_c19 3 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn25_PICK_OFF72_MULE hact (ip113 589 (by decide)) (op113_c19 4 (by decide)) hlk25 decode_v2FnBody_25
        ⟨hcfg, htbl, rfl, rfl, rfl, 21, ap, unpack17EF3 p1Fin, _, fitsNum_small 21 (by decide),
         unpack17EF3_canonical _, rfl, by omega, by rw [hap8]; exact ha8C, rfl, rfl⟩
      rw [hap8]
      apply rt_toAlt hact (ip113 590 (by decide)) (op113_c19 5 (by decide))
      apply rt_toAlt hact (ip113 591 (by decide)) (op113_c19 6 (by decide))
      apply rt_toAlt hact (ip113 592 (by decide)) (op113_c19 7 (by decide))
      apply rt_smallInt 8 hact (ip113 593 (by decide)) (op113_c19 8 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x1d]) hcfg hact (ip113 594 (by decide)) (op113_c19 9 (by decide)) (by decide) (by decide)
      rw [← air_enc_29]
      apply rt_pick hcfg hact (ip113 595 (by decide)) (op113_c19 10 (by decide)) (fitsNum_small 29 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x1d]) hcfg hact (ip113 596 (by decide)) (op113_c19 11 (by decide)) (by decide) (by decide)
      rw [← air_enc_29]
      apply rt_pick hcfg hact (ip113 597 (by decide)) (op113_c19 12 (by decide)) (fitsNum_small 29 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x1d]) hcfg hact (ip113 598 (by decide)) (op113_c19 13 (by decide)) (by decide) (by decide)
      rw [← air_enc_29]
      apply rt_pick hcfg hact (ip113 599 (by decide)) (op113_c19 14 (by decide)) (fitsNum_small 29 (by decide)) rfl
      apply rt_smallInt 13 hact (ip113 600 (by decide)) (op113_c19 15 (by decide))
      apply rt_invoke cert_v2_fn13_ACCUM_COL17_LOOP hact (ip113 601 (by decide)) (op113_c19 16 (by decide)) hlk13 decode_v2FnBody_13
        ⟨hcfg, htbl, rfl, rfl, alpha, f0, [f1, f2, f3, f4, f5, f6, f7], base,
         halpha, by simp, by simp, hfV, rfl, rfl, rfl⟩
      rw [hhStEq]
      apply rt_smallInt 11 hact (ip113 602 (by decide)) (op113_c19 17 (by decide))
      apply rt_smallInt 3 hact (ip113 603 (by decide)) (op113_c19 18 (by decide))
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (ip113 604 (by decide)) (op113_c19 19 (by decide)) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 11, encodeEF3_24 h8nx, _, fitsNum_small 11 (by decide), rfl, hsz24 _, rfl, rfl⟩
      rw [air_decode_encodeEF3_24_extract0 h8nx hh8nxC]
      apply rt_push (.direct 1) (ByteArray.mk #[0x2b]) hcfg hact (ip113 605 (by decide)) (op113_c19 20 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn43_ROLL5_3 hact (ip113 606 (by decide)) (op113_c19 21 (by decide)) hlk43 decode_v2FnBody_43
        ⟨hcfg, rfl, rfl, rfl, _, _, _, _, _, _, base, rfl, rfl⟩
      apply rt_smallInt 8 hact (ip113 607 (by decide)) (op113_c19 22 (by decide))
      apply rt_invoke cert_v2_fn8_SUBE hact (ip113 608 (by decide)) (op113_c19 23 (by decide)) hlk8 decode_v2FnBody_8
        ⟨hcfg, rfl, rfl, rfl, h8nx, hStFin, base, hh8nxC, by rw [← hhStEq]; exact unpack17EF3_canonical _, rfl, rfl⟩
      apply rt_fromAlt hact (ip113 609 (by decide)) (op113_c19 24 (by decide))
      apply rt_fromAlt hact (ip113 610 (by decide)) (op113_c19 25 (by decide))
      apply rt_fromAlt hact (ip113 611 (by decide)) (op113_c19 26 (by decide))
      apply rt_smallInt 1 hact (ip113 612 (by decide)) (op113_c19 27 (by decide))
      apply rt_invoke cert_v2_fn1_ADDE hact (ip113 613 (by decide)) (op113_c19 28 (by decide)) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, EF3.sub h8nx hStFin, EF3.mul (unpack17EF3 p1Fin) a8, base,
         EF3.sub_canonical _ _, EF3.mul_canonical _ _, rfl, rfl⟩
      apply rt_smallInt 13 hact (ip113 614 (by decide)) (op113_c19 29 (by decide))
      apply rt_smallInt 15 hact (ip113 615 (by decide)) (op113_c19 30 (by decide))
      apply rt_invoke cert_v2_fn15_PICK0_MULE hact (ip113 616 (by decide)) (op113_c19 31 (by decide)) hlk15 decode_v2FnBody_15
        ⟨hcfg, htbl, rfl, rfl, rfl, 13, ap, p1_1, base, fitsNum_small 13 (by decide),
         EF3.add_canonical _ _, rfl, by omega, by rw [hap2]; exact ha2C, rfl, rfl⟩
      rw [hap2]
      exact runsTo_refl _
    · simp
  -- Sub-block B (617..657, cost 369)
  let ch2 := [col.extract 720 744, col.extract 744 768]
  have hch2Sz : ∀ b ∈ ch2, b.size = 24 := by
    intro b hb; simp only [ch2, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact air_ba_extract_size col _ _ (by decide) (by omega)
  have hcol48 : (col.extract 720 col.size).extract 0 48 = concatBytes ch2 := by
    rw [air_ba_extract_extract col 720 col.size 0 48 (by omega) (Nat.le_refl _) (by decide) (by omega)]
    have h := air_concatBytes_chunks24 col 720 2 (by omega)
    rw [show List.range 2 = [0, 1] from rfl] at h
    simpa [ch2] using h
  have ⟨h2V, h2U⟩ := air_horner_pack17_canon alpha halpha
    (decodeEF3_24 (col.extract 720 744)) [decodeEF3_24 (col.extract 744 768)] hcol30C
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact hcol31C)
  have hh2Eq : unpack17EF3 (hornerPack17 alpha (pack17 (decodeEF3_24 (col.extract 720 744)))
      ([decodeEF3_24 (col.extract 744 768)].map pack17)) = h2Un := by
    rw [h2U]
  rcases hs1B with ⟨sx0, sx1, sx2, hsx0, hsx1, hsx2, hs1Eq⟩
  have hPLim : PNat ≤ 128 * 256 ^ 16 := by decide
  have hs1Unp : (⟨Int.ofNat sx0 % P, Int.ofNat sx1 % P, Int.ofNat sx2 % P⟩ : EF3) = unpack17EF3 s1 := by
    rw [hs1Eq, unpack17EF3_of_slots sx0 sx1 sx2 (by omega) (by omega) (by omega)]
  have hs1U0 : Int.ofNat sx0 % P = (unpack17EF3 s1).c0 := congrArg EF3.c0 hs1Unp
  have hs1U1 : Int.ofNat sx1 % P = (unpack17EF3 s1).c1 := congrArg EF3.c1 hs1Unp
  have hs1U2 : Int.ofNat sx2 % P = (unpack17EF3 s1).c2 := congrArg EF3.c2 hs1Unp
  have hB : RunsTo 369
      { ops := v2FnOps_113, ip := 617, codeSep := cs,
        stack := encodeScriptNum (EF3.mul p1_1 a2).c2 :: encodeScriptNum (EF3.mul p1_1 a2).c1 ::
                 encodeScriptNum (EF3.mul p1_1 a2).c0 :: base,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 657, codeSep := cs,
        stack := encodeScriptNum acc1.c2 :: encodeScriptNum acc1.c1 :: encodeScriptNum acc1.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_push (.direct 1) (ByteArray.mk #[0x1b]) hcfg hact (ip113 617 (by decide)) (op113_c19 32 (by decide)) (by decide) (by decide)
      rw [← air_enc_27]
      apply rt_pick hcfg hact (ip113 618 (by decide)) (op113_c19 33 (by decide)) (fitsNum_small 27 (by decide)) rfl
      apply rt_push (.direct 2) (ByteArray.mk #[0xd0, 0x02]) hcfg hact (ip113 619 (by decide)) (op113_c19 34 (by decide)) (by decide) (by decide)
      rw [← air_enc_720]
      apply rt_split hcfg hact (ip113 620 (by decide)) (op113_c19 35 (by decide)) (fitsNum_small 720 (by decide)) (by omega)
      apply rt_nip hact (ip113 621 (by decide)) (op113_c19 36 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (ip113 622 (by decide)) (op113_c19 37 (by decide)) (by decide) (by decide)
      rw [← air_enc_48]
      apply rt_split hcfg hact (ip113 623 (by decide)) (op113_c19 38 (by decide)) (fitsNum_small 48 (by decide))
        (by rw [air_ba_extract_size col 720 col.size (by omega) (Nat.le_refl _)]; omega)
      apply rt_drop hact (ip113 624 (by decide)) (op113_c19 39 (by decide))
      rw [hcol48]
      apply rt_push (.direct 1) (ByteArray.mk #[0x2a]) hcfg hact (ip113 625 (by decide)) (op113_c20 0 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn42_PK24_TAIL_LOOP hact (ip113 626 (by decide)) (op113_c20 1 (by decide)) hlk42 decode_v2FnBody_42
        ⟨hcfg, htbl, rfl, rfl, ch2, _, by simp [ch2], hch2Sz, by simp [ch2], rfl, rfl, rfl⟩
      simp only [ch2, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      apply rt_smallInt 2 hact (ip113 627 (by decide)) (op113_c20 2 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x1a]) hcfg hact (ip113 628 (by decide)) (op113_c20 3 (by decide)) (by decide) (by decide)
      rw [← air_enc_26]
      apply rt_pick hcfg hact (ip113 629 (by decide)) (op113_c20 4 (by decide)) (fitsNum_small 26 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x1a]) hcfg hact (ip113 630 (by decide)) (op113_c20 5 (by decide)) (by decide) (by decide)
      rw [← air_enc_26]
      apply rt_pick hcfg hact (ip113 631 (by decide)) (op113_c20 6 (by decide)) (fitsNum_small 26 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x1a]) hcfg hact (ip113 632 (by decide)) (op113_c20 7 (by decide)) (by decide) (by decide)
      rw [← air_enc_26]
      apply rt_pick hcfg hact (ip113 633 (by decide)) (op113_c20 8 (by decide)) (fitsNum_small 26 (by decide)) rfl
      apply rt_smallInt 13 hact (ip113 634 (by decide)) (op113_c20 9 (by decide))
      apply rt_invoke cert_v2_fn13_ACCUM_COL17_LOOP hact (ip113 635 (by decide)) (op113_c20 10 (by decide)) hlk13 decode_v2FnBody_13
        ⟨hcfg, htbl, rfl, rfl, alpha, pack17 (decodeEF3_24 (col.extract 720 744)),
         [decodeEF3_24 (col.extract 744 768)].map pack17, _, halpha, by simp, by simp, h2V, rfl, rfl, rfl⟩
      rw [hh2Eq]
      apply rt_smallInt 1 hact (ip113 636 (by decide)) (op113_c20 11 (by decide))
      apply rt_invoke cert_v2_fn1_ADDE hact (ip113 637 (by decide)) (op113_c20 12 (by decide)) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, EF3.mul p1_1 a2, h2Un, base,
         EF3.mul_canonical _ _, by rw [← hh2Eq]; exact unpack17EF3_canonical _, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (ip113 638 (by decide)) (op113_c20 13 (by decide)) (by decide) (by decide)
      rw [← air_enc_19]
      apply rt_pick hcfg hact (ip113 639 (by decide)) (op113_c20 14 (by decide)) (fitsNum_small 19 (by decide)) rfl
      apply rt_smallInt 4 hact (ip113 640 (by decide)) (op113_c20 15 (by decide))
      apply rt_invoke cert_v2_fn4_UNPK_SK hact (ip113 641 (by decide)) (op113_c20 16 (by decide)) hlk4 decode_v2FnBody_4
        ⟨hcfg, rfl, rfl, rfl, sx0, sx1, sx2, _, by omega, by omega, by omega, by rw [hs1Eq], rfl⟩
      rw [hs1U0, hs1U1, hs1U2]
      apply rt_push .op0 ByteArray.empty hcfg hact (ip113 642 (by decide)) (op113_c20 17 (by decide)) (by decide) (by decide)
      rw [← air_enc_0]
      apply rt_invoke cert_v2_fn0_MULE hact (ip113 643 (by decide)) (op113_c20 18 (by decide)) hlk0 decode_v2FnBody_0
        ⟨hcfg, htbl, rfl, rfl, rfl, p1_2, unpack17EF3 s1, base, EF3.add_canonical _ _, unpack17EF3_canonical _, rfl, rfl⟩
      apply rt_toAlt hact (ip113 644 (by decide)) (op113_c20 19 (by decide))
      apply rt_toAlt hact (ip113 645 (by decide)) (op113_c20 20 (by decide))
      apply rt_toAlt hact (ip113 646 (by decide)) (op113_c20 21 (by decide))
      apply rt_smallInt 10 hact (ip113 647 (by decide)) (op113_c20 22 (by decide))
      apply rt_pick hcfg hact (ip113 648 (by decide)) (op113_c20 23 (by decide)) (fitsNum_small 10 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x78]) hcfg hact (ip113 649 (by decide)) (op113_c20 24 (by decide)) (by decide) (by decide)
      rw [← air_enc_120]
      apply rt_smallInt 11 hact (ip113 650 (by decide)) (op113_c20 25 (by decide))
      apply rt_invoke cert_v2_fn11_GET_EF_MULE hact (ip113 651 (by decide)) (op113_c20 26 (by decide)) hlk11 decode_v2FnBody_11
        ⟨hcfg, htbl, rfl, rfl, rfl, ap, 120, acc0, frame, fitsNum_small 120 (by decide), by omega,
         hacc0C, by rw [hap32]; exact ha32C, rfl, rfl⟩
      rw [hap32]
      apply rt_fromAlt hact (ip113 652 (by decide)) (op113_c20 27 (by decide))
      apply rt_fromAlt hact (ip113 653 (by decide)) (op113_c20 28 (by decide))
      apply rt_fromAlt hact (ip113 654 (by decide)) (op113_c20 29 (by decide))
      apply rt_smallInt 1 hact (ip113 655 (by decide)) (op113_c20 30 (by decide))
      apply rt_invoke cert_v2_fn1_ADDE hact (ip113 656 (by decide)) (op113_c20 31 (by decide)) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, EF3.mul acc0 a32, EF3.mul p1_2 (unpack17EF3 s1), frame,
         EF3.mul_canonical _ _, EF3.mul_canonical _ _, rfl, rfl⟩
      exact runsTo_refl _
    · simp [ch2]
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

/-- **Phase 2 Part A (`ops 657..714`, cost 1576):** evaluates the first 24 Phase-2 constraints
    (`hc8 - hmy0`, `hc16 - hmy1`, `H8(col[24..32]) - hmy2`), shifts by `a4`, and computes `h4nx8 = H4(nxt[8..12])`. -/
private theorem air_phase2_a (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat)
    (acc1 hmy2 hmy1 hmy0 hc16 hc8 a2 a3 a4 a8 a28 a32 alpha : EF3)
    (h8nx h4po h4s0 h4s4 yb ssl s2 s1 s0 al nf nxt col r : ByteArray)
    (rest alt : List ByteArray) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (hmy2C : hmy2.canonical) (hmy1C : hmy1.canonical) (hmy0C : hmy0.canonical)
    (hc16C : hc16.canonical) (hc8C : hc8.canonical)
    (ha2C : a2.canonical) (ha3C : a3.canonical) (ha4C : a4.canonical)
    (ha8C : a8.canonical) (ha28C : a28.canonical) (ha32C : a32.canonical) (halpha : alpha.canonical)
    (hcolSz : col.size = 768) (hnxtSz : nxt.size = 288)
    (hcolC : ∀ i < 8, (decodeEF3_24 (col.extract (24 * (24 + i)) (24 * (24 + i + 1)))).canonical)
    (hnxtC : ∀ i < 4, (decodeEF3_24 (nxt.extract (24 * (8 + i)) (24 * (8 + i + 1)))).canonical) :
    let ap := encodeEF3_24 a2 ++ (encodeEF3_24 a3 ++ (encodeEF3_24 a4 ++ (encodeEF3_24 a8 ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32))))
    let frame := encodeEF3_24 hmy2 :: encodeEF3_24 hmy1 :: encodeEF3_24 hmy0 ::
                 encodeEF3_24 hc16 :: encodeEF3_24 hc8 :: h8nx :: h4po ::
                 ap :: h4s0 :: h4s4 :: yb :: ssl :: s2 :: s1 :: s0 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest
    let hc24 := EF3.horner alpha ((List.range 8).map fun j => decodeEF3_24 (col.extract (24 * (24 + j)) (24 * (24 + j + 1))))
    let p2_0 := EF3.sub hc8 hmy0
    let p2_1 := EF3.add (EF3.mul p2_0 a8) (EF3.sub hc16 hmy1)
    let p2_2 := EF3.add (EF3.mul p2_1 a8) (EF3.sub hc24 hmy2)
    let p2_2s := EF3.mul p2_2 a4
    let h4nx8 := EF3.horner alpha ((List.range 4).map fun j => decodeEF3_24 (nxt.extract (24 * (8 + j)) (24 * (8 + j + 1))))
    RunsTo 1576
      { ops := v2FnOps_113, ip := 657, codeSep := cs,
        stack := encodeScriptNum acc1.c2 :: encodeScriptNum acc1.c1 :: encodeScriptNum acc1.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 714, codeSep := cs,
        stack := encodeScriptNum h4nx8.c2 :: encodeScriptNum h4nx8.c1 :: encodeScriptNum h4nx8.c0 ::
                 encodeScriptNum p2_2s.c2 :: encodeScriptNum p2_2s.c1 :: encodeScriptNum p2_2s.c0 ::
                 encodeScriptNum acc1.c2 :: encodeScriptNum acc1.c1 :: encodeScriptNum acc1.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk3 := v2FnLookup_of_hasTable htbl v2FnLookup_3
  have hlk20 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x14]) = some v2FnBody_20 from rfl)
  have hlk25 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x19]) = some v2FnBody_25 from rfl)
  have hlk1 := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hlk48 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x30]) = some v2FnBody_48 from rfl)
  have hlk13 := v2FnLookup_of_hasTable htbl v2FnLookup_13
  have hlk11 := v2FnLookup_of_hasTable htbl v2FnLookup_11
  have hlk14 := v2FnLookup_of_hasTable htbl v2FnLookup_14
  have hlk42 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x2a]) = some v2FnBody_42 from rfl)
  have hlk59 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x3b]) = some v2FnBody_59 from rfl)
  have ⟨hapSz, _, _, hap4, hap8, _, _⟩ := air_ap_extracts a2 a3 a4 a8 a28 a32 ha2C ha3C ha4C ha8C ha28C ha32C
  let ap := encodeEF3_24 a2 ++ (encodeEF3_24 a3 ++ (encodeEF3_24 a4 ++ (encodeEF3_24 a8 ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32))))
  have hapSz' : ap.size = 144 := hapSz
  let frame := encodeEF3_24 hmy2 :: encodeEF3_24 hmy1 :: encodeEF3_24 hmy0 ::
               encodeEF3_24 hc16 :: encodeEF3_24 hc8 :: h8nx :: h4po ::
               ap :: h4s0 :: h4s4 :: yb :: ssl :: s2 :: s1 :: s0 ::
               encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
               encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest
  let base := encodeScriptNum acc1.c2 :: encodeScriptNum acc1.c1 :: encodeScriptNum acc1.c0 :: frame
  let hc24 := EF3.horner alpha ((List.range 8).map fun j => decodeEF3_24 (col.extract (24 * (24 + j)) (24 * (24 + j + 1))))
  let p2_0 := EF3.sub hc8 hmy0
  let p2_1 := EF3.add (EF3.mul p2_0 a8) (EF3.sub hc16 hmy1)
  let p2_1s := EF3.mul p2_1 a8
  let p2_2 := EF3.add p2_1s (EF3.sub hc24 hmy2)
  let p2_2s := EF3.mul p2_2 a4
  let h4nx8 := EF3.horner alpha ((List.range 4).map fun j => decodeEF3_24 (nxt.extract (24 * (8 + j)) (24 * (8 + j + 1))))
  have hsz24 : ∀ x : EF3, 24 ≤ (encodeEF3_24 x).size := fun x => by rw [encodeEF3_24_size]; decide
  -- hA (657..677, cost 402): p2_1s
  have hA : RunsTo 402
      { ops := v2FnOps_113, ip := 657, codeSep := cs, stack := base, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 677, codeSep := cs,
        stack := encodeScriptNum p2_1s.c2 :: encodeScriptNum p2_1s.c1 :: encodeScriptNum p2_1s.c0 :: base,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_smallInt 7 hact (ip113 657 (by decide)) (op113_c21 0 (by decide))
      apply rt_smallInt 3 hact (ip113 658 (by decide)) (op113_c21 1 (by decide))
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (ip113 659 (by decide)) (op113_c21 2 (by decide)) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 7, encodeEF3_24 hc8, base, fitsNum_small 7 (by decide), rfl, hsz24 _, rfl, rfl⟩
      rw [air_decode_encodeEF3_24_extract0 hc8 hc8C]
      apply rt_smallInt 8 hact (ip113 660 (by decide)) (op113_c21 3 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (ip113 661 (by decide)) (op113_c21 4 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn20_PICK0_SUBE hact (ip113 662 (by decide)) (op113_c21 5 (by decide)) hlk20 decode_v2FnBody_20
        ⟨hcfg, htbl, rfl, rfl, rfl, 8, encodeEF3_24 hmy0, hc8, base, fitsNum_small 8 (by decide), hc8C, rfl, hsz24 _,
         by rw [air_decode_encodeEF3_24_extract0 hmy0 hmy0C]; exact hmy0C, rfl, rfl⟩
      rw [air_decode_encodeEF3_24_extract0 hmy0 hmy0C]
      apply rt_smallInt 13 hact (ip113 663 (by decide)) (op113_c21 6 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (ip113 664 (by decide)) (op113_c21 7 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn25_PICK_OFF72_MULE hact (ip113 665 (by decide)) (op113_c21 8 (by decide)) hlk25 decode_v2FnBody_25
        ⟨hcfg, htbl, rfl, rfl, rfl, 13, ap, p2_0, base, fitsNum_small 13 (by decide), EF3.sub_canonical _ _, rfl, by omega,
         by rw [hap8]; exact ha8C, rfl, rfl⟩
      rw [hap8]
      apply rt_smallInt 9 hact (ip113 666 (by decide)) (op113_c21 9 (by decide))
      apply rt_smallInt 3 hact (ip113 667 (by decide)) (op113_c21 10 (by decide))
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (ip113 668 (by decide)) (op113_c21 11 (by decide)) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 9, encodeEF3_24 hc16, _, fitsNum_small 9 (by decide), rfl, hsz24 _, rfl, rfl⟩
      rw [air_decode_encodeEF3_24_extract0 hc16 hc16C]
      apply rt_smallInt 10 hact (ip113 669 (by decide)) (op113_c21 12 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (ip113 670 (by decide)) (op113_c21 13 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn20_PICK0_SUBE hact (ip113 671 (by decide)) (op113_c21 14 (by decide)) hlk20 decode_v2FnBody_20
        ⟨hcfg, htbl, rfl, rfl, rfl, 10, encodeEF3_24 hmy1, hc16, _, fitsNum_small 10 (by decide), hc16C, rfl, hsz24 _,
         by rw [air_decode_encodeEF3_24_extract0 hmy1 hmy1C]; exact hmy1C, rfl, rfl⟩
      rw [air_decode_encodeEF3_24_extract0 hmy1 hmy1C]
      apply rt_smallInt 1 hact (ip113 672 (by decide)) (op113_c21 15 (by decide))
      apply rt_invoke cert_v2_fn1_ADDE hact (ip113 673 (by decide)) (op113_c21 16 (by decide)) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, EF3.mul p2_0 a8, EF3.sub hc16 hmy1, base, EF3.mul_canonical _ _, EF3.sub_canonical _ _, rfl, rfl⟩
      apply rt_smallInt 13 hact (ip113 674 (by decide)) (op113_c21 17 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (ip113 675 (by decide)) (op113_c21 18 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn25_PICK_OFF72_MULE hact (ip113 676 (by decide)) (op113_c21 19 (by decide)) hlk25 decode_v2FnBody_25
        ⟨hcfg, htbl, rfl, rfl, rfl, 13, ap, p2_1, base, fitsNum_small 13 (by decide), EF3.add_canonical _ _, rfl, by omega,
         by rw [hap8]; exact ha8C, rfl, rfl⟩
      rw [hap8]
      exact runsTo_refl _
    · decide
  -- hB (677..714, cost 1174): hc24, p2_2s, h4nx8
  let cTail := col.extract 576 col.size
  have hcTailSz : cTail.size = 192 := by rw [air_ba_extract_size col 576 col.size (by omega) (Nat.le_refl _)]; omega
  let ch8 := (List.range 8).map (fun i => cTail.extract (24 * i) (24 * (i + 1)))
  have hch8Sz : ∀ b ∈ ch8, b.size = 24 := by
    intro b hb; rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
    have hi8 := List.mem_range.mp hi
    have h := air_ba_extract_size cTail (24 * i) (24 * (i + 1)) (by omega) (by omega); omega
  have hch8Eq : ∀ i < 8, cTail.extract (24 * i) (24 * (i + 1)) = col.extract (24 * (24 + i)) (24 * (24 + i + 1)) := by
    intro i hi
    have h := air_ba_extract_extract col 576 col.size (24 * i) (24 * (i + 1)) (by omega) (Nat.le_refl _) (by omega) (by omega)
    rw [show 576 + 24 * i = 24 * (24 + i) by omega, show 576 + 24 * (i + 1) = 24 * (24 + i + 1) by omega] at h; exact h
  have hsplit8 := air_split192_chunks8 cTail (by omega)
  let getC24 := fun i => decodeEF3_24 (col.extract (24 * (24 + i)) (24 * (24 + i + 1)))
  have ⟨hc24V, hc24U⟩ := air_horner_pack17_canon alpha halpha (getC24 0)
    [getC24 1, getC24 2, getC24 3, getC24 4, getC24 5, getC24 6, getC24 7] (hcolC 0 (by decide))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hcolC _ (by decide))
  have hhc24Eq : unpack17EF3 (hornerPack17 alpha (pack17 (getC24 0))
      ([getC24 1, getC24 2, getC24 3, getC24 4, getC24 5, getC24 6, getC24 7].map pack17)) = hc24 := by
    rw [hc24U]; rfl
  let ch4 := (List.range 4).map (fun i => nxt.extract (192 + 24 * i) (192 + 24 * (i + 1)))
  have hch4Sz : ∀ b ∈ ch4, b.size = 24 := by
    intro b hb; rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
    have hi4 := List.mem_range.mp hi
    have h := air_ba_extract_size nxt (192 + 24 * i) (192 + 24 * (i + 1)) (by omega) (by omega); omega
  have hch4Eq : ∀ i < 4, nxt.extract (192 + 24 * i) (192 + 24 * (i + 1)) = nxt.extract (24 * (8 + i)) (24 * (8 + i + 1)) := by
    intro i _; rw [show 192 + 24 * i = 24 * (8 + i) by omega, show 192 + 24 * (i + 1) = 24 * (8 + i + 1) by omega]
  have hnx96 : (nxt.extract 192 nxt.size).extract 0 96 = concatBytes ch4 := by
    rw [air_ba_extract_extract nxt 192 nxt.size 0 96 (by omega) (Nat.le_refl _) (by decide) (by omega)]
    simpa [ch4] using air_concatBytes_chunks24 nxt 192 4 (by omega)
  let getN8 := fun i => decodeEF3_24 (nxt.extract (24 * (8 + i)) (24 * (8 + i + 1)))
  have ⟨hnxV, hnxU⟩ := air_horner_pack17_canon alpha halpha (getN8 0) [getN8 1, getN8 2, getN8 3] (hnxtC 0 (by decide))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> exact hnxtC _ (by decide))
  have hhnxEq : unpack17EF3 (hornerPack17 alpha (pack17 (getN8 0))
      ([getN8 1, getN8 2, getN8 3].map pack17)) = h4nx8 := by
    rw [hnxU]; rfl
  have hB : RunsTo 1174
      { ops := v2FnOps_113, ip := 677, codeSep := cs,
        stack := encodeScriptNum p2_1s.c2 :: encodeScriptNum p2_1s.c1 :: encodeScriptNum p2_1s.c0 :: base,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 714, codeSep := cs,
        stack := encodeScriptNum h4nx8.c2 :: encodeScriptNum h4nx8.c1 :: encodeScriptNum h4nx8.c0 ::
                 encodeScriptNum p2_2s.c2 :: encodeScriptNum p2_2s.c1 :: encodeScriptNum p2_2s.c0 :: base,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_push (.direct 1) (ByteArray.mk #[0x1b]) hcfg hact (ip113 677 (by decide)) (op113_c21 20 (by decide)) (by decide) (by decide)
      rw [← air_enc_27]
      apply rt_pick hcfg hact (ip113 678 (by decide)) (op113_c21 21 (by decide)) (fitsNum_small 27 (by decide)) rfl
      apply rt_push (.direct 2) (ByteArray.mk #[0x40, 0x02]) hcfg hact (ip113 679 (by decide)) (op113_c21 22 (by decide)) (by decide) (by decide)
      rw [← air_enc_576]
      apply rt_split hcfg hact (ip113 680 (by decide)) (op113_c21 23 (by decide)) (fitsNum_small 576 (by decide)) (by omega)
      apply rt_nip hact (ip113 681 (by decide)) (op113_c21 24 (by decide))
      rw [show col.extract 576 col.size = concatBytes ch8 ++ cTail.extract 192 cTail.size from hsplit8]
      apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (ip113 682 (by decide)) (op113_c21 25 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn48_SPLIT192_PK24_LOOP hact (ip113 683 (by decide)) (op113_c21 26 (by decide)) hlk48 decode_v2FnBody_48
        ⟨hcfg, htbl, rfl, rfl, rfl, ch8, cTail.extract 192 cTail.size, _, by simp [ch8], hch8Sz, rfl, rfl⟩
      simp only [ch8, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      rw [hch8Eq 0 (by decide), hch8Eq 1 (by decide), hch8Eq 2 (by decide), hch8Eq 3 (by decide),
          hch8Eq 4 (by decide), hch8Eq 5 (by decide), hch8Eq 6 (by decide), hch8Eq 7 (by decide)]
      apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip113 684 (by decide)) (op113_c21 27 (by decide)) (by decide) (by decide)
      rw [← air_enc_32]
      apply rt_pick hcfg hact (ip113 685 (by decide)) (op113_c21 28 (by decide)) (fitsNum_small 32 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip113 686 (by decide)) (op113_c21 29 (by decide)) (by decide) (by decide)
      rw [← air_enc_32]
      apply rt_pick hcfg hact (ip113 687 (by decide)) (op113_c21 30 (by decide)) (fitsNum_small 32 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip113 688 (by decide)) (op113_c21 31 (by decide)) (by decide) (by decide)
      rw [← air_enc_32]
      apply rt_pick hcfg hact (ip113 689 (by decide)) (op113_c21 32 (by decide)) (fitsNum_small 32 (by decide)) rfl
      apply rt_smallInt 13 hact (ip113 690 (by decide)) (op113_c21 33 (by decide))
      apply rt_invoke cert_v2_fn13_ACCUM_COL17_LOOP hact (ip113 691 (by decide)) (op113_c21 34 (by decide)) hlk13 decode_v2FnBody_13
        ⟨hcfg, htbl, rfl, rfl, alpha, pack17 (getC24 0),
         [getC24 1, getC24 2, getC24 3, getC24 4, getC24 5, getC24 6, getC24 7].map pack17, _,
         halpha, by simp, by simp, hc24V, rfl, rfl, rfl⟩
      rw [hhc24Eq]
      apply rt_smallInt 9 hact (ip113 692 (by decide)) (op113_c21 35 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (ip113 693 (by decide)) (op113_c21 36 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn20_PICK0_SUBE hact (ip113 694 (by decide)) (op113_c21 37 (by decide)) hlk20 decode_v2FnBody_20
        ⟨hcfg, htbl, rfl, rfl, rfl, 9, encodeEF3_24 hmy2, hc24, _, fitsNum_small 9 (by decide),
         by rw [← hhc24Eq]; exact unpack17EF3_canonical _, rfl, hsz24 _,
         by rw [air_decode_encodeEF3_24_extract0 hmy2 hmy2C]; exact hmy2C, rfl, rfl⟩
      rw [air_decode_encodeEF3_24_extract0 hmy2 hmy2C]
      apply rt_smallInt 1 hact (ip113 695 (by decide)) (op113_c21 38 (by decide))
      apply rt_invoke cert_v2_fn1_ADDE hact (ip113 696 (by decide)) (op113_c21 39 (by decide)) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, p2_1s, EF3.sub hc24 hmy2, base, EF3.mul_canonical _ _, EF3.sub_canonical _ _, rfl, rfl⟩
      apply rt_smallInt 13 hact (ip113 697 (by decide)) (op113_c22 0 (by decide))
      apply rt_pick hcfg hact (ip113 698 (by decide)) (op113_c22 1 (by decide)) (fitsNum_small 13 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (ip113 699 (by decide)) (op113_c22 2 (by decide)) (by decide) (by decide)
      rw [← air_enc_48]
      apply rt_smallInt 11 hact (ip113 700 (by decide)) (op113_c22 3 (by decide))
      apply rt_invoke cert_v2_fn11_GET_EF_MULE hact (ip113 701 (by decide)) (op113_c22 4 (by decide)) hlk11 decode_v2FnBody_11
        ⟨hcfg, htbl, rfl, rfl, rfl, ap, 48, p2_2, base, fitsNum_small 48 (by decide), by omega,
         EF3.add_canonical _ _, by rw [hap4]; exact ha4C, rfl, rfl⟩
      rw [hap4]
      apply rt_push (.direct 1) (ByteArray.mk #[0x1a]) hcfg hact (ip113 702 (by decide)) (op113_c22 5 (by decide)) (by decide) (by decide)
      rw [← air_enc_26]
      apply rt_pick hcfg hact (ip113 703 (by decide)) (op113_c22 6 (by decide)) (fitsNum_small 26 (by decide)) rfl
      apply rt_smallInt 14 hact (ip113 704 (by decide)) (op113_c22 7 (by decide))
      apply rt_invoke cert_v2_fn14_SPLIT_192 hact (ip113 705 (by decide)) (op113_c22 8 (by decide)) hlk14 decode_v2FnBody_14
        ⟨hcfg, rfl, rfl, rfl, nxt, _, by omega, rfl, rfl⟩
      apply rt_nip hact (ip113 706 (by decide)) (op113_c22 9 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hact (ip113 707 (by decide)) (op113_c22 10 (by decide)) (by decide) (by decide)
      rw [← air_enc_96]
      apply rt_split hcfg hact (ip113 708 (by decide)) (op113_c22 11 (by decide)) (fitsNum_small 96 (by decide))
        (by rw [air_ba_extract_size nxt 192 nxt.size (by omega) (Nat.le_refl _)]; omega)
      apply rt_drop hact (ip113 709 (by decide)) (op113_c22 12 (by decide))
      rw [hnx96]
      apply rt_push (.direct 1) (ByteArray.mk #[0x2a]) hcfg hact (ip113 710 (by decide)) (op113_c22 13 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn42_PK24_TAIL_LOOP hact (ip113 711 (by decide)) (op113_c22 14 (by decide)) hlk42 decode_v2FnBody_42
        ⟨hcfg, htbl, rfl, rfl, ch4, _, by simp [ch4], hch4Sz, by simp [ch4], rfl, rfl, rfl⟩
      simp only [ch4, show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      rw [hch4Eq 0 (by decide), hch4Eq 1 (by decide), hch4Eq 2 (by decide), hch4Eq 3 (by decide)]
      apply rt_push (.direct 1) (ByteArray.mk #[0x3b]) hcfg hact (ip113 712 (by decide)) (op113_c22 15 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn59_PICK28_3_ACCUM4 hact (ip113 713 (by decide)) (op113_c22 16 (by decide)) hlk59 decode_v2FnBody_59
        ⟨hcfg, htbl, rfl, rfl, rfl, alpha, pack17 (getN8 0), pack17 (getN8 1), pack17 (getN8 2), pack17 (getN8 3), _,
         halpha, hnxV, rfl, rfl, rfl, rfl, rfl⟩
      rw [show unpack17EF3 (hornerPack17 alpha (pack17 (getN8 0))
          [pack17 (getN8 1), pack17 (getN8 2), pack17 (getN8 3)]) = h4nx8 from hhnxEq]
      exact runsTo_refl _
    · simp [ch4]
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

/-- **Phase 2 Part B + Cleanup (`ops 714..776`, cost 879):** computes `hmy3 = H4(meY3[0..4])`,
    finishes `p2_3`, scales by `sel2`, folds `acc2 = acc1 * a28 + p2_3 * sel2`, and drops all
    23 frame items leaving `acc2.c2 :: acc2.c1 :: acc2.c0 :: rest`. -/
private theorem air_phase2_b_cleanup (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (cs : Nat)
    (h4nx8 p2_2s acc1 a2 a3 a4 a8 a28 a32 alpha : EF3)
    (hmy2 hmy1 hmy0 hc16 hc8 h8nx h4po h4s0 h4s4 yb ssl s1 s0 al nf nxt col r : ByteArray)
    (s2 : Int) (rest alt : List ByteArray) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (hh4nx8C : h4nx8.canonical) (hp2_2sC : p2_2s.canonical) (hacc1C : acc1.canonical)
    (ha2C : a2.canonical) (ha3C : a3.canonical) (ha4C : a4.canonical)
    (ha8C : a8.canonical) (ha28C : a28.canonical) (ha32C : a32.canonical) (halpha : alpha.canonical)
    (hs2B : PackedBound (2 * PNat) s2) (hybSz : yb.size = 768)
    (hybC : ∀ i < 8, (decodeEF3_24 (yb.extract (24 * (24 + i)) (24 * (24 + i + 1)))).canonical) :
    let ap := encodeEF3_24 a2 ++ (encodeEF3_24 a3 ++ (encodeEF3_24 a4 ++ (encodeEF3_24 a8 ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32))))
    let frame := hmy2 :: hmy1 :: hmy0 :: hc16 :: hc8 :: h8nx :: h4po ::
                 ap :: h4s0 :: h4s4 :: yb :: ssl :: encodeScriptNum s2 :: s1 :: s0 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest
    let meY3 := meSpec (Array.ofFn (n := 8) fun i => decodeEF3_24 (yb.extract (24 * (24 + i.val)) (24 * (24 + i.val + 1))))
    let hmy3 := EF3.horner alpha ((List.range 4).map fun j => meY3.getD j EF3.zero)
    let p2_3 := EF3.add p2_2s (EF3.sub h4nx8 hmy3)
    let acc2 := EF3.add (EF3.mul acc1 a28) (EF3.mul p2_3 (unpack17EF3 s2))
    RunsTo 879
      { ops := v2FnOps_113, ip := 714, codeSep := cs,
        stack := encodeScriptNum h4nx8.c2 :: encodeScriptNum h4nx8.c1 :: encodeScriptNum h4nx8.c0 ::
                 encodeScriptNum p2_2s.c2 :: encodeScriptNum p2_2s.c1 :: encodeScriptNum p2_2s.c0 ::
                 encodeScriptNum acc1.c2 :: encodeScriptNum acc1.c1 :: encodeScriptNum acc1.c0 :: frame,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 776, codeSep := cs,
        stack := encodeScriptNum acc2.c2 :: encodeScriptNum acc2.c1 :: encodeScriptNum acc2.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk32 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x20]) = some v2FnBody_32 from rfl)
  have hlk67 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x43]) = some v2FnBody_67 from rfl)
  have hlk13 := v2FnLookup_of_hasTable htbl v2FnLookup_13
  have hlk8 := v2FnLookup_of_hasTable htbl v2FnLookup_8
  have hlk1 := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hlk4 := v2FnLookup_of_hasTable htbl v2FnLookup_4
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hlk11 := v2FnLookup_of_hasTable htbl v2FnLookup_11
  have hlk58 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x3a]) = some v2FnBody_58 from rfl)
  have ⟨hapSz, _, _, _, _, hap28, _⟩ := air_ap_extracts a2 a3 a4 a8 a28 a32 ha2C ha3C ha4C ha8C ha28C ha32C
  let ap := encodeEF3_24 a2 ++ (encodeEF3_24 a3 ++ (encodeEF3_24 a4 ++ (encodeEF3_24 a8 ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32))))
  have hapSz' : ap.size = 144 := hapSz
  let frame := hmy2 :: hmy1 :: hmy0 :: hc16 :: hc8 :: h8nx :: h4po ::
               ap :: h4s0 :: h4s4 :: yb :: ssl :: encodeScriptNum s2 :: s1 :: s0 ::
               encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
               encodeScriptNum (colsk alpha).1 :: al :: nf :: nxt :: col :: r :: rest
  let base := encodeScriptNum acc1.c2 :: encodeScriptNum acc1.c1 :: encodeScriptNum acc1.c0 :: frame
  let yB := fun i => yb.extract (24 * (24 + i)) (24 * (24 + i + 1))
  let getY := fun i => decodeEF3_24 (yB i)
  let ch := [yB 0, yB 1, yB 2, yB 3, yB 4, yB 5, yB 6, yB 7]
  have hyBSz : ∀ b ∈ ch, b.size = 24 := by
    intro b hb; simp only [ch, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact air_ba_extract_size yb _ _ (by decide) (by omega)
  have hyb576 : yb.extract 576 yb.size = concatBytes ch := by
    have h := air_concatBytes_chunks24 yb 576 8 (by omega)
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] at h
    rw [hybSz]; simpa [ch, yB] using h
  have hme := mePacked_props (getY 0) (getY 1) (getY 2) (getY 3) (getY 4) (getY 5) (getY 6) (getY 7)
    (hybC 0 (by decide)) (hybC 1 (by decide)) (hybC 2 (by decide)) (hybC 3 (by decide))
    (hybC 4 (by decide)) (hybC 5 (by decide)) (hybC 6 (by decide)) (hybC 7 (by decide))
  let m := mePacked (pack17 (getY 0)) (pack17 (getY 1)) (pack17 (getY 2)) (pack17 (getY 3))
                    (pack17 (getY 4)) (pack17 (getY 5)) (pack17 (getY 6)) (pack17 (getY 7))
  have hmProps : PackedBound (21 * PNat) m.1 ∧ PackedBound (21 * PNat) m.2.1 ∧
      PackedBound (21 * PNat) m.2.2.1 ∧ PackedBound (21 * PNat) m.2.2.2.1 ∧
      PackedBound (21 * PNat) m.2.2.2.2.1 ∧ PackedBound (21 * PNat) m.2.2.2.2.2.1 ∧
      PackedBound (21 * PNat) m.2.2.2.2.2.2.1 ∧ PackedBound (21 * PNat) m.2.2.2.2.2.2.2 ∧
      unpack17EF3 m.1 = (meSpec #[getY 0, getY 1, getY 2, getY 3, getY 4, getY 5, getY 6, getY 7]).getD 0 EF3.zero ∧
      unpack17EF3 m.2.1 = (meSpec #[getY 0, getY 1, getY 2, getY 3, getY 4, getY 5, getY 6, getY 7]).getD 1 EF3.zero ∧
      unpack17EF3 m.2.2.1 = (meSpec #[getY 0, getY 1, getY 2, getY 3, getY 4, getY 5, getY 6, getY 7]).getD 2 EF3.zero ∧
      unpack17EF3 m.2.2.2.1 = (meSpec #[getY 0, getY 1, getY 2, getY 3, getY 4, getY 5, getY 6, getY 7]).getD 3 EF3.zero ∧
      unpack17EF3 m.2.2.2.2.1 = (meSpec #[getY 0, getY 1, getY 2, getY 3, getY 4, getY 5, getY 6, getY 7]).getD 4 EF3.zero ∧
      unpack17EF3 m.2.2.2.2.2.1 = (meSpec #[getY 0, getY 1, getY 2, getY 3, getY 4, getY 5, getY 6, getY 7]).getD 5 EF3.zero ∧
      unpack17EF3 m.2.2.2.2.2.2.1 = (meSpec #[getY 0, getY 1, getY 2, getY 3, getY 4, getY 5, getY 6, getY 7]).getD 6 EF3.zero ∧
      unpack17EF3 m.2.2.2.2.2.2.2 = (meSpec #[getY 0, getY 1, getY 2, getY 3, getY 4, getY 5, getY 6, getY 7]).getD 7 EF3.zero := hme
  rcases hmProps with ⟨b0, b1, b2, b3, _, _, _, _, u0, u1, u2, u3, _, _, _, _⟩
  let z0 := m.1; let z1 := m.2.1; let z2 := m.2.2.1; let z3 := m.2.2.2.1
  have hzCs : ∀ c ∈ [z1, z2, z3], PackedBound (21 * PNat) c := by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h1 | h2 | h3
    · rw [h1]; exact b1
    · rw [h2]; exact b2
    · rw [h3]; exact b3
  have ⟨hzV, hzU⟩ := hornerPack17_eq_ef3Horner alpha halpha (21 * PNat) (21 * PNat) (by decide) (by decide)
    z0 [z1, z2, z3] b0 hzCs
  let meY3 := meSpec (Array.ofFn (n := 8) fun i => getY i.val)
  let hmy3 := EF3.horner alpha ((List.range 4).map fun j => meY3.getD j EF3.zero)
  have hhmy3Eq : unpack17EF3 (hornerPack17 alpha z0 [z1, z2, z3]) = hmy3 := by
    have hArr8 : Array.ofFn (n := 8) (fun i => getY i.val) =
        #[getY 0, getY 1, getY 2, getY 3, getY 4, getY 5, getY 6, getY 7] := rfl
    rw [hzU]; simp only [List.map_cons, List.map_nil]
    dsimp only [z0, z1, z2, z3]; rw [u0, u1, u2, u3]
    dsimp only [hmy3, meY3]; rw [hArr8]; rfl
  let p2_3 := EF3.add p2_2s (EF3.sub h4nx8 hmy3)
  let acc2 := EF3.add (EF3.mul acc1 a28) (EF3.mul p2_3 (unpack17EF3 s2))
  have hL : ∀ j < 8, PackedLaneBound (Int.ofNat (256 ^ 80)) (pack17 (getY j)) :=
    fun j hj => packedBound_laneBound (by decide) (pack17_packedBound (getY j) (hybC j hj))
  -- hA (714..746, cost 665): hmy3 and p2_3
  have hA : RunsTo 665
      { ops := v2FnOps_113, ip := 714, codeSep := cs,
        stack := encodeScriptNum h4nx8.c2 :: encodeScriptNum h4nx8.c1 :: encodeScriptNum h4nx8.c0 ::
                 encodeScriptNum p2_2s.c2 :: encodeScriptNum p2_2s.c1 :: encodeScriptNum p2_2s.c0 :: base,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 746, codeSep := cs,
        stack := encodeScriptNum p2_3.c2 :: encodeScriptNum p2_3.c1 :: encodeScriptNum p2_3.c0 :: base,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (ip113 714 (by decide)) (op113_c22 17 (by decide)) (by decide) (by decide)
      rw [← air_enc_19]
      apply rt_pick hcfg hact (ip113 715 (by decide)) (op113_c22 18 (by decide)) (fitsNum_small 19 (by decide)) rfl
      apply rt_push (.direct 2) (ByteArray.mk #[0x40, 0x02]) hcfg hact (ip113 716 (by decide)) (op113_c22 19 (by decide)) (by decide) (by decide)
      rw [← air_enc_576]
      apply rt_split hcfg hact (ip113 717 (by decide)) (op113_c22 20 (by decide)) (fitsNum_small 576 (by decide)) (by omega)
      apply rt_nip hact (ip113 718 (by decide)) (op113_c22 21 (by decide))
      rw [hyb576]
      apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip113 719 (by decide)) (op113_c22 22 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn32_PK24_HEAD_LOOP hact (ip113 720 (by decide)) (op113_c22 23 (by decide)) hlk32 decode_v2FnBody_32
        ⟨hcfg, rfl, rfl, ch, _, by simp [ch], hyBSz, by simp [ch], rfl, rfl, rfl⟩
      simp only [ch, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil]
      apply rt_push (.direct 1) (ByteArray.mk #[0x43]) hcfg hact (ip113 721 (by decide)) (op113_c22 24 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn67_ME_PK hact (ip113 722 (by decide)) (op113_c22 25 (by decide)) hlk67 decode_v2FnBody_67
        ⟨hcfg, htbl, rfl, rfl, rfl,
         pack17 (getY 0), pack17 (getY 1), pack17 (getY 2), pack17 (getY 3),
         pack17 (getY 4), pack17 (getY 5), pack17 (getY 6), pack17 (getY 7), _,
         hL 0 (by decide), hL 1 (by decide), hL 2 (by decide), hL 3 (by decide),
         hL 4 (by decide), hL 5 (by decide), hL 6 (by decide), hL 7 (by decide), rfl, rfl⟩
      apply rt_toAlt hact (ip113 723 (by decide)) (op113_c22 26 (by decide))
      apply rt_toAlt hact (ip113 724 (by decide)) (op113_c22 27 (by decide))
      apply rt_toAlt hact (ip113 725 (by decide)) (op113_c22 28 (by decide))
      apply rt_toAlt hact (ip113 726 (by decide)) (op113_c22 29 (by decide))
      apply rt_2drop hact (ip113 727 (by decide)) (op113_c22 30 (by decide))
      apply rt_2drop hact (ip113 728 (by decide)) (op113_c22 31 (by decide))
      apply rt_fromAlt hact (ip113 729 (by decide)) (op113_c22 32 (by decide))
      apply rt_fromAlt hact (ip113 730 (by decide)) (op113_c22 33 (by decide))
      apply rt_fromAlt hact (ip113 731 (by decide)) (op113_c22 34 (by decide))
      apply rt_fromAlt hact (ip113 732 (by decide)) (op113_c22 35 (by decide))
      apply rt_smallInt 4 hact (ip113 733 (by decide)) (op113_c22 36 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (ip113 734 (by decide)) (op113_c22 37 (by decide)) (by decide) (by decide)
      rw [← air_enc_31]
      apply rt_pick hcfg hact (ip113 735 (by decide)) (op113_c22 38 (by decide)) (fitsNum_small 31 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (ip113 736 (by decide)) (op113_c22 39 (by decide)) (by decide) (by decide)
      rw [← air_enc_31]
      apply rt_pick hcfg hact (ip113 737 (by decide)) (op113_c23 0 (by decide)) (fitsNum_small 31 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (ip113 738 (by decide)) (op113_c23 1 (by decide)) (by decide) (by decide)
      rw [← air_enc_31]
      apply rt_pick hcfg hact (ip113 739 (by decide)) (op113_c23 2 (by decide)) (fitsNum_small 31 (by decide)) rfl
      apply rt_smallInt 13 hact (ip113 740 (by decide)) (op113_c23 3 (by decide))
      apply rt_invoke cert_v2_fn13_ACCUM_COL17_LOOP hact (ip113 741 (by decide)) (op113_c23 4 (by decide)) hlk13 decode_v2FnBody_13
        ⟨hcfg, htbl, rfl, rfl, alpha, z0, [z1, z2, z3], _, halpha, by simp, by simp, hzV, rfl, rfl, rfl⟩
      rw [hhmy3Eq]
      apply rt_smallInt 8 hact (ip113 742 (by decide)) (op113_c23 5 (by decide))
      apply rt_invoke cert_v2_fn8_SUBE hact (ip113 743 (by decide)) (op113_c23 6 (by decide)) hlk8 decode_v2FnBody_8
        ⟨hcfg, rfl, rfl, rfl, h4nx8, hmy3, _, hh4nx8C, by rw [← hhmy3Eq]; exact unpack17EF3_canonical _, rfl, rfl⟩
      apply rt_smallInt 1 hact (ip113 744 (by decide)) (op113_c23 7 (by decide))
      apply rt_invoke cert_v2_fn1_ADDE hact (ip113 745 (by decide)) (op113_c23 8 (by decide)) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, p2_2s, EF3.sub h4nx8 hmy3, base, hp2_2sC, EF3.sub_canonical _ _, rfl, rfl⟩
      exact runsTo_refl _
    · simp [ch]
  -- hB (746..776, cost 214): scale by sel2, fold acc2, drop 23 frame items
  rcases hs2B with ⟨sx0, sx1, sx2, hsx0, hsx1, hsx2, hs2Eq⟩
  have h2PLim : 2 * PNat ≤ 128 * 256 ^ 16 := by decide
  have hs2Unp : (⟨Int.ofNat sx0 % P, Int.ofNat sx1 % P, Int.ofNat sx2 % P⟩ : EF3) = unpack17EF3 s2 := by
    rw [hs2Eq, unpack17EF3_of_slots sx0 sx1 sx2 (by omega) (by omega) (by omega)]
  have hs2U0 : Int.ofNat sx0 % P = (unpack17EF3 s2).c0 := congrArg EF3.c0 hs2Unp
  have hs2U1 : Int.ofNat sx1 % P = (unpack17EF3 s2).c1 := congrArg EF3.c1 hs2Unp
  have hs2U2 : Int.ofNat sx2 % P = (unpack17EF3 s2).c2 := congrArg EF3.c2 hs2Unp
  have hB : RunsTo 214
      { ops := v2FnOps_113, ip := 746, codeSep := cs,
        stack := encodeScriptNum p2_3.c2 :: encodeScriptNum p2_3.c1 :: encodeScriptNum p2_3.c0 :: base,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 776, codeSep := cs,
        stack := encodeScriptNum acc2.c2 :: encodeScriptNum acc2.c1 :: encodeScriptNum acc2.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cost
    · apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (ip113 746 (by decide)) (op113_c23 9 (by decide)) (by decide) (by decide)
      rw [← air_enc_18]
      apply rt_pick hcfg hact (ip113 747 (by decide)) (op113_c23 10 (by decide)) (fitsNum_small 18 (by decide)) rfl
      apply rt_smallInt 4 hact (ip113 748 (by decide)) (op113_c23 11 (by decide))
      apply rt_invoke cert_v2_fn4_UNPK_SK hact (ip113 749 (by decide)) (op113_c23 12 (by decide)) hlk4 decode_v2FnBody_4
        ⟨hcfg, rfl, rfl, rfl, sx0, sx1, sx2, _, by omega, by omega, by omega, by rw [hs2Eq], rfl⟩
      rw [hs2U0, hs2U1, hs2U2]
      apply rt_push .op0 ByteArray.empty hcfg hact (ip113 750 (by decide)) (op113_c23 13 (by decide)) (by decide) (by decide)
      rw [← air_enc_0]
      apply rt_invoke cert_v2_fn0_MULE hact (ip113 751 (by decide)) (op113_c23 14 (by decide)) hlk0 decode_v2FnBody_0
        ⟨hcfg, htbl, rfl, rfl, rfl, p2_3, unpack17EF3 s2, base, EF3.add_canonical _ _, unpack17EF3_canonical _, rfl, rfl⟩
      apply rt_toAlt hact (ip113 752 (by decide)) (op113_c23 15 (by decide))
      apply rt_toAlt hact (ip113 753 (by decide)) (op113_c23 16 (by decide))
      apply rt_toAlt hact (ip113 754 (by decide)) (op113_c23 17 (by decide))
      apply rt_smallInt 10 hact (ip113 755 (by decide)) (op113_c23 18 (by decide))
      apply rt_pick hcfg hact (ip113 756 (by decide)) (op113_c23 19 (by decide)) (fitsNum_small 10 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hact (ip113 757 (by decide)) (op113_c23 20 (by decide)) (by decide) (by decide)
      rw [← air_enc_96]
      apply rt_smallInt 11 hact (ip113 758 (by decide)) (op113_c23 21 (by decide))
      apply rt_invoke cert_v2_fn11_GET_EF_MULE hact (ip113 759 (by decide)) (op113_c23 22 (by decide)) hlk11 decode_v2FnBody_11
        ⟨hcfg, htbl, rfl, rfl, rfl, ap, 96, acc1, frame, fitsNum_small 96 (by decide), by omega,
         hacc1C, by rw [hap28]; exact ha28C, rfl, rfl⟩
      rw [hap28]
      apply rt_fromAlt hact (ip113 760 (by decide)) (op113_c23 23 (by decide))
      apply rt_fromAlt hact (ip113 761 (by decide)) (op113_c23 24 (by decide))
      apply rt_fromAlt hact (ip113 762 (by decide)) (op113_c23 25 (by decide))
      apply rt_smallInt 1 hact (ip113 763 (by decide)) (op113_c23 26 (by decide))
      apply rt_invoke cert_v2_fn1_ADDE hact (ip113 764 (by decide)) (op113_c23 27 (by decide)) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, EF3.mul acc1 a28, EF3.mul p2_3 (unpack17EF3 s2), frame,
         EF3.mul_canonical _ _, EF3.mul_canonical _ _, rfl, rfl⟩
      apply rt_toAlt hact (ip113 765 (by decide)) (op113_c23 28 (by decide))
      apply rt_toAlt hact (ip113 766 (by decide)) (op113_c23 29 (by decide))
      apply rt_toAlt hact (ip113 767 (by decide)) (op113_c23 30 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x3a]) hcfg hact (ip113 768 (by decide)) (op113_c23 31 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn58_DROP_11 hact (ip113 769 (by decide)) (op113_c23 32 (by decide)) hlk58 decode_v2FnBody_58
        ⟨rfl, rfl, rfl, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x3a]) hcfg hact (ip113 770 (by decide)) (op113_c23 33 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_v2_fn58_DROP_11 hact (ip113 771 (by decide)) (op113_c23 34 (by decide)) hlk58 decode_v2FnBody_58
        ⟨rfl, rfl, rfl, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
      apply rt_drop hact (ip113 772 (by decide)) (op113_c23 35 (by decide))
      apply rt_fromAlt hact (ip113 773 (by decide)) (op113_c23 36 (by decide))
      apply rt_fromAlt hact (ip113 774 (by decide)) (op113_c23 37 (by decide))
      apply rt_fromAlt hact (ip113 775 (by decide)) (op113_c23 38 (by decide))
      exact runsTo_refl _
    · decide
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

/-! ### Final End-to-End Certification of `v2FnBody_113` (`EVAL_AIR`) -/

/-- **Certified `v2FnBody_113` (`EVAL_AIR`, 1,750 B, 776 ops, 4 loops, 0 ifs, cost 31,844):**
    evaluates all 109 degree-7 3-phase Poseidon2 AIR constraints (49 Phase 0 + 32 Phase 1 +
    28 Phase 2) compressed in Horner order with challenge `alpha`, proved equal to the genuine
    mathematical specification `evalAirV2Spec` with zero `sorry`, zero `native_decide`,
    and zero custom axioms. -/
theorem cert_v2_fn113_EVAL_AIR :
    FnSpec v2FnOps_113 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 31844 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (r col nxt nf : ByteArray) (alpha : EF3) (rest : List ByteArray),
        r.size = 168 ∧ col.size = 768 ∧ nxt.size = 288 ∧ nf.size = 32 ∧
        alpha.canonical ∧
        (∀ i < 7, (decodeEF3_24 (r.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < 12, (decodeEF3_24 (nxt.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ j < 4, decodeNatLE (nf.extract (8 * j) (8 * (j + 1))).data.toList < PNat) ∧
        let rArr   := Array.ofFn (n := 7)  fun i => decodeEF3_24 (r.extract (24 * i.val) (24 * (i.val + 1)))
        let colArr := Array.ofFn (n := 32) fun i => decodeEF3_24 (col.extract (24 * i.val) (24 * (i.val + 1)))
        let nxtArr := Array.ofFn (n := 12) fun i => decodeEF3_24 (nxt.extract (24 * i.val) (24 * (i.val + 1)))
        let nfArr  := Array.ofFn (n := 4)  fun j => Int.ofNat (decodeNatLE (nf.extract (8 * j.val) (8 * (j.val + 1))).data.toList)
        let res := evalAirV2Spec rArr colArr nxtArr nfArr alpha
        sin = encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 ::
              nf :: nxt :: col :: r :: rest ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, r, col, nxt, nf, alpha, rest,
     hrSz, hcolSz, hnxtSz, hnfSz, halpha, hrC, hcolC, hnxtC, hnfC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  -- Phase 0 Setup (0..20, cost 459)
  rcases air_phase_setup tx idx cfg fnOut hcfg htbl cs r col nxt nf alpha rest altOut ctrl hact
      halpha hrSz (hrC 5 (by decide)) (hrC 6 (by decide)) with
    ⟨s2, s1, s0, hs0B, hs1B, hs2B, hs0U, hs1U, hs2U, hPSetup⟩
  -- Phase 0 Slot Selectors (20..80, cost 744)
  have hPSsl := air_phase_ssl tx idx cfg fnOut hcfg htbl cs
    (encodeScriptNum s2) (encodeScriptNum s1) (encodeScriptNum s0)
    (encodeScriptNum (colsk alpha).2.2) (encodeScriptNum (colsk alpha).2.1) (encodeScriptNum (colsk alpha).1)
    (encodeEF3_24 alpha) nf nxt col r rest altOut ctrl hact hrSz (fun i hi => hrC i (by omega))
  -- Phase 0 S-box Loop (80..149, cost 8518)
  let r0 := decodeEF3_24 (r.extract 0 24)
  let r1 := decodeEF3_24 (r.extract 24 48)
  let r2 := decodeEF3_24 (r.extract 48 72)
  let r3 := decodeEF3_24 (r.extract 72 96)
  let r4 := decodeEF3_24 (r.extract 96 120)
  let tail0 := EF3.mul (EF3.mul (EF3.mul (EF3.mul EF3.one (EF3.oneMinus r1)) (EF3.oneMinus r2)) (EF3.oneMinus r3)) (EF3.oneMinus r4)
  let isSlot0 := EF3.mul tail0 (EF3.oneMinus r0)
  let isSlot1 := EF3.mul r0 tail0
  let notSlot0 := EF3.oneMinus isSlot0
  let ssl := encodeEF3_24 isSlot0 ++ (encodeEF3_24 isSlot1 ++ encodeEF3_24 notSlot0)
  have hPSbox := air_phase_sbox tx idx cfg fnOut hcfg htbl cs ssl s2 s1 s0
    (encodeScriptNum (colsk alpha).2.2) (encodeScriptNum (colsk alpha).2.1) (encodeScriptNum (colsk alpha).1)
    (encodeEF3_24 alpha) nf nxt col r rest altOut ctrl hact hcolSz hcolC hs0B hs1B hs2B
  let yFn := fun c =>
    let rc := EF3.add (EF3.add (EF3.scale (unpack17EF3 s2) (rcPhaseV2 2 c))
                               (EF3.scale (unpack17EF3 s1) (rcPhaseV2 1 c)))
                      (EF3.scale (unpack17EF3 s0) (rcPhaseV2 0 c))
    EF3.sbox7 (EF3.add rc (decodeEF3_24 (col.extract (24 * c) (24 * (c + 1)))))
  let yb := concatBytes ((List.range 32).map (fun c => encodeEF3_24 (yFn c)))
  have ⟨hybSz, hybGet⟩ := air_concatBytes_encodeEF3_props yFn 32 (fun c _ => air_ef3_sbox7_canonical _)
  have hybC : ∀ i < 32, (decodeEF3_24 (yb.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    rw [hybGet i hi]; exact air_ef3_sbox7_canonical _
  -- Phase 0 ME_INV (149..186, cost 1035)
  have hPMeInv := air_phase_meInv tx idx cfg fnOut hcfg htbl cs
    yb ssl (encodeScriptNum s2) (encodeScriptNum s1) (encodeScriptNum s0) alpha
    (encodeEF3_24 alpha) nf nxt col r rest altOut ctrl hact halpha hcolSz (fun i hi => hcolC i (by omega))
  let col8 := Array.ofFn (n := 8) fun i => decodeEF3_24 (col.extract (24 * i.val) (24 * (i.val + 1)))
  let sIn := meInvSpec col8
  let h4s0 := EF3.horner alpha [sIn.getD 0 EF3.zero, sIn.getD 1 EF3.zero, sIn.getD 2 EF3.zero, sIn.getD 3 EF3.zero]
  let h4s4 := EF3.horner alpha [sIn.getD 4 EF3.zero, sIn.getD 5 EF3.zero, sIn.getD 6 EF3.zero, sIn.getD 7 EF3.zero]
  -- Alpha Powers (186..230, cost 646)
  have hPAp := air_phase_alphaPow tx idx cfg fnOut hcfg htbl cs
    (encodeEF3_24 h4s0) (encodeEF3_24 h4s4) yb ssl (encodeScriptNum s2) (encodeScriptNum s1) (encodeScriptNum s0)
    (encodeScriptNum (colsk alpha).2.2) (encodeScriptNum (colsk alpha).2.1) (encodeScriptNum (colsk alpha).1)
    alpha nf nxt col r rest altOut ctrl hact halpha
  let a2 := EF3.sq alpha; let a3 := EF3.mul a2 alpha; let a4 := EF3.sq a2
  let a8 := EF3.sq a4; let a16 := EF3.sq a8; let a32 := EF3.sq a16; let a28 := EF3.mul a4 (EF3.mul a8 a16)
  let ap := encodeEF3_24 a2 ++ (encodeEF3_24 a3 ++ (encodeEF3_24 a4 ++ (encodeEF3_24 a8 ++ (encodeEF3_24 a28 ++ encodeEF3_24 a32))))
  -- Cached Horners 1-4 (230..299, cost 2419)
  have hPCache4 := air_phase_cache4 tx idx cfg fnOut hcfg htbl cs
    ap (encodeEF3_24 h4s0) (encodeEF3_24 h4s4) yb ssl (encodeScriptNum s2) (encodeScriptNum s1) (encodeScriptNum s0)
    alpha (encodeEF3_24 alpha) nf nxt col r rest altOut ctrl hact halpha hcolSz hnxtSz hcolC (fun i hi => hnxtC i (by omega))
  let getC := fun i => decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))
  let getN := fun i => decodeEF3_24 (nxt.extract (24 * i) (24 * (i + 1)))
  let h4po := EF3.horner alpha ((List.range 4).map fun j => getC (24 + j))
  let h8nx := EF3.horner alpha ((List.range 8).map fun j => getN j)
  let hc8 := EF3.horner alpha ((List.range 8).map fun j => getC (8 + j))
  let hc16 := EF3.horner alpha ((List.range 8).map fun j => getC (16 + j))
  -- Cached Horners hmy0, hmy1, hmy2 (299..350, cost 2501)
  have hPCacheHmy := air_phase_cache_hmy tx idx cfg fnOut hcfg htbl cs
    (encodeEF3_24 hc16) (encodeEF3_24 hc8) (encodeEF3_24 h8nx) (encodeEF3_24 h4po)
    ap (encodeEF3_24 h4s0) (encodeEF3_24 h4s4) yb ssl (encodeScriptNum s2) (encodeScriptNum s1) (encodeScriptNum s0)
    alpha (encodeEF3_24 alpha) nf nxt col r rest altOut ctrl hact halpha hybSz (fun i hi => hybC i (by omega))
  let getY := fun i => decodeEF3_24 (yb.extract (24 * i) (24 * (i + 1)))
  let meY0 := meSpec (Array.ofFn (n := 8) fun i => getY i.val)
  let meY1 := meSpec (Array.ofFn (n := 8) fun i => getY (8 + i.val))
  let meY2 := meSpec (Array.ofFn (n := 8) fun i => getY (16 + i.val))
  let hmy0 := EF3.horner alpha ((List.range 8).map fun j => meY0.getD j EF3.zero)
  let hmy1 := EF3.horner alpha ((List.range 8).map fun j => meY1.getD j EF3.zero)
  let hmy2 := EF3.horner alpha ((List.range 8).map fun j => meY2.getD j EF3.zero)
  -- Canonicality of Horner values & alpha powers
  have hCanHorner : ∀ (l : List EF3), (EF3.horner alpha l).canonical := fun l => by
    unfold EF3.horner
    suffices ∀ (xs : List EF3) (a : EF3), a.canonical → (xs.foldl (fun x c => EF3.add (EF3.mul x alpha) c) a).canonical by
      exact this l EF3.zero (by unfold EF3.zero EF3.canonical FpCanon P; decide)
    intro xs; induction xs with
    | nil => intro a ha; exact ha
    | cons _ _ ih => intro a _; exact ih _ (EF3.add_canonical _ _)
  have ha2C : a2.canonical := EF3.mul_canonical _ _
  have ha3C : a3.canonical := EF3.mul_canonical _ _
  have ha4C : a4.canonical := EF3.mul_canonical _ _
  have ha8C : a8.canonical := EF3.mul_canonical _ _
  have ha28C : a28.canonical := EF3.mul_canonical _ _
  have ha32C : a32.canonical := EF3.mul_canonical _ _
  have hs0C : isSlot0.canonical := EF3.mul_canonical _ _
  have hs1C : isSlot1.canonical := EF3.mul_canonical _ _
  have hns0C : notSlot0.canonical := EF3.sub_canonical _ _
  -- Phase 0 A, B, C (350..517, costs 1407 + 1260 + 780)
  have hP0a := air_phase0_a tx idx cfg fnOut hcfg htbl cs
    hmy2 hmy1 hmy0 hc16 hc8 h8nx h4po a2 a3 a4 a8 a28 a32 h4s0 h4s4 isSlot0 isSlot1 notSlot0 alpha
    yb (encodeScriptNum s2) (encodeScriptNum s1) (encodeScriptNum s0)
    (encodeScriptNum (colsk alpha).2.2) (encodeScriptNum (colsk alpha).2.1) (encodeScriptNum (colsk alpha).1)
    nf nxt col r rest altOut ctrl hact
    (hCanHorner _) (hCanHorner _) (hCanHorner _) (hCanHorner _) (hCanHorner _) (hCanHorner _) (hCanHorner _)
    ha2C ha3C ha4C ha8C ha28C ha32C (hCanHorner _) (hCanHorner _) hs0C hs1C hns0C halpha hcolSz (hcolC 28 (by decide))
  let c28 := decodeEF3_24 (col.extract 672 696)
  let p0a := EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (EF3.sub hc8 hmy0) a8)
    (EF3.sub hc16 hmy1)) a8) (EF3.sub h8nx hmy2)) a4) (EF3.mul (EF3.mul notSlot0 (EF3.oneMinus c28)) (EF3.sub h4s0 h4po))) a4)
    (EF3.mul (EF3.mul notSlot0 c28) (EF3.sub h4s4 h4po))) alpha
  have hP0b := air_phase0_b tx idx cfg fnOut hcfg htbl cs
    p0a hmy2 hmy1 hmy0 hc16 hc8 h8nx h4po a2 a3 a4 a8 a28 a32 h4s0 h4s4 isSlot0 isSlot1 notSlot0 alpha
    yb (encodeScriptNum s2) (encodeScriptNum s1) (encodeScriptNum s0) nf nxt col r rest altOut ctrl hact
    (EF3.mul_canonical _ _) (hCanHorner _) ha2C ha3C ha4C ha8C ha28C ha32C (hCanHorner _)
    hs0C hs1C hns0C halpha hcolSz (hcolC 28 (by decide))
  let p0b := EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (EF3.add p0a (EF3.mul c28 (EF3.sub c28 EF3.one))) alpha)
    (EF3.mul (EF3.add isSlot0 isSlot1) c28)) a4) (EF3.mul (EF3.sub h4s4 (EF3.ofBase (IV_NF.getD 3 0))) isSlot0)) a4)
    (EF3.mul (EF3.sub h4po (EF3.horner alpha ((List.range 4).map fun j => EF3.ofBase (ROOT_T0.getD j 0)))) isSlot0)) a4
  have hP0c := air_phase0_c tx idx cfg fnOut hcfg htbl cs
    p0b hmy2 hmy1 hmy0 hc16 hc8 h8nx h4po a2 a3 a4 a8 a28 a32 h4s0 h4s4 isSlot0 isSlot1 notSlot0 alpha
    yb (encodeScriptNum s2) (encodeScriptNum s1) s0 nf nxt col r rest altOut ctrl hact
    (EF3.mul_canonical _ _) (hCanHorner _) ha2C ha3C ha4C ha8C ha28C ha32C
    hs0C hs1C hns0C halpha hs0B hnfSz hnfC hcolSz (fun i hi => hcolC (29 + i) (by omega))
  let h4Nf := EF3.horner alpha ((List.range 4).map fun j => EF3.ofBase (Int.ofNat (decodeNatLE (nf.extract (8 * j) (8 * (j + 1))).data.toList)))
  let h3Un := EF3.horner alpha ((List.range 3).map fun j => decodeEF3_24 (col.extract (24 * (29 + j)) (24 * (29 + j + 1))))
  let p10 := EF3.mul (EF3.add p0b (EF3.mul (EF3.sub h4po h4Nf) isSlot1)) a3
  let acc0 := EF3.mul (EF3.add p10 h3Un) (unpack17EF3 s0)
  -- Phase 1 Init, Loop 4, Tail (517..657, costs 722 + 7866 + 1032)
  have hP1Init := air_phase1_init tx idx cfg fnOut hcfg htbl cs acc0
    (encodeEF3_24 hmy2) (encodeEF3_24 hmy1) (encodeEF3_24 hmy0)
    (encodeEF3_24 hc16) (encodeEF3_24 hc8) (encodeEF3_24 h8nx) (encodeEF3_24 h4po)
    ap (encodeEF3_24 h4s0) (encodeEF3_24 h4s4) yb ssl
    (encodeScriptNum s2) (encodeScriptNum s1) (encodeScriptNum s0)
    (encodeScriptNum (colsk alpha).2.2) (encodeScriptNum (colsk alpha).2.1) (encodeScriptNum (colsk alpha).1)
    (encodeEF3_24 alpha) nf nxt col r rest altOut ctrl hact hybSz hcolSz (fun i hi => hybC i (by omega))
  rcases air_phase1_mi_loop tx idx cfg fnOut hcfg htbl cs acc0 alpha
      (encodeEF3_24 hmy2) (encodeEF3_24 hmy1) (encodeEF3_24 hmy0)
      (encodeEF3_24 hc16) (encodeEF3_24 hc8) (encodeEF3_24 h8nx) (encodeEF3_24 h4po)
      ap (encodeEF3_24 h4s0) (encodeEF3_24 h4s4) yb ssl
      (encodeScriptNum s2) (encodeScriptNum s1) (encodeScriptNum s0)
      (encodeEF3_24 alpha) nf nxt col r rest altOut ctrl hact halpha hybSz hcolSz
      (fun i hi => hybC i (by omega)) (fun i hi => hcolC i (by omega)) with
    ⟨p1Fin, f0, f1, f2, f3, f4, f5, f6, f7,
     hp1FinB, hf0B, hf1B, hf2B, hf3B, hf4B, hf5B, hf6B, hf7B,
     up1Fin, uf0, uf1, uf2, uf3, uf4, uf5, uf6, uf7, hP1Loop⟩
  have hP1Tail := air_phase1_tail tx idx cfg fnOut hcfg htbl cs acc0 h8nx a2 a3 a4 a8 a28 a32 alpha
    (encodeEF3_24 hmy2) (encodeEF3_24 hmy1) (encodeEF3_24 hmy0)
    (encodeEF3_24 hc16) (encodeEF3_24 hc8) (encodeEF3_24 h4po)
    (encodeEF3_24 h4s0) (encodeEF3_24 h4s4) yb ssl (encodeScriptNum s2) (encodeScriptNum s0)
    nf nxt col r s1 p1Fin f0 f1 f2 f3 f4 f5 f6 f7 rest altOut ctrl hact
    (EF3.mul_canonical _ _) (hCanHorner _) ha2C ha3C ha4C ha8C ha28C ha32C halpha
    hs1B hp1FinB hf0B hf1B hf2B hf3B hf4B hf5B hf6B hf7B hcolSz (hcolC 30 (by decide)) (hcolC 31 (by decide))
  let hStFin := EF3.horner alpha [unpack17EF3 f0, unpack17EF3 f1, unpack17EF3 f2, unpack17EF3 f3,
                                  unpack17EF3 f4, unpack17EF3 f5, unpack17EF3 f6, unpack17EF3 f7]
  let p1_1 := EF3.add (EF3.sub h8nx hStFin) (EF3.mul (unpack17EF3 p1Fin) a8)
  let h2Un := EF3.horner alpha [decodeEF3_24 (col.extract 720 744), decodeEF3_24 (col.extract 744 768)]
  let p1_2 := EF3.add (EF3.mul p1_1 a2) h2Un
  let acc1 := EF3.add (EF3.mul acc0 a32) (EF3.mul p1_2 (unpack17EF3 s1))
  -- Phase 2 A + B + Cleanup (657..776, costs 1576 + 879)
  have hP2a := air_phase2_a tx idx cfg fnOut hcfg htbl cs
    acc1 hmy2 hmy1 hmy0 hc16 hc8 a2 a3 a4 a8 a28 a32 alpha
    (encodeEF3_24 h8nx) (encodeEF3_24 h4po) (encodeEF3_24 h4s0) (encodeEF3_24 h4s4) yb ssl
    (encodeScriptNum s2) (encodeScriptNum s1) (encodeScriptNum s0)
    (encodeEF3_24 alpha) nf nxt col r rest altOut ctrl hact
    (hCanHorner _) (hCanHorner _) (hCanHorner _) (hCanHorner _) (hCanHorner _)
    ha2C ha3C ha4C ha8C ha28C ha32C halpha hcolSz hnxtSz
    (fun i hi => hcolC (24 + i) (by omega)) (fun i hi => hnxtC (8 + i) (by omega))
  let hc24 := EF3.horner alpha ((List.range 8).map fun j => decodeEF3_24 (col.extract (24 * (24 + j)) (24 * (24 + j + 1))))
  let p2_2s := EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (EF3.sub hc8 hmy0) a8) (EF3.sub hc16 hmy1)) a8) (EF3.sub hc24 hmy2)) a4
  let h4nx8 := EF3.horner alpha ((List.range 4).map fun j => decodeEF3_24 (nxt.extract (24 * (8 + j)) (24 * (8 + j + 1))))
  have hP2b := air_phase2_b_cleanup tx idx cfg fnOut hcfg htbl cs
    h4nx8 p2_2s acc1 a2 a3 a4 a8 a28 a32 alpha
    (encodeEF3_24 hmy2) (encodeEF3_24 hmy1) (encodeEF3_24 hmy0)
    (encodeEF3_24 hc16) (encodeEF3_24 hc8) (encodeEF3_24 h8nx) (encodeEF3_24 h4po)
    (encodeEF3_24 h4s0) (encodeEF3_24 h4s4) yb ssl (encodeScriptNum s1) (encodeScriptNum s0)
    (encodeEF3_24 alpha) nf nxt col r s2 rest altOut ctrl hact
    (hCanHorner _) (EF3.mul_canonical _ _) (EF3.add_canonical _ _)
    ha2C ha3C ha4C ha8C ha28C ha32C halpha hs2B hybSz (fun i hi => hybC (24 + i) (by omega))
  let meY3 := meSpec (Array.ofFn (n := 8) fun i => getY (24 + i.val))
  let hmy3 := EF3.horner alpha ((List.range 4).map fun j => meY3.getD j EF3.zero)
  let p2_3 := EF3.add p2_2s (EF3.sub h4nx8 hmy3)
  let acc2 := EF3.add (EF3.mul acc1 a28) (EF3.mul p2_3 (unpack17EF3 s2))
  -- Compose all 15 phases (cost = 31844)
  have hRunAll : RunsTo 31844
      { ops := v2FnOps_113, ip := 0, codeSep := cs,
        stack := encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 ::
                 nf :: nxt :: col :: r :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_113, ip := 776, codeSep := cs,
        stack := encodeScriptNum acc2.c2 :: encodeScriptNum acc2.c1 :: encodeScriptNum acc2.c0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
    rt_cast_cost (by decide)
      (runsTo_trans
        (runsTo_trans
          (runsTo_trans (runsTo_trans hPSetup hPSsl) (runsTo_trans hPSbox hPMeInv))
          (runsTo_trans (runsTo_trans hPAp hPCache4) hPCacheHmy))
        (runsTo_trans
          (runsTo_trans (runsTo_trans hP0a hP0b) hP0c)
          (runsTo_trans (runsTo_trans (runsTo_trans hP1Init hP1Loop) hP1Tail) (runsTo_trans hP2a hP2b))))
  -- Bridge `acc2` to `evalAirV2BlockSpec` and thence `evalAirV2Spec`
  let rArr   := Array.ofFn (n := 7)  fun i => decodeEF3_24 (r.extract (24 * i.val) (24 * (i.val + 1)))
  let colArr := Array.ofFn (n := 32) fun i => decodeEF3_24 (col.extract (24 * i.val) (24 * (i.val + 1)))
  let nxtArr := Array.ofFn (n := 12) fun i => decodeEF3_24 (nxt.extract (24 * i.val) (24 * (i.val + 1)))
  let nfArr  := Array.ofFn (n := 4)  fun j => Int.ofNat (decodeNatLE (nf.extract (8 * j.val) (8 * (j.val + 1))).data.toList)
  have hArrGetD : ∀ {α : Type} {n : Nat} (f : Fin n → α) (d : α) (i : Nat) (hi : i < n),
      (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by
    intro α n f d i hi; simp [Array.getD, hi]
  have hGetR : ∀ i < 7, rArr.getD i EF3.zero = decodeEF3_24 (r.extract (24 * i) (24 * (i + 1))) := fun i hi =>
    hArrGetD _ _ i hi
  have hGetC : ∀ i < 32, colArr.getD i EF3.zero = getC i := fun i hi =>
    hArrGetD _ _ i hi
  have hGetN : ∀ i < 12, nxtArr.getD i EF3.zero = getN i := fun i hi =>
    hArrGetD _ _ i hi
  have hGetNf : ∀ j < 4, nfArr.getD j 0 = Int.ofNat (decodeNatLE (nf.extract (8 * j) (8 * (j + 1))).data.toList) := fun j hj =>
    hArrGetD _ _ j hj
  have hSel0Eq : unpack17EF3 s0 = EF3.mul (EF3.oneMinus (rArr.getD 5 EF3.zero)) (EF3.oneMinus (rArr.getD 6 EF3.zero)) := by
    rw [hs0U, hGetR 5 (by decide), hGetR 6 (by decide)]
  have hSel1Eq : unpack17EF3 s1 = EF3.mul (rArr.getD 5 EF3.zero) (EF3.oneMinus (rArr.getD 6 EF3.zero)) := by
    rw [hs1U, hGetR 5 (by decide), hGetR 6 (by decide)]
  have hSel2Eq : unpack17EF3 s2 = EF3.mul (EF3.oneMinus (rArr.getD 5 EF3.zero)) (rArr.getD 6 EF3.zero) := by
    rw [hs2U, hGetR 5 (by decide), hGetR 6 (by decide)]
  have hTail0Eq : tail0 = (List.range 4).foldl (fun acc k => EF3.mul acc (EF3.oneMinus (rArr.getD (k + 1) EF3.zero))) EF3.one := by
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hGetR 1 (by decide), hGetR 2 (by decide), hGetR 3 (by decide), hGetR 4 (by decide)]
  have hIsSlot0Eq : isSlot0 = EF3.mul (EF3.oneMinus (rArr.getD 0 EF3.zero))
      ((List.range 4).foldl (fun acc k => EF3.mul acc (EF3.oneMinus (rArr.getD (k + 1) EF3.zero))) EF3.one) := by
    dsimp only [isSlot0]; rw [EF3.mul_comm, hTail0Eq, hGetR 0 (by decide)]
  have hIsSlot1Eq : isSlot1 = EF3.mul (rArr.getD 0 EF3.zero)
      ((List.range 4).foldl (fun acc k => EF3.mul acc (EF3.oneMinus (rArr.getD (k + 1) EF3.zero))) EF3.one) := by
    dsimp only [isSlot1]; rw [hTail0Eq, hGetR 0 (by decide)]
  have hNotSlot0Eq : notSlot0 = EF3.oneMinus (EF3.mul (EF3.oneMinus (rArr.getD 0 EF3.zero))
      ((List.range 4).foldl (fun acc k => EF3.mul acc (EF3.oneMinus (rArr.getD (k + 1) EF3.zero))) EF3.one)) := by
    dsimp only [notSlot0]; rw [hIsSlot0Eq]
  let ySpec : Array EF3 := Array.ofFn (n := 32) fun c =>
    let sel0' := EF3.mul (EF3.oneMinus (rArr.getD 5 EF3.zero)) (EF3.oneMinus (rArr.getD 6 EF3.zero))
    let sel1' := EF3.mul (rArr.getD 5 EF3.zero) (EF3.oneMinus (rArr.getD 6 EF3.zero))
    let sel2' := EF3.mul (EF3.oneMinus (rArr.getD 5 EF3.zero)) (rArr.getD 6 EF3.zero)
    let rc := EF3.add (EF3.add (EF3.scale sel0' (rcPhaseV2 0 c.val)) (EF3.scale sel1' (rcPhaseV2 1 c.val)))
                      (EF3.scale sel2' (rcPhaseV2 2 c.val))
    EF3.sbox7 (EF3.add (colArr.getD c.val EF3.zero) rc)
  have hGetYEq : ∀ i < 32, getY i = ySpec.getD i EF3.zero := fun i hi => by
    dsimp only [getY]; rw [hybGet i hi]
    rw [hArrGetD _ _ i hi]
    dsimp only [yFn]
    rw [hSel0Eq, hSel1Eq, hSel2Eq, hGetC i hi]
    apply congrArg EF3.sbox7
    rw [ef3_add_comm]
    apply congrArg (EF3.add (getC i))
    rw [ef3_add_comm (EF3.scale _ (rcPhaseV2 2 i)), ef3_add_comm (EF3.add _ _), ef3_add_assoc]
  have hCol8Eq : col8 = Array.ofFn (n := 8) fun i => colArr.getD i.val EF3.zero := by
    apply Array.ext
    · simp [col8]
    · intro i hi1 hi2
      simp only [col8, Array.getElem_ofFn]
      exact (hGetC i (by simp [col8] at hi1; omega)).symm
  have hMeYEq : ∀ (off : Nat), off ≤ 24 →
      meSpec (Array.ofFn (n := 8) fun i => getY (off + i.val)) =
      meSpec (Array.ofFn (n := 8) fun i => ySpec.getD (off + i.val) EF3.zero) := fun off hoff => by
    apply congrArg meSpec
    apply Array.ext
    · simp
    · intro i hi1 _; simp only [Array.getElem_ofFn]; exact hGetYEq (off + i) (by simp at hi1; omega)
  have hMeY0Eq : meY0 = meSpec (Array.ofFn (n := 8) fun i => ySpec.getD i.val EF3.zero) := by
    simpa [meY0] using hMeYEq 0 (by decide)
  have hMeY1Eq : meY1 = meSpec (Array.ofFn (n := 8) fun i => ySpec.getD (8 + i.val) EF3.zero) := hMeYEq 8 (by decide)
  have hMeY2Eq : meY2 = meSpec (Array.ofFn (n := 8) fun i => ySpec.getD (16 + i.val) EF3.zero) := hMeYEq 16 (by decide)
  have hMeY3Eq : meY3 = meSpec (Array.ofFn (n := 8) fun i => ySpec.getD (24 + i.val) EF3.zero) := hMeYEq 24 (by decide)
  have hH4poEq : h4po = EF3.horner alpha ((List.range 4).map fun j => colArr.getD (24 + j) EF3.zero) := by
    dsimp only [h4po]; apply congrArg (EF3.horner alpha); apply List.map_congr_left
    intro j hj; exact (hGetC (24 + j) (by have := List.mem_range.mp hj; omega)).symm
  have hH8nxEq : h8nx = EF3.horner alpha ((List.range 8).map fun j => nxtArr.getD j EF3.zero) := by
    dsimp only [h8nx]; apply congrArg (EF3.horner alpha); apply List.map_congr_left
    intro j hj; exact (hGetN j (by have := List.mem_range.mp hj; omega)).symm
  have hHc8Eq : hc8 = EF3.horner alpha ((List.range 8).map fun j => colArr.getD (8 + j) EF3.zero) := by
    dsimp only [hc8]; apply congrArg (EF3.horner alpha); apply List.map_congr_left
    intro j hj; exact (hGetC (8 + j) (by have := List.mem_range.mp hj; omega)).symm
  have hHc16Eq : hc16 = EF3.horner alpha ((List.range 8).map fun j => colArr.getD (16 + j) EF3.zero) := by
    dsimp only [hc16]; apply congrArg (EF3.horner alpha); apply List.map_congr_left
    intro j hj; exact (hGetC (16 + j) (by have := List.mem_range.mp hj; omega)).symm
  have hHc24Eq : hc24 = EF3.horner alpha ((List.range 8).map fun j => colArr.getD (24 + j) EF3.zero) := by
    dsimp only [hc24]; apply congrArg (EF3.horner alpha); apply List.map_congr_left
    intro j hj; exact (hGetC (24 + j) (by have := List.mem_range.mp hj; omega)).symm
  have hH4nx8Eq : h4nx8 = EF3.horner alpha ((List.range 4).map fun j => nxtArr.getD (8 + j) EF3.zero) := by
    dsimp only [h4nx8]; apply congrArg (EF3.horner alpha); apply List.map_congr_left
    intro j hj; exact (hGetN (8 + j) (by have := List.mem_range.mp hj; omega)).symm
  have hH4NfEq : h4Nf = EF3.horner alpha ((List.range 4).map fun j => EF3.ofBase (nfArr.getD j 0)) := by
    dsimp only [h4Nf]; apply congrArg (EF3.horner alpha); apply List.map_congr_left
    intro j hj; rw [hGetNf j (List.mem_range.mp hj)]
  have hH3UnEq : h3Un = EF3.horner alpha [colArr.getD 29 EF3.zero, colArr.getD 30 EF3.zero, colArr.getD 31 EF3.zero] := by
    dsimp only [h3Un]; rw [show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.map_cons, List.map_nil]
    rw [hGetC 29 (by decide), hGetC 30 (by decide), hGetC 31 (by decide)]
  have hH2UnEq : h2Un = EF3.horner alpha [colArr.getD 30 EF3.zero, colArr.getD 31 EF3.zero] := by
    dsimp only [h2Un]; rw [hGetC 30 (by decide), hGetC 31 (by decide)]
  have hH4s0Eq : h4s0 = EF3.horner alpha ((List.range 4).map fun j => (meInvSpec (Array.ofFn (n := 8) fun i => colArr.getD i.val EF3.zero)).getD j EF3.zero) := by
    dsimp only [h4s0, sIn]; rw [hCol8Eq, show List.range 4 = [0, 1, 2, 3] from rfl]; simp only [List.map_cons, List.map_nil]
  have hH4s4Eq : h4s4 = EF3.horner alpha ((List.range 4).map fun j => (meInvSpec (Array.ofFn (n := 8) fun i => colArr.getD i.val EF3.zero)).getD (4 + j) EF3.zero) := by
    dsimp only [h4s4, sIn]; rw [hCol8Eq, show List.range 4 = [0, 1, 2, 3] from rfl]; simp only [List.map_cons, List.map_nil]
  have hMiFoldEq : (List.range 22).foldl (fun p rIdx => airMiStep getC getY alpha p rIdx) (meY0, EF3.zero) =
      (List.range 22).foldl (fun (st, acc) rIdx =>
        let acc' := EF3.add (EF3.mul acc alpha) (EF3.sub (colArr.getD (8 + rIdx) EF3.zero) (st.getD 0 EF3.zero))
        let st' := miSpec (st.set! 0 (ySpec.getD (8 + rIdx) EF3.zero))
        (st', acc')) (meSpec (Array.ofFn (n := 8) fun i => ySpec.getD i.val EF3.zero), EF3.zero) := by
    rw [hMeY0Eq]
    apply list_foldl_congr
    intro rIdx hr p
    cases p with | mk st acc =>
    have hx : rIdx < 22 := List.mem_range.mp hr
    dsimp only [airMiStep]
    rw [hGetC (8 + rIdx) (by omega), hGetYEq (8 + rIdx) (by omega)]
  have hHStFinEq : hStFin = EF3.horner alpha ((List.range 8).map fun j =>
      ((List.range 22).foldl (fun (st, acc) rIdx =>
        let acc' := EF3.add (EF3.mul acc alpha) (EF3.sub (colArr.getD (8 + rIdx) EF3.zero) (st.getD 0 EF3.zero))
        let st' := miSpec (st.set! 0 (ySpec.getD (8 + rIdx) EF3.zero))
        (st', acc')) (meSpec (Array.ofFn (n := 8) fun i => ySpec.getD i.val EF3.zero), EF3.zero)).1.getD j EF3.zero) := by
    dsimp only [hStFin]
    apply congrArg (EF3.horner alpha)
    rw [uf0, uf1, uf2, uf3, uf4, uf5, uf6, uf7, hMiFoldEq, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [List.map_cons, List.map_nil]
  have hP1MidEq : unpack17EF3 p1Fin =
      ((List.range 22).foldl (fun (st, acc) rIdx =>
        let acc' := EF3.add (EF3.mul acc alpha) (EF3.sub (colArr.getD (8 + rIdx) EF3.zero) (st.getD 0 EF3.zero))
        let st' := miSpec (st.set! 0 (ySpec.getD (8 + rIdx) EF3.zero))
        (st', acc')) (meSpec (Array.ofFn (n := 8) fun i => ySpec.getD i.val EF3.zero), EF3.zero)).2 := by
    rw [up1Fin, hMiFoldEq]
  have hAcc2Eq : acc2 = evalAirV2Spec rArr colArr nxtArr nfArr alpha := by
    rw [← evalAirV2Block_eq_evalAirV2Spec rArr colArr nxtArr nfArr alpha halpha]
    unfold evalAirV2BlockSpec
    dsimp only [acc2, p2_3, p2_2s, acc1, p1_2, p1_1, acc0, p10, p0b, p0a,
                hmy0, hmy1, hmy2, hmy3, c28]
    rw [hSel0Eq, hSel1Eq, hSel2Eq, hIsSlot0Eq, hIsSlot1Eq, hNotSlot0Eq,
        hMeY0Eq, hMeY1Eq, hMeY2Eq, hMeY3Eq, hH4poEq, hH8nxEq, hHc8Eq, hHc16Eq,
        hHc24Eq, hH4nx8Eq, hH4NfEq, hH3UnEq, hH2UnEq, hH4s0Eq, hH4s4Eq,
        hHStFinEq, hP1MidEq, hGetC 28 (by decide)]
  rw [hAcc2Eq] at hRunAll
  rw [v2FnOps_113_size]
  exact hRunAll

end CashVM.WhirD13V2Cert
