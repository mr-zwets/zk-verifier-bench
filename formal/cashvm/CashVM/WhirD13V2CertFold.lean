import CashVM.HoareStep
import CashVM.WhirD13V2Spec
import CashVM.WhirD13V2CertEqMle

/-!
# CashVM.WhirD13V2CertFold

Direct zero-`sorry` Lean 4 bytecode certification of all **4 straight-line WHIR folding
functions** extracted directly from the exact shipped `9,528`-byte `whir-m1-d13-v2/code/blob1.hex`:

1. `10`  (`PAIRK`, 125 B, 44 ops, 0 calls) — 17B-slot Kronecker butterfly pair fold with
   `BIAS_LANE = 54·P²`, exact limb-bound progression `M ↦ 2M + 3P²` (for `M ≤ 54P²`), and exact
   `unpack17` equivalence to `WhirD13Spec.pairkSpec`.
2. `9`   (`QUAD_STEP`, 191 B, 97 ops, 0 calls) — fused Level 0+1 base-field 4-element butterfly
   from 32-byte chunk (`4 × u64le < P`), producing `PackedBound (4·P²)` (and `4·P² + 4·P`) and
   exact mathematical 2-level WHIR fold semantics.
3. `101` (`T0_FOLD4`, 345 B, 230 ops, 15 calls to `PAIRK`) — 4-level binary fold tree
   (`8 + 4 + 2 + 1 = 15` pairs, limb bounds `4P² → 11P² → 25P² → 53P² → 109P² < 2^135`).
4. `102` (`FOLD_T0_BASE_K6`, 370 B, 243 ops, calls `[6, 9, 40, 101]`) — complete 6-level
   64-element base-field WHIR leaf fold (`512 B → 16 × 32 B → 16 × QUAD_STEP → T0_FOLD4`) plus
   free `u = ybi^64 mod P`.

**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**, **ZERO warnings**.
-/

namespace CashVM.WhirD13V2Spec

open CashVM
open CashVM.WhirLayer2
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert

/-! ## 7. WHIR Tree-0 Folding Specifications (`fns 10, 9, 101, 102`) -/

/-- Per-lane subtraction bias `BIAS_LANE = 54·P²` for unreduced 4-level Kronecker folding. -/
def BIAS_LANE : Int := 54 * P * P

/-- Packed 3-lane bias `BIAS_PACKED = BIAS_LANE · (1 + B136 + B272)`. -/
def BIAS_PACKED : Int := BIAS_LANE + BIAS_LANE * B136 + BIAS_LANE * B272

/-- Packed Kronecker butterfly step `PAIRK` (`fn 10`):
    computes `mulCol17Pk (colsk r) (EF3.scale (EF3.sub (unpack17 v0) (unpack17 v1)) xi) + (v0 + v1)`. -/
def pairkSpec (r : EF3) (xi v0 v1 : Int) : Int :=
  mulCol17Pk (colsk r) (EF3.scale (EF3.sub (unpack17 v0) (unpack17 v1)) xi) + (v0 + v1)

/-- Read an unsigned 64-bit little-endian integer at byte offset `off`. -/
def readU64LE (bs : ByteArray) (off : Nat) : Int :=
  Int.ofNat (decodeNatLE (bs.extract off (off + 8)).data.toList)

/-- Packed 17B-slot Kronecker output of fused Level 0+1 base-field 4-element butterfly
    `QUAD_STEP` (`fn 9`) from 32-byte chunk `q = (a, b, c, d)` and negated-butterfly shifts `(s1, s2, s0)`. -/
def quadStepSpec (c0 c1 c01 : EF3) (s1 s2 s0 : Nat) (q : ByteArray) : Int :=
  let a := readU64LE q 0
  let b := readU64LE q 8
  let c := readU64LE q 16
  let d := readU64LE q 24
  let s01 := b + a
  let d01r0 := ((b - a + P) * Int.ofNat (2 ^ s0)) % P
  let s23 := d + c
  let d23r2 := ((d - c + P) * Int.ofNat (2 ^ s2)) % P
  let sd := d23r2 + d01r0
  let dd := ((d23r2 - d01r0 + P) * Int.ofNat (2 ^ s1)) % P
  let ds := ((s23 - s01 + 2 * P) * Int.ofNat (2 ^ s1)) % P
  ((s01 + s23) + ds * pack17 c1) + (dd * pack17 c01 + sd * pack17 c0)

/-- Pure `EF3` 2-level WHIR base-field fold with negated-shift rotations `rot_j = (-2^{s_j}) mod P`:
    - Level 0: `f0 = (a + b) + c0 · ((a - b) · rot0)`, `f1 = (c + d) + c0 · ((c - d) · rot2)`
    - Level 1: `(f0 + f1) + c1 · rot1 · (f0 - f1)`. -/
def quadStepMathEF3 (c0 c1 : EF3) (s1 s2 s0 : Nat) (a b c d : Int) : EF3 :=
  let rot0 := (P - Int.ofNat (2 ^ s0) % P) % P
  let rot2 := (P - Int.ofNat (2 ^ s2) % P) % P
  let rot1 := (P - Int.ofNat (2 ^ s1) % P) % P
  let f0 := EF3.addBase (EF3.scale c0 (((a - b + P) * rot0) % P)) (a + b)
  let f1 := EF3.addBase (EF3.scale c0 (((c - d + P) * rot2) % P)) (c + d)
  WhirD13Spec.pairkSpec f0 f1 c1 rot1

/-- Signed-shift `PAIRK` step: folds `(lo, hi)` using shift `s` and sign `neg`. -/
def pairkSigned (r : EF3) (ybi : Int) (s : Nat) (neg : Bool) (lo hi : Int) : Int :=
  let xi := if s == 0 then ybi else (ybi * Int.ofNat (2 ^ s)) % P
  if neg then pairkSpec r xi hi lo else pairkSpec r xi lo hi

/-- Shift-sign schedules for the 4 levels of `T0_FOLD4` (top-to-bottom stack order `m = pairs-1 .. 0`). -/
def t0Sched4 : List (Nat × Bool) :=
  [(60, false), (12, true), (84, true), (36, false), (24, false), (72, false), (48, true), (0, false)]

def t0Sched3 : List (Nat × Bool) :=
  [(24, false), (72, false), (48, true), (0, false)]

def t0Sched2 : List (Nat × Bool) :=
  [(48, true), (0, false)]

def t0Sched1 : List (Nat × Bool) :=
  [(0, false)]

/-- Fold one level of stacked packed values `[w_{2k-1}, w_{2k-2}, ..., w_1, w_0]`. -/
def foldLevelPacked (r : EF3) (ybi : Int) : List (Nat × Bool) → List Int → List Int
  | [], _ => []
  | (s, neg) :: sched, hi :: lo :: rest =>
    pairkSigned r ybi s neg lo hi :: foldLevelPacked r ybi sched rest
  | _, _ => []

/-- Pure `EF3` level fold matching `foldLevelPacked`. -/
def foldLevelEF3 (r : EF3) (ybi : Int) : List (Nat × Bool) → List EF3 → List EF3
  | [], _ => []
  | (s, neg) :: sched, hi :: lo :: rest =>
    let rot := if neg then (P - Int.ofNat (2 ^ s) % P) % P else Int.ofNat (2 ^ s) % P
    WhirD13Spec.pairkSpec lo hi r ((ybi * rot) % P) :: foldLevelEF3 r ybi sched rest
  | _, _ => []

/-- 4-level Kronecker butterfly fold tree `T0_FOLD4` (`fn 101`) on 16 packed values `[w15, ..., w0]`. -/
def t0Fold4Spec (a2 a3 a4 a5 : EF3) (ybi2 ybi3 ybi4 ybi5 : Int) (ws : List Int) : Int :=
  let l2 := foldLevelPacked a2 ybi2 t0Sched4 ws
  let l3 := foldLevelPacked a3 ybi3 t0Sched3 l2
  let l4 := foldLevelPacked a4 ybi4 t0Sched2 l3
  let l5 := foldLevelPacked a5 ybi5 t0Sched1 l4
  l5.headD 0

/-- Pure `EF3` 4-level butterfly fold matching `t0Fold4Spec`. -/
def t0Fold4EF3 (a2 a3 a4 a5 : EF3) (ybi2 ybi3 ybi4 ybi5 : Int) (es : List EF3) : EF3 :=
  let l2 := foldLevelEF3 a2 ybi2 t0Sched4 es
  let l3 := foldLevelEF3 a3 ybi3 t0Sched3 l2
  let l4 := foldLevelEF3 a4 ybi4 t0Sched2 l3
  let l5 := foldLevelEF3 a5 ybi5 t0Sched1 l4
  l5.headD EF3.zero

/-- Precomputed negated-butterfly shifts `(s1, s2, s0)` for the 16 fused Level 0+1 quads (`k = 15..0`). -/
def qshList : List (Nat × Nat × Nat) :=
  [ (78, 39, 87),   (126, 159, 15), (6, 3, 51),    (54, 123, 171),
    (42, 117, 165), (90, 45, 93),   (162, 81, 129), (18, 9, 57),
    (156, 78, 126), (12, 6, 54),    (84, 42, 90),   (132, 162, 18),
    (120, 156, 12), (168, 84, 132), (48, 120, 168), (96, 48, 96) ]

/-- Extract the 16 consecutive 32-byte chunks of a 512-byte leaf in stack order `[q15, ..., q0]`. -/
def leafQuadsRev (leaf : ByteArray) : List ByteArray :=
  (List.range 16).reverse.map (fun k => leaf.extract (32 * k) (32 * (k + 1)))

/-- Complete 6-level 64-element base-field WHIR leaf fold `FOLD_T0_BASE_K6` (`fn 102`),
    returning `(final_pk, u)` with `u = ybi^64 mod P`. -/
def foldT0BaseK6Spec (a0 a1 a2 a3 a4 a5 : EF3) (leaf : ByteArray) (ybi : Int) : Int × Int :=
  let ybi1 := (ybi * ybi) % P
  let ybi2 := (ybi1 * ybi1) % P
  let ybi3 := (ybi2 * ybi2) % P
  let ybi4 := (ybi3 * ybi3) % P
  let ybi5 := (ybi4 * ybi4) % P
  let u    := (ybi5 * ybi5) % P
  let c0   := EF3.scale a0 ybi
  let c1   := EF3.scale a1 ybi1
  let c01  := EF3.mul c0 c1
  let ws   := (qshList.zip (leafQuadsRev leaf)).map (fun ((s1, s2, s0), q) => quadStepSpec c0 c1 c01 s1 s2 s0 q)
  (t0Fold4Spec a2 a3 a4 a5 ybi2 ybi3 ybi4 ybi5 ws, u)

/-- Pure `EF3` 6-level 64-element WHIR base-field leaf fold matching `foldT0BaseK6Spec`. -/
def foldT0BaseK6EF3 (a0 a1 a2 a3 a4 a5 : EF3) (leaf : ByteArray) (ybi : Int) : EF3 :=
  let ybi1 := (ybi * ybi) % P
  let ybi2 := (ybi1 * ybi1) % P
  let ybi3 := (ybi2 * ybi2) % P
  let ybi4 := (ybi3 * ybi3) % P
  let ybi5 := (ybi4 * ybi4) % P
  let c0   := EF3.scale a0 ybi
  let c1   := EF3.scale a1 ybi1
  let es   := (qshList.zip (leafQuadsRev leaf)).map (fun ((s1, s2, s0), q) =>
    quadStepMathEF3 c0 c1 s1 s2 s0 (readU64LE q 0) (readU64LE q 8) (readU64LE q 16) (readU64LE q 24))
  t0Fold4EF3 a2 a3 a4 a5 ybi2 ybi3 ybi4 ybi5 es

end CashVM.WhirD13V2Spec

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

/-! ## Section 0: Shared Constants, Limb Bounds & Algebraic Correctness -/

private def biasPackedBytes : ByteArray :=
  ByteArray.mk #[
    0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35,
    0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35,
    0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35
  ]

private theorem encodeScriptNum_biasPacked : encodeScriptNum BIAS_PACKED = biasPackedBytes := by
  have hB : BIAS_PACKED = Int.ofNat 139441493351760558535566109714504551138972016242873558743426049049425112680796855163416775500200900969512384320009937092662 := by decide
  rw [hB]
  exact encodeScriptNum_of_pos_bytes _
    [0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35,
     0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35,
     0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35]
    biasPackedBytes (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem fitsNum_biasPacked : FitsNum BIAS_PACKED :=
  fitsNum_of_natAbs_lt BIAS_PACKED 52 (by decide) (by decide)

private theorem encodeScriptNum_u8_lo (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 127) :
    encodeScriptNum (Int.ofNat n) = ByteArray.mk #[UInt8.ofNat n] := by
  apply encodeScriptNum_of_pos_bytes n [UInt8.ofNat n] (ByteArray.mk #[UInt8.ofNat n])
  · exact List.cons_ne_nil _ _
  · simp only [List.getLast?_singleton, ne_eq, Option.some.injEq]
    intro heq
    have hval := congrArg UInt8.toNat heq
    simp [UInt8.toNat_ofNat] at hval; omega
  · simp [decodeNatLE, UInt8.toNat_ofNat]; omega
  · omega
  · simp only [attachSign, UInt8.toNat_ofNat, ge_iff_le]
    have hlt : ¬(128 ≤ n % 256) := by omega
    simp [hlt]

private theorem encodeScriptNum_u8_hi (n : Nat) (h1 : 128 ≤ n) (h2 : n ≤ 255) :
    encodeScriptNum (Int.ofNat n) = ByteArray.mk #[UInt8.ofNat n, 0x00] := by
  apply encodeScriptNum_of_pos_bytes n [UInt8.ofNat n] (ByteArray.mk #[UInt8.ofNat n, 0x00])
  · exact List.cons_ne_nil _ _
  · simp only [List.getLast?_singleton, ne_eq, Option.some.injEq]
    intro heq
    have hval := congrArg UInt8.toNat heq
    simp [UInt8.toNat_ofNat] at hval; omega
  · simp [decodeNatLE, UInt8.toNat_ofNat]; omega
  · omega
  · simp only [attachSign, UInt8.toNat_ofNat, ge_iff_le]
    have hge : 128 ≤ n % 256 := by omega
    simp [hge]

private theorem tmod_eq_emod_nonneg {a : Int} (ha : 0 ≤ a) : Int.tmod a P = a % P := by
  rw [Int.tmod_eq_emod, ite_eq_left (Or.inl ha)]; omega

private theorem mod_add_l (a b : Int) : (a % P + b) % P = (a + b) % P := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem mod_add_r (a b : Int) : (a + b % P) % P = (a + b) % P := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem mod_sub_l (a b : Int) : (a % P - b) % P = (a - b) % P := by
  rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]

private theorem mod_sub_r (a b : Int) : (a - b % P) % P = (a - b) % P := by
  rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]

private theorem mod_mul_l (a b : Int) : ((a % P) * b) % P = (a * b) % P := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem mod_mul_r (a b : Int) : (a * (b % P)) % P = (a * b) % P := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem emod_add_congr {a1 a2 b1 b2 : Int} (ha : a1 % P = a2 % P) (hb : b1 % P = b2 % P) :
    (a1 + b1) % P = (a2 + b2) % P := by
  rw [Int.add_emod, ha, hb, ← Int.add_emod]

private theorem emod_sub_congr {a1 a2 b1 b2 : Int} (ha : a1 % P = a2 % P) (hb : b1 % P = b2 % P) :
    (a1 - b1) % P = (a2 - b2) % P := by
  rw [Int.sub_emod, ha, hb, ← Int.sub_emod]

private theorem emod_mul_congr {a1 a2 b1 b2 : Int} (ha : a1 % P = a2 % P) (hb : b1 % P = b2 % P) :
    (a1 * b1) % P = (a2 * b2) % P := by
  rw [Int.mul_emod, ha, hb, ← Int.mul_emod]

private theorem emod_add_P (a : Int) : (a + P) % P = a % P := Int.add_emod_right a P

private theorem fitsNum_sub_bound {x y : Int} (hx0 : 0 ≤ x) (hx1 : x < 2 * P) (hy0 : 0 ≤ y) (hy1 : y < 2 * P) :
    FitsNum (x - y) := by
  apply fitsNum_of_natAbs_lt (x - y) 10 (by decide)
  have hP : 2 * P < (256 ^ 10 : Int) := by decide
  have h1 : -(256 ^ 10 : Int) < x - y := by omega
  have h2 : x - y < (256 ^ 10 : Int) := by omega
  omega

private theorem hnat_colsk_linear (B a0 a1 a2 u1 u2 y0 y1 y2 : Nat) :
    y2 * (u1 + u2 * B + a0 * (B * B)) + y1 * (u2 + a0 * B + a1 * (B * B)) + y0 * (a0 + a1 * B + a2 * (B * B)) =
    (y0 * a0 + y1 * u2 + y2 * u1) + B * ((y0 * a1 + y1 * a0 + y2 * u2) + B * (y0 * a2 + y1 * a1 + y2 * a0)) := by
  have h1 : ∀ a b c : Nat, a * (b * c) = c * (a * b) := fun a b c => by rw [← Nat.mul_assoc, Nat.mul_comm]
  have h2 : ∀ a b c : Nat, a * (b * (c * c)) = c * (c * (a * b)) := fun a b c => by
    rw [← Nat.mul_assoc, Nat.mul_comm _ (c * c), Nat.mul_assoc]
  simp only [Nat.mul_add]
  rw [h1 y2 u2 B, h2 y2 a0 B, h1 y1 a0 B, h2 y1 a1 B, h1 y0 a1 B, h2 y0 a2 B]
  generalize y0 * a0 = A0; generalize y1 * u2 = A1; generalize y2 * u1 = A2
  generalize B * (y0 * a1) = B0; generalize B * (y1 * a0) = B1; generalize B * (y2 * u2) = B2
  generalize B * (B * (y0 * a2)) = C0; generalize B * (B * (y1 * a1)) = C1; generalize B * (B * (y2 * a0)) = C2
  omega

private theorem hcast_colsk_linear (B a0 a1 a2 u1 u2 y0 y1 y2 : Nat) :
    Int.ofNat y2 * (Int.ofNat u1 + Int.ofNat u2 * Int.ofNat B + Int.ofNat a0 * Int.ofNat (B * B)) +
    Int.ofNat y1 * (Int.ofNat u2 + Int.ofNat a0 * Int.ofNat B + Int.ofNat a1 * Int.ofNat (B * B)) +
    Int.ofNat y0 * (Int.ofNat a0 + Int.ofNat a1 * Int.ofNat B + Int.ofNat a2 * Int.ofNat (B * B)) =
    Int.ofNat ((y0 * a0 + y1 * u2 + y2 * u1) + B * ((y0 * a1 + y1 * a0 + y2 * u2) + B * (y0 * a2 + y1 * a1 + y2 * a0))) := by
  rw [← hnat_colsk_linear B a0 a1 a2 u1 u2 y0 y1 y2]
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]

private theorem mulCol17Pk_packed (r e : EF3) (hr : r.canonical) (he : e.canonical) :
    let w1n := ((7 * r.c1) % P).toNat
    let w2n := ((7 * r.c2) % P).toNat
    let t0 := e.c0.toNat * r.c0.toNat + e.c1.toNat * w2n + e.c2.toNat * w1n
    let t1 := e.c0.toNat * r.c1.toNat + e.c1.toNat * r.c0.toNat + e.c2.toNat * w2n
    let t2 := e.c0.toNat * r.c2.toNat + e.c1.toNat * r.c1.toNat + e.c2.toNat * r.c0.toNat
    t0 < 3 * PNat ^ 2 ∧ t1 < 3 * PNat ^ 2 ∧ t2 < 3 * PNat ^ 2 ∧
    mulCol17Pk (colsk r) e = Int.ofNat (t0 + 256 ^ 17 * (t1 + 256 ^ 17 * t2)) ∧
    Int.ofNat t0 % P = (EF3.mul r e).c0 ∧
    Int.ofNat t1 % P = (EF3.mul r e).c1 ∧
    Int.ofNat t2 % P = (EF3.mul r e).c2 := by
  have hw1 : FpCanon ((7 * r.c1) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw2 : FpCanon ((7 * r.c2) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hml : ∀ u v : Nat, u < PNat → v < PNat → u * v < PNat ^ 2 := fun u v hu hv => by
    have h1 : u * v ≤ (PNat - 1) * v := Nat.mul_le_mul_right v (by omega)
    have h2 : (PNat - 1) * v ≤ (PNat - 1) * (PNat - 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (PNat - 1) * (PNat - 1) < PNat ^ 2 := by decide
    omega
  have hr0 := fpCanon_toNat_lt hr.1; have hr1 := fpCanon_toNat_lt hr.2.1; have hr2 := fpCanon_toNat_lt hr.2.2
  have he0 := fpCanon_toNat_lt he.1; have he1 := fpCanon_toNat_lt he.2.1; have he2 := fpCanon_toNat_lt he.2.2
  have h1n := fpCanon_toNat_lt hw1; have h2n := fpCanon_toNat_lt hw2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have a := hml _ _ he0 hr0; have b := hml _ _ he1 h2n; have c := hml _ _ he2 h1n; omega
  · have a := hml _ _ he0 hr1; have b := hml _ _ he1 hr0; have c := hml _ _ he2 h2n; omega
  · have a := hml _ _ he0 hr2; have b := hml _ _ he1 hr1; have c := hml _ _ he2 hr0; omega
  · have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
    unfold mulCol17Pk colsk; dsimp only
    rw [hB1, hB2]
    have hcomm : e.c0 * (r.c0 + r.c1 * Int.ofNat (256 ^ 17) + r.c2 * Int.ofNat (256 ^ 17 * 256 ^ 17)) +
        e.c1 * ((7 * r.c2) % P + r.c0 * Int.ofNat (256 ^ 17) + r.c1 * Int.ofNat (256 ^ 17 * 256 ^ 17)) +
        e.c2 * ((7 * r.c1) % P + (7 * r.c2) % P * Int.ofNat (256 ^ 17) + r.c0 * Int.ofNat (256 ^ 17 * 256 ^ 17)) =
        e.c2 * ((7 * r.c1) % P + (7 * r.c2) % P * Int.ofNat (256 ^ 17) + r.c0 * Int.ofNat (256 ^ 17 * 256 ^ 17)) +
        e.c1 * ((7 * r.c2) % P + r.c0 * Int.ofNat (256 ^ 17) + r.c1 * Int.ofNat (256 ^ 17 * 256 ^ 17)) +
        e.c0 * (r.c0 + r.c1 * Int.ofNat (256 ^ 17) + r.c2 * Int.ofNat (256 ^ 17 * 256 ^ 17)) := by omega
    rw [hcomm]
    generalize (256 ^ 17 : Nat) = B
    have h := hcast_colsk_linear B r.c0.toNat r.c1.toNat r.c2.toNat
      ((7 * r.c1) % P).toNat ((7 * r.c2) % P).toNat e.c0.toNat e.c1.toNat e.c2.toNat
    conv at h => lhs; rw [ofNat_toNat_eq he.1.1, ofNat_toNat_eq he.2.1.1, ofNat_toNat_eq he.2.2.1,
      ofNat_toNat_eq hw1.1, ofNat_toNat_eq hw2.1,
      ofNat_toNat_eq hr.1.1, ofNat_toNat_eq hr.2.1.1, ofNat_toNat_eq hr.2.2.1]
    exact h
  · unfold EF3.mul; dsimp only
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
    rw [Int.toNat_of_nonneg he.1.1, Int.toNat_of_nonneg he.2.1.1, Int.toNat_of_nonneg he.2.2.1,
        Int.toNat_of_nonneg hr.1.1, Int.toNat_of_nonneg hw1.1, Int.toNat_of_nonneg hw2.1]
    have hm : ∀ u v : Int, (u * ((7 * v) % P)) % P = (7 * (v * u)) % P := fun u v => by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; congr 1; rw [Int.mul_comm u, Int.mul_assoc]
    rw [Int.add_emod, Int.add_emod (e.c0 * r.c0), hm, hm]
    conv => rhs; rw [Int.mul_add, Int.add_emod, Int.add_emod (7 * _)]
    have h3 : ∀ a b c : Int, ((a % P + b % P) % P + c % P) % P = (a + (c + b)) % P := fun a b c => by
      have h1 := emod_add_congr (Int.emod_emod (a % P + b % P) P) (Int.emod_emod c P)
      have h2 := emod_add_congr (Int.emod_emod a P) (Int.emod_emod b P)
      have h3' := emod_add_congr h2 (rfl : c % P = c % P)
      rw [h1, h3']; congr 1; omega
    have hrhs : (r.c0 * e.c0 % P + (7 * (r.c1 * e.c2) % P + 7 * (r.c2 * e.c1) % P) % P) % P =
                (r.c0 * e.c0 + (7 * (r.c1 * e.c2) + 7 * (r.c2 * e.c1))) % P := by
      have h1 := emod_add_congr (Int.emod_emod (7 * (r.c1 * e.c2)) P) (Int.emod_emod (7 * (r.c2 * e.c1)) P)
      exact emod_add_congr (Int.emod_emod _ P) (by rw [Int.emod_emod, h1])
    rw [h3, hrhs]; congr 1; rw [Int.mul_comm e.c0 r.c0]
  · unfold EF3.mul; dsimp only
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
    rw [Int.toNat_of_nonneg he.1.1, Int.toNat_of_nonneg he.2.1.1, Int.toNat_of_nonneg he.2.2.1,
        Int.toNat_of_nonneg hr.1.1, Int.toNat_of_nonneg hr.2.1.1, Int.toNat_of_nonneg hw2.1]
    have hm : (e.c2 * ((7 * r.c2) % P)) % P = (7 * (r.c2 * e.c2)) % P := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; congr 1; rw [Int.mul_comm e.c2, Int.mul_assoc]
    rw [Int.add_emod, hm, ← Int.add_emod]; congr 1
    rw [Int.mul_comm e.c0 r.c1, Int.mul_comm e.c1 r.c0]; omega
  · unfold EF3.mul; dsimp only
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
    rw [Int.toNat_of_nonneg he.1.1, Int.toNat_of_nonneg he.2.1.1, Int.toNat_of_nonneg he.2.2.1,
        Int.toNat_of_nonneg hr.1.1, Int.toNat_of_nonneg hr.2.1.1, Int.toNat_of_nonneg hr.2.2.1]
    congr 1; rw [Int.mul_comm e.c0 r.c2, Int.mul_comm e.c1 r.c1, Int.mul_comm e.c2 r.c0]; omega

private theorem packedBound_add {M1 M2 : Nat} {v1 v2 : Int}
    (h1 : PackedBound M1 v1) (h2 : PackedBound M2 v2) :
    PackedBound (M1 + M2) (v1 + v2) := by
  rcases h1 with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  rcases h2 with ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  refine ⟨a0 + b0, a1 + b1, a2 + b2, by omega, by omega, by omega, ?_⟩
  have hnat : ∀ B : Nat, (a0 + B * (a1 + B * a2)) + (b0 + B * (b1 + B * b2)) =
      (a0 + b0) + B * ((a1 + b1) + B * (a2 + b2)) := fun B => by
    simp only [Nat.mul_add]; omega
  have hcast := congrArg Int.ofNat (hnat (256 ^ 17))
  simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hcast ⊢; exact hcast

theorem pairkSpec_packedBound {M : Nat} {r : EF3} {xi v0 v1 : Int}
    (hr : r.canonical) (hv0 : PackedBound M v0) (hv1 : PackedBound M v1) :
    PackedBound (2 * M + 3 * PNat ^ 2) (WhirD13V2Spec.pairkSpec r xi v0 v1) := by
  let e := EF3.scale (EF3.sub (unpack17 v0) (unpack17 v1)) xi
  have he : e.canonical := ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have ⟨ht0, ht1, ht2, hmEq, _, _, _⟩ := mulCol17Pk_packed r e hr he
  have hmulB : PackedBound (3 * PNat ^ 2) (mulCol17Pk (colsk r) e) := ⟨_, _, _, ht0, ht1, ht2, hmEq⟩
  have hsumB : PackedBound (2 * M) (v0 + v1) := packedBound_mono (by omega) (packedBound_add hv0 hv1)
  exact packedBound_mono (by omega) (packedBound_add hmulB hsumB)

theorem unpack17_pairkSpec {M : Nat} {r : EF3} {xi v0 v1 : Int}
    (hr : r.canonical) (hM : M ≤ 54 * PNat ^ 2) (hv0 : PackedBound M v0) (hv1 : PackedBound M v1) :
    unpack17 (WhirD13V2Spec.pairkSpec r xi v0 v1) =
      WhirD13Spec.pairkSpec (unpack17 v0) (unpack17 v1) r xi := by
  let e := EF3.scale (EF3.sub (unpack17 v0) (unpack17 v1)) xi
  have he : e.canonical := ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have ⟨ht0, ht1, ht2, hmEq, hm0, hm1, hm2⟩ := mulCol17Pk_packed r e hr he
  rcases hv0 with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  rcases hv1 with ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩
  have h111lt : 2 * (54 * PNat ^ 2) + 3 * PNat ^ 2 < 256 ^ 17 := by decide
  have h54lt : 54 * PNat ^ 2 < 256 ^ 17 := by decide
  have hu0 := unpack17_of_packed (by omega : x0 < 256 ^ 17) (by omega : x1 < 256 ^ 17) (by omega : x2 < 256 ^ 17)
  have hu1 := unpack17_of_packed (by omega : y0 < 256 ^ 17) (by omega : y1 < 256 ^ 17) (by omega : y2 < 256 ^ 17)
  let t0 := e.c0.toNat * r.c0.toNat + e.c1.toNat * ((7 * r.c2) % P).toNat + e.c2.toNat * ((7 * r.c1) % P).toNat
  let t1 := e.c0.toNat * r.c1.toNat + e.c1.toNat * r.c0.toNat + e.c2.toNat * ((7 * r.c2) % P).toNat
  let t2 := e.c0.toNat * r.c2.toNat + e.c1.toNat * r.c1.toNat + e.c2.toNat * r.c0.toNat
  have hsum : WhirD13V2Spec.pairkSpec r xi
      (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)))
      (Int.ofNat (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2))) =
      Int.ofNat ((t0 + (x0 + y0)) + 256 ^ 17 * ((t1 + (x1 + y1)) + 256 ^ 17 * (t2 + (x2 + y2)))) := by
    unfold WhirD13V2Spec.pairkSpec; change mulCol17Pk (colsk r) e + _ = _
    rw [hmEq]
    have hnat : ∀ B : Nat, (t0 + B * (t1 + B * t2)) + ((x0 + B * (x1 + B * x2)) + (y0 + B * (y1 + B * y2))) =
        (t0 + (x0 + y0)) + B * ((t1 + (x1 + y1)) + B * (t2 + (x2 + y2))) := fun B => by
      simp only [Nat.mul_add]; omega
    have hc := congrArg Int.ofNat (hnat (256 ^ 17))
    simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hc ⊢; exact hc
  rw [hsum, unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold WhirD13Spec.pairkSpec EF3.add fAdd
  rw [hu0, hu1]; dsimp only
  have hlane : ∀ (t x y : Nat) (mI : Int),
      Int.ofNat t % P = mI →
      Int.ofNat (t + (x + y)) % P = ((Int.ofNat x % P + Int.ofNat y % P) % P + mI) % P := fun t x y mI hmI => by
    rw [← hmI]
    have hxy := emod_add_congr (Int.emod_emod (Int.ofNat x) P) (Int.emod_emod (Int.ofNat y) P)
    have hall := emod_add_congr (by rw [Int.emod_emod, hxy] : (Int.ofNat x % P + Int.ofNat y % P) % P % P = (Int.ofNat x + Int.ofNat y) % P) (Int.emod_emod (Int.ofNat t) P)
    rw [hall]
    simp only [Int.ofNat_eq_natCast, Int.natCast_add]; congr 1; omega
  have hc0 := hlane t0 x0 y0 (EF3.mul r e).c0 hm0
  have hc1 := hlane t1 x1 y1 (EF3.mul r e).c1 hm1
  have hc2 := hlane t2 x2 y2 (EF3.mul r e).c2 hm2
  have heEq : EF3.scale (EF3.sub ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
      ⟨Int.ofNat y0 % P, Int.ofNat y1 % P, Int.ofNat y2 % P⟩) xi = e := by
    dsimp only [e]; rw [hu0, hu1]
  rw [heEq, hc0, hc1, hc2]

private theorem quadStep_limb_lt {s a b c d1 d2 d3 : Nat}
    (hs : s ≤ 4 * (PNat - 1)) (hd1 : d1 < PNat) (hd2 : d2 < PNat) (hd3 : d3 ≤ 2 * (PNat - 1))
    (ha : a < PNat) (hb : b < PNat) (hc : c < PNat) :
    s + d1 * a + d2 * b + d3 * c < 4 * PNat ^ 2 := by
  have p1 : d1 * a ≤ (PNat - 1) * (PNat - 1) := Nat.mul_le_mul (by omega) (by omega)
  have p2 : d2 * b ≤ (PNat - 1) * (PNat - 1) := Nat.mul_le_mul (by omega) (by omega)
  have p3 : d3 * c ≤ 2 * (PNat - 1) * (PNat - 1) := Nat.mul_le_mul hd3 (by omega)
  have h4 : 4 * (PNat - 1) + 4 * ((PNat - 1) * (PNat - 1)) < 4 * PNat ^ 2 := by decide
  have h2m : 2 * (PNat - 1) * (PNat - 1) = 2 * ((PNat - 1) * (PNat - 1)) := by rw [Nat.mul_assoc]
  omega

theorem quadStepSpec_packedBound (c0 c1 c01 : EF3) (s1 s2 s0 : Nat) (q : ByteArray)
    (hc0 : c0.canonical) (hc1 : c1.canonical) (hc01 : c01.canonical)
    (ha : FpCanon (readU64LE q 0)) (hb : FpCanon (readU64LE q 8))
    (hc : FpCanon (readU64LE q 16)) (hd : FpCanon (readU64LE q 24)) :
    PackedBound (4 * PNat ^ 2) (WhirD13V2Spec.quadStepSpec c0 c1 c01 s1 s2 s0 q) := by
  unfold WhirD13V2Spec.quadStepSpec; dsimp only
  let a := readU64LE q 0; let b := readU64LE q 8
  let c := readU64LE q 16; let d := readU64LE q 24
  let s01 := b + a
  let d01r0 := ((b - a + P) * Int.ofNat (2 ^ s0)) % P
  let s23 := d + c
  let d23r2 := ((d - c + P) * Int.ofNat (2 ^ s2)) % P
  let sd := d23r2 + d01r0
  let dd := ((d23r2 - d01r0 + P) * Int.ofNat (2 ^ s1)) % P
  let ds := ((s23 - s01 + 2 * P) * Int.ofNat (2 ^ s1)) % P
  have hd01 : FpCanon d01r0 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hd23 : FpCanon d23r2 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hdd : FpCanon dd := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hds : FpCanon ds := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hs_nn : 0 ≤ s01 + s23 := by dsimp [s01, s23]; have := ha.1; have := hb.1; have := hc.1; have := hd.1; omega
  have hsd_nn : 0 ≤ sd := Int.add_nonneg hd23.1 hd01.1
  have hs_le : (s01 + s23).toNat ≤ 4 * (PNat - 1) := by
    have h1 := fpCanon_toNat_lt ha; have h2 := fpCanon_toNat_lt hb
    have h3 := fpCanon_toNat_lt hc; have h4 := fpCanon_toNat_lt hd
    have heq : Int.ofNat (s01 + s23).toNat = Int.ofNat (b.toNat + a.toNat + (d.toNat + c.toNat)) := by
      rw [ofNat_toNat_eq hs_nn]
      simp only [Int.ofNat_eq_natCast, Int.natCast_add]
      rw [Int.toNat_of_nonneg ha.1, Int.toNat_of_nonneg hb.1, Int.toNat_of_nonneg hc.1, Int.toNat_of_nonneg hd.1]
    have hnatEq := Int.ofNat.inj heq
    omega
  have hsd_le : sd.toNat ≤ 2 * (PNat - 1) := by
    have h1 := fpCanon_toNat_lt hd23; have h2 := fpCanon_toNat_lt hd01
    have heq : Int.ofNat sd.toNat = Int.ofNat (d23r2.toNat + d01r0.toNat) := by
      rw [ofNat_toNat_eq hsd_nn]
      simp only [Int.ofNat_eq_natCast, Int.natCast_add]
      rw [Int.toNat_of_nonneg hd23.1, Int.toNat_of_nonneg hd01.1]
    have hnatEq := Int.ofNat.inj heq
    omega
  let l0 := (s01 + s23).toNat + ds.toNat * c1.c0.toNat + dd.toNat * c01.c0.toNat + sd.toNat * c0.c0.toNat
  let l1 := ds.toNat * c1.c1.toNat + dd.toNat * c01.c1.toNat + sd.toNat * c0.c1.toNat
  let l2 := ds.toNat * c1.c2.toNat + dd.toNat * c01.c2.toNat + sd.toNat * c0.c2.toNat
  refine ⟨l0, l1, l2,
    quadStep_limb_lt hs_le (fpCanon_toNat_lt hds) (fpCanon_toNat_lt hdd) hsd_le (fpCanon_toNat_lt hc1.1) (fpCanon_toNat_lt hc01.1) (fpCanon_toNat_lt hc0.1),
    by simpa using quadStep_limb_lt (s := 0) (by decide) (fpCanon_toNat_lt hds) (fpCanon_toNat_lt hdd) hsd_le (fpCanon_toNat_lt hc1.2.1) (fpCanon_toNat_lt hc01.2.1) (fpCanon_toNat_lt hc0.2.1),
    by simpa using quadStep_limb_lt (s := 0) (by decide) (fpCanon_toNat_lt hds) (fpCanon_toNat_lt hdd) hsd_le (fpCanon_toNat_lt hc1.2.2) (fpCanon_toNat_lt hc01.2.2) (fpCanon_toNat_lt hc0.2.2), ?_⟩
  change ((s01 + s23) + ds * pack17 c1) + (dd * pack17 c01 + sd * pack17 c0) = _
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  unfold pack17; rw [hB1, hB2]
  rw [← ofNat_toNat_eq hs_nn, ← ofNat_toNat_eq hds.1, ← ofNat_toNat_eq hdd.1, ← ofNat_toNat_eq hsd_nn,
      ← ofNat_toNat_eq hc1.1.1, ← ofNat_toNat_eq hc1.2.1.1, ← ofNat_toNat_eq hc1.2.2.1,
      ← ofNat_toNat_eq hc01.1.1, ← ofNat_toNat_eq hc01.2.1.1, ← ofNat_toNat_eq hc01.2.2.1,
      ← ofNat_toNat_eq hc0.1.1, ← ofNat_toNat_eq hc0.2.1.1, ← ofNat_toNat_eq hc0.2.2.1]
  generalize (256 ^ 17 : Nat) = B
  have hnat : ∀ (S u1 u2 u3 a0 a1 a2 b0 b1 b2 e0 e1 e2 : Nat),
      (S + u1 * (a0 + a1 * B + a2 * (B * B))) +
      (u2 * (b0 + b1 * B + b2 * (B * B)) + u3 * (e0 + e1 * B + e2 * (B * B))) =
      (S + u1 * a0 + u2 * b0 + u3 * e0) +
      B * ((u1 * a1 + u2 * b1 + u3 * e1) + B * (u1 * a2 + u2 * b2 + u3 * e2)) := by
    intro S u1 u2 u3 a0 a1 a2 b0 b1 b2 e0 e1 e2
    have m1 : ∀ x y : Nat, x * (y * B) = B * (x * y) := fun x y => by rw [← Nat.mul_assoc, Nat.mul_comm]
    have m2 : ∀ x y : Nat, x * (y * (B * B)) = B * (B * (x * y)) := fun x y => by
      rw [← Nat.mul_assoc, Nat.mul_comm _ (B * B), Nat.mul_assoc]
    simp only [Nat.mul_add]
    rw [m1 u1 a1, m2 u1 a2, m1 u2 b1, m2 u2 b2, m1 u3 e1, m2 u3 e2]
    generalize u1 * a0 = X0; generalize u2 * b0 = X1; generalize u3 * e0 = X2
    generalize B * (u1 * a1) = Y0; generalize B * (u2 * b1) = Y1; generalize B * (u3 * e1) = Y2
    generalize B * (B * (u1 * a2)) = Z0; generalize B * (B * (u2 * b2)) = Z1; generalize B * (B * (u3 * e2)) = Z2
    omega
  have hc := congrArg Int.ofNat (hnat (s01 + s23).toNat ds.toNat dd.toNat sd.toNat
    c1.c0.toNat c1.c1.toNat c1.c2.toNat c01.c0.toNat c01.c1.toNat c01.c2.toNat
    c0.c0.toNat c0.c1.toNat c0.c2.toNat)
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hc ⊢
  exact hc

private theorem neg_shift_diff_mod (x y : Int) (s : Nat) (k : Int) :
    ((y - x + k * P) * Int.ofNat (2 ^ s)) % P =
    ((x - y + P) * ((P - Int.ofNat (2 ^ s) % P) % P)) % P := by
  have h1 : ((y - x + k * P) * Int.ofNat (2 ^ s)) % P = ((y - x) * Int.ofNat (2 ^ s)) % P := by
    rw [Int.add_mul, Int.mul_assoc k P, Int.mul_comm P, ← Int.mul_assoc, Int.add_mul_emod_self_right]
  have h2 : ((x - y + P) * ((P - Int.ofNat (2 ^ s) % P) % P)) % P =
            ((x - y) * (-Int.ofNat (2 ^ s))) % P := by
    rw [Int.mul_emod, Int.add_emod_right, Int.emod_emod]
    have hneg : (P - Int.ofNat (2 ^ s) % P) % P = (-Int.ofNat (2 ^ s)) % P := by
      have : P - Int.ofNat (2 ^ s) % P = -(Int.ofNat (2 ^ s) % P) + P := by omega
      rw [this, Int.add_emod_right]
      have hdiv := Int.mul_ediv_add_emod (Int.ofNat (2 ^ s)) P
      have hsub : -Int.ofNat (2 ^ s) = -(Int.ofNat (2 ^ s) % P) + (-(Int.ofNat (2 ^ s) / P)) * P := by
        rw [Int.neg_mul, Int.mul_comm P] at *; omega
      rw [hsub, Int.add_mul_emod_self_right]
    rw [hneg, ← Int.mul_emod]
  rw [h1, h2]; congr 1
  rw [Int.mul_neg, ← Int.neg_mul]; congr 1; omega

private theorem quadStep_lanes_mod (c0 c1 : EF3) (a b c d d0 d2 rot1 : Int) :
    let c01 := EF3.mul c0 c1
    let sd := d2 + d0
    let dd := ((d0 - d2 + P) * rot1) % P
    let ds := (((a + b) - (c + d) + P) * rot1) % P
    let f0 := EF3.addBase (EF3.scale c0 d0) (a + b)
    let f1 := EF3.addBase (EF3.scale c0 d2) (c + d)
    (⟨((b + a + (d + c)) + ds * c1.c0 + dd * c01.c0 + sd * c0.c0) % P,
      (ds * c1.c1 + dd * c01.c1 + sd * c0.c1) % P,
      (ds * c1.c2 + dd * c01.c2 + sd * c0.c2) % P⟩ : EF3) =
    WhirD13Spec.pairkSpec f0 f1 c1 rot1 := by
  dsimp only
  unfold WhirD13Spec.pairkSpec EF3.add EF3.sub EF3.mul EF3.scale EF3.addBase fAdd fSub fMul
  dsimp only
  have hdsM : (((a + b - (c + d) + P) * rot1) % P) % P = ((a + b - (c + d)) * rot1) % P := by
    rw [Int.emod_emod]; exact emod_mul_congr (emod_add_P _) rfl
  have hddM : (((d0 - d2 + P) * rot1) % P) % P = ((d0 - d2) * rot1) % P := by
    rw [Int.emod_emod]; exact emod_mul_congr (emod_add_P _) rfl
  have hf00 : (c0.c0 * d0 % P + (a + b)) % P = (c0.c0 * d0 + (a + b)) % P :=
    emod_add_congr (Int.emod_emod _ P) rfl
  have hf10 : (c0.c0 * d2 % P + (c + d)) % P = (c0.c0 * d2 + (c + d)) % P :=
    emod_add_congr (Int.emod_emod _ P) rfl
  have hsub0 : (((c0.c0 * d0 % P + (a + b)) % P - (c0.c0 * d2 % P + (c + d)) % P + P) % P * rot1) % P =
               ((c0.c0 * d0 + (a + b) - (c0.c0 * d2 + (c + d))) * rot1) % P := by
    apply emod_mul_congr _ rfl
    rw [Int.emod_emod, emod_add_P]
    exact emod_sub_congr (by rw [Int.emod_emod, hf00]) (by rw [Int.emod_emod, hf10])
  have hsubE : ∀ x : Int, ((x * d0 % P % P - x * d2 % P % P + P) % P * rot1) % P =
               ((x * d0 - x * d2) * rot1) % P := fun x => by
    apply emod_mul_congr _ rfl
    rw [Int.emod_emod, emod_add_P]
    exact emod_sub_congr (by rw [Int.emod_emod, Int.emod_emod]) (by rw [Int.emod_emod, Int.emod_emod])
  have e1 : c0.c0 * d0 + (a + b) - (c0.c0 * d2 + (c + d)) = (a + b - (c + d)) + c0.c0 * (d0 - d2) := by
    rw [Int.mul_sub]; omega
  have e2 : c0.c1 * d0 - c0.c1 * d2 = c0.c1 * (d0 - d2) := by rw [Int.mul_sub]
  have e3 : c0.c2 * d0 - c0.c2 * d2 = c0.c2 * (d0 - d2) := by rw [Int.mul_sub]
  have hre : ∀ x y z : Int, x * (y * (d0 - d2) * z) = (d0 - d2) * z * (y * x) := fun x y z => by
    rw [Int.mul_comm x, Int.mul_assoc y, Int.mul_comm y, Int.mul_assoc, Int.mul_comm y]
  have h7m : ∀ x y : Int, x * (7 * y) = 7 * (x * y) := fun x y => by
    rw [← Int.mul_assoc, Int.mul_comm x 7, Int.mul_assoc]
  congr 1
  · -- Lane 0
    have hL : (b + a + (d + c) + ((a + b - (c + d) + P) * rot1 % P) * c1.c0 +
        ((d0 - d2 + P) * rot1 % P) * ((c0.c0 * c1.c0 + 7 * (c0.c1 * c1.c2 + c0.c2 * c1.c1)) % P) +
        (d2 + d0) * c0.c0) % P =
        (b + a + (d + c) + ((a + b - (c + d)) * rot1) * c1.c0 +
        ((d0 - d2) * rot1) * (c0.c0 * c1.c0 + 7 * (c0.c1 * c1.c2 + c0.c2 * c1.c1)) +
        (d2 + d0) * c0.c0) % P :=
      emod_add_congr (emod_add_congr (emod_add_congr rfl (emod_mul_congr hdsM rfl))
        (emod_mul_congr hddM (Int.emod_emod _ P))) rfl
    have hR : (((c0.c0 * d0 % P + (a + b)) % P + (c0.c0 * d2 % P + (c + d)) % P) % P +
        (c1.c0 * (((c0.c0 * d0 % P + (a + b)) % P - (c0.c0 * d2 % P + (c + d)) % P + P) % P * rot1 % P) +
         7 * (c1.c1 * ((c0.c2 * d0 % P % P - c0.c2 * d2 % P % P + P) % P * rot1 % P) +
              c1.c2 * ((c0.c1 * d0 % P % P - c0.c1 * d2 % P % P + P) % P * rot1 % P))) % P) % P =
        (c0.c0 * d0 + (a + b) + (c0.c0 * d2 + (c + d)) +
        (c1.c0 * ((c0.c0 * d0 + (a + b) - (c0.c0 * d2 + (c + d))) * rot1) +
         7 * (c1.c1 * ((c0.c2 * d0 - c0.c2 * d2) * rot1) +
              c1.c2 * ((c0.c1 * d0 - c0.c1 * d2) * rot1)))) % P := by
      apply emod_add_congr
      · rw [Int.emod_emod]; exact emod_add_congr (by rw [Int.emod_emod, hf00]) (by rw [Int.emod_emod, hf10])
      · rw [Int.emod_emod]
        apply emod_add_congr (emod_mul_congr rfl (by rw [Int.emod_emod, hsub0]))
        apply emod_mul_congr rfl
        exact emod_add_congr (emod_mul_congr rfl (by rw [Int.emod_emod, hsubE c0.c2]))
          (emod_mul_congr rfl (by rw [Int.emod_emod, hsubE c0.c1]))
    rw [hL, hR]; congr 1
    rw [e1, e2, e3, Int.add_mul (a + b - (c + d)), Int.mul_add c1.c0,
        hre c1.c0 c0.c0 rot1, hre c1.c1 c0.c2 rot1, hre c1.c2 c0.c1 rot1]
    have p0 : (d2 + d0) * c0.c0 = c0.c0 * d0 + c0.c0 * d2 := by rw [Int.add_mul, Int.mul_comm d2, Int.mul_comm d0]; omega
    have p1 : c1.c0 * ((a + b - (c + d)) * rot1) = (a + b - (c + d)) * rot1 * c1.c0 := Int.mul_comm _ _
    have p5 : ∀ K : Int, K * (c0.c0 * c1.c0 + 7 * (c0.c1 * c1.c2 + c0.c2 * c1.c1)) =
              K * (c0.c0 * c1.c0) + 7 * (K * (c0.c1 * c1.c2)) + 7 * (K * (c0.c2 * c1.c1)) := fun K => by
      rw [Int.mul_add K, h7m K, Int.mul_add K, Int.mul_add 7]; omega
    rw [p0, p1, p5 ((d0 - d2) * rot1), Int.mul_add 7]; omega
  · -- Lane 1
    have hL : (((a + b - (c + d) + P) * rot1 % P) * c1.c1 +
        ((d0 - d2 + P) * rot1 % P) * ((c0.c0 * c1.c1 + c0.c1 * c1.c0 + 7 * (c0.c2 * c1.c2)) % P) +
        (d2 + d0) * c0.c1) % P =
        (((a + b - (c + d)) * rot1) * c1.c1 +
        ((d0 - d2) * rot1) * (c0.c0 * c1.c1 + c0.c1 * c1.c0 + 7 * (c0.c2 * c1.c2)) +
        (d2 + d0) * c0.c1) % P :=
      emod_add_congr (emod_add_congr (emod_mul_congr hdsM rfl)
        (emod_mul_congr hddM (Int.emod_emod _ P))) rfl
    have hR : ((c0.c1 * d0 % P % P + c0.c1 * d2 % P % P) % P +
        (c1.c0 * ((c0.c1 * d0 % P % P - c0.c1 * d2 % P % P + P) % P * rot1 % P) +
         c1.c1 * (((c0.c0 * d0 % P + (a + b)) % P - (c0.c0 * d2 % P + (c + d)) % P + P) % P * rot1 % P) +
         7 * (c1.c2 * ((c0.c2 * d0 % P % P - c0.c2 * d2 % P % P + P) % P * rot1 % P))) % P) % P =
        (c0.c1 * d0 + c0.c1 * d2 +
        (c1.c0 * ((c0.c1 * d0 - c0.c1 * d2) * rot1) +
         c1.c1 * ((c0.c0 * d0 + (a + b) - (c0.c0 * d2 + (c + d))) * rot1) +
         7 * (c1.c2 * ((c0.c2 * d0 - c0.c2 * d2) * rot1)))) % P := by
      apply emod_add_congr
      · rw [Int.emod_emod]; exact emod_add_congr (by rw [Int.emod_emod, Int.emod_emod]) (by rw [Int.emod_emod, Int.emod_emod])
      · rw [Int.emod_emod]
        apply emod_add_congr
        · exact emod_add_congr (emod_mul_congr rfl (by rw [Int.emod_emod, hsubE c0.c1]))
            (emod_mul_congr rfl (by rw [Int.emod_emod, hsub0]))
        · exact emod_mul_congr rfl (emod_mul_congr rfl (by rw [Int.emod_emod, hsubE c0.c2]))
    rw [hL, hR]; congr 1
    rw [e1, e2, e3, Int.add_mul (a + b - (c + d)), Int.mul_add c1.c1,
        hre c1.c1 c0.c0 rot1, hre c1.c0 c0.c1 rot1, hre c1.c2 c0.c2 rot1]
    have p0 : c0.c1 * d0 + c0.c1 * d2 = (d2 + d0) * c0.c1 := by rw [← Int.mul_add, Int.mul_comm, Int.add_comm]
    have p1 : c1.c1 * ((a + b - (c + d)) * rot1) = (a + b - (c + d)) * rot1 * c1.c1 := Int.mul_comm _ _
    have p5 : ∀ K : Int, K * (c0.c0 * c1.c1 + c0.c1 * c1.c0 + 7 * (c0.c2 * c1.c2)) =
              K * (c0.c0 * c1.c1) + K * (c0.c1 * c1.c0) + 7 * (K * (c0.c2 * c1.c2)) := fun K => by
      rw [Int.mul_add K, Int.mul_add K, h7m K]
    rw [p0, p1, p5 ((d0 - d2) * rot1)]; omega
  · -- Lane 2
    have hL : (((a + b - (c + d) + P) * rot1 % P) * c1.c2 +
        ((d0 - d2 + P) * rot1 % P) * ((c0.c0 * c1.c2 + c0.c1 * c1.c1 + c0.c2 * c1.c0) % P) +
        (d2 + d0) * c0.c2) % P =
        (((a + b - (c + d)) * rot1) * c1.c2 +
        ((d0 - d2) * rot1) * (c0.c0 * c1.c2 + c0.c1 * c1.c1 + c0.c2 * c1.c0) +
        (d2 + d0) * c0.c2) % P :=
      emod_add_congr (emod_add_congr (emod_mul_congr hdsM rfl)
        (emod_mul_congr hddM (Int.emod_emod _ P))) rfl
    have hR : ((c0.c2 * d0 % P % P + c0.c2 * d2 % P % P) % P +
        (c1.c0 * ((c0.c2 * d0 % P % P - c0.c2 * d2 % P % P + P) % P * rot1 % P) +
         c1.c1 * ((c0.c1 * d0 % P % P - c0.c1 * d2 % P % P + P) % P * rot1 % P) +
         c1.c2 * (((c0.c0 * d0 % P + (a + b)) % P - (c0.c0 * d2 % P + (c + d)) % P + P) % P * rot1 % P)) % P) % P =
        (c0.c2 * d0 + c0.c2 * d2 +
        (c1.c0 * ((c0.c2 * d0 - c0.c2 * d2) * rot1) +
         c1.c1 * ((c0.c1 * d0 - c0.c1 * d2) * rot1) +
         c1.c2 * ((c0.c0 * d0 + (a + b) - (c0.c0 * d2 + (c + d))) * rot1))) % P := by
      apply emod_add_congr
      · rw [Int.emod_emod]; exact emod_add_congr (by rw [Int.emod_emod, Int.emod_emod]) (by rw [Int.emod_emod, Int.emod_emod])
      · rw [Int.emod_emod]
        apply emod_add_congr
        · exact emod_add_congr (emod_mul_congr rfl (by rw [Int.emod_emod, hsubE c0.c2]))
            (emod_mul_congr rfl (by rw [Int.emod_emod, hsubE c0.c1]))
        · exact emod_mul_congr rfl (by rw [Int.emod_emod, hsub0])
    rw [hL, hR]; congr 1
    rw [e1, e2, e3, Int.add_mul (a + b - (c + d)), Int.mul_add c1.c2,
        hre c1.c2 c0.c0 rot1, hre c1.c1 c0.c1 rot1, hre c1.c0 c0.c2 rot1]
    have p0 : c0.c2 * d0 + c0.c2 * d2 = (d2 + d0) * c0.c2 := by rw [← Int.mul_add, Int.mul_comm, Int.add_comm]
    have p1 : c1.c2 * ((a + b - (c + d)) * rot1) = (a + b - (c + d)) * rot1 * c1.c2 := Int.mul_comm _ _
    have p5 : ∀ K : Int, K * (c0.c0 * c1.c2 + c0.c1 * c1.c1 + c0.c2 * c1.c0) =
              K * (c0.c0 * c1.c2) + K * (c0.c1 * c1.c1) + K * (c0.c2 * c1.c0) := fun K => by
      rw [Int.mul_add K, Int.mul_add K]
    rw [p0, p1, p5 ((d0 - d2) * rot1)]; omega

/-- Exact mathematical equivalence: `unpack17` of `quadStepSpec c0 c1 (c0 * c1)` equals the
    pure 2-level WHIR base-field butterfly `quadStepMathEF3`! -/
theorem unpack17_quadStepSpec (c0 c1 : EF3) (s1 s2 s0 : Nat) (q : ByteArray)
    (hc0 : c0.canonical) (hc1 : c1.canonical)
    (ha : FpCanon (readU64LE q 0)) (hb : FpCanon (readU64LE q 8))
    (hc : FpCanon (readU64LE q 16)) (hd : FpCanon (readU64LE q 24)) :
    unpack17 (WhirD13V2Spec.quadStepSpec c0 c1 (EF3.mul c0 c1) s1 s2 s0 q) =
      quadStepMathEF3 c0 c1 s1 s2 s0 (readU64LE q 0) (readU64LE q 8) (readU64LE q 16) (readU64LE q 24) := by
  let c01 := EF3.mul c0 c1
  have hc01 : c01.canonical := EF3.mul_canonical c0 c1
  let a := readU64LE q 0; let b := readU64LE q 8
  let c := readU64LE q 16; let d := readU64LE q 24
  let rot0 := (P - Int.ofNat (2 ^ s0) % P) % P
  let rot2 := (P - Int.ofNat (2 ^ s2) % P) % P
  let rot1 := (P - Int.ofNat (2 ^ s1) % P) % P
  let d0 := ((a - b + P) * rot0) % P
  let d2 := ((c - d + P) * rot2) % P
  have hd0Eq : ((b - a + P) * Int.ofNat (2 ^ s0)) % P = d0 := by
    have := neg_shift_diff_mod a b s0 1; simpa only [Int.one_mul] using this
  have hd2Eq : ((d - c + P) * Int.ofNat (2 ^ s2)) % P = d2 := by
    have := neg_shift_diff_mod c d s2 1; simpa only [Int.one_mul] using this
  have hddEq : ((d2 - d0 + P) * Int.ofNat (2 ^ s1)) % P = ((d0 - d2 + P) * rot1) % P := by
    have := neg_shift_diff_mod d0 d2 s1 1; simpa only [Int.one_mul] using this
  have hdsEq : (((d + c) - (b + a) + 2 * P) * Int.ofNat (2 ^ s1)) % P =
               (((a + b) - (c + d) + P) * rot1) % P := by
    have := neg_shift_diff_mod (a + b) (c + d) s1 2
    have h1 : (d + c) - (b + a) = (c + d) - (a + b) := by omega
    rw [h1]; exact this
  have hBnd := quadStepSpec_packedBound c0 c1 c01 s1 s2 s0 q hc0 hc1 hc01 ha hb hc hd
  rcases hBnd with ⟨l0, l1, l2, hl0, hl1, hl2, hqEq⟩
  have h4lt : 4 * PNat ^ 2 < 256 ^ 17 := by decide
  rw [hqEq, unpack17_of_packed (by omega) (by omega) (by omega)]
  let s01 := b + a; let s23 := d + c
  let sd := d2 + d0
  let dd := ((d0 - d2 + P) * rot1) % P
  let ds := (((a + b) - (c + d) + P) * rot1) % P
  have hqDirect : WhirD13V2Spec.quadStepSpec c0 c1 c01 s1 s2 s0 q =
      ((s01 + s23) + ds * c1.c0 + dd * c01.c0 + sd * c0.c0) +
      (ds * c1.c1 + dd * c01.c1 + sd * c0.c1) * B136 +
      (ds * c1.c2 + dd * c01.c2 + sd * c0.c2) * B272 := by
    unfold WhirD13V2Spec.quadStepSpec pack17; dsimp only
    rw [hd0Eq, hd2Eq, hddEq, hdsEq]
    change ((s01 + s23) + ds * (c1.c0 + c1.c1 * B136 + c1.c2 * B272)) +
           (dd * (c01.c0 + c01.c1 * B136 + c01.c2 * B272) + sd * (c0.c0 + c0.c1 * B136 + c0.c2 * B272)) = _
    generalize B136 = B1; generalize B272 = B2; generalize ds = D1; generalize dd = D2; generalize sd = D3
    simp only [Int.mul_add, Int.add_mul, ← Int.mul_assoc]; omega
  have hd0nn : 0 ≤ d0 := Int.emod_nonneg _ pGoldilocks_ne_zero
  have hd2nn : 0 ≤ d2 := Int.emod_nonneg _ pGoldilocks_ne_zero
  have hddnn : 0 ≤ dd := Int.emod_nonneg _ pGoldilocks_ne_zero
  have hdsnn : 0 ≤ ds := Int.emod_nonneg _ pGoldilocks_ne_zero
  have hd0lt : d0 < P := Int.emod_lt_of_pos _ pGoldilocks_pos
  have hd2lt : d2 < P := Int.emod_lt_of_pos _ pGoldilocks_pos
  have hddlt : dd < P := Int.emod_lt_of_pos _ pGoldilocks_pos
  have hdslt : ds < P := Int.emod_lt_of_pos _ pGoldilocks_pos
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  let R0 := (s01 + s23) + ds * c1.c0 + dd * c01.c0 + sd * c0.c0
  let R1 := ds * c1.c1 + dd * c01.c1 + sd * c0.c1
  let R2 := ds * c1.c2 + dd * c01.c2 + sd * c0.c2
  have hRbd : ∀ (S x1 x2 x3 : Int), 0 ≤ S → S ≤ 4 * P → FpCanon x1 → FpCanon x2 → FpCanon x3 →
      0 ≤ S + ds * x1 + dd * x2 + sd * x3 ∧ S + ds * x1 + dd * x2 + sd * x3 < B136 := fun S x1 x2 x3 hSn hSl hx1 hx2 hx3 => by
    have hPpos : (0 : Int) < P := pGoldilocks_pos
    have m1 : ds * x1 ≤ P * P := Int.mul_le_mul (by omega) (by have := hx1.2; omega) hx1.1 (by omega)
    have m2 : dd * x2 ≤ P * P := Int.mul_le_mul (by omega) (by have := hx2.2; omega) hx2.1 (by omega)
    have m3 : sd * x3 ≤ (2 * P) * P := Int.mul_le_mul (by dsimp [sd]; omega) (by have := hx3.2; omega) hx3.1 (by omega)
    have hbig : 4 * P + P * P + P * P + (2 * P) * P < B136 := by decide
    refine ⟨?_, by omega⟩
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg hSn (Int.mul_nonneg hdsnn hx1.1))
      (Int.mul_nonneg hddnn hx2.1)) (Int.mul_nonneg (Int.add_nonneg hd2nn hd0nn) hx3.1)
  have hR0b := hRbd (s01 + s23) c1.c0 c01.c0 c0.c0
    (by dsimp [s01, s23]; have := ha.1; have := hb.1; have := hc.1; have := hd.1; omega)
    (by dsimp [s01, s23]; have := ha.2; have := hb.2; have := hc.2; have := hd.2; omega) hc1.1 hc01.1 hc0.1
  have hR1b : 0 ≤ R1 ∧ R1 < B136 := by
    have h := hRbd 0 c1.c1 c01.c1 c0.c1 (by decide) (by decide) hc1.2.1 hc01.2.1 hc0.2.1
    simpa only [Int.zero_add] using h
  have hR2b : 0 ≤ R2 ∧ R2 < B136 := by
    have h := hRbd 0 c1.c2 c01.c2 c0.c2 (by decide) (by decide) hc1.2.2 hc01.2.2 hc0.2.2
    simpa only [Int.zero_add] using h
  have hEqVal : Int.ofNat (l0 + 256 ^ 17 * (l1 + 256 ^ 17 * l2)) = R0 + R1 * B136 + R2 * B272 := by
    rw [← hqEq, hqDirect]
  have hUniq : ∀ (u0 u1 u2 v0 v1 v2 : Int),
      0 ≤ u0 → u0 < B136 → 0 ≤ u1 → u1 < B136 →
      0 ≤ v0 → v0 < B136 → 0 ≤ v1 → v1 < B136 →
      u0 + B136 * (u1 + B136 * u2) = v0 + B136 * (v1 + B136 * v2) →
      u0 = v0 ∧ u1 = v1 ∧ u2 = v2 := by
    intro u0 u1 u2 v0 v1 v2 hu0n hu0l hu1n hu1l hv0n hv0l hv1n hv1l heq
    have hBne : B136 ≠ 0 := by decide
    have hm0 := congrArg (· % B136) heq
    rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt hu0n hu0l, Int.emod_eq_of_lt hv0n hv0l] at hm0
    have hd1 := congrArg (· / B136) heq
    rw [Int.add_mul_ediv_left _ _ hBne, Int.add_mul_ediv_left _ _ hBne,
        Int.ediv_eq_zero_of_lt hu0n hu0l, Int.ediv_eq_zero_of_lt hv0n hv0l,
        Int.zero_add, Int.zero_add] at hd1
    have hm1 := congrArg (· % B136) hd1
    rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt hu1n hu1l, Int.emod_eq_of_lt hv1n hv1l] at hm1
    have hd2 := congrArg (· / B136) hd1
    rw [Int.add_mul_ediv_left _ _ hBne, Int.add_mul_ediv_left _ _ hBne,
        Int.ediv_eq_zero_of_lt hu1n hu1l, Int.ediv_eq_zero_of_lt hv1n hv1l,
        Int.zero_add, Int.zero_add] at hd2
    exact ⟨hm0, hm1, hd2⟩
  have hRHSform : R0 + R1 * B136 + R2 * B272 = R0 + B136 * (R1 + B136 * R2) := by
    rw [show B272 = B136 * B136 from rfl]; generalize B136 = B
    rw [Int.mul_add, Int.mul_comm R1 B, Int.mul_comm R2 (B * B), Int.mul_assoc]; omega
  have hLHSform : Int.ofNat (l0 + 256 ^ 17 * (l1 + 256 ^ 17 * l2)) =
      Int.ofNat l0 + B136 * (Int.ofNat l1 + B136 * Int.ofNat l2) := by
    rw [hB1]; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
  have ⟨hL0, hL1, hL2⟩ := hUniq (Int.ofNat l0) (Int.ofNat l1) (Int.ofNat l2) R0 R1 R2
    (Int.natCast_nonneg _) (by rw [hB1]; exact Int.ofNat_lt.mpr (by omega))
    (Int.natCast_nonneg _) (by rw [hB1]; exact Int.ofNat_lt.mpr (by omega))
    hR0b.1 hR0b.2 hR1b.1 hR1b.2 (by rw [← hLHSform, hEqVal, hRHSform])
  rw [hL0, hL1, hL2]
  exact quadStep_lanes_mod c0 c1 a b c d d0 d2 rot1

/-! ## Section 1: `v2FnBody_10` (`PAIRK`, 125 B, 44 ops) -/

private def v2FnOps_10_c0 : Array Opcode :=
  #[
    .op2Dup, .opAdd, .opToAltStack, .opSub, .push (.direct 51) biasPackedBytes, .opAdd,
    .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit,
    .opBin2Num, .opSmallInt 3, .opPick, .opMul, .push (.direct 9) pGoldilocksBytes, .opMod,
    .opSmallInt 4, .opPick, .opMul, .opSwap
  ]

private def v2FnOps_10_c1 : Array Opcode :=
  #[
    .opBin2Num, .opSmallInt 3, .opPick, .opMul, .push (.direct 9) pGoldilocksBytes, .opMod,
    .opSmallInt 5, .opPick, .opMul, .opAdd, .opSwap, .opBin2Num,
    .opRot, .opMul, .push (.direct 9) pGoldilocksBytes, .opMod, .opSmallInt 4, .opPick,
    .opMul, .opAdd, .opFromAltStack, .opAdd
  ]

def v2FnOps_10 : Array Opcode :=
  v2FnOps_10_c0 ++ v2FnOps_10_c1

private def v2FnBody_10_bChunks : List (List UInt8) :=
  [
    [0x6e, 0x93, 0x6b, 0x94, 0x33, 0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35, 0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35, 0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35, 0x93, 0x01, 0x33, 0x80, 0x01, 0x11, 0x7f, 0x01, 0x11, 0x7f, 0x81, 0x53, 0x79, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x54, 0x79, 0x95, 0x7c],
    [0x81, 0x53, 0x79, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x79, 0x95, 0x93, 0x7c, 0x81, 0x7b, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x54, 0x79, 0x95, 0x93, 0x6c, 0x93]
  ]

theorem decode_v2FnBody_10 : decodeBytecode v2FnBody_10 = some v2FnOps_10 := by
  apply decode_of_chunks_eq v2FnBody_10 v2FnOps_10 v2FnBody_10_bChunks [v2FnOps_10_c0, v2FnOps_10_c1]
  · decide
  · simp [v2FnOps_10]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 := by simp [v2FnBody_10_bChunks] at h1; omega
    rcases hc with rfl | rfl <;> (simp only [v2FnBody_10_bChunks, List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)

theorem v2FnLookup_10 : fnLookup whirD13v2_fnTable (encodeScriptNum 10) = some v2FnBody_10 := by
  rw [show encodeScriptNum 10 = ByteArray.mk #[0x0a] from
    encodeScriptNum_of_pos_bytes 10 [0x0a] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  rfl

private theorem colsk_elem_bound (r : EF3) (hr : r.canonical) :
    (0 ≤ (colsk r).1 ∧ (colsk r).1 < B136 * B272) ∧
    (0 ≤ (colsk r).2.1 ∧ (colsk r).2.1 < B136 * B272) ∧
    (0 ≤ (colsk r).2.2 ∧ (colsk r).2.2 < B136 * B272) := by
  have hw1 : FpCanon ((7 * r.c1) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw2 : FpCanon ((7 * r.c2) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hbd : ∀ u0 u1 u2 : Int, FpCanon u0 → FpCanon u1 → FpCanon u2 →
      0 ≤ u0 + u1 * B136 + u2 * B272 ∧ u0 + u1 * B136 + u2 * B272 < B136 * B272 := fun u0 u1 u2 hu0 hu1 hu2 => by
    have hb1 : (0 : Int) < B136 := by decide
    have hb2 : (0 : Int) < B272 := by decide
    have hp : P < B136 := by decide
    have m1 : u1 * B136 ≤ (B136 - 1) * B136 := Int.mul_le_mul_of_nonneg_right (by have := hu1.2; omega) (by omega)
    have m2 : u2 * B272 ≤ (B136 - 1) * B272 := Int.mul_le_mul_of_nonneg_right (by have := hu2.2; omega) (by omega)
    have heq : (B136 - 1) * B136 + (B136 - 1) * B272 + B136 = B136 * B272 := by
      have : B272 = B136 * B136 := rfl
      rw [this]; simp only [Int.sub_mul, Int.one_mul]; omega
    exact ⟨Int.add_nonneg (Int.add_nonneg hu0.1 (Int.mul_nonneg hu1.1 (by omega))) (Int.mul_nonneg hu2.1 (by omega)),
           by have := hu0.2; omega⟩
  exact ⟨hbd _ _ _ hr.1 hr.2.1 hr.2.2, hbd _ _ _ hw2 hr.1 hr.2.1, hbd _ _ _ hw1 hw2 hr.1⟩

private theorem bias_diff_eq (x0 x1 x2 y0 y1 y2 : Nat)
    (hy0 : y0 ≤ 54 * PNat ^ 2) (hy1 : y1 ≤ 54 * PNat ^ 2) (hy2 : y2 ≤ 54 * PNat ^ 2) :
    Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) -
    Int.ofNat (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2)) + BIAS_PACKED =
    Int.ofNat ((x0 + 54 * PNat ^ 2 - y0) + 256 ^ 17 * ((x1 + 54 * PNat ^ 2 - y1) + 256 ^ 17 * (x2 + 54 * PNat ^ 2 - y2))) := by
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  have hBL : BIAS_LANE = Int.ofNat (54 * PNat ^ 2) := by decide
  unfold BIAS_PACKED; rw [hB1, hB2, hBL]
  have hnat : ∀ (B q a0 a1 a2 b0 b1 b2 : Nat), b0 ≤ q → b1 ≤ q → b2 ≤ q →
      (a0 + B * (a1 + B * a2)) + (q + q * B + q * (B * B)) =
      (b0 + B * (b1 + B * b2)) + ((a0 + q - b0) + B * ((a1 + q - b1) + B * (a2 + q - b2))) := by
    intro B q a0 a1 a2 b0 b1 b2 hb0 hb1 hb2
    have e1 : b1 + (a1 + q - b1) = a1 + q := by omega
    have e2 : b2 + (a2 + q - b2) = a2 + q := by omega
    simp only [Nat.mul_add]
    have c1 : q * B = B * q := Nat.mul_comm _ _
    have c2 : q * (B * B) = B * (B * q) := by rw [Nat.mul_comm, Nat.mul_assoc]
    rw [c1, c2]
    have g1 : B * b1 + B * (a1 + q - b1) = B * a1 + B * q := by rw [← Nat.mul_add, e1, Nat.mul_add]
    have g2 : B * (B * b2) + B * (B * (a2 + q - b2)) = B * (B * a2) + B * (B * q) := by
      rw [← Nat.mul_add, ← Nat.mul_add, e2, Nat.mul_add, Nat.mul_add]
    omega
  have hc := congrArg Int.ofNat (hnat (256 ^ 17) (54 * PNat ^ 2) x0 x1 x2 y0 y1 y2 hy0 hy1 hy2)
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hc ⊢
  omega

/-- **Certified `v2FnBody_10` (`PAIRK`, 125 B, 44 ops):** exact 17B-slot Kronecker butterfly
    `pairkSpec r xi v0 v1` for any `M ≤ 54·P²` with `PackedBound M v0` and `PackedBound M v1`!
    Output satisfies `PackedBound (2·M + 3·P²)` (via `pairkSpec_packedBound`) and exact
    `unpack17 = WhirD13Spec.pairkSpec` (via `unpack17_pairkSpec`). -/
theorem cert_v2_fn10_PAIRK :
    FnSpec v2FnOps_10 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 44 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (M : Nat) (r : EF3) (xi v0 v1 : Int) (rest : List ByteArray),
        M ≤ 54 * PNat ^ 2 ∧ r.canonical ∧ FpCanon xi ∧
        PackedBound M v0 ∧ PackedBound M v1 ∧
        sin = encodeScriptNum v1 :: encodeScriptNum v0 :: encodeScriptNum xi ::
              encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: rest ∧
        sout = encodeScriptNum (WhirD13V2Spec.pairkSpec r xi v0 v1) ::
               encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, M, r, xi, v0, v1, rest, hM, hr, hxi, hv0, hv1, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  rcases hv0 with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  rcases hv1 with ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩
  let R0 := (colsk r).1; let R1 := (colsk r).2.1; let R2 := (colsk r).2.2
  let v0 := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
  let v1 := Int.ofNat (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2))
  let d0 := x0 + 54 * PNat ^ 2 - y0
  let d1 := x1 + 54 * PNat ^ 2 - y1
  let d2 := x2 + 54 * PNat ^ 2 - y2
  have h108lt : 108 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
  have h54lt : 54 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
  have hd0lt : d0 < 128 * 256 ^ 16 := by dsimp [d0]; omega
  have hd1lt : d1 < 128 * 256 ^ 16 := by dsimp [d1]; omega
  have hd2lt : d2 < 128 * 256 ^ 16 := by dsimp [d2]; omega
  have hfv0 : FitsNum v0 := packedBound_fitsNum (by decide) (packedBound_mono hM ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩)
  have hfv1 : FitsNum v1 := packedBound_fitsNum (by decide) (packedBound_mono hM ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩)
  have hfsum : FitsNum (v0 + v1) :=
    packedBound_fitsNum (by decide) (packedBound_mono (by omega : M + M ≤ 108 * PNat ^ 2)
      (packedBound_add ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩ ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩))
  have hfsub : FitsNum (v0 - v1) := by
    have h1 := packedBound_nonneg (⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩ : PackedBound M v0)
    have h2 := packedBound_nonneg (⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩ : PackedBound M v1)
    have hl1 := packedBound_lt_256_51 (by decide) (packedBound_mono hM ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩)
    have hl2 := packedBound_lt_256_51 (by decide) (packedBound_mono hM ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩)
    exact fitsNum_of_natAbs_lt _ 51 (by decide) (by have : (Int.ofNat (256 ^ 51) : Int) = (256 ^ 51 : Nat) := rfl; omega)
  have hdiffEq : v0 - v1 + BIAS_PACKED = Int.ofNat (d0 + 256 ^ 17 * (d1 + 256 ^ 17 * d2)) :=
    bias_diff_eq x0 x1 x2 y0 y1 y2 (by omega) (by omega) (by omega)
  have hfdiff : FitsNum (v0 - v1 + BIAS_PACKED) := by
    rw [hdiffEq]
    exact packedBound_fitsNum (by decide) ⟨d0, d1, d2, hd0lt, hd1lt, hd2lt, rfl⟩
  let s0b := ByteArray.mk (encodeNatFixed 17 d0).toArray
  let s1b := ByteArray.mk (encodeNatFixed 17 d1).toArray
  let s2b := ByteArray.mk (encodeNatFixed 17 d2).toArray
  have hs0le : s0b.size ≤ 10000 := by have := slot17_size d0; change s0b.size = 17 at this; omega
  have hs1le : s1b.size ≤ 10000 := by have := slot17_size d1; change s1b.size = 17 at this; omega
  have hs2le : s2b.size ≤ 10000 := by have := slot17_size d2; change s2b.size = 17 at this; omega
  have hdec0 : decodeScriptNum s0b = Int.ofNat d0 := slot17_decode d0 hd0lt
  have hdec1 : decodeScriptNum s1b = Int.ofNat d1 := slot17_decode d1 hd1lt
  have hdec2 : decodeScriptNum s2b = Int.ofNat d2 := slot17_decode d2 hd2lt
  let e0 := (Int.ofNat d0 * xi) % P
  let e1 := (Int.ofNat d1 * xi) % P
  let e2 := (Int.ofNat d2 * xi) % P
  have he0C : FpCanon e0 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have he1C : FpCanon e1 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have he2C : FpCanon e2 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hmulFits : ∀ d : Nat, d < 128 * 256 ^ 16 → FitsNum (Int.ofNat d * xi) := fun d hd => by
    have hnn : 0 ≤ Int.ofNat d * xi := Int.mul_nonneg (Int.natCast_nonneg d) hxi.1
    have h1 : Int.ofNat d * xi ≤ Int.ofNat (128 * 256 ^ 16) * P :=
      Int.mul_le_mul (Int.ofNat_le.mpr (by omega)) (by have := hxi.2; omega) hxi.1 (Int.natCast_nonneg _)
    exact fitsNum_of_nonneg_lt (bound := Int.ofNat (128 * 256 ^ 16) * P + 1) hnn (by omega) (by decide)
  have htm : ∀ d : Nat, Int.tmod (Int.ofNat d * xi) P = (Int.ofNat d * xi) % P := fun d =>
    tmod_eq_emod_nonneg (Int.mul_nonneg (Int.natCast_nonneg d) hxi.1)
  have ⟨hR0b, hR1b, hR2b⟩ := colsk_elem_bound r hr
  have hR0f : FitsNum R0 := fitsNum_of_nonneg_lt (bound := B136 * B272) hR0b.1 hR0b.2 (by decide)
  have hR1f : FitsNum R1 := fitsNum_of_nonneg_lt (bound := B136 * B272) hR1b.1 hR1b.2 (by decide)
  have hR2f : FitsNum R2 := fitsNum_of_nonneg_lt (bound := B136 * B272) hR2b.1 hR2b.2 (by decide)
  have hpBd : ∀ e R : Int, FpCanon e → (0 ≤ R ∧ R < B136 * B272) →
      0 ≤ e * R ∧ e * R < P * (B136 * B272) := fun e R he hR =>
    ⟨Int.mul_nonneg he.1 hR.1, by
      have h1 : e * R ≤ P * R := Int.mul_le_mul_of_nonneg_right (by have := he.2; omega) hR.1
      have h2 : P * R < P * (B136 * B272) := Int.mul_lt_mul_of_pos_left hR.2 pGoldilocks_pos
      omega⟩
  have hp2 := hpBd e2 R2 he2C hR2b
  have hp1 := hpBd e1 R1 he1C hR1b
  have hp0 := hpBd e0 R0 he0C hR0b
  have hfp2 : FitsNum (e2 * R2) := fitsNum_of_nonneg_lt (bound := P * (B136 * B272)) hp2.1 hp2.2 (by decide)
  have hfp1 : FitsNum (e1 * R1) := fitsNum_of_nonneg_lt (bound := P * (B136 * B272)) hp1.1 hp1.2 (by decide)
  have hfp0 : FitsNum (e0 * R0) := fitsNum_of_nonneg_lt (bound := P * (B136 * B272)) hp0.1 hp0.2 (by decide)
  have hfs21 : FitsNum (e2 * R2 + e1 * R1) :=
    fitsNum_of_nonneg_lt (bound := 2 * (P * (B136 * B272))) (Int.add_nonneg hp2.1 hp1.1) (by omega) (by decide)
  have hfs210 : FitsNum (e2 * R2 + e1 * R1 + e0 * R0) :=
    fitsNum_of_nonneg_lt (bound := 3 * (P * (B136 * B272))) (Int.add_nonneg (Int.add_nonneg hp2.1 hp1.1) hp0.1) (by omega) (by decide)
  have hOutEq : e2 * R2 + e1 * R1 + e0 * R0 + (v0 + v1) = WhirD13V2Spec.pairkSpec r xi v0 v1 := by
    have heEq : (⟨e0, e1, e2⟩ : EF3) = EF3.scale (EF3.sub (unpack17 v0) (unpack17 v1)) xi := by
      have hu0 := unpack17_of_packed (by omega : x0 < 256 ^ 17) (by omega : x1 < 256 ^ 17) (by omega : x2 < 256 ^ 17)
      have hu1 := unpack17_of_packed (by omega : y0 < 256 ^ 17) (by omega : y1 < 256 ^ 17) (by omega : y2 < 256 ^ 17)
      change (⟨e0, e1, e2⟩ : EF3) = EF3.scale (EF3.sub (unpack17 (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))))
        (unpack17 (Int.ofNat (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2))))) xi
      rw [hu0, hu1]; unfold EF3.scale EF3.sub fSub fMul; dsimp only
      have hdm : ∀ a b : Nat, b ≤ 54 * PNat ^ 2 →
          (Int.ofNat (a + 54 * PNat ^ 2 - b) * xi) % P = (((Int.ofNat a % P - Int.ofNat b % P + P) % P) * xi) % P := fun a b hb => by
        have hsub : Int.ofNat (a + 54 * PNat ^ 2 - b) = Int.ofNat a - Int.ofNat b + 54 * P * P := by
          have hPeq : Int.ofNat (54 * PNat ^ 2) = 54 * P * P := by decide
          have hle : b ≤ a + 54 * PNat ^ 2 := by omega
          have h1 : Int.ofNat (a + 54 * PNat ^ 2 - b) + Int.ofNat b = Int.ofNat a + Int.ofNat (54 * PNat ^ 2) := by
            simp only [Int.ofNat_eq_natCast, ← Int.natCast_add]; exact congrArg Int.ofNat (by omega)
          omega
        rw [hsub]
        apply emod_mul_congr _ rfl
        rw [Int.add_mul_emod_self_right, Int.emod_emod, emod_add_P]
        exact (emod_sub_congr (Int.emod_emod _ P) (Int.emod_emod _ P)).symm
      congr 1
      · exact hdm x0 y0 (by omega)
      · exact hdm x1 y1 (by omega)
      · exact hdm x2 y2 (by omega)
    unfold WhirD13V2Spec.pairkSpec; rw [← heEq]; unfold mulCol17Pk; dsimp only [R0, R1, R2]; omega
  have hfout : FitsNum (e2 * R2 + e1 * R1 + e0 * R0 + (v0 + v1)) := by
    rw [hOutEq]
    exact packedBound_fitsNum (by decide)
      (packedBound_mono (by omega : 2 * M + 3 * PNat ^ 2 ≤ 111 * PNat ^ 2)
        (pairkSpec_packedBound hr ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩ ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩))
  have hf3 := fitsNum_small 3 (by decide)
  have hf4 := fitsNum_small 4 (by decide)
  have hf5 := fitsNum_small 5 (by decide)
  have hPre : RunsTo 6
      { ops := v2FnOps_10, ip := 0, codeSep := cs,
        stack := encodeScriptNum v1 :: encodeScriptNum v0 :: encodeScriptNum xi ::
                 encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_10, ip := 6, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (d0 + 256 ^ 17 * (d1 + 256 ^ 17 * d2))) :: encodeScriptNum xi ::
                 encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
        altStack := encodeScriptNum (v0 + v1) :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [← hdiffEq]
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
    apply rt_2dup hact (by decide) rfl
    apply rt_add hcfg hact (by decide) rfl hfv0 hfv1 hfsum
    apply rt_toAlt hact (by decide) rfl
    apply rt_sub hcfg hact (by decide) rfl hfv0 hfv1 hfsub
    apply rt_push (.direct 51) biasPackedBytes hcfg hact (by decide) rfl (by decide) (by decide)
    rw [← encodeScriptNum_biasPacked]
    apply rt_add hcfg hact (by decide) rfl hfsub fitsNum_biasPacked hfdiff
    exact runsTo_refl _
  have hSplit := run_split51_prefix v2FnOps_10 6 (by decide)
    (fun k hk => by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    { ops := v2FnOps_10, ip := 6, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat (d0 + 256 ^ 17 * (d1 + 256 ^ 17 * d2))) :: encodeScriptNum xi ::
               encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
      altStack := encodeScriptNum (v0 + v1) :: altOut,
      controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    d0 d1 d2 (encodeScriptNum xi :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest)
    hd0lt hd1lt hd2lt rfl hcfg hact rfl rfl rfl
  have hMid1 : RunsTo 10
      { ops := v2FnOps_10, ip := 12, codeSep := cs,
        stack := s2b :: s1b :: s0b :: encodeScriptNum xi ::
                 encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
        altStack := encodeScriptNum (v0 + v1) :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_10, ip := 22, codeSep := cs,
        stack := s1b :: encodeScriptNum (e2 * R2) :: s0b :: encodeScriptNum xi ::
                 encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
        altStack := encodeScriptNum (v0 + v1) :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))) (by decide)
    apply rt_bin2num hcfg hact (by decide) rfl hs2le (by rw [hdec2]; exact fitsNum_slot17 hd2lt); rw [hdec2]
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl hf3 rfl
    apply rt_mul hcfg hact (by decide) rfl (fitsNum_slot17 hd2lt) (fitsNum_canon hxi) (hmulFits d2 hd2lt)
    apply rt_push (.direct 9) pGoldilocksBytes hcfg hact (by decide) rfl (by decide) (by decide)
    rw [← encodeScriptNum_pGoldilocks]
    apply rt_mod hcfg hact (by decide) rfl (hmulFits d2 hd2lt) fitsNum_P pGoldilocks_ne_zero (by rw [htm d2]; exact fitsNum_canon he2C)
    rw [htm d2]
    apply rt_smallInt 4 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl hf4 rfl
    apply rt_mul hcfg hact (by decide) rfl (fitsNum_canon he2C) hR2f hfp2
    apply rt_swap hact (by decide) rfl
    exact runsTo_refl _
  have hMid2 : RunsTo 11
      { ops := v2FnOps_10, ip := 22, codeSep := cs,
        stack := s1b :: encodeScriptNum (e2 * R2) :: s0b :: encodeScriptNum xi ::
                 encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
        altStack := encodeScriptNum (v0 + v1) :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_10, ip := 33, codeSep := cs,
        stack := s0b :: encodeScriptNum (e2 * R2 + e1 * R1) :: encodeScriptNum xi ::
                 encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
        altStack := encodeScriptNum (v0 + v1) :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))) (by decide)
    apply rt_bin2num hcfg hact (by decide) rfl hs1le (by rw [hdec1]; exact fitsNum_slot17 hd1lt); rw [hdec1]
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl hf3 rfl
    apply rt_mul hcfg hact (by decide) rfl (fitsNum_slot17 hd1lt) (fitsNum_canon hxi) (hmulFits d1 hd1lt)
    apply rt_push (.direct 9) pGoldilocksBytes hcfg hact (by decide) rfl (by decide) (by decide)
    rw [← encodeScriptNum_pGoldilocks]
    apply rt_mod hcfg hact (by decide) rfl (hmulFits d1 hd1lt) fitsNum_P pGoldilocks_ne_zero (by rw [htm d1]; exact fitsNum_canon he1C)
    rw [htm d1]
    apply rt_smallInt 5 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl hf5 rfl
    apply rt_mul hcfg hact (by decide) rfl (fitsNum_canon he1C) hR1f hfp1
    apply rt_add hcfg hact (by decide) rfl hfp2 hfp1 hfs21
    apply rt_swap hact (by decide) rfl
    exact runsTo_refl _
  have hPost : RunsTo 11
      { ops := v2FnOps_10, ip := 33, codeSep := cs,
        stack := s0b :: encodeScriptNum (e2 * R2 + e1 * R1) :: encodeScriptNum xi ::
                 encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
        altStack := encodeScriptNum (v0 + v1) :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_10, ip := 44, codeSep := cs,
        stack := encodeScriptNum (WhirD13V2Spec.pairkSpec r xi v0 v1) ::
                 encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [← hOutEq]
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))) (by decide)
    apply rt_bin2num hcfg hact (by decide) rfl hs0le (by rw [hdec0]; exact fitsNum_slot17 hd0lt); rw [hdec0]
    apply rt_rot hact (by decide) rfl
    apply rt_mul hcfg hact (by decide) rfl (fitsNum_slot17 hd0lt) (fitsNum_canon hxi) (hmulFits d0 hd0lt)
    apply rt_push (.direct 9) pGoldilocksBytes hcfg hact (by decide) rfl (by decide) (by decide)
    rw [← encodeScriptNum_pGoldilocks]
    apply rt_mod hcfg hact (by decide) rfl (hmulFits d0 hd0lt) fitsNum_P pGoldilocks_ne_zero (by rw [htm d0]; exact fitsNum_canon he0C)
    rw [htm d0]
    apply rt_smallInt 4 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl hf4 rfl
    apply rt_mul hcfg hact (by decide) rfl (fitsNum_canon he0C) hR0f hfp0
    apply rt_add hcfg hact (by decide) rfl hfs21 hfp0 hfs210
    apply rt_fromAlt hact (by decide) rfl
    apply rt_add hcfg hact (by decide) rfl hfs210 hfsum hfout
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPre hSplit) hMid1) hMid2) hPost)

/-! ## Section 2: `v2FnBody_9` (`QUAD_STEP`, 191 B, 97 ops) -/

private def v2FnOps_9_c0 : Array Opcode :=
  #[
    .opSmallInt 16, .opSplit, .opSwap, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]),
    .opCat, .opBin2Num, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num,
    .op2Dup, .opMax, .push (.direct 9) pGoldilocksBytes, .opLessThan, .opVerify, .op2Dup,
    .opAdd, .opRot, .opRot, .opSub, .push (.direct 9) pGoldilocksBytes, .opAdd,
    .opSmallInt 3, .opRoll, .opLShiftNum, .push (.direct 9) pGoldilocksBytes, .opMod, .opToAltStack
  ]

private def v2FnOps_9_c1 : Array Opcode :=
  #[
    .opSwap, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num,
    .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .op2Dup, .opMax,
    .push (.direct 9) pGoldilocksBytes, .opLessThan, .opVerify, .op2Dup, .opAdd, .opRot,
    .opRot, .opSub, .push (.direct 9) pGoldilocksBytes, .opAdd, .opSmallInt 3, .opRoll,
    .opLShiftNum, .push (.direct 9) pGoldilocksBytes, .opMod
  ]

private def v2FnOps_9_c2 : Array Opcode :=
  #[
    .opFromAltStack, .op2Dup, .opAdd, .opRot, .opRot, .opSub,
    .push (.direct 9) pGoldilocksBytes, .opAdd, .opSmallInt 4, .opPick, .opLShiftNum, .push (.direct 9) pGoldilocksBytes,
    .opMod, .opSmallInt 5, .opPick, .opMul, .opSwap, .opSmallInt 7,
    .opPick, .opMul, .opAdd, .opToAltStack, .op2Dup, .opAdd,
    .opRot, .opRot, .opSwap, .opSub, .push (.direct 9) p2GoldilocksBytes, .opAdd,
    .opRot, .opLShiftNum, .push (.direct 9) pGoldilocksBytes, .opMod, .opSmallInt 3, .opPick,
    .opMul, .opAdd, .opFromAltStack, .opAdd
  ]

def v2FnOps_9 : Array Opcode :=
  v2FnOps_9_c0 ++ v2FnOps_9_c1 ++ v2FnOps_9_c2

private def v2FnBody_9_bChunks : List (List UInt8) :=
  [
    [0x60, 0x7f, 0x7c, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x81, 0x7c, 0x01, 0x00, 0x7e, 0x81, 0x6e, 0xa4, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x9f, 0x69, 0x6e, 0x93, 0x7b, 0x7b, 0x94, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x93, 0x53, 0x7a, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6b],
    [0x7c, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x81, 0x7c, 0x01, 0x00, 0x7e, 0x81, 0x6e, 0xa4, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x9f, 0x69, 0x6e, 0x93, 0x7b, 0x7b, 0x94, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x93, 0x53, 0x7a, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97],
    [0x6c, 0x6e, 0x93, 0x7b, 0x7b, 0x94, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x93, 0x54, 0x79, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x79, 0x95, 0x7c, 0x57, 0x79, 0x95, 0x93, 0x6b, 0x6e, 0x93, 0x7b, 0x7b, 0x7c, 0x94, 0x09, 0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01, 0x93, 0x7b, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x53, 0x79, 0x95, 0x93, 0x6c, 0x93]
  ]

set_option maxRecDepth 2000 in
theorem decode_v2FnBody_9 : decodeBytecode v2FnBody_9 = some v2FnOps_9 := by
  apply decode_of_chunks_eq v2FnBody_9 v2FnOps_9 v2FnBody_9_bChunks [v2FnOps_9_c0, v2FnOps_9_c1, v2FnOps_9_c2]
  · decide
  · simp [v2FnOps_9]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 := by simp [v2FnBody_9_bChunks] at h1; omega
    rcases hc with rfl | rfl | rfl <;> (simp only [v2FnBody_9_bChunks, List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)

private theorem ops9_size : v2FnOps_9.size = 97 := by
  simp only [v2FnOps_9, Array.size_append]; decide

private theorem ops9_c0 (i : Nat) (hi : i < 30) :
    v2FnOps_9[i]'(by rw [ops9_size]; omega) = v2FnOps_9_c0[i]'hi := by
  have h1 : (v2FnOps_9_c0 ++ v2FnOps_9_c1).size = 57 := by simp [Array.size_append]; decide
  have h0 : v2FnOps_9_c0.size = 30 := by decide
  unfold v2FnOps_9
  rw [Array.getElem_append_left (by rw [h1]; omega), Array.getElem_append_left (by rw [h0]; omega)]; rfl

private theorem ops9_c1 (i : Nat) (hi : i < 27) :
    v2FnOps_9[30 + i]'(by rw [ops9_size]; omega) = v2FnOps_9_c1[i]'hi := by
  have h0 : v2FnOps_9_c0.size = 30 := by decide
  simpa [v2FnOps_9, h0] using getElem_append_chunk (pre := v2FnOps_9_c0) (mid := v2FnOps_9_c1) (post := v2FnOps_9_c2) hi

theorem v2FnLookup_9 : fnLookup whirD13v2_fnTable (encodeScriptNum 9) = some v2FnBody_9 := by
  rw [show encodeScriptNum 9 = ByteArray.mk #[0x09] from
    encodeScriptNum_of_pos_bytes 9 [0x09] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  rfl

private theorem fitsNum_shift_mul {x : Int} {s : Nat} (hx0 : 0 ≤ x) (hx : x < 4 * P) (hs : s ≤ 192) :
    FitsNum (x * Int.ofNat (2 ^ s)) := by
  have hpow : 2 ^ s ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hs
  have h1 : x * Int.ofNat (2 ^ s) ≤ (4 * P) * Int.ofNat (2 ^ 192) :=
    Int.mul_le_mul (by omega) (Int.ofNat_le.mpr hpow) (Int.natCast_nonneg _) (by decide)
  exact fitsNum_of_nonneg_lt (bound := (4 * P) * Int.ofNat (2 ^ 192) + 1)
    (Int.mul_nonneg hx0 (Int.natCast_nonneg _)) (by omega) (by decide)

private def quadHalfOps : Array Opcode :=
  #[
    .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num,
    .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num,
    .op2Dup, .opMax, .push (.direct 9) pGoldilocksBytes, .opLessThan, .opVerify,
    .op2Dup, .opAdd, .opRot, .opRot, .opSub, .push (.direct 9) pGoldilocksBytes, .opAdd,
    .opSmallInt 3, .opRoll, .opLShiftNum, .push (.direct 9) pGoldilocksBytes, .opMod
  ]

private theorem ops9_c0_half (k : Nat) (hk : k < 26) :
    v2FnOps_9_c0[3 + k]'(by have : v2FnOps_9_c0.size = 30 := rfl; omega) = quadHalfOps[k]'hk := by
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
            k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
            k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem ops9_c1_half (k : Nat) (hk : k < 26) :
    v2FnOps_9_c1[1 + k]'(by have : v2FnOps_9_c1.size = 27 := rfl; omega) = quadHalfOps[k]'hk := by
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
            k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
            k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem fn9_half_pair (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs ip : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (blk16 itemBelow : ByteArray) (s : Nat) (rStk rAlt : List ByteArray)
    (hblkSz : blk16.size = 16) (hs : s ≤ 192)
    (ha : FpCanon (readU64LE blk16 0)) (hb : FpCanon (readU64LE blk16 8))
    (hip : ip + 26 ≤ v2FnOps_9.size)
    (hblock : ∀ k : Nat, (hk : k < 26) → v2FnOps_9[ip + k]'(by omega) = quadHalfOps[k]'hk) :
    let a := readU64LE blk16 0
    let b := readU64LE blk16 8
    RunsTo 26
      { ops := v2FnOps_9, ip := ip, codeSep := cs,
        stack := blk16 :: itemBelow :: encodeScriptNum (Int.ofNat s) :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_9, ip := ip + 26, codeSep := cs,
        stack := encodeScriptNum (((b - a + P) * Int.ofNat (2 ^ s)) % P) ::
                 encodeScriptNum (b + a) :: itemBelow :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let a := readU64LE blk16 0
  let b := readU64LE blk16 8
  let aBytes := blk16.extract 0 8
  let bBytes := blk16.extract 8 16
  have haSz : aBytes.size = 8 := by rw [ba_size_extract blk16 0 8 (by omega), hblkSz]; decide
  have hbSz : bBytes.size = 8 := by rw [ba_size_extract blk16 8 16 (by omega), hblkSz]; decide
  have haCatSz : (aBytes ++ ByteArray.mk #[0x00]).data.size ≤ 10000 := by
    rw [ba_data_append, Array.size_append]; change aBytes.size + 1 ≤ 10000; omega
  have hbCatSz : (bBytes ++ ByteArray.mk #[0x00]).data.size ≤ 10000 := by
    rw [ba_data_append, Array.size_append]; change bBytes.size + 1 ≤ 10000; omega
  have hdecA : decodeScriptNum (aBytes ++ ByteArray.mk #[0x00]) = a := decodeScriptNum_append_zeroByte aBytes
  have hdecB : decodeScriptNum (bBytes ++ ByteArray.mk #[0x00]) = b := decodeScriptNum_append_zeroByte bBytes
  have hfa : FitsNum a := fitsNum_canon ha
  have hfb : FitsNum b := fitsNum_canon hb
  have hmaxLt : decide ((if b > a then b else a) < P) = true := by
    apply decide_eq_true; split
    · exact hb.2
    · exact ha.2
  have hfmax : FitsNum (if b > a then b else a) := by split <;> assumption
  have hfsum : FitsNum (b + a) := fitsNum_of_nonneg_lt (bound := 2 * P) (Int.add_nonneg hb.1 ha.1) (by have := ha.2; have := hb.2; omega) (by decide)
  have hPpos : (0 : Int) < P := pGoldilocks_pos
  have hfsub : FitsNum (b - a) := fitsNum_sub_bound hb.1 (by have := hb.2; omega) ha.1 (by have := ha.2; omega)
  have hfsubP : FitsNum (b - a + P) := fitsNum_of_nonneg_lt (bound := 2 * P) (by have := ha.2; have := hb.1; omega) (by have := hb.2; have := ha.1; omega) (by decide)
  have hfs : FitsNum (Int.ofNat s) := fitsNum_small s (by omega)
  have hfsh : FitsNum ((b - a + P) * Int.ofNat (2 ^ s)) :=
    fitsNum_shift_mul (by have := ha.2; have := hb.1; omega) (by have := hb.2; have := ha.1; omega) hs
  have htm : Int.tmod ((b - a + P) * Int.ofNat (2 ^ s)) P = ((b - a + P) * Int.ofNat (2 ^ s)) % P :=
    tmod_eq_emod_nonneg (Int.mul_nonneg (by have := ha.2; have := hb.1; omega) (Int.natCast_nonneg _))
  have hfmod : FitsNum (((b - a + P) * Int.ofNat (2 ^ s)) % P) :=
    fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hA : RunsTo 14
      { ops := v2FnOps_9, ip := ip, codeSep := cs,
        stack := blk16 :: itemBelow :: encodeScriptNum (Int.ofNat s) :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_9, ip := ip + 14, codeSep := cs,
        stack := encodeScriptNum a :: encodeScriptNum b :: itemBelow :: encodeScriptNum (Int.ofNat s) :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))) (by decide)
    apply rt_smallInt 8 hact (by omega) (hblock 0 (by decide))
    apply rt_split hcfg hact (by omega) (hblock 1 (by decide)) (fitsNum_small 8 (by decide)) (by omega)
    rw [hblkSz]
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (by omega) (hblock 2 (by decide)) (by decide) (by decide)
    apply rt_cat hcfg hact (by omega) (hblock 3 (by decide)) hbCatSz
    apply rt_bin2num hcfg hact (by omega) (hblock 4 (by decide)) hbCatSz (by rw [hdecB]; exact hfb); rw [hdecB]
    apply rt_swap hact (by omega) (hblock 5 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (by omega) (hblock 6 (by decide)) (by decide) (by decide)
    apply rt_cat hcfg hact (by omega) (hblock 7 (by decide)) haCatSz
    apply rt_bin2num hcfg hact (by omega) (hblock 8 (by decide)) haCatSz (by rw [hdecA]; exact hfa); rw [hdecA]
    apply rt_2dup hact (by omega) (hblock 9 (by decide))
    apply rt_max hcfg hact (by omega) (hblock 10 (by decide)) hfb hfa
    apply rt_push (.direct 9) pGoldilocksBytes hcfg hact (by omega) (hblock 11 (by decide)) (by decide) (by decide)
    rw [← encodeScriptNum_pGoldilocks]
    apply rt_lt hcfg hact (by omega) (hblock 12 (by decide)) hfmax fitsNum_P
    rw [hmaxLt]
    apply rt_verify hact (by omega) (hblock 13 (by decide)) (by decide)
    exact runsTo_refl _
  have hB : RunsTo 12
      { ops := v2FnOps_9, ip := ip + 14, codeSep := cs,
        stack := encodeScriptNum a :: encodeScriptNum b :: itemBelow :: encodeScriptNum (Int.ofNat s) :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_9, ip := ip + 26, codeSep := cs,
        stack := encodeScriptNum (((b - a + P) * Int.ofNat (2 ^ s)) % P) ::
                 encodeScriptNum (b + a) :: itemBelow :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))) (by decide)
    apply rt_2dup hact (by omega) (hblock 14 (by decide))
    apply rt_add hcfg hact (by omega) (hblock 15 (by decide)) hfb hfa hfsum
    apply rt_rot hact (by omega) (hblock 16 (by decide))
    apply rt_rot hact (by omega) (hblock 17 (by decide))
    apply rt_sub hcfg hact (by omega) (hblock 18 (by decide)) hfb hfa hfsub
    apply rt_push (.direct 9) pGoldilocksBytes hcfg hact (by omega) (hblock 19 (by decide)) (by decide) (by decide)
    rw [← encodeScriptNum_pGoldilocks]
    apply rt_add hcfg hact (by omega) (hblock 20 (by decide)) hfsub fitsNum_P hfsubP
    apply rt_smallInt 3 hact (by omega) (hblock 21 (by decide))
    apply rt_roll hcfg hact (by omega) (hblock 22 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_lshift hcfg hact (by omega) (hblock 23 (by decide)) hfsubP hfs (by omega) hfsh
    apply rt_push (.direct 9) pGoldilocksBytes hcfg hact (by omega) (hblock 24 (by decide)) (by decide) (by decide)
    rw [← encodeScriptNum_pGoldilocks]
    apply rt_mod hcfg hact (by omega) (hblock 25 (by decide)) hfsh fitsNum_P pGoldilocks_ne_zero (by rw [htm]; exact hfmod)
    rw [htm]
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

/-- **Certified `v2FnBody_9` (`QUAD_STEP`, 191 B, 97 ops):** fused Level 0+1 base-field
    4-element butterfly on a 32-byte chunk `q` (`4 × u64le < P`), producing `quadStepSpec`
    with `PackedBound (4·P²)` (via `quadStepSpec_packedBound`) and exact 2-level WHIR
    `EF3` semantics (via `unpack17_quadStepSpec`). -/
theorem cert_v2_fn9_QUAD_STEP :
    FnSpec v2FnOps_9 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 97 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (c0 c1 c01 : EF3) (s1 s2 s0 : Nat) (q : ByteArray) (rest : List ByteArray),
        c0.canonical ∧ c1.canonical ∧ c01.canonical ∧
        s1 ≤ 192 ∧ s2 ≤ 192 ∧ s0 ≤ 192 ∧ q.size = 32 ∧
        FpCanon (readU64LE q 0) ∧ FpCanon (readU64LE q 8) ∧
        FpCanon (readU64LE q 16) ∧ FpCanon (readU64LE q 24) ∧
        sin = q :: encodeScriptNum (Int.ofNat s0) :: encodeScriptNum (Int.ofNat s2) ::
              encodeScriptNum (Int.ofNat s1) :: encodeScriptNum (pack17 c01) ::
              encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) :: rest ∧
        sout = encodeScriptNum (WhirD13V2Spec.quadStepSpec c0 c1 c01 s1 s2 s0 q) ::
               encodeScriptNum (pack17 c01) :: encodeScriptNum (pack17 c1) ::
               encodeScriptNum (pack17 c0) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, c0, c1, c01, s1, s2, s0, q, rest,
     hc0, hc1, hc01, hs1, hs2, hs0, hqSz, ha, hb, hc, hd, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let lo16 := q.extract 0 16
  let hi16 := q.extract 16 32
  have hloSz : lo16.size = 16 := by rw [ba_size_extract q 0 16 (by omega), hqSz]; decide
  have hhiSz : hi16.size = 16 := by rw [ba_size_extract q 16 32 (by omega), hqSz]; decide
  have haEq : readU64LE lo16 0 = readU64LE q 0 := by
    unfold readU64LE; rw [ba_extract_extract q 0 16 0 8 (by decide) (by omega)]
  have hbEq : readU64LE lo16 8 = readU64LE q 8 := by
    unfold readU64LE; rw [ba_extract_extract q 0 16 8 8 (by decide) (by omega)]
  have hcEq : readU64LE hi16 0 = readU64LE q 16 := by
    unfold readU64LE; rw [ba_extract_extract q 16 32 0 8 (by decide) (by omega)]
  have hdEq : readU64LE hi16 8 = readU64LE q 24 := by
    unfold readU64LE; rw [ba_extract_extract q 16 32 8 8 (by decide) (by omega)]
  let a := readU64LE q 0; let b := readU64LE q 8
  let c := readU64LE q 16; let d := readU64LE q 24
  let s01 := b + a
  let d01r0 := ((b - a + P) * Int.ofNat (2 ^ s0)) % P
  let s23 := d + c
  let d23r2 := ((d - c + P) * Int.ofNat (2 ^ s2)) % P
  let sd := d23r2 + d01r0
  let dd := ((d23r2 - d01r0 + P) * Int.ofNat (2 ^ s1)) % P
  let ds := ((s23 - s01 + 2 * P) * Int.ofNat (2 ^ s1)) % P
  let C0 := pack17 c0; let C1 := pack17 c1; let C01 := pack17 c01
  have hP0 : RunsTo 3
      { ops := v2FnOps_9, ip := 0, codeSep := cs,
        stack := q :: encodeScriptNum (Int.ofNat s0) :: encodeScriptNum (Int.ofNat s2) ::
                 encodeScriptNum (Int.ofNat s1) :: encodeScriptNum C01 ::
                 encodeScriptNum C1 :: encodeScriptNum C0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_9, ip := 3, codeSep := cs,
        stack := lo16 :: hi16 :: encodeScriptNum (Int.ofNat s0) :: encodeScriptNum (Int.ofNat s2) ::
                 encodeScriptNum (Int.ofNat s1) :: encodeScriptNum C01 ::
                 encodeScriptNum C1 :: encodeScriptNum C0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_smallInt 16 hact (by decide) rfl
    apply rt_split hcfg hact (by decide) rfl (fitsNum_small 16 (by decide)) (by omega)
    rw [hqSz]
    apply rt_swap hact (by decide) rfl
    exact runsTo_refl _
  have hP1 := fn9_half_pair tx idx cfg fnOut hcfg cs 3 ctrl hact lo16 hi16 s0
    (encodeScriptNum (Int.ofNat s2) :: encodeScriptNum (Int.ofNat s1) :: encodeScriptNum C01 ::
     encodeScriptNum C1 :: encodeScriptNum C0 :: rest) altOut hloSz hs0 (by rw [haEq]; exact ha) (by rw [hbEq]; exact hb)
    (by rw [ops9_size]; decide) (fun k hk => by
      rw [ops9_c0 (3 + k) (by omega)]; exact ops9_c0_half k hk)
  rw [haEq, hbEq] at hP1
  have hBridge : RunsTo 2
      { ops := v2FnOps_9, ip := 29, codeSep := cs,
        stack := encodeScriptNum d01r0 :: encodeScriptNum s01 :: hi16 :: encodeScriptNum (Int.ofNat s2) ::
                 encodeScriptNum (Int.ofNat s1) :: encodeScriptNum C01 ::
                 encodeScriptNum C1 :: encodeScriptNum C0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_9, ip := 31, codeSep := cs,
        stack := hi16 :: encodeScriptNum s01 :: encodeScriptNum (Int.ofNat s2) ::
                 encodeScriptNum (Int.ofNat s1) :: encodeScriptNum C01 ::
                 encodeScriptNum C1 :: encodeScriptNum C0 :: rest,
        altStack := encodeScriptNum d01r0 :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_toAlt hact (by decide) rfl
    apply rt_swap hact (by decide) rfl
    exact runsTo_refl _
  have hP2 := fn9_half_pair tx idx cfg fnOut hcfg cs 31 ctrl hact hi16 (encodeScriptNum s01) s2
    (encodeScriptNum (Int.ofNat s1) :: encodeScriptNum C01 :: encodeScriptNum C1 :: encodeScriptNum C0 :: rest)
    (encodeScriptNum d01r0 :: altOut) hhiSz hs2 (by rw [hcEq]; exact hc) (by rw [hdEq]; exact hd)
    (by rw [ops9_size]; decide) (fun k hk => by
      have hidx : 31 + k = 30 + (1 + k) := by omega
      simp only [hidx]
      rw [ops9_c1 (1 + k) (by omega)]; exact ops9_c1_half k hk)
  rw [hcEq, hdEq] at hP2
  -- Bounds for Level 1 (ops 57..96)
  have hd01C : FpCanon d01r0 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hd23C : FpCanon d23r2 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hddC : FpCanon dd := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hdsC : FpCanon ds := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hfsd : FitsNum sd := fitsNum_of_nonneg_lt (bound := 2 * P) (Int.add_nonneg hd23C.1 hd01C.1) (by have := hd23C.2; have := hd01C.2; omega) (by decide)
  have hPpos : (0 : Int) < P := pGoldilocks_pos
  have hfdsub : FitsNum (d23r2 - d01r0) :=
    fitsNum_sub_bound hd23C.1 (by have := hd23C.2; omega) hd01C.1 (by have := hd01C.2; omega)
  have hfdsubP : FitsNum (d23r2 - d01r0 + P) := fitsNum_of_nonneg_lt (bound := 2 * P)
    (by have := hd01C.2; have := hd23C.1; omega) (by have := hd23C.2; have := hd01C.1; omega) (by decide)
  have hfs1 : FitsNum (Int.ofNat s1) := fitsNum_small s1 (by omega)
  have hfddsh : FitsNum ((d23r2 - d01r0 + P) * Int.ofNat (2 ^ s1)) :=
    fitsNum_shift_mul (by have := hd01C.2; have := hd23C.1; omega) (by have := hd23C.2; have := hd01C.1; have : (0 : Int) < P := pGoldilocks_pos; omega) hs1
  have htmdd : Int.tmod ((d23r2 - d01r0 + P) * Int.ofNat (2 ^ s1)) P = dd :=
    tmod_eq_emod_nonneg (Int.mul_nonneg (by have := hd01C.2; have := hd23C.1; omega) (Int.natCast_nonneg _))
  have hpackBd : ∀ e : EF3, e.canonical → 0 ≤ pack17 e ∧ pack17 e < B136 * B272 := fun e he => by
    unfold pack17; exact (colsk_elem_bound e he).1
  have hC0b := hpackBd c0 hc0; have hC1b := hpackBd c1 hc1; have hC01b := hpackBd c01 hc01
  have hmulPack : ∀ u C : Int, 0 ≤ u → u < 2 * P → (0 ≤ C ∧ C < B136 * B272) →
      0 ≤ u * C ∧ u * C < (2 * P) * (B136 * B272) := fun u C hu0 hu1 hC =>
    ⟨Int.mul_nonneg hu0 hC.1, by
      have h1 : u * C ≤ (2 * P) * C := Int.mul_le_mul_of_nonneg_right (by omega) hC.1
      have h2 : (2 * P) * C < (2 * P) * (B136 * B272) := Int.mul_lt_mul_of_pos_left hC.2 (by decide)
      omega⟩
  have hmdd := hmulPack dd C01 hddC.1 (by have := hddC.2; have : (0 : Int) < P := pGoldilocks_pos; omega) hC01b
  have hmsd := hmulPack sd C0 (Int.add_nonneg hd23C.1 hd01C.1) (by have := hd23C.2; have := hd01C.2; omega) hC0b
  have hmds := hmulPack ds C1 hdsC.1 (by have := hdsC.2; have : (0 : Int) < P := pGoldilocks_pos; omega) hC1b
  have hfmdd : FitsNum (dd * C01) := fitsNum_of_nonneg_lt (bound := (2 * P) * (B136 * B272)) hmdd.1 hmdd.2 (by decide)
  have hfmsd : FitsNum (sd * C0) := fitsNum_of_nonneg_lt (bound := (2 * P) * (B136 * B272)) hmsd.1 hmsd.2 (by decide)
  have hfmds : FitsNum (ds * C1) := fitsNum_of_nonneg_lt (bound := (2 * P) * (B136 * B272)) hmds.1 hmds.2 (by decide)
  have hfalt : FitsNum (dd * C01 + sd * C0) :=
    fitsNum_of_nonneg_lt (bound := 2 * ((2 * P) * (B136 * B272))) (Int.add_nonneg hmdd.1 hmsd.1) (by omega) (by decide)
  have hfs01 : FitsNum s01 := fitsNum_of_nonneg_lt (bound := 2 * P) (Int.add_nonneg hb.1 ha.1) (by have := ha.2; have := hb.2; omega) (by decide)
  have hfs23 : FitsNum s23 := fitsNum_of_nonneg_lt (bound := 2 * P) (Int.add_nonneg hd.1 hc.1) (by have := hc.2; have := hd.2; omega) (by decide)
  have hfs0123 : FitsNum (s01 + s23) := fitsNum_of_nonneg_lt (bound := 4 * P)
    (by dsimp [s01, s23]; have := ha.1; have := hb.1; have := hc.1; have := hd.1; omega)
    (by dsimp [s01, s23]; have := ha.2; have := hb.2; have := hc.2; have := hd.2; omega) (by decide)
  have hfssub : FitsNum (s23 - s01) :=
    fitsNum_sub_bound (Int.add_nonneg hd.1 hc.1) (by have := hc.2; have := hd.2; omega)
      (Int.add_nonneg hb.1 ha.1) (by have := ha.2; have := hb.2; omega)
  have hfssub2P : FitsNum (s23 - s01 + 2 * P) := fitsNum_of_nonneg_lt (bound := 4 * P)
    (by dsimp [s01, s23]; have := ha.2; have := hb.2; have := hc.1; have := hd.1; omega)
    (by dsimp [s01, s23]; have := ha.1; have := hb.1; have := hc.2; have := hd.2; omega) (by decide)
  have hfdssh : FitsNum ((s23 - s01 + 2 * P) * Int.ofNat (2 ^ s1)) :=
    fitsNum_shift_mul
      (by dsimp [s01, s23]; have := ha.2; have := hb.2; have := hc.1; have := hd.1; omega)
      (by dsimp [s01, s23]; have := ha.1; have := hb.1; have := hc.2; have := hd.2; omega) hs1
  have htmds : Int.tmod ((s23 - s01 + 2 * P) * Int.ofNat (2 ^ s1)) P = ds :=
    tmod_eq_emod_nonneg (Int.mul_nonneg (by dsimp [s01, s23]; have := ha.2; have := hb.2; have := hc.1; have := hd.1; omega) (Int.natCast_nonneg _))
  have hfsadd : FitsNum ((s01 + s23) + ds * C1) :=
    fitsNum_of_nonneg_lt (bound := 4 * P + (2 * P) * (B136 * B272))
      (Int.add_nonneg (by dsimp [s01, s23]; have := ha.1; have := hb.1; have := hc.1; have := hd.1; omega) hmds.1)
      (by dsimp [s01, s23]; have := ha.2; have := hb.2; have := hc.2; have := hd.2; omega) (by decide)
  have hfout : FitsNum (((s01 + s23) + ds * C1) + (dd * C01 + sd * C0)) :=
    packedBound_fitsNum (by decide) (quadStepSpec_packedBound c0 c1 c01 s1 s2 s0 q hc0 hc1 hc01 ha hb hc hd)
  have hP3 : RunsTo 22
      { ops := v2FnOps_9, ip := 57, codeSep := cs,
        stack := encodeScriptNum d23r2 :: encodeScriptNum s23 :: encodeScriptNum s01 ::
                 encodeScriptNum (Int.ofNat s1) :: encodeScriptNum C01 ::
                 encodeScriptNum C1 :: encodeScriptNum C0 :: rest,
        altStack := encodeScriptNum d01r0 :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_9, ip := 79, codeSep := cs,
        stack := encodeScriptNum s23 :: encodeScriptNum s01 ::
                 encodeScriptNum (Int.ofNat s1) :: encodeScriptNum C01 ::
                 encodeScriptNum C1 :: encodeScriptNum C0 :: rest,
        altStack := encodeScriptNum (dd * C01 + sd * C0) :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))) (by decide)
    apply rt_fromAlt hact (by decide) rfl
    apply rt_2dup hact (by decide) rfl
    apply rt_add hcfg hact (by decide) rfl (fitsNum_canon hd23C) (fitsNum_canon hd01C) hfsd
    apply rt_rot hact (by decide) rfl
    apply rt_rot hact (by decide) rfl
    apply rt_sub hcfg hact (by decide) rfl (fitsNum_canon hd23C) (fitsNum_canon hd01C) hfdsub
    apply rt_push (.direct 9) pGoldilocksBytes hcfg hact (by decide) rfl (by decide) (by decide)
    rw [← encodeScriptNum_pGoldilocks]
    apply rt_add hcfg hact (by decide) rfl hfdsub fitsNum_P hfdsubP
    apply rt_smallInt 4 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) rfl
    apply rt_lshift hcfg hact (by decide) rfl hfdsubP hfs1 (by omega) hfddsh
    apply rt_push (.direct 9) pGoldilocksBytes hcfg hact (by decide) rfl (by decide) (by decide)
    rw [← encodeScriptNum_pGoldilocks]
    apply rt_mod hcfg hact (by decide) rfl hfddsh fitsNum_P pGoldilocks_ne_zero (by rw [htmdd]; exact fitsNum_canon hddC)
    rw [htmdd]
    apply rt_smallInt 5 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
    apply rt_mul hcfg hact (by decide) rfl (fitsNum_canon hddC) (fitsNum_pack17 hc01) hfmdd
    apply rt_swap hact (by decide) rfl
    apply rt_smallInt 7 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) rfl
    apply rt_mul hcfg hact (by decide) rfl hfsd (fitsNum_pack17 hc0) hfmsd
    apply rt_add hcfg hact (by decide) rfl hfmdd hfmsd hfalt
    apply rt_toAlt hact (by decide) rfl
    exact runsTo_refl _
  have hP4 : RunsTo 18
      { ops := v2FnOps_9, ip := 79, codeSep := cs,
        stack := encodeScriptNum s23 :: encodeScriptNum s01 ::
                 encodeScriptNum (Int.ofNat s1) :: encodeScriptNum C01 ::
                 encodeScriptNum C1 :: encodeScriptNum C0 :: rest,
        altStack := encodeScriptNum (dd * C01 + sd * C0) :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_9, ip := 97, codeSep := cs,
        stack := encodeScriptNum (WhirD13V2Spec.quadStepSpec c0 c1 c01 s1 s2 s0 q) ::
                 encodeScriptNum C01 :: encodeScriptNum C1 :: encodeScriptNum C0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))) (by decide)
    apply rt_2dup hact (by decide) rfl
    apply rt_add hcfg hact (by decide) rfl hfs01 hfs23 hfs0123
    apply rt_rot hact (by decide) rfl
    apply rt_rot hact (by decide) rfl
    apply rt_swap hact (by decide) rfl
    apply rt_sub hcfg hact (by decide) rfl hfs23 hfs01 hfssub
    apply rt_push (.direct 9) p2GoldilocksBytes hcfg hact (by decide) rfl (by decide) (by decide)
    rw [← encodeScriptNum_2P]
    apply rt_add hcfg hact (by decide) rfl hfssub fitsNum_2P hfssub2P
    apply rt_rot hact (by decide) rfl
    apply rt_lshift hcfg hact (by decide) rfl hfssub2P hfs1 (by omega) hfdssh
    apply rt_push (.direct 9) pGoldilocksBytes hcfg hact (by decide) rfl (by decide) (by decide)
    rw [← encodeScriptNum_pGoldilocks]
    apply rt_mod hcfg hact (by decide) rfl hfdssh fitsNum_P pGoldilocks_ne_zero (by rw [htmds]; exact fitsNum_canon hdsC)
    rw [htmds]
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
    apply rt_mul hcfg hact (by decide) rfl (fitsNum_canon hdsC) (fitsNum_pack17 hc1) hfmds
    apply rt_add hcfg hact (by decide) rfl hfs0123 hfmds hfsadd
    apply rt_fromAlt hact (by decide) rfl
    apply rt_add hcfg hact (by decide) rfl hfsadd hfalt hfout
    exact runsTo_refl _
  exact rt_cast_cost (by decide)
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hP0 hP1) hBridge) hP2) hP3) hP4)

/-! ## Section 3: `v2FnBody_101` (`T0_FOLD4`, 345 B, 230 ops) -/

private theorem pairkSigned_packedBound {M : Nat} {r : EF3} {ybi lo hi : Int} {s : Nat} {neg : Bool}
    (hr : r.canonical) (hlo : PackedBound M lo) (hhi : PackedBound M hi) :
    PackedBound (2 * M + 3 * PNat ^ 2) (pairkSigned r ybi s neg lo hi) := by
  unfold pairkSigned; cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact pairkSpec_packedBound hr hlo hhi
  · exact pairkSpec_packedBound hr hhi hlo

private theorem unpack17_pairkSigned {M : Nat} {r : EF3} {ybi lo hi : Int} {s : Nat} {neg : Bool}
    (hr : r.canonical) (hybi : FpCanon ybi) (hM : M ≤ 54 * PNat ^ 2)
    (hlo : PackedBound M lo) (hhi : PackedBound M hi) :
    let rot := if neg then (P - Int.ofNat (2 ^ s) % P) % P else Int.ofNat (2 ^ s) % P
    unpack17 (pairkSigned r ybi s neg lo hi) =
      WhirD13Spec.pairkSpec (unpack17 lo) (unpack17 hi) r ((ybi * rot) % P) := by
  dsimp only; unfold pairkSigned
  have hxiEq : (if (s == 0) = true then ybi else (ybi * Int.ofNat (2 ^ s)) % P) = (ybi * Int.ofNat (2 ^ s)) % P := by
    cases s with
    | zero =>
      simp only [beq_self_eq_true, ↓reduceIte, Nat.pow_zero]
      change ybi = (ybi * 1) % P
      rw [Int.mul_one]
      exact (Int.emod_eq_of_lt hybi.1 hybi.2).symm
    | succ m =>
      have : ((m + 1) == 0) = false := rfl
      rw [this]; rfl
  rw [hxiEq]
  cases neg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [unpack17_pairkSpec hr hM hlo hhi]
    have hmul : (ybi * (Int.ofNat (2 ^ s) % P)) % P = (ybi * Int.ofNat (2 ^ s)) % P :=
      emod_mul_congr rfl (Int.emod_emod _ P)
    rw [hmul]
  | true =>
    simp only [↓reduceIte]
    rw [unpack17_pairkSpec hr hM hhi hlo]
    unfold WhirD13Spec.pairkSpec
    have haddC : EF3.add (unpack17 hi) (unpack17 lo) = EF3.add (unpack17 lo) (unpack17 hi) := by
      unfold EF3.add fAdd; congr 1 <;> (congr 1; omega)
    have hsc : EF3.scale (EF3.sub (unpack17 hi) (unpack17 lo)) ((ybi * Int.ofNat (2 ^ s)) % P) =
               EF3.scale (EF3.sub (unpack17 lo) (unpack17 hi)) ((ybi * ((P - Int.ofNat (2 ^ s) % P) % P)) % P) := by
      unfold EF3.scale EF3.sub fSub fMul
      have hlane : ∀ u v : Int,
          (((v - u + P) % P) * ((ybi * Int.ofNat (2 ^ s)) % P)) % P =
          (((u - v + P) % P) * ((ybi * ((P - Int.ofNat (2 ^ s) % P) % P)) % P)) % P := fun u v => by
        have h1 : (((v - u + P) % P) * ((ybi * Int.ofNat (2 ^ s)) % P)) % P =
                  ((v - u) * (ybi * Int.ofNat (2 ^ s))) % P :=
          emod_mul_congr (by rw [Int.emod_emod, emod_add_P]) (Int.emod_emod _ P)
        have hneg : ((P - Int.ofNat (2 ^ s) % P) % P) % P = (-Int.ofNat (2 ^ s)) % P := by
          rw [Int.emod_emod]
          have hsub : P - Int.ofNat (2 ^ s) % P = -(Int.ofNat (2 ^ s) % P) + P := by omega
          rw [hsub, emod_add_P]
          have hdiv := Int.mul_ediv_add_emod (Int.ofNat (2 ^ s)) P
          have heq : -Int.ofNat (2 ^ s) = -(Int.ofNat (2 ^ s) % P) + (-(Int.ofNat (2 ^ s) / P)) * P := by
            rw [Int.neg_mul, Int.mul_comm P] at *; omega
          rw [heq, Int.add_mul_emod_self_right]
        have h2 : (((u - v + P) % P) * ((ybi * ((P - Int.ofNat (2 ^ s) % P) % P)) % P)) % P =
                  ((u - v) * (ybi * (-Int.ofNat (2 ^ s)))) % P :=
          emod_mul_congr (by rw [Int.emod_emod, emod_add_P]) (by rw [Int.emod_emod]; exact emod_mul_congr rfl hneg)
        rw [h1, h2]; congr 1
        rw [Int.mul_neg ybi, Int.mul_neg, ← Int.neg_mul]; congr 1; omega
      congr 1 <;> exact hlane _ _
    rw [haddC, hsc]

private theorem foldLevelPacked_props (r : EF3) (ybi : Int) (M : Nat) (sched : List (Nat × Bool)) (ws : List Int)
    (hr : r.canonical) (hybi : FpCanon ybi) (hM : M ≤ 54 * PNat ^ 2)
    (hlen : ws.length = 2 * sched.length) (hws : ∀ w ∈ ws, PackedBound M w) :
    (foldLevelPacked r ybi sched ws).length = sched.length ∧
    (∀ v ∈ foldLevelPacked r ybi sched ws, PackedBound (2 * M + 3 * PNat ^ 2) v) ∧
    (foldLevelPacked r ybi sched ws).map unpack17 = foldLevelEF3 r ybi sched (ws.map unpack17) := by
  induction sched generalizing ws with
  | nil =>
    cases ws with
    | nil => exact ⟨rfl, fun _ h => by simp [foldLevelPacked] at h, rfl⟩
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    rcases p with ⟨s, neg⟩
    cases ws with
    | nil => simp at hlen
    | cons hi rest1 =>
      cases rest1 with
      | nil => simp at hlen; omega
      | cons lo tail =>
        have hhi : PackedBound M hi := hws hi (List.Mem.head _)
        have hlo : PackedBound M lo := hws lo (List.Mem.tail _ (List.Mem.head _))
        have htail : ∀ w ∈ tail, PackedBound M w := fun w hw => hws w (List.Mem.tail _ (List.Mem.tail _ hw))
        have ⟨hL, hB, hU⟩ := ih tail (by simp at hlen ⊢; omega) htail
        refine ⟨by simp [foldLevelPacked, hL], ?_, ?_⟩
        · intro v hv
          simp only [foldLevelPacked, List.mem_cons] at hv
          rcases hv with rfl | hmem
          · exact pairkSigned_packedBound hr hlo hhi
          · exact hB v hmem
        · simp only [foldLevelPacked, foldLevelEF3, List.map_cons]
          rw [unpack17_pairkSigned hr hybi hM hlo hhi, hU]

/-- Exact output limb bound `109·P² < 2^135` for `t0Fold4Spec` on 16 `PackedBound (4·P²)` inputs. -/
theorem t0Fold4Spec_packedBound (a2 a3 a4 a5 : EF3) (ybi2 ybi3 ybi4 ybi5 : Int) (ws : List Int)
    (ha2 : a2.canonical) (ha3 : a3.canonical) (ha4 : a4.canonical) (ha5 : a5.canonical)
    (hy2 : FpCanon ybi2) (hy3 : FpCanon ybi3) (hy4 : FpCanon ybi4) (hy5 : FpCanon ybi5)
    (hlen : ws.length = 16) (hws : ∀ w ∈ ws, PackedBound (4 * PNat ^ 2) w) :
    PackedBound (109 * PNat ^ 2) (t0Fold4Spec a2 a3 a4 a5 ybi2 ybi3 ybi4 ybi5 ws) := by
  have ⟨hl2, hb2, _⟩ := foldLevelPacked_props a2 ybi2 (4 * PNat ^ 2) t0Sched4 ws ha2 hy2 (by omega) hlen hws
  have hb2' : ∀ v ∈ foldLevelPacked a2 ybi2 t0Sched4 ws, PackedBound (11 * PNat ^ 2) v :=
    fun v hv => packedBound_mono (by omega) (hb2 v hv)
  have ⟨hl3, hb3, _⟩ := foldLevelPacked_props a3 ybi3 (11 * PNat ^ 2) t0Sched3 _ ha3 hy3 (by omega) (by rw [hl2]; decide) hb2'
  have hb3' : ∀ v ∈ foldLevelPacked a3 ybi3 t0Sched3 _, PackedBound (25 * PNat ^ 2) v :=
    fun v hv => packedBound_mono (by omega) (hb3 v hv)
  have ⟨hl4, hb4, _⟩ := foldLevelPacked_props a4 ybi4 (25 * PNat ^ 2) t0Sched2 _ ha4 hy4 (by omega) (by rw [hl3]; decide) hb3'
  have hb4' : ∀ v ∈ foldLevelPacked a4 ybi4 t0Sched2 _, PackedBound (53 * PNat ^ 2) v :=
    fun v hv => packedBound_mono (by omega) (hb4 v hv)
  have ⟨hl5, hb5, _⟩ := foldLevelPacked_props a5 ybi5 (53 * PNat ^ 2) t0Sched1 _ ha5 hy5 (by omega) (by rw [hl4]; decide) hb4'
  unfold t0Fold4Spec; dsimp only
  cases h : foldLevelPacked a5 ybi5 t0Sched1 (foldLevelPacked a4 ybi4 t0Sched2 (foldLevelPacked a3 ybi3 t0Sched3 (foldLevelPacked a2 ybi2 t0Sched4 ws))) with
  | nil => rw [h] at hl5; simp [t0Sched1] at hl5
  | cons x _ =>
    simp only [List.headD_cons]
    exact packedBound_mono (by omega) (hb5 x (by rw [h]; exact List.Mem.head _))

/-- Exact `EF3` mathematical equivalence of `t0Fold4Spec` to `t0Fold4EF3`! -/
theorem unpack17_t0Fold4Spec (a2 a3 a4 a5 : EF3) (ybi2 ybi3 ybi4 ybi5 : Int) (ws : List Int)
    (ha2 : a2.canonical) (ha3 : a3.canonical) (ha4 : a4.canonical) (ha5 : a5.canonical)
    (hy2 : FpCanon ybi2) (hy3 : FpCanon ybi3) (hy4 : FpCanon ybi4) (hy5 : FpCanon ybi5)
    (hlen : ws.length = 16) (hws : ∀ w ∈ ws, PackedBound (4 * PNat ^ 2) w) :
    unpack17 (t0Fold4Spec a2 a3 a4 a5 ybi2 ybi3 ybi4 ybi5 ws) =
      t0Fold4EF3 a2 a3 a4 a5 ybi2 ybi3 ybi4 ybi5 (ws.map unpack17) := by
  have ⟨hl2, hb2, hu2⟩ := foldLevelPacked_props a2 ybi2 (4 * PNat ^ 2) t0Sched4 ws ha2 hy2 (by omega) hlen hws
  have hb2' : ∀ v ∈ foldLevelPacked a2 ybi2 t0Sched4 ws, PackedBound (11 * PNat ^ 2) v :=
    fun v hv => packedBound_mono (by omega) (hb2 v hv)
  have ⟨hl3, hb3, hu3⟩ := foldLevelPacked_props a3 ybi3 (11 * PNat ^ 2) t0Sched3 _ ha3 hy3 (by omega) (by rw [hl2]; decide) hb2'
  have hb3' : ∀ v ∈ foldLevelPacked a3 ybi3 t0Sched3 _, PackedBound (25 * PNat ^ 2) v :=
    fun v hv => packedBound_mono (by omega) (hb3 v hv)
  have ⟨hl4, hb4, hu4⟩ := foldLevelPacked_props a4 ybi4 (25 * PNat ^ 2) t0Sched2 _ ha4 hy4 (by omega) (by rw [hl3]; decide) hb3'
  have hb4' : ∀ v ∈ foldLevelPacked a4 ybi4 t0Sched2 _, PackedBound (53 * PNat ^ 2) v :=
    fun v hv => packedBound_mono (by omega) (hb4 v hv)
  have ⟨hl5, _, hu5⟩ := foldLevelPacked_props a5 ybi5 (53 * PNat ^ 2) t0Sched1 _ ha5 hy5 (by omega) (by rw [hl4]; decide) hb4'
  unfold t0Fold4Spec t0Fold4EF3; dsimp only
  rw [← hu2, ← hu3, ← hu4, ← hu5]
  cases h : foldLevelPacked a5 ybi5 t0Sched1 (foldLevelPacked a4 ybi4 t0Sched2 (foldLevelPacked a3 ybi3 t0Sched3 (foldLevelPacked a2 ybi2 t0Sched4 ws))) with
  | nil => rw [h] at hl5; simp [t0Sched1] at hl5
  | cons x _ => simp

private def v2FnOps_101_c0 : Array Opcode :=
  #[
    .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]),
    .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x3c]), .opLShiftNum, .push (.direct 9) pGoldilocksBytes,
    .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 10,
    .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 12, .opLShiftNum,
    .push (.direct 9) pGoldilocksBytes, .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll,
    .opSmallInt 10, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x54]),
    .opLShiftNum, .push (.direct 9) pGoldilocksBytes, .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6,
    .opRoll, .opSmallInt 10, .opInvoke, .opToAltStack
  ]

private def v2FnOps_101_c1 : Array Opcode :=
  #[
    .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x24]), .opLShiftNum, .push (.direct 9) pGoldilocksBytes, .opMod,
    .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke,
    .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opLShiftNum, .push (.direct 9) pGoldilocksBytes,
    .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 10,
    .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opLShiftNum,
    .push (.direct 9) pGoldilocksBytes, .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll,
    .opSmallInt 10, .opInvoke, .opToAltStack
  ]

private def v2FnOps_101_c2 : Array Opcode :=
  #[
    .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opLShiftNum, .push (.direct 9) pGoldilocksBytes, .opMod,
    .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke,
    .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 6,
    .opRoll, .opSmallInt 10, .opInvoke, .opToAltStack, .op2Drop, .op2Drop,
    .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack,
    .opFromAltStack, .opFromAltStack
  ]

private def v2FnOps_101_c3 : Array Opcode :=
  #[
    .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]),
    .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opLShiftNum, .push (.direct 9) pGoldilocksBytes,
    .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 10,
    .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opLShiftNum,
    .push (.direct 9) pGoldilocksBytes, .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll,
    .opSmallInt 10, .opInvoke, .opToAltStack
  ]

private def v2FnOps_101_c4 : Array Opcode :=
  #[
    .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opLShiftNum, .push (.direct 9) pGoldilocksBytes, .opMod,
    .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke,
    .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 6,
    .opRoll, .opSmallInt 10, .opInvoke, .opToAltStack, .op2Drop, .op2Drop,
    .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack
  ]

private def v2FnOps_101_c5 : Array Opcode :=
  #[
    .opFromAltStack, .opSmallInt 10, .opPick, .opSmallInt 10, .opPick, .opSmallInt 10,
    .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opLShiftNum, .push (.direct 9) pGoldilocksBytes,
    .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 10,
    .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 6, .opRoll,
    .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke, .opToAltStack, .op2Drop,
    .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 5, .opPick,
    .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 3, .opPick,
    .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke,
    .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack
  ]

def v2FnOps_101 : Array Opcode :=
  v2FnOps_101_c0 ++ v2FnOps_101_c1 ++ v2FnOps_101_c2 ++ v2FnOps_101_c3 ++ v2FnOps_101_c4 ++ v2FnOps_101_c5

private def v2FnBody_101_bChunks : List (List UInt8) :=
  [
    [0x6c, 0x01, 0x1c, 0x79, 0x01, 0x1c, 0x79, 0x01, 0x1c, 0x79, 0x53, 0x79, 0x01, 0x3c, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x53, 0x79, 0x5c, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x54, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x5a, 0x8a, 0x6b],
    [0x53, 0x79, 0x01, 0x24, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x18, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x48, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x5a, 0x8a, 0x6b],
    [0x53, 0x79, 0x01, 0x30, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x53, 0x79, 0x56, 0x7a, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c],
    [0x6c, 0x01, 0x11, 0x79, 0x01, 0x11, 0x79, 0x01, 0x11, 0x79, 0x53, 0x79, 0x01, 0x18, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x48, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x5a, 0x8a, 0x6b],
    [0x53, 0x79, 0x01, 0x30, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x53, 0x79, 0x56, 0x7a, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x6c],
    [0x6c, 0x5a, 0x79, 0x5a, 0x79, 0x5a, 0x79, 0x53, 0x79, 0x01, 0x30, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x53, 0x79, 0x56, 0x7a, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x53, 0x79, 0x56, 0x7a, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c]
  ]

set_option maxRecDepth 2500 in
theorem decode_v2FnBody_101 : decodeBytecode v2FnBody_101 = some v2FnOps_101 := by
  apply decode_of_chunks_eq v2FnBody_101 v2FnOps_101 v2FnBody_101_bChunks
    [v2FnOps_101_c0, v2FnOps_101_c1, v2FnOps_101_c2, v2FnOps_101_c3, v2FnOps_101_c4, v2FnOps_101_c5]
  · decide
  · simp [v2FnOps_101]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp [v2FnBody_101_bChunks] at h1; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [v2FnBody_101_bChunks, List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)

theorem v2FnLookup_101 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x65]) = some v2FnBody_101 := rfl

private theorem ops101_size : v2FnOps_101.size = 230 := by
  simp only [v2FnOps_101, Array.size_append]; decide

private theorem ops101_c0 (i : Nat) (hi : i < 46) :
    v2FnOps_101[i]'(by rw [ops101_size]; omega) = v2FnOps_101_c0[i]'hi := by
  have s0 : v2FnOps_101_c0.size = 46 := by decide
  have s1 : (v2FnOps_101_c0 ++ v2FnOps_101_c1).size = 85 := by simp [Array.size_append]; decide
  have s2 : (v2FnOps_101_c0 ++ v2FnOps_101_c1 ++ v2FnOps_101_c2).size = 117 := by simp [Array.size_append]; decide
  have s3 : (v2FnOps_101_c0 ++ v2FnOps_101_c1 ++ v2FnOps_101_c2 ++ v2FnOps_101_c3).size = 150 := by simp [Array.size_append]; decide
  have s4 : (v2FnOps_101_c0 ++ v2FnOps_101_c1 ++ v2FnOps_101_c2 ++ v2FnOps_101_c3 ++ v2FnOps_101_c4).size = 178 := by simp [Array.size_append]; decide
  unfold v2FnOps_101
  rw [Array.getElem_append_left (by omega), Array.getElem_append_left (by omega),
      Array.getElem_append_left (by omega), Array.getElem_append_left (by omega),
      Array.getElem_append_left (by omega)]; rfl

private theorem ops101_c1 (i : Nat) (hi : i < 39) :
    v2FnOps_101[46 + i]'(by rw [ops101_size]; omega) = v2FnOps_101_c1[i]'hi := by
  have s0 : v2FnOps_101_c0.size = 46 := by decide
  have s1 : (v2FnOps_101_c0 ++ v2FnOps_101_c1).size = 85 := by simp [Array.size_append]; decide
  have s2 : (v2FnOps_101_c0 ++ v2FnOps_101_c1 ++ v2FnOps_101_c2).size = 117 := by simp [Array.size_append]; decide
  have s3 : (v2FnOps_101_c0 ++ v2FnOps_101_c1 ++ v2FnOps_101_c2 ++ v2FnOps_101_c3).size = 150 := by simp [Array.size_append]; decide
  have s4 : (v2FnOps_101_c0 ++ v2FnOps_101_c1 ++ v2FnOps_101_c2 ++ v2FnOps_101_c3 ++ v2FnOps_101_c4).size = 178 := by simp [Array.size_append]; decide
  unfold v2FnOps_101
  rw [Array.getElem_append_left (by omega), Array.getElem_append_left (by omega),
      Array.getElem_append_left (by omega), Array.getElem_append_left (by omega),
      Array.getElem_append_right (by omega)]
  simp only [s0, Nat.add_sub_cancel_left]; rfl

private theorem ops101_c2 (i : Nat) (hi : i < 32) :
    v2FnOps_101[85 + i]'(by rw [ops101_size]; omega) = v2FnOps_101_c2[i]'hi := by
  have s1 : (v2FnOps_101_c0 ++ v2FnOps_101_c1).size = 85 := by simp [Array.size_append]; decide
  have s2 : (v2FnOps_101_c0 ++ v2FnOps_101_c1 ++ v2FnOps_101_c2).size = 117 := by simp [Array.size_append]; decide
  have s3 : (v2FnOps_101_c0 ++ v2FnOps_101_c1 ++ v2FnOps_101_c2 ++ v2FnOps_101_c3).size = 150 := by simp [Array.size_append]; decide
  have s4 : (v2FnOps_101_c0 ++ v2FnOps_101_c1 ++ v2FnOps_101_c2 ++ v2FnOps_101_c3 ++ v2FnOps_101_c4).size = 178 := by simp [Array.size_append]; decide
  unfold v2FnOps_101
  rw [Array.getElem_append_left (by omega), Array.getElem_append_left (by omega),
      Array.getElem_append_left (by omega), Array.getElem_append_right (by omega)]
  simp only [s1, Nat.add_sub_cancel_left]; rfl

private theorem ops101_c3 (i : Nat) (hi : i < 33) :
    v2FnOps_101[117 + i]'(by rw [ops101_size]; omega) = v2FnOps_101_c3[i]'hi := by
  have s2 : (v2FnOps_101_c0 ++ v2FnOps_101_c1 ++ v2FnOps_101_c2).size = 117 := by simp [Array.size_append]; decide
  have s3 : (v2FnOps_101_c0 ++ v2FnOps_101_c1 ++ v2FnOps_101_c2 ++ v2FnOps_101_c3).size = 150 := by simp [Array.size_append]; decide
  have s4 : (v2FnOps_101_c0 ++ v2FnOps_101_c1 ++ v2FnOps_101_c2 ++ v2FnOps_101_c3 ++ v2FnOps_101_c4).size = 178 := by simp [Array.size_append]; decide
  unfold v2FnOps_101
  rw [Array.getElem_append_left (by omega), Array.getElem_append_left (by omega),
      Array.getElem_append_right (by omega)]
  simp only [s2, Nat.add_sub_cancel_left]; rfl

private theorem ops101_c4 (i : Nat) (hi : i < 28) :
    v2FnOps_101[150 + i]'(by rw [ops101_size]; omega) = v2FnOps_101_c4[i]'hi := by
  have s3 : (v2FnOps_101_c0 ++ v2FnOps_101_c1 ++ v2FnOps_101_c2 ++ v2FnOps_101_c3).size = 150 := by simp [Array.size_append]; decide
  have s4 : (v2FnOps_101_c0 ++ v2FnOps_101_c1 ++ v2FnOps_101_c2 ++ v2FnOps_101_c3 ++ v2FnOps_101_c4).size = 178 := by simp [Array.size_append]; decide
  unfold v2FnOps_101
  rw [Array.getElem_append_left (by omega), Array.getElem_append_right (by omega)]
  simp only [s3, Nat.add_sub_cancel_left]; rfl

private theorem ops101_c5 (i : Nat) (hi : i < 52) :
    v2FnOps_101[178 + i]'(by rw [ops101_size]; omega) = v2FnOps_101_c5[i]'hi := by
  have s4 : (v2FnOps_101_c0 ++ v2FnOps_101_c1 ++ v2FnOps_101_c2 ++ v2FnOps_101_c3 ++ v2FnOps_101_c4).size = 178 := by simp [Array.size_append]; decide
  unfold v2FnOps_101
  rw [Array.getElem_append_right (by omega)]
  simp only [s4, Nat.add_sub_cancel_left]; rfl

private theorem rt_cast_cost' {c1 c2 : Nat} {s1 s2 : VmState}
    (h : RunsTo c1 s1 s2) (heq : c1 = c2) : RunsTo c2 s1 s2 :=
  rt_cast_cost heq h

/-- One-step push helper for `n ∈ [1, 127]` encoded as 1-byte direct push. -/
private theorem step1_push_u8_lo {ops ip cs sk alt ctrl fn tx idx cfg}
    (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 127)
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .push (.direct 1) (ByteArray.mk #[UInt8.ofNat n]))
    (hmin : isMinimalPush (.direct 1) (ByteArray.mk #[UInt8.ofNat n]) = true) :
    RunsTo 1 { ops, ip, codeSep := cs, stack := sk, altStack := alt, controlStack := ctrl,
               fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := ip + 1, codeSep := cs, stack := encodeScriptNum (Int.ofNat n) :: sk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  rw [encodeScriptNum_u8_lo n h1 h2]
  exact step1_push _ (.direct 1) _ rfl hcfg hact hip hop hmin (by simp)

/-- One-step push helper for `n ∈ [128, 255]` encoded as 2-byte direct push `[n, 0x00]`. -/
private theorem step1_push_u8_hi {ops ip cs sk alt ctrl fn tx idx cfg}
    (n : Nat) (h1 : 128 ≤ n) (h2 : n ≤ 255)
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .push (.direct 2) (ByteArray.mk #[UInt8.ofNat n, 0x00]))
    (hmin : isMinimalPush (.direct 2) (ByteArray.mk #[UInt8.ofNat n, 0x00]) = true) :
    RunsTo 1 { ops, ip, codeSep := cs, stack := sk, altStack := alt, controlStack := ctrl,
               fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := ip + 1, codeSep := cs, stack := encodeScriptNum (Int.ofNat n) :: sk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  rw [encodeScriptNum_u8_hi n h1 h2]
  exact step1_push _ (.direct 2) _ rfl hcfg hact hip hop hmin (by simp)

private theorem fn101_pair_shift (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs ip : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (M : Nat) (hM : M ≤ 54 * PNat ^ 2) (r : EF3) (hr : r.canonical) (ybi : Int) (hybi : FpCanon ybi)
    (s : Nat) (neg : Bool) (hs1 : 1 ≤ s) (hs96 : s ≤ 96)
    (lo hi : Int) (hlo : PackedBound M lo) (hhi : PackedBound M hi)
    (rStk rAlt : List ByteArray)
    (hip : ip + 13 ≤ v2FnOps_101.size)
    (h0 : v2FnOps_101[ip]'(by omega) = .opSmallInt 3)
    (h1 : v2FnOps_101[ip + 1]'(by omega) = .opPick)
    (hPushS : RunsTo 1
      { ops := v2FnOps_101, ip := ip + 2, codeSep := cs,
        stack := encodeScriptNum ybi :: encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 ::
                 encodeScriptNum (colsk r).1 :: encodeScriptNum ybi :: encodeScriptNum hi :: encodeScriptNum lo :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_101, ip := ip + 3, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat s) :: encodeScriptNum ybi :: encodeScriptNum (colsk r).2.2 ::
                 encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: encodeScriptNum ybi ::
                 encodeScriptNum hi :: encodeScriptNum lo :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none })
    (h3 : v2FnOps_101[ip + 3]'(by omega) = .opLShiftNum)
    (h4 : v2FnOps_101[ip + 4]'(by omega) = .push (.direct 9) pGoldilocksBytes)
    (h5 : v2FnOps_101[ip + 5]'(by omega) = .opMod)
    (h6 : v2FnOps_101[ip + 6]'(by omega) = .opSmallInt (if neg then 5 else 6))
    (h7 : v2FnOps_101[ip + 7]'(by omega) = .opRoll)
    (h8 : v2FnOps_101[ip + 8]'(by omega) = .opSmallInt 6)
    (h9 : v2FnOps_101[ip + 9]'(by omega) = .opRoll)
    (h10 : v2FnOps_101[ip + 10]'(by omega) = .opSmallInt 10)
    (h11 : v2FnOps_101[ip + 11]'(by omega) = .opInvoke)
    (h12 : v2FnOps_101[ip + 12]'(by omega) = .opToAltStack) :
    RunsTo 57
      { ops := v2FnOps_101, ip := ip, codeSep := cs,
        stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 ::
                 encodeScriptNum (colsk r).1 :: encodeScriptNum ybi ::
                 encodeScriptNum hi :: encodeScriptNum lo :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_101, ip := ip + 13, codeSep := cs,
        stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 ::
                 encodeScriptNum (colsk r).1 :: encodeScriptNum ybi :: rStk,
        altStack := encodeScriptNum (pairkSigned r ybi s neg lo hi) :: rAlt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk10 := v2FnLookup_of_hasTable htbl v2FnLookup_10
  have hPpos : (0 : Int) < P := pGoldilocks_pos
  have hfsh : FitsNum (ybi * Int.ofNat (2 ^ s)) :=
    fitsNum_shift_mul hybi.1 (by have := hybi.2; omega) (by omega)
  have htm : Int.tmod (ybi * Int.ofNat (2 ^ s)) P = (ybi * Int.ofNat (2 ^ s)) % P :=
    tmod_eq_emod_nonneg (Int.mul_nonneg hybi.1 (Int.natCast_nonneg _))
  let xi := (ybi * Int.ofNat (2 ^ s)) % P
  have hxiC : FpCanon xi := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hsne : (s == 0) = false := by cases s with | zero => omega | succ _ => rfl
  have hPre : RunsTo 2
      { ops := v2FnOps_101, ip := ip, codeSep := cs,
        stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 ::
                 encodeScriptNum (colsk r).1 :: encodeScriptNum ybi ::
                 encodeScriptNum hi :: encodeScriptNum lo :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_101, ip := ip + 2, codeSep := cs,
        stack := encodeScriptNum ybi :: encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 ::
                 encodeScriptNum (colsk r).1 :: encodeScriptNum ybi ::
                 encodeScriptNum hi :: encodeScriptNum lo :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_smallInt 3 hact (by omega) h0
    apply rt_pick hcfg hact (by omega) h1 (fitsNum_small 3 (by decide)) rfl
    exact runsTo_refl _
  have hTail : RunsTo 54
      { ops := v2FnOps_101, ip := ip + 3, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat s) :: encodeScriptNum ybi :: encodeScriptNum (colsk r).2.2 ::
                 encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: encodeScriptNum ybi ::
                 encodeScriptNum hi :: encodeScriptNum lo :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_101, ip := ip + 13, codeSep := cs,
        stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 ::
                 encodeScriptNum (colsk r).1 :: encodeScriptNum ybi :: rStk,
        altStack := encodeScriptNum (pairkSigned r ybi s neg lo hi) :: rAlt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 44 + (1 + 0)))))))))) (by decide)
    apply rt_lshift hcfg hact (by omega) h3 (fitsNum_canon hybi) (fitsNum_small s (by omega)) (by omega) hfsh
    apply rt_push (.direct 9) pGoldilocksBytes hcfg hact (by omega) h4 (by decide) (by decide)
    rw [← encodeScriptNum_pGoldilocks]
    apply rt_mod hcfg hact (by omega) h5 hfsh fitsNum_P pGoldilocks_ne_zero (by rw [htm]; exact fitsNum_canon hxiC)
    rw [htm]
    cases neg with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h6 ⊢
      apply rt_smallInt 6 hact (by omega) h6
      apply rt_roll hcfg hact (by omega) h7 (fitsNum_small 6 (by decide)) rfl
      apply rt_smallInt 6 hact (by omega) h8
      apply rt_roll hcfg hact (by omega) h9 (fitsNum_small 6 (by decide)) rfl
      apply rt_smallInt 10 hact (by omega) h10
      apply rt_invoke cert_v2_fn10_PAIRK hact (by omega) h11 hlk10 decode_v2FnBody_10
        ⟨hcfg, rfl, rfl, rfl, M, r, xi, lo, hi, encodeScriptNum ybi :: rStk, hM, hr, hxiC, hlo, hhi, rfl, rfl⟩
      apply rt_toAlt hact (by omega) h12
      unfold pairkSigned; rw [hsne]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact runsTo_refl _
    | true =>
      simp only [↓reduceIte] at h6 ⊢
      apply rt_smallInt 5 hact (by omega) h6
      apply rt_roll hcfg hact (by omega) h7 (fitsNum_small 5 (by decide)) rfl
      apply rt_smallInt 6 hact (by omega) h8
      apply rt_roll hcfg hact (by omega) h9 (fitsNum_small 6 (by decide)) rfl
      apply rt_smallInt 10 hact (by omega) h10
      apply rt_invoke cert_v2_fn10_PAIRK hact (by omega) h11 hlk10 decode_v2FnBody_10
        ⟨hcfg, rfl, rfl, rfl, M, r, xi, hi, lo, encodeScriptNum ybi :: rStk, hM, hr, hxiC, hhi, hlo, rfl, rfl⟩
      apply rt_toAlt hact (by omega) h12
      unfold pairkSigned; rw [hsne]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre hPushS) hTail)

private theorem fn101_pair_zero (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs ip : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (M : Nat) (hM : M ≤ 54 * PNat ^ 2) (r : EF3) (hr : r.canonical) (ybi : Int) (hybi : FpCanon ybi)
    (lo hi : Int) (hlo : PackedBound M lo) (hhi : PackedBound M hi)
    (rStk rAlt : List ByteArray)
    (hip : ip + 9 ≤ v2FnOps_101.size)
    (h0 : v2FnOps_101[ip]'(by omega) = .opSmallInt 3)
    (h1 : v2FnOps_101[ip + 1]'(by omega) = .opPick)
    (h2 : v2FnOps_101[ip + 2]'(by omega) = .opSmallInt 6)
    (h3 : v2FnOps_101[ip + 3]'(by omega) = .opRoll)
    (h4 : v2FnOps_101[ip + 4]'(by omega) = .opSmallInt 6)
    (h5 : v2FnOps_101[ip + 5]'(by omega) = .opRoll)
    (h6 : v2FnOps_101[ip + 6]'(by omega) = .opSmallInt 10)
    (h7 : v2FnOps_101[ip + 7]'(by omega) = .opInvoke)
    (h8 : v2FnOps_101[ip + 8]'(by omega) = .opToAltStack) :
    RunsTo 53
      { ops := v2FnOps_101, ip := ip, codeSep := cs,
        stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 ::
                 encodeScriptNum (colsk r).1 :: encodeScriptNum ybi ::
                 encodeScriptNum hi :: encodeScriptNum lo :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_101, ip := ip + 9, codeSep := cs,
        stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 ::
                 encodeScriptNum (colsk r).1 :: encodeScriptNum ybi :: rStk,
        altStack := encodeScriptNum (pairkSigned r ybi 0 false lo hi) :: rAlt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk10 := v2FnLookup_of_hasTable htbl v2FnLookup_10
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 44 + (1 + 0))))))))) (by decide)
  apply rt_smallInt 3 hact (by omega) h0
  apply rt_pick hcfg hact (by omega) h1 (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 6 hact (by omega) h2
  apply rt_roll hcfg hact (by omega) h3 (fitsNum_small 6 (by decide)) rfl
  apply rt_smallInt 6 hact (by omega) h4
  apply rt_roll hcfg hact (by omega) h5 (fitsNum_small 6 (by decide)) rfl
  apply rt_smallInt 10 hact (by omega) h6
  apply rt_invoke cert_v2_fn10_PAIRK hact (by omega) h7 hlk10 decode_v2FnBody_10
    ⟨hcfg, rfl, rfl, rfl, M, r, ybi, lo, hi, encodeScriptNum ybi :: rStk, hM, hr, hybi, hlo, hhi, rfl, rfl⟩
  apply rt_toAlt hact (by omega) h8
  unfold pairkSigned; simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
  exact runsTo_refl _

private theorem fn101_level4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (a2 a3 a4 a5 : EF3) (ybi2 : Int) (ha2 : a2.canonical) (hy2 : FpCanon ybi2)
    (w15 w14 w13 w12 w11 w10 w9 w8 w7 w6 w5 w4 w3 w2 w1 w0 : Int)
    (hb : ∀ w ∈ [w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0], PackedBound (4 * PNat ^ 2) w)
    (rest altRest : List ByteArray) :
    let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                   encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                   encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                   encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 :: rest
    let ws := [w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
    RunsTo 469
      { ops := v2FnOps_101, ip := 0, codeSep := cs,
        stack := ws.map encodeScriptNum ++ hoisted,
        altStack := encodeScriptNum ybi2 :: altRest,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_101, ip := 117, codeSep := cs,
        stack := (foldLevelPacked a2 ybi2 t0Sched4 ws).map encodeScriptNum ++ hoisted,
        altStack := altRest,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                 encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                 encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                 encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 :: rest
  have hM : 4 * PNat ^ 2 ≤ 54 * PNat ^ 2 := by omega
  have hw15 := hb w15 (by simp); have hw14 := hb w14 (by simp)
  have hw13 := hb w13 (by simp); have hw12 := hb w12 (by simp)
  have hw11 := hb w11 (by simp); have hw10 := hb w10 (by simp)
  have hw9  := hb w9  (by simp); have hw8  := hb w8  (by simp)
  have hw7  := hb w7  (by simp); have hw6  := hb w6  (by simp)
  have hw5  := hb w5  (by simp); have hw4  := hb w4  (by simp)
  have hw3  := hb w3  (by simp); have hw2  := hb w2  (by simp)
  have hw1  := hb w1  (by simp); have hw0  := hb w0  (by simp)
  have h28 : encodeScriptNum (Int.ofNat 28) = ByteArray.mk #[0x1c] := encodeScriptNum_u8_lo 28 (by decide) (by decide)
  have hf28 := fitsNum_small 28 (by decide)
  have hPre : RunsTo 7
      { ops := v2FnOps_101, ip := 0, codeSep := cs,
        stack := [w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0].map encodeScriptNum ++ hoisted,
        altStack := encodeScriptNum ybi2 :: altRest,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_101, ip := 7, codeSep := cs,
        stack := encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 ::
                 encodeScriptNum ybi2 ::
                 ([w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0].map encodeScriptNum ++ hoisted),
        altStack := altRest,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) (by decide)
    apply rt_fromAlt hact (by rw [ops101_size]; decide) (by rw [ops101_c0 0 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c0 1 (by decide)]; rfl) (by decide) (by decide)
    rw [← h28]; apply rt_pick hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c0 2 (by decide)]; rfl) hf28 rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c0 3 (by decide)]; rfl) (by decide) (by decide)
    rw [← h28]; apply rt_pick hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c0 4 (by decide)]; rfl) hf28 rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c0 5 (by decide)]; rfl) (by decide) (by decide)
    rw [← h28]; apply rt_pick hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c0 6 (by decide)]; rfl) hf28 rfl
    exact runsTo_refl _
  let o7 := pairkSigned a2 ybi2 60 false w14 w15
  let o6 := pairkSigned a2 ybi2 12 true  w12 w13
  let o5 := pairkSigned a2 ybi2 84 true  w10 w11
  let o4 := pairkSigned a2 ybi2 36 false w8  w9
  let o3 := pairkSigned a2 ybi2 24 false w6  w7
  let o2 := pairkSigned a2 ybi2 72 false w4  w5
  let o1 := pairkSigned a2 ybi2 48 true  w2  w3
  let o0 := pairkSigned a2 ybi2 0  false w0  w1
  apply rt_cast_cost'
  · apply runsTo_trans
    · exact hPre
    apply runsTo_trans
    · exact fn101_pair_shift tx idx cfg fnOut hcfg htbl cs 7 ctrl hact _ hM a2 ha2 ybi2 hy2 60 false (by decide) (by decide) w14 w15 hw14 hw15 _ altRest
        (by rw [ops101_size]; decide) (by rw [ops101_c0 7 (by decide)]; rfl) (by rw [ops101_c0 8 (by decide)]; rfl)
        (step1_push_u8_lo 60 (by decide) (by decide) hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c0 9 (by decide)]; rfl) (by decide))
        (by rw [ops101_c0 10 (by decide)]; rfl) (by rw [ops101_c0 11 (by decide)]; rfl) (by rw [ops101_c0 12 (by decide)]; rfl)
        (by rw [ops101_c0 13 (by decide)]; rfl) (by rw [ops101_c0 14 (by decide)]; rfl) (by rw [ops101_c0 15 (by decide)]; rfl)
        (by rw [ops101_c0 16 (by decide)]; rfl) (by rw [ops101_c0 17 (by decide)]; rfl) (by rw [ops101_c0 18 (by decide)]; rfl)
        (by rw [ops101_c0 19 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn101_pair_shift tx idx cfg fnOut hcfg htbl cs 20 ctrl hact _ hM a2 ha2 ybi2 hy2 12 true (by decide) (by decide) w12 w13 hw12 hw13 _ _
        (by rw [ops101_size]; decide) (by rw [ops101_c0 20 (by decide)]; rfl) (by rw [ops101_c0 21 (by decide)]; rfl)
        (step1_smallInt _ 12 rfl hact (by dsimp; rw [ops101_size]; decide) (by rw [ops101_c0 22 (by decide)]; rfl))
        (by rw [ops101_c0 23 (by decide)]; rfl) (by rw [ops101_c0 24 (by decide)]; rfl) (by rw [ops101_c0 25 (by decide)]; rfl)
        (by rw [ops101_c0 26 (by decide)]; rfl) (by rw [ops101_c0 27 (by decide)]; rfl) (by rw [ops101_c0 28 (by decide)]; rfl)
        (by rw [ops101_c0 29 (by decide)]; rfl) (by rw [ops101_c0 30 (by decide)]; rfl) (by rw [ops101_c0 31 (by decide)]; rfl)
        (by rw [ops101_c0 32 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn101_pair_shift tx idx cfg fnOut hcfg htbl cs 33 ctrl hact _ hM a2 ha2 ybi2 hy2 84 true (by decide) (by decide) w10 w11 hw10 hw11 _ _
        (by rw [ops101_size]; decide) (by rw [ops101_c0 33 (by decide)]; rfl) (by rw [ops101_c0 34 (by decide)]; rfl)
        (step1_push_u8_lo 84 (by decide) (by decide) hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c0 35 (by decide)]; rfl) (by decide))
        (by rw [ops101_c0 36 (by decide)]; rfl) (by rw [ops101_c0 37 (by decide)]; rfl) (by rw [ops101_c0 38 (by decide)]; rfl)
        (by rw [ops101_c0 39 (by decide)]; rfl) (by rw [ops101_c0 40 (by decide)]; rfl) (by rw [ops101_c0 41 (by decide)]; rfl)
        (by rw [ops101_c0 42 (by decide)]; rfl) (by rw [ops101_c0 43 (by decide)]; rfl) (by rw [ops101_c0 44 (by decide)]; rfl)
        (by rw [ops101_c0 45 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn101_pair_shift tx idx cfg fnOut hcfg htbl cs 46 ctrl hact _ hM a2 ha2 ybi2 hy2 36 false (by decide) (by decide) w8 w9 hw8 hw9 _ _
        (by rw [ops101_size]; decide) (by rw [ops101_c1 0 (by decide)]; rfl) (by rw [ops101_c1 1 (by decide)]; rfl)
        (step1_push_u8_lo 36 (by decide) (by decide) hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c1 2 (by decide)]; rfl) (by decide))
        (by rw [ops101_c1 3 (by decide)]; rfl) (by rw [ops101_c1 4 (by decide)]; rfl) (by rw [ops101_c1 5 (by decide)]; rfl)
        (by rw [ops101_c1 6 (by decide)]; rfl) (by rw [ops101_c1 7 (by decide)]; rfl) (by rw [ops101_c1 8 (by decide)]; rfl)
        (by rw [ops101_c1 9 (by decide)]; rfl) (by rw [ops101_c1 10 (by decide)]; rfl) (by rw [ops101_c1 11 (by decide)]; rfl)
        (by rw [ops101_c1 12 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn101_pair_shift tx idx cfg fnOut hcfg htbl cs 59 ctrl hact _ hM a2 ha2 ybi2 hy2 24 false (by decide) (by decide) w6 w7 hw6 hw7 _ _
        (by rw [ops101_size]; decide) (by rw [ops101_c1 13 (by decide)]; rfl) (by rw [ops101_c1 14 (by decide)]; rfl)
        (step1_push_u8_lo 24 (by decide) (by decide) hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c1 15 (by decide)]; rfl) (by decide))
        (by rw [ops101_c1 16 (by decide)]; rfl) (by rw [ops101_c1 17 (by decide)]; rfl) (by rw [ops101_c1 18 (by decide)]; rfl)
        (by rw [ops101_c1 19 (by decide)]; rfl) (by rw [ops101_c1 20 (by decide)]; rfl) (by rw [ops101_c1 21 (by decide)]; rfl)
        (by rw [ops101_c1 22 (by decide)]; rfl) (by rw [ops101_c1 23 (by decide)]; rfl) (by rw [ops101_c1 24 (by decide)]; rfl)
        (by rw [ops101_c1 25 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn101_pair_shift tx idx cfg fnOut hcfg htbl cs 72 ctrl hact _ hM a2 ha2 ybi2 hy2 72 false (by decide) (by decide) w4 w5 hw4 hw5 _ _
        (by rw [ops101_size]; decide) (by rw [ops101_c1 26 (by decide)]; rfl) (by rw [ops101_c1 27 (by decide)]; rfl)
        (step1_push_u8_lo 72 (by decide) (by decide) hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c1 28 (by decide)]; rfl) (by decide))
        (by rw [ops101_c1 29 (by decide)]; rfl) (by rw [ops101_c1 30 (by decide)]; rfl) (by rw [ops101_c1 31 (by decide)]; rfl)
        (by rw [ops101_c1 32 (by decide)]; rfl) (by rw [ops101_c1 33 (by decide)]; rfl) (by rw [ops101_c1 34 (by decide)]; rfl)
        (by rw [ops101_c1 35 (by decide)]; rfl) (by rw [ops101_c1 36 (by decide)]; rfl) (by rw [ops101_c1 37 (by decide)]; rfl)
        (by rw [ops101_c1 38 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn101_pair_shift tx idx cfg fnOut hcfg htbl cs 85 ctrl hact _ hM a2 ha2 ybi2 hy2 48 true (by decide) (by decide) w2 w3 hw2 hw3 _ _
        (by rw [ops101_size]; decide) (by rw [ops101_c2 0 (by decide)]; rfl) (by rw [ops101_c2 1 (by decide)]; rfl)
        (step1_push_u8_lo 48 (by decide) (by decide) hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c2 2 (by decide)]; rfl) (by decide))
        (by rw [ops101_c2 3 (by decide)]; rfl) (by rw [ops101_c2 4 (by decide)]; rfl) (by rw [ops101_c2 5 (by decide)]; rfl)
        (by rw [ops101_c2 6 (by decide)]; rfl) (by rw [ops101_c2 7 (by decide)]; rfl) (by rw [ops101_c2 8 (by decide)]; rfl)
        (by rw [ops101_c2 9 (by decide)]; rfl) (by rw [ops101_c2 10 (by decide)]; rfl) (by rw [ops101_c2 11 (by decide)]; rfl)
        (by rw [ops101_c2 12 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn101_pair_zero tx idx cfg fnOut hcfg htbl cs 98 ctrl hact _ hM a2 ha2 ybi2 hy2 w0 w1 hw0 hw1 hoisted _
        (by rw [ops101_size]; decide) (by rw [ops101_c2 13 (by decide)]; rfl) (by rw [ops101_c2 14 (by decide)]; rfl)
        (by rw [ops101_c2 15 (by decide)]; rfl) (by rw [ops101_c2 16 (by decide)]; rfl) (by rw [ops101_c2 17 (by decide)]; rfl)
        (by rw [ops101_c2 18 (by decide)]; rfl) (by rw [ops101_c2 19 (by decide)]; rfl) (by rw [ops101_c2 20 (by decide)]; rfl)
        (by rw [ops101_c2 21 (by decide)]; rfl)
    apply rt_2drop hact (by rw [ops101_size]; decide) (by rw [ops101_c2 22 (by decide)]; rfl)
    apply rt_2drop hact (by rw [ops101_size]; decide) (by rw [ops101_c2 23 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops101_size]; decide) (by rw [ops101_c2 24 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops101_size]; decide) (by rw [ops101_c2 25 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops101_size]; decide) (by rw [ops101_c2 26 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops101_size]; decide) (by rw [ops101_c2 27 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops101_size]; decide) (by rw [ops101_c2 28 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops101_size]; decide) (by rw [ops101_c2 29 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops101_size]; decide) (by rw [ops101_c2 30 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops101_size]; decide) (by rw [ops101_c2 31 (by decide)]; rfl)
    exact runsTo_refl _
  · decide

private theorem fn101_level3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (a2 a3 a4 a5 : EF3) (ybi3 : Int) (ha3 : a3.canonical) (hy3 : FpCanon ybi3)
    (u7 u6 u5 u4 u3 u2 u1 u0 : Int)
    (hb : ∀ u ∈ [u7, u6, u5, u4, u3, u2, u1, u0], PackedBound (11 * PNat ^ 2) u)
    (rest altRest : List ByteArray) :
    let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                   encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                   encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                   encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 :: rest
    let us := [u7, u6, u5, u4, u3, u2, u1, u0]
    RunsTo 237
      { ops := v2FnOps_101, ip := 117, codeSep := cs,
        stack := us.map encodeScriptNum ++ hoisted,
        altStack := encodeScriptNum ybi3 :: altRest,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_101, ip := 178, codeSep := cs,
        stack := (foldLevelPacked a3 ybi3 t0Sched3 us).map encodeScriptNum ++ hoisted,
        altStack := altRest,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                 encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                 encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                 encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 :: rest
  have hM : 11 * PNat ^ 2 ≤ 54 * PNat ^ 2 := by omega
  have hu7 := hb u7 (by simp); have hu6 := hb u6 (by simp)
  have hu5 := hb u5 (by simp); have hu4 := hb u4 (by simp)
  have hu3 := hb u3 (by simp); have hu2 := hb u2 (by simp)
  have hu1 := hb u1 (by simp); have hu0 := hb u0 (by simp)
  have h17 : encodeScriptNum (Int.ofNat 17) = ByteArray.mk #[0x11] := encodeScriptNum_u8_lo 17 (by decide) (by decide)
  have hf17 := fitsNum_small 17 (by decide)
  have hPre : RunsTo 7
      { ops := v2FnOps_101, ip := 117, codeSep := cs,
        stack := [u7, u6, u5, u4, u3, u2, u1, u0].map encodeScriptNum ++ hoisted,
        altStack := encodeScriptNum ybi3 :: altRest,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_101, ip := 124, codeSep := cs,
        stack := encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                 encodeScriptNum ybi3 :: ([u7, u6, u5, u4, u3, u2, u1, u0].map encodeScriptNum ++ hoisted),
        altStack := altRest,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) (by decide)
    apply rt_fromAlt hact (by rw [ops101_size]; decide) (by rw [ops101_c3 0 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c3 1 (by decide)]; rfl) (by decide) (by decide)
    rw [← h17]; apply rt_pick hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c3 2 (by decide)]; rfl) hf17 rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c3 3 (by decide)]; rfl) (by decide) (by decide)
    rw [← h17]; apply rt_pick hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c3 4 (by decide)]; rfl) hf17 rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c3 5 (by decide)]; rfl) (by decide) (by decide)
    rw [← h17]; apply rt_pick hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c3 6 (by decide)]; rfl) hf17 rfl
    exact runsTo_refl _
  let o3 := pairkSigned a3 ybi3 24 false u6 u7
  let o2 := pairkSigned a3 ybi3 72 false u4 u5
  let o1 := pairkSigned a3 ybi3 48 true  u2 u3
  let o0 := pairkSigned a3 ybi3 0  false u0 u1
  apply rt_cast_cost'
  · apply runsTo_trans
    · exact hPre
    apply runsTo_trans
    · exact fn101_pair_shift tx idx cfg fnOut hcfg htbl cs 124 ctrl hact _ hM a3 ha3 ybi3 hy3 24 false (by decide) (by decide) u6 u7 hu6 hu7 _ altRest
        (by rw [ops101_size]; decide) (by rw [ops101_c3 7 (by decide)]; rfl) (by rw [ops101_c3 8 (by decide)]; rfl)
        (step1_push_u8_lo 24 (by decide) (by decide) hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c3 9 (by decide)]; rfl) (by decide))
        (by rw [ops101_c3 10 (by decide)]; rfl) (by rw [ops101_c3 11 (by decide)]; rfl) (by rw [ops101_c3 12 (by decide)]; rfl)
        (by rw [ops101_c3 13 (by decide)]; rfl) (by rw [ops101_c3 14 (by decide)]; rfl) (by rw [ops101_c3 15 (by decide)]; rfl)
        (by rw [ops101_c3 16 (by decide)]; rfl) (by rw [ops101_c3 17 (by decide)]; rfl) (by rw [ops101_c3 18 (by decide)]; rfl)
        (by rw [ops101_c3 19 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn101_pair_shift tx idx cfg fnOut hcfg htbl cs 137 ctrl hact _ hM a3 ha3 ybi3 hy3 72 false (by decide) (by decide) u4 u5 hu4 hu5 _ _
        (by rw [ops101_size]; decide) (by rw [ops101_c3 20 (by decide)]; rfl) (by rw [ops101_c3 21 (by decide)]; rfl)
        (step1_push_u8_lo 72 (by decide) (by decide) hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c3 22 (by decide)]; rfl) (by decide))
        (by rw [ops101_c3 23 (by decide)]; rfl) (by rw [ops101_c3 24 (by decide)]; rfl) (by rw [ops101_c3 25 (by decide)]; rfl)
        (by rw [ops101_c3 26 (by decide)]; rfl) (by rw [ops101_c3 27 (by decide)]; rfl) (by rw [ops101_c3 28 (by decide)]; rfl)
        (by rw [ops101_c3 29 (by decide)]; rfl) (by rw [ops101_c3 30 (by decide)]; rfl) (by rw [ops101_c3 31 (by decide)]; rfl)
        (by rw [ops101_c3 32 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn101_pair_shift tx idx cfg fnOut hcfg htbl cs 150 ctrl hact _ hM a3 ha3 ybi3 hy3 48 true (by decide) (by decide) u2 u3 hu2 hu3 _ _
        (by rw [ops101_size]; decide) (by rw [ops101_c4 0 (by decide)]; rfl) (by rw [ops101_c4 1 (by decide)]; rfl)
        (step1_push_u8_lo 48 (by decide) (by decide) hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c4 2 (by decide)]; rfl) (by decide))
        (by rw [ops101_c4 3 (by decide)]; rfl) (by rw [ops101_c4 4 (by decide)]; rfl) (by rw [ops101_c4 5 (by decide)]; rfl)
        (by rw [ops101_c4 6 (by decide)]; rfl) (by rw [ops101_c4 7 (by decide)]; rfl) (by rw [ops101_c4 8 (by decide)]; rfl)
        (by rw [ops101_c4 9 (by decide)]; rfl) (by rw [ops101_c4 10 (by decide)]; rfl) (by rw [ops101_c4 11 (by decide)]; rfl)
        (by rw [ops101_c4 12 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn101_pair_zero tx idx cfg fnOut hcfg htbl cs 163 ctrl hact _ hM a3 ha3 ybi3 hy3 u0 u1 hu0 hu1 hoisted _
        (by rw [ops101_size]; decide) (by rw [ops101_c4 13 (by decide)]; rfl) (by rw [ops101_c4 14 (by decide)]; rfl)
        (by rw [ops101_c4 15 (by decide)]; rfl) (by rw [ops101_c4 16 (by decide)]; rfl) (by rw [ops101_c4 17 (by decide)]; rfl)
        (by rw [ops101_c4 18 (by decide)]; rfl) (by rw [ops101_c4 19 (by decide)]; rfl) (by rw [ops101_c4 20 (by decide)]; rfl)
        (by rw [ops101_c4 21 (by decide)]; rfl)
    apply rt_2drop hact (by rw [ops101_size]; decide) (by rw [ops101_c4 22 (by decide)]; rfl)
    apply rt_2drop hact (by rw [ops101_size]; decide) (by rw [ops101_c4 23 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops101_size]; decide) (by rw [ops101_c4 24 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops101_size]; decide) (by rw [ops101_c4 25 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops101_size]; decide) (by rw [ops101_c4 26 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops101_size]; decide) (by rw [ops101_c4 27 (by decide)]; rfl)
    exact runsTo_refl _
  · decide

private theorem fn101_level21 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (a2 a3 a4 a5 : EF3) (ybi4 ybi5 : Int)
    (ha4 : a4.canonical) (ha5 : a5.canonical) (hy4 : FpCanon ybi4) (hy5 : FpCanon ybi5)
    (v3 v2 v1 v0 : Int)
    (hb : ∀ v ∈ [v3, v2, v1, v0], PackedBound (25 * PNat ^ 2) v)
    (rest altRest : List ByteArray) :
    let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                   encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                   encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                   encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 :: rest
    let l4 := foldLevelPacked a4 ybi4 t0Sched2 [v3, v2, v1, v0]
    let l5 := foldLevelPacked a5 ybi5 t0Sched1 l4
    RunsTo 184
      { ops := v2FnOps_101, ip := 178, codeSep := cs,
        stack := [v3, v2, v1, v0].map encodeScriptNum ++ hoisted,
        altStack := encodeScriptNum ybi4 :: encodeScriptNum ybi5 :: altRest,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_101, ip := 230, codeSep := cs,
        stack := encodeScriptNum (l5.headD 0) :: hoisted,
        altStack := altRest,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                 encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                 encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                 encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 :: rest
  have hv3 := hb v3 (by simp); have hv2 := hb v2 (by simp)
  have hv1 := hb v1 (by simp); have hv0 := hb v0 (by simp)
  let q1 := pairkSigned a4 ybi4 48 true  v2 v3
  let q0 := pairkSigned a4 ybi4 0  false v0 v1
  have hq1B : PackedBound (53 * PNat ^ 2) q1 := packedBound_mono (by omega) (pairkSigned_packedBound ha4 hv2 hv3)
  have hq0B : PackedBound (53 * PNat ^ 2) q0 := packedBound_mono (by omega) (pairkSigned_packedBound ha4 hv0 hv1)
  let fin := pairkSigned a5 ybi5 0 false q0 q1
  have hf10 := fitsNum_small 10 (by decide)
  have hf5 := fitsNum_small 5 (by decide)
  have hPre4 : RunsTo 7
      { ops := v2FnOps_101, ip := 178, codeSep := cs,
        stack := [v3, v2, v1, v0].map encodeScriptNum ++ hoisted,
        altStack := encodeScriptNum ybi4 :: encodeScriptNum ybi5 :: altRest,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_101, ip := 185, codeSep := cs,
        stack := encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                 encodeScriptNum ybi4 :: ([v3, v2, v1, v0].map encodeScriptNum ++ hoisted),
        altStack := encodeScriptNum ybi5 :: altRest,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) (by decide)
    apply rt_fromAlt hact (by rw [ops101_size]; decide) (by rw [ops101_c5 0 (by decide)]; rfl)
    apply rt_smallInt 10 hact (by rw [ops101_size]; decide) (by rw [ops101_c5 1 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c5 2 (by decide)]; rfl) hf10 rfl
    apply rt_smallInt 10 hact (by rw [ops101_size]; decide) (by rw [ops101_c5 3 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c5 4 (by decide)]; rfl) hf10 rfl
    apply rt_smallInt 10 hact (by rw [ops101_size]; decide) (by rw [ops101_c5 5 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c5 6 (by decide)]; rfl) hf10 rfl
    exact runsTo_refl _
  have hMid : RunsTo 11
      { ops := v2FnOps_101, ip := 207, codeSep := cs,
        stack := encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                 encodeScriptNum ybi4 :: hoisted,
        altStack := encodeScriptNum q0 :: encodeScriptNum q1 :: encodeScriptNum ybi5 :: altRest,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_101, ip := 218, codeSep := cs,
        stack := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                 encodeScriptNum ybi5 :: encodeScriptNum q1 :: encodeScriptNum q0 :: hoisted,
        altStack := altRest,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))) (by decide)
    apply rt_2drop hact (by rw [ops101_size]; decide) (by rw [ops101_c5 29 (by decide)]; rfl)
    apply rt_2drop hact (by rw [ops101_size]; decide) (by rw [ops101_c5 30 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops101_size]; decide) (by rw [ops101_c5 31 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops101_size]; decide) (by rw [ops101_c5 32 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops101_size]; decide) (by rw [ops101_c5 33 (by decide)]; rfl)
    apply rt_smallInt 5 hact (by rw [ops101_size]; decide) (by rw [ops101_c5 34 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c5 35 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [ops101_size]; decide) (by rw [ops101_c5 36 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c5 37 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [ops101_size]; decide) (by rw [ops101_c5 38 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c5 39 (by decide)]; rfl) hf5 rfl
    exact runsTo_refl _
  have hFin := fn101_pair_zero tx idx cfg fnOut hcfg htbl cs 218 ctrl hact _ (by omega) a5 ha5 ybi5 hy5 q0 q1 hq0B hq1B hoisted altRest
    (by rw [ops101_size]; decide) (by rw [ops101_c5 40 (by decide)]; rfl) (by rw [ops101_c5 41 (by decide)]; rfl)
    (by rw [ops101_c5 42 (by decide)]; rfl) (by rw [ops101_c5 43 (by decide)]; rfl) (by rw [ops101_c5 44 (by decide)]; rfl)
    (by rw [ops101_c5 45 (by decide)]; rfl) (by rw [ops101_c5 46 (by decide)]; rfl) (by rw [ops101_c5 47 (by decide)]; rfl)
    (by rw [ops101_c5 48 (by decide)]; rfl)
  have hEnd : RunsTo 3
      { ops := v2FnOps_101, ip := 227, codeSep := cs,
        stack := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                 encodeScriptNum ybi5 :: hoisted,
        altStack := encodeScriptNum fin :: altRest,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_101, ip := 230, codeSep := cs,
        stack := encodeScriptNum fin :: hoisted,
        altStack := altRest,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_2drop hact (by rw [ops101_size]; decide) (by rw [ops101_c5 49 (by decide)]; rfl)
    apply rt_2drop hact (by rw [ops101_size]; decide) (by rw [ops101_c5 50 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops101_size]; decide) (by rw [ops101_c5 51 (by decide)]; rfl)
    exact runsTo_refl _
  apply rt_cast_cost'
  · apply runsTo_trans
    · exact hPre4
    apply runsTo_trans
    · exact fn101_pair_shift tx idx cfg fnOut hcfg htbl cs 185 ctrl hact _ (by omega) a4 ha4 ybi4 hy4 48 true (by decide) (by decide) v2 v3 hv2 hv3 _ _
        (by rw [ops101_size]; decide) (by rw [ops101_c5 7 (by decide)]; rfl) (by rw [ops101_c5 8 (by decide)]; rfl)
        (step1_push_u8_lo 48 (by decide) (by decide) hcfg hact (by rw [ops101_size]; decide) (by rw [ops101_c5 9 (by decide)]; rfl) (by decide))
        (by rw [ops101_c5 10 (by decide)]; rfl) (by rw [ops101_c5 11 (by decide)]; rfl) (by rw [ops101_c5 12 (by decide)]; rfl)
        (by rw [ops101_c5 13 (by decide)]; rfl) (by rw [ops101_c5 14 (by decide)]; rfl) (by rw [ops101_c5 15 (by decide)]; rfl)
        (by rw [ops101_c5 16 (by decide)]; rfl) (by rw [ops101_c5 17 (by decide)]; rfl) (by rw [ops101_c5 18 (by decide)]; rfl)
        (by rw [ops101_c5 19 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn101_pair_zero tx idx cfg fnOut hcfg htbl cs 198 ctrl hact _ (by omega) a4 ha4 ybi4 hy4 v0 v1 hv0 hv1 hoisted _
        (by rw [ops101_size]; decide) (by rw [ops101_c5 20 (by decide)]; rfl) (by rw [ops101_c5 21 (by decide)]; rfl)
        (by rw [ops101_c5 22 (by decide)]; rfl) (by rw [ops101_c5 23 (by decide)]; rfl) (by rw [ops101_c5 24 (by decide)]; rfl)
        (by rw [ops101_c5 25 (by decide)]; rfl) (by rw [ops101_c5 26 (by decide)]; rfl) (by rw [ops101_c5 27 (by decide)]; rfl)
        (by rw [ops101_c5 28 (by decide)]; rfl)
    apply runsTo_trans
    · exact hMid
    apply runsTo_trans
    · exact hFin
    exact hEnd
  · decide

/-- **Certified `v2FnBody_101` (`T0_FOLD4`, 345 B, 230 ops):** 4-level binary fold tree
    composing `8 + 4 + 2 + 1 = 15` calls to `PAIRK` (`fn 10`) with exact limb progression
    `4·P² → 11·P² → 25·P² → 53·P² → 109·P² < 2^135` (`t0Fold4Spec_packedBound`) and exact
    pure `EF3` equivalence (`unpack17_t0Fold4Spec`)! -/
theorem cert_v2_fn101_T0_FOLD4 :
    FnSpec v2FnOps_101 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 890 ∧ fnOut = fn ∧
      ∃ (a2 a3 a4 a5 : EF3) (ybi2 ybi3 ybi4 ybi5 : Int) (ws : List Int) (rest : List ByteArray),
        a2.canonical ∧ a3.canonical ∧ a4.canonical ∧ a5.canonical ∧
        FpCanon ybi2 ∧ FpCanon ybi3 ∧ FpCanon ybi4 ∧ FpCanon ybi5 ∧
        ws.length = 16 ∧ (∀ w ∈ ws, PackedBound (4 * PNat ^ 2) w) ∧
        let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                       encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                       encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                       encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 :: rest
        alt = encodeScriptNum ybi2 :: encodeScriptNum ybi3 :: encodeScriptNum ybi4 :: encodeScriptNum ybi5 :: altOut ∧
        sin = ws.map encodeScriptNum ++ hoisted ∧
        sout = encodeScriptNum (t0Fold4Spec a2 a3 a4 a5 ybi2 ybi3 ybi4 ybi5 ws) :: hoisted) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, hfn, a2, a3, a4, a5, ybi2, ybi3, ybi4, ybi5, ws, rest,
     ha2, ha3, ha4, ha5, hy2, hy3, hy4, hy5, hlen, hws, halt, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst hfn; subst halt; subst hsin; subst hsout
  match ws, hlen, hws with
  | [w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0], _, hws' =>
    have hL4 := fn101_level4 tx idx cfg fnOut hcfg htbl cs ctrl hact a2 a3 a4 a5 ybi2 ha2 hy2
      w15 w14 w13 w12 w11 w10 w9 w8 w7 w6 w5 w4 w3 w2 w1 w0 hws' rest
      (encodeScriptNum ybi3 :: encodeScriptNum ybi4 :: encodeScriptNum ybi5 :: altOut)
    have ⟨_, hB2, _⟩ := foldLevelPacked_props a2 ybi2 (4 * PNat ^ 2) t0Sched4
      [w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0] ha2 hy2 (by omega) rfl hws'
    have hB2' : ∀ u ∈ foldLevelPacked a2 ybi2 t0Sched4
        [w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0], PackedBound (11 * PNat ^ 2) u :=
      fun u hu => packedBound_mono (by omega) (hB2 u hu)
    dsimp only [t0Sched4, foldLevelPacked] at hL4 hB2' ⊢
    have hL3 := fn101_level3 tx idx cfg fnOut hcfg htbl cs ctrl hact a2 a3 a4 a5 ybi3 ha3 hy3
      _ _ _ _ _ _ _ _ hB2' rest (encodeScriptNum ybi4 :: encodeScriptNum ybi5 :: altOut)
    have ⟨_, hB3, _⟩ := foldLevelPacked_props a3 ybi3 (11 * PNat ^ 2) t0Sched3
      [pairkSigned a2 ybi2 60 false w14 w15, pairkSigned a2 ybi2 12 true w12 w13,
       pairkSigned a2 ybi2 84 true w10 w11, pairkSigned a2 ybi2 36 false w8 w9,
       pairkSigned a2 ybi2 24 false w6 w7, pairkSigned a2 ybi2 72 false w4 w5,
       pairkSigned a2 ybi2 48 true w2 w3, pairkSigned a2 ybi2 0 false w0 w1] ha3 hy3 (by omega) rfl hB2'
    have hB3' : ∀ v ∈ foldLevelPacked a3 ybi3 t0Sched3 _, PackedBound (25 * PNat ^ 2) v :=
      fun v hv => packedBound_mono (by omega) (hB3 v hv)
    dsimp only [t0Sched3, foldLevelPacked] at hL3 hB3' ⊢
    have hL21 := fn101_level21 tx idx cfg fnOut hcfg htbl cs ctrl hact a2 a3 a4 a5 ybi4 ybi5 ha4 ha5 hy4 hy5
      _ _ _ _ hB3' rest altOut
    dsimp only [t0Fold4Spec, t0Sched4, t0Sched3, t0Sched2, t0Sched1, foldLevelPacked, List.headD] at hL21 ⊢
    rw [ops101_size]
    exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hL4 hL3) hL21)

/-! ## Section 4: `v2FnBody_102` (`FOLD_T0_BASE_K6`, 370 B, 243 ops) -/

private theorem readU64LE_extract_quad (leaf : ByteArray) (k m : Nat) (_hk : k < 16) (hm : m < 4)
    (_hsz : leaf.size = 512) :
    readU64LE (leaf.extract (32 * k) (32 * (k + 1))) (8 * m) = readU64LE leaf (8 * (4 * k + m)) := by
  unfold readU64LE
  have h := ba_extract_extract leaf (32 * k) (32 * (k + 1)) (8 * m) 8 (by omega) (by omega)
  have e1 : 32 * k + 8 * m = 8 * (4 * k + m) := by omega
  rw [e1] at h; rw [h]

private theorem mem_zip_leafQuads (q : ByteArray) (s : Nat × Nat × Nat) (leaf : ByteArray)
    (h : (s, q) ∈ qshList.zip (leafQuadsRev leaf)) :
    ∃ k < 16, q = leaf.extract (32 * k) (32 * (k + 1)) := by
  have h2 : q ∈ leafQuadsRev leaf := (List.of_mem_zip h).2
  simp only [leafQuadsRev, List.mem_map, List.mem_reverse, List.mem_range] at h2
  rcases h2 with ⟨k, hk, rfl⟩
  exact ⟨k, hk, rfl⟩

private theorem leafQuads_props (c0 c1 c01 : EF3) (leaf : ByteArray)
    (hc0 : c0.canonical) (hc1 : c1.canonical) (hc01 : c01.canonical)
    (hsz : leaf.size = 512) (hcanon : ∀ j < 64, FpCanon (readU64LE leaf (8 * j))) :
    let ws := (qshList.zip (leafQuadsRev leaf)).map (fun ((s1, s2, s0), q) => WhirD13V2Spec.quadStepSpec c0 c1 c01 s1 s2 s0 q)
    ws.length = 16 ∧ (∀ w ∈ ws, PackedBound (4 * PNat ^ 2) w) := by
  dsimp only
  refine ⟨by simp [qshList, leafQuadsRev], ?_⟩
  intro w hw
  rw [List.mem_map] at hw
  rcases hw with ⟨⟨⟨s1, s2, s0⟩, q⟩, hmem, rfl⟩
  rcases mem_zip_leafQuads q (s1, s2, s0) leaf hmem with ⟨k, hk, rfl⟩
  exact quadStepSpec_packedBound c0 c1 c01 s1 s2 s0 _ hc0 hc1 hc01
    (by simpa [readU64LE_extract_quad leaf k 0 hk (by decide) hsz] using hcanon (4 * k + 0) (by omega))
    (by simpa [readU64LE_extract_quad leaf k 1 hk (by decide) hsz] using hcanon (4 * k + 1) (by omega))
    (by simpa [readU64LE_extract_quad leaf k 2 hk (by decide) hsz] using hcanon (4 * k + 2) (by omega))
    (by simpa [readU64LE_extract_quad leaf k 3 hk (by decide) hsz] using hcanon (4 * k + 3) (by omega))

/-- Exact output limb bound `109·P² < 2^135` for `foldT0BaseK6Spec`. -/
theorem foldT0BaseK6Spec_packedBound (a0 a1 a2 a3 a4 a5 : EF3) (leaf : ByteArray) (ybi : Int)
    (ha2 : a2.canonical) (ha3 : a3.canonical) (ha4 : a4.canonical) (ha5 : a5.canonical)
    (hsz : leaf.size = 512) (hcanon : ∀ j < 64, FpCanon (readU64LE leaf (8 * j))) :
    PackedBound (109 * PNat ^ 2) (foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 leaf ybi).1 := by
  unfold foldT0BaseK6Spec; dsimp only
  have hy : ∀ x : Int, FpCanon ((x * x) % P) := fun x =>
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hsc : ∀ (a : EF3) (s : Int), (EF3.scale a s).canonical := fun a s =>
    ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have ⟨hlen, hws⟩ := leafQuads_props (EF3.scale a0 ybi) (EF3.scale a1 ((ybi * ybi) % P))
    (EF3.mul (EF3.scale a0 ybi) (EF3.scale a1 ((ybi * ybi) % P))) leaf (hsc _ _) (hsc _ _) (EF3.mul_canonical _ _) hsz hcanon
  exact t0Fold4Spec_packedBound a2 a3 a4 a5 _ _ _ _ _ ha2 ha3 ha4 ha5 (hy _) (hy _) (hy _) (hy _) hlen hws

/-- Exact `EF3` mathematical equivalence of `foldT0BaseK6Spec` to `foldT0BaseK6EF3`! -/
theorem unpack17_foldT0BaseK6Spec (a0 a1 a2 a3 a4 a5 : EF3) (leaf : ByteArray) (ybi : Int)
    (ha2 : a2.canonical) (ha3 : a3.canonical) (ha4 : a4.canonical) (ha5 : a5.canonical)
    (hsz : leaf.size = 512) (hcanon : ∀ j < 64, FpCanon (readU64LE leaf (8 * j))) :
    unpack17 (foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 leaf ybi).1 =
      foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 leaf ybi := by
  unfold foldT0BaseK6Spec foldT0BaseK6EF3; dsimp only
  have hy : ∀ x : Int, FpCanon ((x * x) % P) := fun x =>
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hsc : ∀ (a : EF3) (s : Int), (EF3.scale a s).canonical := fun a s =>
    ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have ⟨hlen, hws⟩ := leafQuads_props (EF3.scale a0 ybi) (EF3.scale a1 ((ybi * ybi) % P))
    (EF3.mul (EF3.scale a0 ybi) (EF3.scale a1 ((ybi * ybi) % P))) leaf (hsc _ _) (hsc _ _) (EF3.mul_canonical _ _) hsz hcanon
  rw [unpack17_t0Fold4Spec a2 a3 a4 a5 _ _ _ _ _ ha2 ha3 ha4 ha5 (hy _) (hy _) (hy _) (hy _) hlen hws]
  have hmap : (List.map (fun ((s1, s2, s0), q) =>
        WhirD13V2Spec.quadStepSpec (EF3.scale a0 ybi) (EF3.scale a1 ((ybi * ybi) % P))
          (EF3.mul (EF3.scale a0 ybi) (EF3.scale a1 ((ybi * ybi) % P))) s1 s2 s0 q)
        (qshList.zip (leafQuadsRev leaf))).map unpack17 =
      (qshList.zip (leafQuadsRev leaf)).map (fun ((s1, s2, s0), q) =>
        quadStepMathEF3 (EF3.scale a0 ybi) (EF3.scale a1 ((ybi * ybi) % P)) s1 s2 s0
          (readU64LE q 0) (readU64LE q 8) (readU64LE q 16) (readU64LE q 24)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro ⟨⟨s1, s2, s0⟩, q⟩ hmem
    rcases mem_zip_leafQuads q (s1, s2, s0) leaf hmem with ⟨k, hk, rfl⟩
    exact unpack17_quadStepSpec _ _ s1 s2 s0 _ (hsc _ _) (hsc _ _)
      (by simpa [readU64LE_extract_quad leaf k 0 hk (by decide) hsz] using hcanon (4 * k + 0) (by omega))
      (by simpa [readU64LE_extract_quad leaf k 1 hk (by decide) hsz] using hcanon (4 * k + 1) (by omega))
      (by simpa [readU64LE_extract_quad leaf k 2 hk (by decide) hsz] using hcanon (4 * k + 2) (by omega))
      (by simpa [readU64LE_extract_quad leaf k 3 hk (by decide) hsz] using hcanon (4 * k + 3) (by omega))
  rw [hmap]

private theorem pow_add_int (x : Int) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => simp [Int.pow_zero, Int.mul_one]
  | succ k ih => rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

/-- Exact 6-squaring identity: `(foldT0BaseK6Spec ...).2 = (ybi ^ 64) % P`! -/
theorem foldT0BaseK6Spec_u_eq_pow64 (a0 a1 a2 a3 a4 a5 : EF3) (leaf : ByteArray) (ybi : Int) :
    (foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 leaf ybi).2 = (ybi ^ 64) % P := by
  unfold foldT0BaseK6Spec; dsimp only
  have hsq : ∀ (k : Nat), ((ybi ^ k % P) * (ybi ^ k % P)) % P = (ybi ^ (k + k)) % P := fun k => by
    rw [emod_mul_congr (Int.emod_emod _ P) (Int.emod_emod _ P), ← pow_add_int]
  have h1 : (ybi * ybi) % P = (ybi ^ 2) % P := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [h1, hsq 2, hsq 4, hsq 8, hsq 16, hsq 32]

private def v2FnOps_102_c0 : Array Opcode :=
  #[
    .opDup, .opDup, .opMul, .push (.direct 9) pGoldilocksBytes, .opMod, .opDup,
    .opDup, .opMul, .push (.direct 9) pGoldilocksBytes, .opMod, .opDup, .opDup,
    .opMul, .push (.direct 9) pGoldilocksBytes, .opMod, .opDup, .opDup, .opMul,
    .push (.direct 9) pGoldilocksBytes, .opMod, .opDup, .opDup, .opMul, .push (.direct 9) pGoldilocksBytes,
    .opMod, .opDup, .opDup, .opMul, .push (.direct 9) pGoldilocksBytes, .opMod,
    .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack
  ]

private def v2FnOps_102_c1 : Array Opcode :=
  #[
    .opSmallInt 15, .opPick, .opMul, .opSmallInt 6, .opInvoke, .opSwap,
    .opSmallInt 16, .opPick, .opMul, .opSmallInt 6, .opInvoke, .opSwap,
    .op2Dup, .push (.direct 1) (ByteArray.mk #[0x28]), .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack
  ]

private def v2FnOps_102_c2 : Array Opcode :=
  #[
    .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opSplit,
    .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit,
    .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit,
    .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 9, .opRoll,
    .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit,
    .opSmallInt 12, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit,
    .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opFromAltStack, .opFromAltStack, .opFromAltStack
  ]

private def v2FnOps_102_c3 : Array Opcode :=
  #[
    .push (.direct 1) (ByteArray.mk #[0x4e]), .push (.direct 1) (ByteArray.mk #[0x27]), .push (.direct 1) (ByteArray.mk #[0x57]), .opSmallInt 6, .opRoll, .opSmallInt 9,
    .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x7e]), .push (.direct 2) (ByteArray.mk #[0x9f, 0x00]), .opSmallInt 15, .opSmallInt 6,
    .opRoll, .opSmallInt 9, .opInvoke, .opToAltStack, .opSmallInt 6, .opSmallInt 3,
    .push (.direct 1) (ByteArray.mk #[0x33]), .opSmallInt 6, .opRoll, .opSmallInt 9, .opInvoke, .opToAltStack,
    .push (.direct 1) (ByteArray.mk #[0x36]), .push (.direct 1) (ByteArray.mk #[0x7b]), .push (.direct 2) (ByteArray.mk #[0xab, 0x00]), .opSmallInt 6, .opRoll, .opSmallInt 9,
    .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x2a]), .push (.direct 1) (ByteArray.mk #[0x75]), .push (.direct 2) (ByteArray.mk #[0xa5, 0x00]), .opSmallInt 6,
    .opRoll, .opSmallInt 9, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x5a]), .push (.direct 1) (ByteArray.mk #[0x2d]),
    .push (.direct 1) (ByteArray.mk #[0x5d]), .opSmallInt 6, .opRoll, .opSmallInt 9, .opInvoke, .opToAltStack
  ]

private def v2FnOps_102_c4 : Array Opcode :=
  #[
    .push (.direct 2) (ByteArray.mk #[0xa2, 0x00]), .push (.direct 1) (ByteArray.mk #[0x51]), .push (.direct 2) (ByteArray.mk #[0x81, 0x00]), .opSmallInt 6, .opRoll, .opSmallInt 9,
    .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x12]), .opSmallInt 9, .push (.direct 1) (ByteArray.mk #[0x39]), .opSmallInt 6,
    .opRoll, .opSmallInt 9, .opInvoke, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x9c, 0x00]), .push (.direct 1) (ByteArray.mk #[0x4e]),
    .push (.direct 1) (ByteArray.mk #[0x7e]), .opSmallInt 6, .opRoll, .opSmallInt 9, .opInvoke, .opToAltStack,
    .opSmallInt 12, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x36]), .opSmallInt 6, .opRoll, .opSmallInt 9,
    .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x54]), .push (.direct 1) (ByteArray.mk #[0x2a]), .push (.direct 1) (ByteArray.mk #[0x5a]), .opSmallInt 6,
    .opRoll, .opSmallInt 9, .opInvoke, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .push (.direct 2) (ByteArray.mk #[0xa2, 0x00]),
    .push (.direct 1) (ByteArray.mk #[0x12]), .opSmallInt 6, .opRoll, .opSmallInt 9, .opInvoke, .opToAltStack
  ]

private def v2FnOps_102_c5 : Array Opcode :=
  #[
    .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 2) (ByteArray.mk #[0x9c, 0x00]), .opSmallInt 12, .opSmallInt 6, .opRoll, .opSmallInt 9,
    .opInvoke, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .push (.direct 1) (ByteArray.mk #[0x54]), .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .opSmallInt 6,
    .opRoll, .opSmallInt 9, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x78]),
    .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSmallInt 6, .opRoll, .opSmallInt 9, .opInvoke, .opToAltStack,
    .push (.direct 1) (ByteArray.mk #[0x60]), .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x60]), .opSmallInt 6, .opRoll, .opSmallInt 9,
    .opInvoke, .opToAltStack, .op2Drop, .opDrop, .opFromAltStack, .opFromAltStack,
    .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack,
    .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack,
    .opFromAltStack, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x65]), .opInvoke, .opFromAltStack
  ]

def v2FnOps_102 : Array Opcode :=
  v2FnOps_102_c0 ++ v2FnOps_102_c1 ++ v2FnOps_102_c2 ++ v2FnOps_102_c3 ++ v2FnOps_102_c4 ++ v2FnOps_102_c5

private def v2FnBody_102_bChunks : List (List UInt8) :=
  [
    [0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6b, 0x6b, 0x6b, 0x6b, 0x6b],
    [0x5f, 0x79, 0x95, 0x56, 0x8a, 0x7c, 0x60, 0x79, 0x95, 0x56, 0x8a, 0x7c, 0x6e, 0x01, 0x28, 0x8a, 0x6b, 0x6b, 0x6b],
    [0x02, 0x80, 0x00, 0x7f, 0x02, 0x80, 0x00, 0x7f, 0x02, 0x80, 0x00, 0x7f, 0x53, 0x7a, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x56, 0x7a, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x59, 0x7a, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x5c, 0x7a, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x6c, 0x6c, 0x6c],
    [0x01, 0x4e, 0x01, 0x27, 0x01, 0x57, 0x56, 0x7a, 0x59, 0x8a, 0x6b, 0x01, 0x7e, 0x02, 0x9f, 0x00, 0x5f, 0x56, 0x7a, 0x59, 0x8a, 0x6b, 0x56, 0x53, 0x01, 0x33, 0x56, 0x7a, 0x59, 0x8a, 0x6b, 0x01, 0x36, 0x01, 0x7b, 0x02, 0xab, 0x00, 0x56, 0x7a, 0x59, 0x8a, 0x6b, 0x01, 0x2a, 0x01, 0x75, 0x02, 0xa5, 0x00, 0x56, 0x7a, 0x59, 0x8a, 0x6b, 0x01, 0x5a, 0x01, 0x2d, 0x01, 0x5d, 0x56, 0x7a, 0x59, 0x8a, 0x6b],
    [0x02, 0xa2, 0x00, 0x01, 0x51, 0x02, 0x81, 0x00, 0x56, 0x7a, 0x59, 0x8a, 0x6b, 0x01, 0x12, 0x59, 0x01, 0x39, 0x56, 0x7a, 0x59, 0x8a, 0x6b, 0x02, 0x9c, 0x00, 0x01, 0x4e, 0x01, 0x7e, 0x56, 0x7a, 0x59, 0x8a, 0x6b, 0x5c, 0x56, 0x01, 0x36, 0x56, 0x7a, 0x59, 0x8a, 0x6b, 0x01, 0x54, 0x01, 0x2a, 0x01, 0x5a, 0x56, 0x7a, 0x59, 0x8a, 0x6b, 0x02, 0x84, 0x00, 0x02, 0xa2, 0x00, 0x01, 0x12, 0x56, 0x7a, 0x59, 0x8a, 0x6b],
    [0x01, 0x78, 0x02, 0x9c, 0x00, 0x5c, 0x56, 0x7a, 0x59, 0x8a, 0x6b, 0x02, 0xa8, 0x00, 0x01, 0x54, 0x02, 0x84, 0x00, 0x56, 0x7a, 0x59, 0x8a, 0x6b, 0x01, 0x30, 0x01, 0x78, 0x02, 0xa8, 0x00, 0x56, 0x7a, 0x59, 0x8a, 0x6b, 0x01, 0x60, 0x01, 0x30, 0x01, 0x60, 0x56, 0x7a, 0x59, 0x8a, 0x6b, 0x6d, 0x75, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x01, 0x65, 0x8a, 0x6c]
  ]

set_option maxRecDepth 2500 in
theorem decode_v2FnBody_102 : decodeBytecode v2FnBody_102 = some v2FnOps_102 := by
  apply decode_of_chunks_eq v2FnBody_102 v2FnOps_102 v2FnBody_102_bChunks
    [v2FnOps_102_c0, v2FnOps_102_c1, v2FnOps_102_c2, v2FnOps_102_c3, v2FnOps_102_c4, v2FnOps_102_c5]
  · decide
  · simp [v2FnOps_102]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp [v2FnBody_102_bChunks] at h1; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [v2FnBody_102_bChunks, List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)

theorem v2FnLookup_102 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x66]) = some v2FnBody_102 := rfl

private theorem ops102_size : v2FnOps_102.size = 243 := by
  simp only [v2FnOps_102, Array.size_append]; decide

private theorem ops102_c0 (i : Nat) (hi : i < 35) :
    v2FnOps_102[i]'(by rw [ops102_size]; omega) = v2FnOps_102_c0[i]'hi := by
  have s0 : v2FnOps_102_c0.size = 35 := by decide
  have s1 : (v2FnOps_102_c0 ++ v2FnOps_102_c1).size = 53 := by simp [Array.size_append]; decide
  have s2 : (v2FnOps_102_c0 ++ v2FnOps_102_c1 ++ v2FnOps_102_c2).size = 94 := by simp [Array.size_append]; decide
  have s3 : (v2FnOps_102_c0 ++ v2FnOps_102_c1 ++ v2FnOps_102_c2 ++ v2FnOps_102_c3).size = 142 := by simp [Array.size_append]; decide
  have s4 : (v2FnOps_102_c0 ++ v2FnOps_102_c1 ++ v2FnOps_102_c2 ++ v2FnOps_102_c3 ++ v2FnOps_102_c4).size = 190 := by simp [Array.size_append]; decide
  unfold v2FnOps_102
  rw [Array.getElem_append_left (by omega), Array.getElem_append_left (by omega),
      Array.getElem_append_left (by omega), Array.getElem_append_left (by omega),
      Array.getElem_append_left (by omega)]; rfl

private theorem ops102_c1 (i : Nat) (hi : i < 18) :
    v2FnOps_102[35 + i]'(by rw [ops102_size]; omega) = v2FnOps_102_c1[i]'hi := by
  have s0 : v2FnOps_102_c0.size = 35 := by decide
  have s1 : (v2FnOps_102_c0 ++ v2FnOps_102_c1).size = 53 := by simp [Array.size_append]; decide
  have s2 : (v2FnOps_102_c0 ++ v2FnOps_102_c1 ++ v2FnOps_102_c2).size = 94 := by simp [Array.size_append]; decide
  have s3 : (v2FnOps_102_c0 ++ v2FnOps_102_c1 ++ v2FnOps_102_c2 ++ v2FnOps_102_c3).size = 142 := by simp [Array.size_append]; decide
  have s4 : (v2FnOps_102_c0 ++ v2FnOps_102_c1 ++ v2FnOps_102_c2 ++ v2FnOps_102_c3 ++ v2FnOps_102_c4).size = 190 := by simp [Array.size_append]; decide
  unfold v2FnOps_102
  rw [Array.getElem_append_left (by omega), Array.getElem_append_left (by omega),
      Array.getElem_append_left (by omega), Array.getElem_append_left (by omega),
      Array.getElem_append_right (by omega)]
  simp only [s0, Nat.add_sub_cancel_left]; rfl

private theorem ops102_c2 (i : Nat) (hi : i < 41) :
    v2FnOps_102[53 + i]'(by rw [ops102_size]; omega) = v2FnOps_102_c2[i]'hi := by
  have s1 : (v2FnOps_102_c0 ++ v2FnOps_102_c1).size = 53 := by simp [Array.size_append]; decide
  have s2 : (v2FnOps_102_c0 ++ v2FnOps_102_c1 ++ v2FnOps_102_c2).size = 94 := by simp [Array.size_append]; decide
  have s3 : (v2FnOps_102_c0 ++ v2FnOps_102_c1 ++ v2FnOps_102_c2 ++ v2FnOps_102_c3).size = 142 := by simp [Array.size_append]; decide
  have s4 : (v2FnOps_102_c0 ++ v2FnOps_102_c1 ++ v2FnOps_102_c2 ++ v2FnOps_102_c3 ++ v2FnOps_102_c4).size = 190 := by simp [Array.size_append]; decide
  unfold v2FnOps_102
  rw [Array.getElem_append_left (by omega), Array.getElem_append_left (by omega),
      Array.getElem_append_left (by omega), Array.getElem_append_right (by omega)]
  simp only [s1, Nat.add_sub_cancel_left]; rfl

private theorem ops102_c3 (i : Nat) (hi : i < 48) :
    v2FnOps_102[94 + i]'(by rw [ops102_size]; omega) = v2FnOps_102_c3[i]'hi := by
  have s2 : (v2FnOps_102_c0 ++ v2FnOps_102_c1 ++ v2FnOps_102_c2).size = 94 := by simp [Array.size_append]; decide
  have s3 : (v2FnOps_102_c0 ++ v2FnOps_102_c1 ++ v2FnOps_102_c2 ++ v2FnOps_102_c3).size = 142 := by simp [Array.size_append]; decide
  have s4 : (v2FnOps_102_c0 ++ v2FnOps_102_c1 ++ v2FnOps_102_c2 ++ v2FnOps_102_c3 ++ v2FnOps_102_c4).size = 190 := by simp [Array.size_append]; decide
  unfold v2FnOps_102
  rw [Array.getElem_append_left (by omega), Array.getElem_append_left (by omega),
      Array.getElem_append_right (by omega)]
  simp only [s2, Nat.add_sub_cancel_left]; rfl

private theorem ops102_c4 (i : Nat) (hi : i < 48) :
    v2FnOps_102[142 + i]'(by rw [ops102_size]; omega) = v2FnOps_102_c4[i]'hi := by
  have s3 : (v2FnOps_102_c0 ++ v2FnOps_102_c1 ++ v2FnOps_102_c2 ++ v2FnOps_102_c3).size = 142 := by simp [Array.size_append]; decide
  have s4 : (v2FnOps_102_c0 ++ v2FnOps_102_c1 ++ v2FnOps_102_c2 ++ v2FnOps_102_c3 ++ v2FnOps_102_c4).size = 190 := by simp [Array.size_append]; decide
  unfold v2FnOps_102
  rw [Array.getElem_append_left (by omega), Array.getElem_append_right (by omega)]
  simp only [s3, Nat.add_sub_cancel_left]; rfl

private theorem ops102_c5 (i : Nat) (hi : i < 53) :
    v2FnOps_102[190 + i]'(by rw [ops102_size]; omega) = v2FnOps_102_c5[i]'hi := by
  have s4 : (v2FnOps_102_c0 ++ v2FnOps_102_c1 ++ v2FnOps_102_c2 ++ v2FnOps_102_c3 ++ v2FnOps_102_c4).size = 190 := by simp [Array.size_append]; decide
  unfold v2FnOps_102
  rw [Array.getElem_append_right (by omega)]
  simp only [s4, Nat.add_sub_cancel_left]; rfl

private theorem fn102_sq_step (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs ip : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (x : Int) (hx : FpCanon x) (rStk rAlt : List ByteArray)
    (hip : ip + 5 ≤ v2FnOps_102.size)
    (h0 : v2FnOps_102[ip]'(by omega) = .opDup)
    (h1 : v2FnOps_102[ip + 1]'(by omega) = .opDup)
    (h2 : v2FnOps_102[ip + 2]'(by omega) = .opMul)
    (h3 : v2FnOps_102[ip + 3]'(by omega) = .push (.direct 9) pGoldilocksBytes)
    (h4 : v2FnOps_102[ip + 4]'(by omega) = .opMod) :
    RunsTo 5
      { ops := v2FnOps_102, ip := ip, codeSep := cs,
        stack := encodeScriptNum x :: rStk, altStack := rAlt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_102, ip := ip + 5, codeSep := cs,
        stack := encodeScriptNum ((x * x) % P) :: encodeScriptNum x :: rStk, altStack := rAlt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hmulFits : FitsNum (x * x) := by
    have hnn := Int.mul_nonneg hx.1 hx.1
    have hle : x * x ≤ (P - 1) * (P - 1) := Int.mul_le_mul (by have := hx.2; omega) (by have := hx.2; omega) hx.1 (by decide)
    have hlt : x * x < P * P := Int.lt_of_le_of_lt hle (by decide)
    exact fitsNum_of_nonneg_lt (bound := P * P) hnn hlt (by decide)
  have htm : Int.tmod (x * x) P = (x * x) % P := tmod_eq_emod_nonneg (Int.mul_nonneg hx.1 hx.1)
  have hresC : FpCanon ((x * x) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
  apply rt_dup hact (by omega) h0
  apply rt_dup hact (by omega) h1
  apply rt_mul hcfg hact (by omega) h2 (fitsNum_canon hx) (fitsNum_canon hx) hmulFits
  apply rt_push (.direct 9) pGoldilocksBytes hcfg hact (by omega) h3 (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks]
  apply rt_mod hcfg hact (by omega) h4 hmulFits fitsNum_P pGoldilocks_ne_zero (by rw [htm]; exact fitsNum_canon hresC)
  rw [htm]; exact runsTo_refl _

private theorem fn102_phaseA (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (ybi : Int) (hybi : FpCanon ybi) (rStk rAlt : List ByteArray) :
    let ybi1 := (ybi * ybi) % P
    let ybi2 := (ybi1 * ybi1) % P
    let ybi3 := (ybi2 * ybi2) % P
    let ybi4 := (ybi3 * ybi3) % P
    let ybi5 := (ybi4 * ybi4) % P
    let u    := (ybi5 * ybi5) % P
    RunsTo 35
      { ops := v2FnOps_102, ip := 0, codeSep := cs,
        stack := encodeScriptNum ybi :: rStk, altStack := rAlt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_102, ip := 35, codeSep := cs,
        stack := encodeScriptNum ybi1 :: encodeScriptNum ybi :: rStk,
        altStack := encodeScriptNum ybi2 :: encodeScriptNum ybi3 :: encodeScriptNum ybi4 ::
                    encodeScriptNum ybi5 :: encodeScriptNum u :: rAlt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let ybi1 := (ybi * ybi) % P; let ybi2 := (ybi1 * ybi1) % P
  let ybi3 := (ybi2 * ybi2) % P; let ybi4 := (ybi3 * ybi3) % P
  let ybi5 := (ybi4 * ybi4) % P; let u := (ybi5 * ybi5) % P
  have hy : ∀ x : Int, FpCanon ((x * x) % P) := fun x =>
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  apply rt_cast_cost'
  · apply runsTo_trans
    · exact fn102_sq_step tx idx cfg fnOut hcfg cs 0 ctrl hact ybi hybi rStk rAlt (by rw [ops102_size]; decide)
        (by rw [ops102_c0 0 (by decide)]; rfl) (by rw [ops102_c0 1 (by decide)]; rfl)
        (by rw [ops102_c0 2 (by decide)]; rfl) (by rw [ops102_c0 3 (by decide)]; rfl) (by rw [ops102_c0 4 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn102_sq_step tx idx cfg fnOut hcfg cs 5 ctrl hact ybi1 (hy _) _ rAlt (by rw [ops102_size]; decide)
        (by rw [ops102_c0 5 (by decide)]; rfl) (by rw [ops102_c0 6 (by decide)]; rfl)
        (by rw [ops102_c0 7 (by decide)]; rfl) (by rw [ops102_c0 8 (by decide)]; rfl) (by rw [ops102_c0 9 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn102_sq_step tx idx cfg fnOut hcfg cs 10 ctrl hact ybi2 (hy _) _ rAlt (by rw [ops102_size]; decide)
        (by rw [ops102_c0 10 (by decide)]; rfl) (by rw [ops102_c0 11 (by decide)]; rfl)
        (by rw [ops102_c0 12 (by decide)]; rfl) (by rw [ops102_c0 13 (by decide)]; rfl) (by rw [ops102_c0 14 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn102_sq_step tx idx cfg fnOut hcfg cs 15 ctrl hact ybi3 (hy _) _ rAlt (by rw [ops102_size]; decide)
        (by rw [ops102_c0 15 (by decide)]; rfl) (by rw [ops102_c0 16 (by decide)]; rfl)
        (by rw [ops102_c0 17 (by decide)]; rfl) (by rw [ops102_c0 18 (by decide)]; rfl) (by rw [ops102_c0 19 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn102_sq_step tx idx cfg fnOut hcfg cs 20 ctrl hact ybi4 (hy _) _ rAlt (by rw [ops102_size]; decide)
        (by rw [ops102_c0 20 (by decide)]; rfl) (by rw [ops102_c0 21 (by decide)]; rfl)
        (by rw [ops102_c0 22 (by decide)]; rfl) (by rw [ops102_c0 23 (by decide)]; rfl) (by rw [ops102_c0 24 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn102_sq_step tx idx cfg fnOut hcfg cs 25 ctrl hact ybi5 (hy _) _ rAlt (by rw [ops102_size]; decide)
        (by rw [ops102_c0 25 (by decide)]; rfl) (by rw [ops102_c0 26 (by decide)]; rfl)
        (by rw [ops102_c0 27 (by decide)]; rfl) (by rw [ops102_c0 28 (by decide)]; rfl) (by rw [ops102_c0 29 (by decide)]; rfl)
    apply rt_toAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c0 30 (by decide)]; rfl)
    apply rt_toAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c0 31 (by decide)]; rfl)
    apply rt_toAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c0 32 (by decide)]; rfl)
    apply rt_toAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c0 33 (by decide)]; rfl)
    apply rt_toAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c0 34 (by decide)]; rfl)
    exact runsTo_refl _
  · decide

private theorem scale_pack17_eq (a : EF3) (s : Int) (ha : a.canonical) (hs : FpCanon s) :
    s.toNat * a.c0.toNat < 128 * 256 ^ 16 ∧
    s.toNat * a.c1.toNat < 128 * 256 ^ 16 ∧
    s.toNat * a.c2.toNat < 128 * 256 ^ 16 ∧
    s * pack17 a = Int.ofNat (s.toNat * a.c0.toNat + 256 ^ 17 * (s.toNat * a.c1.toNat + 256 ^ 17 * (s.toNat * a.c2.toNat))) ∧
    (⟨Int.ofNat (s.toNat * a.c0.toNat) % P, Int.ofNat (s.toNat * a.c1.toNat) % P, Int.ofNat (s.toNat * a.c2.toNat) % P⟩ : EF3) =
      EF3.scale a s := by
  have hml : ∀ u v : Nat, u < PNat → v < PNat → u * v < 128 * 256 ^ 16 := fun u v hu hv => by
    have h1 : u * v ≤ PNat * PNat := Nat.mul_le_mul (by omega) (by omega)
    have h2 : PNat * PNat < 128 * 256 ^ 16 := by decide
    omega
  have hsN := fpCanon_toNat_lt hs
  refine ⟨hml _ _ hsN (fpCanon_toNat_lt ha.1), hml _ _ hsN (fpCanon_toNat_lt ha.2.1), hml _ _ hsN (fpCanon_toNat_lt ha.2.2), ?_, ?_⟩
  · have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
    unfold pack17; rw [hB1, hB2, ← ofNat_toNat_eq hs.1, ← ofNat_toNat_eq ha.1.1,
      ← ofNat_toNat_eq ha.2.1.1, ← ofNat_toNat_eq ha.2.2.1]
    generalize (256 ^ 17 : Nat) = B
    have hnat : ∀ (sn c0 c1 c2 : Nat),
        sn * (c0 + c1 * B + c2 * (B * B)) = sn * c0 + B * (sn * c1 + B * (sn * c2)) := fun sn c0 c1 c2 => by
      simp only [Nat.mul_add, Nat.add_assoc]
      have e1 : sn * (c1 * B) = B * (sn * c1) := by rw [← Nat.mul_assoc, Nat.mul_comm]
      have e2 : sn * (c2 * (B * B)) = B * (B * (sn * c2)) := by rw [← Nat.mul_assoc, Nat.mul_comm _ (B * B), Nat.mul_assoc]
      rw [e1, e2]
    have hc := congrArg Int.ofNat (hnat s.toNat a.c0.toNat a.c1.toNat a.c2.toNat)
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hc ⊢; exact hc
  · unfold EF3.scale fMul
    have hm : ∀ x : Int, 0 ≤ x → Int.ofNat (s.toNat * x.toNat) % P = (x * s) % P := fun x hx => by
      simp only [Int.ofNat_eq_natCast, Int.natCast_mul]
      rw [Int.toNat_of_nonneg hs.1, Int.toNat_of_nonneg hx, Int.mul_comm]
    rw [hm _ ha.1.1, hm _ ha.2.1.1, hm _ ha.2.2.1]

private theorem fn102_phaseB (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (a0 a1 a2 a3 a4 a5 : EF3) (ybi ybi1 : Int) (leaf : ByteArray)
    (ha0 : a0.canonical) (ha1 : a1.canonical) (hy0 : FpCanon ybi) (hy1 : FpCanon ybi1)
    (rest rAlt : List ByteArray) :
    let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                   encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                   encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                   encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 ::
                   encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: rest
    let c0 := EF3.scale a0 ybi
    let c1 := EF3.scale a1 ybi1
    let c01 := EF3.mul c0 c1
    RunsTo 98
      { ops := v2FnOps_102, ip := 35, codeSep := cs,
        stack := encodeScriptNum ybi1 :: encodeScriptNum ybi :: leaf :: hoisted, altStack := rAlt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_102, ip := 53, codeSep := cs,
        stack := leaf :: hoisted,
        altStack := encodeScriptNum (pack17 c0) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c01) :: rAlt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk6 := v2FnLookup_of_hasTable htbl v2FnLookup_6
  have hlk40 := v2FnLookup_of_hasTable htbl v2FnLookup_40
  have ⟨h10, h11, h12, hm1, hs1⟩ := scale_pack17_eq a1 ybi1 ha1 hy1
  have ⟨h00, h01, h02, hm0, hs0⟩ := scale_pack17_eq a0 ybi ha0 hy0
  have hfm1 : FitsNum (ybi1 * pack17 a1) := by rw [hm1]; exact packedBound_fitsNum (by decide) ⟨_, _, _, h10, h11, h12, rfl⟩
  have hfm0 : FitsNum (ybi * pack17 a0) := by rw [hm0]; exact packedBound_fitsNum (by decide) ⟨_, _, _, h00, h01, h02, rfl⟩
  have hc0C : (EF3.scale a0 ybi).canonical :=
    ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have hc1C : (EF3.scale a1 ybi1).canonical :=
    ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  apply rt_cast_cost'
  · apply rt_smallInt 15 hact (by rw [ops102_size]; decide) (by rw [ops102_c1 0 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c1 1 (by decide)]; rfl) (fitsNum_small 15 (by decide)) rfl
    apply rt_mul hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c1 2 (by decide)]; rfl) (fitsNum_canon hy1) (fitsNum_pack17 ha1) hfm1
    rw [hm1]
    apply rt_smallInt 6 hact (by rw [ops102_size]; decide) (by rw [ops102_c1 3 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn6_CANON17 hact (by rw [ops102_size]; decide) (by rw [ops102_c1 4 (by decide)]; rfl) hlk6 decode_v2FnBody_6
      ⟨hcfg, rfl, rfl, rfl, _, _, _, _, h10, h11, h12, rfl, rfl⟩
    rw [hs1]
    apply rt_swap hact (by rw [ops102_size]; decide) (by rw [ops102_c1 5 (by decide)]; rfl)
    apply rt_smallInt 16 hact (by rw [ops102_size]; decide) (by rw [ops102_c1 6 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c1 7 (by decide)]; rfl) (fitsNum_small 16 (by decide)) rfl
    apply rt_mul hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c1 8 (by decide)]; rfl) (fitsNum_canon hy0) (fitsNum_pack17 ha0) hfm0
    rw [hm0]
    apply rt_smallInt 6 hact (by rw [ops102_size]; decide) (by rw [ops102_c1 9 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn6_CANON17 hact (by rw [ops102_size]; decide) (by rw [ops102_c1 10 (by decide)]; rfl) hlk6 decode_v2FnBody_6
      ⟨hcfg, rfl, rfl, rfl, _, _, _, _, h00, h01, h02, rfl, rfl⟩
    rw [hs0]
    apply rt_swap hact (by rw [ops102_size]; decide) (by rw [ops102_c1 11 (by decide)]; rfl)
    apply rt_2dup hact (by rw [ops102_size]; decide) (by rw [ops102_c1 12 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x28]) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c1 13 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn40_MULE_PK hact (by rw [ops102_size]; decide) (by rw [ops102_c1 14 (by decide)]; rfl) hlk40 decode_v2FnBody_40
      ⟨hcfg, rfl, rfl, rfl, _, _, _, hc0C, hc1C, rfl, rfl⟩
    apply rt_toAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c1 15 (by decide)]; rfl)
    apply rt_toAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c1 16 (by decide)]; rfl)
    apply rt_toAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c1 17 (by decide)]; rfl)
    exact runsTo_refl _
  · decide

private theorem fn102_split4_32 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs ip : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (k : Nat) (blk : ByteArray) (rStk rStk' rAlt : List ByteArray)
    (hk : k ≤ 16) (hrm : removeAt k rStk = some (blk, rStk')) (hblkSz : blk.size = 128)
    (hip : ip + 8 ≤ v2FnOps_102.size)
    (h0 : v2FnOps_102[ip]'(by omega) = .opSmallInt k)
    (h1 : v2FnOps_102[ip + 1]'(by omega) = .opRoll)
    (h2 : v2FnOps_102[ip + 2]'(by omega) = .push (.direct 1) (ByteArray.mk #[0x20]))
    (h3 : v2FnOps_102[ip + 3]'(by omega) = .opSplit)
    (h4 : v2FnOps_102[ip + 4]'(by omega) = .push (.direct 1) (ByteArray.mk #[0x20]))
    (h5 : v2FnOps_102[ip + 5]'(by omega) = .opSplit)
    (h6 : v2FnOps_102[ip + 6]'(by omega) = .push (.direct 1) (ByteArray.mk #[0x20]))
    (h7 : v2FnOps_102[ip + 7]'(by omega) = .opSplit) :
    RunsTo 8
      { ops := v2FnOps_102, ip := ip, codeSep := cs, stack := rStk, altStack := rAlt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_102, ip := ip + 8, codeSep := cs,
        stack := blk.extract 96 128 :: blk.extract 64 96 :: blk.extract 32 64 :: blk.extract 0 32 :: rStk',
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have h32 : encodeScriptNum (Int.ofNat 32) = ByteArray.mk #[0x20] := encodeScriptNum_u8_lo 32 (by decide) (by decide)
  have hf32 := fitsNum_small 32 (by decide)
  let r1 := blk.extract 32 128
  let r2 := r1.extract 32 96
  have hr1Sz : r1.size = 96 := by rw [ba_size_extract blk 32 128 (by omega), hblkSz]; decide
  have hr2Sz : r2.size = 64 := by rw [ba_size_extract r1 32 96 (by omega), hr1Sz]; decide
  have he1 : r1.extract 0 32 = blk.extract 32 64 := ba_extract_extract blk 32 128 0 32 (by decide) (by omega)
  have he2 : r2.extract 0 32 = blk.extract 64 96 := by
    dsimp [r2]; rw [ba_extract_extract r1 32 96 0 32 (by decide) (by omega)]
    exact ba_extract_extract blk 32 128 32 32 (by decide) (by omega)
  have he3 : r2.extract 32 64 = blk.extract 96 128 := by
    dsimp [r2]; rw [ba_extract_extract r1 32 96 32 32 (by decide) (by omega)]
    exact ba_extract_extract blk 32 128 64 32 (by decide) (by omega)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))) (by decide)
  apply rt_smallInt k hact (by omega) h0
  apply rt_roll hcfg hact (by omega) h1 (fitsNum_small k (by omega)) hrm
  apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (by omega) h2 (by decide) (by decide)
  rw [← h32]; apply rt_split hcfg hact (by omega) h3 hf32 (by omega); rw [hblkSz]
  apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (by omega) h4 (by decide) (by decide)
  rw [← h32]; apply rt_split hcfg hact (by omega) h5 hf32 (by change 32 ≤ r1.size; omega)
  rw [show (blk.extract 32 128).size = 96 from hr1Sz]
  apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (by omega) h6 (by decide) (by decide)
  rw [← h32]; apply rt_split hcfg hact (by omega) h7 hf32 (by change 32 ≤ r2.size; omega)
  rw [show r2.size = 64 from hr2Sz, he1, he2, he3]
  exact runsTo_refl _

private theorem fn102_phaseC (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (leaf C0 C1 C01 : ByteArray) (hsz : leaf.size = 512) (hoisted rAlt : List ByteArray) :
    RunsTo 41
      { ops := v2FnOps_102, ip := 53, codeSep := cs,
        stack := leaf :: hoisted, altStack := C0 :: C1 :: C01 :: rAlt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_102, ip := 94, codeSep := cs,
        stack := C01 :: C1 :: C0 :: (leafQuadsRev leaf ++ hoisted), altStack := rAlt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have h128 : encodeScriptNum (Int.ofNat 128) = ByteArray.mk #[0x80, 0x00] := encodeScriptNum_u8_hi 128 (by decide) (by decide)
  have hf128 := fitsNum_small 128 (by decide)
  let b0 := leaf.extract 0 128
  let r1 := leaf.extract 128 512
  let b1 := r1.extract 0 128
  let r2 := r1.extract 128 384
  let b2 := r2.extract 0 128
  let b3 := r2.extract 128 256
  have hb0Sz : b0.size = 128 := by rw [ba_size_extract leaf 0 128 (by omega), hsz]; decide
  have hr1Sz : r1.size = 384 := by rw [ba_size_extract leaf 128 512 (by omega), hsz]; decide
  have hb1Sz : b1.size = 128 := by rw [ba_size_extract r1 0 128 (by omega), hr1Sz]; decide
  have hr2Sz : r2.size = 256 := by rw [ba_size_extract r1 128 384 (by omega), hr1Sz]; decide
  have hb2Sz : b2.size = 128 := by rw [ba_size_extract r2 0 128 (by omega), hr2Sz]; decide
  have hb3Sz : b3.size = 128 := by rw [ba_size_extract r2 128 256 (by omega), hr2Sz]; decide
  have hb1Eq : b1 = leaf.extract 128 256 := ba_extract_extract leaf 128 512 0 128 (by decide) (by omega)
  have hb2Eq : b2 = leaf.extract 256 384 := by
    dsimp [b2, r2]; rw [ba_extract_extract r1 128 384 0 128 (by decide) (by omega)]
    exact ba_extract_extract leaf 128 512 128 128 (by decide) (by omega)
  have hb3Eq : b3 = leaf.extract 384 512 := by
    dsimp [b3, r2]; rw [ba_extract_extract r1 128 384 128 128 (by decide) (by omega)]
    exact ba_extract_extract leaf 128 512 256 128 (by decide) (by omega)
  have hS0 : RunsTo 6
      { ops := v2FnOps_102, ip := 53, codeSep := cs, stack := leaf :: hoisted, altStack := C0 :: C1 :: C01 :: rAlt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_102, ip := 59, codeSep := cs, stack := b3 :: b2 :: b1 :: b0 :: hoisted,
        altStack := C0 :: C1 :: C01 :: rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
    apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x00]) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c2 0 (by decide)]; rfl) (by decide) (by decide)
    rw [← h128]; apply rt_split hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c2 1 (by decide)]; rfl) hf128 (by omega); rw [hsz]
    apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x00]) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c2 2 (by decide)]; rfl) (by decide) (by decide)
    rw [← h128]; apply rt_split hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c2 3 (by decide)]; rfl) hf128 (by change 128 ≤ r1.size; omega)
    rw [show r1.size = 384 from hr1Sz]
    apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x00]) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c2 4 (by decide)]; rfl) (by decide) (by decide)
    rw [← h128]; apply rt_split hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c2 5 (by decide)]; rfl) hf128 (by change 128 ≤ r2.size; omega)
    rw [show r2.size = 256 from hr2Sz]; exact runsTo_refl _
  have hQ0 := fn102_split4_32 tx idx cfg fnOut hcfg cs 59 ctrl hact 3 b0 (b3 :: b2 :: b1 :: b0 :: hoisted) (b3 :: b2 :: b1 :: hoisted)
    (C0 :: C1 :: C01 :: rAlt) (by decide) rfl hb0Sz (by rw [ops102_size]; decide)
    (by rw [ops102_c2 6 (by decide)]; rfl) (by rw [ops102_c2 7 (by decide)]; rfl)
    (by rw [ops102_c2 8 (by decide)]; rfl) (by rw [ops102_c2 9 (by decide)]; rfl)
    (by rw [ops102_c2 10 (by decide)]; rfl) (by rw [ops102_c2 11 (by decide)]; rfl)
    (by rw [ops102_c2 12 (by decide)]; rfl) (by rw [ops102_c2 13 (by decide)]; rfl)
  have hQ1 := fn102_split4_32 tx idx cfg fnOut hcfg cs 67 ctrl hact 6 b1
    (b0.extract 96 128 :: b0.extract 64 96 :: b0.extract 32 64 :: b0.extract 0 32 :: b3 :: b2 :: b1 :: hoisted)
    (b0.extract 96 128 :: b0.extract 64 96 :: b0.extract 32 64 :: b0.extract 0 32 :: b3 :: b2 :: hoisted)
    (C0 :: C1 :: C01 :: rAlt) (by decide) rfl hb1Sz (by rw [ops102_size]; decide)
    (by rw [ops102_c2 14 (by decide)]; rfl) (by rw [ops102_c2 15 (by decide)]; rfl)
    (by rw [ops102_c2 16 (by decide)]; rfl) (by rw [ops102_c2 17 (by decide)]; rfl)
    (by rw [ops102_c2 18 (by decide)]; rfl) (by rw [ops102_c2 19 (by decide)]; rfl)
    (by rw [ops102_c2 20 (by decide)]; rfl) (by rw [ops102_c2 21 (by decide)]; rfl)
  have hQ2 := fn102_split4_32 tx idx cfg fnOut hcfg cs 75 ctrl hact 9 b2
    (b1.extract 96 128 :: b1.extract 64 96 :: b1.extract 32 64 :: b1.extract 0 32 ::
     b0.extract 96 128 :: b0.extract 64 96 :: b0.extract 32 64 :: b0.extract 0 32 :: b3 :: b2 :: hoisted)
    (b1.extract 96 128 :: b1.extract 64 96 :: b1.extract 32 64 :: b1.extract 0 32 ::
     b0.extract 96 128 :: b0.extract 64 96 :: b0.extract 32 64 :: b0.extract 0 32 :: b3 :: hoisted)
    (C0 :: C1 :: C01 :: rAlt) (by decide) rfl hb2Sz (by rw [ops102_size]; decide)
    (by rw [ops102_c2 22 (by decide)]; rfl) (by rw [ops102_c2 23 (by decide)]; rfl)
    (by rw [ops102_c2 24 (by decide)]; rfl) (by rw [ops102_c2 25 (by decide)]; rfl)
    (by rw [ops102_c2 26 (by decide)]; rfl) (by rw [ops102_c2 27 (by decide)]; rfl)
    (by rw [ops102_c2 28 (by decide)]; rfl) (by rw [ops102_c2 29 (by decide)]; rfl)
  have hQ3 := fn102_split4_32 tx idx cfg fnOut hcfg cs 83 ctrl hact 12 b3
    (b2.extract 96 128 :: b2.extract 64 96 :: b2.extract 32 64 :: b2.extract 0 32 ::
     b1.extract 96 128 :: b1.extract 64 96 :: b1.extract 32 64 :: b1.extract 0 32 ::
     b0.extract 96 128 :: b0.extract 64 96 :: b0.extract 32 64 :: b0.extract 0 32 :: b3 :: hoisted)
    (b2.extract 96 128 :: b2.extract 64 96 :: b2.extract 32 64 :: b2.extract 0 32 ::
     b1.extract 96 128 :: b1.extract 64 96 :: b1.extract 32 64 :: b1.extract 0 32 ::
     b0.extract 96 128 :: b0.extract 64 96 :: b0.extract 32 64 :: b0.extract 0 32 :: hoisted)
    (C0 :: C1 :: C01 :: rAlt) (by decide) rfl hb3Sz (by rw [ops102_size]; decide)
    (by rw [ops102_c2 30 (by decide)]; rfl) (by rw [ops102_c2 31 (by decide)]; rfl)
    (by rw [ops102_c2 32 (by decide)]; rfl) (by rw [ops102_c2 33 (by decide)]; rfl)
    (by rw [ops102_c2 34 (by decide)]; rfl) (by rw [ops102_c2 35 (by decide)]; rfl)
    (by rw [ops102_c2 36 (by decide)]; rfl) (by rw [ops102_c2 37 (by decide)]; rfl)
  have hEx : ∀ (j i : Nat), j < 4 → i < 4 →
      (leaf.extract (128 * j) (128 * (j + 1))).extract (32 * i) (32 * (i + 1)) =
      leaf.extract (32 * (4 * j + i)) (32 * (4 * j + i + 1)) := fun j i hj hi => by
    have h := ba_extract_extract leaf (128 * j) (128 * (j + 1)) (32 * i) 32 (by omega) (by omega)
    have e1 : 32 * i + 32 = 32 * (i + 1) := by omega
    have e2 : 128 * j + 32 * i = 32 * (4 * j + i) := by omega
    have e3 : 32 * (4 * j + i) + 32 = 32 * (4 * j + i + 1) := by omega
    rw [e1, e2, e3] at h; exact h
  have hListEq :
      b3.extract 96 128 :: b3.extract 64 96 :: b3.extract 32 64 :: b3.extract 0 32 ::
      b2.extract 96 128 :: b2.extract 64 96 :: b2.extract 32 64 :: b2.extract 0 32 ::
      b1.extract 96 128 :: b1.extract 64 96 :: b1.extract 32 64 :: b1.extract 0 32 ::
      b0.extract 96 128 :: b0.extract 64 96 :: b0.extract 32 64 :: b0.extract 0 32 :: hoisted =
      leafQuadsRev leaf ++ hoisted := by
    rw [hb1Eq, hb2Eq, hb3Eq]
    dsimp only [b0, leafQuadsRev]
    simp only [List.range_succ, List.range_zero, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil]
    have h00 := hEx 0 0 (by decide) (by decide); have h01 := hEx 0 1 (by decide) (by decide)
    have h02 := hEx 0 2 (by decide) (by decide); have h03 := hEx 0 3 (by decide) (by decide)
    have h10 := hEx 1 0 (by decide) (by decide); have h11 := hEx 1 1 (by decide) (by decide)
    have h12 := hEx 1 2 (by decide) (by decide); have h13 := hEx 1 3 (by decide) (by decide)
    have h20 := hEx 2 0 (by decide) (by decide); have h21 := hEx 2 1 (by decide) (by decide)
    have h22 := hEx 2 2 (by decide) (by decide); have h23 := hEx 2 3 (by decide) (by decide)
    have h30 := hEx 3 0 (by decide) (by decide); have h31 := hEx 3 1 (by decide) (by decide)
    have h32 := hEx 3 2 (by decide) (by decide); have h33 := hEx 3 3 (by decide) (by decide)
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33 ⊢
    rw [h33, h32, h31, h30, h23, h22, h21, h20, h13, h12, h11, h10, h03, h02, h01, h00]
  rw [hListEq] at hQ3
  have hPop : RunsTo 3
      { ops := v2FnOps_102, ip := 91, codeSep := cs,
        stack := leafQuadsRev leaf ++ hoisted, altStack := C0 :: C1 :: C01 :: rAlt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_102, ip := 94, codeSep := cs,
        stack := C01 :: C1 :: C0 :: (leafQuadsRev leaf ++ hoisted), altStack := rAlt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_fromAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c2 38 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c2 39 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c2 40 (by decide)]; rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hS0 hQ0) hQ1) hQ2) hQ3) hPop)

private theorem fn102_quad_step (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs ip : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (c0 c1 c01 : EF3) (s1 s2 s0 : Nat) (leaf : ByteArray) (k : Nat) (rStk rAlt : List ByteArray)
    (hc0 : c0.canonical) (hc1 : c1.canonical) (hc01 : c01.canonical)
    (hs1 : s1 ≤ 192) (hs2 : s2 ≤ 192) (hs0 : s0 ≤ 192)
    (hk : k < 16) (hsz : leaf.size = 512) (hcanon : ∀ j < 64, FpCanon (readU64LE leaf (8 * j)))
    (hip : ip + 8 ≤ v2FnOps_102.size)
    (hP1 : RunsTo 1
      { ops := v2FnOps_102, ip := ip, codeSep := cs,
        stack := encodeScriptNum (pack17 c01) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) ::
                 leaf.extract (32 * k) (32 * (k + 1)) :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_102, ip := ip + 1, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat s1) :: encodeScriptNum (pack17 c01) :: encodeScriptNum (pack17 c1) ::
                 encodeScriptNum (pack17 c0) :: leaf.extract (32 * k) (32 * (k + 1)) :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none })
    (hP2 : RunsTo 1
      { ops := v2FnOps_102, ip := ip + 1, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat s1) :: encodeScriptNum (pack17 c01) :: encodeScriptNum (pack17 c1) ::
                 encodeScriptNum (pack17 c0) :: leaf.extract (32 * k) (32 * (k + 1)) :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_102, ip := ip + 2, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat s2) :: encodeScriptNum (Int.ofNat s1) :: encodeScriptNum (pack17 c01) ::
                 encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) :: leaf.extract (32 * k) (32 * (k + 1)) :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none })
    (hP0 : RunsTo 1
      { ops := v2FnOps_102, ip := ip + 2, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat s2) :: encodeScriptNum (Int.ofNat s1) :: encodeScriptNum (pack17 c01) ::
                 encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) :: leaf.extract (32 * k) (32 * (k + 1)) :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_102, ip := ip + 3, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat s0) :: encodeScriptNum (Int.ofNat s2) :: encodeScriptNum (Int.ofNat s1) ::
                 encodeScriptNum (pack17 c01) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) ::
                 leaf.extract (32 * k) (32 * (k + 1)) :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none })
    (h3 : v2FnOps_102[ip + 3]'(by omega) = .opSmallInt 6)
    (h4 : v2FnOps_102[ip + 4]'(by omega) = .opRoll)
    (h5 : v2FnOps_102[ip + 5]'(by omega) = .opSmallInt 9)
    (h6 : v2FnOps_102[ip + 6]'(by omega) = .opInvoke)
    (h7 : v2FnOps_102[ip + 7]'(by omega) = .opToAltStack) :
    let q := leaf.extract (32 * k) (32 * (k + 1))
    RunsTo 105
      { ops := v2FnOps_102, ip := ip, codeSep := cs,
        stack := encodeScriptNum (pack17 c01) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) ::
                 q :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_102, ip := ip + 8, codeSep := cs,
        stack := encodeScriptNum (pack17 c01) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) :: rStk,
        altStack := encodeScriptNum (WhirD13V2Spec.quadStepSpec c0 c1 c01 s1 s2 s0 q) :: rAlt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk9 := v2FnLookup_of_hasTable htbl v2FnLookup_9
  let q := leaf.extract (32 * k) (32 * (k + 1))
  have hqSz : q.size = 32 := by rw [ba_size_extract leaf (32 * k) (32 * (k + 1)) (by omega), hsz]; omega
  have ha : FpCanon (readU64LE q 0) := by simpa [q, readU64LE_extract_quad leaf k 0 hk (by decide) hsz] using hcanon (4 * k + 0) (by omega)
  have hb : FpCanon (readU64LE q 8) := by simpa [q, readU64LE_extract_quad leaf k 1 hk (by decide) hsz] using hcanon (4 * k + 1) (by omega)
  have hc : FpCanon (readU64LE q 16) := by simpa [q, readU64LE_extract_quad leaf k 2 hk (by decide) hsz] using hcanon (4 * k + 2) (by omega)
  have hd : FpCanon (readU64LE q 24) := by simpa [q, readU64LE_extract_quad leaf k 3 hk (by decide) hsz] using hcanon (4 * k + 3) (by omega)
  have hTail : RunsTo 102
      { ops := v2FnOps_102, ip := ip + 3, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat s0) :: encodeScriptNum (Int.ofNat s2) :: encodeScriptNum (Int.ofNat s1) ::
                 encodeScriptNum (pack17 c01) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) :: q :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_102, ip := ip + 8, codeSep := cs,
        stack := encodeScriptNum (pack17 c01) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) :: rStk,
        altStack := encodeScriptNum (WhirD13V2Spec.quadStepSpec c0 c1 c01 s1 s2 s0 q) :: rAlt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 97 + (1 + 0))))) (by decide)
    apply rt_smallInt 6 hact (by omega) h3
    apply rt_roll hcfg hact (by omega) h4 (fitsNum_small 6 (by decide)) rfl
    apply rt_smallInt 9 hact (by omega) h5
    apply rt_invoke cert_v2_fn9_QUAD_STEP hact (by omega) h6 hlk9 decode_v2FnBody_9
      ⟨hcfg, rfl, rfl, rfl, c0, c1, c01, s1, s2, s0, q, rStk, hc0, hc1, hc01, hs1, hs2, hs0, hqSz, ha, hb, hc, hd, rfl, rfl⟩
    apply rt_toAlt hact (by omega) h7
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans hP1 hP2) hP0) hTail)

private theorem fn102_phaseD0 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (c0 c1 c01 : EF3) (leaf : ByteArray) (rStk rAlt : List ByteArray)
    (hc0 : c0.canonical) (hc1 : c1.canonical) (hc01 : c01.canonical)
    (hsz : leaf.size = 512) (hcanon : ∀ j < 64, FpCanon (readU64LE leaf (8 * j))) :
    let q (k : Nat) := leaf.extract (32 * k) (32 * (k + 1))
    let w (s1 s2 s0 k : Nat) := encodeScriptNum (WhirD13V2Spec.quadStepSpec c0 c1 c01 s1 s2 s0 (q k))
    RunsTo 630
      { ops := v2FnOps_102, ip := 94, codeSep := cs,
        stack := encodeScriptNum (pack17 c01) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) ::
                 q 15 :: q 14 :: q 13 :: q 12 :: q 11 :: q 10 :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_102, ip := 142, codeSep := cs,
        stack := encodeScriptNum (pack17 c01) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) :: rStk,
        altStack := w 90 45 93 10 :: w 42 117 165 11 :: w 54 123 171 12 ::
                    w 6 3 51 13 :: w 126 159 15 14 :: w 78 39 87 15 :: rAlt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  apply rt_cast_cost'
  · apply runsTo_trans
    · exact fn102_quad_step tx idx cfg fnOut hcfg htbl cs 94 ctrl hact c0 c1 c01 78 39 87 leaf 15 _ rAlt hc0 hc1 hc01 (by decide) (by decide) (by decide) (by decide) hsz hcanon (by rw [ops102_size]; decide)
        (step1_push_u8_lo 78 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c3 0 (by decide)]; rfl) (by decide))
        (step1_push_u8_lo 39 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c3 1 (by decide)]; rfl) (by decide))
        (step1_push_u8_lo 87 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c3 2 (by decide)]; rfl) (by decide))
        (by rw [ops102_c3 3 (by decide)]; rfl) (by rw [ops102_c3 4 (by decide)]; rfl) (by rw [ops102_c3 5 (by decide)]; rfl) (by rw [ops102_c3 6 (by decide)]; rfl) (by rw [ops102_c3 7 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn102_quad_step tx idx cfg fnOut hcfg htbl cs 102 ctrl hact c0 c1 c01 126 159 15 leaf 14 _ _ hc0 hc1 hc01 (by decide) (by decide) (by decide) (by decide) hsz hcanon (by rw [ops102_size]; decide)
        (step1_push_u8_lo 126 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c3 8 (by decide)]; rfl) (by decide))
        (step1_push_u8_hi 159 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c3 9 (by decide)]; rfl) (by decide))
        (step1_smallInt _ 15 rfl hact (by dsimp; rw [ops102_size]; decide) (by rw [ops102_c3 10 (by decide)]; rfl))
        (by rw [ops102_c3 11 (by decide)]; rfl) (by rw [ops102_c3 12 (by decide)]; rfl) (by rw [ops102_c3 13 (by decide)]; rfl) (by rw [ops102_c3 14 (by decide)]; rfl) (by rw [ops102_c3 15 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn102_quad_step tx idx cfg fnOut hcfg htbl cs 110 ctrl hact c0 c1 c01 6 3 51 leaf 13 _ _ hc0 hc1 hc01 (by decide) (by decide) (by decide) (by decide) hsz hcanon (by rw [ops102_size]; decide)
        (step1_smallInt _ 6 rfl hact (by dsimp; rw [ops102_size]; decide) (by rw [ops102_c3 16 (by decide)]; rfl))
        (step1_smallInt _ 3 rfl hact (by dsimp; rw [ops102_size]; decide) (by rw [ops102_c3 17 (by decide)]; rfl))
        (step1_push_u8_lo 51 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c3 18 (by decide)]; rfl) (by decide))
        (by rw [ops102_c3 19 (by decide)]; rfl) (by rw [ops102_c3 20 (by decide)]; rfl) (by rw [ops102_c3 21 (by decide)]; rfl) (by rw [ops102_c3 22 (by decide)]; rfl) (by rw [ops102_c3 23 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn102_quad_step tx idx cfg fnOut hcfg htbl cs 118 ctrl hact c0 c1 c01 54 123 171 leaf 12 _ _ hc0 hc1 hc01 (by decide) (by decide) (by decide) (by decide) hsz hcanon (by rw [ops102_size]; decide)
        (step1_push_u8_lo 54 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c3 24 (by decide)]; rfl) (by decide))
        (step1_push_u8_lo 123 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c3 25 (by decide)]; rfl) (by decide))
        (step1_push_u8_hi 171 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c3 26 (by decide)]; rfl) (by decide))
        (by rw [ops102_c3 27 (by decide)]; rfl) (by rw [ops102_c3 28 (by decide)]; rfl) (by rw [ops102_c3 29 (by decide)]; rfl) (by rw [ops102_c3 30 (by decide)]; rfl) (by rw [ops102_c3 31 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn102_quad_step tx idx cfg fnOut hcfg htbl cs 126 ctrl hact c0 c1 c01 42 117 165 leaf 11 _ _ hc0 hc1 hc01 (by decide) (by decide) (by decide) (by decide) hsz hcanon (by rw [ops102_size]; decide)
        (step1_push_u8_lo 42 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c3 32 (by decide)]; rfl) (by decide))
        (step1_push_u8_lo 117 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c3 33 (by decide)]; rfl) (by decide))
        (step1_push_u8_hi 165 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c3 34 (by decide)]; rfl) (by decide))
        (by rw [ops102_c3 35 (by decide)]; rfl) (by rw [ops102_c3 36 (by decide)]; rfl) (by rw [ops102_c3 37 (by decide)]; rfl) (by rw [ops102_c3 38 (by decide)]; rfl) (by rw [ops102_c3 39 (by decide)]; rfl)
    exact fn102_quad_step tx idx cfg fnOut hcfg htbl cs 134 ctrl hact c0 c1 c01 90 45 93 leaf 10 _ _ hc0 hc1 hc01 (by decide) (by decide) (by decide) (by decide) hsz hcanon (by rw [ops102_size]; decide)
      (step1_push_u8_lo 90 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c3 40 (by decide)]; rfl) (by decide))
      (step1_push_u8_lo 45 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c3 41 (by decide)]; rfl) (by decide))
      (step1_push_u8_lo 93 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c3 42 (by decide)]; rfl) (by decide))
      (by rw [ops102_c3 43 (by decide)]; rfl) (by rw [ops102_c3 44 (by decide)]; rfl) (by rw [ops102_c3 45 (by decide)]; rfl) (by rw [ops102_c3 46 (by decide)]; rfl) (by rw [ops102_c3 47 (by decide)]; rfl)
  · decide

private theorem fn102_phaseD1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (c0 c1 c01 : EF3) (leaf : ByteArray) (rStk rAlt : List ByteArray)
    (hc0 : c0.canonical) (hc1 : c1.canonical) (hc01 : c01.canonical)
    (hsz : leaf.size = 512) (hcanon : ∀ j < 64, FpCanon (readU64LE leaf (8 * j))) :
    let q (k : Nat) := leaf.extract (32 * k) (32 * (k + 1))
    let w (s1 s2 s0 k : Nat) := encodeScriptNum (WhirD13V2Spec.quadStepSpec c0 c1 c01 s1 s2 s0 (q k))
    RunsTo 630
      { ops := v2FnOps_102, ip := 142, codeSep := cs,
        stack := encodeScriptNum (pack17 c01) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) ::
                 q 9 :: q 8 :: q 7 :: q 6 :: q 5 :: q 4 :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_102, ip := 190, codeSep := cs,
        stack := encodeScriptNum (pack17 c01) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) :: rStk,
        altStack := w 132 162 18 4 :: w 84 42 90 5 :: w 12 6 54 6 ::
                    w 156 78 126 7 :: w 18 9 57 8 :: w 162 81 129 9 :: rAlt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  apply rt_cast_cost'
  · apply runsTo_trans
    · exact fn102_quad_step tx idx cfg fnOut hcfg htbl cs 142 ctrl hact c0 c1 c01 162 81 129 leaf 9 _ rAlt hc0 hc1 hc01 (by decide) (by decide) (by decide) (by decide) hsz hcanon (by rw [ops102_size]; decide)
        (step1_push_u8_hi 162 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c4 0 (by decide)]; rfl) (by decide))
        (step1_push_u8_lo 81 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c4 1 (by decide)]; rfl) (by decide))
        (step1_push_u8_hi 129 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c4 2 (by decide)]; rfl) (by decide))
        (by rw [ops102_c4 3 (by decide)]; rfl) (by rw [ops102_c4 4 (by decide)]; rfl) (by rw [ops102_c4 5 (by decide)]; rfl) (by rw [ops102_c4 6 (by decide)]; rfl) (by rw [ops102_c4 7 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn102_quad_step tx idx cfg fnOut hcfg htbl cs 150 ctrl hact c0 c1 c01 18 9 57 leaf 8 _ _ hc0 hc1 hc01 (by decide) (by decide) (by decide) (by decide) hsz hcanon (by rw [ops102_size]; decide)
        (step1_push_u8_lo 18 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c4 8 (by decide)]; rfl) (by decide))
        (step1_smallInt _ 9 rfl hact (by dsimp; rw [ops102_size]; decide) (by rw [ops102_c4 9 (by decide)]; rfl))
        (step1_push_u8_lo 57 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c4 10 (by decide)]; rfl) (by decide))
        (by rw [ops102_c4 11 (by decide)]; rfl) (by rw [ops102_c4 12 (by decide)]; rfl) (by rw [ops102_c4 13 (by decide)]; rfl) (by rw [ops102_c4 14 (by decide)]; rfl) (by rw [ops102_c4 15 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn102_quad_step tx idx cfg fnOut hcfg htbl cs 158 ctrl hact c0 c1 c01 156 78 126 leaf 7 _ _ hc0 hc1 hc01 (by decide) (by decide) (by decide) (by decide) hsz hcanon (by rw [ops102_size]; decide)
        (step1_push_u8_hi 156 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c4 16 (by decide)]; rfl) (by decide))
        (step1_push_u8_lo 78 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c4 17 (by decide)]; rfl) (by decide))
        (step1_push_u8_lo 126 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c4 18 (by decide)]; rfl) (by decide))
        (by rw [ops102_c4 19 (by decide)]; rfl) (by rw [ops102_c4 20 (by decide)]; rfl) (by rw [ops102_c4 21 (by decide)]; rfl) (by rw [ops102_c4 22 (by decide)]; rfl) (by rw [ops102_c4 23 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn102_quad_step tx idx cfg fnOut hcfg htbl cs 166 ctrl hact c0 c1 c01 12 6 54 leaf 6 _ _ hc0 hc1 hc01 (by decide) (by decide) (by decide) (by decide) hsz hcanon (by rw [ops102_size]; decide)
        (step1_smallInt _ 12 rfl hact (by dsimp; rw [ops102_size]; decide) (by rw [ops102_c4 24 (by decide)]; rfl))
        (step1_smallInt _ 6 rfl hact (by dsimp; rw [ops102_size]; decide) (by rw [ops102_c4 25 (by decide)]; rfl))
        (step1_push_u8_lo 54 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c4 26 (by decide)]; rfl) (by decide))
        (by rw [ops102_c4 27 (by decide)]; rfl) (by rw [ops102_c4 28 (by decide)]; rfl) (by rw [ops102_c4 29 (by decide)]; rfl) (by rw [ops102_c4 30 (by decide)]; rfl) (by rw [ops102_c4 31 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn102_quad_step tx idx cfg fnOut hcfg htbl cs 174 ctrl hact c0 c1 c01 84 42 90 leaf 5 _ _ hc0 hc1 hc01 (by decide) (by decide) (by decide) (by decide) hsz hcanon (by rw [ops102_size]; decide)
        (step1_push_u8_lo 84 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c4 32 (by decide)]; rfl) (by decide))
        (step1_push_u8_lo 42 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c4 33 (by decide)]; rfl) (by decide))
        (step1_push_u8_lo 90 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c4 34 (by decide)]; rfl) (by decide))
        (by rw [ops102_c4 35 (by decide)]; rfl) (by rw [ops102_c4 36 (by decide)]; rfl) (by rw [ops102_c4 37 (by decide)]; rfl) (by rw [ops102_c4 38 (by decide)]; rfl) (by rw [ops102_c4 39 (by decide)]; rfl)
    exact fn102_quad_step tx idx cfg fnOut hcfg htbl cs 182 ctrl hact c0 c1 c01 132 162 18 leaf 4 _ _ hc0 hc1 hc01 (by decide) (by decide) (by decide) (by decide) hsz hcanon (by rw [ops102_size]; decide)
      (step1_push_u8_hi 132 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c4 40 (by decide)]; rfl) (by decide))
      (step1_push_u8_hi 162 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c4 41 (by decide)]; rfl) (by decide))
      (step1_push_u8_lo 18 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c4 42 (by decide)]; rfl) (by decide))
      (by rw [ops102_c4 43 (by decide)]; rfl) (by rw [ops102_c4 44 (by decide)]; rfl) (by rw [ops102_c4 45 (by decide)]; rfl) (by rw [ops102_c4 46 (by decide)]; rfl) (by rw [ops102_c4 47 (by decide)]; rfl)
  · decide

private theorem fn102_phaseD2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (c0 c1 c01 : EF3) (leaf : ByteArray) (rStk rAlt : List ByteArray)
    (hc0 : c0.canonical) (hc1 : c1.canonical) (hc01 : c01.canonical)
    (hsz : leaf.size = 512) (hcanon : ∀ j < 64, FpCanon (readU64LE leaf (8 * j))) :
    let q (k : Nat) := leaf.extract (32 * k) (32 * (k + 1))
    let w (s1 s2 s0 k : Nat) := encodeScriptNum (WhirD13V2Spec.quadStepSpec c0 c1 c01 s1 s2 s0 (q k))
    RunsTo 420
      { ops := v2FnOps_102, ip := 190, codeSep := cs,
        stack := encodeScriptNum (pack17 c01) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) ::
                 q 3 :: q 2 :: q 1 :: q 0 :: rStk,
        altStack := rAlt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_102, ip := 222, codeSep := cs,
        stack := encodeScriptNum (pack17 c01) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) :: rStk,
        altStack := w 96 48 96 0 :: w 48 120 168 1 :: w 168 84 132 2 :: w 120 156 12 3 :: rAlt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  apply rt_cast_cost'
  · apply runsTo_trans
    · exact fn102_quad_step tx idx cfg fnOut hcfg htbl cs 190 ctrl hact c0 c1 c01 120 156 12 leaf 3 _ rAlt hc0 hc1 hc01 (by decide) (by decide) (by decide) (by decide) hsz hcanon (by rw [ops102_size]; decide)
        (step1_push_u8_lo 120 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c5 0 (by decide)]; rfl) (by decide))
        (step1_push_u8_hi 156 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c5 1 (by decide)]; rfl) (by decide))
        (step1_smallInt _ 12 rfl hact (by dsimp; rw [ops102_size]; decide) (by rw [ops102_c5 2 (by decide)]; rfl))
        (by rw [ops102_c5 3 (by decide)]; rfl) (by rw [ops102_c5 4 (by decide)]; rfl) (by rw [ops102_c5 5 (by decide)]; rfl) (by rw [ops102_c5 6 (by decide)]; rfl) (by rw [ops102_c5 7 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn102_quad_step tx idx cfg fnOut hcfg htbl cs 198 ctrl hact c0 c1 c01 168 84 132 leaf 2 _ _ hc0 hc1 hc01 (by decide) (by decide) (by decide) (by decide) hsz hcanon (by rw [ops102_size]; decide)
        (step1_push_u8_hi 168 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c5 8 (by decide)]; rfl) (by decide))
        (step1_push_u8_lo 84 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c5 9 (by decide)]; rfl) (by decide))
        (step1_push_u8_hi 132 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c5 10 (by decide)]; rfl) (by decide))
        (by rw [ops102_c5 11 (by decide)]; rfl) (by rw [ops102_c5 12 (by decide)]; rfl) (by rw [ops102_c5 13 (by decide)]; rfl) (by rw [ops102_c5 14 (by decide)]; rfl) (by rw [ops102_c5 15 (by decide)]; rfl)
    apply runsTo_trans
    · exact fn102_quad_step tx idx cfg fnOut hcfg htbl cs 206 ctrl hact c0 c1 c01 48 120 168 leaf 1 _ _ hc0 hc1 hc01 (by decide) (by decide) (by decide) (by decide) hsz hcanon (by rw [ops102_size]; decide)
        (step1_push_u8_lo 48 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c5 16 (by decide)]; rfl) (by decide))
        (step1_push_u8_lo 120 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c5 17 (by decide)]; rfl) (by decide))
        (step1_push_u8_hi 168 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c5 18 (by decide)]; rfl) (by decide))
        (by rw [ops102_c5 19 (by decide)]; rfl) (by rw [ops102_c5 20 (by decide)]; rfl) (by rw [ops102_c5 21 (by decide)]; rfl) (by rw [ops102_c5 22 (by decide)]; rfl) (by rw [ops102_c5 23 (by decide)]; rfl)
    exact fn102_quad_step tx idx cfg fnOut hcfg htbl cs 214 ctrl hact c0 c1 c01 96 48 96 leaf 0 _ _ hc0 hc1 hc01 (by decide) (by decide) (by decide) (by decide) hsz hcanon (by rw [ops102_size]; decide)
      (step1_push_u8_lo 96 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c5 24 (by decide)]; rfl) (by decide))
      (step1_push_u8_lo 48 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c5 25 (by decide)]; rfl) (by decide))
      (step1_push_u8_lo 96 (by decide) (by decide) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c5 26 (by decide)]; rfl) (by decide))
      (by rw [ops102_c5 27 (by decide)]; rfl) (by rw [ops102_c5 28 (by decide)]; rfl) (by rw [ops102_c5 29 (by decide)]; rfl) (by rw [ops102_c5 30 (by decide)]; rfl) (by rw [ops102_c5 31 (by decide)]; rfl)
  · decide

private theorem fn102_phaseE (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (a0 a1 a2 a3 a4 a5 : EF3) (ybi2 ybi3 ybi4 ybi5 u : Int)
    (ha2 : a2.canonical) (ha3 : a3.canonical) (ha4 : a4.canonical) (ha5 : a5.canonical)
    (hy2 : FpCanon ybi2) (hy3 : FpCanon ybi3) (hy4 : FpCanon ybi4) (hy5 : FpCanon ybi5)
    (C01 C1 C0 : ByteArray) (w15 w14 w13 w12 w11 w10 w9 w8 w7 w6 w5 w4 w3 w2 w1 w0 : Int)
    (hws : ∀ w ∈ [w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0], PackedBound (4 * PNat ^ 2) w)
    (rest altOut : List ByteArray) :
    let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                   encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                   encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                   encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 ::
                   encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: rest
    let ws := [w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
    RunsTo 911
      { ops := v2FnOps_102, ip := 222, codeSep := cs,
        stack := C01 :: C1 :: C0 :: hoisted,
        altStack := encodeScriptNum w0 :: encodeScriptNum w1 :: encodeScriptNum w2 :: encodeScriptNum w3 ::
                    encodeScriptNum w4 :: encodeScriptNum w5 :: encodeScriptNum w6 :: encodeScriptNum w7 ::
                    encodeScriptNum w8 :: encodeScriptNum w9 :: encodeScriptNum w10 :: encodeScriptNum w11 ::
                    encodeScriptNum w12 :: encodeScriptNum w13 :: encodeScriptNum w14 :: encodeScriptNum w15 ::
                    encodeScriptNum ybi2 :: encodeScriptNum ybi3 :: encodeScriptNum ybi4 :: encodeScriptNum ybi5 ::
                    encodeScriptNum u :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_102, ip := 243, codeSep := cs,
        stack := encodeScriptNum u :: encodeScriptNum (t0Fold4Spec a2 a3 a4 a5 ybi2 ybi3 ybi4 ybi5 ws) :: hoisted,
        altStack := altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk101 := v2FnLookup_of_hasTable htbl v2FnLookup_101
  let ws := [w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
  have hPop : RunsTo 18
      { ops := v2FnOps_102, ip := 222, codeSep := cs,
        stack := C01 :: C1 :: C0 ::
                 encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                 encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                 encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                 encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 ::
                 encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: rest,
        altStack := encodeScriptNum w0 :: encodeScriptNum w1 :: encodeScriptNum w2 :: encodeScriptNum w3 ::
                    encodeScriptNum w4 :: encodeScriptNum w5 :: encodeScriptNum w6 :: encodeScriptNum w7 ::
                    encodeScriptNum w8 :: encodeScriptNum w9 :: encodeScriptNum w10 :: encodeScriptNum w11 ::
                    encodeScriptNum w12 :: encodeScriptNum w13 :: encodeScriptNum w14 :: encodeScriptNum w15 ::
                    encodeScriptNum ybi2 :: encodeScriptNum ybi3 :: encodeScriptNum ybi4 :: encodeScriptNum ybi5 ::
                    encodeScriptNum u :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_102, ip := 240, codeSep := cs,
        stack := ws.map encodeScriptNum ++
                 encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                 encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                 encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                 encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 ::
                 encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: rest,
        altStack := encodeScriptNum ybi2 :: encodeScriptNum ybi3 :: encodeScriptNum ybi4 :: encodeScriptNum ybi5 ::
                    encodeScriptNum u :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))) (by decide)
    apply rt_2drop hact (by rw [ops102_size]; decide) (by rw [ops102_c5 32 (by decide)]; rfl)
    apply rt_drop hact (by rw [ops102_size]; decide) (by rw [ops102_c5 33 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c5 34 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c5 35 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c5 36 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c5 37 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c5 38 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c5 39 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c5 40 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c5 41 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c5 42 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c5 43 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c5 44 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c5 45 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c5 46 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c5 47 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c5 48 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c5 49 (by decide)]; rfl)
    exact runsTo_refl _
  have hCall : RunsTo 893
      { ops := v2FnOps_102, ip := 240, codeSep := cs,
        stack := ws.map encodeScriptNum ++
                 encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                 encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                 encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                 encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 ::
                 encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: rest,
        altStack := encodeScriptNum ybi2 :: encodeScriptNum ybi3 :: encodeScriptNum ybi4 :: encodeScriptNum ybi5 ::
                    encodeScriptNum u :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_102, ip := 243, codeSep := cs,
        stack := encodeScriptNum u :: encodeScriptNum (t0Fold4Spec a2 a3 a4 a5 ybi2 ybi3 ybi4 ybi5 ws) ::
                 encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                 encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                 encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                 encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 ::
                 encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: rest,
        altStack := altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 890 + (1 + 0))) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x65]) hcfg hact (by rw [ops102_size]; decide) (by rw [ops102_c5 50 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn101_T0_FOLD4 hact (by rw [ops102_size]; decide) (by rw [ops102_c5 51 (by decide)]; rfl) hlk101 decode_v2FnBody_101
      ⟨hcfg, htbl, rfl, rfl, a2, a3, a4, a5, ybi2, ybi3, ybi4, ybi5, ws,
       encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: rest,
       ha2, ha3, ha4, ha5, hy2, hy3, hy4, hy5, rfl, hws, rfl, rfl, rfl⟩
    apply rt_fromAlt hact (by rw [ops102_size]; decide) (by rw [ops102_c5 52 (by decide)]; rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans hPop hCall)

/-- **Certified `v2FnBody_102` (`FOLD_T0_BASE_K6`, 370 B, 243 ops):** complete 6-level
    64-element base-field WHIR leaf fold (`512 B → 16 × 32 B → 16 × QUAD_STEP → T0_FOLD4`)
    plus free `u = ybi^64 mod P` (`foldT0BaseK6Spec_u_eq_pow64`), with output limb bound
    `109·P² < 2^135` (`foldT0BaseK6Spec_packedBound`) and exact `EF3` equivalence
    (`unpack17_foldT0BaseK6Spec`)! -/
theorem cert_v2_fn102_FOLD_T0_BASE_K6 :
    FnSpec v2FnOps_102 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 2765 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a0 a1 a2 a3 a4 a5 : EF3) (leaf : ByteArray) (ybi : Int) (rest : List ByteArray),
        a0.canonical ∧ a1.canonical ∧ a2.canonical ∧ a3.canonical ∧ a4.canonical ∧ a5.canonical ∧
        leaf.size = 512 ∧ (∀ j < 64, FpCanon (readU64LE leaf (8 * j))) ∧ FpCanon ybi ∧
        let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                       encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                       encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                       encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 ::
                       encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: rest
        let (finalPk, u) := foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 leaf ybi
        sin = encodeScriptNum ybi :: leaf :: hoisted ∧
        sout = encodeScriptNum u :: encodeScriptNum finalPk :: hoisted) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, a0, a1, a2, a3, a4, a5, leaf, ybi, rest,
     ha0, ha1, ha2, ha3, ha4, ha5, hsz, hcanon, hybi, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let ybi1 := (ybi * ybi) % P; let ybi2 := (ybi1 * ybi1) % P
  let ybi3 := (ybi2 * ybi2) % P; let ybi4 := (ybi3 * ybi3) % P
  let ybi5 := (ybi4 * ybi4) % P; let u := (ybi5 * ybi5) % P
  let c0 := EF3.scale a0 ybi; let c1 := EF3.scale a1 ybi1; let c01 := EF3.mul c0 c1
  have hy : ∀ x : Int, FpCanon ((x * x) % P) := fun x =>
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hsc : ∀ (a : EF3) (s : Int), (EF3.scale a s).canonical := fun a s =>
    ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have hc0C : c0.canonical := hsc _ _
  have hc1C : c1.canonical := hsc _ _
  have hc01C : c01.canonical := EF3.mul_canonical _ _
  let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                 encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                 encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                 encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 ::
                 encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: rest
  have hA := fn102_phaseA tx idx cfg fnOut hcfg cs ctrl hact ybi hybi (leaf :: hoisted) altOut
  have hB := fn102_phaseB tx idx cfg fnOut hcfg htbl cs ctrl hact a0 a1 a2 a3 a4 a5 ybi ybi1 leaf
    ha0 ha1 hybi (hy _) rest
    (encodeScriptNum ybi2 :: encodeScriptNum ybi3 :: encodeScriptNum ybi4 :: encodeScriptNum ybi5 :: encodeScriptNum u :: altOut)
  have hC := fn102_phaseC tx idx cfg fnOut hcfg cs ctrl hact leaf
    (encodeScriptNum (pack17 c0)) (encodeScriptNum (pack17 c1)) (encodeScriptNum (pack17 c01)) hsz hoisted
    (encodeScriptNum ybi2 :: encodeScriptNum ybi3 :: encodeScriptNum ybi4 :: encodeScriptNum ybi5 :: encodeScriptNum u :: altOut)
  have hD0 := fn102_phaseD0 tx idx cfg fnOut hcfg htbl cs ctrl hact c0 c1 c01 leaf
    (leaf.extract (32 * 9) (32 * 10) :: leaf.extract (32 * 8) (32 * 9) ::
     leaf.extract (32 * 7) (32 * 8) :: leaf.extract (32 * 6) (32 * 7) ::
     leaf.extract (32 * 5) (32 * 6) :: leaf.extract (32 * 4) (32 * 5) ::
     leaf.extract (32 * 3) (32 * 4) :: leaf.extract (32 * 2) (32 * 3) ::
     leaf.extract (32 * 1) (32 * 2) :: leaf.extract (32 * 0) (32 * 1) :: hoisted)
    (encodeScriptNum ybi2 :: encodeScriptNum ybi3 :: encodeScriptNum ybi4 :: encodeScriptNum ybi5 :: encodeScriptNum u :: altOut)
    hc0C hc1C hc01C hsz hcanon
  have ⟨_, hwsB⟩ := leafQuads_props c0 c1 c01 leaf hc0C hc1C hc01C hsz hcanon
  dsimp only [foldT0BaseK6Spec]
  dsimp only [leafQuadsRev, qshList, List.range_succ, List.range_zero, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.zip_cons_cons,
    List.zip_nil_right] at hC hwsB ⊢
  rw [ops102_size]
  apply rt_cast_cost'
  · apply runsTo_trans
    · exact hA
    apply runsTo_trans
    · exact hB
    apply runsTo_trans
    · exact hC
    apply runsTo_trans
    · exact hD0
    apply runsTo_trans
    · exact fn102_phaseD1 tx idx cfg fnOut hcfg htbl cs ctrl hact c0 c1 c01 leaf
        (leaf.extract (32 * 3) (32 * 4) :: leaf.extract (32 * 2) (32 * 3) ::
         leaf.extract (32 * 1) (32 * 2) :: leaf.extract (32 * 0) (32 * 1) :: hoisted)
        _ hc0C hc1C hc01C hsz hcanon
    apply runsTo_trans
    · exact fn102_phaseD2 tx idx cfg fnOut hcfg htbl cs ctrl hact c0 c1 c01 leaf hoisted _ hc0C hc1C hc01C hsz hcanon
    exact fn102_phaseE tx idx cfg fnOut hcfg htbl cs ctrl hact a0 a1 a2 a3 a4 a5 ybi2 ybi3 ybi4 ybi5 u
      ha2 ha3 ha4 ha5 (hy _) (hy _) (hy _) (hy _)
      (encodeScriptNum (pack17 c01)) (encodeScriptNum (pack17 c1)) (encodeScriptNum (pack17 c0))
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwsB rest altOut
  · decide

end CashVM.WhirD13V2Cert
