import CashVM.Plonky3D28CertFriDeepC

/-!
# Certified Plonky3 `d28-p2-1tx-cap5` Concrete 16-Step Kronecker RC Closure (`fn[0]`)

Eliminates the uninterpreted `P3Fn9LoopRun` existential and `padScriptNum`/`p3Unpack17x3Nonneg`
side-conditions from `Plonky3D28CertRoleCode.lean` (`fn[0]`, Input 1 `ROLE_CODE`):

1. Defines `P3Lanes11` (11 × 136-bit packed Goldilocks lanes matching `187 B = 11 × 17 B`),
   proves the linear packing homomorphism `(acc.addScaled e w).pack = acc.pack + e * w.pack`,
   and proves the 11-slot no-carry unpacking theorem (`p3_split187_eleven_slots`) bridging
   `padScriptNum 187` + `p3Unpack17x3Nonneg 11` + `p3Unpack17x3Push` directly into an exact
   11-element list of canonical `P3EF3` round constants (`p3Lanes11ToEF3List`).
2. Extracts all 16 concrete `(m1, w1, m2, w2)` round-constant Kronecker multipliers from the
   shipped 720-byte `p3Fn0_p5` blob and tag masks `p3Fn0KronBits1` / `p3Fn0KronBits2`,
   verifying by pure-kernel `decide` that EVERY 136-bit lane stays strictly below `2^135`
   (`128 * 256^16`, zero inter-lane carry, unconditionally non-negative 17-byte slices) and
   that the exact step cost is `p3Fn0KronCost = 7552`.
3. Proves `p3Fn0Kron_certified_run` for ANY canonical `zeta : P3EF3`, producing:
   - `P3Fn9LoopRun 16 ... (p3Fn0KronEval zeta) ByteArray.empty 7552`
   - `padScriptNum (encodeScriptNum ce.c_j) 187 = some b_j` with `b_j.size = 187`
   - `p3Unpack17x3Nonneg 11 b0 b1 b2`
   - `p3Unpack17x3Push b0 b1 b2 11 [] = pushP3EF3List (p3Fn0Rc11 zeta) []` (11 canonical `P3EF3`s).

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.Plonky3D28Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.Plonky3D28Bytes CashVM.Plonky3D28Spec CashVM.Plonky3D28Decode

/-! ## 1. Constants, Lagrange Basis & `P3Fn9LoopRun` Definition -/

/-- Butterfly generator and Kronecker constants embedded in `fn[0]`. -/
def p3Fn0G2 : Int := 18446462594437873665
def p3Fn0G4 : Int := 1099511627520
def p3Fn0G8 : Int := 68719476736
def p3Fn0KronG0 : Int := 18446673700670423041
def p3Fn0KronBits2 : Int := 714429781
def p3Fn0KronBits1 : Int := 1431656107

/-- Pure mathematical Lagrange basis (16 canonical `P3EF3`s) computed by `fn[0]` from `zeta`. -/
def p3Fn0Basis16 (zeta : P3EF3) : List P3EF3 :=
  let p1 := P3EF3.pow2k zeta 5
  let sq5 := P3EF3.sq p1
  let sq6 := P3EF3.sq sq5
  let sq7 := P3EF3.sq sq6
  let sq8 := P3EF3.sq sq7
  let sc9 := P3EF3.scale sq8 p3Inv32
  let b0 : P3EF3 := ⟨fpAdd p3Inv32 sc9.c0, sc9.c1, sc9.c2⟩
  let b1 : P3EF3 := ⟨fpSub p3Inv32 sc9.c0, (P - sc9.c1) % P, (P - sc9.c2) % P⟩
  let l4 := p3Fn7Out sq7 p3Fn0G2 1 [b0, b1]
  let l8 := p3Fn7Out sq6 p3Fn0G4 1 l4.reverse
  p3Fn7Out sq5 p3Fn0G8 1 l8.reverse

/-- Exact relational trace of `n` iterations of `fn[9]` folding basis elements `as` against `blob`. -/
inductive P3Fn9LoopRun :
    Nat → Int → Int → Int → P3EF3 → ByteArray → P3EF3 → List P3EF3 →
    Int → Int → Int → P3EF3 → ByteArray → Nat → Prop where
  | nil {b1 b2 g c blob b} :
      P3Fn9LoopRun 0 b1 b2 g c blob b [] b1 b2 g c blob 0
  | cons {n b1 b2 g c blob b a as b1e b2e ge ce blobe restCost m1 m2} :
      FpCanon g → a.canonical → b.canonical →
      FitsNum c.c0 → FitsNum c.c1 → FitsNum c.c2 →
      0 ≤ b1 → FitsNum b1 → FitsNum (Int.fdiv b1 4) →
      0 ≤ b2 → FitsNum b2 → FitsNum (Int.fdiv b2 4) →
      (let e2 := P3EF3.scale (P3EF3.mul a b) g
       let e3 := P3EF3.add a e2
       let e4 := P3EF3.sub a e2
       let af1 := blob.extract 1 blob.size
       let ch1 := af1.extract 0 (8 * m1)
       let bl1 := af1.extract (8 * m1) af1.size
       let v1 := p3KronBaseVal ch1 m1
       let v1' := p3KronTagVal v1 (Int.tmod b1 4)
       let c1 : P3EF3 := ⟨e4.c0 * v1' + c.c0, e4.c1 * v1' + c.c1, e4.c2 * v1' + c.c2⟩
       let af2 := bl1.extract 1 bl1.size
       let ch2 := af2.extract 0 (8 * m2)
       let v2 := p3KronBaseVal ch2 m2
       let v2' := p3KronTagVal v2 (Int.tmod b2 4)
       let c2 : P3EF3 := ⟨e3.c0 * v2' + c1.c0, e3.c1 * v2' + c1.c1, e3.c2 * v2' + c1.c2⟩
       1 + 8 * m1 ≤ blob.size ∧ decodeScriptNum (blob.extract 0 1) = Int.ofNat (8 * m1) ∧ 17 + 17 * m1 ≤ 10000 ∧
       FitsNum v1 ∧ FitsNum v1' ∧
       FitsNum (e4.c2 * v1') ∧ FitsNum (e4.c1 * v1') ∧ FitsNum (e4.c0 * v1') ∧
       FitsNum c1.c2 ∧ FitsNum c1.c1 ∧ FitsNum c1.c0 ∧
       1 + 8 * m2 ≤ bl1.size ∧ decodeScriptNum (bl1.extract 0 1) = Int.ofNat (8 * m2) ∧ 17 + 17 * m2 ≤ 10000 ∧
       FitsNum v2 ∧ FitsNum v2' ∧
       FitsNum (e3.c2 * v2') ∧ FitsNum (e3.c1 * v2') ∧ FitsNum (e3.c0 * v2') ∧
       FitsNum c2.c2 ∧ FitsNum c2.c1 ∧ FitsNum c2.c0) →
      (let e2 := P3EF3.scale (P3EF3.mul a b) g
       let e3 := P3EF3.add a e2
       let e4 := P3EF3.sub a e2
       let af1 := blob.extract 1 blob.size
       let ch1 := af1.extract 0 (8 * m1)
       let bl1 := af1.extract (8 * m1) af1.size
       let v1 := p3KronBaseVal ch1 m1
       let v1' := p3KronTagVal v1 (Int.tmod b1 4)
       let c1 : P3EF3 := ⟨e4.c0 * v1' + c.c0, e4.c1 * v1' + c.c1, e4.c2 * v1' + c.c2⟩
       let af2 := bl1.extract 1 bl1.size
       let ch2 := af2.extract 0 (8 * m2)
       let bl2 := af2.extract (8 * m2) af2.size
       let v2 := p3KronBaseVal ch2 m2
       let v2' := p3KronTagVal v2 (Int.tmod b2 4)
       let c2 : P3EF3 := ⟨e3.c0 * v2' + c1.c0, e3.c1 * v2' + c1.c1, e3.c2 * v2' + c1.c2⟩
       P3Fn9LoopRun n (Int.fdiv b1 4) (Int.fdiv b2 4) (fpMul g p3Fn9StepG) c2 bl2 b as b1e b2e ge ce blobe restCost) →
      P3Fn9LoopRun (n + 1) b1 b2 g c blob b (a :: as) b1e b2e ge ce blobe
        ((244 + p3Fn11Cost m1 + p3Fn11Cost m2) + restCost)

/-! ## 2. 11-Lane (`11 × 136`-bit = `187 B`) No-Carry Kronecker Packing -/

/-- 11-lane base-`2^136` (`256^17`) accumulator matching `fn[9]` & `fn[14]`. -/
structure P3Lanes11 where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  l4 : Nat
  l5 : Nat
  l6 : Nat
  l7 : Nat
  l8 : Nat
  l9 : Nat
  l10 : Nat
  deriving DecidableEq, Repr

def P3Lanes11.zero : P3Lanes11 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def B136 : Nat := 256 ^ 17
def L135 : Nat := 128 * 256 ^ 16

def P3Lanes11.pack (L : P3Lanes11) : Nat :=
  L.l0 + B136 * (L.l1 + B136 * (L.l2 + B136 * (L.l3 + B136 * (L.l4 + B136 *
    (L.l5 + B136 * (L.l6 + B136 * (L.l7 + B136 * (L.l8 + B136 * (L.l9 + B136 * L.l10)))))))))

def P3Lanes11.addScaled (acc : P3Lanes11) (e : Nat) (w : P3Lanes11) : P3Lanes11 :=
  ⟨acc.l0 + e * w.l0, acc.l1 + e * w.l1, acc.l2 + e * w.l2, acc.l3 + e * w.l3,
   acc.l4 + e * w.l4, acc.l5 + e * w.l5, acc.l6 + e * w.l6, acc.l7 + e * w.l7,
   acc.l8 + e * w.l8, acc.l9 + e * w.l9, acc.l10 + e * w.l10⟩

def P3Lanes11.le (a b : P3Lanes11) : Prop :=
  a.l0 ≤ b.l0 ∧ a.l1 ≤ b.l1 ∧ a.l2 ≤ b.l2 ∧ a.l3 ≤ b.l3 ∧ a.l4 ≤ b.l4 ∧ a.l5 ≤ b.l5 ∧
  a.l6 ≤ b.l6 ∧ a.l7 ≤ b.l7 ∧ a.l8 ≤ b.l8 ∧ a.l9 ≤ b.l9 ∧ a.l10 ≤ b.l10

def P3Lanes11.allLt135 (L : P3Lanes11) : Bool :=
  decide (L.l0 < L135) && decide (L.l1 < L135) && decide (L.l2 < L135) &&
  decide (L.l3 < L135) && decide (L.l4 < L135) && decide (L.l5 < L135) &&
  decide (L.l6 < L135) && decide (L.l7 < L135) && decide (L.l8 < L135) &&
  decide (L.l9 < L135) && decide (L.l10 < L135)

private theorem p3Lanes11_addScaled_pack (acc w : P3Lanes11) (e : Nat) :
    (acc.addScaled e w).pack = acc.pack + e * w.pack := by
  unfold P3Lanes11.addScaled P3Lanes11.pack
  have h : ∀ (B x y z u v : Nat), (x + e * y) + B * (z + e * u) = (x + B * z) + e * (y + B * u) := by
    intro B x y z u _
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm B e, Nat.mul_assoc, Nat.mul_add]
    omega
  simp only [h B136 _ _ _ _ 0]

private theorem p3Lanes11_le_trans {a b c : P3Lanes11} (h1 : a.le b) (h2 : b.le c) : a.le c :=
  ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h1.2.2.1 h2.2.2.1,
   Nat.le_trans h1.2.2.2.1 h2.2.2.2.1, Nat.le_trans h1.2.2.2.2.1 h2.2.2.2.2.1,
   Nat.le_trans h1.2.2.2.2.2.1 h2.2.2.2.2.2.1, Nat.le_trans h1.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1,
   Nat.le_trans h1.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.1, Nat.le_trans h1.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.1,
   Nat.le_trans h1.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.1, Nat.le_trans h1.2.2.2.2.2.2.2.2.2.2 h2.2.2.2.2.2.2.2.2.2.2⟩

private theorem p3Lanes11_addScaled_le {acc bnd w : P3Lanes11} {e eMax : Nat}
    (hle : acc.le bnd) (he : e ≤ eMax) :
    (acc.addScaled e w).le (bnd.addScaled eMax w) :=
  ⟨Nat.add_le_add hle.1 (Nat.mul_le_mul_right _ he),
   Nat.add_le_add hle.2.1 (Nat.mul_le_mul_right _ he),
   Nat.add_le_add hle.2.2.1 (Nat.mul_le_mul_right _ he),
   Nat.add_le_add hle.2.2.2.1 (Nat.mul_le_mul_right _ he),
   Nat.add_le_add hle.2.2.2.2.1 (Nat.mul_le_mul_right _ he),
   Nat.add_le_add hle.2.2.2.2.2.1 (Nat.mul_le_mul_right _ he),
   Nat.add_le_add hle.2.2.2.2.2.2.1 (Nat.mul_le_mul_right _ he),
   Nat.add_le_add hle.2.2.2.2.2.2.2.1 (Nat.mul_le_mul_right _ he),
   Nat.add_le_add hle.2.2.2.2.2.2.2.2.1 (Nat.mul_le_mul_right _ he),
   Nat.add_le_add hle.2.2.2.2.2.2.2.2.2.1 (Nat.mul_le_mul_right _ he),
   Nat.add_le_add hle.2.2.2.2.2.2.2.2.2.2 (Nat.mul_le_mul_right _ he)⟩

private theorem p3_l135_lt_b136 : L135 < 256 ^ 17 := by
  unfold L135
  rw [show (256 ^ 17 : Nat) = 256 * 256 ^ 16 from by rw [Nat.pow_succ, Nat.mul_comm]]
  exact Nat.mul_lt_mul_of_pos_right (by decide : 128 < 256) (Nat.pow_pos (by decide : 0 < 256))

private theorem p3_256_8_lt_l135 : 256 ^ 8 < L135 := by
  unfold L135
  have h1 : 256 ^ 8 < 256 ^ 16 := Nat.pow_lt_pow_right (by decide : 1 < 256) (by decide : 8 < 16)
  have h2 : 256 ^ 16 ≤ 128 * 256 ^ 16 := Nat.le_mul_of_pos_left _ (by decide : 0 < 128)
  exact Nat.lt_of_lt_of_le h1 h2

private theorem p3_186_lt_187 : 128 * 256 ^ 186 < 256 ^ 187 := by
  rw [show (256 ^ 187 : Nat) = 256 * 256 ^ 186 from by rw [Nat.pow_succ, Nat.mul_comm]]
  exact Nat.mul_lt_mul_of_pos_right (by decide : 128 < 256) (Nat.pow_pos (by decide : 0 < 256))

private theorem p3_b136_pow10_l135 :
    B136 * (B136 * (B136 * (B136 * (B136 * (B136 * (B136 * (B136 * (B136 * (B136 * L135))))))))) = 128 * 256 ^ 186 := by
  unfold B136 L135
  simp only [← Nat.mul_assoc, Nat.mul_left_comm _ 128, ← Nat.pow_add]

private theorem p3Lanes11_pack_lt187 {L : P3Lanes11} (h : L.allLt135 = true) :
    L.pack < 128 * 256 ^ 186 := by
  unfold P3Lanes11.allLt135 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  have hB : L135 < B136 := p3_l135_lt_b136
  have step : ∀ (a b k : Nat), a < B136 → b + 1 ≤ k → a + B136 * b + 1 ≤ B136 * k := by
    intro a b k ha hb
    have hm := Nat.mul_le_mul_left B136 hb
    rw [Nat.mul_add, Nat.mul_one] at hm; omega
  have s10 : L.l10 + 1 ≤ L135 := Nat.succ_le_of_lt h10
  have s9  := step L.l9  _ _ (Nat.lt_trans h9 hB) s10
  have s8  := step L.l8  _ _ (Nat.lt_trans h8 hB) s9
  have s7  := step L.l7  _ _ (Nat.lt_trans h7 hB) s8
  have s6  := step L.l6  _ _ (Nat.lt_trans h6 hB) s7
  have s5  := step L.l5  _ _ (Nat.lt_trans h5 hB) s6
  have s4  := step L.l4  _ _ (Nat.lt_trans h4 hB) s5
  have s3  := step L.l3  _ _ (Nat.lt_trans h3 hB) s4
  have s2  := step L.l2  _ _ (Nat.lt_trans h2 hB) s3
  have s1  := step L.l1  _ _ (Nat.lt_trans h1 hB) s2
  have s0  := step L.l0  _ _ (Nat.lt_trans h0 hB) s1
  rw [p3_b136_pow10_l135] at s0
  unfold P3Lanes11.pack; exact Nat.lt_of_succ_le s0

/-- Convert three 11-lane accumulators `(L0, L1, L2)` directly into the 11 canonical `P3EF3`
    round constants produced by `fn[14]` (`UNPACK_17x3`, lane 10 on top, lane 0 at bottom). -/
def p3Lanes11ToEF3List (L0 L1 L2 : P3Lanes11) : List P3EF3 :=
  [⟨Int.ofNat L0.l10 % P, Int.ofNat L1.l10 % P, Int.ofNat L2.l10 % P⟩,
   ⟨Int.ofNat L0.l9  % P, Int.ofNat L1.l9  % P, Int.ofNat L2.l9  % P⟩,
   ⟨Int.ofNat L0.l8  % P, Int.ofNat L1.l8  % P, Int.ofNat L2.l8  % P⟩,
   ⟨Int.ofNat L0.l7  % P, Int.ofNat L1.l7  % P, Int.ofNat L2.l7  % P⟩,
   ⟨Int.ofNat L0.l6  % P, Int.ofNat L1.l6  % P, Int.ofNat L2.l6  % P⟩,
   ⟨Int.ofNat L0.l5  % P, Int.ofNat L1.l5  % P, Int.ofNat L2.l5  % P⟩,
   ⟨Int.ofNat L0.l4  % P, Int.ofNat L1.l4  % P, Int.ofNat L2.l4  % P⟩,
   ⟨Int.ofNat L0.l3  % P, Int.ofNat L1.l3  % P, Int.ofNat L2.l3  % P⟩,
   ⟨Int.ofNat L0.l2  % P, Int.ofNat L1.l2  % P, Int.ofNat L2.l2  % P⟩,
   ⟨Int.ofNat L0.l1  % P, Int.ofNat L1.l1  % P, Int.ofNat L2.l1  % P⟩,
   ⟨Int.ofNat L0.l0  % P, Int.ofNat L1.l0  % P, Int.ofNat L2.l0  % P⟩]

theorem p3Lanes11ToEF3List_length (L0 L1 L2 : P3Lanes11) :
    (p3Lanes11ToEF3List L0 L1 L2).length = 11 := rfl

theorem p3Lanes11ToEF3List_canon (L0 L1 L2 : P3Lanes11) :
    ∀ e ∈ p3Lanes11ToEF3List L0 L1 L2, e.canonical := by
  have hmod : ∀ n : Nat, FpCanon (Int.ofNat n % P) := fun n =>
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  intro e he
  simp only [p3Lanes11ToEF3List, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨hmod _, hmod _, hmod _⟩

/-- Recursive helper connecting `encodeNatFixed (17 * k)` to `p3Unpack17x3Nonneg` & `p3Unpack17x3Push`. -/
private def packFixedLanes : List Nat → Nat
  | [] => 0
  | x :: xs => x + B136 * packFixedLanes xs

private theorem p3_ba_split_17 (m a b : Nat) (ha : a < B136) :
    let full := ByteArray.mk (encodeNatFixed (17 + m) (a + B136 * b)).toArray
    full.size = 17 + m ∧
    full.extract 0 17 = ByteArray.mk (encodeNatFixed 17 a).toArray ∧
    full.extract 17 full.size = ByteArray.mk (encodeNatFixed m b).toArray := by
  intro full
  have h := p3_ba_split_fixed 17 m a b ha
  have h1 : full.size = 17 + m := h.1
  exact ⟨h1, h.2.1, by rw [h1]; exact h.2.2⟩

private theorem p3_decode_fixed17 (a : Nat) (ha : a < L135) :
    decodeScriptNum (ByteArray.mk (encodeNatFixed 17 a).toArray) = Int.ofNat a := by
  unfold decodeScriptNum
  rw [List.toList_toArray]
  exact decodeScriptNumBytes_encodeNatFixed 16 a ha

private theorem p3_unpack_push_step (b0 b1 b2 : ByteArray) (k : Nat) (acc : List ByteArray) :
    p3Unpack17x3Push b0 b1 b2 (k + 1) acc =
      p3Unpack17x3Push (b0.extract 17 b0.size) (b1.extract 17 b1.size) (b2.extract 17 b2.size) k
        (pushP3EF3 ⟨decodeScriptNum (b0.extract 0 17) % P,
                    decodeScriptNum (b1.extract 0 17) % P,
                    decodeScriptNum (b2.extract 0 17) % P⟩ acc) := rfl

private theorem p3_unpack_nonneg_step (b0 b1 b2 : ByteArray) (k : Nat) :
    p3Unpack17x3Nonneg (k + 1) b0 b1 b2 =
      (0 ≤ decodeScriptNum (b0.extract 0 17) ∧
       0 ≤ decodeScriptNum (b1.extract 0 17) ∧
       0 ≤ decodeScriptNum (b2.extract 0 17) ∧
       p3Unpack17x3Nonneg k (b0.extract 17 b0.size) (b1.extract 17 b1.size) (b2.extract 17 b2.size)) := rfl

private theorem p3_unpack17x3_fixed_lanes :
    ∀ (k len : Nat) (xs0 xs1 xs2 : List Nat) (b0 b1 b2 : ByteArray) (acc : List ByteArray),
      len = 17 * k →
      xs0.length = k → xs1.length = k → xs2.length = k →
      (∀ x ∈ xs0, x < L135) → (∀ x ∈ xs1, x < L135) → (∀ x ∈ xs2, x < L135) →
      b0 = ByteArray.mk (encodeNatFixed len (packFixedLanes xs0)).toArray →
      b1 = ByteArray.mk (encodeNatFixed len (packFixedLanes xs1)).toArray →
      b2 = ByteArray.mk (encodeNatFixed len (packFixedLanes xs2)).toArray →
      p3Unpack17x3Nonneg k b0 b1 b2 ∧
      p3Unpack17x3Push b0 b1 b2 k acc =
        pushP3EF3List
          (((xs0.zip (xs1.zip xs2)).reverse).map (fun (a, b, c) =>
            ⟨Int.ofNat a % P, Int.ofNat b % P, Int.ofNat c % P⟩)) acc := by
  intro k
  induction k with
  | zero =>
    intro len xs0 xs1 xs2 b0 b1 b2 acc _ h0 h1 h2 _ _ _ _ _ _
    cases xs0; cases xs1; cases xs2
    · exact ⟨trivial, rfl⟩
    · simp at h2
    · simp at h1
    · simp at h0
  | succ k' ih =>
    intro len xs0 xs1 xs2 b0 b1 b2 acc hlen h0 h1 h2 hb0 hb1 hb2 heq0 heq1 heq2
    cases xs0 with
    | nil => simp at h0
    | cons a0 t0 =>
    cases xs1 with
    | nil => simp at h1
    | cons a1 t1 =>
    cases xs2 with
    | nil => simp at h2
    | cons a2 t2 =>
      have ha0 : a0 < L135 := hb0 a0 List.mem_cons_self
      have ha1 : a1 < L135 := hb1 a1 List.mem_cons_self
      have ha2 : a2 < L135 := hb2 a2 List.mem_cons_self
      have hsp0 := p3_ba_split_17 (17 * k') a0 (packFixedLanes t0) (Nat.lt_trans ha0 p3_l135_lt_b136)
      have hsp1 := p3_ba_split_17 (17 * k') a1 (packFixedLanes t1) (Nat.lt_trans ha1 p3_l135_lt_b136)
      have hsp2 := p3_ba_split_17 (17 * k') a2 (packFixedLanes t2) (Nat.lt_trans ha2 p3_l135_lt_b136)
      have hszEq : 17 + 17 * k' = len := by rw [hlen, Nat.mul_succ, Nat.add_comm]
      rw [hszEq] at hsp0 hsp1 hsp2
      dsimp only [packFixedLanes] at heq0 heq1 heq2
      rw [← heq0] at hsp0
      rw [← heq1] at hsp1
      rw [← heq2] at hsp2
      have hdec0 : decodeScriptNum (b0.extract 0 17) = Int.ofNat a0 := by rw [hsp0.2.1]; exact p3_decode_fixed17 a0 ha0
      have hdec1 : decodeScriptNum (b1.extract 0 17) = Int.ofNat a1 := by rw [hsp1.2.1]; exact p3_decode_fixed17 a1 ha1
      have hdec2 : decodeScriptNum (b2.extract 0 17) = Int.ofNat a2 := by rw [hsp2.2.1]; exact p3_decode_fixed17 a2 ha2
      have hrec := ih (17 * k') t0 t1 t2 (b0.extract 17 b0.size) (b1.extract 17 b1.size) (b2.extract 17 b2.size)
        (pushP3EF3 ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ acc)
        rfl (Nat.succ.inj h0) (Nat.succ.inj h1) (Nat.succ.inj h2)
        (fun x hx => hb0 x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb1 x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb2 x (List.mem_cons_of_mem _ hx))
        hsp0.2.2 hsp1.2.2 hsp2.2.2
      rw [p3_unpack_nonneg_step, p3_unpack_push_step, hdec0, hdec1, hdec2]
      refine ⟨⟨Int.ofNat_zero_le _, Int.ofNat_zero_le _, Int.ofNat_zero_le _, hrec.1⟩, ?_⟩
      rw [hrec.2]
      have hpushApp : ∀ (xs : List P3EF3) (e : P3EF3) (r : List ByteArray),
          pushP3EF3List xs (pushP3EF3 e r) = pushP3EF3List (xs ++ [e]) r := by
        intro xs e r
        induction xs with
        | nil => rfl
        | cons y ys ihy => simp only [List.cons_append, pushP3EF3List, ihy]
      rw [hpushApp]
      simp only [List.zip_cons_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]

/-- **11-Slot 187-Byte Unconditional Unpacking Theorem** for `fn[14]` (`UNPACK_17x3`):
    any three `P3Lanes11` values with all lanes `< 2^135` pad cleanly to 187 bytes, satisfy
    `p3Unpack17x3Nonneg 11`, and unpack via `p3Unpack17x3Push` to `p3Lanes11ToEF3List L0 L1 L2`. -/
theorem p3_split187_eleven_slots (L0 L1 L2 : P3Lanes11)
    (h0 : L0.allLt135 = true) (h1 : L1.allLt135 = true) (h2 : L2.allLt135 = true) :
    let b0 := ByteArray.mk (encodeNatFixed 187 L0.pack).toArray
    let b1 := ByteArray.mk (encodeNatFixed 187 L1.pack).toArray
    let b2 := ByteArray.mk (encodeNatFixed 187 L2.pack).toArray
    FitsNum (Int.ofNat L0.pack) ∧ FitsNum (Int.ofNat L1.pack) ∧ FitsNum (Int.ofNat L2.pack) ∧
    padScriptNum (encodeScriptNum (Int.ofNat L0.pack)) 187 = some b0 ∧ b0.size = 187 ∧
    padScriptNum (encodeScriptNum (Int.ofNat L1.pack)) 187 = some b1 ∧ b1.size = 187 ∧
    padScriptNum (encodeScriptNum (Int.ofNat L2.pack)) 187 = some b2 ∧ b2.size = 187 ∧
    p3Unpack17x3Nonneg 11 b0 b1 b2 ∧
    p3Unpack17x3Push b0 b1 b2 11 [] = pushP3EF3List (p3Lanes11ToEF3List L0 L1 L2) [] := by
  have hlt0 := p3Lanes11_pack_lt187 h0
  have hlt1 := p3Lanes11_pack_lt187 h1
  have hlt2 := p3Lanes11_pack_lt187 h2
  have hfit : ∀ n : Nat, n < 128 * 256 ^ 186 → FitsNum (Int.ofNat n) := fun n hn =>
    fitsNum_of_natAbs_lt (Int.ofNat n) 187 (by decide) (by
      simpa using Nat.lt_trans hn p3_186_lt_187)
  have hsz : ∀ n : Nat, (ByteArray.mk (encodeNatFixed 187 n).toArray).size = 187 := fun n => by
    change (encodeNatFixed 187 n).toArray.size = 187
    rw [List.size_toArray, encodeNatFixed_length]
  have hmem : ∀ (L : P3Lanes11), L.allLt135 = true →
      ∀ x ∈ [L.l0, L.l1, L.l2, L.l3, L.l4, L.l5, L.l6, L.l7, L.l8, L.l9, L.l10], x < L135 := by
    intro L hL x hx
    unfold P3Lanes11.allLt135 at hL
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hL
    rcases hL with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hpackEq : ∀ (L : P3Lanes11),
      packFixedLanes [L.l0, L.l1, L.l2, L.l3, L.l4, L.l5, L.l6, L.l7, L.l8, L.l9, L.l10] = L.pack := by
    intro L; simp [packFixedLanes, P3Lanes11.pack]
  have hunp := p3_unpack17x3_fixed_lanes 11 187
    [L0.l0, L0.l1, L0.l2, L0.l3, L0.l4, L0.l5, L0.l6, L0.l7, L0.l8, L0.l9, L0.l10]
    [L1.l0, L1.l1, L1.l2, L1.l3, L1.l4, L1.l5, L1.l6, L1.l7, L1.l8, L1.l9, L1.l10]
    [L2.l0, L2.l1, L2.l2, L2.l3, L2.l4, L2.l5, L2.l6, L2.l7, L2.l8, L2.l9, L2.l10]
    (ByteArray.mk (encodeNatFixed 187 L0.pack).toArray)
    (ByteArray.mk (encodeNatFixed 187 L1.pack).toArray)
    (ByteArray.mk (encodeNatFixed 187 L2.pack).toArray)
    [] rfl rfl rfl rfl (hmem L0 h0) (hmem L1 h1) (hmem L2 h2)
    (by rw [hpackEq L0]) (by rw [hpackEq L1]) (by rw [hpackEq L2])
  refine ⟨hfit _ hlt0, hfit _ hlt1, hfit _ hlt2,
          padScriptNum_ofNat_lt_fixed 186 _ hlt0, hsz _,
          padScriptNum_ofNat_lt_fixed 186 _ hlt1, hsz _,
          padScriptNum_ofNat_lt_fixed 186 _ hlt2, hsz _,
          hunp.1, ?_⟩
  simpa [p3Lanes11ToEF3List] using hunp.2

/-! ## 3. Concrete 16-Step Kronecker RC Evaluator & Lane-Bound Verification -/

/-- Read the `i`-th 8-byte little-endian `u64` from `bs` (0 if `i ≥ m`). -/
def p3KronU64At (bs : List UInt8) (m i : Nat) : Nat :=
  if i < m then decodeNatLE ((bs.drop (8 * i)).take 8) else 0

/-- Parse up to 8 little-endian `u64`s from a `List UInt8` into `P3Lanes11` (lanes `l1..l8`)
    with tag bit in `l0` (`tag=1`), `l9` (`tag=2`), or `l10` (`tag=3`). -/
def p3KronChunkLanes (bs : List UInt8) (m tag : Nat) : P3Lanes11 :=
  ⟨if tag == 1 then 1 else 0,
   p3KronU64At bs m 0, p3KronU64At bs m 1, p3KronU64At bs m 2, p3KronU64At bs m 3,
   p3KronU64At bs m 4, p3KronU64At bs m 5, p3KronU64At bs m 6, p3KronU64At bs m 7,
   if tag == 2 then 1 else 0,
   if tag == 3 then 1 else 0⟩

/-- Extract the 16 concrete `(m1, w1, m2, w2)` Kronecker RC pairs directly from `p3Fn0_p5.data.toList`. -/
def p3KronParseBlob : Nat → Nat → Nat → List UInt8 → Option (List (Nat × P3Lanes11 × Nat × P3Lanes11) × Nat)
  | 0, b1, b2, [] => if b1 == 0 && b2 == 0 then some ([], 0) else none
  | 0, _, _, _ => none
  | n + 1, b1, b2, l1b :: rest1 =>
    let l1 := l1b.toNat
    if l1 % 8 == 0 && l1 < 128 && l1 ≤ rest1.length then
      let m1 := l1 / 8
      let ch1 := rest1.take l1
      let bl1 := rest1.drop l1
      match bl1 with
      | l2b :: rest2 =>
        let l2 := l2b.toNat
        if l2 % 8 == 0 && l2 < 128 && l2 ≤ rest2.length then
          let m2 := l2 / 8
          let ch2 := rest2.take l2
          let bl2 := rest2.drop l2
          let w1 := p3KronChunkLanes ch1 m1 (b1 % 4)
          let w2 := p3KronChunkLanes ch2 m2 (b2 % 4)
          if m1 ≤ 8 && m2 ≤ 8 then
            match p3KronParseBlob n (b1 / 4) (b2 / 4) bl2 with
            | some (tl, rc) =>
              some ((m1, w1, m2, w2) :: tl, (244 + p3Fn11Cost m1 + p3Fn11Cost m2) + rc)
            | none => none
          else none
        else none
      | [] => none
    else none
  | _ + 1, _, _, [] => none

/-- Compute upper-bound 11-lane accumulator across all parsed Kronecker steps (with worst-case `P - 1`). -/
def p3KronWorstBounds : List (Nat × P3Lanes11 × Nat × P3Lanes11) → P3Lanes11 → P3Lanes11
  | [], bnd => bnd
  | (_, w1, _, w2) :: tl, bnd =>
    let bnd1 := bnd.addScaled 18446744069414584320 w1
    let bnd2 := bnd1.addScaled 18446744069414584320 w2
    p3KronWorstBounds tl bnd2

/-- Pure decidable checker for the entire 16-step Kronecker RC blob `p3Fn0_p5`:
    verifies exact 720 B consumption, exact cost `7552`, and `allLt135` on worst-case bounds! -/
def p3KronStaticCheck (n b1 b2 : Nat) (bs : List UInt8) : Option Nat :=
  match p3KronParseBlob n b1 b2 bs with
  | some (steps, cost) =>
    if (p3KronWorstBounds steps P3Lanes11.zero).allLt135 then some cost else none
  | none => none

/-- Exact constant CashVM step cost of `fn[0]`'s 16-step Kronecker RC fold (`fn[9]` × 16). -/
def p3Fn0KronCost : Nat := 7552

set_option maxRecDepth 8192 in
theorem p3Fn0Kron_staticCheck :
    p3KronStaticCheck 16 1431656107 714429781 p3Fn0_p5.data.toList = some p3Fn0KronCost := by
  decide

/-- Pure mathematical 16-step Kronecker RC lane fold (tracks 11 exact `Nat` lanes per `c0, c1, c2`). -/
def p3KronFoldLanes :
    Int → P3EF3 → List P3EF3 → List (Nat × P3Lanes11 × Nat × P3Lanes11) →
    P3Lanes11 → P3Lanes11 → P3Lanes11 → (P3Lanes11 × P3Lanes11 × P3Lanes11)
  | _, _, [], _, l0, l1, l2 => (l0, l1, l2)
  | _, _, _, [], l0, l1, l2 => (l0, l1, l2)
  | g, b, a :: as, (_, w1, _, w2) :: steps, l0, l1, l2 =>
    let e2 := P3EF3.scale (P3EF3.mul a b) g
    let e3 := P3EF3.add a e2
    let e4 := P3EF3.sub a e2
    let l0' := (l0.addScaled e4.c0.toNat w1).addScaled e3.c0.toNat w2
    let l1' := (l1.addScaled e4.c1.toNat w1).addScaled e3.c1.toNat w2
    let l2' := (l2.addScaled e4.c2.toNat w1).addScaled e3.c2.toNat w2
    p3KronFoldLanes (fpMul g p3Fn9StepG) b as steps l0' l1' l2'

/-- Final 11-lane accumulators `(L0, L1, L2)` computed by `fn[0]`'s 16-step Kronecker loop from `zeta`. -/
def p3Fn0KronLanes (zeta : P3EF3) : P3Lanes11 × P3Lanes11 × P3Lanes11 :=
  match p3KronParseBlob 16 1431656107 714429781 p3Fn0_p5.data.toList with
  | some (steps, _) =>
    p3KronFoldLanes p3Fn0KronG0 (P3EF3.pow2k zeta 5) (p3Fn0Basis16 zeta) steps
      P3Lanes11.zero P3Lanes11.zero P3Lanes11.zero
  | none => (P3Lanes11.zero, P3Lanes11.zero, P3Lanes11.zero)

/-- Pure mathematical 11 canonical `P3EF3` round constants evaluated at `zeta` (`fn[9]` × 16 + `fn[14]`). -/
def p3Fn0Rc11 (zeta : P3EF3) : List P3EF3 :=
  let (l0, l1, l2) := p3Fn0KronLanes zeta
  p3Lanes11ToEF3List l0 l1 l2

theorem p3Fn0Rc11_length (zeta : P3EF3) : (p3Fn0Rc11 zeta).length = 11 := by
  unfold p3Fn0Rc11; exact p3Lanes11ToEF3List_length _ _ _

theorem p3Fn0Rc11_canon (zeta : P3EF3) : ∀ e ∈ p3Fn0Rc11 zeta, e.canonical := by
  unfold p3Fn0Rc11; exact p3Lanes11ToEF3List_canon _ _ _

/-! ## 4. Soundness Bridge from `p3KronParseBlob` to `P3Fn9LoopRun` -/

private theorem kron_ba_cons {bs : ByteArray} {b : UInt8} {tl : List UInt8}
    (hl : bs.data.toList = b :: tl) :
    1 ≤ bs.size ∧
    bs.extract 0 1 = ByteArray.mk #[b] ∧
    (bs.extract 1 bs.size).data.toList = tl := by
  have hsz : bs.size = tl.length + 1 := by
    change bs.data.toList.length = tl.length + 1; rw [hl]; rfl
  refine ⟨by omega, ?_, ?_⟩
  · apply ba_ext; rw [ba_data_extract bs 0 1 (by decide)]
    apply Array.toList_inj.mp; simp [Array.toList_extract, List.extract_eq_drop_take, hl]
  · rw [ba_data_extract bs 1 bs.size (by omega)]
    simp [Array.toList_extract, List.extract_eq_drop_take, hl, hsz]

private theorem kron_ba_split {bs : ByteArray} {l : List UInt8} (hl : bs.data.toList = l)
    (k : Nat) (hk : k ≤ l.length) :
    k ≤ bs.size ∧
    (bs.extract 0 k).data.toList = l.take k ∧
    (bs.extract k bs.size).data.toList = l.drop k := by
  have hsz : bs.size = l.length := by change bs.data.toList.length = l.length; rw [hl]
  refine ⟨by omega, ?_, ?_⟩
  · rw [ba_data_extract bs 0 k (Nat.zero_le _)]
    simp [Array.toList_extract, List.extract_eq_drop_take, hl]
  · rw [ba_data_extract bs k bs.size (by omega)]
    simp only [Array.toList_extract, List.extract_eq_drop_take, hl, hsz]
    exact List.take_of_length_le (by simp)

private theorem kron_decode_u8_lt128 (b : UInt8) (hb : b.toNat < 128) :
    decodeScriptNum (ByteArray.mk #[b]) = Int.ofNat b.toNat := by
  have h : ∀ n : Nat, n < 128 → decodeScriptNum (ByteArray.mk #[UInt8.ofNat n]) = Int.ofNat n := by decide
  simpa [UInt8.ofNat_toNat] using h b.toNat hb

private theorem kron_decodeNatLE_lt (l : List UInt8) : decodeNatLE l < 256 ^ l.length := by
  induction l with
  | nil => decide
  | cons b tl ih =>
    simp only [decodeNatLE, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toNat_lt
    omega

private theorem kron_encodeNatFixed_decodeNatLE (w : List UInt8) :
    encodeNatFixed w.length (decodeNatLE w) = w := by
  induction w with
  | nil => rfl
  | cons b tl ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [List.length_cons, encodeNatFixed, decodeNatLE]
    have hmod : (b.toNat + 256 * decodeNatLE tl) % 256 = b.toNat := by omega
    have hdiv : (b.toNat + 256 * decodeNatLE tl) / 256 = decodeNatLE tl := by omega
    rw [hmod, hdiv, UInt8.ofNat_toNat, ih]

private theorem kron_encodeNatFixed_8_zero9 (w : List UInt8) (hw : w.length = 8) :
    w ++ List.replicate 9 0 = encodeNatFixed 17 (decodeNatLE w) := by
  have hlt : decodeNatLE w < 256 ^ 8 := by rw [← hw]; exact kron_decodeNatLE_lt w
  have h8 : encodeNatFixed 8 (decodeNatLE w) = w := by
    rw [← hw]; exact kron_encodeNatFixed_decodeNatLE w
  have h17 := encodeNatFixed_add 8 9 (decodeNatLE w) 0 hlt
  have hzero9 : encodeNatFixed 9 0 = List.replicate 9 0 := by decide
  rw [Nat.mul_zero, Nat.add_zero, h8, hzero9] at h17
  exact h17.symm

private theorem kron_pad8_eq_fixed (ch : ByteArray) (m : Nat) (hm : m ≤ 8) (hsz : ch.size = 8 * m) :
    ∀ (acc : ByteArray) (accVal : Nat) (accW : Nat),
      acc.data.toList = encodeNatFixed (17 * accW) accVal →
      accVal < 256 ^ (17 * accW) →
      (p3KronPad8 ch acc m).data.toList =
        encodeNatFixed (17 * (accW + m))
          (accVal + 256 ^ (17 * accW) *
            packFixedLanes ((List.range m).map (fun i => decodeNatLE ((ch.data.toList.drop (8 * i)).take 8)))) := by
  induction m generalizing ch with
  | zero =>
    intro acc accVal accW hacc _
    simp [p3KronPad8, packFixedLanes, hacc]
  | succ m' ih =>
    intro acc accVal accW hacc haccLt
    have h8le : 8 ≤ ch.data.toList.length := by change 8 ≤ ch.size; omega
    obtain ⟨_, htake, hdrop⟩ := kron_ba_split (l := ch.data.toList) rfl 8 h8le
    have htakeLen : (ch.extract 0 8).data.toList.length = 8 := by rw [htake, List.length_take]; omega
    have hch17 : (ch.extract 0 8 ++ p3Zero9).data.toList =
        encodeNatFixed 17 (decodeNatLE (ch.data.toList.take 8)) := by
      rw [ba_data_append, Array.toList_append, htake]
      have hz9 : p3Zero9.data.toList = List.replicate 9 0 := by decide
      rw [hz9]
      exact kron_encodeNatFixed_8_zero9 (ch.data.toList.take 8) (by rw [List.length_take]; omega)
    have hnextList : (acc ++ (ch.extract 0 8 ++ p3Zero9)).data.toList =
        encodeNatFixed (17 * (accW + 1))
          (accVal + 256 ^ (17 * accW) * decodeNatLE (ch.data.toList.take 8)) := by
      rw [ba_data_append, Array.toList_append, hacc, hch17]
      have hadd := encodeNatFixed_add (17 * accW) 17 accVal (decodeNatLE (ch.data.toList.take 8)) haccLt
      rw [show 17 * accW + 17 = 17 * (accW + 1) from by omega] at hadd
      exact hadd.symm
    have hw0Lt : decodeNatLE (ch.data.toList.take 8) < 256 ^ 8 := by
      have hlt := kron_decodeNatLE_lt (ch.data.toList.take 8)
      rwa [List.length_take, Nat.min_eq_left h8le] at hlt
    have hnextLt : accVal + 256 ^ (17 * accW) * decodeNatLE (ch.data.toList.take 8) < 256 ^ (17 * (accW + 1)) := by
      have hpow : 256 ^ (17 * (accW + 1)) = 256 ^ (17 * accW) * 256 ^ 17 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      have h8lt17 : 256 ^ 8 < 256 ^ 17 := Nat.pow_lt_pow_right (by decide : 1 < 256) (by decide : 8 < 17)
      have hle1 : decodeNatLE (ch.data.toList.take 8) + 1 ≤ 256 ^ 17 :=
        Nat.succ_le_of_lt (Nat.lt_trans hw0Lt h8lt17)
      have hm := Nat.mul_le_mul_left (256 ^ (17 * accW)) hle1
      rw [Nat.mul_add, Nat.mul_one] at hm
      rw [hpow]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right haccLt _) (by rw [Nat.add_comm]; exact hm)
    have hremSz : (ch.extract 8 ch.size).size = 8 * m' := by
      rw [ba_size_extract ch 8 ch.size (by omega)]; omega
    unfold p3KronPad8
    have hrec := ih (ch.extract 8 ch.size) (by omega) hremSz
      (acc ++ (ch.extract 0 8 ++ p3Zero9))
      (accVal + 256 ^ (17 * accW) * decodeNatLE (ch.data.toList.take 8))
      (accW + 1) hnextList hnextLt
    rw [show accW + 1 + m' = accW + (m' + 1) from by omega] at hrec
    rw [hrec]
    apply congrArg (encodeNatFixed (17 * (accW + (m' + 1))))
    have hrange : (List.range (m' + 1)).map (fun i => decodeNatLE ((ch.data.toList.drop (8 * i)).take 8)) =
        decodeNatLE (ch.data.toList.take 8) ::
        (List.range m').map (fun i => decodeNatLE (((ch.extract 8 ch.size).data.toList.drop (8 * i)).take 8)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.mul_zero, List.drop_zero]
      apply congrArg (decodeNatLE (ch.data.toList.take 8) :: ·)
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, hdrop, List.drop_drop, show 8 * (i + 1) = 8 + 8 * i from by omega]
    rw [hrange, packFixedLanes, Nat.mul_add (256 ^ (17 * accW)), ← Nat.mul_assoc]
    have hpow2 : 256 ^ (17 * accW) * B136 = 256 ^ (17 * (accW + 1)) := by
      unfold B136; rw [← Nat.pow_add, show 17 * accW + 17 = 17 * (accW + 1) from by omega]
    rw [hpow2, Nat.add_assoc]

set_option exponentiation.threshold 2048 in
private theorem kron_tagVal_eq_lanes_pack (ch : ByteArray) (m tag : Nat)
    (hm : m ≤ 8) (hsz : ch.size = 8 * m) (htag : tag < 4) :
    p3KronTagVal (p3KronBaseVal ch m) (Int.ofNat tag) =
      Int.ofNat (p3KronChunkLanes ch.data.toList m tag).pack := by
  -- First compute `p3KronBaseVal ch m = Int.ofNat (B136 * packFixedLanes ...)`
  have hbase : p3KronBaseVal ch m = Int.ofNat (
      B136 * (
        (if 0 < m then decodeNatLE ((ch.data.toList.drop 0).take 8) else 0) + B136 * (
        (if 1 < m then decodeNatLE ((ch.data.toList.drop 8).take 8) else 0) + B136 * (
        (if 2 < m then decodeNatLE ((ch.data.toList.drop 16).take 8) else 0) + B136 * (
        (if 3 < m then decodeNatLE ((ch.data.toList.drop 24).take 8) else 0) + B136 * (
        (if 4 < m then decodeNatLE ((ch.data.toList.drop 32).take 8) else 0) + B136 * (
        (if 5 < m then decodeNatLE ((ch.data.toList.drop 40).take 8) else 0) + B136 * (
        (if 6 < m then decodeNatLE ((ch.data.toList.drop 48).take 8) else 0) + B136 * (
        (if 7 < m then decodeNatLE ((ch.data.toList.drop 56).take 8) else 0)))))))))) := by
    cases m with
    | zero => simp [p3KronBaseVal]
    | succ m' =>
      have hpad := kron_pad8_eq_fixed ch (m' + 1) hm hsz p3Zero17 0 1
        (by decide) (Nat.pow_pos (by decide : 0 < 256))
      simp only [Nat.mul_one, Nat.zero_add] at hpad
      let lst := (List.range (m' + 1)).map (fun i => decodeNatLE ((ch.data.toList.drop (8 * i)).take 8))
      have hltLimb : ∀ x ∈ lst, x < L135 := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
        have hlen : ((ch.data.toList.drop (8 * i)).take 8).length ≤ 8 := List.length_take_le _ _
        have hlt := kron_decodeNatLE_lt ((ch.data.toList.drop (8 * i)).take 8)
        have hpow : 256 ^ ((ch.data.toList.drop (8 * i)).take 8).length ≤ 256 ^ 8 :=
          Nat.pow_le_pow_right (by decide) hlen
        exact Nat.lt_trans (Nat.lt_of_lt_of_le hlt hpow) p3_256_8_lt_l135
      have hpackLtTop : ∀ (l : List Nat), l ≠ [] → (∀ x ∈ l, x < L135) →
          packFixedLanes l < 128 * 256 ^ (17 * l.length - 1) := by
        intro l
        induction l with
        | nil => intro hne; exact False.elim (hne rfl)
        | cons x xs ihx =>
          intro _ hxl
          cases xs with
          | nil =>
            have hx := hxl x (by simp)
            simpa [packFixedLanes, L135] using hx
          | cons y ys =>
            have hx : x < B136 := Nat.lt_trans (hxl x (by simp)) p3_l135_lt_b136
            have hys := ihx (by simp) (fun z hz => hxl z (List.mem_cons_of_mem _ hz))
            have h1 := Nat.mul_le_mul_left B136 (Nat.succ_le_of_lt hys)
            rw [Nat.mul_succ] at h1
            have hpow : B136 * (128 * 256 ^ (17 * (y :: ys).length - 1)) = 128 * 256 ^ (17 * (x :: y :: ys).length - 1) := by
              unfold B136
              rw [Nat.mul_left_comm, ← Nat.pow_add]
              apply congrArg (128 * ·); apply congrArg (256 ^ ·)
              simp only [List.length_cons]; omega
            simp only [packFixedLanes]
            rw [← hpow]
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hx _) (by rw [Nat.add_comm]; exact h1)
      have hvalLt : 256 ^ 17 * packFixedLanes lst < 128 * 256 ^ (17 * (1 + (m' + 1)) - 1) := by
        have hlenLst : lst.length = m' + 1 := by simp [lst]
        have htop := hpackLtTop lst (by simp [lst]) hltLimb
        rw [hlenLst] at htop
        have hpow : 256 ^ 17 * (128 * 256 ^ (17 * (m' + 1) - 1)) = 128 * 256 ^ (17 * (1 + (m' + 1)) - 1) := by
          rw [Nat.mul_left_comm, ← Nat.pow_add]
          apply congrArg (128 * ·); apply congrArg (256 ^ ·); omega
        rw [← hpow]
        exact Nat.mul_lt_mul_of_pos_left htop (Nat.pow_pos (by decide : 0 < 256))
      have hdec : decodeScriptNum (p3KronPad8 ch p3Zero17 (m' + 1)) = Int.ofNat (256 ^ 17 * packFixedLanes lst) := by
        unfold decodeScriptNum
        rw [hpad, show 17 * (1 + (m' + 1)) = (17 * (1 + (m' + 1)) - 1) + 1 from by omega]
        exact decodeScriptNumBytes_encodeNatFixed _ _ hvalLt
      have hbaseEq : p3KronBaseVal ch (m' + 1) = Int.ofNat (B136 * packFixedLanes lst) := by
        have hne0 : ((m' + 1) == 0) = false := beq_false_of_ne (Nat.succ_ne_zero m')
        simp only [p3KronBaseVal, hne0, Bool.false_eq_true, ↓reduceIte]
        exact hdec
      rw [hbaseEq]
      apply congrArg Int.ofNat
      apply congrArg (B136 * ·)
      have hcases : m' = 0 ∨ m' = 1 ∨ m' = 2 ∨ m' = 3 ∨ m' = 4 ∨ m' = 5 ∨ m' = 6 ∨ m' = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [lst, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
                   List.nil_append, List.cons_append, packFixedLanes, Nat.mul_zero, Nat.add_zero,
                   Nat.lt_irrefl, ↓reduceIte, show (0 : Nat) < 1 from by decide,
                   show (0 : Nat) < 2 from by decide, show (1 : Nat) < 2 from by decide,
                   show (0 : Nat) < 3 from by decide, show (1 : Nat) < 3 from by decide, show (2 : Nat) < 3 from by decide,
                   show (0 : Nat) < 4 from by decide, show (1 : Nat) < 4 from by decide, show (2 : Nat) < 4 from by decide, show (3 : Nat) < 4 from by decide,
                   show (0 : Nat) < 5 from by decide, show (1 : Nat) < 5 from by decide, show (2 : Nat) < 5 from by decide, show (3 : Nat) < 5 from by decide, show (4 : Nat) < 5 from by decide,
                   show (0 : Nat) < 6 from by decide, show (1 : Nat) < 6 from by decide, show (2 : Nat) < 6 from by decide, show (3 : Nat) < 6 from by decide, show (4 : Nat) < 6 from by decide, show (5 : Nat) < 6 from by decide,
                   show (0 : Nat) < 7 from by decide, show (1 : Nat) < 7 from by decide, show (2 : Nat) < 7 from by decide, show (3 : Nat) < 7 from by decide, show (4 : Nat) < 7 from by decide, show (5 : Nat) < 7 from by decide, show (6 : Nat) < 7 from by decide,
                   show (0 : Nat) < 8 from by decide, show (1 : Nat) < 8 from by decide, show (2 : Nat) < 8 from by decide, show (3 : Nat) < 8 from by decide, show (4 : Nat) < 8 from by decide, show (5 : Nat) < 8 from by decide, show (6 : Nat) < 8 from by decide, show (7 : Nat) < 8 from by decide,
                   show ¬ (1 : Nat) < 1 from by decide, show ¬ (2 : Nat) < 1 from by decide, show ¬ (3 : Nat) < 1 from by decide, show ¬ (4 : Nat) < 1 from by decide, show ¬ (5 : Nat) < 1 from by decide, show ¬ (6 : Nat) < 1 from by decide, show ¬ (7 : Nat) < 1 from by decide,
                   show ¬ (2 : Nat) < 2 from by decide, show ¬ (3 : Nat) < 2 from by decide, show ¬ (4 : Nat) < 2 from by decide, show ¬ (5 : Nat) < 2 from by decide, show ¬ (6 : Nat) < 2 from by decide, show ¬ (7 : Nat) < 2 from by decide,
                   show ¬ (3 : Nat) < 3 from by decide, show ¬ (4 : Nat) < 3 from by decide, show ¬ (5 : Nat) < 3 from by decide, show ¬ (6 : Nat) < 3 from by decide, show ¬ (7 : Nat) < 3 from by decide,
                   show ¬ (4 : Nat) < 4 from by decide, show ¬ (5 : Nat) < 4 from by decide, show ¬ (6 : Nat) < 4 from by decide, show ¬ (7 : Nat) < 4 from by decide,
                   show ¬ (5 : Nat) < 5 from by decide, show ¬ (6 : Nat) < 5 from by decide, show ¬ (7 : Nat) < 5 from by decide,
                   show ¬ (6 : Nat) < 6 from by decide, show ¬ (7 : Nat) < 6 from by decide,
                   show ¬ (7 : Nat) < 7 from by decide]
  -- Now unfold `p3KronTagVal` and `p3KronChunkLanes` for `tag ∈ {0, 1, 2, 3}`
  rw [hbase]
  unfold p3KronTagVal p3KronChunkLanes p3KronU64At P3Lanes11.pack
  have htcases : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 := by omega
  have hdist : ∀ (B x y : Nat), B * (x + y) = B * x + B * y := fun B x y => Nat.mul_add B x y
  have hB136_2 : B136 = 2 ^ 136 := by
    unfold B136; rw [show (256 : Nat) = 2 ^ 8 from by decide, ← Nat.pow_mul]
  have haddNat : ∀ a b : Nat, Int.ofNat a + Int.ofNat b = Int.ofNat (a + b) := fun _ _ => rfl
  rcases htcases with rfl | rfl | rfl | rfl
  · simp only [show (Int.ofNat 0 == 0) = true from rfl,
               show (0 == 1) = false from rfl, show (0 == 2) = false from rfl, show (0 == 3) = false from rfl,
               Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
  · simp only [show (Int.ofNat 1 == 0) = false from rfl, show (Int.ofNat 1 == 1) = true from rfl,
               show (1 == 1) = true from rfl, show (1 == 2) = false from rfl, show (1 == 3) = false from rfl,
               Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
    rw [show (1 : Int) = Int.ofNat 1 from rfl, haddNat]
    apply congrArg Int.ofNat; exact Nat.add_comm _ _
  · simp only [show (Int.ofNat 2 == 0) = false from rfl, show (Int.ofNat 2 == 1) = false from rfl,
               show (2 == 1) = false from rfl, show (2 == 2) = true from rfl, show (2 == 3) = false from rfl,
               Bool.false_eq_true, ↓reduceIte]
    have hpow9 : 1 * Int.ofNat (2 ^ ((Int.ofNat 2 + 7) * 136).toNat) =
        Int.ofNat (B136 * (B136 * (B136 * (B136 * (B136 * (B136 * (B136 * (B136 * (B136 * 1))))))))) := by
      rw [show ((Int.ofNat 2 + 7) * 136).toNat = 1224 from by decide, Int.one_mul, hB136_2]
    rw [hpow9, haddNat]
    apply congrArg Int.ofNat
    simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero, hdist, Nat.add_assoc]
  · simp only [show (Int.ofNat 3 == 0) = false from rfl, show (Int.ofNat 3 == 1) = false from rfl,
               show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, show (3 == 3) = true from rfl,
               Bool.false_eq_true, ↓reduceIte]
    have hpow10 : 1 * Int.ofNat (2 ^ ((Int.ofNat 3 + 7) * 136).toNat) =
        Int.ofNat (B136 * (B136 * (B136 * (B136 * (B136 * (B136 * (B136 * (B136 * (B136 * (B136 * 1)))))))))) := by
      rw [show ((Int.ofNat 3 + 7) * 136).toNat = 1360 from by decide, Int.one_mul, hB136_2]
    rw [hpow10, haddNat]
    apply congrArg Int.ofNat
    simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero, hdist, Nat.add_assoc]

private theorem kron_loop_sound :
    ∀ (n b1 b2 : Nat) (g : Int) (blob : ByteArray) (b : P3EF3) (as : List P3EF3)
      (steps : List (Nat × P3Lanes11 × Nat × P3Lanes11)) (cost : Nat)
      (l0 l1 l2 bnd : P3Lanes11),
      FpCanon g → b.canonical → as.length = n → (∀ a ∈ as, a.canonical) →
      b1 < 256 ^ 8 → b2 < 256 ^ 8 →
      l0.le bnd → l1.le bnd → l2.le bnd →
      p3KronParseBlob n b1 b2 blob.data.toList = some (steps, cost) →
      (p3KronWorstBounds steps bnd).allLt135 = true →
      let (l0e, l1e, l2e) := p3KronFoldLanes g b as steps l0 l1 l2
      l0e.allLt135 = true ∧ l1e.allLt135 = true ∧ l2e.allLt135 = true ∧
      ∃ ge : Int,
        P3Fn9LoopRun n (Int.ofNat b1) (Int.ofNat b2) g
          ⟨Int.ofNat l0.pack, Int.ofNat l1.pack, Int.ofNat l2.pack⟩ blob b as
          0 0 ge ⟨Int.ofNat l0e.pack, Int.ofNat l1e.pack, Int.ofNat l2e.pack⟩ ByteArray.empty cost := by
  intro n
  induction n with
  | zero =>
    intro b1 b2 g blob b as steps cost l0 l1 l2 bnd _ _ hlen _ _ _ hl0 hl1 hl2 hparse hlt
    cases as with
    | cons _ _ => simp at hlen
    | nil =>
      cases hbl : blob.data.toList with
      | cons _ _ => rw [hbl] at hparse; simp [p3KronParseBlob] at hparse
      | nil =>
        rw [hbl] at hparse
        unfold p3KronParseBlob at hparse
        split at hparse
        · rename_i hbb
          simp only [Bool.and_eq_true, beq_iff_eq] at hbb
          rcases hbb with ⟨rfl, rfl⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hparse
          rcases hparse with ⟨rfl, rfl⟩
          have hbe : blob = ByteArray.empty := by
            apply ba_ext; apply Array.toList_inj.mp; exact hbl
          rw [hbe]
          have hltL : ∀ L : P3Lanes11, L.le bnd → bnd.allLt135 = true → L.allLt135 = true := by
            intro L hle hbd
            unfold P3Lanes11.allLt135 at hbd ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd ⊢
            rcases hbd with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩
            rcases hle with ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩
            exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩,
                            by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
          exact ⟨hltL l0 hl0 hlt, hltL l1 hl1 hlt, hltL l2 hl2 hlt, g, P3Fn9LoopRun.nil⟩
        · cases hparse
  | succ n' ih =>
    intro b1 b2 g blob b as steps cost l0 l1 l2 bnd hg hb hlen has hb1Lt hb2Lt hl0 hl1 hl2 hparse hlt
    match as with
    | [] => simp at hlen
    | a :: as' =>
      cases hbl : blob.data.toList with
      | nil => rw [hbl] at hparse; simp [p3KronParseBlob] at hparse
      | cons l1b rest1 =>
        rw [hbl] at hparse
        unfold p3KronParseBlob at hparse
        dsimp only at hparse
        split at hparse
        · rename_i hc1
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc1
          rcases hc1 with ⟨⟨hl1Mod, hl1Lt128⟩, hl1Le⟩
          let m1 := l1b.toNat / 8
          let ch1L := rest1.take l1b.toNat
          cases hbl1L : rest1.drop l1b.toNat with
          | nil => rw [hbl1L] at hparse; cases hparse
          | cons l2b rest2 =>
            rw [hbl1L] at hparse
            dsimp only at hparse
            split at hparse
            · rename_i hc2
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2
              rcases hc2 with ⟨⟨hl2Mod, hl2Lt128⟩, hl2Le⟩
              let m2 := l2b.toNat / 8
              let ch2L := rest2.take l2b.toNat
              let bl2L := rest2.drop l2b.toNat
              let w1 := p3KronChunkLanes ch1L m1 (b1 % 4)
              let w2 := p3KronChunkLanes ch2L m2 (b2 % 4)
              split at hparse
              · rename_i hm12
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hm12
                rcases hm12 with ⟨hm1Le8, hm2Le8⟩
                cases hrecP : p3KronParseBlob n' (b1 / 4) (b2 / 4) bl2L with
                | none => rw [hrecP] at hparse; cases hparse
                | some rp =>
                  rcases rp with ⟨tlSteps, restCost⟩
                  rw [hrecP] at hparse
                  simp only [Option.some.injEq, Prod.mk.injEq] at hparse
                  rcases hparse with ⟨rfl, rfl⟩
                  -- Geometric splits on `blob`
                  obtain ⟨h1Sz, hB1Ext, hAf1L⟩ := kron_ba_cons hbl
                  obtain ⟨hCh1Le, hCh1L, hBl1L⟩ := kron_ba_split hAf1L l1b.toNat hl1Le
                  have hBl1Cons : ((blob.extract 1 blob.size).extract (8 * m1) (blob.extract 1 blob.size).size).data.toList = l2b :: rest2 := by
                    rw [show 8 * m1 = l1b.toNat from by omega]; rw [hBl1L]; exact hbl1L
                  obtain ⟨h2Sz, hB2Ext, hAf2L⟩ := kron_ba_cons hBl1Cons
                  obtain ⟨hCh2Le, hCh2L, hBl2L⟩ := kron_ba_split hAf2L l2b.toNat hl2Le
                  have hAf1Sz : (blob.extract 1 blob.size).size = rest1.length := by
                    change (blob.extract 1 blob.size).data.toList.length = rest1.length; rw [hAf1L]
                  have hBlobSz : blob.size = rest1.length + 1 := by
                    change blob.data.toList.length = rest1.length + 1; rw [hbl]; rfl
                  have hBl1Sz : ((blob.extract 1 blob.size).extract (8 * m1) (blob.extract 1 blob.size).size).size = rest2.length + 1 := by
                    change ((blob.extract 1 blob.size).extract (8 * m1) (blob.extract 1 blob.size).size).data.toList.length = rest2.length + 1
                    rw [hBl1Cons]; rfl
                  have hCh1Sz : ((blob.extract 1 blob.size).extract 0 (8 * m1)).size = 8 * m1 := by
                    change ((blob.extract 1 blob.size).extract 0 (8 * m1)).data.toList.length = 8 * m1
                    rw [show 8 * m1 = l1b.toNat from by omega, hCh1L, List.length_take]; omega
                  have hCh2Sz : ((((blob.extract 1 blob.size).extract (8 * m1) (blob.extract 1 blob.size).size).extract 1
                      ((blob.extract 1 blob.size).extract (8 * m1) (blob.extract 1 blob.size).size).size).extract 0 (8 * m2)).size = 8 * m2 := by
                    change ((((blob.extract 1 blob.size).extract (8 * m1) (blob.extract 1 blob.size).size).extract 1
                      ((blob.extract 1 blob.size).extract (8 * m1) (blob.extract 1 blob.size).size).size).extract 0 (8 * m2)).data.toList.length = 8 * m2
                    rw [show 8 * m2 = l2b.toNat from by omega, hCh2L, List.length_take]; omega
                  -- Match `v1'` and `v2'` to `w1.pack` and `w2.pack`
                  have hv1'Eq : p3KronTagVal (p3KronBaseVal ((blob.extract 1 blob.size).extract 0 (8 * m1)) m1) (Int.tmod (Int.ofNat b1) 4) =
                      Int.ofNat w1.pack := by
                    rw [show Int.tmod (Int.ofNat b1) 4 = Int.ofNat (b1 % 4) from rfl]
                    have h := kron_tagVal_eq_lanes_pack ((blob.extract 1 blob.size).extract 0 (8 * m1)) m1 (b1 % 4) hm1Le8 hCh1Sz (by omega)
                    rw [show 8 * m1 = l1b.toNat from by omega] at h ⊢
                    rw [h, hCh1L]
                  have hv2'Eq : p3KronTagVal (p3KronBaseVal
                      ((((blob.extract 1 blob.size).extract (8 * m1) (blob.extract 1 blob.size).size).extract 1
                        ((blob.extract 1 blob.size).extract (8 * m1) (blob.extract 1 blob.size).size).size).extract 0 (8 * m2)) m2)
                      (Int.tmod (Int.ofNat b2) 4) = Int.ofNat w2.pack := by
                    rw [show Int.tmod (Int.ofNat b2) 4 = Int.ofNat (b2 % 4) from rfl]
                    have h := kron_tagVal_eq_lanes_pack _ m2 (b2 % 4) hm2Le8 hCh2Sz (by omega)
                    rw [show 8 * m2 = l2b.toNat from by omega] at h ⊢
                    rw [h, hCh2L]
                  -- Canonical `e3`, `e4` and lane-bound monotonicity
                  have ha : a.canonical := has a (by simp)
                  let e2 := P3EF3.scale (P3EF3.mul a b) g
                  let e3 := P3EF3.add a e2
                  let e4 := P3EF3.sub a e2
                  have he3 : e3.canonical := p3ef3_add_canon a e2
                  have he4 : e4.canonical := p3ef3_sub_canon a e2
                  have htoNat : ∀ x : Int, FpCanon x → Int.ofNat x.toNat = x ∧ x.toNat ≤ 18446744069414584320 := by
                    intro x hx; unfold FpCanon P pGoldilocks at hx; exact ⟨Int.toNat_of_nonneg hx.1, by omega⟩
                  have he4_0 := htoNat e4.c0 he4.1
                  have he4_1 := htoNat e4.c1 he4.2.1
                  have he4_2 := htoNat e4.c2 he4.2.2
                  have he3_0 := htoNat e3.c0 he3.1
                  have he3_1 := htoNat e3.c1 he3.2.1
                  have he3_2 := htoNat e3.c2 he3.2.2
                  let bnd1 := bnd.addScaled 18446744069414584320 w1
                  let bnd2 := bnd1.addScaled 18446744069414584320 w2
                  let l0' := (l0.addScaled e4.c0.toNat w1).addScaled e3.c0.toNat w2
                  let l1' := (l1.addScaled e4.c1.toNat w1).addScaled e3.c1.toNat w2
                  let l2' := (l2.addScaled e4.c2.toNat w1).addScaled e3.c2.toNat w2
                  have hl0' : l0'.le bnd2 := p3Lanes11_addScaled_le (p3Lanes11_addScaled_le hl0 he4_0.2) he3_0.2
                  have hl1' : l1'.le bnd2 := p3Lanes11_addScaled_le (p3Lanes11_addScaled_le hl1 he4_1.2) he3_1.2
                  have hl2' : l2'.le bnd2 := p3Lanes11_addScaled_le (p3Lanes11_addScaled_le hl2 he4_2.2) he3_2.2
                  have hleAdd : ∀ (X W : P3Lanes11) (e : Nat), X.le (X.addScaled e W) := fun X W e =>
                    ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
                     Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
                     Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
                  have hwbLe : ∀ (ss : List (Nat × P3Lanes11 × Nat × P3Lanes11)) (bd : P3Lanes11),
                      bd.le (p3KronWorstBounds ss bd) := by
                    intro ss
                    induction ss with
                    | nil => intro bd; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
                    | cons s ss' ihs =>
                      intro bd
                      rcases s with ⟨_, sw1, _, sw2⟩
                      have hstep : bd.le ((bd.addScaled 18446744069414584320 sw1).addScaled 18446744069414584320 sw2) :=
                        p3Lanes11_le_trans (hleAdd bd sw1 _) (hleAdd _ sw2 _)
                      exact p3Lanes11_le_trans hstep (ihs _)
                  have hltOfLe : ∀ {X Y : P3Lanes11}, X.le Y → Y.allLt135 = true → X.allLt135 = true := by
                    intro X Y hle hY
                    unfold P3Lanes11.allLt135 at hY ⊢
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hY ⊢
                    rcases hY with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩
                    rcases hle with ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩
                    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩,
                                    by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
                  have hbd2Lt : bnd2.allLt135 = true := hltOfLe (hwbLe tlSteps bnd2) hlt
                  have hbd1Lt : bnd1.allLt135 = true := hltOfLe (hleAdd bnd1 w2 _) hbd2Lt
                  have hbd0Lt : bnd.allLt135 = true := hltOfLe (hleAdd bnd w1 _) hbd1Lt
                  have hfitOfLe : ∀ {L : P3Lanes11} {B : P3Lanes11}, L.le B → B.allLt135 = true → FitsNum (Int.ofNat L.pack) := by
                    intro L B hle hB
                    have hlt187 := p3Lanes11_pack_lt187 (hltOfLe hle hB)
                    exact fitsNum_of_natAbs_lt (Int.ofNat L.pack) 187 (by decide) (by simpa using Nat.lt_trans hlt187 p3_186_lt_187)
                  have hfitNat : ∀ x y : Nat, x ≤ y → y < 128 * 256 ^ 186 → FitsNum (Int.ofNat x) := fun x y hxy hy =>
                    fitsNum_of_natAbs_lt (Int.ofNat x) 187 (by decide) (by
                      simpa using Nat.lt_trans (Nat.lt_of_le_of_lt hxy hy) p3_186_lt_187)
                  -- Recursive call
                  have hbl2Eq : ((((blob.extract 1 blob.size).extract (8 * m1) (blob.extract 1 blob.size).size).extract 1
                      ((blob.extract 1 blob.size).extract (8 * m1) (blob.extract 1 blob.size).size).size).extract (8 * m2)
                      (((blob.extract 1 blob.size).extract (8 * m1) (blob.extract 1 blob.size).size).extract 1
                        ((blob.extract 1 blob.size).extract (8 * m1) (blob.extract 1 blob.size).size).size).size).data.toList = bl2L := by
                    rw [show 8 * m2 = l2b.toNat from by omega]; exact hBl2L
                  have hrec := ih (b1 / 4) (b2 / 4) (fpMul g p3Fn9StepG)
                    ((((blob.extract 1 blob.size).extract (8 * m1) (blob.extract 1 blob.size).size).extract 1
                      ((blob.extract 1 blob.size).extract (8 * m1) (blob.extract 1 blob.size).size).size).extract (8 * m2)
                      (((blob.extract 1 blob.size).extract (8 * m1) (blob.extract 1 blob.size).size).extract 1
                        ((blob.extract 1 blob.size).extract (8 * m1) (blob.extract 1 blob.size).size).size).size)
                    b as' tlSteps restCost l0' l1' l2' bnd2
                    (fpMul_canon _ _) hb (by simp at hlen; omega) (fun x hx => has x (List.mem_cons_of_mem _ hx))
                    (by omega) (by omega) hl0' hl1' hl2' (by rw [hbl2Eq]; exact hrecP) hlt
                  rcases hrec with ⟨hl0eLt, hl1eLt, hl2eLt, ge, hrunRest⟩
                  refine ⟨hl0eLt, hl1eLt, hl2eLt, ge, ?_⟩
                  -- Assemble `P3Fn9LoopRun.cons`
                  have hc1Eq : ∀ (L : P3Lanes11) (e : Int) (he : FpCanon e),
                      e * Int.ofNat w1.pack + Int.ofNat L.pack = Int.ofNat (L.addScaled e.toNat w1).pack := by
                    intro L e he
                    have htn := htoNat e he
                    rw [p3Lanes11_addScaled_pack, ← htn.1]
                    have hm : Int.ofNat e.toNat * Int.ofNat w1.pack = Int.ofNat (e.toNat * w1.pack) := rfl
                    have ha' : Int.ofNat (e.toNat * w1.pack) + Int.ofNat L.pack = Int.ofNat (e.toNat * w1.pack + L.pack) := rfl
                    rw [hm, ha']; apply congrArg Int.ofNat; exact Nat.add_comm _ _
                  have hc2Eq : ∀ (L : P3Lanes11) (e : Int) (he : FpCanon e),
                      e * Int.ofNat w2.pack + Int.ofNat L.pack = Int.ofNat (L.addScaled e.toNat w2).pack := by
                    intro L e he
                    have htn := htoNat e he
                    rw [p3Lanes11_addScaled_pack, ← htn.1]
                    have hm : Int.ofNat e.toNat * Int.ofNat w2.pack = Int.ofNat (e.toNat * w2.pack) := rfl
                    have ha' : Int.ofNat (e.toNat * w2.pack) + Int.ofNat L.pack = Int.ofNat (e.toNat * w2.pack + L.pack) := rfl
                    rw [hm, ha']; apply congrArg Int.ofNat; exact Nat.add_comm _ _
                  have hfitW1 : FitsNum (Int.ofNat w1.pack) := by
                    have hleW1 : w1.le bnd1 := by
                      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                      · dsimp only [bnd1, P3Lanes11.addScaled]; omega
                    exact hfitOfLe hleW1 hbd1Lt
                  have hfitW2 : FitsNum (Int.ofNat w2.pack) := by
                    have hleW2 : w2.le bnd2 := by
                      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                      · dsimp only [bnd2, P3Lanes11.addScaled]; omega
                    exact hfitOfLe hleW2 hbd2Lt
                  have hfitBase : ∀ (ch : ByteArray) (m : Nat), m ≤ 8 → ch.size = 8 * m →
                      FitsNum (p3KronBaseVal ch m) := by
                    intro ch m hm hcsz
                    have ht0 := kron_tagVal_eq_lanes_pack ch m 0 hm hcsz (by decide)
                    simp only [p3KronTagVal, show (Int.ofNat 0 == 0) = true from rfl, ↓reduceIte] at ht0
                    rw [ht0]
                    have hltW : (p3KronChunkLanes ch.data.toList m 0).allLt135 = true := by
                      unfold P3Lanes11.allLt135 p3KronChunkLanes p3KronU64At
                      have hu : ∀ i : Nat, (if i < m then decodeNatLE ((ch.data.toList.drop (8 * i)).take 8) else 0) < L135 := by
                        intro i; split
                        · have hlen := List.length_take_le 8 (ch.data.toList.drop (8 * i))
                          have hlt := kron_decodeNatLE_lt ((ch.data.toList.drop (8 * i)).take 8)
                          have hpow := Nat.pow_le_pow_right (by decide : 0 < 256) hlen
                          exact Nat.lt_trans (Nat.lt_of_lt_of_le hlt hpow) p3_256_8_lt_l135
                        · exact Nat.lt_trans (Nat.pow_pos (by decide : 0 < 256)) p3_256_8_lt_l135
                      have h0lt : (0 : Nat) < L135 := Nat.lt_trans (Nat.pow_pos (by decide : 0 < 256)) p3_256_8_lt_l135
                      have h0b : decide ((0 : Nat) < L135) = true := decide_eq_true h0lt
                      have hub : ∀ i : Nat, decide ((if i < m then decodeNatLE ((ch.data.toList.drop (8 * i)).take 8) else 0) < L135) = true :=
                        fun i => decide_eq_true (hu i)
                      simp only [show (0 == 1) = false from rfl, show (0 == 2) = false from rfl,
                                 show (0 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                                 h0b, hub, Bool.and_true]
                    have hlt187 := p3Lanes11_pack_lt187 hltW
                    exact fitsNum_of_natAbs_lt _ 187 (by decide) (by simpa using Nat.lt_trans hlt187 p3_186_lt_187)
                  have hfitMul1 : ∀ (e : Int), FpCanon e → FitsNum (e * Int.ofNat w1.pack) := by
                    intro e he
                    have htn := htoNat e he
                    rw [← htn.1]
                    change FitsNum (Int.ofNat (e.toNat * w1.pack))
                    have hle : e.toNat * w1.pack ≤ bnd1.pack := by
                      have h1 : (P3Lanes11.zero.addScaled e.toNat w1).le bnd1 :=
                        p3Lanes11_addScaled_le ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ htn.2
                      have hpackLe : ∀ {X Y : P3Lanes11}, X.le Y → X.pack ≤ Y.pack := by
                        intro X Y hxy
                        rcases hxy with ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩
                        unfold P3Lanes11.pack
                        have hm : ∀ (a b c d : Nat), a ≤ b → c ≤ d → a + B136 * c ≤ b + B136 * d :=
                          fun a b c d hab hcd => Nat.add_le_add hab (Nat.mul_le_mul_left _ hcd)
                        exact hm _ _ _ _ d0 (hm _ _ _ _ d1 (hm _ _ _ _ d2 (hm _ _ _ _ d3 (hm _ _ _ _ d4
                          (hm _ _ _ _ d5 (hm _ _ _ _ d6 (hm _ _ _ _ d7 (hm _ _ _ _ d8 (hm _ _ _ _ d9 d10)))))))))
                      have h2 := hpackLe h1
                      rw [p3Lanes11_addScaled_pack] at h2
                      have hz : P3Lanes11.zero.pack = 0 := by unfold P3Lanes11.zero P3Lanes11.pack; simp
                      rw [hz, Nat.zero_add] at h2; exact h2
                    exact hfitNat _ _ hle (p3Lanes11_pack_lt187 hbd1Lt)
                  have hfitMul2 : ∀ (e : Int), FpCanon e → FitsNum (e * Int.ofNat w2.pack) := by
                    intro e he
                    have htn := htoNat e he
                    rw [← htn.1]
                    change FitsNum (Int.ofNat (e.toNat * w2.pack))
                    have hle : e.toNat * w2.pack ≤ bnd2.pack := by
                      have h1 : (P3Lanes11.zero.addScaled e.toNat w2).le bnd2 :=
                        p3Lanes11_addScaled_le ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ htn.2
                      have hpackLe : ∀ {X Y : P3Lanes11}, X.le Y → X.pack ≤ Y.pack := by
                        intro X Y hxy
                        rcases hxy with ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩
                        unfold P3Lanes11.pack
                        have hm : ∀ (a b c d : Nat), a ≤ b → c ≤ d → a + B136 * c ≤ b + B136 * d :=
                          fun a b c d hab hcd => Nat.add_le_add hab (Nat.mul_le_mul_left _ hcd)
                        exact hm _ _ _ _ d0 (hm _ _ _ _ d1 (hm _ _ _ _ d2 (hm _ _ _ _ d3 (hm _ _ _ _ d4
                          (hm _ _ _ _ d5 (hm _ _ _ _ d6 (hm _ _ _ _ d7 (hm _ _ _ _ d8 (hm _ _ _ _ d9 d10)))))))))
                      have h2 := hpackLe h1
                      rw [p3Lanes11_addScaled_pack] at h2
                      have hz : P3Lanes11.zero.pack = 0 := by unfold P3Lanes11.zero P3Lanes11.pack; simp
                      rw [hz, Nat.zero_add] at h2; exact h2
                    exact hfitNat _ _ hle (p3Lanes11_pack_lt187 hbd2Lt)
                  have hfdiv1 : Int.fdiv (Int.ofNat b1) 4 = Int.ofNat (b1 / 4) := by cases b1 <;> rfl
                  have hfdiv2 : Int.fdiv (Int.ofNat b2) 4 = Int.ofNat (b2 / 4) := by cases b2 <;> rfl
                  refine P3Fn9LoopRun.cons (m1 := m1) (m2 := m2)
                    hg ha hb
                    (hfitOfLe hl0 hbd0Lt) (hfitOfLe hl1 hbd0Lt) (hfitOfLe hl2 hbd0Lt)
                    (Int.ofNat_zero_le _) (fitsNum_small b1 (by have : 256^8 < 256^10 := by decide
                                                                omega))
                    (by rw [hfdiv1]; exact fitsNum_small (b1 / 4) (by have : 256^8 < 256^10 := by decide
                                                                      omega))
                    (Int.ofNat_zero_le _) (fitsNum_small b2 (by have : 256^8 < 256^10 := by decide
                                                                omega))
                    (by rw [hfdiv2]; exact fitsNum_small (b2 / 4) (by have : 256^8 < 256^10 := by decide
                                                                      omega))
                    ?_ ?_
                  · dsimp only
                    rw [hv1'Eq, hv2'Eq]
                    rw [hc1Eq l0 e4.c0 he4.1, hc1Eq l1 e4.c1 he4.2.1, hc1Eq l2 e4.c2 he4.2.2]
                    rw [hc2Eq _ e3.c0 he3.1, hc2Eq _ e3.c1 he3.2.1, hc2Eq _ e3.c2 he3.2.2]
                    refine ⟨by omega,
                            by rw [hB1Ext, kron_decode_u8_lt128 l1b hl1Lt128, show l1b.toNat = 8 * m1 from by omega],
                            by omega,
                            hfitBase _ m1 hm1Le8 hCh1Sz, hfitW1,
                            hfitMul1 e4.c2 he4.2.2, hfitMul1 e4.c1 he4.2.1, hfitMul1 e4.c0 he4.1,
                            hfitOfLe (p3Lanes11_addScaled_le hl2 he4_2.2) hbd1Lt,
                            hfitOfLe (p3Lanes11_addScaled_le hl1 he4_1.2) hbd1Lt,
                            hfitOfLe (p3Lanes11_addScaled_le hl0 he4_0.2) hbd1Lt,
                            by omega,
                            by rw [hB2Ext, kron_decode_u8_lt128 l2b hl2Lt128, show l2b.toNat = 8 * m2 from by omega],
                            by omega,
                            hfitBase _ m2 hm2Le8 hCh2Sz, hfitW2,
                            hfitMul2 e3.c2 he3.2.2, hfitMul2 e3.c1 he3.2.1, hfitMul2 e3.c0 he3.1,
                            hfitOfLe hl2' hbd2Lt, hfitOfLe hl1' hbd2Lt, hfitOfLe hl0' hbd2Lt⟩
                  · dsimp only
                    rw [hv1'Eq, hv2'Eq, hfdiv1, hfdiv2]
                    rw [hc1Eq l0 e4.c0 he4.1, hc1Eq l1 e4.c1 he4.2.1, hc1Eq l2 e4.c2 he4.2.2]
                    rw [hc2Eq _ e3.c0 he3.1, hc2Eq _ e3.c1 he3.2.1, hc2Eq _ e3.c2 he3.2.2]
                    exact hrunRest
              · cases hparse
            · cases hparse
        · cases hparse

private theorem p3Fn0Basis16_props (zeta : P3EF3) :
    (p3Fn0Basis16 zeta).length = 16 ∧ ∀ e ∈ p3Fn0Basis16 zeta, e.canonical := by
  have hstepLen : ∀ (z : P3EF3) (g w : Int) (ts adds subs : List P3EF3),
      (p3Fn7Step z g w ts adds subs).1.length = adds.length + ts.length ∧
      (p3Fn7Step z g w ts adds subs).2.length = subs.length + ts.length := by
    intro z g w ts
    induction ts generalizing w with
    | nil => intro adds subs; simp [p3Fn7Step]
    | cons x ts ih =>
      intro adds subs
      have h := ih (fpMul w g) (P3EF3.add x (P3EF3.scale (P3EF3.mul x z) w) :: adds)
        (P3EF3.sub x (P3EF3.scale (P3EF3.mul x z) w) :: subs)
      simp only [p3Fn7Step, List.length_cons] at h ⊢; omega
  have hOutLen : ∀ (z : P3EF3) (g w : Int) (xs : List P3EF3),
      (p3Fn7Out z g w xs).length = 2 * xs.length := by
    intro z g w xs
    unfold p3Fn7Out
    have h := hstepLen z g w xs [] []
    cases heq : p3Fn7Step z g w xs [] [] with
    | mk a s => rw [heq] at h; simp at h ⊢; omega
  have hstepCan : ∀ (z : P3EF3) (g w : Int) (ts adds subs : List P3EF3),
      (∀ y ∈ adds, y.canonical) → (∀ y ∈ subs, y.canonical) →
      (∀ y ∈ (p3Fn7Step z g w ts adds subs).1, y.canonical) ∧
      (∀ y ∈ (p3Fn7Step z g w ts adds subs).2, y.canonical) := by
    intro z g w ts
    induction ts generalizing w with
    | nil => intro adds subs ha hs; exact ⟨ha, hs⟩
    | cons x ts ih =>
      intro adds subs ha hs
      apply ih (fpMul w g)
      · intro y hy; rcases List.mem_cons.mp hy with rfl | hy'; exact p3ef3_add_canon _ _; exact ha y hy'
      · intro y hy; rcases List.mem_cons.mp hy with rfl | hy'; exact p3ef3_sub_canon _ _; exact hs y hy'
  have hOutCan : ∀ (z : P3EF3) (g w : Int) (xs : List P3EF3),
      ∀ y ∈ p3Fn7Out z g w xs, y.canonical := by
    intro z g w xs y hy
    unfold p3Fn7Out at hy
    have h := hstepCan z g w xs [] [] (by intro _ hc; cases hc) (by intro _ hc; cases hc)
    cases heq : p3Fn7Step z g w xs [] [] with
    | mk a s =>
      rw [heq] at h hy
      rcases List.mem_append.mp hy with hy' | hy'
      · exact h.2 y hy'
      · exact h.1 y hy'
  unfold p3Fn0Basis16
  refine ⟨?_, hOutCan _ _ _ _⟩
  rw [hOutLen, List.length_reverse, hOutLen, List.length_reverse, hOutLen]; rfl

set_option maxRecDepth 8192 in
/-- **Concrete 16-Step `ROLE_CODE` Kronecker RC Closure Theorem:**
    For ANY canonical `zeta : P3EF3`, unconditionally eliminates `P3Fn9LoopRun`, `padScriptNum 187`,
    and `p3Unpack17x3Nonneg 11`, producing the exact 11 canonical `P3EF3` round constants `p3Fn0Rc11 zeta`
    at exact constant cost `p3Fn0KronCost = 7552`. -/
theorem p3Fn0Kron_certified_run (zeta : P3EF3) (hzeta : zeta.canonical) :
    ∃ (ge : Int) (ce : P3EF3) (b0 b1 b2 : ByteArray),
      P3Fn9LoopRun 16 p3Fn0KronBits1 p3Fn0KronBits2 p3Fn0KronG0 ⟨0, 0, 0⟩ p3Fn0_p5
        (P3EF3.pow2k zeta 5) (p3Fn0Basis16 zeta) 0 0 ge ce ByteArray.empty p3Fn0KronCost ∧
      FitsNum ce.c0 ∧ FitsNum ce.c1 ∧ FitsNum ce.c2 ∧
      padScriptNum (encodeScriptNum ce.c0) 187 = some b0 ∧ b0.size = 187 ∧
      padScriptNum (encodeScriptNum ce.c1) 187 = some b1 ∧ b1.size = 187 ∧
      padScriptNum (encodeScriptNum ce.c2) 187 = some b2 ∧ b2.size = 187 ∧
      p3Unpack17x3Nonneg 11 b0 b1 b2 ∧
      p3Unpack17x3Push b0 b1 b2 11 [] = pushP3EF3List (p3Fn0Rc11 zeta) [] := by
  have hchk := p3Fn0Kron_staticCheck
  unfold p3KronStaticCheck at hchk
  cases hp : p3KronParseBlob 16 1431656107 714429781 p3Fn0_p5.data.toList with
  | none => rw [hp] at hchk; cases hchk
  | some pr =>
    rcases pr with ⟨steps, cost⟩
    rw [hp] at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hltBnd
      simp only [Option.some.injEq] at hchk
      subst hchk
      have hbasis := p3Fn0Basis16_props zeta
      have hkg0 : FpCanon p3Fn0KronG0 := ⟨by unfold p3Fn0KronG0; decide, by unfold p3Fn0KronG0 P pGoldilocks; decide⟩
      have hzr : P3Lanes11.zero.le P3Lanes11.zero :=
        ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
         Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
      have hrun := kron_loop_sound 16 1431656107 714429781 p3Fn0KronG0 p3Fn0_p5
        (P3EF3.pow2k zeta 5) (p3Fn0Basis16 zeta) steps p3Fn0KronCost
        P3Lanes11.zero P3Lanes11.zero P3Lanes11.zero P3Lanes11.zero
        hkg0 (p3ef3_pow2k_canon zeta hzeta 5) hbasis.1 hbasis.2
        (by decide) (by decide) hzr hzr hzr hp hltBnd
      have hKL : p3Fn0KronLanes zeta = p3KronFoldLanes p3Fn0KronG0 (P3EF3.pow2k zeta 5) (p3Fn0Basis16 zeta) steps
          P3Lanes11.zero P3Lanes11.zero P3Lanes11.zero := by
        unfold p3Fn0KronLanes; rw [hp]
      have hRc : p3Fn0Rc11 zeta =
          let (l0, l1, l2) := p3Fn0KronLanes zeta
          p3Lanes11ToEF3List l0 l1 l2 := rfl
      rw [← hKL] at hrun
      rcases hrun with ⟨hl0Lt, hl1Lt, hl2Lt, ge, hloop⟩
      have hsp := p3_split187_eleven_slots (p3Fn0KronLanes zeta).1 (p3Fn0KronLanes zeta).2.1 (p3Fn0KronLanes zeta).2.2
        hl0Lt hl1Lt hl2Lt
      have hzPack : Int.ofNat P3Lanes11.zero.pack = 0 := by unfold P3Lanes11.zero P3Lanes11.pack; simp
      rw [hzPack] at hloop
      refine ⟨ge, ⟨Int.ofNat (p3Fn0KronLanes zeta).1.pack, Int.ofNat (p3Fn0KronLanes zeta).2.1.pack, Int.ofNat (p3Fn0KronLanes zeta).2.2.pack⟩,
              ByteArray.mk (encodeNatFixed 187 (p3Fn0KronLanes zeta).1.pack).toArray,
              ByteArray.mk (encodeNatFixed 187 (p3Fn0KronLanes zeta).2.1.pack).toArray,
              ByteArray.mk (encodeNatFixed 187 (p3Fn0KronLanes zeta).2.2.pack).toArray,
              hloop, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1,
              hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.1,
              hsp.2.2.2.2.2.2.2.2.2.1, ?_⟩
      rw [hRc]; exact hsp.2.2.2.2.2.2.2.2.2.2
    · cases hchk

end CashVM.Plonky3D28Cert
