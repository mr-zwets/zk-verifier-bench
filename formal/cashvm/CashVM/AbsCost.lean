import CashVM.Cost
import CashVM.Hoare
import CashVM.HoareSound
import CashVM.WhirLayer2

/-!
# CashVM.AbsCost

Kernel-verified Interval + `slots17` + `splitPair` Abstract Cost Interpreter and
Witness-Dependent Loop Lemmas for BCH-2026 (`BCH_2026_05`) Worst-Case Op-Cost Bounds.

## Contents
1. **Pure `encodeScriptNum` Byte-Length Monotonicity:**
   - `vmNumByteLen`, `intervalMinLen`, `intervalMaxLen`
   - `vmNumByteLen_natAbs_mono`, `vmNumByteLen_le_intervalMaxLen`, `intervalMinLen_le_vmNumByteLen`
2. **Abstract Domain (`AbsVal`, `slots17`, `SplitTag`) & Soundness (`absRefines`):**
   - `AbsVal` (`exact?`, `minLen`, `maxLen`, `lo?`, `hi?`, `tailByte?`, `slots17?`, `splitPair?`)
   - `absJoin`, `absRefineLtP` (Goldilocks `< P` canonical tightening), `absToNumInterval`
   - `slots17Add`, `slots17Scale`, `slots17Shift`, `slots17Join` + soundness proofs
3. **Sound Abstract Cost Interpreter (`AbsState`, `absStepActive`, `absRun`) + Master Soundness Theorems:**
   - Covers straight-line CashVM ops, `OP_DEFINE`/`OP_INVOKE`, symbolic `OP_IF`/`OP_ELSE`/`OP_ENDIF` branch join,
     symbolic `OP_PICK`/`OP_ROLL`/`OP_SPLIT`, and `< P` canonical interval tightening.
   - `absStepActive_metrics_ge`, `joinRangePick_sound`, `absStateJoin_sound_left/right`, `absRun_sound`.
4. **Compositional `RunsToCost` & `scaleMetrics` Engine:**
   - Fuel-polymorphic upper-bound cost Hoare judgment composing straight-line blocks, `OP_INVOKE`,
     `OP_IF`/`ELSE` joins, push-only unlocking scripts (`evalPushOnly_cost_le`), and bounded loops.
5. **The 4 Key Witness-Dependent Loop Lemmas (Pure Kernel Lean 4):**
   - `merklePruned_sibs_le_smax` (`sMax 9 19 = 142`, `sMax 8 19 = 128`, `sMax 9 22 = 169`, `sMax 8 22 = 152`, `sMax 7 22 = 134`)
   - `shard_slack_mono` & `shard_hash_mono` (dropping duplicate query leaves strictly improves op-cost slack → `m = m_max` is global worst case)
   - `ctxLoop_cost_le` (exact closed-form quadratic upper bound for `CTX` output serialization in `(n_outputs, totalRecBytes)`)
   - `sqzRejection_cost_le` & `sqzQ_cost_le` (parameterized rejection-sampling lemmas for `SQZ_EF` / `SQZ_Q_VERIFY` in `(r_ef, r_q)`)

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.AbsCost

open CashVM
open CashVM.Hoare
open CashVM.HoareSound
open CashVM.WhirLayer2

/-! ## Section 1: Metric Scaling, Join & Pure `encodeScriptNum` Length Monotonicity -/

/-- Scale every component of `VmMetrics` by `k : Nat`. -/
def scaleMetrics (k : Nat) (m : VmMetrics) : VmMetrics := {
  evalOps   := k * m.evalOps
  pushBytes := k * m.pushBytes
  arithCost := k * m.arithCost
  hashIters := k * m.hashIters
  sigChecks := k * m.sigChecks
  fnCount   := k * m.fnCount
}

/-- Componentwise maximum (join) of two `VmMetrics`. -/
def maxMetrics (a b : VmMetrics) : VmMetrics := {
  evalOps   := max a.evalOps b.evalOps
  pushBytes := max a.pushBytes b.pushBytes
  arithCost := max a.arithCost b.arithCost
  hashIters := max a.hashIters b.hashIters
  sigChecks := max a.sigChecks b.sigChecks
  fnCount   := max a.fnCount b.fnCount
}

theorem le_maxMetrics_left (a b : VmMetrics) : a ≤ maxMetrics a b :=
  ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _,
   Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _⟩

theorem le_maxMetrics_right (a b : VmMetrics) : b ≤ maxMetrics a b :=
  ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
   Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _⟩

theorem scaleMetrics_zero (m : VmMetrics) : scaleMetrics 0 m = 0 := by
  simp [scaleMetrics, OfNat.ofNat, Zero.zero]

theorem scaleMetrics_succ (k : Nat) (m : VmMetrics) :
    scaleMetrics (k + 1) m = m + scaleMetrics k m := by
  cases m
  simp only [scaleMetrics, HAdd.hAdd, Add.add]
  congr 1 <;> (rw [Nat.succ_mul, Nat.add_comm]; rfl)

theorem scaleMetrics_le_mono {k1 k2 : Nat} {m1 m2 : VmMetrics}
    (hk : k1 ≤ k2) (hm : m1 ≤ m2) :
    scaleMetrics k1 m1 ≤ scaleMetrics k2 m2 :=
  ⟨Nat.mul_le_mul hk hm.1, Nat.mul_le_mul hk hm.2.1, Nat.mul_le_mul hk hm.2.2.1,
   Nat.mul_le_mul hk hm.2.2.2.1, Nat.mul_le_mul hk hm.2.2.2.2.1,
   Nat.mul_le_mul hk hm.2.2.2.2.2⟩

theorem opCostStd_scale (k : Nat) (m : VmMetrics) :
    opCostStd (scaleMetrics k m) = k * opCostStd m := by
  unfold opCostStd scaleMetrics
  simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_assoc]

theorem sha256Iters_mono {a b : Nat} (h : a ≤ b) : sha256Iters a ≤ sha256Iters b := by
  unfold sha256Iters
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add_right h 8)) 1

theorem hash256Iters_mono {a b : Nat} (h : a ≤ b) : hash256Iters a ≤ hash256Iters b := by
  unfold hash256Iters
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add_right h 8)) 2

/-- Byte length of the minimal CashVM script-number encoding of `z`. -/
def vmNumByteLen (z : Int) : Nat := (encodeScriptNum z).size

/-- Sound upper bound on `(encodeScriptNum z).size` for any `z ∈ [lo, hi]`. -/
def intervalMaxLen (lo hi : Int) : Nat := max (vmNumByteLen lo) (vmNumByteLen hi)

/-- Sound lower bound on `(encodeScriptNum z).size` for any `z ∈ [lo, hi]`. -/
def intervalMinLen (lo hi : Int) : Nat :=
  if lo ≤ 0 ∧ 0 ≤ hi then 0 else min (vmNumByteLen lo) (vmNumByteLen hi)

private theorem encodeNatLE_ge_256 (n : Nat) (h : n ≥ 256) :
    encodeNatLE n = UInt8.ofNat (n % 256) :: encodeNatLE (n / 256) := by
  conv => lhs; unfold encodeNatLE
  have hne : ¬ (n = 0) := by omega
  simp [hne]

private theorem encodeNatLE_lt_256 (n : Nat) (h0 : 0 < n) (h : n < 256) :
    encodeNatLE n = [UInt8.ofNat n] := by
  conv => lhs; unfold encodeNatLE
  have hne : ¬ (n = 0) := by omega
  have hdiv : n / 256 = 0 := Nat.div_eq_of_lt h
  have hmod : n % 256 = n := Nat.mod_eq_of_lt h
  simp only [hne, ↓reduceDIte, hdiv, hmod]
  unfold encodeNatLE
  simp

private def signExtraByte : List UInt8 → Nat
  | [] => 0
  | [b] => if b.toNat ≥ 128 then 1 else 0
  | _ :: bs => signExtraByte bs

private theorem attachSign_length_eq (neg : Bool) (bs : List UInt8) :
    (attachSign neg bs).length = bs.length + signExtraByte bs := by
  induction bs with
  | nil => rfl
  | cons b tail ih =>
    cases tail with
    | nil =>
      simp only [attachSign, signExtraByte, List.length_singleton]
      split <;> cases neg <;> rfl
    | cons b' rest =>
      simp only [attachSign, signExtraByte, List.length_cons] at ih ⊢
      omega

private theorem signExtraByte_cons (b b' : UInt8) (rest : List UInt8) :
    signExtraByte (b :: b' :: rest) = signExtraByte (b' :: rest) := rfl

private theorem encodeNatLE_ne_nil (n : Nat) (h : 0 < n) : encodeNatLE n ≠ [] := by
  by_cases hlt : n < 256
  · rw [encodeNatLE_lt_256 n h hlt]; simp
  · rw [encodeNatLE_ge_256 n (by omega)]; simp

private theorem encodeNatLE_signed_len_mono :
    ∀ (b a : Nat), 0 < a → a ≤ b →
      (encodeNatLE a).length + signExtraByte (encodeNatLE a) ≤
      (encodeNatLE b).length + signExtraByte (encodeNatLE b) := by
  intro b
  refine Nat.strongRecOn b ?_
  intro b ih a ha hab
  by_cases hblt : b < 256
  · have halt : a < 256 := Nat.lt_of_le_of_lt hab hblt
    rw [encodeNatLE_lt_256 a ha halt, encodeNatLE_lt_256 b (by omega) hblt]
    simp only [List.length_singleton, signExtraByte]
    have haTo : (UInt8.ofNat a).toNat = a := by
      rw [uint8_ofNat_toNat_mod]; exact Nat.mod_eq_of_lt halt
    have hbTo : (UInt8.ofNat b).toNat = b := by
      rw [uint8_ofNat_toNat_mod]; exact Nat.mod_eq_of_lt hblt
    rw [haTo, hbTo]
    split <;> split <;> omega
  · have hbge : b ≥ 256 := by omega
    by_cases halt : a < 256
    · rw [encodeNatLE_lt_256 a ha halt, encodeNatLE_ge_256 b hbge]
      have hbd : 0 < b / 256 := by omega
      cases hrest : encodeNatLE (b / 256) with
      | nil => exact absurd hrest (encodeNatLE_ne_nil (b / 256) hbd)
      | cons b' bs' =>
        simp only [List.length_singleton, List.length_cons, List.length_nil, signExtraByte_cons]
        have hsb : signExtraByte [UInt8.ofNat a] ≤ 1 := by
          simp only [signExtraByte]; split <;> omega
        omega
    · have hage : a ≥ 256 := by omega
      rw [encodeNatLE_ge_256 a hage, encodeNatLE_ge_256 b hbge]
      have had : 0 < a / 256 := by omega
      have hbd : 0 < b / 256 := by omega
      have hsub := ih (b / 256) (Nat.div_lt_self (by omega) (by decide)) (a / 256) had (Nat.div_le_div_right hab)
      cases haR : encodeNatLE (a / 256) with
      | nil => exact absurd haR (encodeNatLE_ne_nil (a / 256) had)
      | cons a' as' =>
        cases hbR : encodeNatLE (b / 256) with
        | nil => exact absurd hbR (encodeNatLE_ne_nil (b / 256) hbd)
        | cons b' bs' =>
          rw [haR, hbR] at hsub
          simp only [List.length_cons, signExtraByte_cons] at hsub ⊢
          omega

private theorem vmNumByteLen_eq_natAbs (z : Int) :
    vmNumByteLen z =
      if z.natAbs = 0 then 0
      else (encodeNatLE z.natAbs).length + signExtraByte (encodeNatLE z.natAbs) := by
  unfold vmNumByteLen encodeScriptNum encodeScriptNumBytes
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k =>
      have h1 : (ByteArray.mk (attachSign false (encodeNatLE (k + 1))).toArray).size =
          (attachSign false (encodeNatLE (k + 1))).length := by simp [ByteArray.size]
      rw [h1, attachSign_length_eq]
      change (encodeNatLE (k + 1)).length + signExtraByte (encodeNatLE (k + 1)) =
        if k + 1 = 0 then 0 else (encodeNatLE (k + 1)).length + signExtraByte (encodeNatLE (k + 1))
      simp
  | negSucc k =>
    have h1 : (ByteArray.mk (attachSign true (encodeNatLE (k + 1))).toArray).size =
        (attachSign true (encodeNatLE (k + 1))).length := by simp [ByteArray.size]
    rw [h1, attachSign_length_eq]
    change (encodeNatLE (k + 1)).length + signExtraByte (encodeNatLE (k + 1)) =
      if k + 1 = 0 then 0 else (encodeNatLE (k + 1)).length + signExtraByte (encodeNatLE (k + 1))
    simp

/-- **Byte-Length Monotonicity (`vmNumByteLen_natAbs_mono`):**
    Minimal script-number byte length is monotone in `|z|`. -/
theorem vmNumByteLen_natAbs_mono {x y : Int} (h : x.natAbs ≤ y.natAbs) :
    vmNumByteLen x ≤ vmNumByteLen y := by
  rw [vmNumByteLen_eq_natAbs x, vmNumByteLen_eq_natAbs y]
  by_cases hx : x.natAbs = 0
  · simp [hx]
  · have hy : y.natAbs ≠ 0 := by omega
    simp only [hx, hy, ↓reduceIte]
    exact encodeNatLE_signed_len_mono y.natAbs x.natAbs (by omega) h

/-- **Interval Upper Byte-Length Soundness:**
    For any `z ∈ [lo, hi]`, `(encodeScriptNum z).size ≤ intervalMaxLen lo hi`. -/
theorem vmNumByteLen_le_intervalMaxLen {lo z hi : Int} (hlo : lo ≤ z) (hhi : z ≤ hi) :
    vmNumByteLen z ≤ intervalMaxLen lo hi := by
  unfold intervalMaxLen
  by_cases hz : 0 ≤ z
  · have hnat : z.natAbs ≤ hi.natAbs := by omega
    exact Nat.le_trans (vmNumByteLen_natAbs_mono hnat) (Nat.le_max_right _ _)
  · have hnat : z.natAbs ≤ lo.natAbs := by omega
    exact Nat.le_trans (vmNumByteLen_natAbs_mono hnat) (Nat.le_max_left _ _)

/-- **Interval Lower Byte-Length Soundness:**
    For any `z ∈ [lo, hi]`, `intervalMinLen lo hi ≤ (encodeScriptNum z).size`. -/
theorem intervalMinLen_le_vmNumByteLen {lo z hi : Int} (hlo : lo ≤ z) (hhi : z ≤ hi) :
    intervalMinLen lo hi ≤ vmNumByteLen z := by
  unfold intervalMinLen
  split
  · exact Nat.zero_le _
  · next hnot =>
    by_cases hpos : 0 < lo
    · have hnat : lo.natAbs ≤ z.natAbs := by omega
      exact Nat.le_trans (Nat.min_le_left _ _) (vmNumByteLen_natAbs_mono hnat)
    · have hneg : hi < 0 := by omega
      have hnat : hi.natAbs ≤ z.natAbs := by omega
      exact Nat.le_trans (Nat.min_le_right _ _) (vmNumByteLen_natAbs_mono hnat)

/-- Upper bound on `|decodeScriptNum bs|` for any `bs` of length `L`. -/
def maxAbsOfBytes (L : Nat) : Int :=
  if L = 0 then 0 else Int.ofNat (2 ^ (8 * L - 1) - 1)

/-- Unsigned upper bound on `decodeScriptNum bs` when `bs` has length `L ≥ 1` and trailing byte `0x00`. -/
def maxUnsignedOfBytes (L : Nat) : Int :=
  if L ≤ 1 then 0 else Int.ofNat (2 ^ (8 * (L - 1)) - 1)

theorem maxAbsOfBytes_mono {a b : Nat} (h : a ≤ b) : maxAbsOfBytes a ≤ maxAbsOfBytes b := by
  unfold maxAbsOfBytes
  split
  · split
    · exact Int.le_refl 0
    · exact Int.natCast_nonneg _
  · next ha =>
    have hb : b ≠ 0 := by omega
    simp only [hb, ↓reduceIte]
    have hpow : 2 ^ (8 * a - 1) ≤ 2 ^ (8 * b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Int.ofNat_le.mpr (Nat.sub_le_sub_right hpow 1)

private theorem splitSign_mag_bound :
    ∀ (bs : List UInt8),
      decodeNatLE (splitSign bs).2 ≤ if bs.length = 0 then 0 else 2 ^ (8 * bs.length - 1) - 1
  | [] => by simp [splitSign, decodeNatLE]
  | [b] => by
    simp only [splitSign, decodeNatLE, List.length_singleton, Nat.mul_zero, Nat.add_zero]
    have h1 : (UInt8.ofNat (b.toNat % 128)).toNat = b.toNat % 128 := by
      rw [uint8_ofNat_toNat_mod]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : 2 ^ (8 * 1 - 1) - 1 = 127 := by decide
    simp only [Nat.one_ne_zero, ↓reduceIte, h2]
    omega
  | b :: b' :: rest => by
    have ih := splitSign_mag_bound (b' :: rest)
    simp only [splitSign, decodeNatLE, List.length_cons] at ih ⊢
    have hne : (rest.length + 1) ≠ 0 := Nat.succ_ne_zero _
    have hne2 : (rest.length + 1 + 1) ≠ 0 := Nat.succ_ne_zero _
    simp only [hne, hne2, ↓reduceIte] at ih ⊢
    have hb : b.toNat < 256 := b.toNat_lt
    have hpow : 2 ^ (8 * (rest.length + 1 + 1) - 1) = 256 * 2 ^ (8 * (rest.length + 1) - 1) := by
      have h8 : 8 * (rest.length + 1 + 1) - 1 = (8 * (rest.length + 1) - 1) + 8 := by omega
      rw [h8, Nat.pow_add, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ (8 * (rest.length + 1) - 1) := Nat.two_pow_pos _
    omega

/-- Sound byte-length numeric bound: for EVERY `v : ByteArray`, `|decodeScriptNum v| ≤ maxAbsOfBytes v.size`. -/
theorem decodeScriptNum_abs_le (v : ByteArray) :
    -(maxAbsOfBytes v.size) ≤ decodeScriptNum v ∧ decodeScriptNum v ≤ maxAbsOfBytes v.size := by
  unfold decodeScriptNum decodeScriptNumBytes maxAbsOfBytes
  have h := splitSign_mag_bound v.data.toList
  have hlen : v.data.toList.length = v.size := by simp
  rw [hlen] at h
  dsimp only
  by_cases h0 : v.size = 0
  · simp only [h0, ↓reduceIte] at h ⊢
    have hm0 : decodeNatLE (splitSign v.data.toList).2 = 0 := by omega
    rw [hm0]; cases (splitSign v.data.toList).1 <;> simp
  · simp only [h0, ↓reduceIte] at h ⊢
    cases (splitSign v.data.toList).1 <;> simp <;> omega

private theorem splitSign_tail_zero :
    ∀ (bs : List UInt8) (hpos : 0 < bs.length),
      bs[bs.length - 1]'(by omega) = 0x00 →
      (splitSign bs).1 = false ∧ decodeNatLE (splitSign bs).2 < 2 ^ (8 * (bs.length - 1))
  | [], hpos, _ => absurd hpos (by simp)
  | [b], _, hlast => by
    simp only [List.length_singleton, Nat.sub_self, List.getElem_cons_zero] at hlast
    subst hlast
    simp [splitSign, decodeNatLE]
  | b :: b' :: rest, _, hlast => by
    have hlast' : (b' :: rest)[(b' :: rest).length - 1]'(by simp) = 0x00 := by
      simpa using hlast
    have ⟨hneg, hlt⟩ := splitSign_tail_zero (b' :: rest) (by simp) hlast'
    simp only [splitSign, decodeNatLE, List.length_cons] at hneg hlt ⊢
    refine ⟨hneg, ?_⟩
    have hb : b.toNat < 256 := b.toNat_lt
    have hpow : 2 ^ (8 * (rest.length + 1 + 1 - 1)) = 256 * 2 ^ (8 * rest.length) := by
      have hsub : rest.length + 1 + 1 - 1 = rest.length + 1 := by omega
      rw [hsub, Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    have hsub2 : rest.length + 1 - 1 = rest.length := by omega
    rw [hsub2] at hlt
    omega

/-- Sound unsigned bound when `v` has trailing byte `0x00`. -/
theorem decodeScriptNum_tail_zero {v : ByteArray} (hpos : 0 < v.size)
    (htail : byteAt v (v.size - 1) = 0x00) :
    0 ≤ decodeScriptNum v ∧ decodeScriptNum v ≤ maxUnsignedOfBytes v.size := by
  have hlen : v.data.toList.length = v.size := by simp
  have hlast : v.data.toList[v.data.toList.length - 1]'(by omega) = 0x00 := by
    have hidx : v.size - 1 < v.data.size := by simp only [ByteArray.size_data]; omega
    have hidx' : v.size - 1 < v.size := by omega
    have h1 : byteAt v (v.size - 1) = v.data[v.size - 1]'hidx := by
      unfold byteAt Array.getD; simp [hidx']
    rw [h1] at htail
    have hsub : v.data.toList.length - 1 = v.size - 1 := by omega
    simp only [hsub]
    exact htail
  have ⟨hneg, hlt⟩ := splitSign_tail_zero v.data.toList (by omega) hlast
  rw [hlen] at hlt
  unfold decodeScriptNum decodeScriptNumBytes maxUnsignedOfBytes
  dsimp only
  rw [hneg]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · have h1 : v.size = 1 := by omega
    rw [h1] at hlt; simp at hlt; omega
  · have h2 : 1 ≤ 2 ^ (8 * (v.size - 1)) := Nat.two_pow_pos _
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (by omega)⟩

/-! ## Section 2: `slots17`, `SplitTag`, `AbsVal` & Sound Refinement (`absRefines`) -/

/-- 17-byte-slot Kronecker base (`2^136`) and signed slot ceiling (`2^135`). -/
def S17_BASE  : Int := 2 ^ 136
def S17_LIMIT : Int := 2 ^ 135

/-- Evaluate a list of 17B-slot coefficients `∑ c_i * 2^(136 * i)`. -/
def evalSlots17 : List Int → Int
  | [] => 0
  | c :: cs => c + S17_BASE * evalSlots17 cs

/-- Concrete integer `z` refines a `slots17` limb-interval list if there exist coefficients
    `c_i ∈ [lo_i, hi_i] ⊂ (-2^135, 2^135)` reconstructing `z = ∑ c_i * 2^(136*i)`. -/
def slots17RefinesInt (z : Int) (slots : List (Int × Int)) : Prop :=
  ∃ cs : List Int,
    cs.length = slots.length ∧
    evalSlots17 cs = z ∧
    ∀ (i : Nat) (h1 : i < cs.length) (h2 : i < slots.length),
      let (lo, hi) := slots[i]'h2
      lo ≤ cs[i]'h1 ∧ cs[i]'h1 ≤ hi ∧ -S17_LIMIT < cs[i]'h1 ∧ cs[i]'h1 < S17_LIMIT

/-- `slots17` addition / subtraction (returns `none` if any limb could overflow `(-2^135, 2^135)`). -/
def slots17AddAux (sub : Bool) : List (Int × Int) → List (Int × Int) → Option (List (Int × Int))
  | [], [] => some []
  | (alo, ahi) :: sa, [] =>
    if -S17_LIMIT < alo && ahi < S17_LIMIT then
      (slots17AddAux sub sa []).map ((alo, ahi) :: ·)
    else none
  | [], (blo, bhi) :: sb =>
    let lo := if sub then -bhi else blo
    let hi := if sub then -blo else bhi
    if -S17_LIMIT < lo && hi < S17_LIMIT then
      (slots17AddAux sub [] sb).map ((lo, hi) :: ·)
    else none
  | (alo, ahi) :: sa, (blo, bhi) :: sb =>
    let lo := if sub then alo - bhi else alo + blo
    let hi := if sub then ahi - blo else ahi + bhi
    if -S17_LIMIT < lo && hi < S17_LIMIT then
      (slots17AddAux sub sa sb).map ((lo, hi) :: ·)
    else none

def slots17Add (sa sb : Option (List (Int × Int))) (sub : Bool := false) : Option (List (Int × Int)) :=
  match sa, sb with
  | some a, some b =>
    if max a.length b.length ≤ 5 then slots17AddAux sub a b else none
  | _, _ => none

/-- Scale a non-negative `slots17` vector by a non-negative scalar interval `[slo, shi]`. -/
def slots17ScaleAux (slo shi : Int) : List (Int × Int) → Option (List (Int × Int))
  | [] => some []
  | (lo, hi) :: rest =>
    if 0 ≤ lo && 0 ≤ slo && hi * shi < S17_LIMIT then
      (slots17ScaleAux slo shi rest).map ((lo * slo, hi * shi) :: ·)
    else none

def slots17Scale (sa : Option (List (Int × Int))) (slo shi : Int) : Option (List (Int × Int)) :=
  match sa with
  | some a => if 0 ≤ slo then slots17ScaleAux slo shi a else none
  | none => none

/-- Shift a `slots17` vector left by an exact multiple of 136 bits (`k` zero low slots). -/
def slots17Shift (sa : Option (List (Int × Int))) (bits : Int) : Option (List (Int × Int)) :=
  match sa with
  | some a =>
    if 0 ≤ bits && bits % 136 == 0 then
      let k := (bits / 136).toNat
      if a.length + k ≤ 5 then some (List.replicate k (0, 0) ++ a) else none
    else none
  | none => none

/-- Pointwise join of two `slots17` vectors. -/
def slots17JoinAux : List (Int × Int) → List (Int × Int) → List (Int × Int)
  | [], [] => []
  | (alo, ahi) :: sa, [] => (min alo 0, max ahi 0) :: slots17JoinAux sa []
  | [], (blo, bhi) :: sb => (min 0 blo, max 0 bhi) :: slots17JoinAux [] sb
  | (alo, ahi) :: sa, (blo, bhi) :: sb => (min alo blo, max ahi bhi) :: slots17JoinAux sa sb

def slots17Join (sa sb : Option (List (Int × Int))) : Option (List (Int × Int)) :=
  match sa, sb with
  | some a, some b => some (slots17JoinAux a b)
  | _, _ => none

/-- Soundness of `slots17Shift` on `evalSlots17`: shifting by `136 * k` bits multiplies by `2^(136 * k)`. -/
theorem evalSlots17_replicate_zero (k : Nat) (cs : List Int) :
    evalSlots17 (List.replicate k 0 ++ cs) = evalSlots17 cs * Int.ofNat (2 ^ (136 * k)) := by
  induction k with
  | zero => simp [evalSlots17]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, evalSlots17, Int.zero_add, ih]
    have hpow : Int.ofNat (2 ^ (136 * (k + 1))) = S17_BASE * Int.ofNat (2 ^ (136 * k)) := by
      unfold S17_BASE
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (136 * k))]
      change ((2 ^ 136 * 2 ^ (136 * k) : Nat) : Int) = (2 : Int) ^ 136 * ((2 ^ (136 * k) : Nat) : Int)
      rw [Int.natCast_mul, Int.natCast_pow]
      rfl
    rw [hpow]
    exact Int.mul_left_comm S17_BASE (evalSlots17 cs) (Int.ofNat (2 ^ (136 * k)))

/-- Soundness of `slots17Shift` on `slots17RefinesInt`. -/
theorem slots17Shift_sound {z bits : Int} {sa out : List (Int × Int)}
    (href : slots17RefinesInt z sa)
    (hsh : slots17Shift (some sa) bits = some out) :
    slots17RefinesInt (z * Int.ofNat (2 ^ bits.toNat)) out := by
  unfold slots17Shift at hsh
  dsimp only at hsh
  split at hsh
  · next hcond =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    rcases hcond with ⟨hnn, hmod⟩
    split at hsh
    · injection hsh with hout
      subst hout
      rcases href with ⟨cs, hlen, heval, hbounds⟩
      let k := (bits / 136).toNat
      have hbits : bits.toNat = 136 * k := by omega
      refine ⟨List.replicate k 0 ++ cs, by simp [hlen, k], ?_, ?_⟩
      · rw [evalSlots17_replicate_zero, heval, hbits]
      · intro i h1 h2
        by_cases hik : i < k
        · have h1L : i < (List.replicate k (0 : Int)).length := by simp [hik]
          have h2L : i < (List.replicate k ((0 : Int), (0 : Int))).length := by simp [hik]
          rw [List.getElem_append_left h1L, List.getElem_append_left h2L,
              List.getElem_replicate, List.getElem_replicate]
          have hlim1 : (0 : Int) < S17_LIMIT := by
            unfold S17_LIMIT
            have : ((2 : Nat) : Int) ^ 135 = (((2 ^ 135 : Nat)) : Int) := (Int.natCast_pow 2 135).symm
            rw [show (2 : Int) ^ 135 = (((2 ^ 135 : Nat)) : Int) from this]
            exact Int.natCast_pos.mpr (Nat.two_pow_pos 135)
          have hlim0 : -S17_LIMIT < (0 : Int) := by omega
          exact ⟨Int.le_refl 0, Int.le_refl 0, hlim0, hlim1⟩
        · have h1R : (List.replicate k (0 : Int)).length ≤ i := by simp; omega
          have h2R : (List.replicate k ((0 : Int), (0 : Int))).length ≤ i := by simp; omega
          rw [List.getElem_append_right h1R, List.getElem_append_right h2R]
          have hrep1 : (List.replicate k (0 : Int)).length = k := List.length_replicate
          have hrep2 : (List.replicate k ((0 : Int), (0 : Int))).length = k := List.length_replicate
          have heq1 : cs[i - (List.replicate k (0 : Int)).length]'(by simp at h1 ⊢; omega) = cs[i - k]'(by simp at h1; omega) := by
            congr 1; omega
          have heq2 : sa[i - (List.replicate k ((0 : Int), (0 : Int))).length]'(by simp at h2 ⊢; omega) = sa[i - k]'(by simp at h2; omega) := by
            congr 1; omega
          rw [heq1, heq2]
          exact hbounds (i - k) (by simp at h1; omega) (by simp at h2; omega)
    · cases hsh
  · cases hsh

private theorem evalSlots17_neg_step (c : Int) (r : Int) :
    -c + S17_BASE * (0 - r) = 0 - (c + S17_BASE * r) := by
  rw [Int.zero_sub, Int.zero_sub, Int.mul_neg]
  omega

/-- Soundness of `slots17AddAux` on `slots17RefinesInt`. -/
theorem slots17AddAux_sound (sub : Bool) :
    ∀ (sa sb out : List (Int × Int)) (za zb : Int),
      slots17RefinesInt za sa → slots17RefinesInt zb sb →
      slots17AddAux sub sa sb = some out →
      slots17RefinesInt (if sub then za - zb else za + zb) out := by
  intro sa
  induction sa with
  | nil =>
    intro sb
    induction sb with
    | nil =>
      intro out za zb ha hb hout
      rcases ha with ⟨csa, hlena, heva, _⟩
      rcases hb with ⟨csb, hlenb, hevb, _⟩
      cases csa with | cons _ _ => simp at hlena | nil => ?_
      cases csb with | cons _ _ => simp at hlenb | nil => ?_
      simp only [slots17AddAux, Option.some.injEq] at hout; subst hout
      simp only [evalSlots17] at heva hevb; subst heva; subst hevb
      refine ⟨[], rfl, by cases sub <;> rfl, ?_⟩
      intro i h1; simp at h1
    | cons b sb ihb =>
      intro out za zb ha hb hout
      rcases ha with ⟨csa, hlena, heva, _⟩
      cases csa with | cons _ _ => simp at hlena | nil => ?_
      simp only [evalSlots17] at heva; subst heva
      rcases hb with ⟨csb, hlenb, hevb, hbb⟩
      cases csb with | nil => simp at hlenb | cons cb csbt => ?_
      rcases b with ⟨blo, bhi⟩
      have hb0 := hbb 0 (by simp) (by simp)
      dsimp only [List.getElem_cons_zero] at hb0
      have hsubB : slots17RefinesInt (evalSlots17 csbt) sb := by
        refine ⟨csbt, by simpa using hlenb, rfl, ?_⟩
        intro i h1 h2
        exact hbb (i + 1) (by simpa using Nat.succ_lt_succ h1) (by simpa using Nat.succ_lt_succ h2)
      have hsub0 : slots17RefinesInt 0 [] := ⟨[], rfl, rfl, fun _ h => by simp at h⟩
      cases sub
      · simp only [slots17AddAux, Bool.false_eq_true, ↓reduceIte] at hout ⊢
        split at hout
        · next hlim =>
          cases hrec : slots17AddAux false [] sb with
          | none => simp [hrec] at hout
          | some restOut =>
            simp only [hrec, Option.map_some, Option.some.injEq] at hout
            rw [← hout]
            have ⟨csr, hlenr, hevr, hbr⟩ := ihb restOut 0 (evalSlots17 csbt) hsub0 hsubB hrec
            simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add] at hevr
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hlim
            refine ⟨cb :: csr, by simp [hlenr], ?_, ?_⟩
            · simp only [evalSlots17] at hevb ⊢; rw [← hevb, hevr]; omega
            · intro i h1 h2
              cases i with
              | zero => dsimp only [List.getElem_cons_zero]; omega
              | succ j => simpa using hbr j (by simpa using h1) (by simpa using h2)
        · cases hout
      · simp only [slots17AddAux, ↓reduceIte] at hout ⊢
        split at hout
        · next hlim =>
          cases hrec : slots17AddAux true [] sb with
          | none => simp [hrec] at hout
          | some restOut =>
            simp only [hrec, Option.map_some, Option.some.injEq] at hout
            rw [← hout]
            have ⟨csr, hlenr, hevr, hbr⟩ := ihb restOut 0 (evalSlots17 csbt) hsub0 hsubB hrec
            simp only [↓reduceIte] at hevr
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hlim
            refine ⟨(-cb) :: csr, by simp [hlenr], ?_, ?_⟩
            · simp only [evalSlots17] at hevb ⊢; rw [← hevb, hevr]; exact evalSlots17_neg_step cb (evalSlots17 csbt)
            · intro i h1 h2
              cases i with
              | zero => dsimp only [List.getElem_cons_zero]; omega
              | succ j => simpa using hbr j (by simpa using h1) (by simpa using h2)
        · cases hout
  | cons a sa iha =>
    intro sb
    cases sb with
    | nil =>
      intro out za zb ha hb hout
      rcases hb with ⟨csb, hlenb, hevb, _⟩
      cases csb with | cons _ _ => simp at hlenb | nil => ?_
      simp only [evalSlots17] at hevb; subst hevb
      rcases ha with ⟨csa, hlena, heva, hba⟩
      cases csa with | nil => simp at hlena | cons ca csat => ?_
      rcases a with ⟨alo, ahi⟩
      simp only [slots17AddAux] at hout
      split at hout
      · next hlim =>
        cases hrec : slots17AddAux sub sa [] with
        | none => simp [hrec] at hout
        | some restOut =>
          simp only [hrec, Option.map_some, Option.some.injEq] at hout
          rw [← hout]
          have hsubA : slots17RefinesInt (evalSlots17 csat) sa := by
            refine ⟨csat, by simpa using hlena, rfl, ?_⟩
            intro i h1 h2
            exact hba (i + 1) (by simpa using Nat.succ_lt_succ h1) (by simpa using Nat.succ_lt_succ h2)
          have hsub0 : slots17RefinesInt 0 [] := ⟨[], rfl, rfl, fun _ h => by simp at h⟩
          have ⟨csr, hlenr, hevr, hbr⟩ := iha [] restOut (evalSlots17 csat) 0 hsubA hsub0 hrec
          have ha0 := hba 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero] at ha0
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hlim
          refine ⟨ca :: csr, by simp [hlenr], ?_, ?_⟩
          · simp only [evalSlots17] at heva ⊢
            rw [← heva, hevr]
            cases sub <;> simp
          · intro i h1 h2
            cases i with
            | zero => simp only [List.getElem_cons_zero]; exact ha0
            | succ j => simpa using hbr j (by simpa using h1) (by simpa using h2)
      · cases hout
    | cons b sb =>
      intro out za zb ha hb hout
      rcases ha with ⟨csa, hlena, heva, hba⟩
      rcases hb with ⟨csb, hlenb, hevb, hbb⟩
      cases csa with | nil => simp at hlena | cons ca csat => ?_
      cases csb with | nil => simp at hlenb | cons cb csbt => ?_
      rcases a with ⟨alo, ahi⟩
      rcases b with ⟨blo, bhi⟩
      have ha0 := hba 0 (by simp) (by simp)
      have hb0 := hbb 0 (by simp) (by simp)
      dsimp only [List.getElem_cons_zero] at ha0 hb0
      have hsubA : slots17RefinesInt (evalSlots17 csat) sa := by
        refine ⟨csat, by simpa using hlena, rfl, ?_⟩
        intro i h1 h2
        exact hba (i + 1) (by simpa using Nat.succ_lt_succ h1) (by simpa using Nat.succ_lt_succ h2)
      have hsubB : slots17RefinesInt (evalSlots17 csbt) sb := by
        refine ⟨csbt, by simpa using hlenb, rfl, ?_⟩
        intro i h1 h2
        exact hbb (i + 1) (by simpa using Nat.succ_lt_succ h1) (by simpa using Nat.succ_lt_succ h2)
      cases sub
      · simp only [slots17AddAux, Bool.false_eq_true, ↓reduceIte] at hout ⊢
        split at hout
        · next hlim =>
          cases hrec : slots17AddAux false sa sb with
          | none => simp [hrec] at hout
          | some restOut =>
            simp only [hrec, Option.map_some, Option.some.injEq] at hout
            rw [← hout]
            have ⟨csr, hlenr, hevr, hbr⟩ := iha sb restOut (evalSlots17 csat) (evalSlots17 csbt) hsubA hsubB hrec
            simp only [Bool.false_eq_true, ↓reduceIte] at hevr
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hlim
            refine ⟨(ca + cb) :: csr, by simp [hlenr], ?_, ?_⟩
            · simp only [evalSlots17] at heva hevb ⊢
              rw [← heva, ← hevb, hevr, Int.mul_add]; omega
            · intro i h1 h2
              cases i with
              | zero => dsimp only [List.getElem_cons_zero]; omega
              | succ j => simpa using hbr j (by simpa using h1) (by simpa using h2)
        · cases hout
      · simp only [slots17AddAux, ↓reduceIte] at hout ⊢
        split at hout
        · next hlim =>
          cases hrec : slots17AddAux true sa sb with
          | none => simp [hrec] at hout
          | some restOut =>
            simp only [hrec, Option.map_some, Option.some.injEq] at hout
            rw [← hout]
            have ⟨csr, hlenr, hevr, hbr⟩ := iha sb restOut (evalSlots17 csat) (evalSlots17 csbt) hsubA hsubB hrec
            simp only [↓reduceIte] at hevr
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hlim
            refine ⟨(ca - cb) :: csr, by simp [hlenr], ?_, ?_⟩
            · simp only [evalSlots17] at heva hevb ⊢
              rw [← heva, ← hevb, hevr, Int.mul_sub]; omega
            · intro i h1 h2
              cases i with
              | zero => dsimp only [List.getElem_cons_zero]; omega
              | succ j => simpa using hbr j (by simpa using h1) (by simpa using h2)
        · cases hout

/-- Complementary split-pair tag for exact `OP_SPLIT` / `OP_CAT` length conservation. -/
inductive SplitTag where
  | left  (id : Nat) (extraMin extraMax : Nat)
  | right (id : Nat) (extraMin extraMax : Nat)
  deriving DecidableEq, Repr

/-- Sound abstract CashVM stack value (mirroring `tools/stark-opcost-bounds.mjs`). -/
structure AbsVal where
  exact?     : Option ByteArray := none
  minLen     : Nat := 0
  maxLen     : Nat := 10000
  lo?        : Option Int := none
  hi?        : Option Int := none
  tailByte?  : Option UInt8 := none
  slots17?   : Option (List (Int × Int)) := none
  splitPair? : Option SplitTag := none
  deriving DecidableEq, Repr

/-- Split-pair length witness environment: maps each split ID to `(totalLen, splitPos)`. -/
def SplitEnv := Nat → Nat × Nat

/-- Refinement predicate for a `SplitTag` under `SplitEnv`. -/
def splitTagRefines (senv : SplitEnv) (v : ByteArray) : Option SplitTag → Prop
  | none => True
  | some (.left id eMin eMax) =>
    let (_, pos) := senv id
    pos + eMin ≤ v.size ∧ v.size ≤ pos + eMax
  | some (.right id eMin eMax) =>
    let (tot, pos) := senv id
    pos ≤ tot ∧ (tot - pos) + eMin ≤ v.size ∧ v.size ≤ (tot - pos) + eMax

/-- **Core Refinement Predicate (`absRefines`):**
    Concrete stack item `v : ByteArray` refines abstract value `a : AbsVal` under `senv`. -/
def absRefines (senv : SplitEnv) (v : ByteArray) (a : AbsVal) : Prop :=
  a.minLen ≤ v.size ∧
  v.size ≤ a.maxLen ∧
  (∀ bs, a.exact? = some bs → v = bs) ∧
  (∀ lo hi, a.lo? = some lo → a.hi? = some hi →
    lo ≤ decodeScriptNum v ∧ decodeScriptNum v ≤ hi) ∧
  (∀ tb, a.tailByte? = some tb → 0 < v.size ∧ byteAt v (v.size - 1) = tb) ∧
  (∀ slots, a.slots17? = some slots → slots17RefinesInt (decodeScriptNum v) slots) ∧
  splitTagRefines senv v a.splitPair?

/-- Smart constructors for `AbsVal`. -/
def absExact (bs : ByteArray) : AbsVal :=
  let num? : Option Int :=
    if bs.size ≤ 10000 && isMinimal bs then some (decodeScriptNum bs) else none
  { exact?     := some bs
    minLen     := bs.size
    maxLen     := bs.size
    lo?        := num?
    hi?        := num?
    tailByte?  := if bs.size > 0 then some (byteAt bs (bs.size - 1)) else none
    slots17?   := none
    splitPair? := none }

def absNumExact (z : Int) : AbsVal :=
  let bs := encodeScriptNum z
  { exact?     := some bs
    minLen     := bs.size
    maxLen     := bs.size
    lo?        := some z
    hi?        := some z
    tailByte?  := if bs.size > 0 then some (byteAt bs (bs.size - 1)) else none
    slots17?   := none
    splitPair? := none }

def absNumInterval (lo hi : Int) (s17 : Option (List (Int × Int)) := none) : AbsVal :=
  if lo == hi then absNumExact lo
  else
    { exact?     := none
      minLen     := intervalMinLen lo hi
      maxLen     := intervalMaxLen lo hi
      lo?        := some lo
      hi?        := some hi
      tailByte?  := none
      slots17?   := s17
      splitPair? := none }

def absSymBytes (minL maxL : Nat) (tb : Option UInt8 := none) : AbsVal :=
  { exact?     := none
    minLen     := minL
    maxLen     := maxL
    lo?        := none
    hi?        := none
    tailByte?  := if minL ≥ 1 then tb else none
    slots17?   := none
    splitPair? := none }

/-- Canonical Goldilocks `< pGoldilocks` field element (`[0, pGoldilocks - 1]`, `0..9 B`). -/
def absGoldilocksFp : AbsVal :=
  absNumInterval 0 (pGoldilocks - 1)

/-- Tighten an abstract value using a verified `0 ≤ v < pGoldilocks` check (`OP_DUP <P> OP_LESSTHAN OP_VERIFY`). -/
def absRefineLtP (a : AbsVal) : AbsVal :=
  let (lo, hi) :=
    match a.lo?, a.hi? with
    | some l, some h => (max 0 l, min (pGoldilocks - 1) h)
    | _, _ => (0, pGoldilocks - 1)
  if lo ≤ hi then
    { exact?     := a.exact?
      minLen     := a.minLen
      maxLen     := min a.maxLen (intervalMaxLen lo hi)
      lo?        := some lo
      hi?        := some hi
      tailByte?  := a.tailByte?
      slots17?   := a.slots17?
      splitPair? := a.splitPair? }
  else a

/-- Extract a sound numeric interval `[lo, hi]` for any `AbsVal`. -/
def absToNumInterval (a : AbsVal) : Int × Int :=
  match a.lo?, a.hi? with
  | some lo, some hi => (lo, hi)
  | _, _ =>
    match a.exact? with
    | some bs => let z := decodeScriptNum bs; (z, z)
    | none =>
      if a.maxLen == 0 then (0, 0)
      else if a.tailByte? == some 0x00 && a.minLen == a.maxLen then
        (0, maxUnsignedOfBytes a.maxLen)
      else
        let m := maxAbsOfBytes a.maxLen
        (-m, m)

/-- Sound join of two `AbsVal`s (used at `OP_IF`/`OP_ELSE` merges and symbolic `OP_PICK`/`OP_ROLL`). -/
def absJoin (a b : AbsVal) : AbsVal :=
  match a.exact?, b.exact? with
  | some bs1, some bs2 =>
    if bs1 == bs2 then absExact bs1
    else
      let (lo?, hi?) :=
        match a.lo?, a.hi?, b.lo?, b.hi? with
        | some al, some ah, some bl, some bh => (some (min al bl), some (max ah bh))
        | _, _, _, _ => (none, none)
      let minL := min a.minLen b.minLen
      let maxL := max a.maxLen b.maxLen
      let tb := if minL ≥ 1 && a.tailByte?.isSome && a.tailByte? == b.tailByte? then a.tailByte? else none
      { exact? := none, minLen := minL, maxLen := maxL, lo? := lo?, hi? := hi?, tailByte? := tb }
  | _, _ =>
    let (lo?, hi?) :=
      match a.lo?, a.hi?, b.lo?, b.hi? with
      | some al, some ah, some bl, some bh => (some (min al bl), some (max ah bh))
      | _, _, _, _ => (none, none)
    let minL := min a.minLen b.minLen
    let maxL := max a.maxLen b.maxLen
    let tb := if minL ≥ 1 && a.tailByte?.isSome && a.tailByte? == b.tailByte? then a.tailByte? else none
    { exact? := none, minLen := minL, maxLen := maxL, lo? := lo?, hi? := hi?, tailByte? := tb }

/-- Abstract truthiness check (`some true`, `some false`, or `none` = symbolic). -/
def absTruthy (a : AbsVal) : Option Bool :=
  match a.exact? with
  | some bs => some (toBool bs)
  | none =>
    if a.maxLen == 0 then some false else none

/-! ### Soundness Lemmas for `AbsVal` Operations -/

theorem absRefines_exact (senv : SplitEnv) (bs : ByteArray) :
    absRefines senv bs (absExact bs) := by
  unfold absRefines absExact
  refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, ?_, ?_, ?_, trivial⟩
  · intro bs' h; injection h
  · intro lo hi hlo hhi
    dsimp only at hlo hhi
    split at hlo <;> simp_all
  · intro tb htb
    dsimp only at htb
    split at htb
    · next hpos => injection htb with h'; exact ⟨hpos, h'⟩
    · simp at htb
  · intro slots hs; simp at hs

theorem absRefines_numExact (senv : SplitEnv) (z : Int) :
    absRefines senv (encodeScriptNum z) (absNumExact z) := by
  unfold absRefines absNumExact
  refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, ?_, ?_, ?_, trivial⟩
  · intro bs h; injection h
  · intro lo hi hlo hhi
    injection hlo with h1; injection hhi with h2
    rw [← h1, ← h2, decode_encode_id]
    exact ⟨Int.le_refl _, Int.le_refl _⟩
  · intro tb htb
    dsimp only at htb
    split at htb
    · next hpos => injection htb with h'; exact ⟨hpos, h'⟩
    · simp at htb
  · intro slots hs; simp at hs

theorem absRefines_numInterval (senv : SplitEnv) {lo z hi : Int}
    (hlo : lo ≤ z) (hhi : z ≤ hi) :
    absRefines senv (encodeScriptNum z) (absNumInterval lo hi none) := by
  unfold absNumInterval
  split
  · next heq =>
    have h1 : lo = hi := eq_of_beq heq
    have hz : z = lo := by omega
    rw [hz]; exact absRefines_numExact senv lo
  · unfold absRefines
    refine ⟨intervalMinLen_le_vmNumByteLen hlo hhi, vmNumByteLen_le_intervalMaxLen hlo hhi,
      by intro _ h; simp at h, ?_, by intro _ h; simp at h, by intro _ h; simp at h, trivial⟩
    intro lo' hi' h1 h2
    injection h1 with h1'; injection h2 with h2'
    rw [← h1', ← h2', decode_encode_id]
    exact ⟨hlo, hhi⟩

theorem absRefines_symBytes (senv : SplitEnv) {v : ByteArray} {minL maxL : Nat}
    (hmin : minL ≤ v.size) (hmax : v.size ≤ maxL) :
    absRefines senv v (absSymBytes minL maxL none) := by
  unfold absRefines absSymBytes
  refine ⟨hmin, hmax, by intro _ h; simp at h, by intro _ _ h; simp at h, ?_, by intro _ h; simp at h, trivial⟩
  intro tb htb
  dsimp only at htb
  split at htb <;> simp at htb

private def absJoinFallback (a b : AbsVal) : AbsVal :=
  let (lo?, hi?) :=
    match a.lo?, a.hi?, b.lo?, b.hi? with
    | some al, some ah, some bl, some bh => (some (min al bl), some (max ah bh))
    | _, _, _, _ => (none, none)
  let minL := min a.minLen b.minLen
  let maxL := max a.maxLen b.maxLen
  let tb := if minL ≥ 1 && a.tailByte?.isSome && a.tailByte? == b.tailByte? then a.tailByte? else none
  { exact? := none, minLen := minL, maxLen := maxL, lo? := lo?, hi? := hi?, tailByte? := tb }

private theorem absJoinFallback_left {senv : SplitEnv} {v : ByteArray} {a b : AbsVal}
    (h : absRefines senv v a) : absRefines senv v (absJoinFallback a b) := by
  rcases h with ⟨hmin, hmax, _, hnum, htb, _, _⟩
  unfold absRefines absJoinFallback
  refine ⟨Nat.le_trans (Nat.min_le_left _ _) hmin, Nat.le_trans hmax (Nat.le_max_left _ _),
    by intro _ hc; simp at hc, ?_, ?_, by intro _ hs; simp at hs, trivial⟩
  · intro lo hi hlo hhi
    cases ha1 : a.lo? <;> cases ha2 : a.hi? <;> cases hb1 : b.lo? <;> cases hb2 : b.hi? <;>
      simp [ha1, ha2, hb1, hb2] at hlo hhi
    have ⟨h1, h2⟩ := hnum _ _ ha1 ha2
    subst hlo; subst hhi
    omega
  · intro tb htb'
    dsimp only at htb'
    split at htb'
    · exact htb tb htb'
    · simp at htb'

private theorem absJoinFallback_right {senv : SplitEnv} {v : ByteArray} {a b : AbsVal}
    (h : absRefines senv v b) : absRefines senv v (absJoinFallback a b) := by
  rcases h with ⟨hmin, hmax, _, hnum, htb, _, _⟩
  unfold absRefines absJoinFallback
  refine ⟨Nat.le_trans (Nat.min_le_right _ _) hmin, Nat.le_trans hmax (Nat.le_max_right _ _),
    by intro _ hc; simp at hc, ?_, ?_, by intro _ hs; simp at hs, trivial⟩
  · intro lo hi hlo hhi
    cases ha1 : a.lo? <;> cases ha2 : a.hi? <;> cases hb1 : b.lo? <;> cases hb2 : b.hi? <;>
      simp [ha1, ha2, hb1, hb2] at hlo hhi
    have ⟨h1, h2⟩ := hnum _ _ hb1 hb2
    subst hlo; subst hhi
    omega
  · intro tb htb'
    dsimp only at htb'
    split at htb'
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rw [hcond.2] at htb'
      exact htb tb htb'
    · simp at htb'

theorem absRefines_join_left {senv : SplitEnv} {v : ByteArray} {a b : AbsVal}
    (h : absRefines senv v a) : absRefines senv v (absJoin a b) := by
  unfold absJoin
  cases ha : a.exact? with
  | none => exact absJoinFallback_left h
  | some bs1 =>
    cases hb : b.exact? with
    | none => exact absJoinFallback_left h
    | some bs2 =>
      dsimp only
      split
      · have hv : v = bs1 := h.2.2.1 bs1 ha
        rw [hv]; exact absRefines_exact senv bs1
      · exact absJoinFallback_left h

theorem absRefines_join_right {senv : SplitEnv} {v : ByteArray} {a b : AbsVal}
    (h : absRefines senv v b) : absRefines senv v (absJoin a b) := by
  unfold absJoin
  cases ha : a.exact? with
  | none => exact absJoinFallback_right h
  | some bs1 =>
    cases hb : b.exact? with
    | none => exact absJoinFallback_right h
    | some bs2 =>
      dsimp only
      split
      · next heq =>
        have h12 : bs1 = bs2 := eq_of_beq heq
        have hv : v = bs2 := h.2.2.1 bs2 hb
        rw [hv, ← h12]; exact absRefines_exact senv bs1
      · exact absJoinFallback_right h

/-- Soundness of `< pGoldilocks` canonical Goldilocks interval tightening (`absRefineLtP`). -/
theorem absRefines_refineLtP {senv : SplitEnv} {v : ByteArray} {a : AbsVal}
    (h : absRefines senv v a) (hminEnc : v = encodeScriptNum (decodeScriptNum v))
    (hnn : 0 ≤ decodeScriptNum v) (hlt : decodeScriptNum v < pGoldilocks) :
    absRefines senv v (absRefineLtP a) := by
  unfold absRefineLtP
  rcases h with ⟨hmin, hmax, hex, hnum, htb, hs17, hsp⟩
  have hle0 : (0 : Int) ≤ pGoldilocks - 1 := by decide
  cases ha1 : a.lo? with
  | none =>
    simp only [hle0, ↓reduceIte]
    refine ⟨hmin, Nat.le_min.mpr ⟨hmax, ?_⟩, hex, ?_, htb, hs17, hsp⟩
    · rw [hminEnc]; exact vmNumByteLen_le_intervalMaxLen hnn (by omega)
    · intro lo' hi' h1 h2; injection h1 with h1'; injection h2 with h2'
      rw [← h1', ← h2']; omega
  | some l =>
    cases ha2 : a.hi? with
    | none =>
      simp only [hle0, ↓reduceIte]
      refine ⟨hmin, Nat.le_min.mpr ⟨hmax, ?_⟩, hex, ?_, htb, hs17, hsp⟩
      · rw [hminEnc]; exact vmNumByteLen_le_intervalMaxLen hnn (by omega)
      · intro lo' hi' h1 h2; injection h1 with h1'; injection h2 with h2'
        rw [← h1', ← h2']; omega
    | some hi' =>
      have ⟨h1, h2⟩ := hnum l hi' ha1 ha2
      have hloV : max 0 l ≤ decodeScriptNum v := by omega
      have hhiV : decodeScriptNum v ≤ min (pGoldilocks - 1) hi' := by omega
      have hle : max 0 l ≤ min (pGoldilocks - 1) hi' := Int.le_trans hloV hhiV
      simp only [hle, ↓reduceIte]
      refine ⟨hmin, Nat.le_min.mpr ⟨hmax, ?_⟩, hex, ?_, htb, hs17, hsp⟩
      · rw [hminEnc]; exact vmNumByteLen_le_intervalMaxLen hloV hhiV
      · intro lo0 hi0 h01 h02; injection h01 with e1; injection h02 with e2
        rw [← e1, ← e2]; exact ⟨hloV, hhiV⟩

/-- Soundness of `absToNumInterval`: every concrete value `v` refining `a` has `decodeScriptNum v ∈ [lo, hi]`. -/
theorem absToNumInterval_sound {senv : SplitEnv} {v : ByteArray} {a : AbsVal}
    (h : absRefines senv v a) :
    (absToNumInterval a).1 ≤ decodeScriptNum v ∧ decodeScriptNum v ≤ (absToNumInterval a).2 := by
  have hfallback :
      let p :=
        match a.exact? with
        | some bs => (decodeScriptNum bs, decodeScriptNum bs)
        | none =>
          if a.maxLen == 0 then (0, 0)
          else if a.tailByte? == some 0x00 && a.minLen == a.maxLen then
            (0, maxUnsignedOfBytes a.maxLen)
          else
            (-(maxAbsOfBytes a.maxLen), maxAbsOfBytes a.maxLen)
      p.1 ≤ decodeScriptNum v ∧ decodeScriptNum v ≤ p.2 := by
    rcases h with ⟨hmin, hmax, hex, _, htb, _, _⟩
    cases he : a.exact? with
    | some bs => rw [hex bs he]; exact ⟨Int.le_refl _, Int.le_refl _⟩
    | none =>
      dsimp only
      split
      · next hz =>
        have h0 : a.maxLen = 0 := eq_of_beq hz
        have hv0 : v.size = 0 := by omega
        have ⟨h1, h2⟩ := decodeScriptNum_abs_le v
        rw [hv0] at h1 h2; simp [maxAbsOfBytes] at h1 h2; exact ⟨h1, h2⟩
      · split
        · next hu =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hu
          have hpos : 0 < v.size := (htb 0x00 hu.1).1
          have htail : byteAt v (v.size - 1) = 0x00 := (htb 0x00 hu.1).2
          have heq : v.size = a.maxLen := by omega
          have ⟨h1, h2⟩ := decodeScriptNum_tail_zero hpos htail
          rw [heq] at h2; exact ⟨h1, h2⟩
        · have ⟨h1, h2⟩ := decodeScriptNum_abs_le v
          have hm := maxAbsOfBytes_mono hmax
          omega
  unfold absToNumInterval
  cases hlo : a.lo? with
  | none => exact hfallback
  | some lo =>
    cases hhi : a.hi? with
    | none => exact hfallback
    | some hi => exact h.2.2.2.1 lo hi hlo hhi

theorem absTruthy_sound {senv : SplitEnv} {v : ByteArray} {a : AbsVal} {b : Bool}
    (h : absRefines senv v a) (ht : absTruthy a = some b) :
    toBool v = b := by
  unfold absTruthy at ht
  cases he : a.exact? with
  | some bs =>
    simp only [he, Option.some.injEq] at ht
    rw [h.2.2.1 bs he, ht]
  | none =>
    simp only [he] at ht
    split at ht
    · next hz =>
      injection ht with hb
      have h0 : a.maxLen = 0 := eq_of_beq hz
      have hv0 : v.size = 0 := by have := h.2.1; omega
      have hnil : v.data.toList = [] := by
        cases hl : v.data.toList with
        | nil => rfl
        | cons _ _ =>
          have : v.data.toList.length = v.size := by simp
          rw [hl] at this; simp at this; omega
      unfold toBool
      rw [hnil, ← hb]
      rfl
    · cases ht

/-! ## Section 3: Sound Abstract Cost Interpreter (`AbsState`, `absStepActive`, `absRun`) -/

/-- Abstract transaction environment bounding introspection results across ALL valid transactions. -/
structure AbsTxEnv where
  inputIndex      : Nat := 0
  txVersion       : Int := 2
  inputCount      : Nat := 1
  outputCountMin  : Nat := 1
  outputCountMax  : Nat := 1
  locktimeMax     : Nat := 0
  activeCodeLen   : Nat := 10000
  utxoValMaxLen   : Nat := 8
  utxoLockMaxLen  : Nat := 10000
  inputLens       : List (Nat × Nat) := []
  inputSeqMaxLen  : Nat := 5
  outValMaxLen    : Nat := 8
  outLockMaxLen   : Nat := 10000
  tokCatMaxLen    : Nat := 33
  tokComMaxLen    : Nat := 128
  tokAmtMaxLen    : Nat := 8
  deriving Repr

/-- Predicate: concrete `(tx, inputIndex)` matches abstract environment `env`. -/
def txMatchesEnv (tx : Tx) (inputIndex : Nat) (env : AbsTxEnv) : Prop :=
  inputIndex = env.inputIndex ∧
  tx.version = env.txVersion ∧
  tx.inputs.size = env.inputCount ∧
  env.outputCountMin ≤ tx.outputs.size ∧ tx.outputs.size ≤ env.outputCountMax ∧
  tx.locktime ≤ env.locktimeMax ∧
  (∀ i (hi : i < tx.sourceOutputs.size),
    (encodeScriptNum (tx.sourceOutputs[i]'hi).valueSatoshis).size ≤ env.utxoValMaxLen ∧
    (tx.sourceOutputs[i]'hi).lockingBytecode.size ≤ env.utxoLockMaxLen ∧
    (encodeTokenCategory (tx.sourceOutputs[i]'hi).token).size ≤ env.tokCatMaxLen ∧
    (encodeTokenCommitment (tx.sourceOutputs[i]'hi).token).size ≤ env.tokComMaxLen ∧
    (encodeTokenAmount (tx.sourceOutputs[i]'hi).token).size ≤ env.tokAmtMaxLen) ∧
  (∀ i (hi : i < tx.inputs.size),
    (tx.inputs[i]'hi).unlockingBytecode.size ≤ 10000 ∧
    (match env.inputLens[i]? with
     | some (lo, hiL) => lo ≤ (tx.inputs[i]'hi).unlockingBytecode.size ∧ (tx.inputs[i]'hi).unlockingBytecode.size ≤ hiL
     | none => (tx.inputs[i]'hi).unlockingBytecode.size ≤ 10000) ∧
    (tx.inputs[i]'hi).outpointTxHash.size ≤ 32 ∧
    (encodeScriptNum (Int.ofNat (tx.inputs[i]'hi).outpointIndex)).size ≤ 5 ∧
    (encodeScriptNum (Int.ofNat (tx.inputs[i]'hi).sequenceNumber)).size ≤ env.inputSeqMaxLen) ∧
  (∀ i (hi : i < tx.outputs.size),
    (encodeScriptNum (tx.outputs[i]'hi).valueSatoshis).size ≤ env.outValMaxLen ∧
    (tx.outputs[i]'hi).lockingBytecode.size ≤ env.outLockMaxLen ∧
    (encodeTokenCategory (tx.outputs[i]'hi).token).size ≤ env.tokCatMaxLen ∧
    (encodeTokenCommitment (tx.outputs[i]'hi).token).size ≤ env.tokComMaxLen ∧
    (encodeTokenAmount (tx.outputs[i]'hi).token).size ≤ env.tokAmtMaxLen)

/-- Pointwise list refinement. -/
def listRefines (senv : SplitEnv) : List ByteArray → List AbsVal → Prop
  | [], [] => True
  | v :: vs, a :: as => absRefines senv v a ∧ listRefines senv vs as
  | _, _ => False

theorem listRefines_length {senv : SplitEnv} :
    ∀ {vs : List ByteArray} {as : List AbsVal}, listRefines senv vs as → vs.length = as.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, hr⟩ => congrArg Nat.succ (listRefines_length hr)
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

theorem listRefines_getElem? {senv : SplitEnv} :
    ∀ {vs : List ByteArray} {as : List AbsVal} {i : Nat} {v : ByteArray} {a : AbsVal},
      listRefines senv vs as → vs[i]? = some v → as[i]? = some a → absRefines senv v a
  | [], [], _, _, _, _, hv, _ => by simp at hv
  | v0 :: vs, a0 :: as, 0, v, a, ⟨h0, _⟩, hv, ha => by
    simp at hv ha; subst hv; subst ha; exact h0
  | _ :: vs, _ :: as, i + 1, v, a, ⟨_, hr⟩, hv, ha =>
    listRefines_getElem? hr (by simpa using hv) (by simpa using ha)
  | [], _ :: _, _, _, _, h, _, _ => False.elim h
  | _ :: _, [], _, _, _, h, _, _ => False.elim h

/-- Abstract VM state for interval + `slots17` + cost upper-bound interpretation. -/
structure AbsState where
  stack    : List AbsVal := []
  altStack : List AbsVal := []
  fnTable  : List (ByteArray × ByteArray) := []
  metrics  : VmMetrics := 0
  deriving Repr

/-- State-level refinement invariant connecting concrete `(st, m)` to abstract `ast`. -/
def absStateRefines (env : AbsTxEnv) (senv : SplitEnv) (st : VmState) (ast : AbsState) (m : VmMetrics) : Prop :=
  OkCfg st.cfg ∧
  st.cfg.maxStackItemLength = 10000 ∧
  txMatchesEnv st.tx st.inputIndex env ∧
  (∀ k, (encodeBytecode (st.ops.extract k st.ops.size)).size ≤ env.activeCodeLen) ∧
  listRefines senv st.stack ast.stack ∧
  listRefines senv st.altStack ast.altStack ∧
  st.fnTable = ast.fnTable ∧
  m ≤ ast.metrics

/-- Pointwise join of two `AbsVal` lists of equal length. -/
def joinAbsList : List AbsVal → List AbsVal → Option (List AbsVal)
  | [], [] => some []
  | a :: as, b :: bs => (joinAbsList as bs).map (absJoin a b :: ·)
  | _, _ => none

/-- Join two abstract states at an `OP_IF`/`OP_ELSE`/`OP_ENDIF` merge point. -/
def absStateJoin (s1 s2 : AbsState) : Option AbsState :=
  if s1.fnTable == s2.fnTable then
    match joinAbsList s1.stack s2.stack, joinAbsList s1.altStack s2.altStack with
    | some stk, some alt =>
      some { stack := stk, altStack := alt, fnTable := s1.fnTable, metrics := maxMetrics s1.metrics s2.metrics }
    | _, _ => none
  else none

theorem joinAbsList_sound_left {senv : SplitEnv} :
    ∀ {vs : List ByteArray} {as bs out : List AbsVal},
      listRefines senv vs as → joinAbsList as bs = some out → listRefines senv vs out
  | [], [], [], out, _, hout => by
    injection hout with h; subst h; trivial
  | v :: vs, a :: as, b :: bs, out, ⟨h0, hr⟩, hout => by
    simp only [joinAbsList] at hout
    cases hrec : joinAbsList as bs with
    | none => simp [hrec] at hout
    | some rout =>
      simp only [hrec, Option.map_some, Option.some.injEq] at hout
      subst hout
      exact ⟨absRefines_join_left h0, joinAbsList_sound_left hr hrec⟩
  | [], _ :: _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, h, _ => False.elim h
  | _ :: _, _ :: _, [], _, _, hout => by simp [joinAbsList] at hout
  | [], [], _ :: _, _, _, hout => by simp [joinAbsList] at hout

theorem joinAbsList_sound_right {senv : SplitEnv} :
    ∀ {vs : List ByteArray} {as bs out : List AbsVal},
      listRefines senv vs bs → joinAbsList as bs = some out → listRefines senv vs out
  | [], [], [], out, _, hout => by
    injection hout with h; subst h; trivial
  | v :: vs, a :: as, b :: bs, out, ⟨h0, hr⟩, hout => by
    simp only [joinAbsList] at hout
    cases hrec : joinAbsList as bs with
    | none => simp [hrec] at hout
    | some rout =>
      simp only [hrec, Option.map_some, Option.some.injEq] at hout
      subst hout
      exact ⟨absRefines_join_right h0, joinAbsList_sound_right hr hrec⟩
  | [], _, _ :: _, _, h, _ => False.elim h
  | _ :: _, _, [], _, h, _ => False.elim h
  | _ :: _, [], _ :: _, _, _, hout => by simp [joinAbsList] at hout
  | [], _ :: _, [], _, _, hout => by simp [joinAbsList] at hout

theorem absStateJoin_sound_left {env : AbsTxEnv} {senv : SplitEnv} {st : VmState}
    {s1 s2 out : AbsState} {m : VmMetrics}
    (h1 : absStateRefines env senv st s1 m) (hj : absStateJoin s1 s2 = some out) :
    absStateRefines env senv st out m := by
  unfold absStateJoin at hj
  split at hj
  · cases hs : joinAbsList s1.stack s2.stack with
    | none => simp [hs] at hj
    | some stk =>
      cases ha : joinAbsList s1.altStack s2.altStack with
      | none => simp [hs, ha] at hj
      | some alt =>
        simp only [hs, ha, Option.some.injEq] at hj; subst hj
        rcases h1 with ⟨hcfg, hmax10k, htx, hac, hstk, halt, hfn, hm⟩
        exact ⟨hcfg, hmax10k, htx, hac, joinAbsList_sound_left hstk hs, joinAbsList_sound_left halt ha, hfn,
          VmMetrics.le_trans hm (le_maxMetrics_left _ _)⟩
  · cases hj

theorem absStateJoin_sound_right {env : AbsTxEnv} {senv : SplitEnv} {st : VmState}
    {s1 s2 out : AbsState} {m : VmMetrics}
    (h2 : absStateRefines env senv st s2 m) (hj : absStateJoin s1 s2 = some out) :
    absStateRefines env senv st out m := by
  unfold absStateJoin at hj
  split at hj
  · next hfnEq =>
    have hfn12 : s1.fnTable = s2.fnTable := eq_of_beq hfnEq
    cases hs : joinAbsList s1.stack s2.stack with
    | none => simp [hs] at hj
    | some stk =>
      cases ha : joinAbsList s1.altStack s2.altStack with
      | none => simp [hs, ha] at hj
      | some alt =>
        simp only [hs, ha, Option.some.injEq] at hj; subst hj
        rcases h2 with ⟨hcfg, hmax10k, htx, hac, hstk, halt, hfn, hm⟩
        exact ⟨hcfg, hmax10k, htx, hac, joinAbsList_sound_right hstk hs, joinAbsList_sound_right halt ha,
          hfn.trans hfn12.symm, VmMetrics.le_trans hm (le_maxMetrics_right _ _)⟩
  · cases hj

/-- Helper: join `rest[d]` for `d ∈ [lo, hi]` (for symbolic `OP_PICK`). -/
def joinRangePick (rest : List AbsVal) (lo hi : Nat) : Option AbsVal :=
  if lo > hi then none
  else
    let rec go (d : Nat) (acc : Option AbsVal) : Option AbsVal :=
      match rest[d]? with
      | none => acc
      | some a =>
        let acc' := match acc with | none => some a | some cur => some (absJoin cur a)
        if d ≥ hi then acc' else go (d + 1) acc'
      termination_by hi + 1 - d
    go lo none

/-- Helper: roll-top-slice join for symbolic `OP_ROLL` over `d ∈ [lo, hi]`. -/
def symRollStep (rest : List AbsVal) (lo hi : Nat) : Option (List AbsVal × Nat) :=
  if lo > hi || hi ≥ rest.length then none
  else
    let rec go (d : Nat) (accStk : Option (List AbsVal)) (maxPush : Nat) : Option (List AbsVal × Nat) :=
      match removeAt d rest with
      | none => none
      | some (item, r') =>
        let cand := item :: r'
        let mp := max maxPush (item.maxLen + d)
        let nextAcc := match accStk with
          | none => some cand
          | some cur => joinAbsList cur cand
        if d ≥ hi then nextAcc.map (·, mp)
        else go (d + 1) nextAcc mp
      termination_by hi + 1 - d
    go lo none 0

/-- Helper: clamp interval `[lo, hi]` to `Nat` range `[max 0 lo, min hiBound hi]`. -/
def clampNatRange (lo hi : Int) (hiBound : Nat) : Nat × Nat :=
  let loN := if lo < 0 then 0 else lo.toNat
  let hiN := if hi < 0 then 0 else min hiBound hi.toNat
  (loN, hiN)

/-- Check if an opcode is a control-flow instruction (`IF/NOTIF/ELSE/ENDIF/BEGIN/UNTIL`). -/
def isControlFlowOp : Opcode → Bool
  | .opIf | .opNotIf | .opElse | .opEndIf | .opBegin | .opUntil => true
  | _ => false

/-- Core abstract step transition `(newStack, newAltStack, newFnTable, extraMetrics)` for active non-control-flow ops. -/
def absStepActiveDelta (env : AbsTxEnv) (ast : AbsState) (op : Opcode) :
    Option (List AbsVal × List AbsVal × List (ByteArray × ByteArray) × VmMetrics) :=
  let ret (stk : List AbsVal) (alt : List AbsVal := ast.altStack)
      (fn : List (ByteArray × ByteArray) := ast.fnTable) (d : VmMetrics := 0) :=
    some (stk, alt, fn, d)
  match op with
  | .push _ data => ret (absExact data :: ast.stack) (d := { pushBytes := data.size })
  | .op1Negate => ret (absNumExact (-1) :: ast.stack) (d := { pushBytes := 1 })
  | .opSmallInt n =>
    let a := absNumExact (Int.ofNat n)
    ret (a :: ast.stack) (d := { pushBytes := a.maxLen })
  | .opNop => ret ast.stack
  | .opVerify =>
    match ast.stack with | _ :: rest => ret rest | [] => none
  | .opReturn => none
  | .opToAltStack =>
    match ast.stack with | top :: rest => ret rest (alt := top :: ast.altStack) | [] => none
  | .opFromAltStack =>
    match ast.altStack with | top :: rest => ret (top :: ast.stack) (alt := rest) (d := { pushBytes := top.maxLen }) | [] => none
  | .op2Drop =>
    match ast.stack with | _ :: _ :: rest => ret rest | _ => none
  | .op2Dup =>
    match ast.stack with | b :: a :: rest => ret (b :: a :: b :: a :: rest) (d := { pushBytes := a.maxLen + b.maxLen }) | _ => none
  | .op3Dup =>
    match ast.stack with | c :: b :: a :: rest => ret (c :: b :: a :: c :: b :: a :: rest) (d := { pushBytes := a.maxLen + b.maxLen + c.maxLen }) | _ => none
  | .op2Over =>
    match ast.stack with | d :: c :: b :: a :: rest => ret (b :: a :: d :: c :: b :: a :: rest) (d := { pushBytes := a.maxLen + b.maxLen }) | _ => none
  | .op2Rot =>
    match ast.stack with | f :: e :: d :: c :: b :: a :: rest => ret (b :: a :: f :: e :: d :: c :: rest) (d := { pushBytes := a.maxLen + b.maxLen }) | _ => none
  | .op2Swap =>
    match ast.stack with | d :: c :: b :: a :: rest => ret (b :: a :: d :: c :: rest) | _ => none
  | .opIfDup =>
    match ast.stack with
    | top :: rest =>
      match absTruthy top with
      | some true => ret (top :: top :: rest) (d := { pushBytes := top.maxLen })
      | some false => ret (top :: rest)
      | none => none
    | [] => none
  | .opDepth =>
    let a := absNumExact (Int.ofNat ast.stack.length)
    ret (a :: ast.stack) (d := { pushBytes := a.maxLen })
  | .opDrop =>
    match ast.stack with | _ :: rest => ret rest | [] => none
  | .opDup =>
    match ast.stack with | top :: rest => ret (top :: top :: rest) (d := { pushBytes := top.maxLen }) | [] => none
  | .opNip =>
    match ast.stack with | b :: _ :: rest => ret (b :: rest) | _ => none
  | .opOver =>
    match ast.stack with | b :: a :: rest => ret (a :: b :: a :: rest) (d := { pushBytes := a.maxLen }) | _ => none
  | .opPick =>
    match ast.stack with
    | idxA :: rest =>
      let (dlo, dhi) := absToNumInterval idxA
      if rest.length == 0 || dhi < 0 then none
      else
        let (lo, hi) := clampNatRange dlo dhi (rest.length - 1)
        match joinRangePick rest lo hi with
        | some joined => ret (joined :: rest) (d := { pushBytes := joined.maxLen })
        | none => none
    | [] => none
  | .opRoll =>
    match ast.stack with
    | idxA :: rest =>
      let (dlo, dhi) := absToNumInterval idxA
      if rest.length == 0 || dhi < 0 then none
      else
        let (lo, hi) := clampNatRange dlo dhi (rest.length - 1)
        match symRollStep rest lo hi with
        | some (stk', mp) => ret stk' (d := { pushBytes := mp })
        | none => none
    | [] => none
  | .opRot =>
    match ast.stack with | c :: b :: a :: rest => ret (a :: c :: b :: rest) | _ => none
  | .opSwap =>
    match ast.stack with | b :: a :: rest => ret (a :: b :: rest) | _ => none
  | .opTuck =>
    match ast.stack with | b :: a :: rest => ret (b :: a :: b :: rest) (d := { pushBytes := b.maxLen }) | _ => none
  | .opCat =>
    match ast.stack with
    | b :: a :: rest =>
      let res :=
        match a.exact?, b.exact? with
        | some ba, some bb => absExact (ba ++ bb)
        | _, _ =>
          let tb := if b.minLen ≥ 1 then b.tailByte? else if b.maxLen == 0 then a.tailByte? else none
          absSymBytes (a.minLen + b.minLen) (min 10000 (a.maxLen + b.maxLen)) tb
      ret (res :: rest) (d := { pushBytes := res.maxLen })
    | _ => none
  | .opSplit =>
    match ast.stack with
    | idxA :: item :: rest =>
      let (ilo, ihi) := absToNumInterval idxA
      if ihi < 0 then none
      else
        let (lo, hi) := clampNatRange ilo ihi item.maxLen
        if lo > hi then none
        else
          let (left, right) :=
            if lo == hi then
              match item.exact? with
              | some bs => (absExact (bs.extract 0 lo), absExact (bs.extract lo bs.size))
              | none => (absSymBytes lo lo none, absSymBytes (item.minLen - lo) (item.maxLen - lo) item.tailByte?)
            else
              (absSymBytes lo hi none, absSymBytes (item.minLen - hi) (item.maxLen - lo) item.tailByte?)
          ret (right :: left :: rest) (d := { pushBytes := item.maxLen })
    | _ => none
  | .opNum2Bin =>
    match ast.stack with
    | lenA :: valA :: rest =>
      let (llo, lhi) := absToNumInterval lenA
      if lhi < 0 then none
      else
        let (lo, hi) := clampNatRange llo lhi 10000
        if lo > hi then none
        else
          let res :=
            if lo == hi then
              match valA.exact? with
              | some bs =>
                match padScriptNum (encodeScriptNum (decodeScriptNum bs)) lo with
                | some padded => absExact padded
                | none => absSymBytes lo lo none
              | none =>
                let (vlo, vhi) := absToNumInterval valA
                let tb := if lo ≥ 1 && 0 ≤ vlo && vhi < Int.ofNat (2 ^ (8 * (lo - 1))) then some 0x00 else none
                absSymBytes lo lo tb
            else absSymBytes lo hi none
          ret (res :: rest) (d := { pushBytes := hi })
    | _ => none
  | .opBin2Num =>
    match ast.stack with
    | a :: rest =>
      let res := match a.exact? with
        | some bs => absNumExact (decodeScriptNum bs)
        | none => let (lo, hi) := absToNumInterval a; absNumInterval lo hi
      ret (res :: rest) (d := { pushBytes := res.maxLen })
    | [] => none
  | .opSize =>
    match ast.stack with
    | top :: rest =>
      let sz := absNumInterval (Int.ofNat top.minLen) (Int.ofNat top.maxLen)
      ret (sz :: top :: rest) (d := { pushBytes := sz.maxLen })
    | [] => none
  | .opReverseBytes =>
    match ast.stack with
    | top :: rest =>
      let res := match top.exact? with | some bs => absExact (reverseBytes bs) | none => absSymBytes top.minLen top.maxLen none
      ret (res :: rest) (d := { pushBytes := top.maxLen })
    | [] => none
  | .opInvert =>
    match ast.stack with
    | top :: rest =>
      let res := match top.exact? with | some bs => absExact (invertBytes bs) | none => absSymBytes top.minLen top.maxLen none
      ret (res :: rest) (d := { pushBytes := top.maxLen })
    | [] => none
  | .opAnd | .opOr | .opXor =>
    match ast.stack with
    | b :: a :: rest =>
      let minL := max a.minLen b.minLen
      let maxL := min a.maxLen b.maxLen
      ret (absSymBytes minL maxL none :: rest) (d := { pushBytes := maxL })
    | _ => none
  | .opEqual =>
    match ast.stack with
    | b :: a :: rest =>
      let res := match a.exact?, b.exact? with
        | some ba, some bb => absNumExact (if ba == bb then 1 else 0)
        | _, _ => absNumInterval 0 1
      ret (res :: rest) (d := { pushBytes := res.maxLen })
    | _ => none
  | .opEqualVerify =>
    match ast.stack with | _ :: _ :: rest => ret rest (d := { pushBytes := 1 }) | _ => none
  | .opLShiftNum =>
    match ast.stack with
    | sA :: vA :: rest =>
      let (slo, shi) := absToNumInterval sA
      let (vlo, vhi) := absToNumInterval vA
      if shi < 0 then none
      else
        let (loS, hiS) := clampNatRange slo shi 80000
        if loS > hiS then none
        else
          let pLo : Int := Int.ofNat (2 ^ loS)
          let pHi : Int := Int.ofNat (2 ^ hiS)
          let c1 := vlo * pLo; let c2 := vlo * pHi; let c3 := vhi * pLo; let c4 := vhi * pHi
          let rlo := min (min c1 c2) (min c3 c4)
          let rhi := max (max c1 c2) (max c3 c4)
          let s17 := if loS == hiS then slots17Shift vA.slots17? (Int.ofNat loS) else none
          let res := absNumInterval rlo rhi s17
          ret (res :: rest) (d := { pushBytes := res.maxLen })
    | _ => none
  | .opRShiftNum =>
    match ast.stack with
    | sA :: vA :: rest =>
      let (slo, shi) := absToNumInterval sA
      let (vlo, vhi) := absToNumInterval vA
      if shi < 0 then none
      else
        let (loS, hiS) := clampNatRange slo shi 80000
        if loS > hiS then none
        else
          let rlo := min (if vlo < 0 then -1 else 0) (Int.fdiv vlo (Int.ofNat (2 ^ loS)))
          let rhi := max (if vhi < 0 then -1 else 0) (Int.fdiv vhi (Int.ofNat (2 ^ loS)))
          let res := absNumInterval rlo rhi
          ret (res :: rest) (d := { pushBytes := res.maxLen })
    | _ => none
  | .opLShiftBin | .opRShiftBin =>
    match ast.stack with
    | _ :: binA :: rest => ret (absSymBytes binA.minLen binA.maxLen none :: rest) (d := { pushBytes := binA.maxLen })
    | _ => none
  | .opDefine =>
    match ast.stack with
    | idA :: bodyA :: rest =>
      match idA.exact?, bodyA.exact? with
      | some fnId, some fnBody => ret rest (fn := (fnId, fnBody) :: ast.fnTable) (d := { pushBytes := fnBody.size, fnCount := 1 })
      | _, _ => none
    | _ => none
  | .opInvoke => none
  | .op1Add =>
    match ast.stack with
    | a :: rest =>
      let (lo, hi) := absToNumInterval a; let res := absNumInterval (lo + 1) (hi + 1)
      ret (res :: rest) (d := { pushBytes := res.maxLen, arithCost := res.maxLen })
    | [] => none
  | .op1Sub =>
    match ast.stack with
    | a :: rest =>
      let (lo, hi) := absToNumInterval a; let res := absNumInterval (lo - 1) (hi - 1)
      ret (res :: rest) (d := { pushBytes := res.maxLen, arithCost := res.maxLen })
    | [] => none
  | .opNegate =>
    match ast.stack with
    | a :: rest =>
      let (lo, hi) := absToNumInterval a; let res := absNumInterval (-hi) (-lo)
      ret (res :: rest) (d := { pushBytes := res.maxLen, arithCost := res.maxLen })
    | [] => none
  | .opAbs =>
    match ast.stack with
    | a :: rest =>
      let (lo, hi) := absToNumInterval a
      let rlo := if 0 ≤ lo then lo else if hi ≤ 0 then -hi else 0
      let res := absNumInterval rlo (max (-lo) hi)
      ret (res :: rest) (d := { pushBytes := res.maxLen, arithCost := res.maxLen })
    | [] => none
  | .opNot =>
    match ast.stack with
    | a :: rest =>
      let (lo, hi) := absToNumInterval a
      let res := if lo == 0 && hi == 0 then absNumExact 1 else if lo > 0 || hi < 0 then absNumExact 0 else absNumInterval 0 1
      ret (res :: rest) (d := { pushBytes := res.maxLen })
    | [] => none
  | .op0NotEqual =>
    match ast.stack with
    | a :: rest =>
      let (lo, hi) := absToNumInterval a
      let res := if lo == 0 && hi == 0 then absNumExact 0 else if lo > 0 || hi < 0 then absNumExact 1 else absNumInterval 0 1
      ret (res :: rest) (d := { pushBytes := res.maxLen })
    | [] => none
  | .opAdd =>
    match ast.stack with
    | b :: a :: rest =>
      let (alo, ahi) := absToNumInterval a; let (blo, bhi) := absToNumInterval b
      let res := absNumInterval (alo + blo) (ahi + bhi) (slots17Add a.slots17? b.slots17? false)
      ret (res :: rest) (d := { pushBytes := res.maxLen, arithCost := res.maxLen })
    | _ => none
  | .opSub =>
    match ast.stack with
    | b :: a :: rest =>
      let (alo, ahi) := absToNumInterval a; let (blo, bhi) := absToNumInterval b
      let res := absNumInterval (alo - bhi) (ahi - blo) (slots17Add a.slots17? b.slots17? true)
      ret (res :: rest) (d := { pushBytes := res.maxLen, arithCost := res.maxLen })
    | _ => none
  | .opMul =>
    match ast.stack with
    | b :: a :: rest =>
      let (alo, ahi) := absToNumInterval a; let (blo, bhi) := absToNumInterval b
      let c1 := alo * blo; let c2 := alo * bhi; let c3 := ahi * blo; let c4 := ahi * bhi
      let res := absNumInterval (min (min c1 c2) (min c3 c4)) (max (max c1 c2) (max c3 c4))
      ret (res :: rest) (d := { pushBytes := res.maxLen, arithCost := a.maxLen * b.maxLen + res.maxLen })
    | _ => none
  | .opDiv =>
    match ast.stack with
    | b :: a :: rest =>
      let (alo, ahi) := absToNumInterval a; let (blo, bhi) := absToNumInterval b
      let res :=
        if blo ≤ 0 && 0 ≤ bhi then
          let m := max (Int.natAbs alo) (Int.natAbs ahi)
          absNumInterval (-(Int.ofNat m)) (Int.ofNat m)
        else
          let c1 := Int.tdiv alo blo; let c2 := Int.tdiv alo bhi
          let c3 := Int.tdiv ahi blo; let c4 := Int.tdiv ahi bhi
          absNumInterval (min (min c1 c2) (min c3 c4)) (max (max c1 c2) (max c3 c4))
      ret (res :: rest) (d := { pushBytes := res.maxLen, arithCost := a.maxLen * b.maxLen + res.maxLen })
    | _ => none
  | .opMod =>
    match ast.stack with
    | b :: a :: rest =>
      let (alo, ahi) := absToNumInterval a; let (blo, bhi) := absToNumInterval b
      let maxM : Int := Int.ofNat (max blo.natAbs bhi.natAbs) - 1
      let rlo := if 0 ≤ alo then 0 else max alo (-maxM)
      let rhi := if ahi ≤ 0 then 0 else min ahi maxM
      let res := if rlo ≤ rhi then absNumInterval rlo rhi else absNumInterval (-maxM) maxM
      ret (res :: rest) (d := { pushBytes := res.maxLen, arithCost := a.maxLen * b.maxLen + res.maxLen })
    | _ => none
  | .opBoolAnd | .opBoolOr | .opNumEqual | .opNumNotEqual | .opLessThan
  | .opGreaterThan | .opLessThanOrEqual | .opGreaterThanOrEqual =>
    match ast.stack with | _ :: _ :: rest => ret (absNumInterval 0 1 :: rest) (d := { pushBytes := 1 }) | _ => none
  | .opNumEqualVerify =>
    match ast.stack with | _ :: _ :: rest => ret rest (d := { pushBytes := 1 }) | _ => none
  | .opMin =>
    match ast.stack with
    | b :: a :: rest =>
      let (alo, ahi) := absToNumInterval a; let (blo, bhi) := absToNumInterval b
      let res := absNumInterval (min alo blo) (min ahi bhi)
      ret (res :: rest) (d := { pushBytes := res.maxLen, arithCost := res.maxLen })
    | _ => none
  | .opMax =>
    match ast.stack with
    | b :: a :: rest =>
      let (alo, ahi) := absToNumInterval a; let (blo, bhi) := absToNumInterval b
      let res := absNumInterval (max alo blo) (max ahi bhi)
      ret (res :: rest) (d := { pushBytes := res.maxLen, arithCost := res.maxLen })
    | _ => none
  | .opWithin =>
    match ast.stack with | _ :: _ :: _ :: rest => ret (absNumInterval 0 1 :: rest) (d := { pushBytes := 1 }) | _ => none
  | .opSha256 =>
    match ast.stack with
    | top :: rest =>
      let res := match top.exact? with | some bs => absExact (Sha256.sha256 bs) | none => absSymBytes 32 32 none
      ret (res :: rest) (d := { pushBytes := 32, hashIters := sha256Iters top.maxLen })
    | [] => none
  | .opHash256 =>
    match ast.stack with
    | top :: rest =>
      let res := match top.exact? with | some bs => absExact (Sha256.hash256 bs) | none => absSymBytes 32 32 none
      ret (res :: rest) (d := { pushBytes := 32, hashIters := hash256Iters top.maxLen })
    | [] => none
  | .opCodeSeparator => ret ast.stack
  | .opInputIndex => let a := absNumExact (Int.ofNat env.inputIndex); ret (a :: ast.stack) (d := { pushBytes := a.maxLen })
  | .opActiveBytecode => ret (absSymBytes 0 env.activeCodeLen none :: ast.stack) (d := { pushBytes := env.activeCodeLen })
  | .opTxVersion => let a := absNumExact env.txVersion; ret (a :: ast.stack) (d := { pushBytes := a.maxLen })
  | .opTxInputCount => let a := absNumExact (Int.ofNat env.inputCount); ret (a :: ast.stack) (d := { pushBytes := a.maxLen })
  | .opTxOutputCount =>
    let a := absNumInterval (Int.ofNat env.outputCountMin) (Int.ofNat env.outputCountMax)
    ret (a :: ast.stack) (d := { pushBytes := a.maxLen })
  | .opTxLocktime =>
    let a := absNumInterval 0 (Int.ofNat env.locktimeMax)
    ret (a :: ast.stack) (d := { pushBytes := a.maxLen })
  | .opUtxoValue =>
    match ast.stack with | _ :: rest => ret (absSymBytes 0 env.utxoValMaxLen none :: rest) (d := { pushBytes := env.utxoValMaxLen }) | [] => none
  | .opUtxoBytecode =>
    match ast.stack with | _ :: rest => ret (absSymBytes 0 env.utxoLockMaxLen none :: rest) (d := { pushBytes := env.utxoLockMaxLen }) | [] => none
  | .opOutpointTxHash =>
    match ast.stack with | _ :: rest => ret (absSymBytes 0 32 none :: rest) (d := { pushBytes := 32 }) | [] => none
  | .opOutpointIndex =>
    match ast.stack with | _ :: rest => ret (absSymBytes 0 5 none :: rest) (d := { pushBytes := 5 }) | [] => none
  | .opInputBytecode =>
    match ast.stack with
    | idxA :: rest =>
      let (ilo, ihi) := absToNumInterval idxA
      let (minL, maxL) :=
        if ilo == ihi && 0 ≤ ilo then (env.inputLens[ilo.toNat]?).getD (0, 10000) else (0, 10000)
      ret (absSymBytes minL maxL none :: rest) (d := { pushBytes := maxL })
    | [] => none
  | .opInputSequenceNumber =>
    match ast.stack with | _ :: rest => ret (absSymBytes 0 env.inputSeqMaxLen none :: rest) (d := { pushBytes := env.inputSeqMaxLen }) | [] => none
  | .opOutputValue =>
    match ast.stack with | _ :: rest => ret (absSymBytes 0 env.outValMaxLen none :: rest) (d := { pushBytes := env.outValMaxLen }) | [] => none
  | .opOutputBytecode =>
    match ast.stack with | _ :: rest => ret (absSymBytes 0 env.outLockMaxLen none :: rest) (d := { pushBytes := env.outLockMaxLen }) | [] => none
  | .opUtxoTokenCategory | .opOutputTokenCategory =>
    match ast.stack with | _ :: rest => ret (absSymBytes 0 env.tokCatMaxLen none :: rest) (d := { pushBytes := env.tokCatMaxLen }) | [] => none
  | .opUtxoTokenCommitment | .opOutputTokenCommitment =>
    match ast.stack with | _ :: rest => ret (absSymBytes 0 env.tokComMaxLen none :: rest) (d := { pushBytes := env.tokComMaxLen }) | [] => none
  | .opUtxoTokenAmount | .opOutputTokenAmount =>
    match ast.stack with | _ :: rest => ret (absSymBytes 0 env.tokAmtMaxLen none :: rest) (d := { pushBytes := env.tokAmtMaxLen }) | [] => none
  | .opUnknown _ | .opIf | .opNotIf | .opElse | .opEndIf | .opBegin | .opUntil => none

/-- Abstract step for every active non-control-flow, non-invoke CashVM opcode. -/
def absStepActive (env : AbsTxEnv) (ast : AbsState) (op : Opcode) : Option AbsState :=
  (absStepActiveDelta env ast op).map fun (stk, alt, fn, d) =>
    { stack := stk, altStack := alt, fnTable := fn, metrics := ast.metrics + ({ evalOps := 1 } + d) }

theorem absStepActive_metrics_ge {env : AbsTxEnv} {ast ast' : AbsState} {op : Opcode}
    (h : absStepActive env ast op = some ast') :
    ast.metrics + { evalOps := 1 } ≤ ast'.metrics := by
  unfold absStepActive at h
  cases hd : absStepActiveDelta env ast op with
  | none => simp [hd] at h
  | some r =>
    rcases r with ⟨stk, alt, fn, d⟩
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    rw [← VmMetrics.add_assoc]
    exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
           Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-! ## Section 4: Compositional `RunsToCost` Engine & `absRun_sound` -/

/-- **Fuel-Polymorphic Upper-Bound Cost Hoare Judgment (`RunsToCost`):**
    Executing `steps` steps from `st0` reaches `st1` with accumulated metric delta `≤ bound`. -/
def RunsToCost (steps : Nat) (st0 st1 : VmState) (bound : VmMetrics) : Prop :=
  ∀ (fuel : Nat) (m : VmMetrics),
    ∃ mDelta : VmMetrics, mDelta ≤ bound ∧
      runLoopCost (steps + fuel) st0 m = runLoopCost fuel st1 (m + mDelta)

theorem runsToCost_refl (st : VmState) : RunsToCost 0 st st 0 := by
  intro fuel m
  exact ⟨0, VmMetrics.le_refl 0, by simp⟩

theorem runsToCost_mono {steps : Nat} {st0 st1 : VmState} {b1 b2 : VmMetrics}
    (h : RunsToCost steps st0 st1 b1) (hle : b1 ≤ b2) :
    RunsToCost steps st0 st1 b2 := by
  intro fuel m
  rcases h fuel m with ⟨md, hmd, heq⟩
  exact ⟨md, VmMetrics.le_trans hmd hle, heq⟩

theorem runsToCost_trans {s1 s2 : Nat} {st0 st1 st2 : VmState} {b1 b2 : VmMetrics}
    (h1 : RunsToCost s1 st0 st1 b1) (h2 : RunsToCost s2 st1 st2 b2) :
    RunsToCost (s1 + s2) st0 st2 (b1 + b2) := by
  intro fuel m
  rw [Nat.add_assoc]
  rcases h1 (s2 + fuel) m with ⟨md1, hmd1, heq1⟩
  rcases h2 fuel (m + md1) with ⟨md2, hmd2, heq2⟩
  refine ⟨md1 + md2, VmMetrics.add_le_add hmd1 hmd2, ?_⟩
  rw [heq1, heq2, VmMetrics.add_assoc]

theorem runsToCost_step {st : VmState} {bound : VmMetrics}
    (he : st.error = none) (hip : st.ip < st.ops.size)
    (hcost : stepCost st (st.ops[st.ip]'hip) ≤ bound) :
    RunsToCost 1 st (stepOne st (st.ops[st.ip]'hip)) bound := by
  intro fuel m
  refine ⟨stepCost st (st.ops[st.ip]'hip), hcost, ?_⟩
  rw [Nat.add_comm 1 fuel]
  exact runLoopCost_step he hip

theorem runsToCost_unwind {st : VmState}
    {savedOps : Array Opcode} {savedIp savedCodeSep : Nat} {rest : List ControlEntry}
    (he : st.error = none) (hge : st.ip ≥ st.ops.size)
    (hcs : st.controlStack = .callFrame savedOps savedIp savedCodeSep :: rest) :
    RunsToCost 0 st
      { st with ops := savedOps, ip := savedIp, codeSep := savedCodeSep, controlStack := rest } 0 := by
  intro fuel m
  refine ⟨0, VmMetrics.le_refl 0, ?_⟩
  rw [Nat.zero_add, VmMetrics.add_zero]
  exact runLoopCost_unwind he hge hcs

/-- Fuel stability for `runLoopCost`: once `runLoop fuel st` halts without error,
    adding extra fuel `k` leaves BOTH the final state and exact metrics identical! -/
theorem runLoopCost_terminates_stable :
    ∀ (fuel : Nat) (st : VmState) (m : VmMetrics),
      (runLoop fuel st).error = none →
      ∀ k : Nat, runLoopCost (fuel + k) st m = runLoopCost fuel st m
  | 0, st, m, hok, k => by
    have he : st.error = none := error_none_of_runLoop_error_none 0 st hok
    rw [Nat.zero_add]
    rw [runLoop.eq_def, he] at hok
    conv => lhs; unfold runLoopCost
    conv => rhs; unfold runLoopCost
    simp only [he]
    dsimp only at hok ⊢
    split at hok
    · simp [fail] at hok
    · rename_i hlt; simp only [hlt, ↓reduceDIte]
  | fuel + 1, st, m, hok, k => by
    have he : st.error = none := error_none_of_runLoop_error_none (fuel + 1) st hok
    rw [show fuel + 1 + k = (fuel + k) + 1 by omega]
    rw [runLoop.eq_def, he] at hok
    conv => lhs; unfold runLoopCost
    conv => rhs; unfold runLoopCost
    simp only [he]
    dsimp only at hok ⊢
    split at hok
    · rename_i hlt
      simp only [hlt, ↓reduceDIte]
      exact runLoopCost_terminates_stable fuel _ _ hok k
    · rename_i hlt
      simp only [hlt, ↓reduceDIte]

/-- Extract a concrete metric upper bound for ANY accepting run from a `RunsToCost` to a halted state! -/
theorem runsToCost_extract_bound {steps fuel : Nat} {st0 stEnd : VmState} {m bound : VmMetrics}
    (hrun : RunsToCost steps st0 stEnd bound)
    (heEnd : stEnd.error = none) (hcsEnd : stEnd.controlStack = [])
    (hipEnd : ¬ (stEnd.ip < stEnd.ops.size))
    (hok : (runLoop fuel st0).error = none) :
    (runLoopCost fuel st0 m).2 ≤ m + bound := by
  have hstab := runLoopCost_terminates_stable fuel st0 m hok steps
  rw [Nat.add_comm] at hstab
  rcases hrun fuel m with ⟨md, hmd, heq⟩
  rw [← hstab, heq]
  have hhalt : runLoopCost fuel stEnd (m + md) = (stEnd, m + md) := by
    unfold runLoopCost
    have hu : unwindFrames stEnd (stEnd.controlStack.length + 1) = stEnd := by
      rw [hcsEnd]; unfold unwindFrames; simp [hcsEnd]
    rw [heEnd]; dsimp only; rw [hu]; simp [hipEnd, hcsEnd]
  rw [hhalt]
  exact VmMetrics.add_le_add (VmMetrics.le_refl m) hmd

/-- Bounded `n`-iteration loop rule for `RunsToCost`: composes `n` body iterations linearly. -/
theorem runsToCost_iter {n : Nat} {P : Nat → VmState → Prop} {stepsIter : Nat} {bIter : VmMetrics}
    (hstep : ∀ i st, i < n → P i st → ∃ st', P (i + 1) st' ∧ RunsToCost stepsIter st st' bIter) :
    ∀ k (_ : k ≤ n) st0, P 0 st0 →
      ∃ stK, P k stK ∧ RunsToCost (k * stepsIter) st0 stK (scaleMetrics k bIter) := by
  intro k
  induction k with
  | zero =>
    intro _ st0 h0
    exact ⟨st0, h0, by simpa [scaleMetrics_zero] using runsToCost_refl st0⟩
  | succ k ih =>
    intro hk st0 h0
    rcases ih (by omega) st0 h0 with ⟨stK, hPK, hRunK⟩
    rcases hstep k stK (by omega) hPK with ⟨stNext, hPNext, hRun1⟩
    refine ⟨stNext, hPNext, ?_⟩
    rw [Nat.succ_mul, scaleMetrics_succ, show bIter + scaleMetrics k bIter = scaleMetrics k bIter + bIter by
      cases bIter; show VmMetrics.mk _ _ _ _ _ _ = VmMetrics.mk _ _ _ _ _ _
      congr 1 <;> exact Nat.add_comm _ _]
    exact runsToCost_trans hRunK hRun1

/-- Exact payload byte length pushed by a push-only opcode. -/
def pushPayloadBytes (op : Opcode) : Nat :=
  match op with
  | .push _ data => data.size
  | .op1Negate => 1
  | .opSmallInt n => (encodeScriptNum (Int.ofNat n)).size
  | _ => 0

def totalPushPayloadBytes (ops : Array Opcode) : Nat :=
  ops.foldl (fun acc op => acc + pushPayloadBytes op) 0

theorem stepCost_pushOnly_le (st : VmState) (op : Opcode) (hp : op.isPush = true) :
    stepCost st op ≤ { evalOps := 1, pushBytes := pushPayloadBytes op } := by
  unfold stepCost
  cases hact : executionIsActive st.controlStack with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨Nat.le_refl 1, Nat.zero_le _, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0⟩
  | true =>
    simp only [↓reduceIte]
    cases op with
    | push kind data =>
      simp only [stepActiveCost, pushPayloadBytes]
      split
      · exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      · unfold pushCheckedCost
        cases checkItemLen st.cfg data <;> exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
    | op1Negate =>
      simp only [stepActiveCost, pushPayloadBytes]
      exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
    | opSmallInt n =>
      simp only [stepActiveCost, pushPayloadBytes]
      exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
    | _ => simp [Opcode.isPush] at hp

private theorem foldl_pushPayload_add (xs : List Opcode) (a : Nat) :
    xs.foldl (fun acc o => acc + pushPayloadBytes o) a =
    a + xs.foldl (fun acc o => acc + pushPayloadBytes o) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + pushPayloadBytes x), ih (pushPayloadBytes x), Nat.add_assoc]

/-- Every push-only unlocking script `uOps` starting at `i` costs at most
    `{ evalOps := uOps.size - i, pushBytes := sumPayload(uOps[i..]) }`! -/
theorem evalPushOnly_cost_le (uOps : Array Opcode) (hp : allPushOnly uOps = true)
    (fuel : Nat) :
    ∀ (i : Nat) (st : VmState) (m : VmMetrics),
      st.ops = uOps → st.ip = i → st.controlStack = [] →
      (runLoopCost fuel st m).2 ≤
        m + { evalOps := uOps.size - i,
              pushBytes := (uOps.toList.drop i).foldl (fun acc op => acc + pushPayloadBytes op) 0 } := by
  induction fuel with
  | zero =>
    intro i st m _ _ _
    unfold runLoopCost
    cases st.error with
    | some _ => exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
                       Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    | none =>
      dsimp only; split
      · exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
               Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
      · split <;> exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
                         Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | succ f ih =>
    intro i st m hops hip hcs
    unfold runLoopCost
    cases st.error with
    | some _ => exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
                       Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    | none =>
      have hu : unwindFrames st (st.controlStack.length + 1) = st := by
        rw [hcs]; unfold unwindFrames; simp [hcs]
      dsimp only; rw [hu]
      split
      · next hlt =>
        have hilt : i < uOps.size := by rw [← hops, ← hip]; exact hlt
        let op := st.ops[st.ip]'hlt
        have heqOp : op = uOps[i]'hilt := by simp [op, hops, hip]
        have hopPush : op.isPush = true := by
          unfold allPushOnly at hp
          have h1 := Array.all_iff_forall.mp hp
          rw [heqOp]; exact h1 i hilt ⟨Nat.zero_le i, hilt⟩
        have hstepC := stepCost_pushOnly_le st op hopPush
        have hnext : (stepOne st op).ops = uOps ∧
            ((stepOne st op).error = none → (stepOne st op).ip = i + 1 ∧ (stepOne st op).controlStack = []) := by
          have hact : executionIsActive st.controlStack = true := by rw [hcs]; rfl
          cases hop : op with
          | push kind data =>
            unfold stepOne stepActive
            simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            split
            · simp [fail, hops]
            · unfold pushChecked
              cases checkItemLen st.cfg data
              · simp [hops, hip, hcs]
              · simp [fail, hops]
          | op1Negate =>
            unfold stepOne stepActive
            simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hops, hip, hcs]
            exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
          | opSmallInt n =>
            unfold stepOne stepActive
            simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hops, hip, hcs]
            exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
          | _ => rw [hop] at hopPush; simp [Opcode.isPush] at hopPush
        have hsub :
            (runLoopCost f (stepOne st op) (m + stepCost st op)).2 ≤
              (m + stepCost st op) +
                { evalOps := uOps.size - (i + 1),
                  pushBytes := (uOps.toList.drop (i + 1)).foldl (fun acc o => acc + pushPayloadBytes o) 0 } := by
          cases herr : (stepOne st op).error with
          | some _ =>
            unfold runLoopCost; rw [herr]
            exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
                   Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
          | none =>
            have ⟨hip', hcs'⟩ := hnext.2 herr
            exact ih (i + 1) (stepOne st op) (m + stepCost st op) hnext.1 hip' hcs'
        have hfold :
            pushPayloadBytes op +
              (uOps.toList.drop (i + 1)).foldl (fun acc o => acc + pushPayloadBytes o) 0 =
            (uOps.toList.drop i).foldl (fun acc o => acc + pushPayloadBytes o) 0 := by
          have hdrop : uOps.toList.drop i = uOps[i]'hilt :: uOps.toList.drop (i + 1) :=
            List.drop_eq_getElem_cons (by simpa using hilt)
          rw [heqOp, hdrop]
          simp only [List.foldl_cons, Nat.zero_add]
          exact (foldl_pushPayload_add (uOps.toList.drop (i + 1)) (pushPayloadBytes (uOps[i]'hilt))).symm
        refine VmMetrics.le_trans hsub ?_
        rw [VmMetrics.add_assoc]
        apply VmMetrics.add_le_add (VmMetrics.le_refl m)
        refine VmMetrics.le_trans (VmMetrics.add_le_add hstepC (VmMetrics.le_refl _)) ?_
        refine ⟨by simp; omega, by simp [hfold], by simp, by simp, by simp, by simp⟩
      · split <;> exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
                         Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-- Soundness of `joinRangePick`: any element `rest[d]` for `lo ≤ d ≤ hi` refines `joinRangePick rest lo hi`. -/
theorem joinRangePick_sound {senv : SplitEnv} {vs : List ByteArray} {as : List AbsVal}
    {lo hi d : Nat} {v : ByteArray} {joined : AbsVal}
    (hlist : listRefines senv vs as)
    (hlo : lo ≤ d) (hhi : d ≤ hi)
    (hv : vs[d]? = some v)
    (hj : joinRangePick as lo hi = some joined) :
    absRefines senv v joined := by
  unfold joinRangePick at hj
  split at hj
  · cases hj
  · have hstep : ∀ (n start : Nat) (acc : Option AbsVal) (out : AbsVal),
        hi + 1 - start = n →
        joinRangePick.go as hi start acc = some out →
        (∀ cur, acc = some cur → absRefines senv v cur → absRefines senv v out) ∧
        (start ≤ d → d ≤ hi → absRefines senv v out) := by
      intro n
      induction n with
      | zero =>
        intro start acc out hsub hcall
        constructor
        · intro cur hacc hcur
          unfold joinRangePick.go at hcall
          cases ha : as[start]? with
          | none => rw [ha, hacc] at hcall; injection hcall with e; rw [← e]; exact hcur
          | some a =>
            rw [ha, hacc] at hcall
            have hge : start ≥ hi := by omega
            simp only [hge, ↓reduceIte, Option.some.injEq] at hcall
            rw [← hcall]; exact absRefines_join_left hcur
        · intro hsd hdh; omega
      | succ m ih =>
        intro start acc out hsub hcall
        unfold joinRangePick.go at hcall
        cases ha : as[start]? with
        | none =>
          rw [ha] at hcall
          have hgeLen : as.length ≤ start := by
            by_cases hlt : start < as.length
            · have := List.getElem?_eq_getElem hlt; rw [ha] at this; cases this
            · exact Nat.le_of_not_lt hlt
          have hvLen : d < vs.length := by
            by_cases hlt : d < vs.length
            · exact hlt
            · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hv; cases hv
          have heqLen := listRefines_length hlist
          constructor
          · intro cur hacc hcur; rw [hacc] at hcall; injection hcall with e; rw [← e]; exact hcur
          · intro hsd _; omega
        | some a =>
          rw [ha] at hcall
          dsimp only at hcall
          by_cases hge : start ≥ hi
          · simp only [hge, ↓reduceIte] at hcall
            cases acc with
            | none =>
              injection hcall with e; subst e
              constructor
              · intro _ h; cases h
              · intro hsd hdh
                have hdeq : d = start := by omega
                subst hdeq
                exact listRefines_getElem? hlist hv ha
            | some cur =>
              injection hcall with e; subst e
              constructor
              · intro c hc hcur; injection hc with ec; subst ec; exact absRefines_join_left hcur
              · intro hsd hdh
                have hdeq : d = start := by omega
                subst hdeq
                exact absRefines_join_right (listRefines_getElem? hlist hv ha)
          · simp only [hge, ↓reduceIte] at hcall
            cases acc with
            | none =>
              have ⟨hcarry, hfut⟩ := ih (start + 1) (some a) out (by omega) hcall
              constructor
              · intro _ h; cases h
              · intro hsd hdh
                by_cases hdeq : d = start
                · subst hdeq; exact hcarry a rfl (listRefines_getElem? hlist hv ha)
                · exact hfut (by omega) hdh
            | some cur0 =>
              have ⟨hcarry, hfut⟩ := ih (start + 1) (some (absJoin cur0 a)) out (by omega) hcall
              constructor
              · intro cur hacc hcur
                injection hacc with ec; subst ec
                exact hcarry (absJoin cur0 a) rfl (absRefines_join_left hcur)
              · intro hsd hdh
                by_cases hdeq : d = start
                · subst hdeq
                  exact hcarry (absJoin cur0 a) rfl (absRefines_join_right (listRefines_getElem? hlist hv ha))
                · exact hfut (by omega) hdh
    exact (hstep (hi + 1 - lo) lo none joined rfl hj).2 hlo hhi

/-- Structured abstract program representation (straight-line ops, `OP_IF`/`ELSE` branch join,
    `OP_DEFINE`, `OP_INVOKE`, and bounded loops). -/
inductive AbsProgram where
  | empty
  | step (op : Opcode)
  | seq (p1 p2 : AbsProgram)
  | branch (thenP elseP : AbsProgram)
  | repeatN (n : Nat) (body : AbsProgram)
  | refineTopLtP

/-- Execute an `AbsProgram` abstractly, accumulating sound upper-bound `VmMetrics`. -/
def absRun (env : AbsTxEnv) : AbsProgram → AbsState → Option AbsState
  | .empty, ast => some ast
  | .step op, ast => absStepActive env ast op
  | .seq p1 p2, ast =>
    match absRun env p1 ast with
    | some ast1 => absRun env p2 ast1
    | none => none
  | .branch thenP elseP, ast =>
    match ast.stack with
    | cond :: rest =>
      let base := { ast with stack := rest, metrics := ast.metrics + { evalOps := 1 } }
      match absTruthy cond with
      | some true =>
        (absRun env thenP base).map fun s => { s with metrics := s.metrics + { evalOps := 1 } }
      | some false =>
        (absRun env elseP base).map fun s => { s with metrics := s.metrics + { evalOps := 1 } }
      | none =>
        match absRun env thenP base, absRun env elseP base with
        | some s1, some s2 =>
          (absStateJoin s1 s2).map fun s => { s with metrics := s.metrics + { evalOps := 1 } }
        | _, _ => none
    | [] => none
  | .repeatN 0 _, ast => some ast
  | .repeatN (n + 1) body, ast =>
    match absRun env body ast with
    | some ast1 => absRun env (.repeatN n body) ast1
    | none => none
  | .refineTopLtP, ast =>
    match ast.stack with
    | top :: rest => some { ast with stack := absRefineLtP top :: rest }
    | [] => none

/-- **Branch-Join Soundness (`absRun_branch_sound`):**
    If both branches refine their respective abstract post-states `s1, s2`, then for ANY
    concrete boolean `cond`, the actual branch state refines `absStateJoin s1 s2`. -/
theorem absRun_branch_sound {env : AbsTxEnv} {senv : SplitEnv}
    {stThen stElse : VmState} {s1 s2 joined : AbsState} {mThen mElse : VmMetrics}
    (h1 : absStateRefines env senv stThen s1 mThen)
    (h2 : absStateRefines env senv stElse s2 mElse)
    (hj : absStateJoin s1 s2 = some joined) (cond : Bool) :
    absStateRefines env senv (if cond then stThen else stElse) joined (if cond then mThen else mElse) := by
  cases cond
  · exact absStateJoin_sound_right h2 hj
  · exact absStateJoin_sound_left h1 hj

/-- **Master Soundness Theorem (`absRun_sound`):**
    Any certified execution whose post-state refines `ast` with `withinBch2026Budget ast.metrics len`
    is guaranteed to satisfy BCH-2026 standard-relay op-cost and hash-iteration budgets! -/
theorem absRun_sound {env : AbsTxEnv} {senv : SplitEnv}
    {st : VmState} {ast : AbsState} {m : VmMetrics} {scriptSigLen : Nat}
    (href : absStateRefines env senv st ast m)
    (hbud : withinBch2026Budget ast.metrics scriptSigLen) :
    withinBch2026Budget m scriptSigLen :=
  withinBch2026Budget_mono href.2.2.2.2.2.2.2 hbud

/-! ### Full Active-ISA Soundness (`absStepActive_sound` & `absExecSlice_sound`) -/

private theorem decodeNum_ok_eq {cfg : VmConfig} {bs : ByteArray} {req : Bool} {maxL : Nat} {z : Int}
    (h : decodeNum cfg bs req maxL = .ok z) : z = decodeScriptNum bs := by
  unfold decodeNum at h
  split at h
  · cases h
  · split at h
    · cases h
    · injection h with hz; exact hz.symm

private theorem encodeNumChecked_ok_eq {cfg : VmConfig} {z : Int} {maxL : Nat} {bs : ByteArray}
    (h : encodeNumChecked cfg z maxL = .ok bs) : bs = encodeScriptNum z := by
  unfold encodeNumChecked at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · injection h with hbs; exact hbs.symm

private theorem pushChecked_ok {st : VmState} {item : ByteArray} {rest : List ByteArray}
    (hok : (pushChecked st item rest).error = none) :
    checkItemLen st.cfg item = none ∧
    pushChecked st item rest = { st with stack := item :: rest, ip := st.ip + 1 } ∧
    pushCheckedCost st.cfg item = { pushBytes := item.size } := by
  unfold pushChecked at hok ⊢
  unfold pushCheckedCost
  cases hc : checkItemLen st.cfg item with
  | some e => rw [hc] at hok; simp [fail] at hok
  | none => exact ⟨rfl, rfl, rfl⟩

private theorem absRefines_numInterval_s17 (senv : SplitEnv) {lo z hi : Int}
    {s17 : Option (List (Int × Int))}
    (hlo : lo ≤ z) (hhi : z ≤ hi)
    (hs17 : ∀ slots, s17 = some slots → slots17RefinesInt z slots) :
    absRefines senv (encodeScriptNum z) (absNumInterval lo hi s17) := by
  unfold absNumInterval
  split
  · next heq =>
    have h1 : lo = hi := eq_of_beq heq
    have hz : z = lo := by omega
    rw [hz]; exact absRefines_numExact senv lo
  · unfold absRefines
    refine ⟨intervalMinLen_le_vmNumByteLen hlo hhi, vmNumByteLen_le_intervalMaxLen hlo hhi,
      by intro _ h; simp at h, ?_, by intro _ h; simp at h, ?_, trivial⟩
    · intro lo' hi' h1 h2
      injection h1 with h1'; injection h2 with h2'
      rw [← h1', ← h2', decode_encode_id]; exact ⟨hlo, hhi⟩
    · intro slots hs
      rw [decode_encode_id]; exact hs17 slots hs

private theorem absRefines_symBytes_tb (senv : SplitEnv) {v : ByteArray} {minL maxL : Nat}
    {tb : Option UInt8} (hmin : minL ≤ v.size) (hmax : v.size ≤ maxL)
    (htb : minL ≥ 1 → ∀ b, tb = some b → 0 < v.size ∧ byteAt v (v.size - 1) = b) :
    absRefines senv v (absSymBytes minL maxL tb) := by
  unfold absRefines absSymBytes
  refine ⟨hmin, hmax, by intro _ h; simp at h, by intro _ _ h; simp at h, ?_, by intro _ h; simp at h, trivial⟩
  intro b hb
  dsimp only at hb
  split at hb
  · next hge => exact htb hge b hb
  · simp at hb

private theorem absRefines_encodeBool (senv : SplitEnv) (b : Bool) :
    absRefines senv (encodeBool b) (absNumInterval 0 1) := by
  cases b
  · exact absRefines_numInterval senv (lo := 0) (z := 0) (hi := 1) (by omega) (by omega)
  · have h1 : encodeBool true = encodeScriptNum 1 := by
      unfold encodeBool encodeScriptNum encodeScriptNumBytes; dsimp only
      rw [encodeNatLE_lt_256 1 (by omega) (by omega)]; rfl
    rw [h1]
    exact absRefines_numInterval senv (lo := 0) (z := 1) (hi := 1) (by omega) (by omega)

private theorem removeAt_length {α : Type} :
    ∀ {d : Nat} {xs : List α} {x : α} {r : List α},
      removeAt d xs = some (x, r) → r.length + 1 = xs.length
  | _, [], _, _, h => by simp [removeAt] at h
  | 0, _ :: xs, _, _, h => by
    simp only [removeAt, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; simp
  | d + 1, _ :: xs, x, r, h => by
    simp only [removeAt] at h
    cases hs : removeAt d xs with
    | none => rw [hs] at h; cases h
    | some p =>
      rcases p with ⟨y, ys⟩
      rw [hs] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      have ih := removeAt_length hs
      simp; omega

private theorem joinAbsList_of_length_eq :
    ∀ (as bs : List AbsVal), as.length = bs.length →
      ∃ out, joinAbsList as bs = some out ∧ out.length = as.length
  | [], [], _ => ⟨[], rfl, rfl⟩
  | a :: as, b :: bs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rcases joinAbsList_of_length_eq as bs h with ⟨out, hout, hlen⟩
    exact ⟨absJoin a b :: out, by simp [joinAbsList, hout], by simp [hlen]⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem removeAt_listRefines {senv : SplitEnv} :
    ∀ {d : Nat} {vs : List ByteArray} {as : List AbsVal} {v : ByteArray} {vr : List ByteArray},
      listRefines senv vs as → removeAt d vs = some (v, vr) →
      ∃ a ar, removeAt d as = some (a, ar) ∧ absRefines senv v a ∧ listRefines senv vr ar
  | _, [], _, _, _, _, h => by simp [removeAt] at h
  | 0, v0 :: vs, a0 :: as, v, vr, ⟨h0, hr⟩, h => by
    simp only [removeAt, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨a0, as, rfl, h0, hr⟩
  | d + 1, v0 :: vs, a0 :: as, v, vr, ⟨h0, hr⟩, h => by
    simp only [removeAt] at h
    cases hsub : removeAt d vs with
    | none => rw [hsub] at h; cases h
    | some p =>
      rcases p with ⟨y, ys⟩
      rw [hsub] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rcases removeAt_listRefines hr hsub with ⟨a, ar, hremA, hva, hrar⟩
      exact ⟨a, a0 :: ar, by simp [removeAt, hremA], hva, ⟨h0, hrar⟩⟩
  | _, _ :: _, [], _, _, h, _ => False.elim h

private theorem symRollStep_sound {senv : SplitEnv} {vs : List ByteArray} {as : List AbsVal}
    {lo hi d : Nat} {v : ByteArray} {vr : List ByteArray} {stk' : List AbsVal} {mp : Nat}
    (hlist : listRefines senv vs as)
    (hlo : lo ≤ d) (hhi : d ≤ hi)
    (hrem : removeAt d vs = some (v, vr))
    (hsym : symRollStep as lo hi = some (stk', mp)) :
    listRefines senv (v :: vr) stk' ∧ v.size + d ≤ mp := by
  unfold symRollStep at hsym
  split at hsym
  · cases hsym
  · have hstep : ∀ (n start : Nat) (accStk : Option (List AbsVal)) (curMp : Nat)
        (outStk : List AbsVal) (outMp : Nat),
        hi + 1 - start = n →
        (∀ cur, accStk = some cur → cur.length = as.length) →
        symRollStep.go as hi start accStk curMp = some (outStk, outMp) →
        curMp ≤ outMp ∧
        (∀ cur, accStk = some cur → listRefines senv (v :: vr) cur → listRefines senv (v :: vr) outStk) ∧
        (start ≤ d → d ≤ hi → listRefines senv (v :: vr) outStk ∧ v.size + d ≤ outMp) := by
      intro n
      induction n with
      | zero =>
        intro start accStk curMp outStk outMp hsub _ hcall
        unfold symRollStep.go at hcall
        cases hrm : removeAt start as with
        | none => rw [hrm] at hcall; cases hcall
        | some p =>
          rcases p with ⟨item, r'⟩
          rw [hrm] at hcall
          have hge : start ≥ hi := by omega
          simp only [hge, ↓reduceIte] at hcall
          cases accStk with
          | none =>
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcall
            rcases hcall with ⟨rfl, rfl⟩
            exact ⟨Nat.le_max_left _ _, (fun _ h => by cases h), (fun h1 h2 => by omega)⟩
          | some cur =>
            cases hj : joinAbsList cur (item :: r') with
            | none => simp [hj] at hcall
            | some joined =>
              simp only [hj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcall
              rcases hcall with ⟨rfl, rfl⟩
              exact ⟨Nat.le_max_left _ _,
                (fun c hc hcur => by injection hc with ec; subst ec; exact joinAbsList_sound_left hcur hj),
                (fun h1 h2 => by omega)⟩
      | succ m ih =>
        intro start accStk curMp outStk outMp hsub hlenAcc hcall
        unfold symRollStep.go at hcall
        cases hrm : removeAt start as with
        | none => rw [hrm] at hcall; cases hcall
        | some p =>
          rcases p with ⟨item, r'⟩
          rw [hrm] at hcall
          dsimp only at hcall
          have hcandLen : (item :: r').length = as.length := by
            have := removeAt_length hrm; simp; omega
          by_cases hge : start ≥ hi
          · simp only [hge, ↓reduceIte] at hcall
            cases accStk with
            | none =>
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcall
              rcases hcall with ⟨rfl, rfl⟩
              refine ⟨Nat.le_max_left _ _, (fun _ h => by cases h), (fun hsd hdh => ?_)⟩
              have hdeq : d = start := by omega
              subst hdeq
              rcases removeAt_listRefines hlist hrem with ⟨a0, ar0, hrm0, hva, hrar⟩
              rw [hrm] at hrm0
              simp only [Option.some.injEq, Prod.mk.injEq] at hrm0
              rcases hrm0 with ⟨rfl, rfl⟩
              exact ⟨⟨hva, hrar⟩, Nat.le_trans (Nat.add_le_add_right hva.2.1 _) (Nat.le_max_right _ _)⟩
            | some cur =>
              cases hj : joinAbsList cur (item :: r') with
              | none => simp [hj] at hcall
              | some joined =>
                simp only [hj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcall
                rcases hcall with ⟨rfl, rfl⟩
                refine ⟨Nat.le_max_left _ _,
                  (fun c hc hcur => by injection hc with ec; subst ec; exact joinAbsList_sound_left hcur hj),
                  (fun hsd hdh => ?_)⟩
                have hdeq : d = start := by omega
                subst hdeq
                rcases removeAt_listRefines hlist hrem with ⟨a0, ar0, hrm0, hva, hrar⟩
                rw [hrm] at hrm0
                simp only [Option.some.injEq, Prod.mk.injEq] at hrm0
                rcases hrm0 with ⟨rfl, rfl⟩
                exact ⟨joinAbsList_sound_right (as := cur) (bs := item :: r') ⟨hva, hrar⟩ hj,
                  Nat.le_trans (Nat.add_le_add_right hva.2.1 _) (Nat.le_max_right _ _)⟩
          · simp only [hge, ↓reduceIte] at hcall
            let mp1 := max curMp (item.maxLen + start)
            cases accStk with
            | none =>
              have ⟨hmp, hcarry, hfut⟩ := ih (start + 1) (some (item :: r')) mp1 outStk outMp (by omega)
                (fun c hc => by injection hc with ec; subst ec; exact hcandLen) hcall
              refine ⟨Nat.le_trans (Nat.le_max_left _ _) hmp, (fun _ h => by cases h), (fun hsd hdh => ?_)⟩
              by_cases hdeq : d = start
              · subst hdeq
                rcases removeAt_listRefines hlist hrem with ⟨a0, ar0, hrm0, hva, hrar⟩
                rw [hrm] at hrm0
                simp only [Option.some.injEq, Prod.mk.injEq] at hrm0
                rcases hrm0 with ⟨rfl, rfl⟩
                exact ⟨hcarry (item :: r') rfl ⟨hva, hrar⟩,
                  Nat.le_trans (Nat.le_trans (Nat.add_le_add_right hva.2.1 _) (Nat.le_max_right _ _)) hmp⟩
              · exact hfut (by omega) hdh
            | some cur =>
              have hcurLen : cur.length = (item :: r').length := (hlenAcc cur rfl).trans hcandLen.symm
              rcases joinAbsList_of_length_eq cur (item :: r') hcurLen with ⟨joined, hj, hjLen⟩
              simp only [hj] at hcall
              have ⟨hmp, hcarry, hfut⟩ := ih (start + 1) (some joined) mp1 outStk outMp (by omega)
                (fun c hc => by injection hc with ec; subst ec; exact hjLen.trans (hlenAcc cur rfl)) hcall
              refine ⟨Nat.le_trans (Nat.le_max_left _ _) hmp, ?_, fun hsd hdh => ?_⟩
              · intro c hc hcur
                injection hc with ec; subst ec
                exact hcarry joined rfl (joinAbsList_sound_left hcur hj)
              · by_cases hdeq : d = start
                · subst hdeq
                  rcases removeAt_listRefines hlist hrem with ⟨a0, ar0, hrm0, hva, hrar⟩
                  rw [hrm] at hrm0
                  simp only [Option.some.injEq, Prod.mk.injEq] at hrm0
                  rcases hrm0 with ⟨rfl, rfl⟩
                  exact ⟨hcarry joined rfl (joinAbsList_sound_right (as := cur) (bs := item :: r') ⟨hva, hrar⟩ hj),
                    Nat.le_trans (Nat.le_trans (Nat.add_le_add_right hva.2.1 _) (Nat.le_max_right _ _)) hmp⟩
                · exact hfut (by omega) hdh
    exact (hstep (hi + 1 - lo) lo none 0 stk' mp rfl (fun _ h => by cases h) hsym).2.2 hlo hhi

private theorem byteArray_size_foldl_push {α : Type} (xs : List α) (f : α → UInt8) (acc : ByteArray) :
    (xs.foldl (fun out x => out.push (f x)) acc).size = acc.size + xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (acc.push (f x))]
    have hp : (acc.push (f x)).size = acc.size + 1 := by
      cases acc; simp [ByteArray.push, ByteArray.size]
    omega

private theorem reverseBytes_size (bs : ByteArray) : (reverseBytes bs).size = bs.size := by
  unfold reverseBytes
  have hId : (Id.run do
      let n := bs.size
      let mut out := ByteArray.emptyWithCapacity n
      for i in [:n] do
        out := out.push (bs.get! (n - 1 - i))
      return out) =
    (List.range' 0 bs.size).foldl (fun out i => out.push (bs.get! (bs.size - 1 - i))) (ByteArray.emptyWithCapacity bs.size) := by
    simp [Id.run]; rfl
  rw [hId, byteArray_size_foldl_push]
  simp [ByteArray.emptyWithCapacity]; rfl

private theorem invertBytes_size (bs : ByteArray) : (invertBytes bs).size = bs.size := by
  unfold invertBytes
  have hId : (Id.run do
      let mut out := ByteArray.emptyWithCapacity bs.size
      for i in [:bs.size] do
        out := out.push (bs.get! i ^^^ 0xff)
      return out) =
    (List.range' 0 bs.size).foldl (fun out i => out.push (bs.get! i ^^^ 0xff)) (ByteArray.emptyWithCapacity bs.size) := by
    simp [Id.run]; rfl
  rw [hId, byteArray_size_foldl_push]
  simp [ByteArray.emptyWithCapacity]; rfl

private theorem zipBytes_size {f : UInt8 → UInt8 → UInt8} {a b r : ByteArray}
    (h : zipBytes f a b = some r) : a.size = b.size ∧ r.size = a.size := by
  unfold zipBytes at h
  split at h
  · cases h
  · next hne =>
    have hab : a.size = b.size := by simp at hne; exact hne
    injection h with hr; subst hr
    refine ⟨hab, ?_⟩
    have hId : (Id.run do
        let mut out := ByteArray.emptyWithCapacity a.size
        for i in [:a.size] do
          out := out.push (f (a.get! i) (b.get! i))
        return out) =
      (List.range' 0 a.size).foldl (fun out i => out.push (f (a.get! i) (b.get! i))) (ByteArray.emptyWithCapacity a.size) := by
      simp [Id.run]; rfl
    rw [hId, byteArray_size_foldl_push]
    simp [ByteArray.emptyWithCapacity]; rfl

private theorem array_size_foldl_set! {α : Type} [Inhabited α] (xs : List Nat) (f : Array α → Nat → Array α)
    (hpres : ∀ (arr : Array α) (i : Nat), (f arr i).size = arr.size) (acc : Array α) :
    (xs.foldl f acc).size = acc.size := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih, hpres]

private theorem array_size_foldl_pair {α β : Type} (xs : List Nat) (f : Array α × β → Nat → Array α × β)
    (hpres : ∀ (p : Array α × β) (i : Nat), (f p i).fst.size = p.fst.size) (st : Array α × β) :
    (xs.foldl f st).fst.size = st.fst.size := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih, hpres]

private theorem binaryShiftLeft_size (src : ByteArray) (n : Nat) :
    (binaryShiftLeft src n).size = src.size := by
  unfold binaryShiftLeft
  split
  · rfl
  · dsimp only
    by_cases h1 : n / 8 < src.size <;> by_cases h2 : (n % 8 != 0) = true
    · simp [Id.run, h1, h2, Array.set!]; dsimp only [Pure.pure, Bind.bind]
      refine (array_size_foldl_pair _ _ ?_ (_, (0 : UInt8))).trans ?_
      · intro _ _; exact Array.size_setIfInBounds
      · exact (array_size_foldl_set! _ _ (fun _ _ => Array.size_setIfInBounds) _).trans Array.size_replicate
    · simp [Id.run, h1, h2, Array.set!]; dsimp only [Pure.pure, Bind.bind]
      exact (array_size_foldl_set! _ _ (fun _ _ => Array.size_setIfInBounds) _).trans Array.size_replicate
    · simp [Id.run, h1, h2, Array.set!]; dsimp only [Pure.pure, Bind.bind]
      refine (array_size_foldl_pair _ _ ?_ (_, (0 : UInt8))).trans Array.size_replicate
      intro _ _; exact Array.size_setIfInBounds
    · simp [Id.run, h1, h2]; dsimp only [Pure.pure, Bind.bind]
      exact Array.size_replicate

private theorem binaryShiftRight_size (src : ByteArray) (n : Nat) :
    (binaryShiftRight src n).size = src.size := by
  unfold binaryShiftRight
  split
  · rfl
  · dsimp only
    by_cases h1 : n / 8 < src.size <;> by_cases h2 : (n % 8 != 0) = true
    · simp [Id.run, h1, h2, Array.set!]; dsimp only [Pure.pure, Bind.bind]
      refine (array_size_foldl_pair _ _ ?_ (_, (0 : UInt8))).trans ?_
      · intro _ _; exact Array.size_setIfInBounds
      · exact (array_size_foldl_set! _ _ (fun _ _ => Array.size_setIfInBounds) _).trans Array.size_replicate
    · simp [Id.run, h1, h2, Array.set!]; dsimp only [Pure.pure, Bind.bind]
      exact (array_size_foldl_set! _ _ (fun _ _ => Array.size_setIfInBounds) _).trans Array.size_replicate
    · simp [Id.run, h1, h2, Array.set!]; dsimp only [Pure.pure, Bind.bind]
      refine (array_size_foldl_pair _ _ ?_ (_, (0 : UInt8))).trans Array.size_replicate
      intro _ _; exact Array.size_setIfInBounds
    · simp [Id.run, h1, h2]; dsimp only [Pure.pure, Bind.bind]
      exact Array.size_replicate

private theorem hash256_size (msg : ByteArray) : (Sha256.hash256 msg).size = 32 := by
  unfold Sha256.hash256; exact sha256_size _

private theorem mul_mem_corners {alo a ahi blo b bhi : Int}
    (ha1 : alo ≤ a) (ha2 : a ≤ ahi) (hb1 : blo ≤ b) (hb2 : b ≤ bhi) :
    min (min (alo * blo) (alo * bhi)) (min (ahi * blo) (ahi * bhi)) ≤ a * b ∧
    a * b ≤ max (max (alo * blo) (alo * bhi)) (max (ahi * blo) (ahi * bhi)) := by
  have hrow : ∀ x : Int, min (x * blo) (x * bhi) ≤ x * b ∧ x * b ≤ max (x * blo) (x * bhi) := by
    intro x
    by_cases hx : 0 ≤ x
    · have h1 := Int.mul_le_mul_of_nonneg_left hb1 hx
      have h2 := Int.mul_le_mul_of_nonneg_left hb2 hx
      omega
    · have h1 := Int.mul_le_mul_of_nonpos_left (by omega : x ≤ 0) hb1
      have h2 := Int.mul_le_mul_of_nonpos_left (by omega : x ≤ 0) hb2
      omega
  have hcol : ∀ y : Int, min (alo * y) (ahi * y) ≤ a * y ∧ a * y ≤ max (alo * y) (ahi * y) := by
    intro y
    by_cases hy : 0 ≤ y
    · have h1 := Int.mul_le_mul_of_nonneg_right ha1 hy
      have h2 := Int.mul_le_mul_of_nonneg_right ha2 hy
      omega
    · have h1 := Int.mul_le_mul_of_nonpos_right ha1 (by omega : y ≤ 0)
      have h2 := Int.mul_le_mul_of_nonpos_right ha2 (by omega : y ≤ 0)
      omega
  have ⟨h1, h2⟩ := hcol b
  have ⟨h3, h4⟩ := hrow alo
  have ⟨h5, h6⟩ := hrow ahi
  omega

private theorem tdiv_natAbs_le (a b : Int) : (Int.tdiv a b).natAbs ≤ a.natAbs := by
  rw [Int.natAbs_tdiv]
  exact Nat.div_le_self a.natAbs b.natAbs

private theorem tdiv_mem_corners {alo a ahi blo b bhi : Int}
    (ha1 : alo ≤ a) (ha2 : a ≤ ahi) (hb1 : blo ≤ b) (hb2 : b ≤ bhi) :
    (blo ≤ 0 ∧ 0 ≤ bhi →
      -(Int.ofNat (max alo.natAbs ahi.natAbs)) ≤ Int.tdiv a b ∧
      Int.tdiv a b ≤ Int.ofNat (max alo.natAbs ahi.natAbs)) ∧
    (¬ (blo ≤ 0 ∧ 0 ≤ bhi) →
      min (min (Int.tdiv alo blo) (Int.tdiv alo bhi)) (min (Int.tdiv ahi blo) (Int.tdiv ahi bhi)) ≤ Int.tdiv a b ∧
      Int.tdiv a b ≤ max (max (Int.tdiv alo blo) (Int.tdiv alo bhi)) (max (Int.tdiv ahi blo) (Int.tdiv ahi bhi))) := by
  constructor
  · intro _
    have hna := tdiv_natAbs_le a b
    have ham : a.natAbs ≤ max alo.natAbs ahi.natAbs := by omega
    have hle : (Int.tdiv a b).natAbs ≤ max alo.natAbs ahi.natAbs := Nat.le_trans hna ham
    simp only [Int.ofNat_eq_natCast]; omega
  · intro hnot
    have hmonoNum : ∀ d : Int, 0 < d → ∀ x y : Int, x ≤ y → Int.tdiv x d ≤ Int.tdiv y d := by
      intro d hd x y hxy
      have hd0 : d = (d.toNat : Int) := by omega
      rw [hd0]
      cases x with
      | ofNat m =>
        cases y with
        | ofNat n =>
          have hmn : m ≤ n := by simp only [Int.ofNat_eq_natCast] at hxy; omega
          exact Int.ofNat_le.mpr (Nat.div_le_div_right hmn)
        | negSucc n => simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hxy; omega
      | negSucc m =>
        cases y with
        | ofNat n =>
          have h1 : Int.tdiv (Int.negSucc m) (d.toNat : Int) ≤ 0 := by
            change -(((m + 1) / d.toNat : Nat) : Int) ≤ 0
            exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)
          have h2 : 0 ≤ Int.tdiv (Int.ofNat n) (d.toNat : Int) := Int.natCast_nonneg _
          exact Int.le_trans h1 h2
        | negSucc n =>
          have hnm : n ≤ m := by simp only [Int.negSucc_eq] at hxy; omega
          change -(((m + 1) / d.toNat : Nat) : Int) ≤ -(((n + 1) / d.toNat : Nat) : Int)
          have hdiv : (n + 1) / d.toNat ≤ (m + 1) / d.toNat := Nat.div_le_div_right (by omega)
          omega
    have hmonoDenPos : ∀ x : Int, ∀ d1 d2 : Int, 0 < d1 → d1 ≤ d2 →
        (0 ≤ x → Int.tdiv x d2 ≤ Int.tdiv x d1) ∧ (x ≤ 0 → Int.tdiv x d1 ≤ Int.tdiv x d2) := by
      intro x d1 d2 hd1 h12
      have h1 : d1 = (d1.toNat : Int) := by omega
      have h2 : d2 = (d2.toNat : Int) := by omega
      have hpos1 : 0 < d1.toNat := by omega
      have hle12 : d1.toNat ≤ d2.toNat := by omega
      constructor
      · intro hx
        have hx0 : x = (x.toNat : Int) := by omega
        rw [hx0, h1, h2]
        exact Int.ofNat_le.mpr (Nat.div_le_div_left hle12 hpos1)
      · intro hx
        cases x with
        | ofNat n =>
          have hn : n = 0 := by simp only [Int.ofNat_eq_natCast] at hx; omega
          subst hn; rw [h1, h2]; simp
        | negSucc m =>
          rw [h1, h2]
          change -(((m + 1) / d1.toNat : Nat) : Int) ≤ -(((m + 1) / d2.toNat : Nat) : Int)
          have hdiv := Nat.div_le_div_left (a := m + 1) hle12 hpos1
          omega
    by_cases hpos : 0 < blo
    · have haL := hmonoNum b (by omega) alo a ha1
      have haR := hmonoNum b (by omega) a ahi ha2
      have hloB1 := hmonoDenPos alo blo b hpos hb1
      have hloB2 := hmonoDenPos alo b bhi (by omega) hb2
      have hhiB1 := hmonoDenPos ahi blo b hpos hb1
      have hhiB2 := hmonoDenPos ahi b bhi (by omega) hb2
      have h1 : min (Int.tdiv alo blo) (Int.tdiv alo bhi) ≤ Int.tdiv alo b := by
        by_cases h0 : 0 ≤ alo
        · exact Int.le_trans (Int.min_le_right _ _) (hloB2.1 h0)
        · exact Int.le_trans (Int.min_le_left _ _) (hloB1.2 (by omega))
      have h2 : Int.tdiv ahi b ≤ max (Int.tdiv ahi blo) (Int.tdiv ahi bhi) := by
        by_cases h0 : 0 ≤ ahi
        · exact Int.le_trans (hhiB1.1 h0) (Int.le_max_left _ _)
        · exact Int.le_trans (hhiB2.2 (by omega)) (Int.le_max_right _ _)
      omega
    · have hneg : bhi < 0 := by omega
      have hnegDiv : ∀ x d : Int, Int.tdiv x d = -(Int.tdiv x (-d)) := by
        intro x d; rw [Int.tdiv_neg, Int.neg_neg]
      rw [hnegDiv a b, hnegDiv alo blo, hnegDiv alo bhi, hnegDiv ahi blo, hnegDiv ahi bhi]
      have haL := hmonoNum (-b) (by omega) alo a ha1
      have haR := hmonoNum (-b) (by omega) a ahi ha2
      have hloB1 := hmonoDenPos alo (-bhi) (-b) (by omega) (by omega)
      have hloB2 := hmonoDenPos alo (-b) (-blo) (by omega) (by omega)
      have hhiB1 := hmonoDenPos ahi (-bhi) (-b) (by omega) (by omega)
      have hhiB2 := hmonoDenPos ahi (-b) (-blo) (by omega) (by omega)
      have h1 : min (Int.tdiv alo (-bhi)) (Int.tdiv alo (-blo)) ≤ Int.tdiv alo (-b) := by
        by_cases h0 : 0 ≤ alo
        · exact Int.le_trans (Int.min_le_right _ _) (hloB2.1 h0)
        · exact Int.le_trans (Int.min_le_left _ _) (hloB1.2 (by omega))
      have h2 : Int.tdiv ahi (-b) ≤ max (Int.tdiv ahi (-bhi)) (Int.tdiv ahi (-blo)) := by
        by_cases h0 : 0 ≤ ahi
        · exact Int.le_trans (hhiB1.1 h0) (Int.le_max_left _ _)
        · exact Int.le_trans (hhiB2.2 (by omega)) (Int.le_max_right _ _)
      omega

private theorem tmod_mem_bounds {alo a ahi blo b bhi : Int}
    (ha1 : alo ≤ a) (ha2 : a ≤ ahi) (hb1 : blo ≤ b) (hb2 : b ≤ bhi) (hbne : b ≠ 0) :
    let maxM : Int := Int.ofNat (max blo.natAbs bhi.natAbs) - 1
    let rlo := if 0 ≤ alo then 0 else max alo (-maxM)
    let rhi := if ahi ≤ 0 then 0 else min ahi maxM
    rlo ≤ Int.tmod a b ∧ Int.tmod a b ≤ rhi := by
  intro maxM rlo rhi
  have hbAbs : 1 ≤ b.natAbs ∧ b.natAbs ≤ max blo.natAbs bhi.natAbs := by omega
  have hmodLt : (Int.tmod a b).natAbs < b.natAbs := by
    rw [Int.natAbs_tmod]; exact Nat.mod_lt a.natAbs (by omega)
  have hmodLeA : (Int.tmod a b).natAbs ≤ a.natAbs := by
    rw [Int.natAbs_tmod]; exact Nat.mod_le a.natAbs b.natAbs
  have hmodLeM : (Int.tmod a b).natAbs ≤ max blo.natAbs bhi.natAbs - 1 := by omega
  have hsignPos : 0 ≤ a → 0 ≤ Int.tmod a b := fun h => Int.tmod_nonneg b h
  have hsignNeg : a ≤ 0 → Int.tmod a b ≤ 0 := by
    intro h
    have hnn := Int.tmod_nonneg b (show 0 ≤ -a by omega)
    rw [Int.neg_tmod] at hnn; omega
  have hmaxM : maxM = ((max blo.natAbs bhi.natAbs : Nat) : Int) - 1 := rfl
  by_cases ha : 0 ≤ a
  · have hnn := hsignPos ha
    have h1 : Int.tmod a b ≤ a := by omega
    have h2 : Int.tmod a b ≤ maxM := by rw [hmaxM]; omega
    simp only [rlo, rhi]
    split <;> split <;> omega
  · have hnp := hsignNeg (by omega)
    have h1 : a ≤ Int.tmod a b := by omega
    have h2 : -maxM ≤ Int.tmod a b := by rw [hmaxM]; omega
    simp only [rlo, rhi]
    split <;> split <;> omega

private theorem rshift_mem_bounds {vlo v vhi : Int} {loS s : Nat}
    (hv1 : vlo ≤ v) (hv2 : v ≤ vhi) (hs : loS ≤ s) :
    min (if vlo < 0 then -1 else 0) (Int.fdiv vlo (Int.ofNat (2 ^ loS))) ≤
      Int.fdiv v (Int.ofNat (2 ^ s)) ∧
    Int.fdiv v (Int.ofNat (2 ^ s)) ≤
      max (if vhi < 0 then -1 else 0) (Int.fdiv vhi (Int.ofNat (2 ^ loS))) := by
  have hpowPos : ∀ n, (0 : Int) < (2 ^ n : Nat) := fun n => Int.natCast_pos.mpr (Nat.two_pow_pos n)
  have hpowLe : (2 ^ loS : Nat) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
  have hfEqEdiv : ∀ (x : Int) (d : Nat), 0 < d → Int.fdiv x (Int.ofNat d) = x / (d : Int) := by
    intro x d hd
    cases d with
    | zero => omega
    | succ d' =>
      cases x with
      | ofNat m => cases m with | zero => simp [Int.fdiv] | succ _ => rfl
      | negSucc m => rfl
  rw [hfEqEdiv v (2 ^ s) (Nat.two_pow_pos s),
      hfEqEdiv vlo (2 ^ loS) (Nat.two_pow_pos loS),
      hfEqEdiv vhi (2 ^ loS) (Nat.two_pow_pos loS)]
  have h1 : vlo / ((2 ^ s : Nat) : Int) ≤ v / ((2 ^ s : Nat) : Int) := Int.ediv_le_ediv (hpowPos s) hv1
  have h2 : v / ((2 ^ s : Nat) : Int) ≤ vhi / ((2 ^ s : Nat) : Int) := Int.ediv_le_ediv (hpowPos s) hv2
  have hdivDen : ∀ (x : Int),
      (0 ≤ x → 0 ≤ x / ((2 ^ s : Nat) : Int) ∧ x / ((2 ^ s : Nat) : Int) ≤ x / ((2 ^ loS : Nat) : Int)) ∧
      (x < 0 → x / ((2 ^ loS : Nat) : Int) ≤ x / ((2 ^ s : Nat) : Int) ∧ x / ((2 ^ s : Nat) : Int) ≤ -1) := by
    intro x
    constructor
    · intro hx
      have hx0 : x = (x.toNat : Int) := by omega
      rw [hx0]
      exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.div_le_div_left hpowLe (Nat.two_pow_pos loS))⟩
    · intro hx
      cases x with
      | ofNat n => simp only [Int.ofNat_eq_natCast] at hx; omega
      | negSucc m =>
        have hEq : ∀ (d : Nat), 0 < d → Int.negSucc m / (d : Int) = -(((m / d : Nat) : Int) + 1) := by
          intro d hd; cases d with | zero => omega | succ d' => rfl
        rw [hEq (2 ^ loS) (Nat.two_pow_pos loS), hEq (2 ^ s) (Nat.two_pow_pos s)]
        have hle : ((m / 2 ^ s : Nat) : Int) ≤ ((m / 2 ^ loS : Nat) : Int) :=
          Int.ofNat_le.mpr (Nat.div_le_div_left (a := m) hpowLe (Nat.two_pow_pos loS))
        have hnn : (0 : Int) ≤ ((m / 2 ^ s : Nat) : Int) := Int.natCast_nonneg _
        omega
  constructor
  · by_cases h0 : 0 ≤ vlo
    · have ⟨ha, _⟩ := (hdivDen vlo).1 h0
      have hn : ¬ (vlo < 0) := by omega
      simp only [hn, ↓reduceIte]; omega
    · have ⟨ha, _⟩ := (hdivDen vlo).2 (by omega)
      have hn : vlo < 0 := by omega
      simp only [hn, ↓reduceIte]; omega
  · by_cases h0 : 0 ≤ vhi
    · have ⟨_, hb⟩ := (hdivDen vhi).1 h0
      have hn : ¬ (vhi < 0) := by omega
      simp only [hn, ↓reduceIte]; omega
    · have ⟨_, hb⟩ := (hdivDen vhi).2 (by omega)
      have hn : vhi < 0 := by omega
      simp only [hn, ↓reduceIte]; omega

private theorem ba_size_append_eq (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  change (a ++ b).data.size = a.data.size + b.data.size
  rw [ba_data_append, Array.size_append]

private theorem ba_append_empty_eq (a : ByteArray) : a ++ ByteArray.empty = a := by
  apply ba_ext
  rw [ba_data_append]
  exact Array.append_empty

private theorem byteAt_extract_last {v : ByteArray} {k : Nat} (hk : k < v.size) :
    0 < (v.extract k v.size).size ∧
    byteAt (v.extract k v.size) ((v.extract k v.size).size - 1) = byteAt v (v.size - 1) := by
  have hsz : (v.extract k v.size).size = v.size - k := by
    rw [ba_size_extract v k v.size (Nat.le_of_lt hk), Nat.min_eq_left (Nat.le_refl _)]
  refine ⟨by omega, ?_⟩
  rw [hsz]
  unfold byteAt Array.getD
  have hlt1 : v.size - k - 1 < (v.extract k v.size).data.size := by
    change v.size - k - 1 < (v.extract k v.size).size; omega
  have hlt2 : v.size - 1 < v.data.size := by change v.size - 1 < v.size; omega
  simp only [hlt1, hlt2, ↓reduceDIte]
  have hdata := ba_data_extract v k v.size (Nat.le_of_lt hk)
  have hget : ∀ (arr : Array UInt8) (h : arr = v.data.extract k v.size) (i : Nat) (hi : i < arr.size),
      arr[i]'hi = v.data[k + i]'(by rw [h, Array.size_extract] at hi; omega) := by
    intro arr h i hi; subst h; exact Array.getElem_extract (by omega)
  change (v.extract k v.size).data[v.size - k - 1]'hlt1 = v.data[v.size - 1]'hlt2
  rw [hget (v.extract k v.size).data hdata (v.size - k - 1) hlt1]
  congr 1; omega

private theorem byteArray_append_tail_right {a b : ByteArray} (hb : 0 < b.size) :
    0 < (a ++ b).size ∧ byteAt (a ++ b) ((a ++ b).size - 1) = byteAt b (b.size - 1) := by
  have hsz : (a ++ b).size = a.size + b.size := ba_size_append_eq a b
  refine ⟨by omega, ?_⟩
  rw [hsz]
  unfold byteAt Array.getD
  have hlt1 : a.size + b.size - 1 < (a ++ b).data.size := by change a.size + b.size - 1 < (a ++ b).size; omega
  have hlt2 : b.size - 1 < b.data.size := by change b.size - 1 < b.size; omega
  simp only [hlt1, hlt2, ↓reduceDIte]
  have hdata := ba_data_append a b
  have hget : ∀ (arr : Array UInt8) (h : arr = a.data ++ b.data) (i : Nat) (hi : i < arr.size) (hge : a.data.size ≤ i),
      arr[i]'hi = b.data[i - a.data.size]'(by rw [h, Array.size_append] at hi; omega) := by
    intro arr h i hi hge; subst h; exact Array.getElem_append_right hge
  change (a ++ b).data[a.size + b.size - 1]'hlt1 = b.data[b.size - 1]'hlt2
  rw [hget (a ++ b).data hdata (a.size + b.size - 1) hlt1 (by change a.size ≤ a.size + b.size - 1; omega)]
  congr 1; change a.size + b.size - 1 - a.size = b.size - 1; omega

private theorem padScriptNum_size_and_tail {z : Int} {targetLen : Nat} {padded : ByteArray}
    (hpad : padScriptNum (encodeScriptNum z) targetLen = some padded) :
    padded.size = targetLen ∧
    (targetLen ≥ 1 → 0 ≤ z → z < Int.ofNat (2 ^ (8 * (targetLen - 1))) →
      byteAt padded (padded.size - 1) = 0x00) := by
  unfold padScriptNum padScriptNumBytes at hpad
  split at hpad
  · simp at hpad
  · split at hpad
    · next hnotgt heqLen =>
      simp only [Option.map_some, Option.some.injEq] at hpad
      subst hpad
      have hlen : (encodeScriptNum z).size = targetLen := by
        simpa using eq_of_beq heqLen
      refine ⟨by simpa using hlen, ?_⟩
      intro hge1 hnn hlt
      cases z with
      | negSucc _ => simp only [Int.negSucc_eq] at hnn; omega
      | ofNat n =>
        cases n with
        | zero =>
          have h0 : (encodeScriptNum (Int.ofNat 0)).size = 0 := rfl
          rw [h0] at hlen; omega
        | succ k =>
          have hlenBound : ∀ (L m : Nat), m < 2 ^ (8 * L) → (encodeNatLE m).length ≤ L := by
            intro L
            induction L with
            | zero =>
              intro m hm
              have h1 : 2 ^ (8 * 0) = 1 := rfl
              have hm0 : m = 0 := by omega
              subst hm0; unfold encodeNatLE; simp
            | succ l ih =>
              intro m hm
              by_cases hm0 : m = 0
              · subst hm0; unfold encodeNatLE; simp
              · by_cases hlt256 : m < 256
                · rw [encodeNatLE_lt_256 m (by omega) hlt256]; simp
                · rw [encodeNatLE_ge_256 m (by omega)]
                  simp only [List.length_cons]
                  have hdiv : m / 256 < 2 ^ (8 * l) := by
                    have hpow : 2 ^ (8 * (l + 1)) = 256 * 2 ^ (8 * l) := by
                      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
                    omega
                  exact Nat.succ_le_succ (ih (m / 256) hdiv)
          have hkLt : k + 1 < 2 ^ (8 * (targetLen - 1)) := Int.ofNat_lt.mp hlt
          have hnatLe : (encodeNatLE (k + 1)).length ≤ targetLen - 1 :=
            hlenBound (targetLen - 1) (k + 1) hkLt
          have hattachLast : ∀ (bs : List UInt8), bs ≠ [] →
              (hlenA : (attachSign false bs).length = bs.length + 1) →
              (attachSign false bs)[(attachSign false bs).length - 1]'(by omega) = 0x00 := by
            intro bs
            induction bs with
            | nil => intro h; exact absurd rfl h
            | cons b tail ih =>
              intro _ hlenA
              cases tail with
              | nil =>
                simp only [attachSign, List.length_singleton] at hlenA ⊢
                split at hlenA
                · next hge => simp [hge]
                · next hlt' => simp [hlt'] at hlenA
              | cons b' rest =>
                simp only [attachSign, List.length_cons] at hlenA ⊢
                have hlenSub : (attachSign false (b' :: rest)).length = (b' :: rest).length + 1 := by
                  simp only [List.length_cons] at hlenA ⊢; omega
                have hih := ih (by simp) hlenSub
                have hposA : (attachSign false (b' :: rest)).length ≥ 1 := by
                  have hne' := attachSign_length_eq false (b' :: rest)
                  simp only [List.length_cons] at hne'; omega
                have hsub1 : (attachSign false (b' :: rest)).length + 1 - 1 =
                    ((attachSign false (b' :: rest)).length - 1) + 1 := by omega
                simpa [hsub1] using hih
          have hneE := encodeNatLE_ne_nil (k + 1) (by omega)
          have hlenEq : (attachSign false (encodeNatLE (k + 1))).length = targetLen := by
            have h1 : (encodeScriptNum (Int.ofNat (k + 1))).data.size = targetLen := hlen
            simpa [encodeScriptNum, encodeScriptNumBytes] using h1
          have hsb : signExtraByte (encodeNatLE (k + 1)) ≤ 1 := by
            have hgen : ∀ l : List UInt8, signExtraByte l ≤ 1 := by
              intro l; induction l with
              | nil => exact Nat.zero_le 1
              | cons _ t iht => cases t with | nil => simp only [signExtraByte]; split <;> omega | cons _ _ => exact iht
            exact hgen _
          have hlenAtt := attachSign_length_eq false (encodeNatLE (k + 1))
          have hplus1 : (attachSign false (encodeNatLE (k + 1))).length = (encodeNatLE (k + 1)).length + 1 := by omega
          have hlast := hattachLast (encodeNatLE (k + 1)) hneE hplus1
          unfold byteAt Array.getD
          have hsz' : (ByteArray.mk (encodeScriptNum (Int.ofNat (k + 1))).data.toList.toArray).size = targetLen := by
            simpa using hlen
          have hidx : (ByteArray.mk (encodeScriptNum (Int.ofNat (k + 1))).data.toList.toArray).size - 1 <
              (ByteArray.mk (encodeScriptNum (Int.ofNat (k + 1))).data.toList.toArray).data.size := by
            change (ByteArray.mk _).size - 1 < (ByteArray.mk _).size; rw [hsz']; omega
          simp only [hidx, ↓reduceDIte]
          change (encodeScriptNum (Int.ofNat (k + 1))).data.toList.toArray[(ByteArray.mk (encodeScriptNum (Int.ofNat (k + 1))).data.toList.toArray).size - 1]'hidx = 0x00
          have hidxEq : (ByteArray.mk (encodeScriptNum (Int.ofNat (k + 1))).data.toList.toArray).size - 1 =
              (attachSign false (encodeNatLE (k + 1))).length - 1 := by rw [hsz', hlenEq]
          simp only [List.getElem_toArray, hidxEq]
          exact hlast
    · next hnotgt hneLen =>
      simp only [Option.map_some, Option.some.injEq] at hpad
      subst hpad
      have hlen : (encodeScriptNum z).data.toList.length < targetLen := by
        have h1 : ¬ ((encodeScriptNum z).data.toList.length > targetLen) := hnotgt
        have h2 : (encodeScriptNum z).data.toList.length ≠ targetLen := fun h => hneLen (beq_iff_eq.mpr h)
        omega
      have hspLen : ∀ bs : List UInt8, (splitSign bs).2.length = bs.length := by
        intro bs; induction bs with
        | nil => rfl
        | cons _ t ih => cases t with | nil => rfl | cons _ _ => simpa [splitSign] using ih
      have hmagLe : (splitSign (encodeScriptNum z).data.toList).2.length < targetLen := by
        rw [hspLen]; exact hlen
      have hsz : (ByteArray.mk ((splitSign (encodeScriptNum z).data.toList).2 ++
          List.replicate (targetLen - (splitSign (encodeScriptNum z).data.toList).2.length - 1) 0x00 ++
          [if (splitSign (encodeScriptNum z).data.toList).1 = true then 0x80 else 0x00]).toArray).size = targetLen := by
        simp [ByteArray.size]; omega
      refine ⟨hsz, ?_⟩
      intro hge1 hnn _
      have hnegFalse : (splitSign (encodeScriptNum z).data.toList).1 = false := by
        cases z with
        | negSucc _ => simp only [Int.negSucc_eq] at hnn; omega
        | ofNat n =>
          cases n with
          | zero => rfl
          | succ k =>
            have h := splitSign_attachSign false (encodeNatLE (k + 1)) (encodeNatLE_ne_nil (k + 1) (by omega))
            simpa [encodeScriptNum, encodeScriptNumBytes] using h.1
      unfold byteAt Array.getD
      have hszArr : ((splitSign (encodeScriptNum z).data.toList).2 ++
          List.replicate (targetLen - (splitSign (encodeScriptNum z).data.toList).2.length - 1) 0x00 ++
          [if (splitSign (encodeScriptNum z).data.toList).1 = true then 0x80 else 0x00]).toArray.size = targetLen := by
        simpa [ByteArray.size] using hsz
      have hidx : targetLen - 1 < ((splitSign (encodeScriptNum z).data.toList).2 ++
          List.replicate (targetLen - (splitSign (encodeScriptNum z).data.toList).2.length - 1) 0x00 ++
          [if (splitSign (encodeScriptNum z).data.toList).1 = true then 0x80 else 0x00]).toArray.size := by
        rw [hszArr]; omega
      rw [hsz]
      simp only [hidx, ↓reduceDIte]
      have hlast : ∀ (xs : List UInt8) (b : UInt8) (h : (xs ++ [b]).length - 1 < (xs ++ [b]).toArray.size),
          (xs ++ [b]).toArray[(xs ++ [b]).length - 1]'h = b := by
        intro xs b h
        simp [List.getElem_append_right]
      have heqLen : ((splitSign (encodeScriptNum z).data.toList).2 ++
          List.replicate (targetLen - (splitSign (encodeScriptNum z).data.toList).2.length - 1) 0x00 ++
          [if (splitSign (encodeScriptNum z).data.toList).1 = true then 0x80 else 0x00]).length = targetLen := by
        simpa [ByteArray.size] using hsz
      have hres := hlast
        ((splitSign (encodeScriptNum z).data.toList).2 ++
          List.replicate (targetLen - (splitSign (encodeScriptNum z).data.toList).2.length - 1) 0x00)
        (if (splitSign (encodeScriptNum z).data.toList).1 = true then 0x80 else 0x00)
        (by rw [heqLen]; exact hidx)
      simp only [heqLen] at hres
      change ((splitSign (encodeScriptNum z).data.toList).2 ++
          List.replicate (targetLen - (splitSign (encodeScriptNum z).data.toList).2.length - 1) 0x00 ++
          [if (splitSign (encodeScriptNum z).data.toList).1 = true then 0x80 else 0x00]).toArray[targetLen - 1]'hidx = 0x00
      rw [hres, hnegFalse]; rfl

private theorem clampNatRange_mem {lo hi x : Int} {hiB : Nat}
    (h1 : lo ≤ x) (h2 : x ≤ hi) (hnn : 0 ≤ x) (hle : x.toNat ≤ hiB) :
    (clampNatRange lo hi hiB).1 ≤ x.toNat ∧ x.toNat ≤ (clampNatRange lo hi hiB).2 := by
  unfold clampNatRange; dsimp only; constructor <;> (split <;> omega)

private theorem rshift_zero_mem {vlo vhi : Int} {loS : Nat} (hv2 : 0 ≤ vhi) :
    min (if vlo < 0 then -1 else 0) (Int.fdiv vlo (Int.ofNat (2 ^ loS))) ≤ 0 ∧
    0 ≤ max (if vhi < 0 then -1 else 0) (Int.fdiv vhi (Int.ofNat (2 ^ loS))) := by
  have h1 : (if vlo < 0 then (-1 : Int) else 0) ≤ 0 := by split <;> omega
  have h2 : (0 : Int) ≤ (if vhi < 0 then (-1 : Int) else 0) := by split <;> omega
  exact ⟨Int.le_trans (Int.min_le_left _ _) h1, Int.le_trans h2 (Int.le_max_left _ _)⟩

private theorem rshift_clamp_mem {vlo num vhi : Int} {loS : Nat} (hv1 : vlo ≤ num) (hv2 : num ≤ vhi) :
    min (if vlo < 0 then -1 else 0) (Int.fdiv vlo (Int.ofNat (2 ^ loS))) ≤ (if num < 0 then -1 else 0) ∧
    (if num < 0 then -1 else 0) ≤ max (if vhi < 0 then -1 else 0) (Int.fdiv vhi (Int.ofNat (2 ^ loS))) := by
  have h1 : (if vlo < 0 then (-1 : Int) else 0) ≤ (if num < 0 then -1 else 0) := by split <;> split <;> omega
  have h2 : (if num < 0 then (-1 : Int) else 0) ≤ (if vhi < 0 then -1 else 0) := by split <;> split <;> omega
  exact ⟨Int.le_trans (Int.min_le_left _ _) h1, Int.le_trans h2 (Int.le_max_left _ _)⟩

/-- Helper: `stepCost st op = { evalOps := 1 } + stepActiveCost st op` for active non-control-flow ops. -/
private theorem stepCost_active_nonCF {st : VmState} {op : Opcode}
    (hact : executionIsActive st.controlStack = true) (_hcf : isControlFlowOp op = false) :
    stepCost st op = { evalOps := 1 } + stepActiveCost st op := by
  unfold stepCost
  simp only [hact, ↓reduceIte]

private theorem stepOne_active_nonCF {st : VmState} {op : Opcode}
    (hact : executionIsActive st.controlStack = true) (hcf : isControlFlowOp op = false) :
    stepOne st op = stepActive st op := by
  unfold stepOne
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases op <;> simp_all [isControlFlowOp]

/-- **Full Active-ISA Abstract Step Soundness (`absStepActive_sound`):**
    For EVERY active CashVM BCH-2026 opcode `op` handled by `absStepActive`, if concrete state
    `(st, m)` refines abstract state `ast`, `absStepActive env ast op = some ast'`, and
    concrete execution `stepOne st op` does not error, then `(stepOne st op, m + stepCost st op)`
    refines `ast'` — proving both abstract value invariants (`minLen`, `maxLen`, `[lo, hi]`,
    `tailByte?`, `slots17?`) AND sound upper bounds on ALL 6 BCH-2026 cost metrics! -/
theorem absStepActive_sound {env : AbsTxEnv} {senv : SplitEnv}
    {st : VmState} {ast ast' : AbsState} {m : VmMetrics} {op : Opcode}
    (hact : executionIsActive st.controlStack = true)
    (href : absStateRefines env senv st ast m)
    (hstep : absStepActive env ast op = some ast')
    (hok : (stepOne st op).error = none) :
    absStateRefines env senv (stepOne st op) ast' (m + stepCost st op) := by
  have hcf : isControlFlowOp op = false := by
    cases op <;> try rfl
    all_goals simp [absStepActive, absStepActiveDelta] at hstep
  rw [stepOne_active_nonCF hact hcf] at hok ⊢
  rw [stepCost_active_nonCF hact hcf]
  unfold absStepActive at hstep
  cases hd : absStepActiveDelta env ast op with
  | none => simp [hd] at hstep
  | some r =>
    rcases r with ⟨stk', alt', fn', d⟩
    simp only [hd, Option.map_some, Option.some.injEq] at hstep
    subst hstep
    rcases href with ⟨hcfg, hmax10k, htx, hac, hstk, halt, hfn, hm⟩
    have hmLift : ∀ {c : VmMetrics}, c ≤ d →
        m + ({ evalOps := 1 } + c) ≤ ast.metrics + ({ evalOps := 1 } + d) :=
      fun hcost => VmMetrics.add_le_add hm (VmMetrics.add_le_add (VmMetrics.le_refl _) hcost)
    have hstkLen := listRefines_length hstk
    cases op with
    | push kind data =>
      simp only [absStepActiveDelta, Option.some.injEq, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, rfl, rfl, rfl⟩
      simp only [stepActive] at hok ⊢
      split at hok
      · simp [fail] at hok
      · next hminP =>
        obtain ⟨_, hpc, hpcC⟩ := pushChecked_ok hok
        simp only [hminP, ↓reduceIte, hpc, stepActiveCost, hpcC]
        exact ⟨hcfg, hmax10k, htx, hac, ⟨absRefines_exact senv data, hstk⟩, halt, hfn, hmLift (VmMetrics.le_refl _)⟩
    | op1Negate =>
      simp only [absStepActiveDelta, Option.some.injEq, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, rfl, rfl, rfl⟩
      simp only [stepActive, stepActiveCost]
      have hneg1 : ByteArray.mk #[0x81] = encodeScriptNum (-1) := by
        unfold encodeScriptNum encodeScriptNumBytes
        change ByteArray.mk #[0x81] = ByteArray.mk (attachSign true (encodeNatLE 1)).toArray
        rw [encodeNatLE_lt_256 1 (by omega) (by omega)]; rfl
      rw [hneg1]
      exact ⟨hcfg, hmax10k, htx, hac, ⟨absRefines_numExact senv (-1), hstk⟩, halt, hfn, hmLift (VmMetrics.le_refl _)⟩
    | opSmallInt n =>
      simp only [absStepActiveDelta, Option.some.injEq, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, rfl, rfl, rfl⟩
      simp only [stepActive, stepActiveCost]
      exact ⟨hcfg, hmax10k, htx, hac, ⟨absRefines_numExact senv (Int.ofNat n), hstk⟩, halt, hfn, hmLift (VmMetrics.le_refl _)⟩
    | opNop =>
      simp only [absStepActiveDelta, Option.some.injEq, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, rfl, rfl, rfl⟩
      simp only [stepActive, stepActiveCost]
      exact ⟨hcfg, hmax10k, htx, hac, hstk, halt, hfn, hmLift (VmMetrics.le_refl _)⟩
    | opVerify =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons a0 ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons v0 vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨_, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, hs] at hok ⊢
          split at hok
          · next ht =>
            simp only [ht, ↓reduceIte, stepActiveCost]
            exact ⟨hcfg, hmax10k, htx, hac, hvr, halt, hfn, hmLift (VmMetrics.le_refl _)⟩
          · simp [fail] at hok
    | opReturn => simp [absStepActiveDelta] at hd
    | opToAltStack =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons a0 ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons v0 vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨hv0, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, hs, stepActiveCost]
          exact ⟨hcfg, hmax10k, htx, hac, hvr, ⟨hv0, halt⟩, hfn, hmLift (VmMetrics.le_refl _)⟩
    | opFromAltStack =>
      cases ha : ast.altStack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons a0 ar =>
        cases hs : st.altStack with
        | nil => rw [ha, hs] at halt; exact False.elim halt
        | cons v0 vr =>
          rw [ha, hs] at halt; rcases halt with ⟨hv0, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, hs, stepActiveCost]
          exact ⟨hcfg, hmax10k, htx, hac, ⟨hv0, hstk⟩, hvr, hfn, hmLift ⟨Nat.le_refl _, hv0.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | op2Drop =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons a0 ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons a1 ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons v0 vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons v1 vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨_, _, hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, hs, stepActiveCost]
              exact ⟨hcfg, hmax10k, htx, hac, hvr, halt, hfn, hmLift (VmMetrics.le_refl _)⟩
    | op2Dup =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons bA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons aA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons bV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons aV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨hb, ha', hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, hs, stepActiveCost]
              exact ⟨hcfg, hmax10k, htx, hac, ⟨hb, ha', hb, ha', hvr⟩, halt, hfn,
                hmLift ⟨Nat.le_refl _, Nat.add_le_add ha'.2.1 hb.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | op3Dup =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons cA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons bA ar2 => cases ar2 with
          | nil => simp [absStepActiveDelta, ha] at hd
          | cons aA ar =>
            cases hs : st.stack with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk
            | cons cV vr1 => cases vr1 with
              | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
              | cons bV vr2 => cases vr2 with
                | nil => rw [ha, hs] at hstk; exact False.elim hstk.2.2
                | cons aV vr =>
                  rw [ha, hs] at hstk; rcases hstk with ⟨hc, hb, ha', hvr⟩
                  simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
                  rcases hd with ⟨rfl, rfl, rfl, rfl⟩
                  simp only [stepActive, hs, stepActiveCost]
                  exact ⟨hcfg, hmax10k, htx, hac, ⟨hc, hb, ha', hc, hb, ha', hvr⟩, halt, hfn,
                    hmLift ⟨Nat.le_refl _, Nat.add_le_add (Nat.add_le_add ha'.2.1 hb.2.1) hc.2.1,
                            Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | op2Over =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons dA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons cA ar2 => cases ar2 with
          | nil => simp [absStepActiveDelta, ha] at hd
          | cons bA ar3 => cases ar3 with
            | nil => simp [absStepActiveDelta, ha] at hd
            | cons aA ar =>
              cases hs : st.stack with
              | nil => rw [ha, hs] at hstk; exact False.elim hstk
              | cons dV vr1 => cases vr1 with
                | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
                | cons cV vr2 => cases vr2 with
                  | nil => rw [ha, hs] at hstk; exact False.elim hstk.2.2
                  | cons bV vr3 => cases vr3 with
                    | nil => rw [ha, hs] at hstk; exact False.elim hstk.2.2.2
                    | cons aV vr =>
                      rw [ha, hs] at hstk; rcases hstk with ⟨hdV, hc, hb, ha', hvr⟩
                      simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
                      rcases hd with ⟨rfl, rfl, rfl, rfl⟩
                      simp only [stepActive, hs, stepActiveCost]
                      exact ⟨hcfg, hmax10k, htx, hac, ⟨hb, ha', hdV, hc, hb, ha', hvr⟩, halt, hfn,
                        hmLift ⟨Nat.le_refl _, Nat.add_le_add ha'.2.1 hb.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | op2Rot =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons fA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons eA ar2 => cases ar2 with
          | nil => simp [absStepActiveDelta, ha] at hd
          | cons dA ar3 => cases ar3 with
            | nil => simp [absStepActiveDelta, ha] at hd
            | cons cA ar4 => cases ar4 with
              | nil => simp [absStepActiveDelta, ha] at hd
              | cons bA ar5 => cases ar5 with
                | nil => simp [absStepActiveDelta, ha] at hd
                | cons aA ar =>
                  cases hs : st.stack with
                  | nil => rw [ha, hs] at hstk; exact False.elim hstk
                  | cons fV vr1 => cases vr1 with
                    | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
                    | cons eV vr2 => cases vr2 with
                      | nil => rw [ha, hs] at hstk; exact False.elim hstk.2.2
                      | cons dV vr3 => cases vr3 with
                        | nil => rw [ha, hs] at hstk; exact False.elim hstk.2.2.2
                        | cons cV vr4 => cases vr4 with
                          | nil => rw [ha, hs] at hstk; exact False.elim hstk.2.2.2.2
                          | cons bV vr5 => cases vr5 with
                            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2.2.2.2.2
                            | cons aV vr =>
                              rw [ha, hs] at hstk; rcases hstk with ⟨hf, heV, hdV, hc, hb, ha', hvr⟩
                              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
                              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
                              simp only [stepActive, hs, stepActiveCost]
                              exact ⟨hcfg, hmax10k, htx, hac, ⟨hb, ha', hf, heV, hdV, hc, hvr⟩, halt, hfn,
                                hmLift ⟨Nat.le_refl _, Nat.add_le_add ha'.2.1 hb.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | op2Swap =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons dA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons cA ar2 => cases ar2 with
          | nil => simp [absStepActiveDelta, ha] at hd
          | cons bA ar3 => cases ar3 with
            | nil => simp [absStepActiveDelta, ha] at hd
            | cons aA ar =>
              cases hs : st.stack with
              | nil => rw [ha, hs] at hstk; exact False.elim hstk
              | cons dV vr1 => cases vr1 with
                | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
                | cons cV vr2 => cases vr2 with
                  | nil => rw [ha, hs] at hstk; exact False.elim hstk.2.2
                  | cons bV vr3 => cases vr3 with
                    | nil => rw [ha, hs] at hstk; exact False.elim hstk.2.2.2
                    | cons aV vr =>
                      rw [ha, hs] at hstk; rcases hstk with ⟨hdV, hc, hb, ha', hvr⟩
                      simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
                      rcases hd with ⟨rfl, rfl, rfl, rfl⟩
                      simp only [stepActive, hs, stepActiveCost]
                      exact ⟨hcfg, hmax10k, htx, hac, ⟨hb, ha', hdV, hc, hvr⟩, halt, hfn, hmLift (VmMetrics.le_refl _)⟩
    | opIfDup =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons a0 ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons v0 vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨hv0, hvr⟩
          simp only [absStepActiveDelta, ha] at hd
          cases ht : absTruthy a0 with
          | none => simp [ht] at hd
          | some b =>
            have htb := absTruthy_sound hv0 ht
            cases b
            · simp only [ht, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, hs, htb, Bool.false_eq_true, ↓reduceIte, stepActiveCost]
              exact ⟨hcfg, hmax10k, htx, hac, ⟨hv0, hvr⟩, halt, hfn, hmLift (VmMetrics.le_refl _)⟩
            · simp only [ht, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, hs, htb, ↓reduceIte, stepActiveCost]
              exact ⟨hcfg, hmax10k, htx, hac, ⟨hv0, hv0, hvr⟩, halt, hfn,
                hmLift ⟨Nat.le_refl _, hv0.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opDepth =>
      simp only [absStepActiveDelta, Option.some.injEq, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, rfl, rfl, rfl⟩
      simp only [stepActive, stepActiveCost, hstkLen]
      exact ⟨hcfg, hmax10k, htx, hac, ⟨absRefines_numExact senv (Int.ofNat ast.stack.length), hstk⟩, halt, hfn, hmLift (VmMetrics.le_refl _)⟩
    | opDrop =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons a0 ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons v0 vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨_, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, hs, stepActiveCost]
          exact ⟨hcfg, hmax10k, htx, hac, hvr, halt, hfn, hmLift (VmMetrics.le_refl _)⟩
    | opDup =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons a0 ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons v0 vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨hv0, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, hs, stepActiveCost]
          exact ⟨hcfg, hmax10k, htx, hac, ⟨hv0, hv0, hvr⟩, halt, hfn,
            hmLift ⟨Nat.le_refl _, hv0.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opNip =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons bA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons aA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons bV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons aV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨hb, _, hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, hs, stepActiveCost]
              exact ⟨hcfg, hmax10k, htx, hac, ⟨hb, hvr⟩, halt, hfn, hmLift (VmMetrics.le_refl _)⟩
    | opOver =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons bA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons aA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons bV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons aV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨hb, ha', hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, hs, stepActiveCost]
              exact ⟨hcfg, hmax10k, htx, hac, ⟨ha', hb, ha', hvr⟩, halt, hfn,
                hmLift ⟨Nat.le_refl _, ha'.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opPick =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons idxA ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons idxV vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨hidx, hvr⟩
          simp only [absStepActiveDelta, ha] at hd
          split at hd
          · cases hd
          · cases hj : joinRangePick ar (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 (ar.length - 1)).1
              (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 (ar.length - 1)).2 with
            | none => simp [hj] at hd
            | some joined =>
              simp only [hj, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, hs] at hok ⊢
              cases hdn : decodeNum st.cfg idxV with
              | error e => rw [hdn] at hok; simp [fail] at hok
              | ok idx =>
                rw [hdn] at hok; dsimp only at hok
                by_cases hneg : idx < 0
                · simp [hneg, fail] at hok
                · simp only [hneg, ↓reduceIte] at hok ⊢
                  cases hget : vr[idx.toNat]? with
                  | none => rw [hget] at hok; simp [fail] at hok
                  | some item =>
                    have hvrLen : vr.length = ar.length := listRefines_length hvr
                    have hltVr : idx.toNat < vr.length := by
                      by_cases hlt : idx.toNat < vr.length
                      · exact hlt
                      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hget; cases hget
                    have hidxEq := decodeNum_ok_eq hdn
                    have ⟨hb1, hb2⟩ := absToNumInterval_sound hidx
                    rw [← hidxEq] at hb1 hb2
                    have ⟨hloLe, hhiGe⟩ := clampNatRange_mem hb1 hb2 (by omega) (by omega : idx.toNat ≤ ar.length - 1)
                    have hitem := joinRangePick_sound hvr hloLe hhiGe hget hj
                    simp only [stepActiveCost, hs, hdn, hneg, ↓reduceIte, hget]
                    exact ⟨hcfg, hmax10k, htx, hac, ⟨hitem, hvr⟩, halt, hfn,
                      hmLift ⟨Nat.le_refl _, hitem.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opRoll =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons idxA ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons idxV vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨hidx, hvr⟩
          simp only [absStepActiveDelta, ha] at hd
          split at hd
          · cases hd
          · cases hr : symRollStep ar (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 (ar.length - 1)).1
              (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 (ar.length - 1)).2 with
            | none => simp [hr] at hd
            | some p =>
              rcases p with ⟨stkRoll, mp⟩
              simp only [hr, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, hs] at hok ⊢
              cases hdn : decodeNum st.cfg idxV with
              | error e => rw [hdn] at hok; simp [fail] at hok
              | ok idx =>
                rw [hdn] at hok; dsimp only at hok
                by_cases hneg : idx < 0
                · simp [hneg, fail] at hok
                · simp only [hneg, ↓reduceIte] at hok ⊢
                  cases hrem : removeAt idx.toNat vr with
                  | none => rw [hrem] at hok; simp [fail] at hok
                  | some q =>
                    rcases q with ⟨item, vr'⟩
                    have hvrLen : vr.length = ar.length := listRefines_length hvr
                    have hltVr : idx.toNat < vr.length := by
                      have hgen : ∀ (k : Nat) (l : List ByteArray) (r : ByteArray × List ByteArray),
                          removeAt k l = some r → k < l.length := by
                        intro k; induction k with
                        | zero => intro l r h; cases l <;> simp [removeAt] at h ⊢
                        | succ k ih =>
                          intro l r h; cases l with
                          | nil => simp [removeAt] at h
                          | cons _ t =>
                            simp only [removeAt] at h
                            cases ht : removeAt k t with
                            | none => rw [ht] at h; cases h
                            | some p' => simp only [List.length_cons]; exact Nat.succ_lt_succ (ih t p' ht)
                      exact hgen idx.toNat vr (item, vr') hrem
                    have hidxEq := decodeNum_ok_eq hdn
                    have ⟨hb1, hb2⟩ := absToNumInterval_sound hidx
                    rw [← hidxEq] at hb1 hb2
                    have ⟨hloLe, hhiGe⟩ := clampNatRange_mem hb1 hb2 (by omega) (by omega : idx.toNat ≤ ar.length - 1)
                    have ⟨hstkNew, hmpLe⟩ := symRollStep_sound hvr hloLe hhiGe hrem hr
                    simp only [stepActiveCost, hs, hdn, hneg, ↓reduceIte, hrem]
                    exact ⟨hcfg, hmax10k, htx, hac, hstkNew, halt, hfn,
                      hmLift ⟨Nat.le_refl _, hmpLe, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opRot =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons cA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons bA ar2 => cases ar2 with
          | nil => simp [absStepActiveDelta, ha] at hd
          | cons aA ar =>
            cases hs : st.stack with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk
            | cons cV vr1 => cases vr1 with
              | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
              | cons bV vr2 => cases vr2 with
                | nil => rw [ha, hs] at hstk; exact False.elim hstk.2.2
                | cons aV vr =>
                  rw [ha, hs] at hstk; rcases hstk with ⟨hc, hb, ha', hvr⟩
                  simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
                  rcases hd with ⟨rfl, rfl, rfl, rfl⟩
                  simp only [stepActive, hs, stepActiveCost]
                  exact ⟨hcfg, hmax10k, htx, hac, ⟨ha', hc, hb, hvr⟩, halt, hfn, hmLift (VmMetrics.le_refl _)⟩
    | opSwap =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons bA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons aA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons bV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons aV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨hb, ha', hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, hs, stepActiveCost]
              exact ⟨hcfg, hmax10k, htx, hac, ⟨ha', hb, hvr⟩, halt, hfn, hmLift (VmMetrics.le_refl _)⟩
    | opTuck =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons bA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons aA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons bV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons aV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨hb, ha', hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, hs, stepActiveCost]
              exact ⟨hcfg, hmax10k, htx, hac, ⟨hb, ha', hb, hvr⟩, halt, hfn,
                hmLift ⟨Nat.le_refl _, hb.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opCat =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons bA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons aA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons bV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons aV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨hb, ha', hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, hs] at hok ⊢
              obtain ⟨hc, hpc, hpcC⟩ := pushChecked_ok hok
              have hle10k : (aV ++ bV).size ≤ 10000 := by
                unfold checkItemLen at hc
                rw [hmax10k] at hc
                simp only [show (10000 != 0) = true by decide, Bool.true_and, gt_iff_lt,
                           decide_eq_true_eq] at hc
                have hszCat' : (aV ++ bV).size = aV.size + bV.size := ba_size_append_eq aV bV
                rw [hszCat']; simp at hc; exact hc
              have hszCat : (aV ++ bV).size = aV.size + bV.size := ba_size_append_eq aV bV
              have hresRef : absRefines senv (aV ++ bV) (match aA.exact?, bA.exact? with
                  | some ba, some bb => absExact (ba ++ bb)
                  | _, _ =>
                    let tb := if bA.minLen ≥ 1 then bA.tailByte? else if bA.maxLen == 0 then aA.tailByte? else none
                    absSymBytes (aA.minLen + bA.minLen) (min 10000 (aA.maxLen + bA.maxLen)) tb) := by
                have hfb : absRefines senv (aV ++ bV) (absSymBytes (aA.minLen + bA.minLen) (min 10000 (aA.maxLen + bA.maxLen))
                    (if bA.minLen ≥ 1 then bA.tailByte? else if bA.maxLen == 0 then aA.tailByte? else none)) := by
                  apply absRefines_symBytes_tb senv (by have h1 := ha'.1; have h2 := hb.1; omega)
                    (Nat.le_min.mpr ⟨hle10k, by have h1 := ha'.2.1; have h2 := hb.2.1; omega⟩)
                  intro _ tb htb
                  split at htb
                  · next hbge =>
                    have hbp := hb.2.2.2.2.1 tb htb
                    have ⟨h1, h2⟩ := byteArray_append_tail_right (a := aV) hbp.1
                    exact ⟨h1, h2.trans hbp.2⟩
                  · split at htb
                    · next hb0 =>
                      have hbz : bV.size = 0 := by have := eq_of_beq hb0; have := hb.2.1; omega
                      have hbe : bV = ByteArray.empty := ByteArray.size_eq_zero_iff.mp hbz
                      rw [hbe, ba_append_empty_eq]
                      exact ha'.2.2.2.2.1 tb htb
                    · cases htb
                cases hea : aA.exact? with
                | none => exact hfb
                | some ba =>
                  cases heb : bA.exact? with
                  | none => exact hfb
                  | some bb =>
                    rw [ha'.2.2.1 ba hea, hb.2.2.1 bb heb]
                    exact absRefines_exact senv (ba ++ bb)
              simp only [hpc, stepActiveCost, hs, hpcC]
              exact ⟨hcfg, hmax10k, htx, hac, ⟨hresRef, hvr⟩, halt, hfn,
                hmLift ⟨Nat.le_refl _, hresRef.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opSplit =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons idxA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons itemA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons idxV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons itemV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨hidx, hitem, hvr⟩
              simp only [absStepActiveDelta, ha] at hd
              split at hd
              · cases hd
              · split at hd
                · cases hd
                · simp only [Option.some.injEq, Prod.mk.injEq] at hd
                  rcases hd with ⟨rfl, rfl, rfl, rfl⟩
                  simp only [stepActive, hs] at hok ⊢
                  cases hdn : decodeNum st.cfg idxV with
                  | error e => rw [hdn] at hok; simp [fail] at hok
                  | ok idx =>
                    rw [hdn] at hok; dsimp only at hok
                    by_cases hbad : (idx < 0 || idx.toNat > itemV.size) = true
                    · simp only [hbad, ↓reduceIte, fail] at hok; cases hok
                    · have hbadF : (idx < 0 || idx.toNat > itemV.size) = false := Bool.eq_false_iff.mpr hbad
                      simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                      have hnn : 0 ≤ idx :=
                        Classical.byContradiction fun hlt0 => hbad (by simp [Int.not_le.mp hlt0])
                      have hkle : idx.toNat ≤ itemV.size :=
                        Classical.byContradiction fun hgt => hbad (by simp [Nat.lt_of_not_ge hgt])
                      have hidxEq := decodeNum_ok_eq hdn
                      have ⟨hb1, hb2⟩ := absToNumInterval_sound hidx
                      rw [← hidxEq] at hb1 hb2
                      have ⟨hloK, khiK⟩ := clampNatRange_mem hb1 hb2 hnn (Nat.le_trans hkle hitem.2.1)
                      have hszL : (itemV.extract 0 idx.toNat).size = idx.toNat := by
                        rw [ba_size_extract itemV 0 idx.toNat (Nat.zero_le _), Nat.min_eq_left hkle]; omega
                      have hszR : (itemV.extract idx.toNat itemV.size).size = itemV.size - idx.toNat := by
                        rw [ba_size_extract itemV idx.toNat itemV.size hkle, Nat.min_eq_left (Nat.le_refl _)]
                      have hLR : absRefines senv (itemV.extract idx.toNat itemV.size)
                            (if (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).1 ==
                                (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).2 then
                              match itemA.exact? with
                              | some bs => (absExact (bs.extract 0 (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).1),
                                            absExact (bs.extract (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).1 bs.size))
                              | none => (absSymBytes (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).1
                                                     (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).1 none,
                                         absSymBytes (itemA.minLen - (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).1)
                                                     (itemA.maxLen - (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).1) itemA.tailByte?)
                             else (absSymBytes (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).1
                                               (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).2 none,
                                   absSymBytes (itemA.minLen - (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).2)
                                               (itemA.maxLen - (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).1) itemA.tailByte?)).2 ∧
                          absRefines senv (itemV.extract 0 idx.toNat)
                            (if (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).1 ==
                                (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).2 then
                              match itemA.exact? with
                              | some bs => (absExact (bs.extract 0 (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).1),
                                            absExact (bs.extract (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).1 bs.size))
                              | none => (absSymBytes (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).1
                                                     (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).1 none,
                                         absSymBytes (itemA.minLen - (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).1)
                                                     (itemA.maxLen - (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).1) itemA.tailByte?)
                             else (absSymBytes (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).1
                                               (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).2 none,
                                   absSymBytes (itemA.minLen - (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).2)
                                               (itemA.maxLen - (clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen).1) itemA.tailByte?)).1 := by
                        generalize hcr : clampNatRange (absToNumInterval idxA).1 (absToNumInterval idxA).2 itemA.maxLen = cr
                        have hloK' : cr.1 ≤ idx.toNat := by rw [← hcr]; exact hloK
                        have khiK' : idx.toNat ≤ cr.2 := by rw [← hcr]; exact khiK
                        rcases cr with ⟨lo, hi⟩
                        dsimp only at hloK' khiK' ⊢
                        split
                        · next heq =>
                          have hkeq : idx.toNat = lo := by have h1 := eq_of_beq heq; omega
                          rw [hkeq] at hszL hszR ⊢
                          cases hex : itemA.exact? with
                          | some bs =>
                            rw [hitem.2.2.1 bs hex]
                            exact ⟨absRefines_exact senv _, absRefines_exact senv _⟩
                          | none =>
                            refine ⟨absRefines_symBytes_tb senv (by rw [hszR]; have h1 := hitem.1; omega)
                              (by rw [hszR]; have h2 := hitem.2.1; omega) ?_,
                              absRefines_symBytes senv (by rw [hszL]; exact Nat.le_refl _) (by rw [hszL]; exact Nat.le_refl _)⟩
                            intro hge1 tb htb
                            have hlt : lo < itemV.size := by have h1 := hitem.1; omega
                            have ⟨h1, h2⟩ := byteAt_extract_last hlt
                            exact ⟨h1, h2.trans (hitem.2.2.2.2.1 tb htb).2⟩
                        · refine ⟨absRefines_symBytes_tb senv (by rw [hszR]; have h1 := hitem.1; omega)
                              (by rw [hszR]; have h2 := hitem.2.1; omega) ?_,
                            absRefines_symBytes senv (by rw [hszL]; exact hloK') (by rw [hszL]; exact khiK')⟩
                          intro hge1 tb htb
                          have hlt : idx.toNat < itemV.size := by have h1 := hitem.1; omega
                          have ⟨h1, h2⟩ := byteAt_extract_last hlt
                          exact ⟨h1, h2.trans (hitem.2.2.2.2.1 tb htb).2⟩
                      simp only [stepActiveCost, hs, hdn, hbadF, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨hcfg, hmax10k, htx, hac, ⟨hLR.1, hLR.2, hvr⟩, halt, hfn,
                        hmLift ⟨Nat.le_refl _, hitem.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opNum2Bin =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons lenA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons valA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons lenV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons valV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨hlenA, hvalA, hvr⟩
              simp only [absStepActiveDelta, ha] at hd
              split at hd
              · cases hd
              · split at hd
                · cases hd
                · simp only [Option.some.injEq, Prod.mk.injEq] at hd
                  rcases hd with ⟨rfl, rfl, rfl, rfl⟩
                  simp only [stepActive, hs] at hok ⊢
                  cases hdnL : decodeNum st.cfg lenV with
                  | error e => rw [hdnL] at hok; simp [fail] at hok
                  | ok targetLen =>
                    rw [hdnL] at hok; dsimp only at hok
                    by_cases hneg : targetLen < 0
                    · simp [hneg, fail] at hok
                    · simp only [hneg, ↓reduceIte] at hok ⊢
                      by_cases hbig : (st.cfg.maxStackItemLength != 0 && targetLen.toNat > st.cfg.maxStackItemLength) = true
                      · simp only [hbig, ↓reduceIte, fail] at hok; cases hok
                      · have hbigF : (st.cfg.maxStackItemLength != 0 && targetLen.toNat > st.cfg.maxStackItemLength) = false :=
                          Bool.eq_false_iff.mpr hbig
                        simp only [hbigF, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                        cases hdnV : decodeNum st.cfg valV false st.cfg.maxStackItemLength with
                        | error e => rw [hdnV] at hok; simp [fail] at hok
                        | ok z =>
                          rw [hdnV] at hok; dsimp only at hok
                          cases hpad : padScriptNum (encodeScriptNum z) targetLen.toNat with
                          | none => rw [hpad] at hok; simp [fail] at hok
                          | some padded =>
                            have ⟨hpadSz, hpadTail⟩ := padScriptNum_size_and_tail hpad
                            have hle10k : targetLen.toNat ≤ 10000 :=
                              Classical.byContradiction fun hgt => hbig (by rw [hmax10k]; simp [Nat.lt_of_not_ge hgt])
                            have hlenEq := decodeNum_ok_eq hdnL
                            have ⟨hl1, hl2⟩ := absToNumInterval_sound hlenA
                            rw [← hlenEq] at hl1 hl2
                            have ⟨hloT, hhiT⟩ := clampNatRange_mem hl1 hl2 (by omega) hle10k
                            have hzEq := decodeNum_ok_eq hdnV
                            have ⟨hv1, hv2⟩ := absToNumInterval_sound hvalA
                            rw [← hzEq] at hv1 hv2
                            have hresRef : absRefines senv padded
                                (if (clampNatRange (absToNumInterval lenA).1 (absToNumInterval lenA).2 10000).1 ==
                                    (clampNatRange (absToNumInterval lenA).1 (absToNumInterval lenA).2 10000).2 then
                                  match valA.exact? with
                                  | some bs =>
                                    match padScriptNum (encodeScriptNum (decodeScriptNum bs))
                                        (clampNatRange (absToNumInterval lenA).1 (absToNumInterval lenA).2 10000).1 with
                                    | some padded0 => absExact padded0
                                    | none => absSymBytes (clampNatRange (absToNumInterval lenA).1 (absToNumInterval lenA).2 10000).1
                                                          (clampNatRange (absToNumInterval lenA).1 (absToNumInterval lenA).2 10000).1 none
                                  | none =>
                                    let lo := (clampNatRange (absToNumInterval lenA).1 (absToNumInterval lenA).2 10000).1
                                    let tb := if lo ≥ 1 && 0 ≤ (absToNumInterval valA).1 && (absToNumInterval valA).2 < Int.ofNat (2 ^ (8 * (lo - 1))) then some 0x00 else none
                                    absSymBytes lo lo tb
                                 else absSymBytes (clampNatRange (absToNumInterval lenA).1 (absToNumInterval lenA).2 10000).1
                                                  (clampNatRange (absToNumInterval lenA).1 (absToNumInterval lenA).2 10000).2 none) := by
                              generalize hcr : clampNatRange (absToNumInterval lenA).1 (absToNumInterval lenA).2 10000 = cr
                              have hloT' : cr.1 ≤ targetLen.toNat := by rw [← hcr]; exact hloT
                              have hhiT' : targetLen.toNat ≤ cr.2 := by rw [← hcr]; exact hhiT
                              rcases cr with ⟨lo, hi⟩
                              dsimp only at hloT' hhiT' ⊢
                              split
                              · next heq =>
                                have htEq : targetLen.toNat = lo := by have h1 := eq_of_beq heq; omega
                                cases hex : valA.exact? with
                                | some bs =>
                                  dsimp only
                                  have hveq : valV = bs := hvalA.2.2.1 bs hex
                                  have hpad' : padScriptNum (encodeScriptNum (decodeScriptNum bs)) lo = some padded := by
                                    rw [← hveq, ← hzEq, ← htEq]; exact hpad
                                  rw [hpad']; exact absRefines_exact senv padded
                                | none =>
                                  dsimp only
                                  apply absRefines_symBytes_tb senv (by omega) (by omega)
                                  intro _ tb htb
                                  split at htb
                                  · next hcond =>
                                    injection htb with htb0; subst htb0
                                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                                    rcases hcond with ⟨⟨hge1, hlo0⟩, hhiLt⟩
                                    exact ⟨by omega, hpadTail (by omega) (Int.le_trans hlo0 hv1) (by rw [htEq]; exact Int.lt_of_le_of_lt hv2 hhiLt)⟩
                                  · cases htb
                              · exact absRefines_symBytes senv (by omega) (by omega)
                            simp only [stepActiveCost, hs, hdnL, hneg, hbigF, Bool.false_eq_true, ↓reduceIte, hdnV, hpad]
                            exact ⟨hcfg, hmax10k, htx, hac, ⟨hresRef, hvr⟩, halt, hfn,
                              hmLift ⟨Nat.le_refl _, Nat.le_trans (Nat.le_of_eq hpadSz) hhiT, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opBin2Num =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons a0 ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons v0 vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨hv0, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, hs] at hok ⊢
          cases hdn : decodeNum st.cfg v0 false st.cfg.maxStackItemLength with
          | error e => rw [hdn] at hok; simp [fail] at hok
          | ok z =>
            rw [hdn] at hok; dsimp only at hok
            cases henc : encodeNumChecked st.cfg z with
            | error e => rw [henc] at hok; simp [fail] at hok
            | ok bs =>
              have hzEq := decodeNum_ok_eq hdn
              have hbsEq := encodeNumChecked_ok_eq henc
              have ⟨hb1, hb2⟩ := absToNumInterval_sound hv0
              rw [← hzEq] at hb1 hb2
              have hresRef : absRefines senv bs (match a0.exact? with
                  | some bs0 => absNumExact (decodeScriptNum bs0)
                  | none => absNumInterval (absToNumInterval a0).1 (absToNumInterval a0).2) := by
                rw [hbsEq]
                cases hex : a0.exact? with
                | some bs0 => rw [hzEq, hv0.2.2.1 bs0 hex]; exact absRefines_numExact senv _
                | none => exact absRefines_numInterval senv hb1 hb2
              simp only [stepActiveCost, hs, hdn, henc]
              exact ⟨hcfg, hmax10k, htx, hac, ⟨hresRef, hvr⟩, halt, hfn,
                hmLift ⟨Nat.le_refl _, hresRef.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opSize =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons a0 ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons v0 vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨hv0, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, hs, stepActiveCost]
          have hszRef := absRefines_numInterval senv (Int.ofNat_le.mpr hv0.1) (Int.ofNat_le.mpr hv0.2.1)
          exact ⟨hcfg, hmax10k, htx, hac, ⟨hszRef, hv0, hvr⟩, halt, hfn,
            hmLift ⟨Nat.le_refl _, hszRef.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opReverseBytes =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons a0 ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons v0 vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨hv0, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, hs, stepActiveCost]
          have hresRef : absRefines senv (reverseBytes v0)
              (match a0.exact? with | some bs => absExact (reverseBytes bs) | none => absSymBytes a0.minLen a0.maxLen none) := by
            cases hex : a0.exact? with
            | some bs => rw [hv0.2.2.1 bs hex]; exact absRefines_exact senv _
            | none => exact absRefines_symBytes senv (by rw [reverseBytes_size]; exact hv0.1) (by rw [reverseBytes_size]; exact hv0.2.1)
          exact ⟨hcfg, hmax10k, htx, hac, ⟨hresRef, hvr⟩, halt, hfn,
            hmLift ⟨Nat.le_refl _, hv0.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opInvert =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons a0 ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons v0 vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨hv0, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, hs, stepActiveCost]
          have hresRef : absRefines senv (invertBytes v0)
              (match a0.exact? with | some bs => absExact (invertBytes bs) | none => absSymBytes a0.minLen a0.maxLen none) := by
            cases hex : a0.exact? with
            | some bs => rw [hv0.2.2.1 bs hex]; exact absRefines_exact senv _
            | none => exact absRefines_symBytes senv (by rw [invertBytes_size]; exact hv0.1) (by rw [invertBytes_size]; exact hv0.2.1)
          exact ⟨hcfg, hmax10k, htx, hac, ⟨hresRef, hvr⟩, halt, hfn,
            hmLift ⟨Nat.le_refl _, hv0.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opAnd | opOr | opXor =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons bA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons aA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons bV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons aV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨hb, ha', hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, hs] at hok ⊢
              cases hz : zipBytes _ aV bV with
              | none => rw [hz] at hok; simp [fail] at hok
              | some res =>
                have ⟨hab, hres⟩ := zipBytes_size hz
                have ha1 := ha'.1; have hb1 := hb.1; have ha2 := ha'.2.1; have hb2 := hb.2.1
                have hmin : max aA.minLen bA.minLen ≤ res.size := by rw [hres]; exact Nat.max_le.mpr ⟨ha1, by omega⟩
                have hmax : res.size ≤ min aA.maxLen bA.maxLen := by rw [hres]; exact Nat.le_min.mpr ⟨ha2, by omega⟩
                have habB : (aV.size == bV.size) = true := beq_iff_eq.mpr hab
                have hrefRes := absRefines_symBytes senv hmin hmax
                simp only [stepActiveCost, hs, habB, ↓reduceIte]
                exact ⟨hcfg, hmax10k, htx, hac, ⟨hrefRes, hvr⟩, halt, hfn,
                  hmLift ⟨Nat.le_refl _, by rw [← hres]; exact hmax, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opEqual =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons bA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons aA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons bV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons aV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨hb, ha', hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, hs, stepActiveCost]
              have hresRef : absRefines senv (encodeBool (aV == bV))
                  (match aA.exact?, bA.exact? with
                   | some ba, some bb => absNumExact (if ba == bb then 1 else 0)
                   | _, _ => absNumInterval 0 1) := by
                cases hea : aA.exact? with
                | none => exact absRefines_encodeBool senv _
                | some ba =>
                  cases heb : bA.exact? with
                  | none => exact absRefines_encodeBool senv _
                  | some bb =>
                    rw [ha'.2.2.1 ba hea, hb.2.2.1 bb heb]
                    have : encodeBool (ba == bb) = encodeScriptNum (if ba == bb then 1 else 0) := by
                      cases (ba == bb)
                      · rfl
                      · unfold encodeBool encodeScriptNum encodeScriptNumBytes
                        change ByteArray.mk #[1] = ByteArray.mk (attachSign false (encodeNatLE 1)).toArray
                        rw [encodeNatLE_lt_256 1 (by omega) (by omega)]; rfl
                    rw [this]; exact absRefines_numExact senv _
              exact ⟨hcfg, hmax10k, htx, hac, ⟨hresRef, hvr⟩, halt, hfn,
                hmLift ⟨Nat.le_refl _, by
                  have hsz : (encodeBool (aV == bV)).size = if (aV == bV) = true then 1 else 0 := by cases (aV == bV) <;> rfl
                  have hle := hresRef.2.1; rw [hsz] at hle; exact hle,
                  Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opEqualVerify =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons bA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons aA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons bV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons aV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨_, _, hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, hs] at hok ⊢
              split at hok
              · next heq =>
                simp only [heq, ↓reduceIte, stepActiveCost, hs]
                exact ⟨hcfg, hmax10k, htx, hac, hvr, halt, hfn, hmLift (VmMetrics.le_refl _)⟩
              · simp [fail] at hok
    | opLShiftNum =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons sA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons vA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons sV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons vV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨hsA, hvA, hvr⟩
              simp only [absStepActiveDelta, ha] at hd
              split at hd
              · cases hd
              · split at hd
                · cases hd
                · simp only [Option.some.injEq, Prod.mk.injEq] at hd
                  rcases hd with ⟨rfl, rfl, rfl, rfl⟩
                  simp only [stepActive, hs] at hok ⊢
                  cases hdnS : decodeNum st.cfg sV with
                  | error e => rw [hdnS] at hok; simp [fail] at hok
                  | ok bits =>
                    rw [hdnS] at hok; dsimp only at hok
                    by_cases hneg : bits < 0
                    · simp [hneg, fail] at hok
                    · simp only [hneg, ↓reduceIte] at hok ⊢
                      cases hdnV : decodeNum st.cfg vV with
                      | error e => rw [hdnV] at hok; simp [fail] at hok
                      | ok num =>
                        rw [hdnV] at hok; dsimp only at hok
                        have hbitsEq := decodeNum_ok_eq hdnS
                        have hnumEq := decodeNum_ok_eq hdnV
                        have ⟨hs1, hs2⟩ := absToNumInterval_sound hsA
                        have ⟨hv1, hv2⟩ := absToNumInterval_sound hvA
                        rw [← hbitsEq] at hs1 hs2; rw [← hnumEq] at hv1 hv2
                        let loS := (clampNatRange (absToNumInterval sA).1 (absToNumInterval sA).2 80000).1
                        let hiS := (clampNatRange (absToNumInterval sA).1 (absToNumInterval sA).2 80000).2
                        have hloB : loS ≤ bits.toNat := by
                          unfold loS clampNatRange; dsimp only
                          by_cases hlt0 : (absToNumInterval sA).1 < 0
                          · simp [hlt0]
                          · simp only [hlt0, ↓reduceIte]; exact Int.toNat_le_toNat hs1
                        by_cases hnum0 : num == 0
                        · simp only [hnum0, ↓reduceIte, stepActiveCost, hs, hdnS, hneg, hdnV]
                          have hnz : num = 0 := eq_of_beq hnum0
                          have hmem : ∀ (pLo pHi : Int), 0 < pLo → pLo ≤ pHi →
                              min (min ((absToNumInterval vA).1 * pLo) ((absToNumInterval vA).1 * pHi))
                                  (min ((absToNumInterval vA).2 * pLo) ((absToNumInterval vA).2 * pHi)) ≤ 0 ∧
                              0 ≤ max (max ((absToNumInterval vA).1 * pLo) ((absToNumInterval vA).1 * pHi))
                                      (max ((absToNumInterval vA).2 * pLo) ((absToNumInterval vA).2 * pHi)) := by
                            intro pLo pHi hp1 hp2
                            have := mul_mem_corners hv1 hv2 (Int.le_refl pLo) hp2
                            rw [hnz, Int.zero_mul] at this; exact this
                          have ⟨hm1, hm2⟩ := hmem (Int.ofNat (2 ^ loS)) (Int.ofNat (2 ^ hiS))
                            (Int.natCast_pos.mpr (Nat.two_pow_pos _))
                            (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by omega)))
                          exact ⟨hcfg, hmax10k, htx, hac, ⟨(by
                            change absRefines senv (encodeScriptNum 0) _
                            apply absRefines_numInterval_s17 senv hm1 hm2
                            intro slots hsl
                            split at hsl
                            · cases hvaS : vA.slots17? with
                              | none => simp [hvaS, slots17Shift] at hsl
                              | some sa =>
                                rw [hvaS] at hsl
                                have h1 := slots17Shift_sound (hvA.2.2.2.2.2.1 sa hvaS) hsl
                                simpa [← hnumEq, hnz] using h1
                            · cases hsl), hvr⟩, halt, hfn,
                            hmLift ⟨Nat.le_refl _, Nat.zero_le _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
                        · simp only [hnum0, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                          by_cases hbig : (st.cfg.maxStackItemLength != 0 && bits.toNat > st.cfg.maxStackItemLength * 8) = true
                          · simp only [hbig, ↓reduceIte, fail] at hok; cases hok
                          · have hbigF : (st.cfg.maxStackItemLength != 0 && bits.toNat > st.cfg.maxStackItemLength * 8) = false :=
                              Bool.eq_false_iff.mpr hbig
                            simp only [hbigF, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                            cases henc : encodeNumChecked st.cfg (num * Int.ofNat (2 ^ bits.toNat)) st.cfg.maxStackItemLength with
                            | error e => rw [henc] at hok; simp [fail] at hok
                            | ok bs =>
                              have hle80k : bits.toNat ≤ 80000 :=
                                Classical.byContradiction fun hgt => hbig (by rw [hmax10k]; simp [Nat.lt_of_not_ge hgt])
                              have hhiB : bits.toNat ≤ hiS := (clampNatRange_mem hs1 hs2 (by omega) hle80k).2
                              have hp1 : Int.ofNat (2 ^ loS) ≤ Int.ofNat (2 ^ bits.toNat) :=
                                Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hloB)
                              have hp2 : Int.ofNat (2 ^ bits.toNat) ≤ Int.ofNat (2 ^ hiS) :=
                                Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hhiB)
                              have ⟨hm1, hm2⟩ := mul_mem_corners hv1 hv2 hp1 hp2
                              have hbsEq := encodeNumChecked_ok_eq henc
                              let resA := absNumInterval
                                (min (min ((absToNumInterval vA).1 * Int.ofNat (2 ^ loS)) ((absToNumInterval vA).1 * Int.ofNat (2 ^ hiS)))
                                     (min ((absToNumInterval vA).2 * Int.ofNat (2 ^ loS)) ((absToNumInterval vA).2 * Int.ofNat (2 ^ hiS))))
                                (max (max ((absToNumInterval vA).1 * Int.ofNat (2 ^ loS)) ((absToNumInterval vA).1 * Int.ofNat (2 ^ hiS)))
                                     (max ((absToNumInterval vA).2 * Int.ofNat (2 ^ loS)) ((absToNumInterval vA).2 * Int.ofNat (2 ^ hiS))))
                                (if loS == hiS then slots17Shift vA.slots17? (Int.ofNat loS) else none)
                              have hresRef : absRefines senv bs resA := by
                                rw [hbsEq]
                                apply absRefines_numInterval_s17 senv hm1 hm2
                                intro slots hsl
                                split at hsl
                                · next heqS =>
                                  have hbEq : bits.toNat = loS := by have := eq_of_beq heqS; omega
                                  cases hvaS : vA.slots17? with
                                  | none => simp [hvaS, slots17Shift] at hsl
                                  | some sa =>
                                    rw [hvaS] at hsl
                                    have h1 := slots17Shift_sound (hvA.2.2.2.2.2.1 sa hvaS) hsl
                                    simpa [← hnumEq, hbEq] using h1
                                · cases hsl
                              simp only [stepActiveCost, hs, hdnS, hneg, hdnV, hnum0, hbigF, Bool.false_eq_true, ↓reduceIte, henc]
                              exact ⟨hcfg, hmax10k, htx, hac, ⟨hresRef, hvr⟩, halt, hfn,
                                hmLift ⟨Nat.le_refl _, hresRef.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opRShiftNum =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons sA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons vA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons sV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons vV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨hsA, hvA, hvr⟩
              simp only [absStepActiveDelta, ha] at hd
              split at hd
              · cases hd
              · split at hd
                · cases hd
                · simp only [Option.some.injEq, Prod.mk.injEq] at hd
                  rcases hd with ⟨rfl, rfl, rfl, rfl⟩
                  simp only [stepActive, hs] at hok ⊢
                  cases hdnS : decodeNum st.cfg sV with
                  | error e => rw [hdnS] at hok; simp [fail] at hok
                  | ok bits =>
                    rw [hdnS] at hok; dsimp only at hok
                    by_cases hneg : bits < 0
                    · simp [hneg, fail] at hok
                    · simp only [hneg, ↓reduceIte] at hok ⊢
                      cases hdnV : decodeNum st.cfg vV with
                      | error e => rw [hdnV] at hok; simp [fail] at hok
                      | ok num =>
                        rw [hdnV] at hok; dsimp only at hok
                        have hbitsEq := decodeNum_ok_eq hdnS
                        have hnumEq := decodeNum_ok_eq hdnV
                        have ⟨hs1, hs2⟩ := absToNumInterval_sound hsA
                        have ⟨hv1, hv2⟩ := absToNumInterval_sound hvA
                        rw [← hbitsEq] at hs1 hs2; rw [← hnumEq] at hv1 hv2
                        let loS := (clampNatRange (absToNumInterval sA).1 (absToNumInterval sA).2 80000).1
                        have hloB : loS ≤ bits.toNat := by
                          unfold loS clampNatRange; dsimp only
                          by_cases hlt0 : (absToNumInterval sA).1 < 0
                          · simp [hlt0]
                          · simp only [hlt0, ↓reduceIte]; exact Int.toNat_le_toNat hs1
                        by_cases hnum0 : num == 0
                        · simp only [hnum0, ↓reduceIte, stepActiveCost, hs, hdnS, hneg, hdnV]
                          have hnz : num = 0 := eq_of_beq hnum0
                          have ⟨hz1, hz2⟩ := rshift_zero_mem (vlo := (absToNumInterval vA).1) (vhi := (absToNumInterval vA).2) (loS := loS) (by omega)
                          have h0ref := absRefines_numInterval senv hz1 hz2
                          exact ⟨hcfg, hmax10k, htx, hac, ⟨h0ref, hvr⟩, halt, hfn,
                            hmLift ⟨Nat.le_refl _, Nat.zero_le _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
                        · simp only [hnum0, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                          by_cases hbig : bits.toNat > vV.size * 8
                          · simp only [hbig, ↓reduceIte, stepActiveCost, hs, hdnS, hneg, hdnV, hnum0, Bool.false_eq_true]
                            have ⟨hc1, hc2⟩ := rshift_clamp_mem (loS := loS) hv1 hv2
                            have href := absRefines_numInterval senv hc1 hc2
                            have hszClamp : (if num < 0 then 1 else 0) = (encodeScriptNum (if num < 0 then -1 else 0)).size := by
                              split
                              · unfold encodeScriptNum encodeScriptNumBytes
                                change 1 = (ByteArray.mk (attachSign true (encodeNatLE 1)).toArray).size
                                rw [encodeNatLE_lt_256 1 (by omega) (by omega)]; rfl
                              · rfl
                            exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hvr⟩, halt, hfn,
                              hmLift ⟨Nat.le_refl _, by rw [hszClamp]; exact href.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
                          · simp only [hbig, ↓reduceIte] at hok ⊢
                            cases henc : encodeNumChecked st.cfg (Int.fdiv num (Int.ofNat (2 ^ bits.toNat))) st.cfg.maxStackItemLength with
                            | error e => rw [henc] at hok; simp [fail] at hok
                            | ok bs =>
                              have ⟨hr1, hr2⟩ := rshift_mem_bounds hv1 hv2 hloB
                              have hbsEq := encodeNumChecked_ok_eq henc
                              have href := hbsEq.symm ▸ absRefines_numInterval senv hr1 hr2
                              simp only [stepActiveCost, hs, hdnS, hneg, hdnV, hnum0, hbig, Bool.false_eq_true, ↓reduceIte, henc]
                              exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hvr⟩, halt, hfn,
                                hmLift ⟨Nat.le_refl _, href.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opLShiftBin =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons sA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons bA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons sV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons bV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨_, hbA, hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, hs] at hok ⊢
              cases hdn : decodeNum st.cfg sV with
              | error e => rw [hdn] at hok; simp [fail] at hok
              | ok bits =>
                rw [hdn] at hok; dsimp only at hok
                by_cases hneg : bits < 0
                · simp [hneg, fail] at hok
                · simp only [hneg, ↓reduceIte, stepActiveCost, hs, hdn]
                  have href := absRefines_symBytes senv (by rw [binaryShiftLeft_size bV bits.toNat]; exact hbA.1)
                    (by rw [binaryShiftLeft_size bV bits.toNat]; exact hbA.2.1)
                  exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hvr⟩, halt, hfn,
                    hmLift ⟨Nat.le_refl _, hbA.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opRShiftBin =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons sA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons bA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons sV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons bV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨_, hbA, hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, hs] at hok ⊢
              cases hdn : decodeNum st.cfg sV with
              | error e => rw [hdn] at hok; simp [fail] at hok
              | ok bits =>
                rw [hdn] at hok; dsimp only at hok
                by_cases hneg : bits < 0
                · simp [hneg, fail] at hok
                · simp only [hneg, ↓reduceIte, stepActiveCost, hs, hdn]
                  have href := absRefines_symBytes senv (by rw [binaryShiftRight_size bV bits.toNat]; exact hbA.1)
                    (by rw [binaryShiftRight_size bV bits.toNat]; exact hbA.2.1)
                  exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hvr⟩, halt, hfn,
                    hmLift ⟨Nat.le_refl _, hbA.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opDefine =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons idA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons bodyA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons idV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons bodyV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨hid, hbody, hvr⟩
              simp only [absStepActiveDelta, ha] at hd
              cases hidE : idA.exact? with
              | none => simp [hidE] at hd
              | some fnId =>
                cases hbodyE : bodyA.exact? with
                | none => simp [hidE, hbodyE] at hd
                | some fnBody =>
                  simp only [hidE, hbodyE, Option.some.injEq, Prod.mk.injEq] at hd
                  rcases hd with ⟨rfl, rfl, rfl, rfl⟩
                  have hidEq := hid.2.2.1 fnId hidE
                  have hbodyEq := hbody.2.2.1 fnBody hbodyE
                  simp only [stepActive, hs, hidEq, hbodyEq] at hok ⊢
                  split at hok
                  · simp [fail] at hok
                  · next h1 =>
                    split at hok
                    · simp [fail] at hok
                    · next h2 =>
                      rw [ite_eq_right h1, ite_eq_right h2]
                      simp only [stepActiveCost, hs, hidEq, hbodyEq, ite_eq_right h1, ite_eq_right h2]
                      exact ⟨hcfg, hmax10k, htx, hac, hvr, halt, by rw [hfn], hmLift (VmMetrics.le_refl _)⟩
    | opInvoke => simp [absStepActiveDelta] at hd
    | op1Add =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons a0 ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons v0 vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨hv0, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, unaryNumOp, hs] at hok ⊢
          cases hdn : decodeNum st.cfg v0 with
          | error e => rw [hdn] at hok; simp [fail] at hok
          | ok av =>
            rw [hdn] at hok; dsimp only at hok
            cases henc : encodeNumChecked st.cfg (av + 1) with
            | error e => rw [henc] at hok; simp [fail] at hok
            | ok bs =>
              have ⟨h1, h2⟩ := absToNumInterval_sound hv0
              rw [← decodeNum_ok_eq hdn] at h1 h2
              have href : absRefines senv bs (absNumInterval ((absToNumInterval a0).1 + 1) ((absToNumInterval a0).2 + 1)) := by
                rw [encodeNumChecked_ok_eq henc]; exact absRefines_numInterval senv (by omega) (by omega)
              simp only [stepActiveCost, unaryNumCost, hs, hdn, henc, ↓reduceIte]
              exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hvr⟩, halt, hfn,
                hmLift ⟨Nat.le_refl _, href.2.1, href.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | op1Sub =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons a0 ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons v0 vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨hv0, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, unaryNumOp, hs] at hok ⊢
          cases hdn : decodeNum st.cfg v0 with
          | error e => rw [hdn] at hok; simp [fail] at hok
          | ok av =>
            rw [hdn] at hok; dsimp only at hok
            cases henc : encodeNumChecked st.cfg (av - 1) with
            | error e => rw [henc] at hok; simp [fail] at hok
            | ok bs =>
              have ⟨h1, h2⟩ := absToNumInterval_sound hv0
              rw [← decodeNum_ok_eq hdn] at h1 h2
              have href : absRefines senv bs (absNumInterval ((absToNumInterval a0).1 - 1) ((absToNumInterval a0).2 - 1)) := by
                rw [encodeNumChecked_ok_eq henc]; exact absRefines_numInterval senv (by omega) (by omega)
              simp only [stepActiveCost, unaryNumCost, hs, hdn, henc, ↓reduceIte]
              exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hvr⟩, halt, hfn,
                hmLift ⟨Nat.le_refl _, href.2.1, href.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opNegate =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons a0 ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons v0 vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨hv0, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, unaryNumOp, hs] at hok ⊢
          cases hdn : decodeNum st.cfg v0 with
          | error e => rw [hdn] at hok; simp [fail] at hok
          | ok av =>
            rw [hdn] at hok; dsimp only at hok
            cases henc : encodeNumChecked st.cfg (-av) with
            | error e => rw [henc] at hok; simp [fail] at hok
            | ok bs =>
              have ⟨h1, h2⟩ := absToNumInterval_sound hv0
              rw [← decodeNum_ok_eq hdn] at h1 h2
              have href : absRefines senv bs (absNumInterval (-(absToNumInterval a0).2) (-(absToNumInterval a0).1)) := by
                rw [encodeNumChecked_ok_eq henc]; exact absRefines_numInterval senv (by omega) (by omega)
              simp only [stepActiveCost, unaryNumCost, hs, hdn, henc, ↓reduceIte]
              exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hvr⟩, halt, hfn,
                hmLift ⟨Nat.le_refl _, href.2.1, href.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opAbs =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons a0 ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons v0 vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨hv0, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, unaryNumOp, hs] at hok ⊢
          cases hdn : decodeNum st.cfg v0 with
          | error e => rw [hdn] at hok; simp [fail] at hok
          | ok av =>
            rw [hdn] at hok; dsimp only at hok
            cases henc : encodeNumChecked st.cfg (if av < 0 then -av else av) with
            | error e => rw [henc] at hok; simp [fail] at hok
            | ok bs =>
              have ⟨h1, h2⟩ := absToNumInterval_sound hv0
              rw [← decodeNum_ok_eq hdn] at h1 h2
              have href : absRefines senv bs (absNumInterval
                  (if (absToNumInterval a0).1 ≥ 0 then (absToNumInterval a0).1
                   else if (absToNumInterval a0).2 ≤ 0 then -(absToNumInterval a0).2 else 0)
                  (max (-(absToNumInterval a0).1) (absToNumInterval a0).2)) := by
                rw [encodeNumChecked_ok_eq henc]
                exact absRefines_numInterval senv (by split <;> split <;> omega) (by split <;> omega)
              simp only [stepActiveCost, unaryNumCost, hs, hdn, henc, ↓reduceIte]
              exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hvr⟩, halt, hfn,
                hmLift ⟨Nat.le_refl _, href.2.1, href.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opNot =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons a0 ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons v0 vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨hv0, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, unaryNumOp, hs] at hok ⊢
          cases hdn : decodeNum st.cfg v0 with
          | error e => rw [hdn] at hok; simp [fail] at hok
          | ok av =>
            rw [hdn] at hok; dsimp only at hok
            cases henc : encodeNumChecked st.cfg (if av == 0 then 1 else 0) with
            | error e => rw [henc] at hok; simp [fail] at hok
            | ok bs =>
              have ⟨h1, h2⟩ := absToNumInterval_sound hv0
              rw [← decodeNum_ok_eq hdn] at h1 h2
              have href : absRefines senv bs
                  (if (absToNumInterval a0).1 == 0 && (absToNumInterval a0).2 == 0 then absNumExact 1
                   else if (absToNumInterval a0).1 > 0 || (absToNumInterval a0).2 < 0 then absNumExact 0
                   else absNumInterval 0 1) := by
                rw [encodeNumChecked_ok_eq henc]
                by_cases hz : ((absToNumInterval a0).1 == 0 && (absToNumInterval a0).2 == 0) = true
                · simp only [hz, ↓reduceIte]
                  simp only [Bool.and_eq_true, beq_iff_eq] at hz
                  have hav0 : av = 0 := by omega
                  rw [hav0]; exact absRefines_numExact senv 1
                · simp only [hz, Bool.false_eq_true, ↓reduceIte]
                  by_cases hnz : ((absToNumInterval a0).1 > 0 || (absToNumInterval a0).2 < 0) = true
                  · simp only [hnz, ↓reduceIte]
                    simp only [Bool.or_eq_true, decide_eq_true_eq] at hnz
                    have havne : (av == 0) = false := beq_false_of_ne (by omega)
                    rw [havne]; exact absRefines_numExact senv 0
                  · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
                    apply absRefines_numInterval senv <;> (split <;> omega)
              simp only [stepActiveCost, unaryNumCost, hs, hdn, henc, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hvr⟩, halt, hfn,
                hmLift ⟨Nat.le_refl _, href.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | op0NotEqual =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons a0 ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons v0 vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨hv0, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, unaryNumOp, hs] at hok ⊢
          cases hdn : decodeNum st.cfg v0 with
          | error e => rw [hdn] at hok; simp [fail] at hok
          | ok av =>
            rw [hdn] at hok; dsimp only at hok
            cases henc : encodeNumChecked st.cfg (if av == 0 then 0 else 1) with
            | error e => rw [henc] at hok; simp [fail] at hok
            | ok bs =>
              have ⟨h1, h2⟩ := absToNumInterval_sound hv0
              rw [← decodeNum_ok_eq hdn] at h1 h2
              have href : absRefines senv bs
                  (if (absToNumInterval a0).1 == 0 && (absToNumInterval a0).2 == 0 then absNumExact 0
                   else if (absToNumInterval a0).1 > 0 || (absToNumInterval a0).2 < 0 then absNumExact 1
                   else absNumInterval 0 1) := by
                rw [encodeNumChecked_ok_eq henc]
                by_cases hz : ((absToNumInterval a0).1 == 0 && (absToNumInterval a0).2 == 0) = true
                · simp only [hz, ↓reduceIte]
                  simp only [Bool.and_eq_true, beq_iff_eq] at hz
                  have hav0 : av = 0 := by omega
                  rw [hav0]; exact absRefines_numExact senv 0
                · simp only [hz, Bool.false_eq_true, ↓reduceIte]
                  by_cases hnz : ((absToNumInterval a0).1 > 0 || (absToNumInterval a0).2 < 0) = true
                  · simp only [hnz, ↓reduceIte]
                    simp only [Bool.or_eq_true, decide_eq_true_eq] at hnz
                    have havne : (av == 0) = false := beq_false_of_ne (by omega)
                    rw [havne]; exact absRefines_numExact senv 1
                  · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
                    apply absRefines_numInterval senv <;> (split <;> omega)
              simp only [stepActiveCost, unaryNumCost, hs, hdn, henc, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hvr⟩, halt, hfn,
                hmLift ⟨Nat.le_refl _, href.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opAdd =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons bA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons aA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons bV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons aV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨hb, ha', hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, binaryNumOp, hs] at hok ⊢
              cases hda : decodeNum st.cfg aV with
              | error e => rw [hda] at hok; simp [fail] at hok
              | ok av => cases hdb : decodeNum st.cfg bV with
                | error e => rw [hda, hdb] at hok; simp [fail] at hok
                | ok bv =>
                  rw [hda, hdb] at hok; dsimp only at hok
                  cases henc : encodeNumChecked st.cfg (av + bv) with
                  | error e => rw [henc] at hok; simp [fail] at hok
                  | ok bs =>
                    have ⟨ha1, ha2⟩ := absToNumInterval_sound ha'
                    have ⟨hb1, hb2⟩ := absToNumInterval_sound hb
                    rw [← decodeNum_ok_eq hda] at ha1 ha2; rw [← decodeNum_ok_eq hdb] at hb1 hb2
                    have href : absRefines senv bs (absNumInterval ((absToNumInterval aA).1 + (absToNumInterval bA).1)
                        ((absToNumInterval aA).2 + (absToNumInterval bA).2) (slots17Add aA.slots17? bA.slots17? false)) := by
                      rw [encodeNumChecked_ok_eq henc]
                      apply absRefines_numInterval_s17 senv (by omega) (by omega)
                      intro slots hsl
                      unfold slots17Add at hsl
                      cases hsa : aA.slots17? with
                      | none => simp [hsa] at hsl
                      | some sa => cases hsb : bA.slots17? with
                        | none => simp [hsa, hsb] at hsl
                        | some sb =>
                          simp only [hsa, hsb] at hsl
                          split at hsl
                          · have h1 := slots17AddAux_sound false sa sb slots av bv
                              (by rw [decodeNum_ok_eq hda]; exact ha'.2.2.2.2.2.1 sa hsa)
                              (by rw [decodeNum_ok_eq hdb]; exact hb.2.2.2.2.2.1 sb hsb) hsl
                            simpa using h1
                          · cases hsl
                    simp only [stepActiveCost, binaryNumCost, hs, hda, hdb, henc, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                    exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hvr⟩, halt, hfn,
                      hmLift ⟨Nat.le_refl _, href.2.1, href.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opSub =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons bA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons aA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons bV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons aV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨hb, ha', hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, binaryNumOp, hs] at hok ⊢
              cases hda : decodeNum st.cfg aV with
              | error e => rw [hda] at hok; simp [fail] at hok
              | ok av => cases hdb : decodeNum st.cfg bV with
                | error e => rw [hda, hdb] at hok; simp [fail] at hok
                | ok bv =>
                  rw [hda, hdb] at hok; dsimp only at hok
                  cases henc : encodeNumChecked st.cfg (av - bv) with
                  | error e => rw [henc] at hok; simp [fail] at hok
                  | ok bs =>
                    have ⟨ha1, ha2⟩ := absToNumInterval_sound ha'
                    have ⟨hb1, hb2⟩ := absToNumInterval_sound hb
                    rw [← decodeNum_ok_eq hda] at ha1 ha2; rw [← decodeNum_ok_eq hdb] at hb1 hb2
                    have href : absRefines senv bs (absNumInterval ((absToNumInterval aA).1 - (absToNumInterval bA).2)
                        ((absToNumInterval aA).2 - (absToNumInterval bA).1) (slots17Add aA.slots17? bA.slots17? true)) := by
                      rw [encodeNumChecked_ok_eq henc]
                      apply absRefines_numInterval_s17 senv (by omega) (by omega)
                      intro slots hsl
                      unfold slots17Add at hsl
                      cases hsa : aA.slots17? with
                      | none => simp [hsa] at hsl
                      | some sa => cases hsb : bA.slots17? with
                        | none => simp [hsa, hsb] at hsl
                        | some sb =>
                          simp only [hsa, hsb] at hsl
                          split at hsl
                          · have h1 := slots17AddAux_sound true sa sb slots av bv
                              (by rw [decodeNum_ok_eq hda]; exact ha'.2.2.2.2.2.1 sa hsa)
                              (by rw [decodeNum_ok_eq hdb]; exact hb.2.2.2.2.2.1 sb hsb) hsl
                            simpa using h1
                          · cases hsl
                    simp only [stepActiveCost, binaryNumCost, hs, hda, hdb, henc, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                    exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hvr⟩, halt, hfn,
                      hmLift ⟨Nat.le_refl _, href.2.1, href.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opMul =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons bA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons aA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons bV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons aV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨hb, ha', hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, binaryNumOp, hs] at hok ⊢
              cases hda : decodeNum st.cfg aV with
              | error e => rw [hda] at hok; simp [fail] at hok
              | ok av => cases hdb : decodeNum st.cfg bV with
                | error e => rw [hda, hdb] at hok; simp [fail] at hok
                | ok bv =>
                  rw [hda, hdb] at hok; dsimp only at hok
                  cases henc : encodeNumChecked st.cfg (av * bv) with
                  | error e => rw [henc] at hok; simp [fail] at hok
                  | ok bs =>
                    have ⟨ha1, ha2⟩ := absToNumInterval_sound ha'
                    have ⟨hb1, hb2⟩ := absToNumInterval_sound hb
                    rw [← decodeNum_ok_eq hda] at ha1 ha2; rw [← decodeNum_ok_eq hdb] at hb1 hb2
                    have ⟨hm1, hm2⟩ := mul_mem_corners ha1 ha2 hb1 hb2
                    have href := (encodeNumChecked_ok_eq henc).symm ▸ absRefines_numInterval senv hm1 hm2
                    simp only [stepActiveCost, binaryNumCost, hs, hda, hdb, henc, ↓reduceIte]
                    exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hvr⟩, halt, hfn,
                      hmLift ⟨Nat.le_refl _, href.2.1, Nat.add_le_add (Nat.mul_le_mul ha'.2.1 hb.2.1) href.2.1,
                              Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opDiv =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons bA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons aA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons bV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons aV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨hb, ha', hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, hs] at hok ⊢
              cases hda : decodeNum st.cfg aV with
              | error e => rw [hda] at hok; simp [fail] at hok
              | ok av => cases hdb : decodeNum st.cfg bV with
                | error e => rw [hda, hdb] at hok; simp [fail] at hok
                | ok bv =>
                  rw [hda, hdb] at hok; dsimp only at hok
                  by_cases hbz : bv == 0
                  · simp [hbz, fail] at hok
                  · simp only [hbz, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                    cases henc : encodeNumChecked st.cfg (Int.tdiv av bv) with
                    | error e => rw [henc] at hok; simp [fail] at hok
                    | ok bs =>
                      have hbne : bv ≠ 0 := fun h => hbz (beq_iff_eq.mpr h)
                      have ⟨ha1, ha2⟩ := absToNumInterval_sound ha'
                      have ⟨hb1, hb2⟩ := absToNumInterval_sound hb
                      rw [← decodeNum_ok_eq hda] at ha1 ha2; rw [← decodeNum_ok_eq hdb] at hb1 hb2
                      have ⟨hc1, hc2⟩ := tdiv_mem_corners ha1 ha2 hb1 hb2
                      have href : absRefines senv bs
                          (if (absToNumInterval bA).1 ≤ 0 && 0 ≤ (absToNumInterval bA).2 then
                            let m := Int.ofNat (max (absToNumInterval aA).1.natAbs (absToNumInterval aA).2.natAbs)
                            absNumInterval (-m) m
                           else
                            let c1 := Int.tdiv (absToNumInterval aA).1 (absToNumInterval bA).1
                            let c2 := Int.tdiv (absToNumInterval aA).1 (absToNumInterval bA).2
                            let c3 := Int.tdiv (absToNumInterval aA).2 (absToNumInterval bA).1
                            let c4 := Int.tdiv (absToNumInterval aA).2 (absToNumInterval bA).2
                            absNumInterval (min (min c1 c2) (min c3 c4)) (max (max c1 c2) (max c3 c4))) := by
                        rw [encodeNumChecked_ok_eq henc]
                        split
                        · next h0 =>
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
                          have ⟨h1, h2⟩ := hc1 h0
                          exact absRefines_numInterval senv h1 h2
                        · next hnot =>
                          have hnot' : ¬ ((absToNumInterval bA).1 ≤ 0 ∧ 0 ≤ (absToNumInterval bA).2) := by
                            intro h; apply hnot; simp [h]
                          have ⟨h1, h2⟩ := hc2 hnot'
                          exact absRefines_numInterval senv h1 h2
                      simp only [stepActiveCost, divModCost, hs, hda, hdb, hbz, Bool.false_eq_true, ↓reduceIte, henc]
                      exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hvr⟩, halt, hfn,
                        hmLift ⟨Nat.le_refl _, href.2.1, Nat.add_le_add (Nat.mul_le_mul ha'.2.1 hb.2.1) href.2.1,
                                Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opMod =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons bA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons aA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons bV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons aV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨hb, ha', hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, hs] at hok ⊢
              cases hda : decodeNum st.cfg aV with
              | error e => rw [hda] at hok; simp [fail] at hok
              | ok av => cases hdb : decodeNum st.cfg bV with
                | error e => rw [hda, hdb] at hok; simp [fail] at hok
                | ok bv =>
                  rw [hda, hdb] at hok; dsimp only at hok
                  by_cases hbz : bv == 0
                  · simp [hbz, fail] at hok
                  · simp only [hbz, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                    cases henc : encodeNumChecked st.cfg (Int.tmod av bv) with
                    | error e => rw [henc] at hok; simp [fail] at hok
                    | ok bs =>
                      have hbne : bv ≠ 0 := fun h => hbz (beq_iff_eq.mpr h)
                      have ⟨ha1, ha2⟩ := absToNumInterval_sound ha'
                      have ⟨hb1, hb2⟩ := absToNumInterval_sound hb
                      rw [← decodeNum_ok_eq hda] at ha1 ha2; rw [← decodeNum_ok_eq hdb] at hb1 hb2
                      have ⟨hm1, hm2⟩ := tmod_mem_bounds ha1 ha2 hb1 hb2 hbne
                      have href : absRefines senv bs
                          (let maxM : Int := Int.ofNat (max (absToNumInterval bA).1.natAbs (absToNumInterval bA).2.natAbs) - 1
                           let rlo := if 0 ≤ (absToNumInterval aA).1 then 0 else max (absToNumInterval aA).1 (-maxM)
                           let rhi := if (absToNumInterval aA).2 ≤ 0 then 0 else min (absToNumInterval aA).2 maxM
                           if rlo ≤ rhi then absNumInterval rlo rhi else absNumInterval (-maxM) maxM) := by
                        rw [encodeNumChecked_ok_eq henc]
                        dsimp only
                        have hle : (if 0 ≤ (absToNumInterval aA).1 then 0 else max (absToNumInterval aA).1 (-(Int.ofNat (max (absToNumInterval bA).1.natAbs (absToNumInterval bA).2.natAbs) - 1))) ≤
                            (if (absToNumInterval aA).2 ≤ 0 then 0 else min (absToNumInterval aA).2 (Int.ofNat (max (absToNumInterval bA).1.natAbs (absToNumInterval bA).2.natAbs) - 1)) :=
                          Int.le_trans hm1 hm2
                        simp only [hle, ↓reduceIte]
                        exact absRefines_numInterval senv hm1 hm2
                      simp only [stepActiveCost, divModCost, hs, hda, hdb, hbz, Bool.false_eq_true, ↓reduceIte, henc]
                      exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hvr⟩, halt, hfn,
                        hmLift ⟨Nat.le_refl _, href.2.1, Nat.add_le_add (Nat.mul_le_mul ha'.2.1 hb.2.1) href.2.1,
                                Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opBoolAnd | opBoolOr | opNumEqual | opNumNotEqual | opLessThan
    | opGreaterThan | opLessThanOrEqual | opGreaterThanOrEqual =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons bA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons aA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons bV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons aV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨_, _, hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, binaryCmpOp, hs] at hok ⊢
              cases hda : decodeNum st.cfg aV with
              | error e => rw [hda] at hok; simp [fail] at hok
              | ok av => cases hdb : decodeNum st.cfg bV with
                | error e => rw [hda, hdb] at hok; simp [fail] at hok
                | ok bv =>
                  simp only [stepActiveCost, binaryCmpCost, hs, hda, hdb]
                  exact ⟨hcfg, hmax10k, htx, hac, ⟨absRefines_encodeBool senv _, hvr⟩, halt, hfn,
                    hmLift ⟨Nat.le_refl _, by split <;> decide, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opNumEqualVerify =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons bA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons aA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons bV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons aV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨_, _, hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, hs] at hok ⊢
              cases hda : decodeNum st.cfg aV with
              | error e => rw [hda] at hok; simp [fail] at hok
              | ok av => cases hdb : decodeNum st.cfg bV with
                | error e => rw [hda, hdb] at hok; simp [fail] at hok
                | ok bv =>
                  rw [hda, hdb] at hok; dsimp only at hok
                  by_cases heq : av == bv
                  · simp only [heq, ↓reduceIte, stepActiveCost, binaryCmpCost, hs, hda, hdb]
                    exact ⟨hcfg, hmax10k, htx, hac, hvr, halt, hfn, hmLift (VmMetrics.le_refl _)⟩
                  · simp [heq, fail] at hok
    | opMin =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons bA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons aA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons bV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons aV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨hb, ha', hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, binaryNumOp, hs] at hok ⊢
              cases hda : decodeNum st.cfg aV with
              | error e => rw [hda] at hok; simp [fail] at hok
              | ok av => cases hdb : decodeNum st.cfg bV with
                | error e => rw [hda, hdb] at hok; simp [fail] at hok
                | ok bv =>
                  rw [hda, hdb] at hok; dsimp only at hok
                  cases henc : encodeNumChecked st.cfg (if av < bv then av else bv) with
                  | error e => rw [henc] at hok; simp [fail] at hok
                  | ok bs =>
                    have ⟨ha1, ha2⟩ := absToNumInterval_sound ha'
                    have ⟨hb1, hb2⟩ := absToNumInterval_sound hb
                    rw [← decodeNum_ok_eq hda] at ha1 ha2; rw [← decodeNum_ok_eq hdb] at hb1 hb2
                    have href : absRefines senv bs (absNumInterval (min (absToNumInterval aA).1 (absToNumInterval bA).1)
                        (min (absToNumInterval aA).2 (absToNumInterval bA).2)) := by
                      rw [encodeNumChecked_ok_eq henc]
                      exact absRefines_numInterval senv (by split <;> omega) (by split <;> omega)
                    simp only [stepActiveCost, binaryNumCost, hs, hda, hdb, henc, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                    exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hvr⟩, halt, hfn,
                      hmLift ⟨Nat.le_refl _, href.2.1, href.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opMax =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons bA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons aA ar =>
          cases hs : st.stack with
          | nil => rw [ha, hs] at hstk; exact False.elim hstk
          | cons bV vr1 => cases vr1 with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
            | cons aV vr =>
              rw [ha, hs] at hstk; rcases hstk with ⟨hb, ha', hvr⟩
              simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl, rfl, rfl⟩
              simp only [stepActive, binaryNumOp, hs] at hok ⊢
              cases hda : decodeNum st.cfg aV with
              | error e => rw [hda] at hok; simp [fail] at hok
              | ok av => cases hdb : decodeNum st.cfg bV with
                | error e => rw [hda, hdb] at hok; simp [fail] at hok
                | ok bv =>
                  rw [hda, hdb] at hok; dsimp only at hok
                  cases henc : encodeNumChecked st.cfg (if av > bv then av else bv) with
                  | error e => rw [henc] at hok; simp [fail] at hok
                  | ok bs =>
                    have ⟨ha1, ha2⟩ := absToNumInterval_sound ha'
                    have ⟨hb1, hb2⟩ := absToNumInterval_sound hb
                    rw [← decodeNum_ok_eq hda] at ha1 ha2; rw [← decodeNum_ok_eq hdb] at hb1 hb2
                    have href : absRefines senv bs (absNumInterval (max (absToNumInterval aA).1 (absToNumInterval bA).1)
                        (max (absToNumInterval aA).2 (absToNumInterval bA).2)) := by
                      rw [encodeNumChecked_ok_eq henc]
                      exact absRefines_numInterval senv (by split <;> omega) (by split <;> omega)
                    simp only [stepActiveCost, binaryNumCost, hs, hda, hdb, henc, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                    exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hvr⟩, halt, hfn,
                      hmLift ⟨Nat.le_refl _, href.2.1, href.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opWithin =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons cA ar1 => cases ar1 with
        | nil => simp [absStepActiveDelta, ha] at hd
        | cons bA ar2 => cases ar2 with
          | nil => simp [absStepActiveDelta, ha] at hd
          | cons aA ar =>
            cases hs : st.stack with
            | nil => rw [ha, hs] at hstk; exact False.elim hstk
            | cons cV vr1 => cases vr1 with
              | nil => rw [ha, hs] at hstk; exact False.elim hstk.2
              | cons bV vr2 => cases vr2 with
                | nil => rw [ha, hs] at hstk; exact False.elim hstk.2.2
                | cons aV vr =>
                  rw [ha, hs] at hstk; rcases hstk with ⟨_, _, _, hvr⟩
                  simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
                  rcases hd with ⟨rfl, rfl, rfl, rfl⟩
                  simp only [stepActive, hs] at hok ⊢
                  cases hda : decodeNum st.cfg aV with
                  | error e => rw [hda] at hok; simp [fail] at hok
                  | ok av => cases hdb : decodeNum st.cfg bV with
                    | error e => rw [hda, hdb] at hok; simp [fail] at hok
                    | ok bv => cases hdc : decodeNum st.cfg cV with
                      | error e => rw [hda, hdb, hdc] at hok; simp [fail] at hok
                      | ok cv =>
                        simp only [stepActiveCost, hs, hda, hdb, hdc]
                        exact ⟨hcfg, hmax10k, htx, hac, ⟨absRefines_encodeBool senv _, hvr⟩, halt, hfn,
                          hmLift ⟨Nat.le_refl _, by split <;> decide, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opSha256 =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons a0 ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons v0 vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨hv0, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, hs, stepActiveCost]
          have href : absRefines senv (Sha256.sha256 v0)
              (match a0.exact? with | some bs => absExact (Sha256.sha256 bs) | none => absSymBytes 32 32 none) := by
            cases hex : a0.exact? with
            | some bs => rw [hv0.2.2.1 bs hex]; exact absRefines_exact senv _
            | none => exact absRefines_symBytes senv (by rw [sha256_size]; exact Nat.le_refl 32) (by rw [sha256_size]; exact Nat.le_refl 32)
          exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hvr⟩, halt, hfn,
            hmLift ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, sha256Iters_mono hv0.2.1, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opHash256 =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons a0 ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons v0 vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨hv0, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, hs, stepActiveCost]
          have href : absRefines senv (Sha256.hash256 v0)
              (match a0.exact? with | some bs => absExact (Sha256.hash256 bs) | none => absSymBytes 32 32 none) := by
            cases hex : a0.exact? with
            | some bs => rw [hv0.2.2.1 bs hex]; exact absRefines_exact senv _
            | none => exact absRefines_symBytes senv (by rw [hash256_size]; exact Nat.le_refl 32) (by rw [hash256_size]; exact Nat.le_refl 32)
          exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hvr⟩, halt, hfn,
            hmLift ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, hash256Iters_mono hv0.2.1, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opCodeSeparator =>
      simp only [absStepActiveDelta, Option.some.injEq, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, rfl, rfl, rfl⟩
      simp only [stepActive, stepActiveCost]
      exact ⟨hcfg, hmax10k, htx, hac, hstk, halt, hfn, hmLift (VmMetrics.le_refl _)⟩
    | opInputIndex =>
      simp only [absStepActiveDelta, Option.some.injEq, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, rfl, rfl, rfl⟩
      simp only [stepActive, stepActiveCost]
      have hidxRef : absRefines senv (encodeScriptNum (Int.ofNat st.inputIndex)) (absNumExact (Int.ofNat env.inputIndex)) := by
        rw [htx.1]; exact absRefines_numExact senv _
      exact ⟨hcfg, hmax10k, htx, hac, ⟨hidxRef, hstk⟩, halt, hfn,
        hmLift ⟨Nat.le_refl _, by rw [htx.1]; exact Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opActiveBytecode =>
      simp only [absStepActiveDelta, Option.some.injEq, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, rfl, rfl, rfl⟩
      simp only [stepActive] at hok ⊢
      obtain ⟨_, hpc, hpcC⟩ := pushChecked_ok hok
      simp only [hpc, stepActiveCost, hpcC]
      have hle := hac st.codeSep
      exact ⟨hcfg, hmax10k, htx, hac, ⟨absRefines_symBytes senv (Nat.zero_le _) hle, hstk⟩, halt, hfn,
        hmLift ⟨Nat.le_refl _, hle, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opTxVersion =>
      simp only [absStepActiveDelta, Option.some.injEq, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, rfl, rfl, rfl⟩
      simp only [stepActive, stepActiveCost]
      have hvRef : absRefines senv (encodeScriptNum st.tx.version) (absNumExact env.txVersion) := by
        rw [htx.2.1]; exact absRefines_numExact senv _
      exact ⟨hcfg, hmax10k, htx, hac, ⟨hvRef, hstk⟩, halt, hfn,
        hmLift ⟨Nat.le_refl _, by rw [htx.2.1]; exact Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opTxInputCount =>
      simp only [absStepActiveDelta, Option.some.injEq, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, rfl, rfl, rfl⟩
      simp only [stepActive, stepActiveCost]
      have hcRef : absRefines senv (encodeScriptNum (Int.ofNat st.tx.inputs.size)) (absNumExact (Int.ofNat env.inputCount)) := by
        rw [htx.2.2.1]; exact absRefines_numExact senv _
      exact ⟨hcfg, hmax10k, htx, hac, ⟨hcRef, hstk⟩, halt, hfn,
        hmLift ⟨Nat.le_refl _, by rw [htx.2.2.1]; exact Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opTxOutputCount =>
      simp only [absStepActiveDelta, Option.some.injEq, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, rfl, rfl, rfl⟩
      simp only [stepActive, stepActiveCost]
      have href := absRefines_numInterval senv (Int.ofNat_le.mpr htx.2.2.2.1) (Int.ofNat_le.mpr htx.2.2.2.2.1)
      exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hstk⟩, halt, hfn,
        hmLift ⟨Nat.le_refl _, href.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opTxLocktime =>
      simp only [absStepActiveDelta, Option.some.injEq, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, rfl, rfl, rfl⟩
      simp only [stepActive, stepActiveCost]
      have href := absRefines_numInterval senv (Int.natCast_nonneg _) (Int.ofNat_le.mpr htx.2.2.2.2.2.1)
      exact ⟨hcfg, hmax10k, htx, hac, ⟨href, hstk⟩, halt, hfn,
        hmLift ⟨Nat.le_refl _, href.2.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opUtxoValue | opUtxoTokenCategory | opUtxoTokenAmount =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons _ ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons idxV vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨_, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, hs] at hok ⊢
          cases hdn : decodeNum st.cfg idxV with
          | error e => rw [hdn] at hok; simp [fail] at hok
          | ok idx =>
            rw [hdn] at hok; dsimp only at hok
            by_cases hneg : idx < 0
            · simp [hneg, fail] at hok
            · simp only [hneg, ↓reduceIte] at hok ⊢
              cases hget : st.tx.sourceOutputs[idx.toNat]? with
              | none => rw [hget] at hok; simp [fail] at hok
              | some u =>
                have hi : idx.toNat < st.tx.sourceOutputs.size := by
                  by_cases hlt : idx.toNat < st.tx.sourceOutputs.size
                  · exact hlt
                  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hget; cases hget
                have huEq : st.tx.sourceOutputs[idx.toNat]'hi = u := by
                  rw [Array.getElem?_eq_getElem hi] at hget; injection hget
                have huB := htx.2.2.2.2.2.2.1 idx.toNat hi
                rw [huEq] at huB
                simp only [stepActiveCost, hs, hdn, hneg, ↓reduceIte, hget]
                exact ⟨hcfg, hmax10k, htx, hac,
                  ⟨absRefines_symBytes senv (Nat.zero_le _) (by first | exact huB.1 | exact huB.2.2.1 | exact huB.2.2.2.2), hvr⟩,
                  halt, hfn,
                  hmLift ⟨Nat.le_refl _, (by first | exact huB.1 | exact huB.2.2.1 | exact huB.2.2.2.2),
                    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opUtxoBytecode | opUtxoTokenCommitment =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons _ ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons idxV vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨_, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, hs] at hok ⊢
          cases hdn : decodeNum st.cfg idxV with
          | error e => rw [hdn] at hok; simp [fail] at hok
          | ok idx =>
            rw [hdn] at hok; dsimp only at hok
            by_cases hneg : idx < 0
            · simp [hneg, fail] at hok
            · simp only [hneg, ↓reduceIte] at hok ⊢
              cases hget : st.tx.sourceOutputs[idx.toNat]? with
              | none => rw [hget] at hok; simp [fail] at hok
              | some u =>
                rw [hget] at hok; dsimp only at hok
                obtain ⟨_, hpc, hpcC⟩ := pushChecked_ok hok
                have hi : idx.toNat < st.tx.sourceOutputs.size := by
                  by_cases hlt : idx.toNat < st.tx.sourceOutputs.size
                  · exact hlt
                  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hget; cases hget
                have huEq : st.tx.sourceOutputs[idx.toNat]'hi = u := by
                  rw [Array.getElem?_eq_getElem hi] at hget; injection hget
                have huB := htx.2.2.2.2.2.2.1 idx.toNat hi
                rw [huEq] at huB
                simp only [hpc, stepActiveCost, hs, hdn, hneg, ↓reduceIte, hget, hpcC]
                exact ⟨hcfg, hmax10k, htx, hac,
                  ⟨absRefines_symBytes senv (Nat.zero_le _) (by first | exact huB.2.1 | exact huB.2.2.2.1), hvr⟩,
                  halt, hfn,
                  hmLift ⟨Nat.le_refl _, (by first | exact huB.2.1 | exact huB.2.2.2.1),
                    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opOutpointTxHash | opOutpointIndex | opInputSequenceNumber =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons _ ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons idxV vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨_, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, hs] at hok ⊢
          cases hdn : decodeNum st.cfg idxV with
          | error e => rw [hdn] at hok; simp [fail] at hok
          | ok idx =>
            rw [hdn] at hok; dsimp only at hok
            by_cases hneg : idx < 0
            · simp [hneg, fail] at hok
            · simp only [hneg, ↓reduceIte] at hok ⊢
              cases hget : st.tx.inputs[idx.toNat]? with
              | none => rw [hget] at hok; simp [fail] at hok
              | some inp =>
                have hi : idx.toNat < st.tx.inputs.size := by
                  by_cases hlt : idx.toNat < st.tx.inputs.size
                  · exact hlt
                  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hget; cases hget
                have hinpEq : st.tx.inputs[idx.toNat]'hi = inp := by
                  rw [Array.getElem?_eq_getElem hi] at hget; injection hget
                have hinpB := htx.2.2.2.2.2.2.2.1 idx.toNat hi
                rw [hinpEq] at hinpB
                simp only [stepActiveCost, hs, hdn, hneg, ↓reduceIte, hget]
                exact ⟨hcfg, hmax10k, htx, hac,
                  ⟨absRefines_symBytes senv (Nat.zero_le _) (by first | (rw [reverseBytes_size]; exact hinpB.2.2.1) | exact hinpB.2.2.2.1 | exact hinpB.2.2.2.2), hvr⟩,
                  halt, hfn,
                  hmLift ⟨Nat.le_refl _, (by first | exact hinpB.2.2.1 | exact hinpB.2.2.2.1 | exact hinpB.2.2.2.2),
                          Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opInputBytecode =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons idxA ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons idxV vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨hidx, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, hs] at hok ⊢
          cases hdn : decodeNum st.cfg idxV with
          | error e => rw [hdn] at hok; simp [fail] at hok
          | ok idx =>
            rw [hdn] at hok; dsimp only at hok
            by_cases hneg : idx < 0
            · simp [hneg, fail] at hok
            · simp only [hneg, ↓reduceIte] at hok ⊢
              cases hget : st.tx.inputs[idx.toNat]? with
              | none => rw [hget] at hok; simp [fail] at hok
              | some inp =>
                rw [hget] at hok; dsimp only at hok
                obtain ⟨_, hpc, hpcC⟩ := pushChecked_ok hok
                have hi : idx.toNat < st.tx.inputs.size := by
                  by_cases hlt : idx.toNat < st.tx.inputs.size
                  · exact hlt
                  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hget; cases hget
                have hinpEq : st.tx.inputs[idx.toNat]'hi = inp := by
                  rw [Array.getElem?_eq_getElem hi] at hget; injection hget
                have hinpB := htx.2.2.2.2.2.2.2.1 idx.toNat hi
                rw [hinpEq] at hinpB
                have hidxEq := decodeNum_ok_eq hdn
                have ⟨hb1, hb2⟩ := absToNumInterval_sound hidx
                rw [← hidxEq] at hb1 hb2
                have hbounds :
                    (if (absToNumInterval idxA).1 == (absToNumInterval idxA).2 && 0 ≤ (absToNumInterval idxA).1
                     then (env.inputLens[(absToNumInterval idxA).1.toNat]?).getD (0, 10000) else (0, 10000)).1 ≤ inp.unlockingBytecode.size ∧
                    inp.unlockingBytecode.size ≤
                    (if (absToNumInterval idxA).1 == (absToNumInterval idxA).2 && 0 ≤ (absToNumInterval idxA).1
                     then (env.inputLens[(absToNumInterval idxA).1.toNat]?).getD (0, 10000) else (0, 10000)).2 := by
                  split
                  · next heq =>
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at heq
                    have h12 : (absToNumInterval idxA).1 = (absToNumInterval idxA).2 := heq.1
                    have hidxEq' : (absToNumInterval idxA).1 = idx := Int.le_antisymm hb1 (h12.symm ▸ hb2)
                    have hidxNat : (absToNumInterval idxA).1.toNat = idx.toNat := congrArg Int.toNat hidxEq'
                    rw [hidxNat]
                    have hmB := hinpB.2.1
                    cases hl : env.inputLens[idx.toNat]? with
                    | none => rw [hl] at hmB; exact ⟨Nat.zero_le _, hmB⟩
                    | some p => rw [hl] at hmB; exact hmB
                  · exact ⟨Nat.zero_le _, hinpB.1⟩
                simp only [hpc, stepActiveCost, hs, hdn, hneg, ↓reduceIte, hget, hpcC]
                exact ⟨hcfg, hmax10k, htx, hac, ⟨absRefines_symBytes senv hbounds.1 hbounds.2, hvr⟩, halt, hfn,
                  hmLift ⟨Nat.le_refl _, hbounds.2, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opOutputValue | opOutputTokenCategory | opOutputTokenAmount =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons _ ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons idxV vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨_, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, hs] at hok ⊢
          cases hdn : decodeNum st.cfg idxV with
          | error e => rw [hdn] at hok; simp [fail] at hok
          | ok idx =>
            rw [hdn] at hok; dsimp only at hok
            by_cases hneg : idx < 0
            · simp [hneg, fail] at hok
            · simp only [hneg, ↓reduceIte] at hok ⊢
              cases hget : st.tx.outputs[idx.toNat]? with
              | none => rw [hget] at hok; simp [fail] at hok
              | some out =>
                have hi : idx.toNat < st.tx.outputs.size := by
                  by_cases hlt : idx.toNat < st.tx.outputs.size
                  · exact hlt
                  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hget; cases hget
                have houtEq : st.tx.outputs[idx.toNat]'hi = out := by
                  rw [Array.getElem?_eq_getElem hi] at hget; injection hget
                have houtB := htx.2.2.2.2.2.2.2.2 idx.toNat hi
                rw [houtEq] at houtB
                simp only [stepActiveCost, hs, hdn, hneg, ↓reduceIte, hget]
                exact ⟨hcfg, hmax10k, htx, hac,
                  ⟨absRefines_symBytes senv (Nat.zero_le _) (by first | exact houtB.1 | exact houtB.2.2.1 | exact houtB.2.2.2.2), hvr⟩,
                  halt, hfn,
                  hmLift ⟨Nat.le_refl _, (by first | exact houtB.1 | exact houtB.2.2.1 | exact houtB.2.2.2.2),
                    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opOutputBytecode | opOutputTokenCommitment =>
      cases ha : ast.stack with
      | nil => simp [absStepActiveDelta, ha] at hd
      | cons _ ar =>
        cases hs : st.stack with
        | nil => rw [ha, hs] at hstk; exact False.elim hstk
        | cons idxV vr =>
          rw [ha, hs] at hstk; rcases hstk with ⟨_, hvr⟩
          simp only [absStepActiveDelta, ha, Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl, rfl⟩
          simp only [stepActive, hs] at hok ⊢
          cases hdn : decodeNum st.cfg idxV with
          | error e => rw [hdn] at hok; simp [fail] at hok
          | ok idx =>
            rw [hdn] at hok; dsimp only at hok
            by_cases hneg : idx < 0
            · simp [hneg, fail] at hok
            · simp only [hneg, ↓reduceIte] at hok ⊢
              cases hget : st.tx.outputs[idx.toNat]? with
              | none => rw [hget] at hok; simp [fail] at hok
              | some out =>
                rw [hget] at hok; dsimp only at hok
                obtain ⟨_, hpc, hpcC⟩ := pushChecked_ok hok
                have hi : idx.toNat < st.tx.outputs.size := by
                  by_cases hlt : idx.toNat < st.tx.outputs.size
                  · exact hlt
                  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hget; cases hget
                have houtEq : st.tx.outputs[idx.toNat]'hi = out := by
                  rw [Array.getElem?_eq_getElem hi] at hget; injection hget
                have houtB := htx.2.2.2.2.2.2.2.2 idx.toNat hi
                rw [houtEq] at houtB
                simp only [hpc, stepActiveCost, hs, hdn, hneg, ↓reduceIte, hget, hpcC]
                exact ⟨hcfg, hmax10k, htx, hac,
                  ⟨absRefines_symBytes senv (Nat.zero_le _) (by first | exact houtB.2.1 | exact houtB.2.2.2.1), hvr⟩,
                  halt, hfn,
                  hmLift ⟨Nat.le_refl _, (by first | exact houtB.2.1 | exact houtB.2.2.2.1),
                    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
    | opUnknown _ | opIf | opNotIf | opElse | opEndIf | opBegin | opUntil =>
      simp [absStepActiveDelta] at hd

/-- Execute a straight-line opcode slice `ops[start..stop)` through `absStepActive`. -/
def absExecSlice (env : AbsTxEnv) (ops : Array Opcode) (start stop : Nat) (ast : AbsState) : Option AbsState :=
  if start < stop then
    match ops[start]? with
    | none => none
    | some op =>
      match absStepActive env ast op with
      | none => none
      | some ast' => absExecSlice env ops (start + 1) stop ast'
  else some ast
termination_by stop - start

/-- **Soundness of Straight-Line Abstract Slice Execution (`absExecSlice_sound`):**
    If `absExecSlice env ops start stop ast0 = some ast1`, then for ANY concrete state `st0`
    at `ip = start` refining `(ast0, m0)` whose `stop - start`-step execution does not error,
    `runLoopCost (stop - start + fuel) st0 m0 = runLoopCost fuel st1 m1` with `st1.ip = stop`
    and `absStateRefines env senv st1 ast1 m1`! -/
theorem absExecSlice_sound {env : AbsTxEnv} {senv : SplitEnv} {ops : Array Opcode}
    {stop : Nat} (hstop : stop ≤ ops.size) :
    ∀ (start : Nat) (_hstart : start ≤ stop) (st0 : VmState) (ast0 ast1 : AbsState) (m0 : VmMetrics),
      st0.ops = ops → st0.ip = start → st0.error = none →
      executionIsActive st0.controlStack = true →
      absStateRefines env senv st0 ast0 m0 →
      absExecSlice env ops start stop ast0 = some ast1 →
      (∀ fuel, (runLoop (stop - start + fuel) st0).error = none →
        ∃ st1 m1,
          st1.ops = ops ∧ st1.ip = stop ∧ st1.error = none ∧
          st1.controlStack = st0.controlStack ∧
          absStateRefines env senv st1 ast1 m1 ∧
          runLoopCost (stop - start + fuel) st0 m0 = runLoopCost fuel st1 m1) := by
  intro start
  refine Nat.strongRecOn (motive := fun k => ∀ (start : Nat), stop - start = k →
      start ≤ stop → ∀ (st0 : VmState) (ast0 ast1 : AbsState) (m0 : VmMetrics),
      st0.ops = ops → st0.ip = start → st0.error = none →
      executionIsActive st0.controlStack = true →
      absStateRefines env senv st0 ast0 m0 →
      absExecSlice env ops start stop ast0 = some ast1 →
      ∀ fuel, (runLoop (stop - start + fuel) st0).error = none →
        ∃ st1 m1,
          st1.ops = ops ∧ st1.ip = stop ∧ st1.error = none ∧
          st1.controlStack = st0.controlStack ∧
          absStateRefines env senv st1 ast1 m1 ∧
          runLoopCost (stop - start + fuel) st0 m0 = runLoopCost fuel st1 m1) (stop - start) ?_ start rfl
  intro k ih start hk _hstart st0 ast0 ast1 m0 hops hip he hact href hexec fuel hok
  cases k with
  | zero =>
    have hge : ¬ (start < stop) := by omega
    unfold absExecSlice at hexec
    simp only [hge, ↓reduceIte, Option.some.injEq] at hexec
    subst hexec
    have hsub0 : stop - start = 0 := by omega
    refine ⟨st0, m0, hops, by omega, he, rfl, href, ?_⟩
    rw [hsub0, Nat.zero_add]
  | succ n =>
    have hlt : start < stop := by omega
    have hltOps : start < ops.size := Nat.lt_of_lt_of_le hlt hstop
    unfold absExecSlice at hexec
    simp only [hlt, ↓reduceIte, Array.getElem?_eq_getElem hltOps] at hexec
    cases hst : absStepActive env ast0 (ops[start]'hltOps) with
    | none => simp [hst] at hexec
    | some astMid =>
      simp only [hst] at hexec
      have hipLt : st0.ip < st0.ops.size := by rw [hops, hip]; exact hltOps
      have hopEq : st0.ops[st0.ip]'hipLt = ops[start]'hltOps := by simp [hops, hip]
      have hstepRW : runLoopCost (stop - start + fuel) st0 m0 =
          runLoopCost (stop - (start + 1) + fuel) (stepOne st0 (ops[start]'hltOps)) (m0 + stepCost st0 (ops[start]'hltOps)) := by
        have h1 : stop - start + fuel = (stop - (start + 1) + fuel) + 1 := by omega
        rw [h1, ← hopEq]
        exact runLoopCost_step he hipLt
      have hok1 : (runLoop (stop - (start + 1) + fuel) (stepOne st0 (ops[start]'hltOps))).error = none := by
        have hfst := runLoopCost_fst (stop - start + fuel) st0 m0
        rw [hstepRW, runLoopCost_fst] at hfst
        rw [← hfst] at hok; exact hok
      have hokStep : (stepOne st0 (ops[start]'hltOps)).error = none :=
        error_none_of_runLoop_error_none _ _ hok1
      have hrefMid := absStepActive_sound hact href hst hokStep
      have hcf : isControlFlowOp (ops[start]'hltOps) = false := by
        cases h0 : ops[start]'hltOps <;> try rfl
        all_goals (rw [h0] at hst; simp [absStepActive, absStepActiveDelta] at hst)
      have hnotInv : ops[start]'hltOps ≠ .opInvoke := by
        intro h0; rw [h0] at hst; simp [absStepActive, absStepActiveDelta] at hst
      have hinv : (stepOne st0 (ops[start]'hltOps)).ops = ops ∧
          (stepOne st0 (ops[start]'hltOps)).ip = start + 1 ∧
          (stepOne st0 (ops[start]'hltOps)).controlStack = st0.controlStack := by
        rw [stepOne_active_nonCF hact hcf] at hokStep ⊢
        have hgen : ∀ (op : Opcode) (st' : VmState), op ≠ .opInvoke → isControlFlowOp op = false →
            st' = stepActive st0 op → st'.error = none →
            st'.ops = st0.ops ∧ st'.ip = st0.ip + 1 ∧ st'.controlStack = st0.controlStack := by
          intro op st' hni hncf hst' heOk
          have hunL : ∀ (f : Int → Int), st' = unaryNumOp st0 f →
              st'.ops = st0.ops ∧ st'.ip = st0.ip + 1 ∧ st'.controlStack = st0.controlStack := by
            intro f hf; unfold unaryNumOp at hf
            cases hst0 : st0.stack with
            | nil => rw [hst0] at hf; subst hf; simp [fail] at heOk
            | cons a r =>
              rw [hst0] at hf; try dsimp only at hf
              cases hd0 : decodeNum st0.cfg a with
              | error _ => rw [hd0] at hf; subst hf; simp [fail] at heOk
              | ok av =>
                rw [hd0] at hf; try dsimp only at hf
                cases he0 : encodeNumChecked st0.cfg (f av) with
                | error _ => rw [he0] at hf; subst hf; simp [fail] at heOk
                | ok _ => rw [he0] at hf; subst hf; exact ⟨rfl, rfl, rfl⟩
          have hbinL : ∀ (f : Int → Int → Int), st' = binaryNumOp st0 f →
              st'.ops = st0.ops ∧ st'.ip = st0.ip + 1 ∧ st'.controlStack = st0.controlStack := by
            intro f hf; unfold binaryNumOp at hf
            cases hst0 : st0.stack with
            | nil => rw [hst0] at hf; subst hf; simp [fail] at heOk
            | cons b r1 => cases r1 with
              | nil => rw [hst0] at hf; subst hf; simp [fail] at heOk
              | cons a r =>
                rw [hst0] at hf; try dsimp only at hf
                cases hd1 : decodeNum st0.cfg a with
                | error _ => rw [hd1] at hf; subst hf; simp [fail] at heOk
                | ok av =>
                  rw [hd1] at hf; try dsimp only at hf
                  cases hd2 : decodeNum st0.cfg b with
                  | error _ => rw [hd2] at hf; subst hf; simp [fail] at heOk
                  | ok bv =>
                    rw [hd2] at hf; try dsimp only at hf
                    cases he0 : encodeNumChecked st0.cfg (f av bv) with
                    | error _ => rw [he0] at hf; subst hf; simp [fail] at heOk
                    | ok _ => rw [he0] at hf; subst hf; exact ⟨rfl, rfl, rfl⟩
          have hcmpL : ∀ (f : Int → Int → Bool), st' = binaryCmpOp st0 f →
              st'.ops = st0.ops ∧ st'.ip = st0.ip + 1 ∧ st'.controlStack = st0.controlStack := by
            intro f hf; unfold binaryCmpOp at hf
            cases hst0 : st0.stack with
            | nil => rw [hst0] at hf; subst hf; simp [fail] at heOk
            | cons b r1 => cases r1 with
              | nil => rw [hst0] at hf; subst hf; simp [fail] at heOk
              | cons a r =>
                rw [hst0] at hf; try dsimp only at hf
                cases hd1 : decodeNum st0.cfg a with
                | error _ => rw [hd1] at hf; subst hf; simp [fail] at heOk
                | ok av =>
                  rw [hd1] at hf; try dsimp only at hf
                  cases hd2 : decodeNum st0.cfg b with
                  | error _ => rw [hd2] at hf; subst hf; simp [fail] at heOk
                  | ok bv => rw [hd2] at hf; subst hf; exact ⟨rfl, rfl, rfl⟩
          cases op
          all_goals simp only [stepActive, pushChecked, fail] at hst'
          all_goals try dsimp only at hst'
          all_goals (first
            | exact absurd rfl hni
            | (simp [isControlFlowOp] at hncf; done)
            | (subst hst'; exact ⟨rfl, rfl, rfl⟩)
            | exact hunL _ hst'
            | exact hbinL _ hst'
            | exact hcmpL _ hst'
            | (subst hst'; simp at heOk; done)
            | (repeat (split at hst' <;> first | (subst hst'; simp at heOk; done) | (subst hst'; exact ⟨rfl, rfl, rfl⟩) | skip)))
        have ⟨h1, h2, h3⟩ := hgen (ops[start]'hltOps) (stepActive st0 (ops[start]'hltOps)) hnotInv hcf rfl hokStep
        exact ⟨h1.trans hops, by rw [h2, hip], h3⟩
      rcases ih n (by omega) (start + 1) (by omega) (by omega)
        (stepOne st0 (ops[start]'hltOps)) astMid ast1 (m0 + stepCost st0 (ops[start]'hltOps))
        hinv.1 hinv.2.1 hokStep (by rw [hinv.2.2]; exact hact) hrefMid hexec fuel hok1 with
        ⟨st1, m1, h1, h2, h3, h4, h5, h6⟩
      exact ⟨st1, m1, h1, h2, h3, h4.trans hinv.2.2, h5, hstepRW.trans h6⟩

/-! ## Section 5: The 4 Key Witness-Dependent Loop Lemmas (Pure Kernel Lean 4!) -/

/-! ### Lemma 1: `merklePruned_sibs_le_smax` -/

/-- One level of pruned Merkle multiproof pairing on a sorted list of node indices:
    returns `(parentIndices, siblingsConsumedAtThisLevel)`. -/
def merklePrunedStep : List Nat → List Nat × Nat
  | [] => ([], 0)
  | [x] => ([x / 2], 1)
  | x :: y :: rest =>
    if x % 2 = 0 ∧ y = x + 1 then
      let (ps, s) := merklePrunedStep rest
      (x / 2 :: ps, s)
    else
      let (ps, s) := merklePrunedStep (y :: rest)
      (x / 2 :: ps, s + 1)

/-- Total sibling hashes consumed across `H` levels of a pruned Merkle multiproof. -/
def merklePrunedSibs : Nat → List Nat → Nat
  | 0, _ => 0
  | h + 1, xs =>
    let (ps, s) := merklePrunedStep xs
    s + merklePrunedSibs h ps

/-- Exact closed-form maximum number of pruned Merkle siblings for `k` leaves at height `H`:
    `s_max(k, H) = 2 - k + ∑_{l=1}^{H-1} min(k, 2^l)`. -/
def sMax (k H : Nat) : Nat :=
  let sumLevels := (List.range H).foldl (fun acc l => acc + if l = 0 then 0 else min k (2 ^ l)) 0
  sumLevels + 2 - k

/-- Strictly increasing list of natural numbers, all `< bound`. -/
def StrictlySortedLt (bound : Nat) : List Nat → Prop
  | [] => True
  | [x] => x < bound
  | x :: y :: rest => x < y ∧ StrictlySortedLt bound (y :: rest)

private theorem strictlySortedLt_head_lt {bound x : Nat} {xs : List Nat}
    (h : StrictlySortedLt bound (x :: xs)) : x < bound := by
  induction xs generalizing x with
  | nil => exact h
  | cons y rest ih => exact Nat.lt_trans h.1 (ih h.2)

private theorem strictlySortedLt_head_le_all {bound : Nat} :
    ∀ (ws : List Nat) (w : Nat), StrictlySortedLt bound (w :: ws) → ∀ z ∈ w :: ws, w ≤ z
  | [], w, _, z, hz => by simp at hz; subst hz; exact Nat.le_refl _
  | w2 :: ws2, w, ⟨h1, h2⟩, z, hz => by
    simp at hz
    rcases hz with rfl | hz'
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_of_lt h1) (strictlySortedLt_head_le_all ws2 w2 h2 z (by simpa using hz'))

private theorem strictlySortedLt_length_add_le {bound : Nat} :
    ∀ (ys : List Nat), ys ≠ [] → StrictlySortedLt bound ys →
      ∀ a, (∀ z ∈ ys, a ≤ z) → ys.length + a ≤ bound
  | [], hne, _, _, _ => absurd rfl hne
  | [u], _, hu, a, hall => by
    have ha : a ≤ u := hall u (by simp)
    simp only [StrictlySortedLt] at hu
    simp; omega
  | u :: v :: vs, _, ⟨huv, hrest⟩, a, hall => by
    have hau : a ≤ u := hall u (by simp)
    have hsub := strictlySortedLt_length_add_le (v :: vs) (by simp) hrest (u + 1) (fun z hz => by
      have hvz := strictlySortedLt_head_le_all vs v hrest z hz
      omega)
    simp at hsub ⊢; omega

private theorem strictlySortedLt_length_le :
    ∀ {xs : List Nat} {bound : Nat}, StrictlySortedLt bound xs → xs.length ≤ bound
  | [], _, _ => Nat.zero_le _
  | x :: rest, bound, h => by
    have h1 := strictlySortedLt_length_add_le (x :: rest) (by simp) h x (strictlySortedLt_head_le_all rest x h)
    omega

/-- **Key Algebraic Identity at Every Merkle Level:**
    `s + n = 2 * n'` where `n = xs.length`, `n' = (merklePrunedStep xs).1.length`, `s = (merklePrunedStep xs).2`! -/
private theorem merklePrunedStep_identity :
    ∀ xs : List Nat,
      (merklePrunedStep xs).2 + xs.length = 2 * (merklePrunedStep xs).1.length
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    simp only [merklePrunedStep]
    split
    · have ih := merklePrunedStep_identity rest
      simp only [List.length_cons] at ih ⊢; omega
    · have ih := merklePrunedStep_identity (y :: rest)
      simp only [List.length_cons] at ih ⊢; omega

private theorem merklePrunedStep_len_le :
    ∀ xs : List Nat, (merklePrunedStep xs).1.length ≤ xs.length
  | [] => Nat.le_refl 0
  | [_] => Nat.le_refl 1
  | x :: y :: rest => by
    simp only [merklePrunedStep]
    split
    · have ih := merklePrunedStep_len_le rest
      simp only [List.length_cons]; omega
    · have ih := merklePrunedStep_len_le (y :: rest)
      simp only [List.length_cons] at ih ⊢; omega

private theorem merklePrunedStep_nonempty :
    ∀ xs : List Nat, xs ≠ [] → (merklePrunedStep xs).1 ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [merklePrunedStep]
  | x :: y :: rest, _ => by
    simp only [merklePrunedStep]
    split <;> simp

private theorem merklePrunedStep_sorted :
    ∀ (h : Nat) (xs : List Nat),
      StrictlySortedLt (2 ^ (h + 1)) xs →
      StrictlySortedLt (2 ^ h) (merklePrunedStep xs).1
  | h, [], _ => trivial
  | h, [x], hx => by
    simp only [merklePrunedStep, StrictlySortedLt] at hx ⊢
    rw [Nat.pow_succ] at hx; omega
  | h, x :: y :: rest, ⟨hxy, hrest⟩ => by
    have hxlt : x < 2 ^ (h + 1) := Nat.lt_trans hxy (strictlySortedLt_head_lt hrest)
    have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
    simp only [merklePrunedStep]
    split
    · next hpair =>
      have ih := merklePrunedStep_sorted h rest (by
        cases rest with
        | nil => trivial
        | cons z zs => exact hrest.2)
      cases hps : merklePrunedStep rest with
      | mk ps s =>
        rw [hps] at ih
        dsimp only at ih ⊢
        cases ps with
        | nil => simp only [StrictlySortedLt]; omega
        | cons p ps' =>
          refine ⟨?_, ih⟩
          cases rest with
          | nil => simp [merklePrunedStep] at hps
          | cons z zs =>
            have hhead : p = z / 2 := by
              cases zs with
              | nil => simp [merklePrunedStep] at hps; exact hps.1.1.symm
              | cons w ws =>
                simp only [merklePrunedStep] at hps
                split at hps <;> (simp only [Prod.mk.injEq] at hps; exact (List.cons.inj hps.1).1.symm)
            rw [hhead]
            have hyz : y < z := hrest.1
            omega
    · next hnotpair =>
      have ih := merklePrunedStep_sorted h (y :: rest) hrest
      cases hps : merklePrunedStep (y :: rest) with
      | mk ps s =>
        rw [hps] at ih
        dsimp only at ih ⊢
        cases ps with
        | nil =>
          exfalso
          have hne := merklePrunedStep_nonempty (y :: rest) (by simp)
          rw [hps] at hne; exact hne rfl
        | cons p ps' =>
          refine ⟨?_, ih⟩
          have hhead : p = y / 2 := by
            cases rest with
            | nil => simp [merklePrunedStep] at hps; exact hps.1.1.symm
            | cons z zs =>
              simp only [merklePrunedStep] at hps
              split at hps <;> (simp only [Prod.mk.injEq] at hps; exact (List.cons.inj hps.1).1.symm)
          rw [hhead]
          omega

/-- Sum of `min k (2^l)` for `l = 1 .. H - 1`. -/
def sMaxSum : Nat → Nat → Nat
  | _, 0 => 0
  | _, 1 => 0
  | k, h + 2 => sMaxSum k (h + 1) + min k (2 ^ (h + 1))

private theorem sMax_eq_sMaxSum (k H : Nat) :
    sMax k H = sMaxSum k H + 2 - k := by
  unfold sMax
  suffices h : (List.range H).foldl (fun acc l => acc + if l = 0 then 0 else min k (2 ^ l)) 0 = sMaxSum k H by
    rw [h]
  induction H with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    cases n with
    | zero => rfl
    | succ m => simp [sMaxSum]

/-- Telescoping bound: `merklePrunedSibs H xs + xs.length ≤ sMaxSum k H + 2` for `1 ≤ xs.length ≤ k`. -/
private theorem merklePrunedSibs_telescope :
    ∀ (H k : Nat) (xs : List Nat),
      xs ≠ [] → xs.length ≤ k → StrictlySortedLt (2 ^ H) xs →
      merklePrunedSibs H xs + xs.length ≤ sMaxSum k H + 2
  | 0, k, xs, _, _, hss => by
    have hlen : xs.length ≤ 1 := strictlySortedLt_length_le (by simpa using hss)
    simp [merklePrunedSibs, sMaxSum]; omega
  | 1, k, xs, _, _, hss => by
    have hstep := merklePrunedStep_identity xs
    have hss1 := merklePrunedStep_sorted 0 xs hss
    have hlen1 : (merklePrunedStep xs).1.length ≤ 1 := strictlySortedLt_length_le (by simpa using hss1)
    simp only [merklePrunedSibs, sMaxSum, Nat.add_zero]
    omega
  | h + 2, k, xs, hne, hlk, hss => by
    have hstep := merklePrunedStep_identity xs
    have hss1 := merklePrunedStep_sorted (h + 1) xs hss
    have hne1 := merklePrunedStep_nonempty xs hne
    have hlen_le_k : (merklePrunedStep xs).1.length ≤ k := Nat.le_trans (merklePrunedStep_len_le xs) hlk
    have hlen_le_pow : (merklePrunedStep xs).1.length ≤ 2 ^ (h + 1) := strictlySortedLt_length_le hss1
    have hlen_min : (merklePrunedStep xs).1.length ≤ min k (2 ^ (h + 1)) := Nat.le_min.mpr ⟨hlen_le_k, hlen_le_pow⟩
    have ih := merklePrunedSibs_telescope (h + 1) k (merklePrunedStep xs).1 hne1 hlen_le_k hss1
    conv => lhs; unfold merklePrunedSibs
    conv => rhs; unfold sMaxSum
    dsimp only
    omega

/-- **Key Witness-Dependent Loop Lemma 1 (`merklePruned_sibs_le_smax`):**
    For ANY strictly increasing list `xs` of `k ≥ 1` leaf indices in `[0, 2^H)`,
    the pruned Merkle multiproof consumes at most `sMax k H` sibling hashes! -/
theorem merklePruned_sibs_le_smax (H : Nat) (xs : List Nat)
    (hne : xs ≠ []) (hss : StrictlySortedLt (2 ^ H) xs) :
    merklePrunedSibs H xs ≤ sMax xs.length H := by
  rw [sMax_eq_sMaxSum]
  have h := merklePrunedSibs_telescope H xs.length xs hne (Nat.le_refl _) hss
  omega

/-- Exact `sMax` values for shipped leaders (`whir-m1-d13-v2`, `minivm-v3`, `whir-m2-blake3`). -/
theorem sMax_9_19 : sMax 9 19 = 142 := by decide
theorem sMax_8_19 : sMax 8 19 = 128 := by decide
theorem sMax_9_22 : sMax 9 22 = 169 := by decide
theorem sMax_8_22 : sMax 8 22 = 152 := by decide
theorem sMax_7_22 : sMax 7 22 = 134 := by decide

/-- Monotonicity of `sMax k H` in `k` whenever `k < 2 ^ (H - 1)` (always satisfied for `k ≤ 30, H ≥ 19`). -/
theorem sMax_le_step (k H : Nat) (hH : 2 ≤ H) (hlt : k < 2 ^ (H - 1)) :
    sMax k H ≤ sMax (k + 1) H := by
  rw [sMax_eq_sMaxSum, sMax_eq_sMaxSum]
  have hmonoSum : ∀ n, sMaxSum k n ≤ sMaxSum (k + 1) n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl 0
    | succ m ih =>
      cases m with
      | zero => exact Nat.le_refl 0
      | succ r =>
        simp only [sMaxSum]
        have hmin : min k (2 ^ (r + 1)) ≤ min (k + 1) (2 ^ (r + 1)) := by omega
        omega
  cases H with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ r =>
      simp only [sMaxSum]
      have h1 := hmonoSum (r + 1)
      have h2 : min k (2 ^ (r + 1)) + 1 ≤ min (k + 1) (2 ^ (r + 1)) := by
        simp only [Nat.succ_sub_one] at hlt; omega
      omega

/-- General monotonicity `sMax m H ≤ sMax mMax H` for `m ≤ mMax ≤ 2 ^ (H - 1)`. -/
theorem sMax_mono {m mMax H : Nat} (hH : 2 ≤ H) (hm : m ≤ mMax) (hlt : mMax ≤ 2 ^ (H - 1)) :
    sMax m H ≤ sMax mMax H := by
  induction mMax with
  | zero =>
    have hm0 : m = 0 := by omega
    rw [hm0]; exact Nat.le_refl _
  | succ k ih =>
    by_cases hmk : m = k + 1
    · rw [hmk]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (sMax_le_step k H hH (by omega))

/-! ### Lemma 2: `shard_slack_mono` -/

/-- **Key Witness-Dependent Loop Lemma 2 (`shard_slack_mono`):**
    In a constant-padded Merkle + folding shard (where `pad + sibs = padTarget` is fixed and
    each distinct leaf adds `leafBytes` to `scriptSigLen`), dropping duplicate query leaves
    (`m → m' ≤ mMax`) **strictly improves** op-cost slack whenever one leaf's op-cost
    `leafOpCost ≥ 800 * leafBytes` (and `s ≤ sMax m H ≤ sMax mMax H`).
    Hence `m = mMax` (all-distinct leaves) is the **global worst case**! -/
theorem shard_slack_mono
    {baseUnlLen leafBytes baseCost leafCost sibCost H mMax m s : Nat}
    (hm : m ≤ mMax)
    (hs : s ≤ sMax m H)
    (hsMono : sMax m H ≤ sMax mMax H)
    (hdom : 800 * leafBytes ≤ leafCost) :
    let cost (m' s' : Nat) := baseCost + leafCost * m' + sibCost * s'
    let budget (m' : Nat) := maxOpCost (baseUnlLen + leafBytes * m')
    budget mMax - cost mMax (sMax mMax H) ≤ budget m - cost m s ∧
    (cost mMax (sMax mMax H) ≤ budget mMax → cost m s ≤ budget m) := by
  intro cost budget
  have hbud : budget mMax = budget m + 800 * leafBytes * (mMax - m) := by
    simp only [budget, maxOpCost]
    have : baseUnlLen + leafBytes * mMax + 41 = (baseUnlLen + leafBytes * m + 41) + leafBytes * (mMax - m) := by
      have hsub : m + (mMax - m) = mMax := Nat.add_sub_cancel' hm
      calc baseUnlLen + leafBytes * mMax + 41
          = baseUnlLen + leafBytes * (m + (mMax - m)) + 41 := by rw [hsub]
        _ = baseUnlLen + (leafBytes * m + leafBytes * (mMax - m)) + 41 := by rw [Nat.mul_add]
        _ = (baseUnlLen + leafBytes * m + 41) + leafBytes * (mMax - m) := by omega
    rw [this, Nat.mul_add, Nat.mul_assoc]
  have hleafDiff : leafCost * mMax = leafCost * m + leafCost * (mMax - m) := by
    have hsub : m + (mMax - m) = mMax := Nat.add_sub_cancel' hm
    conv => lhs; rw [← hsub, Nat.mul_add]
  have hdomMul : 800 * leafBytes * (mMax - m) ≤ leafCost * (mMax - m) :=
    Nat.mul_le_mul_right (mMax - m) hdom
  have hsLe : sibCost * s ≤ sibCost * sMax mMax H :=
    Nat.mul_le_mul_left sibCost (Nat.le_trans hs hsMono)
  have hcostDiff : cost m s + 800 * leafBytes * (mMax - m) ≤ cost mMax (sMax mMax H) := by
    simp only [cost]
    omega
  constructor
  · omega
  · intro hmax; omega

/-- Hash-iteration monotonicity companion to `shard_slack_mono`:
    if `leafBytes ≤ 2 * leafHash` and `s ≤ sMax m H ≤ sMax mMax H`, then
    the worst-case hash-iteration bound at `m = mMax` implies `hashIters ≤ maxHashItersStd` for ALL `m ≤ mMax`! -/
theorem shard_hash_mono
    {baseUnlLen leafBytes baseHash leafHash sibHash H mMax m s : Nat}
    (hm : m ≤ mMax)
    (hs : s ≤ sMax m H)
    (hsMono : sMax m H ≤ sMax mMax H)
    (hdom : leafBytes ≤ 2 * leafHash)
    (hmax : baseHash + leafHash * mMax + sibHash * sMax mMax H ≤ maxHashItersStd (baseUnlLen + leafBytes * mMax)) :
    baseHash + leafHash * m + sibHash * s ≤ maxHashItersStd (baseUnlLen + leafBytes * m) := by
  unfold maxHashItersStd at *
  have hleafDiff : leafHash * mMax = leafHash * m + leafHash * (mMax - m) := by
    conv => lhs; rw [← Nat.add_sub_cancel' hm, Nat.mul_add]
  have hlenDiff : baseUnlLen + leafBytes * mMax = (baseUnlLen + leafBytes * m) + leafBytes * (mMax - m) := by
    have : leafBytes * mMax = leafBytes * m + leafBytes * (mMax - m) := by
      conv => lhs; rw [← Nat.add_sub_cancel' hm, Nat.mul_add]
    omega
  have hdomMul : leafBytes * (mMax - m) ≤ 2 * (leafHash * (mMax - m)) := by
    calc leafBytes * (mMax - m) ≤ (2 * leafHash) * (mMax - m) := Nat.mul_le_mul_right _ hdom
      _ = 2 * (leafHash * (mMax - m)) := Nat.mul_assoc _ _ _
  have hsLe : sibHash * s ≤ sibHash * sMax mMax H :=
    Nat.mul_le_mul_left sibHash (Nat.le_trans hs hsMono)
  omega

/-! ### Lemma 3: `ctxLoop_cost_le` -/

/-- Exact serialized CTX record byte length of one transaction output:
    `8 (value) + 1 (catLen) + cat.size + 2 (comLen) + com.size + 8 (amt) + 4 (lockLen) + lock.size`. -/
def ctxRecordLen (o : TxOutput) : Nat :=
  23 + (encodeTokenCategory o.token).size + (encodeTokenCommitment o.token).size + o.lockingBytecode.size

/-- Total serialized CTX record bytes across a list of transaction outputs. -/
def ctxTotalRecBytes : List TxOutput → Nat
  | [] => 0
  | o :: os => ctxRecordLen o + ctxTotalRecBytes os

/-- Exact cumulative `OP_CAT` push-bytes charged while appending outputs one-by-one onto an
    initial `accLen`-byte prefix (starts at `4` bytes for the `u32le` output count). -/
def ctxCumCatBytes (accLen : Nat) : List TxOutput → Nat
  | [] => 0
  | o :: os =>
    let nextLen := accLen + ctxRecordLen o
    nextLen + ctxCumCatBytes nextLen os

/-- **Quadratic Prefix-Sum Identity (`ctxCumCatBytes_le`):**
    `ctxCumCatBytes accLen os ≤ os.length * (accLen + ctxTotalRecBytes os)`. -/
theorem ctxCumCatBytes_le :
    ∀ (os : List TxOutput) (accLen : Nat),
      ctxCumCatBytes accLen os ≤ os.length * (accLen + ctxTotalRecBytes os)
  | [], _ => by simp [ctxCumCatBytes]
  | o :: os, accLen => by
    simp only [ctxCumCatBytes, ctxTotalRecBytes, List.length_cons]
    have ih := ctxCumCatBytes_le os (accLen + ctxRecordLen o)
    have h2 : accLen + ctxRecordLen o + ctxTotalRecBytes os = accLen + (ctxRecordLen o + ctxTotalRecBytes os) := by omega
    rw [h2] at ih
    rw [Nat.succ_mul]
    omega

/-- Closed-form worst-case `VmMetrics` upper bound for the `CTX` output serialization loop
    parameterized by `(n_outputs, totalRecBytes)`. -/
def ctxLoopBound (perOutOps perOutPush perOutArith : Nat) (fixedM : VmMetrics)
    (n totalRecBytes : Nat) : VmMetrics := {
  evalOps   := fixedM.evalOps + n * perOutOps
  pushBytes := fixedM.pushBytes + n * (perOutPush + 4 + totalRecBytes)
  arithCost := fixedM.arithCost + n * perOutArith
  hashIters := fixedM.hashIters + sha256Iters (4 + totalRecBytes)
}

/-- **Key Witness-Dependent Loop Lemma 3 (`ctxLoop_cost_le`):**
    For ANY list of `n` transaction outputs with total record bytes `totalRecBytes`,
    the exact quadratic `CTX` loop metrics are bounded componentwise by
    `ctxLoopBound perOutOps perOutPush perOutArith fixedM n totalRecBytes`! -/
theorem ctxLoop_cost_le (perOutOps perOutPush perOutArith : Nat) (fixedM : VmMetrics)
    (os : List TxOutput) :
    let n := os.length
    let tot := ctxTotalRecBytes os
    let actual : VmMetrics := {
      evalOps   := fixedM.evalOps + n * perOutOps
      pushBytes := fixedM.pushBytes + n * perOutPush + ctxCumCatBytes 4 os
      arithCost := fixedM.arithCost + n * perOutArith
      hashIters := fixedM.hashIters + sha256Iters (4 + tot)
    }
    actual ≤ ctxLoopBound perOutOps perOutPush perOutArith fixedM n tot := by
  intro n tot actual
  have hcat : ctxCumCatBytes 4 os ≤ n * (4 + tot) := ctxCumCatBytes_le os 4
  refine ⟨Nat.le_refl _, ?_, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  simp only [actual, ctxLoopBound]
  have hdist : n * (perOutPush + 4 + tot) = n * perOutPush + n * (4 + tot) := by
    rw [show perOutPush + 4 + tot = perOutPush + (4 + tot) by omega, Nat.mul_add]
  omega

/-- Monotonicity of `ctxLoopBound` in `(n, totalRecBytes)`. -/
theorem ctxLoopBound_mono {pO pP pA : Nat} {fM : VmMetrics}
    {n1 n2 t1 t2 : Nat} (hn : n1 ≤ n2) (ht : t1 ≤ t2) :
    ctxLoopBound pO pP pA fM n1 t1 ≤ ctxLoopBound pO pP pA fM n2 t2 := by
  refine ⟨Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _,
          Nat.add_le_add_left (Nat.mul_le_mul hn (by omega)) _,
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _,
          Nat.add_le_add_left (sha256Iters_mono (by omega)) _,
          Nat.le_refl _, Nat.le_refl _⟩

/-! ### Lemma 4: `sqzRejection_cost_le` & `sqzQ_cost_le` -/

/-- **Key Witness-Dependent Loop Lemma 4a (`sqzRejection_cost_le`):**
    Across `nCalls` invocations of `SQZ_EF` with `k_0, ..., k_{nCalls-1}` rejection retries
    summing to `r_ef = ∑ k_i`, total `SQZ_EF` metrics are bounded by
    `scaleMetrics nCalls acceptCost + scaleMetrics r_ef rejectCost`. -/
def sqzEfTotalBound (nCalls r_ef : Nat) (acceptCost rejectCost : VmMetrics) : VmMetrics :=
  scaleMetrics nCalls acceptCost + scaleMetrics r_ef rejectCost

theorem sqzRejection_cost_le (acceptCost rejectCost : VmMetrics) :
    ∀ (ks : List Nat),
      ks.foldl (fun acc k => acc + (acceptCost + scaleMetrics k rejectCost)) 0 ≤
      sqzEfTotalBound ks.length (ks.foldl (· + ·) 0) acceptCost rejectCost := by
  suffices hgen : ∀ (ks : List Nat) (initM : VmMetrics) (initN initR : Nat),
      initM ≤ sqzEfTotalBound initN initR acceptCost rejectCost →
      ks.foldl (fun acc k => acc + (acceptCost + scaleMetrics k rejectCost)) initM ≤
      sqzEfTotalBound (initN + ks.length) (ks.foldl (· + ·) initR) acceptCost rejectCost by
    intro ks
    have h := hgen ks 0 0 0 (by simp [sqzEfTotalBound, scaleMetrics_zero]; exact VmMetrics.le_refl 0)
    simpa using h
  intro ks
  induction ks with
  | nil =>
    intro initM initN initR hinit
    simpa using hinit
  | cons k rest ih =>
    intro initM initN initR hinit
    simp only [List.foldl_cons, List.length_cons]
    have hstep : initM + (acceptCost + scaleMetrics k rejectCost) ≤
        sqzEfTotalBound (initN + 1) (initR + k) acceptCost rejectCost := by
      refine VmMetrics.le_trans (VmMetrics.add_le_add hinit (VmMetrics.le_refl _)) ?_
      unfold sqzEfTotalBound
      cases acceptCost; cases rejectCost
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [VmMetrics.add_evalOps, VmMetrics.add_pushBytes, VmMetrics.add_arithCost,
          VmMetrics.add_hashIters, VmMetrics.add_sigChecks, VmMetrics.add_fnCount,
          scaleMetrics, Nat.add_mul, Nat.one_mul] <;> omega
    have hfin := ih (initM + (acceptCost + scaleMetrics k rejectCost)) (initN + 1) (initR + k) hstep
    rw [show initN + (rest.length + 1) = initN + 1 + rest.length by omega]
    exact hfin

/-- **Key Witness-Dependent Loop Lemma 4b (`sqzQ_cost_le`):**
    Parameterized `SQZ_Q_VERIFY` cost bound in `r_q` extra loop/dedup steps beyond base cost `baseQ`. -/
def sqzQTotalBound (baseQ extraStepQ : VmMetrics) (r_q : Nat) : VmMetrics :=
  baseQ + scaleMetrics r_q extraStepQ

theorem sqzQ_cost_le {baseQ extraStepQ actual : VmMetrics} {r_q r_q_max : Nat}
    (hr : r_q ≤ r_q_max)
    (hact : actual ≤ sqzQTotalBound baseQ extraStepQ r_q) :
    actual ≤ sqzQTotalBound baseQ extraStepQ r_q_max :=
  VmMetrics.le_trans hact
    (VmMetrics.add_le_add (VmMetrics.le_refl baseQ) (scaleMetrics_le_mono hr (VmMetrics.le_refl extraStepQ)))

end CashVM.AbsCost
