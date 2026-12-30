import CashVM.MiniVmV3CertHelpers
import CashVM.MiniVmV2Bisim
import CashVM.WhirD13V2CertFinalEval

/-!
# CashVM.MiniVmV3CertFinalEval

Direct zero-`sorry` Lean 4 bytecode certification of `mv3FnBody_62` (`FINAL_EVAL`, 765 ops,
0 loops, 0 branches) from shipped `minivm-v3/code/blob1.hex`:

- Evaluates a 128-coefficient `F_{p³}` polynomial packed as 128 × 17B-slot Kronecker integers
  (in the exact top-to-bottom stack order `[pack17 c_{127}, ..., pack17 c_0]` emitted by
  `PACK_FP`, `mv3FnBody_61`) at base-field query point `u ∈ F_p`.
- Uses baby-step giant-step (`GH = 16` baby powers `u¹..u¹⁶` via 5 × `MUL_MOD_P_3X` `mv3FnBody_31`,
  `GG = 8` giant Horner groups of 16 terms with 7 × `HORNER_STEP` `mv3FnBody_26` and 1 × `UNPK_SK`
  `mv3FnBody_58`), and computes `u¹²⁷ mod P = u¹⁵ · (u¹⁶)⁷` via 5 × `MUL_MOD_P` `mv3FnBody_34`.
- Returns exact `WhirD13V2Spec.finalEvalSpec coeffs u = (evalPoly128EF3 coeffs u, u^127 mod P)`
  at exact cost `1143`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV3Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Spec CashVM.MiniVmV2Cert
open CashVM.MiniVmV3Bytes CashVM.MiniVmV3Decode CashVM.MiniVmV2Bisim

/-! ## Section 1: Pure `EF3` Polynomial & Packed-17B Algebraic Helpers -/

private theorem mv3_fe_mul_emod_l (a b : Int) : ((a % P) * b) % P = (a * b) % P := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem mv3_fe_mul_emod_r (a b : Int) : (a * (b % P)) % P = (a * b) % P := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem mv3_fe_fpPow_canon (u : Int) (n : Nat) : FpCanon (fpPow u n) := by
  cases n with
  | zero => exact ⟨by unfold fpPow; decide, by unfold fpPow; decide⟩
  | succ m =>
    exact ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩

private theorem mv3_fe_fpPow_one (u : Int) (hu : FpCanon u) : fpPow u 1 = u := by
  simp only [fpPow, Int.one_mul]; exact Int.emod_eq_of_lt hu.1 hu.2

private theorem mv3_int_pow_add (u : Int) (a b : Nat) : u ^ (a + b) = u ^ a * u ^ b := by
  induction b with
  | zero => simp [Int.pow_zero]
  | succ m ih => rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

private theorem mv3_fe_fpPow_mul (u : Int) (a b : Nat) :
    (fpPow u a * fpPow u b) % P = fpPow u (a + b) := by
  rw [fpPow_eq_pow_mod, fpPow_eq_pow_mod, fpPow_eq_pow_mod, mv3_int_pow_add]
  rw [mv3_fe_mul_emod_l, mv3_fe_mul_emod_r]

private theorem mv3_fe_ef3_add_zero (a : EF3) (ha : a.canonical) : EF3.add a EF3.zero = a := by
  cases a with | mk c0 c1 c2 =>
  unfold EF3.add EF3.zero fAdd; simp only [Int.add_zero, EF3.mk.injEq]
  exact ⟨Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2⟩

private theorem mv3_fe_ef3_add_comm (a b : EF3) : EF3.add a b = EF3.add b a := by
  cases a; cases b; unfold EF3.add fAdd; simp only [EF3.mk.injEq, Int.add_comm, and_self]

private theorem mv3_fe_ef3_add_assoc (a b c : EF3) : EF3.add (EF3.add a b) c = EF3.add a (EF3.add b c) := by
  cases a; cases b; cases c; unfold EF3.add fAdd; simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> (
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, Int.add_assoc]
    rw [Int.add_emod _ (_ % P), Int.emod_emod, ← Int.add_emod])

private theorem mv3_fe_ef3_scale_zero (s : Int) : EF3.scale EF3.zero s = EF3.zero := by
  unfold EF3.scale EF3.zero fMul; simp

private theorem mv3_fe_ef3_scale_add (a b : EF3) (s : Int) :
    EF3.scale (EF3.add a b) s = EF3.add (EF3.scale a s) (EF3.scale b s) := by
  cases a; cases b; unfold EF3.scale EF3.add fMul fAdd; simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> (rw [mv3_fe_mul_emod_l, Int.add_mul, Int.add_emod])

private theorem mv3_fe_ef3_scale_scale (a : EF3) (s t : Int) :
    EF3.scale (EF3.scale a s) t = EF3.scale a ((s * t) % P) := by
  cases a; unfold EF3.scale fMul; simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> (rw [mv3_fe_mul_emod_l, mv3_fe_mul_emod_r, Int.mul_assoc])

private theorem mv3_fe_evalPolyEF3_canon (cs : List EF3) (u : Int) : (evalPolyEF3 cs u).canonical := by
  cases cs with
  | nil => exact mv2_ef3_zero_canon
  | cons _ _ => exact mv2_ef3_add_canon _ _

private theorem mv3_fe_evalPolyEF3_append (xs ys : List EF3) (u : Int) :
    evalPolyEF3 (xs ++ ys) u = EF3.add (evalPolyEF3 xs u) (EF3.scale (evalPolyEF3 ys u) (fpPow u xs.length)) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, List.length_nil, evalPolyEF3, fpPow]
    have hc := mv3_fe_evalPolyEF3_canon ys u
    have h1 : EF3.scale (evalPolyEF3 ys u) 1 = evalPolyEF3 ys u := by
      cases he : evalPolyEF3 ys u with
      | mk c0 c1 c2 =>
        rw [he] at hc
        unfold EF3.scale fMul; simp only [Int.mul_one, EF3.mk.injEq]
        exact ⟨Int.emod_eq_of_lt hc.1.1 hc.1.2, Int.emod_eq_of_lt hc.2.1.1 hc.2.1.2, Int.emod_eq_of_lt hc.2.2.1 hc.2.2.2⟩
    have h0 : EF3.add EF3.zero (evalPolyEF3 ys u) = evalPolyEF3 ys u := by
      rw [mv3_fe_ef3_add_comm]; exact mv3_fe_ef3_add_zero _ hc
    rw [h1, h0]
  | cons x xs' ih =>
    simp only [List.cons_append, List.length_cons, evalPolyEF3]
    rw [ih, mv3_fe_ef3_scale_add, mv3_fe_ef3_scale_scale, mv3_fe_ef3_add_assoc]
    rfl

private def mv3MacAccum (s : List EF3) (base j : Nat) : Nat → Int → EF3 → EF3
  | 0, _, acc => acc
  | k + 1, u, acc =>
    mv3MacAccum s base (j + 1) k u (EF3.add acc (EF3.scale (s.getD (base + j) EF3.zero) (fpPow u j)))

private def mv3PolySumFrom (s : List EF3) (base j : Nat) : Nat → Int → EF3
  | 0, _ => EF3.zero
  | k + 1, u =>
    EF3.add (EF3.scale (s.getD (base + j) EF3.zero) (fpPow u j)) (mv3PolySumFrom s base (j + 1) k u)

private theorem mv3MacAccum_eq_add_polySumFrom (s : List EF3) (base j k : Nat) (u : Int) (acc : EF3)
    (hacc : acc.canonical) :
    mv3MacAccum s base j k u acc = EF3.add acc (mv3PolySumFrom s base j k u) := by
  induction k generalizing j acc with
  | zero => simp [mv3MacAccum, mv3PolySumFrom, mv3_fe_ef3_add_zero acc hacc]
  | succ m ih =>
    simp only [mv3MacAccum, mv3PolySumFrom]
    rw [ih (j + 1) _ (mv2_ef3_add_canon _ _), mv3_fe_ef3_add_assoc]

private theorem mv3PolySumFrom_eq_scale_evalPoly (s : List EF3) (base j k : Nat) (u : Int)
    (hb : base + j + k ≤ s.length) :
    mv3PolySumFrom s base j k u = EF3.scale (evalPolyEF3 ((s.drop (base + j)).take k) u) (fpPow u j) := by
  induction k generalizing j with
  | zero => simp [mv3PolySumFrom, evalPolyEF3, mv3_fe_ef3_scale_zero]
  | succ m ih =>
    have hlt : base + j < s.length := by omega
    have hdrop : (s.drop (base + j)).take (m + 1) =
        s.getD (base + j) EF3.zero :: (s.drop (base + (j + 1))).take m := by
      have h1 := List.drop_eq_getElem_cons hlt
      have h2 : s.getD (base + j) EF3.zero = s[base + j]'hlt := by simp [List.getD, hlt]
      rw [h1, h2, show base + j + 1 = base + (j + 1) by omega, List.take_succ_cons]
    simp only [mv3PolySumFrom, hdrop, evalPolyEF3]
    rw [mv3_fe_ef3_scale_add, mv3_fe_ef3_scale_scale]
    have hcomm : (u * fpPow u j) % P = fpPow u (j + 1) := by simp only [fpPow, Int.mul_comm u]
    rw [hcomm, ih (j + 1) (by omega)]

private theorem mv3MacAccum_group7_eq (s : List EF3) (u : Int) (hlen : s.length = 128)
    (hu : FpCanon u) (h112 : (s.getD 112 EF3.zero).canonical) :
    EF3.add (mv3MacAccum s 112 1 14 u (s.getD 112 EF3.zero))
      (EF3.scale (s.getD 127 EF3.zero) (fpPow u 15)) = evalPolyEF3 (s.drop 112) u := by
  have h15 : EF3.add (mv3MacAccum s 112 1 14 u (s.getD 112 EF3.zero))
      (EF3.scale (s.getD 127 EF3.zero) (fpPow u 15)) =
      mv3MacAccum s 112 1 15 u (s.getD 112 EF3.zero) := by
    have hstep : ∀ (a : EF3) (j k : Nat),
        EF3.add (mv3MacAccum s 112 j k u a) (EF3.scale (s.getD (112 + (j + k)) EF3.zero) (fpPow u (j + k))) =
        mv3MacAccum s 112 j (k + 1) u a := by
      intro a j k; induction k generalizing a j with
      | zero => simp [mv3MacAccum]
      | succ m ih =>
        simp only [mv3MacAccum]
        have heq : j + (m + 1) = (j + 1) + m := by omega
        rw [heq]; exact ih _ (j + 1)
    exact hstep (s.getD 112 EF3.zero) 1 14
  rw [h15, mv3MacAccum_eq_add_polySumFrom s 112 1 15 u _ h112,
      mv3PolySumFrom_eq_scale_evalPoly s 112 1 15 u (by omega), mv3_fe_fpPow_one u hu]
  have htake : (s.drop 113).take 15 = s.drop 113 := List.take_of_length_le (by simp [hlen])
  have hdrop : s.drop 112 = s.getD 112 EF3.zero :: s.drop 113 := by
    have hlt : 112 < s.length := by omega
    have h1 := List.drop_eq_getElem_cons hlt
    have h2 : s.getD 112 EF3.zero = s[112]'hlt := by simp [List.getD, hlt]
    rw [h2]; exact h1
  rw [htake, hdrop, evalPolyEF3]

private theorem mv3MacAccum_group_eq (s : List EF3) (g : Nat) (u : Int) (hlen : s.length = 128)
    (hg : g < 7) (hu : FpCanon u) :
    mv3MacAccum s (16 * g) 1 15 u
      (EF3.add (EF3.scale (evalPolyEF3 (s.drop (16 * (g + 1))) u) (fpPow u 16))
               (s.getD (16 * g) EF3.zero)) =
    evalPolyEF3 (s.drop (16 * g)) u := by
  rw [mv3MacAccum_eq_add_polySumFrom s (16 * g) 1 15 u _ (mv2_ef3_add_canon _ _)]
  rw [mv3PolySumFrom_eq_scale_evalPoly s (16 * g) 1 15 u (by omega), mv3_fe_fpPow_one u hu]
  rw [mv3_fe_ef3_add_assoc, mv3_fe_ef3_add_comm (EF3.scale _ _)]
  have htake16 : (s.drop (16 * g)).take 16 =
      s.getD (16 * g) EF3.zero :: (s.drop (16 * g + 1)).take 15 := by
    have hlt : 16 * g < s.length := by omega
    have h1 := List.drop_eq_getElem_cons hlt
    have h2 : s.getD (16 * g) EF3.zero = s[16 * g]'hlt := by simp [List.getD, hlt]
    rw [h1, h2, List.take_succ_cons]
  have hlen16 : ((s.drop (16 * g)).take 16).length = 16 := by simp [hlen]; omega
  have hsplit : s.drop (16 * g) = (s.drop (16 * g)).take 16 ++ s.drop (16 * (g + 1)) := by
    have h1 := (List.take_append_drop 16 (s.drop (16 * g))).symm
    rw [List.drop_drop, show 16 * g + 16 = 16 * (g + 1) by omega] at h1
    exact h1
  have hrhs : evalPolyEF3 (s.drop (16 * g)) u =
      EF3.add (evalPolyEF3 ((s.drop (16 * g)).take 16) u)
              (EF3.scale (evalPolyEF3 (s.drop (16 * (g + 1))) u) (fpPow u 16)) := by
    calc evalPolyEF3 (s.drop (16 * g)) u
        = evalPolyEF3 ((s.drop (16 * g)).take 16 ++ s.drop (16 * (g + 1))) u := congrArg (fun l => evalPolyEF3 l u) hsplit
      _ = EF3.add (evalPolyEF3 ((s.drop (16 * g)).take 16) u)
                  (EF3.scale (evalPolyEF3 (s.drop (16 * (g + 1))) u) (fpPow u 16)) := by
          rw [mv3_fe_evalPolyEF3_append, hlen16]
  rw [htake16, evalPolyEF3] at hrhs
  exact hrhs.symm

private theorem mv3MacAccum_split15 (s : List EF3) (base : Nat) (u : Int) (acc : EF3) :
    EF3.add (mv3MacAccum s base 1 14 u acc) (EF3.scale (s.getD (base + 15) EF3.zero) (fpPow u 15)) =
    mv3MacAccum s base 1 15 u acc := by
  have hstep : ∀ (a : EF3) (j k : Nat),
      EF3.add (mv3MacAccum s base j k u a) (EF3.scale (s.getD (base + (j + k)) EF3.zero) (fpPow u (j + k))) =
      mv3MacAccum s base j (k + 1) u a := by
    intro a j k; induction k generalizing a j with
    | zero => simp [mv3MacAccum]
    | succ m ih =>
      simp only [mv3MacAccum]
      have heq : j + (m + 1) = (j + 1) + m := by omega
      rw [heq]; exact ih _ (j + 1)
  exact hstep acc 1 14

private def mv3PushPosNat (n : Nat) : Opcode :=
  if n ≤ 16 then .opSmallInt n
  else if n < 128 then .push (.direct 1) (ByteArray.mk #[UInt8.ofNat n])
  else .push (.direct 2) (ByteArray.mk #[UInt8.ofNat (n % 256), UInt8.ofNat (n / 256)])

private theorem rt_mv3PushPosNat {ops ip cs sk alt ctrl fn tx idx cfg c stEnd}
    (n : Nat) (hn1 : 1 ≤ n) (hn2 : n < 256)
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = mv3PushPosNat n)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := encodeScriptNum (Int.ofNat n) :: sk,
                        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := sk, altStack := alt,
                     controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } stEnd := by
  by_cases h16 : n ≤ 16
  · have hEq : mv3PushPosNat n = .opSmallInt n := by simp [mv3PushPosNat, h16]
    rw [hEq] at hop; exact rt_smallInt n hact hip hop hnext
  · by_cases h128 : n < 128
    · have hEq : mv3PushPosNat n = .push (.direct 1) (ByteArray.mk #[UInt8.ofNat n]) := by
        simp [mv3PushPosNat, h16, h128]
      rw [hEq] at hop
      have hto : (UInt8.ofNat n).toNat = n := by
        have : (UInt8.ofNat n).toNat = n % 256 := rfl
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have hmin : isMinimalPush (.direct 1) (ByteArray.mk #[UInt8.ofNat n]) = true := by
        unfold isMinimalPush; dsimp only
        have hne81 : (UInt8.ofNat n != 0x81) = true := by
          simp only [bne_iff_ne, ne_eq]; intro heq
          have := congrArg UInt8.toNat heq; rw [hto] at this
          have h129 : (0x81 : UInt8).toNat = 129 := rfl; omega
        have hgt16 : ¬ ((UInt8.ofNat n ≥ 1) ∧ (UInt8.ofNat n ≤ 16)) := by
          intro ⟨_, hle⟩; have : (UInt8.ofNat n).toNat ≤ (16 : UInt8).toNat := hle
          rw [hto] at this; have h16v : (16 : UInt8).toNat = 16 := rfl; omega
        have hltb : (decide (UInt8.ofNat n ≥ 1) && decide (UInt8.ofNat n ≤ 16)) = false := by
          by_cases ha : UInt8.ofNat n ≥ 1 <;> by_cases hb : UInt8.ofNat n ≤ 16 <;> simp_all
        simp [hne81, hltb]
      have henc : ByteArray.mk #[UInt8.ofNat n] = encodeScriptNum (Int.ofNat n) := by
        have hne0 : UInt8.ofNat n ≠ 0x00 := by
          intro h; have := congrArg UInt8.toNat h; rw [hto] at this
          have h0 : (0x00 : UInt8).toNat = 0 := rfl; omega
        have hand : ((UInt8.ofNat n) &&& 0x80 == 0) = true := by
          have h1 : ((UInt8.ofNat n) &&& 0x80).toNat = (UInt8.ofNat n).toNat &&& (0x80 : UInt8).toNat := rfl
          have h2 : (0x80 : UInt8).toNat = 128 := rfl
          have h3 : n &&& 128 = 0 := by
            have hlt : n < 128 := h128
            have hb : ∀ k < 128, k &&& 128 = 0 := by decide
            exact hb n hlt
          have h4 : ((UInt8.ofNat n) &&& 0x80) = 0 := by
            apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            change ((UInt8.ofNat n) &&& 0x80).toNat = (0 : UInt8).toNat
            rw [h1, hto, h2, h3]; rfl
          simp [h4]
        have hb := encodeScriptNum_of_pos_bytes n [UInt8.ofNat n] (ByteArray.mk #[UInt8.ofNat n])
          (by simp) (by simpa using hne0) (by simp [decodeNatLE, hto]) (by omega)
          (by unfold attachSign; simp [hand]; omega)
        exact hb.symm
      apply rt_push (.direct 1) (ByteArray.mk #[UInt8.ofNat n]) hcfg hact hip hop hmin (by simp)
      rw [henc]; exact hnext
    · have hdiv : n / 256 = 0 := Nat.div_eq_of_lt hn2
      have hmod : n % 256 = n := Nat.mod_eq_of_lt hn2
      have hop' : ops[ip]'hip = .push (.direct 2) (ByteArray.mk #[UInt8.ofNat n, 0x00]) := by
        simpa [mv3PushPosNat, h16, h128, hmod, hdiv] using hop
      have hto : (UInt8.ofNat n).toNat = n := by
        have : (UInt8.ofNat n).toNat = n % 256 := rfl
        rw [this, Nat.mod_eq_of_lt hn2]
      have hmin : isMinimalPush (.direct 2) (ByteArray.mk #[UInt8.ofNat n, 0x00]) = true :=
        (fun (_ : UInt8) => rfl : ∀ b : UInt8, isMinimalPush (.direct 2) (ByteArray.mk #[b, 0x00]) = true) (UInt8.ofNat n)
      have henc : ByteArray.mk #[UInt8.ofNat n, 0x00] = encodeScriptNum (Int.ofNat n) := by
        have hne0 : UInt8.ofNat n ≠ 0x00 := by
          intro h; have := congrArg UInt8.toNat h; rw [hto] at this
          have h0 : (0x00 : UInt8).toNat = 0 := rfl; omega
        have hand : ((UInt8.ofNat n) &&& 0x80 != 0) = true := by
          have h1 : ((UInt8.ofNat n) &&& 0x80).toNat = (UInt8.ofNat n).toNat &&& (0x80 : UInt8).toNat := rfl
          have h2 : (0x80 : UInt8).toNat = 128 := rfl
          have h3 : n &&& 128 = 128 := by
            apply Nat.eq_of_testBit_eq; intro i
            rw [Nat.testBit_and]
            by_cases hi : i = 7
            · subst hi
              have h128b : Nat.testBit 128 7 = true := by decide
              have hnb : Nat.testBit n 7 = true := by
                rw [Nat.testBit_eq_decide_div_mod_eq]; simp [show n / 2 ^ 7 % 2 = 1 by omega]
              rw [h128b, hnb]; rfl
            · have h128b : Nat.testBit 128 i = false := by
                rw [Nat.testBit_eq_decide_div_mod_eq]
                by_cases hlt : i < 7
                · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
                  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                · have hge : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
                  have hdiv0 : 128 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
                  simp [hdiv0]
              rw [h128b, Bool.and_false]
          have h4 : ((UInt8.ofNat n) &&& 0x80) = 0x80 := by
            apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            change ((UInt8.ofNat n) &&& 0x80).toNat = (0x80 : UInt8).toNat
            rw [h1, hto, h2, h3]
          rw [h4]; rfl
        have hb := encodeScriptNum_of_pos_bytes n [UInt8.ofNat n] (ByteArray.mk #[UInt8.ofNat n, 0x00])
          (by simp) (by simpa using hne0) (by simp [decodeNatLE, hto]) (by omega)
          (by unfold attachSign; simp [hand]; omega)
        exact hb.symm
      apply rt_push (.direct 2) (ByteArray.mk #[UInt8.ofNat n, 0x00]) hcfg hact hip hop' hmin (by simp)
      rw [henc]; exact hnext

/-! ## Section 2: Structured Decomposition of `mv3FnOps_62` (765 ops) -/

private def mv3Fn62_preOps : Array Opcode :=
  #[.opDup,
    .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke,
    .opDrop]

private def mv3Fn62_macTerm (cIdx pIdx : Nat) : Array Opcode :=
  #[mv3PushPosNat cIdx, .opPick, mv3PushPosNat pIdx, .opPick, .opMul, .opAdd]

private def mv3Fn62_macRange (baseC j : Nat) : Nat → Array Opcode
  | 0 => #[]
  | k + 1 => mv3Fn62_macTerm (baseC + j) (18 - j) ++ mv3Fn62_macRange baseC (j + 1) k

private def mv3Fn62_group7Ops : Array Opcode :=
  #[mv3PushPosNat 128, .opPick] ++ mv3Fn62_macRange 129 1 14 ++
  #[mv3PushPosNat 144, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke]

private def mv3Fn62_groupOps (g : Nat) : Array Opcode :=
  #[mv3PushPosNat (17 + 16 * g), .opPick, .opAdd] ++ mv3Fn62_macRange (17 + 16 * g) 1 14 ++
  #[mv3PushPosNat (32 + 16 * g), .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke]

private def mv3Fn62_group0Ops : Array Opcode :=
  #[mv3PushPosNat 17, .opPick, .opAdd] ++ mv3Fn62_macRange 17 1 15 ++
  #[.opSmallInt 7, .opInvoke]

private def mv3Fn62_sufOps : Array Opcode :=
  #[.opToAltStack, .opToAltStack, .opToAltStack,
    .opDup, .opDup, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke,
    .opDup, .opDup, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke,
    .opToAltStack,
    .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop,
    .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack]

private def mv3CheckListPrefix : List Opcode → List Opcode → Bool
  | _, [] => true
  | [], _ :: _ => false
  | a :: as, b :: bs => opcodeEq a b && mv3CheckListPrefix as bs

private theorem mv3CheckListPrefix_len : ∀ (xs ys : List Opcode),
    mv3CheckListPrefix xs ys = true → ys.length ≤ xs.length := by
  intro xs ys
  induction ys generalizing xs with
  | nil => intro _; exact Nat.zero_le _
  | cons b bs ih =>
    cases xs with
    | nil => intro h; cases h
    | cons a as =>
      intro h; simp only [mv3CheckListPrefix, Bool.and_eq_true] at h
      have := ih as h.2; simp; omega

private theorem mv3CheckListPrefix_get : ∀ (xs ys : List Opcode),
    mv3CheckListPrefix xs ys = true →
    ∀ i (hi : i < ys.length) (hxi : i < xs.length), xs[i]'hxi = ys[i]'hi := by
  intro xs ys
  induction ys generalizing xs with
  | nil => intro _ _ hi; cases hi
  | cons b bs ih =>
    cases xs with
    | nil => intro h; cases h
    | cons a as =>
      intro h i hi hxi
      simp only [mv3CheckListPrefix, Bool.and_eq_true] at h
      cases i with
      | zero => exact opcodeEq_eq h.1
      | succ j => exact ih as h.2 j (by simpa using hi) (by simpa using hxi)

private def mv3Fn62_macRangeList (baseC j : Nat) : Nat → List Opcode
  | 0 => []
  | k + 1 => [mv3PushPosNat (baseC + j), .opPick, mv3PushPosNat (18 - j), .opPick, .opMul, .opAdd] ++
             mv3Fn62_macRangeList baseC (j + 1) k

private theorem mv3Fn62_macRange_toList (baseC j k : Nat) :
    (mv3Fn62_macRange baseC j k).toList = mv3Fn62_macRangeList baseC j k := by
  induction k generalizing j with
  | zero => rfl
  | succ m ih =>
    simp only [mv3Fn62_macRange, mv3Fn62_macTerm, mv3Fn62_macRangeList, Array.toList_append, ih]

private def mv3Fn62_group7List : List Opcode :=
  [mv3PushPosNat 128, .opPick] ++ mv3Fn62_macRangeList 129 1 14 ++
  [mv3PushPosNat 144, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke]

private def mv3Fn62_groupList (g : Nat) : List Opcode :=
  [mv3PushPosNat (17 + 16 * g), .opPick, .opAdd] ++ mv3Fn62_macRangeList (17 + 16 * g) 1 14 ++
  [mv3PushPosNat (32 + 16 * g), .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke]

private def mv3Fn62_group0List : List Opcode :=
  [mv3PushPosNat 17, .opPick, .opAdd] ++ mv3Fn62_macRangeList 17 1 15 ++
  [.opSmallInt 7, .opInvoke]

private theorem mv3Fn62_group7_toList : mv3Fn62_group7Ops.toList = mv3Fn62_group7List := by
  simp only [mv3Fn62_group7Ops, mv3Fn62_group7List, Array.toList_append, mv3Fn62_macRange_toList]

private theorem mv3Fn62_group_toList (g : Nat) : (mv3Fn62_groupOps g).toList = mv3Fn62_groupList g := by
  simp only [mv3Fn62_groupOps, mv3Fn62_groupList, Array.toList_append, mv3Fn62_macRange_toList]

private theorem mv3Fn62_group0_toList : mv3Fn62_group0Ops.toList = mv3Fn62_group0List := by
  simp only [mv3Fn62_group0Ops, mv3Fn62_group0List, Array.toList_append, mv3Fn62_macRange_toList]

private def mv3FnOps_62_flat : List Opcode :=
  mv3Fn_62__c0.toList ++ mv3Fn_62__c1.toList ++ mv3Fn_62__c2.toList ++ mv3Fn_62__c3.toList ++
  mv3Fn_62__c4.toList ++ mv3Fn_62__c5.toList ++ mv3Fn_62__c6.toList ++ mv3Fn_62__c7.toList ++
  mv3Fn_62__c8.toList ++ mv3Fn_62__c9.toList ++ mv3Fn_62__c10.toList ++ mv3Fn_62__c11.toList ++
  mv3Fn_62__c12.toList ++ mv3Fn_62__c13.toList ++ mv3Fn_62__c14.toList ++ mv3Fn_62__c15.toList ++
  mv3Fn_62__c16.toList ++ mv3Fn_62__c17.toList ++ mv3Fn_62__c18.toList ++ mv3Fn_62__c19.toList

private theorem mv3FnOps_62_toList_eq : mv3FnOps_62.toList = mv3FnOps_62_flat := by
  simp only [mv3FnOps_62, mv3FnOps_62_flat,
             mv3Fn_62__t3_0, mv3Fn_62__t2_0, mv3Fn_62__t2_1,
             mv3Fn_62__t1_0, mv3Fn_62__t1_1, mv3Fn_62__t1_2, mv3Fn_62__t1_3, mv3Fn_62__t1_4,
             mv3Fn_62__t0_0, mv3Fn_62__t0_1, mv3Fn_62__t0_2, mv3Fn_62__t0_3, mv3Fn_62__t0_4,
             mv3Fn_62__t0_5, mv3Fn_62__t0_6, mv3Fn_62__t0_7, mv3Fn_62__t0_8, mv3Fn_62__t0_9,
             Array.toList_append, List.append_assoc]

private theorem mv3Fn62_macRange_size (baseC j k : Nat) : (mv3Fn62_macRange baseC j k).size = 6 * k := by
  induction k generalizing j with
  | zero => rfl
  | succ m ih => simp only [mv3Fn62_macRange, Array.size_append, ih]; change 6 + 6 * m = 6 * (m + 1); omega

private structure Mv3SliceAt (ops sub : Array Opcode) (off : Nat) : Prop where
  le : off + sub.size ≤ ops.size
  get : ∀ (i : Nat) (hi : i < sub.size), ops[off + i]'(by omega) = sub[i]'hi

private theorem mv3Slice_of_list {ops sub : Array Opcode} {off : Nat} {L S : List Opcode}
    (hL : ops.toList = L) (hS : sub.toList = S) (hle : off + sub.size ≤ ops.size)
    (hchk : mv3CheckListPrefix (L.drop off) S = true) : Mv3SliceAt ops sub off := by
  subst hL; subst hS
  refine ⟨hle, fun i hi => ?_⟩
  have hxi : i < (ops.toList.drop off).length := by
    rw [List.length_drop, Array.length_toList]; omega
  have hg := mv3CheckListPrefix_get (ops.toList.drop off) sub.toList hchk i (by rw [Array.length_toList]; exact hi) hxi
  simp only [List.getElem_drop, Array.getElem_toList] at hg
  exact hg

private theorem mv3Slice_self (ops : Array Opcode) : Mv3SliceAt ops ops 0 :=
  ⟨by omega, fun i hi => by simp⟩

private theorem mv3Slice_left {ops a b : Array Opcode} {off : Nat} (h : Mv3SliceAt ops (a ++ b) off) :
    Mv3SliceAt ops a off :=
  ⟨by have := h.le; simp [Array.size_append] at this; omega,
   fun i hi => by
     have hg := h.get i (by simp [Array.size_append]; omega)
     rw [Array.getElem_append_left hi] at hg; exact hg⟩

private theorem mv3Slice_right {ops a b : Array Opcode} {off : Nat} (h : Mv3SliceAt ops (a ++ b) off) :
    Mv3SliceAt ops b (off + a.size) :=
  ⟨by have := h.le; simp [Array.size_append] at this; omega,
   fun i hi => by
     have hg := h.get (a.size + i) (by simp [Array.size_append]; omega)
     simpa [Array.getElem_append_right (by omega : a.size ≤ a.size + i), Nat.add_assoc] using hg⟩

/-! ## Section 3: Stack Power Layout & Parameterized Chunk Execution -/

private def mv3UPowStack (u : Int) : Nat → List ByteArray
  | 0 => []
  | k + 1 => encodeScriptNum (fpPow u (k + 1)) :: mv3UPowStack u k

private theorem mv3UPowStack_len (u : Int) (k : Nat) : (mv3UPowStack u k).length = k := by
  induction k with | zero => rfl | succ m ih => simp [mv3UPowStack, ih]

private theorem mv3UPowStack_get (u : Int) (k i : Nat) (hi : i < k) :
    (mv3UPowStack u k)[i]? = some (encodeScriptNum (fpPow u (k - i))) := by
  induction k generalizing i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => simp [mv3UPowStack]
    | succ i' =>
      simp only [mv3UPowStack, List.getElem?_cons_succ]
      have h := ih i' (by omega)
      simpa [show m + 1 - (i' + 1) = m - i' by omega] using h

private theorem mv3_run_fn62_pre (ops : Array Opcode) (hslice : Mv3SliceAt ops mv3Fn62_preOps 0)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasMiniVmV3Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (u : Int) (hu : FpCanon u) (tail alt : List ByteArray) :
    RunsTo 132
      { ops, ip := 0, codeSep := cs, stack := encodeScriptNum u :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := 12, codeSep := cs, stack := mv3UPowStack u 16 ++ tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hlk31 := mv3FnLookup_of_hasTable htbl mv3FnLookup_31
  have hle := hslice.le
  have hsz : mv3Fn62_preOps.size = 12 := rfl
  rw [hsz] at hle
  have hu1 : u = fpPow u 1 := (mv3_fe_fpPow_one u hu).symm
  have hstep3 : ∀ (k : Nat) (hk : k < 5),
      RunsTo 26
        { ops, ip := 1 + 2 * k, codeSep := cs,
          stack := encodeScriptNum u :: (mv3UPowStack u (1 + 3 * k) ++ tail),
          altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
        { ops, ip := 1 + 2 * (k + 1), codeSep := cs,
          stack := encodeScriptNum u :: (mv3UPowStack u (1 + 3 * (k + 1)) ++ tail),
          altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    intro k hk
    have hp1 : ops[1 + 2 * k]'(by omega) = .push (.direct 1) (ByteArray.mk #[0x21]) := by
      have hg := hslice.get (1 + 2 * k) (by rw [hsz]; omega)
      simp only [Nat.zero_add] at hg; rw [hg]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
    have hp2 : ops[1 + 2 * k + 1]'(by omega) = .opInvoke := by
      have hg := hslice.get (1 + 2 * k + 1) (by rw [hsz]; omega)
      simp only [Nat.zero_add] at hg; rw [hg]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
    have hipEq : 1 + 2 * k + 1 + 1 = 1 + 2 * (k + 1) := by omega
    have hstkIn : mv3UPowStack u (1 + 3 * k) ++ tail =
        encodeScriptNum (fpPow u (1 + 3 * k)) :: (mv3UPowStack u (3 * k) ++ tail) := by
      rw [show 1 + 3 * k = 3 * k + 1 by omega]; rfl
    have hstkOut : mv3UPowStack u (1 + 3 * (k + 1)) ++ tail =
        encodeScriptNum (fpPow u (1 + 3 * k + 3)) ::
        encodeScriptNum (fpPow u (1 + 3 * k + 2)) ::
        encodeScriptNum (fpPow u (1 + 3 * k + 1)) ::
        encodeScriptNum (fpPow u (1 + 3 * k)) :: (mv3UPowStack u (3 * k) ++ tail) := by
      have hcons : ∀ m, mv3UPowStack u (m + 1) ++ tail =
          encodeScriptNum (fpPow u (m + 1)) :: (mv3UPowStack u m ++ tail) := fun _ => rfl
      rw [show 1 + 3 * (k + 1) = (1 + 3 * k + 2) + 1 by omega, hcons,
          show 1 + 3 * k + 2 = (1 + 3 * k + 1) + 1 by omega, hcons,
          show 1 + 3 * k + 1 = (1 + 3 * k) + 1 by omega, hcons,
          show 1 + 3 * k = 3 * k + 1 by omega, hcons]
    rw [hstkIn, hstkOut]
    apply rt_cast_cost (c1 := 1 + (1 + 24 + 0)) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x21]) hcfg hact (by omega) hp1 (by decide) (by decide)
    apply rt_invoke cert_mv3_fn31_MUL_MOD_P_3X hact (by omega) hp2 hlk31 decode_mv3FnBody_31
      ⟨hcfg, htbl, rfl, rfl, rfl, fpPow u (1 + 3 * k), u, mv3UPowStack u (3 * k) ++ tail,
       mv3_fe_fpPow_canon u _, hu, rfl, rfl⟩
    rw [hipEq]; exact runsTo_refl _
  have hDup : RunsTo 1
      { ops, ip := 0, codeSep := cs, stack := encodeScriptNum u :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := 1, codeSep := cs, stack := encodeScriptNum u :: (mv3UPowStack u 1 ++ tail),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 0) (by decide)
    apply rt_dup hact (by omega) (by have hg := hslice.get 0 (by rw [hsz]; omega); simp only [Nat.zero_add] at hg; rw [hg]; rfl)
    have hstk1 : encodeScriptNum u :: encodeScriptNum u :: tail =
        encodeScriptNum u :: (mv3UPowStack u 1 ++ tail) := by
      simp only [mv3UPowStack, List.cons_append, List.nil_append, mv3_fe_fpPow_one u hu]
    rw [hstk1]; exact runsTo_refl _
  have hDrop : RunsTo 1
      { ops, ip := 11, codeSep := cs, stack := encodeScriptNum u :: (mv3UPowStack u 16 ++ tail),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := 12, codeSep := cs, stack := mv3UPowStack u 16 ++ tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 0) (by decide)
    apply rt_drop hact (by omega) (by have hg := hslice.get 11 (by rw [hsz]; omega); simp only [Nat.zero_add] at hg; rw [hg]; rfl)
    exact runsTo_refl _
  have h01 := runsTo_trans hDup (hstep3 0 (by decide))
  have h02 := runsTo_trans h01 (hstep3 1 (by decide))
  have h03 := runsTo_trans h02 (hstep3 2 (by decide))
  have h04 := runsTo_trans h03 (hstep3 3 (by decide))
  have h05 := runsTo_trans h04 (hstep3 4 (by decide))
  exact rt_cast_cost (by decide) (runsTo_trans h05 hDrop)

/-- 17B-slot packed representation carrying both limb bound `< M` and exact `EF3` value. -/
private def Mv3PackedRep (M : Nat) (e : EF3) (v : Int) : Prop :=
  PackedBound M v ∧ unpack17 v = e

private theorem mv3PackedRep_mono {M1 M2 : Nat} {e : EF3} {v : Int}
    (hle : M1 ≤ M2) (h : Mv3PackedRep M1 e v) : Mv3PackedRep M2 e v :=
  ⟨packedBound_mono hle h.1, h.2⟩

private theorem mv3PackedRep_pack17 (e : EF3) (he : e.canonical) : Mv3PackedRep PNat e (pack17 e) :=
  ⟨pack17_packedBound e he, unpack17_pack17 e he⟩

private theorem mv3PackedRep_scale (e : EF3) (s : Int) (he : e.canonical) (hs : FpCanon s) :
    Mv3PackedRep (PNat * PNat) (EF3.scale e s) (pack17 e * s) := by
  have hb := mv3_packedBound_scale (pack17_packedBound e he) hs
  refine ⟨hb, ?_⟩
  rcases pack17_packedBound e he with ⟨x0, x1, x2, hx0, hx1, hx2, hpk⟩
  rcases Int.eq_ofNat_of_zero_le hs.1 with ⟨sn, rfl⟩
  have hPlt : PNat < 256 ^ 17 := by decide
  have hP2lt : PNat * PNat < 256 ^ 17 := by decide
  have hsnLt : sn < PNat := by
    have h := fpCanon_toNat_lt hs; simpa using h
  have hmu : pack17 e * Int.ofNat sn = Int.ofNat ((x0 * sn) + 256 ^ 17 * ((x1 * sn) + 256 ^ 17 * (x2 * sn))) := by
    rw [hpk]
    change Int.ofNat (_ * _) = _; apply congrArg Int.ofNat
    simp only [Nat.add_mul, Nat.mul_assoc]
  have huE : (⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ : EF3) = e := by
    have h := unpack17_of_packed (Nat.lt_trans hx0 hPlt) (Nat.lt_trans hx1 hPlt) (Nat.lt_trans hx2 hPlt)
    rw [← hpk] at h; exact h.symm.trans (unpack17_pack17 e he)
  have hmLt : ∀ x : Nat, x < PNat → x * sn < PNat * PNat := fun x hx => by
    calc x * sn ≤ x * PNat := Nat.mul_le_mul_left x (Nat.le_of_lt hsnLt)
      _ < PNat * PNat := Nat.mul_lt_mul_of_pos_right hx (by decide)
  change unpack17 (pack17 e * Int.ofNat sn) = e.scale (Int.ofNat sn)
  rw [hmu, unpack17_of_packed (Nat.lt_trans (hmLt x0 hx0) hP2lt) (Nat.lt_trans (hmLt x1 hx1) hP2lt) (Nat.lt_trans (hmLt x2 hx2) hP2lt)]
  rw [← huE]; unfold EF3.scale fMul; simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> (
    change (Int.ofNat _ * Int.ofNat _) % P = _
    rw [mv3_fe_mul_emod_l])

private theorem mv3PackedRep_add {M1 M2 : Nat} {e1 e2 : EF3} {v1 v2 : Int}
    (hlim : M1 + M2 < 256 ^ 17)
    (h1 : Mv3PackedRep M1 e1 v1) (h2 : Mv3PackedRep M2 e2 v2) :
    Mv3PackedRep (M1 + M2) (EF3.add e1 e2) (v1 + v2) :=
  ⟨mv2_packedBound_add h1.1 h2.1, by rw [mv3_unpack17_add hlim h1.1 h2.1, h1.2, h2.2]⟩

private theorem mv3_run_fn62_macRange (ops : Array Opcode) (off base j k : Nat)
    (hbase : base + j + k ≤ 128) (hj1 : 1 ≤ j) (hj16 : j + k ≤ 16)
    (hslice : Mv3SliceAt ops (mv3Fn62_macRange (17 + base) j k) off)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (s : List EF3) (hsLen : s.length = 128) (hsCanon : ∀ c ∈ s, c.canonical)
    (u : Int) (m0 : Nat) (accE : EF3) (accV : Int)
    (haccRep : Mv3PackedRep (m0 * (PNat * PNat)) accE accV) (hmBound : m0 + k ≤ 17)
    (rest alt : List ByteArray) :
    ∃ accV' : Int,
      Mv3PackedRep ((m0 + k) * (PNat * PNat)) (mv3MacAccum s base j k u accE) accV' ∧
      RunsTo (6 * k)
        { ops, ip := off, codeSep := cs,
          stack := encodeScriptNum accV :: (mv3UPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest),
          altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
        { ops, ip := off + 6 * k, codeSep := cs,
          stack := encodeScriptNum accV' :: (mv3UPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest),
          altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  let tail := mv3UPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest
  have h17lim : 17 * (PNat * PNat) < 128 * 256 ^ 16 := by decide
  have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hPlt : PNat < 128 * 256 ^ 16 := by decide
  have hP2lt : PNat * PNat < 128 * 256 ^ 16 := by decide
  induction k generalizing off j m0 accE accV with
  | zero =>
    exact ⟨accV, by simpa [mv3MacAccum] using haccRep, by simpa using runsTo_refl _⟩
  | succ k' ih =>
    have hsTerm := mv3Slice_left hslice
    have hsRem : Mv3SliceAt ops (mv3Fn62_macRange (17 + base) (j + 1) k') (off + 6) := by
      have h := mv3Slice_right hslice
      have hsz6 : (mv3Fn62_macTerm (17 + base + j) (18 - j)).size = 6 := rfl
      simpa [hsz6] using h
    let c := s.getD (base + j) EF3.zero
    have hcLt : base + j < 128 := by omega
    have hcEq : c = s[base + j]'(by omega) := by simp [c, List.getD, hsLen, hcLt]
    have hcCanon : c.canonical := by rw [hcEq]; exact hsCanon _ (List.getElem_mem _)
    let uj := fpPow u j
    have hujCanon : FpCanon uj := mv3_fe_fpPow_canon u j
    have hmulRep := mv3PackedRep_scale c uj hcCanon hujCanon
    have hm1Lt : (m0 + 1) * (PNat * PNat) < 128 * 256 ^ 16 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (PNat * PNat) (by omega : m0 + 1 ≤ 17)) h17lim
    have hm0Lt : m0 * (PNat * PNat) < 128 * 256 ^ 16 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (PNat * PNat) (by omega : m0 ≤ 17)) h17lim
    have hsumMul : m0 * (PNat * PNat) + PNat * PNat = (m0 + 1) * (PNat * PNat) := by
      rw [Nat.add_mul, Nat.one_mul]
    have haddRep : Mv3PackedRep ((m0 + 1) * (PNat * PNat)) (EF3.add accE (EF3.scale c uj)) (accV + pack17 c * uj) := by
      have h := mv3PackedRep_add (by rw [hsumMul]; omega) haccRep hmulRep
      rwa [hsumMul] at h
    have hpickC : (encodeScriptNum accV :: tail)[17 + base + j]? = some (encodeScriptNum (pack17 c)) := by
      have hi : 17 + base + j = (16 + (base + j)) + 1 := by omega
      rw [hi, List.getElem?_cons_succ]
      simp only [tail, List.append_assoc]
      rw [List.getElem?_append_right (by rw [mv3UPowStack_len]; omega)]
      rw [mv3UPowStack_len, Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left (by simp [hsLen, hcLt])]
      simp [List.getElem?_map, hsLen, hcLt, hcEq]
    have hpickP : (encodeScriptNum (pack17 c) :: encodeScriptNum accV :: tail)[18 - j]? = some (encodeScriptNum uj) := by
      have hi : 18 - j = (16 - j) + 2 := by omega
      rw [hi, List.getElem?_cons_succ, List.getElem?_cons_succ]
      simp only [tail, List.append_assoc]
      rw [List.getElem?_append_left (by rw [mv3UPowStack_len]; omega)]
      have hg := mv3UPowStack_get u 16 (16 - j) (by omega)
      simpa [uj, show 16 - (16 - j) = j by omega] using hg
    have hle6 := hsTerm.le
    have hsz6 : (mv3Fn62_macTerm (17 + base + j) (18 - j)).size = 6 := rfl
    rw [hsz6] at hle6
    have hStep : RunsTo 6
        { ops, ip := off, codeSep := cs, stack := encodeScriptNum accV :: tail,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
        { ops, ip := off + 6, codeSep := cs, stack := encodeScriptNum (accV + pack17 c * uj) :: tail,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
      apply rt_mv3PushPosNat (17 + base + j) (by omega) (by omega) hcfg hact (by omega) (hsTerm.get 0 (by rw [hsz6]; omega))
      apply rt_pick hcfg hact (by omega) (hsTerm.get 1 (by rw [hsz6]; omega)) (fitsNum_small (17 + base + j) (by omega)) hpickC
      apply rt_mv3PushPosNat (18 - j) (by omega) (by omega) hcfg hact (by omega) (hsTerm.get 2 (by rw [hsz6]; omega))
      apply rt_pick hcfg hact (by omega) (hsTerm.get 3 (by rw [hsz6]; omega)) (fitsNum_small (18 - j) (by omega)) hpickP
      apply rt_mul hcfg hact (by omega) (hsTerm.get 4 (by rw [hsz6]; omega))
        (mv3_fitsNum_packedBound hPlt (pack17_packedBound c hcCanon)) (fitsNum_canon hujCanon)
        (mv3_fitsNum_packedBound hP2lt hmulRep.1)
      apply rt_add hcfg hact (by omega) (hsTerm.get 5 (by rw [hsz6]; omega))
        (mv3_fitsNum_packedBound hm0Lt haccRep.1) (mv3_fitsNum_packedBound hP2lt hmulRep.1)
        (mv3_fitsNum_packedBound hm1Lt haddRep.1)
      exact runsTo_refl _
    obtain ⟨accV', hrep', hrec⟩ := ih (off + 6) (j + 1) (by omega) (by omega) (by omega) hsRem
      (m0 + 1) (EF3.add accE (EF3.scale c uj)) (accV + pack17 c * uj) haddRep (by omega)
    have hidx : m0 + 1 + k' = m0 + (k' + 1) := by omega
    have hip : off + 6 + 6 * k' = off + 6 * (k' + 1) := by omega
    rw [hidx] at hrep'; rw [hip] at hrec
    exact ⟨accV', hrep', rt_cast_cost (by omega) (runsTo_trans hStep hrec)⟩

private theorem mv3_run_fn62_group7 (ops : Array Opcode) (off : Nat)
    (hslice : Mv3SliceAt ops mv3Fn62_group7Ops off)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasMiniVmV3Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (s : List EF3) (hsLen : s.length = 128) (hsCanon : ∀ c ∈ s, c.canonical)
    (u : Int) (hu : FpCanon u) (rest alt : List ByteArray) :
    RunsTo 121
      { ops, ip := off, codeSep := cs,
        stack := mv3UPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := off + 89, codeSep := cs,
        stack := encodeScriptNum (pack17 (evalPolyEF3 (s.drop 112) u) * fpPow u 16) ::
                 (mv3UPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hlk26 := mv3FnLookup_of_hasTable htbl mv3FnLookup_26
  have hs01 := mv3Slice_left hslice
  have hsHead := mv3Slice_left hs01
  have hsMac : Mv3SliceAt ops (mv3Fn62_macRange 129 1 14) (off + 2) := by
    simpa [show (#[mv3PushPosNat 128, .opPick] : Array Opcode).size = 2 from rfl] using mv3Slice_right hs01
  have hsTail : Mv3SliceAt ops #[mv3PushPosNat 144, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke] (off + 86) := by
    have hsz86 : (#[mv3PushPosNat 128, .opPick] ++ mv3Fn62_macRange 129 1 14).size = 86 := by
      rw [Array.size_append, mv3Fn62_macRange_size]; rfl
    simpa [hsz86] using mv3Slice_right hslice
  let tail := mv3UPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest
  let c0 := s.getD 112 EF3.zero
  have hc0Eq : c0 = s[112]'(by omega) := by simp [c0, List.getD, hsLen]
  have hc0Canon : c0.canonical := by rw [hc0Eq]; exact hsCanon _ (List.getElem_mem _)
  have hpick0 : tail[128]? = some (encodeScriptNum (pack17 c0)) := by
    simp only [tail, List.append_assoc]
    rw [List.getElem?_append_right (by rw [mv3UPowStack_len]; omega)]
    rw [mv3UPowStack_len, show 128 - 16 = 112 by decide]
    rw [List.getElem?_append_left (by simp [hsLen])]
    simp [List.getElem?_map, hsLen, hc0Eq]
  have hHead : RunsTo 2
      { ops, ip := off, codeSep := cs, stack := tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := off + 2, codeSep := cs, stack := encodeScriptNum (pack17 c0) :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    have hle := hsHead.le; have hsz2 : (#[mv3PushPosNat 128, .opPick] : Array Opcode).size = 2 := rfl; rw [hsz2] at hle
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_mv3PushPosNat 128 (by decide) (by decide) hcfg hact (by omega) (hsHead.get 0 (by rw [hsz2]; omega))
    apply rt_pick hcfg hact (by omega) (hsHead.get 1 (by rw [hsz2]; omega)) (fitsNum_small 128 (by decide)) hpick0
    exact runsTo_refl _
  have hc0Rep : Mv3PackedRep (1 * (PNat * PNat)) c0 (pack17 c0) :=
    mv3PackedRep_mono (by decide) (mv3PackedRep_pack17 c0 hc0Canon)
  obtain ⟨accV, haccRep, hMac⟩ :=
    mv3_run_fn62_macRange ops (off + 2) 112 1 14 (by decide) (by decide) (by decide)
      (by simpa [show 17 + 112 = 129 by decide] using hsMac)
      tx idx cfg hcfg fn cs ctrl hact s hsLen hsCanon u 1 c0 (pack17 c0) hc0Rep (by decide) rest alt
  let c15 := s.getD 127 EF3.zero
  have hc15Eq : c15 = s[127]'(by omega) := by simp [c15, List.getD, hsLen]
  have hc15Canon : c15.canonical := by rw [hc15Eq]; exact hsCanon _ (List.getElem_mem _)
  have hpick15 : (encodeScriptNum accV :: tail)[144]? = some (encodeScriptNum (pack17 c15)) := by
    rw [show (144 : Nat) = 143 + 1 by decide, List.getElem?_cons_succ]
    simp only [tail, List.append_assoc]
    rw [List.getElem?_append_right (by rw [mv3UPowStack_len]; omega)]
    rw [mv3UPowStack_len, show 143 - 16 = 127 by decide]
    rw [List.getElem?_append_left (by simp [hsLen])]
    simp [List.getElem?_map, hsLen, hc15Eq]
  have hu15Rep := mv3PackedRep_scale c15 (fpPow u 15) hc15Canon (mv3_fe_fpPow_canon u 15)
  have h16lim : (1 + 14) * (PNat * PNat) + PNat * PNat < 128 * 256 ^ 16 := by decide
  have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hunpFinal : unpack17 (accV + pack17 c15 * fpPow u 15) = evalPolyEF3 (s.drop 112) u := by
    have h := mv3PackedRep_add (by omega) haccRep hu15Rep
    exact h.2.trans (mv3MacAccum_group7_eq s u hsLen hu hc0Canon)
  have htailHead : tail = encodeScriptNum (fpPow u 16) :: encodeScriptNum (fpPow u 15) ::
      (mv3UPowStack u 14 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest) := rfl
  have hTail : RunsTo 35
      { ops, ip := off + 86, codeSep := cs, stack := encodeScriptNum accV :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := off + 89, codeSep := cs,
        stack := encodeScriptNum (pack17 (evalPolyEF3 (s.drop 112) u) * fpPow u 16) :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    have hle := hsTail.le
    have hsz3 : (#[mv3PushPosNat 144, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke] : Array Opcode).size = 3 := rfl
    rw [hsz3] at hle
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 32 + 0))) (by decide)
    apply rt_mv3PushPosNat 144 (by decide) (by decide) hcfg hact (by omega) (hsTail.get 0 (by rw [hsz3]; omega))
    apply rt_push (.direct 1) (ByteArray.mk #[0x17]) hcfg hact (by omega) (hsTail.get 1 (by rw [hsz3]; omega)) (by decide) (by decide)
    rw [htailHead]
    apply rt_invoke cert_mv3_fn26_HORNER_STEP hact (by omega) (hsTail.get 2 (by rw [hsz3]; omega)) hlk26 decode_mv3FnBody_26
      ⟨hcfg, htbl, rfl, rfl, rfl, 144, (1 + 14) * (PNat * PNat), accV, pack17 c15, fpPow u 16, fpPow u 15,
       mv3UPowStack u 14 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest,
       fitsNum_small 144 (by decide), haccRep.1, pack17_packedBound c15 hc15Canon,
       mv3_fe_fpPow_canon u 16, mv3_fe_fpPow_canon u 15, h16lim, hpick15, rfl, by rw [hunpFinal]⟩
    exact runsTo_refl _
  rw [show off + 2 + 6 * 14 = off + 86 by omega] at hMac
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hHead hMac) hTail)

private theorem mv3_run_fn62_group (ops : Array Opcode) (off g : Nat) (hg1 : 1 ≤ g) (hg2 : g < 7)
    (hslice : Mv3SliceAt ops (mv3Fn62_groupOps g) off)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasMiniVmV3Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (s : List EF3) (hsLen : s.length = 128) (hsCanon : ∀ c ∈ s, c.canonical)
    (u : Int) (hu : FpCanon u) (rest alt : List ByteArray) :
    RunsTo 122
      { ops, ip := off, codeSep := cs,
        stack := encodeScriptNum (pack17 (evalPolyEF3 (s.drop (16 * (g + 1))) u) * fpPow u 16) ::
                 (mv3UPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := off + 90, codeSep := cs,
        stack := encodeScriptNum (pack17 (evalPolyEF3 (s.drop (16 * g)) u) * fpPow u 16) ::
                 (mv3UPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hlk26 := mv3FnLookup_of_hasTable htbl mv3FnLookup_26
  have hs01 := mv3Slice_left hslice
  have hsHead := mv3Slice_left hs01
  have hsMac : Mv3SliceAt ops (mv3Fn62_macRange (17 + 16 * g) 1 14) (off + 3) := by
    simpa [show (#[mv3PushPosNat (17 + 16 * g), .opPick, .opAdd] : Array Opcode).size = 3 from rfl] using mv3Slice_right hs01
  have hsTail : Mv3SliceAt ops #[mv3PushPosNat (32 + 16 * g), .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke] (off + 87) := by
    have hsz87 : (#[mv3PushPosNat (17 + 16 * g), .opPick, .opAdd] ++ mv3Fn62_macRange (17 + 16 * g) 1 14).size = 87 := by
      rw [Array.size_append, mv3Fn62_macRange_size]; rfl
    simpa [hsz87] using mv3Slice_right hslice
  let tail := mv3UPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest
  let prevE := evalPolyEF3 (s.drop (16 * (g + 1))) u
  let u16 := fpPow u 16
  let c0 := s.getD (16 * g) EF3.zero
  have hprevC : prevE.canonical := mv3_fe_evalPolyEF3_canon _ _
  have hu16C : FpCanon u16 := mv3_fe_fpPow_canon u 16
  have hc0Lt : 16 * g < 128 := by omega
  have hc0Eq : c0 = s[16 * g]'(by omega) := by simp [c0, List.getD, hsLen, hc0Lt]
  have hc0C : c0.canonical := by rw [hc0Eq]; exact hsCanon _ (List.getElem_mem _)
  have hmulRep := mv3PackedRep_scale prevE u16 hprevC hu16C
  have hc0Rep : Mv3PackedRep (PNat * PNat) c0 (pack17 c0) :=
    mv3PackedRep_mono (by decide) (mv3PackedRep_pack17 c0 hc0C)
  have h2lim : 2 * (PNat * PNat) < 128 * 256 ^ 16 := by decide
  have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have haddRep : Mv3PackedRep (2 * (PNat * PNat)) (EF3.add (EF3.scale prevE u16) c0) (pack17 prevE * u16 + pack17 c0) := by
    have h := mv3PackedRep_add (by omega) hmulRep hc0Rep
    rwa [show PNat * PNat + PNat * PNat = 2 * (PNat * PNat) by omega] at h
  have hpick0 : (encodeScriptNum (pack17 prevE * u16) :: tail)[17 + 16 * g]? = some (encodeScriptNum (pack17 c0)) := by
    rw [show 17 + 16 * g = (16 + 16 * g) + 1 by omega, List.getElem?_cons_succ]
    simp only [tail, List.append_assoc]
    rw [List.getElem?_append_right (by rw [mv3UPowStack_len]; omega)]
    rw [mv3UPowStack_len, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simp [hsLen, hc0Lt])]
    simp [List.getElem?_map, hsLen, hc0Lt, hc0Eq]
  have hP2lt : PNat * PNat < 128 * 256 ^ 16 := by decide
  have hPlt : PNat < 128 * 256 ^ 16 := by decide
  have hHead : RunsTo 3
      { ops, ip := off, codeSep := cs, stack := encodeScriptNum (pack17 prevE * u16) :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := off + 3, codeSep := cs, stack := encodeScriptNum (pack17 prevE * u16 + pack17 c0) :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    have hle := hsHead.le
    have hsz3 : (#[mv3PushPosNat (17 + 16 * g), .opPick, .opAdd] : Array Opcode).size = 3 := rfl
    rw [hsz3] at hle
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_mv3PushPosNat (17 + 16 * g) (by omega) (by omega) hcfg hact (by omega) (hsHead.get 0 (by rw [hsz3]; omega))
    apply rt_pick hcfg hact (by omega) (hsHead.get 1 (by rw [hsz3]; omega)) (fitsNum_small (17 + 16 * g) (by omega)) hpick0
    apply rt_add hcfg hact (by omega) (hsHead.get 2 (by rw [hsz3]; omega))
      (mv3_fitsNum_packedBound hP2lt hmulRep.1) (mv3_fitsNum_packedBound hPlt (pack17_packedBound c0 hc0C))
      (mv3_fitsNum_packedBound h2lim haddRep.1)
    exact runsTo_refl _
  obtain ⟨accV, haccRep, hMac⟩ :=
    mv3_run_fn62_macRange ops (off + 3) (16 * g) 1 14 (by omega) (by decide) (by decide) hsMac
      tx idx cfg hcfg fn cs ctrl hact s hsLen hsCanon u 2 _ _ haddRep (by decide) rest alt
  let c15 := s.getD (16 * g + 15) EF3.zero
  have hc15Lt : 16 * g + 15 < 128 := by omega
  have hc15Eq : c15 = s[16 * g + 15]'(by omega) := by simp [c15, List.getD, hsLen, hc15Lt]
  have hc15C : c15.canonical := by rw [hc15Eq]; exact hsCanon _ (List.getElem_mem _)
  have hpick15 : (encodeScriptNum accV :: tail)[32 + 16 * g]? = some (encodeScriptNum (pack17 c15)) := by
    rw [show 32 + 16 * g = (16 + (16 * g + 15)) + 1 by omega, List.getElem?_cons_succ]
    simp only [tail, List.append_assoc]
    rw [List.getElem?_append_right (by rw [mv3UPowStack_len]; omega)]
    rw [mv3UPowStack_len, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simp [hsLen, hc15Lt])]
    simp [List.getElem?_map, hsLen, hc15Lt, hc15Eq]
  have hu15Rep := mv3PackedRep_scale c15 (fpPow u 15) hc15C (mv3_fe_fpPow_canon u 15)
  have h17lim : (2 + 14) * (PNat * PNat) + PNat * PNat < 128 * 256 ^ 16 := by decide
  have hunpFinal : unpack17 (accV + pack17 c15 * fpPow u 15) = evalPolyEF3 (s.drop (16 * g)) u := by
    have h := mv3PackedRep_add (by omega) haccRep hu15Rep
    exact h.2.trans ((mv3MacAccum_split15 s (16 * g) u _).trans (mv3MacAccum_group_eq s g u hsLen hg2 hu))
  have htailHead : tail = encodeScriptNum (fpPow u 16) :: encodeScriptNum (fpPow u 15) ::
      (mv3UPowStack u 14 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest) := rfl
  have hTail : RunsTo 35
      { ops, ip := off + 87, codeSep := cs, stack := encodeScriptNum accV :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := off + 90, codeSep := cs,
        stack := encodeScriptNum (pack17 (evalPolyEF3 (s.drop (16 * g)) u) * fpPow u 16) :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    have hle := hsTail.le
    have hsz3 : (#[mv3PushPosNat (32 + 16 * g), .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke] : Array Opcode).size = 3 := rfl
    rw [hsz3] at hle
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 32 + 0))) (by decide)
    apply rt_mv3PushPosNat (32 + 16 * g) (by omega) (by omega) hcfg hact (by omega) (hsTail.get 0 (by rw [hsz3]; omega))
    apply rt_push (.direct 1) (ByteArray.mk #[0x17]) hcfg hact (by omega) (hsTail.get 1 (by rw [hsz3]; omega)) (by decide) (by decide)
    rw [htailHead]
    apply rt_invoke cert_mv3_fn26_HORNER_STEP hact (by omega) (hsTail.get 2 (by rw [hsz3]; omega)) hlk26 decode_mv3FnBody_26
      ⟨hcfg, htbl, rfl, rfl, rfl, 32 + 16 * g, (2 + 14) * (PNat * PNat), accV, pack17 c15, fpPow u 16, fpPow u 15,
       mv3UPowStack u 14 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest,
       fitsNum_small (32 + 16 * g) (by omega), haccRep.1, pack17_packedBound c15 hc15C,
       mv3_fe_fpPow_canon u 16, mv3_fe_fpPow_canon u 15, h17lim, hpick15, rfl, by rw [hunpFinal]⟩
    exact runsTo_refl _
  rw [show off + 3 + 6 * 14 = off + 87 by omega] at hMac
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hHead hMac) hTail)

private theorem mv3_run_fn62_group0 (ops : Array Opcode) (off : Nat)
    (hslice : Mv3SliceAt ops mv3Fn62_group0Ops off)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasMiniVmV3Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (s : List EF3) (hsLen : s.length = 128) (hsCanon : ∀ c ∈ s, c.canonical)
    (u : Int) (hu : FpCanon u) (rest alt : List ByteArray) :
    let e := evalPolyEF3 s u
    RunsTo 114
      { ops, ip := off, codeSep := cs,
        stack := encodeScriptNum (pack17 (evalPolyEF3 (s.drop 16) u) * fpPow u 16) ::
                 (mv3UPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := off + 95, codeSep := cs,
        stack := encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 ::
                 (mv3UPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hlk58 := mv3_lk_small htbl 7 0x07 mv3FnBody_58 (mv3_enc_small 7 (by decide) (by decide)) mv3FnLookup_58
  have hs01 := mv3Slice_left hslice
  have hsHead := mv3Slice_left hs01
  have hsMac : Mv3SliceAt ops (mv3Fn62_macRange 17 1 15) (off + 3) := by
    simpa [show (#[mv3PushPosNat 17, .opPick, .opAdd] : Array Opcode).size = 3 from rfl] using mv3Slice_right hs01
  have hsTail : Mv3SliceAt ops #[.opSmallInt 7, .opInvoke] (off + 93) := by
    have hsz93 : (#[mv3PushPosNat 17, .opPick, .opAdd] ++ mv3Fn62_macRange 17 1 15).size = 93 := by
      rw [Array.size_append, mv3Fn62_macRange_size]; rfl
    simpa [hsz93] using mv3Slice_right hslice
  let tail := mv3UPowStack u 16 ++ s.map (fun c => encodeScriptNum (pack17 c)) ++ rest
  let prevE := evalPolyEF3 (s.drop 16) u
  let u16 := fpPow u 16
  let c0 := s.getD 0 EF3.zero
  have hprevC : prevE.canonical := mv3_fe_evalPolyEF3_canon _ _
  have hu16C : FpCanon u16 := mv3_fe_fpPow_canon u 16
  have hc0Eq : c0 = s[0]'(by omega) := by simp [c0, List.getD, hsLen]
  have hc0C : c0.canonical := by rw [hc0Eq]; exact hsCanon _ (List.getElem_mem _)
  have hmulRep := mv3PackedRep_scale prevE u16 hprevC hu16C
  have hc0Rep : Mv3PackedRep (PNat * PNat) c0 (pack17 c0) :=
    mv3PackedRep_mono (by decide) (mv3PackedRep_pack17 c0 hc0C)
  have h2lim : 2 * (PNat * PNat) < 128 * 256 ^ 16 := by decide
  have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have haddRep : Mv3PackedRep (2 * (PNat * PNat)) (EF3.add (EF3.scale prevE u16) c0) (pack17 prevE * u16 + pack17 c0) := by
    have h := mv3PackedRep_add (by omega) hmulRep hc0Rep
    rwa [show PNat * PNat + PNat * PNat = 2 * (PNat * PNat) by omega] at h
  have hpick0 : (encodeScriptNum (pack17 prevE * u16) :: tail)[17]? = some (encodeScriptNum (pack17 c0)) := by
    rw [show (17 : Nat) = 16 + 1 by decide, List.getElem?_cons_succ]
    simp only [tail, List.append_assoc]
    rw [List.getElem?_append_right (by rw [mv3UPowStack_len]; omega)]
    rw [mv3UPowStack_len, Nat.sub_self]
    rw [List.getElem?_append_left (by simp [hsLen])]
    simp [List.getElem?_map, hsLen, hc0Eq]
  have hP2lt : PNat * PNat < 128 * 256 ^ 16 := by decide
  have hPlt : PNat < 128 * 256 ^ 16 := by decide
  have hHead : RunsTo 3
      { ops, ip := off, codeSep := cs, stack := encodeScriptNum (pack17 prevE * u16) :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := off + 3, codeSep := cs, stack := encodeScriptNum (pack17 prevE * u16 + pack17 c0) :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    have hle := hsHead.le
    have hsz3 : (#[mv3PushPosNat 17, .opPick, .opAdd] : Array Opcode).size = 3 := rfl
    rw [hsz3] at hle
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_mv3PushPosNat 17 (by decide) (by decide) hcfg hact (by omega) (hsHead.get 0 (by rw [hsz3]; omega))
    apply rt_pick hcfg hact (by omega) (hsHead.get 1 (by rw [hsz3]; omega)) (fitsNum_small 17 (by decide)) hpick0
    apply rt_add hcfg hact (by omega) (hsHead.get 2 (by rw [hsz3]; omega))
      (mv3_fitsNum_packedBound hP2lt hmulRep.1) (mv3_fitsNum_packedBound hPlt (pack17_packedBound c0 hc0C))
      (mv3_fitsNum_packedBound h2lim haddRep.1)
    exact runsTo_refl _
  obtain ⟨accV, haccRep, hMac⟩ :=
    mv3_run_fn62_macRange ops (off + 3) 0 1 15 (by decide) (by decide) (by decide)
      (by simpa using hsMac) tx idx cfg hcfg fn cs ctrl hact s hsLen hsCanon u 2 _ _ haddRep (by decide) rest alt
  have heEq : mv3MacAccum s 0 1 15 u (EF3.add (EF3.scale prevE u16) c0) = evalPolyEF3 s u := by
    simpa [prevE, u16, c0] using mv3MacAccum_group_eq s 0 u hsLen (by decide) hu
  rcases haccRep with ⟨⟨x0, x1, x2, hx0, hx1, hx2, hvEq⟩, huEq⟩
  have h17lim : (2 + 15) * (PNat * PNat) < 128 * 256 ^ 16 := by decide
  have heVal : (⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ : EF3) = evalPolyEF3 s u := by
    have h := unpack17_of_packed (by omega : x0 < 256 ^ 17) (by omega : x1 < 256 ^ 17) (by omega : x2 < 256 ^ 17)
    rw [← hvEq] at h; exact h.symm.trans (huEq.trans heEq)
  have hTail : RunsTo 21
      { ops, ip := off + 93, codeSep := cs, stack := encodeScriptNum accV :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := off + 95, codeSep := cs,
        stack := encodeScriptNum (evalPolyEF3 s u).c2 :: encodeScriptNum (evalPolyEF3 s u).c1 ::
                 encodeScriptNum (evalPolyEF3 s u).c0 :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    have hle := hsTail.le
    have hsz2 : (#[.opSmallInt 7, .opInvoke] : Array Opcode).size = 2 := rfl
    rw [hsz2] at hle
    apply rt_cast_cost (c1 := 1 + (1 + 19 + 0)) (by decide)
    apply rt_smallInt 7 hact (by omega) (hsTail.get 0 (by rw [hsz2]; omega))
    apply rt_invoke cert_mv3_fn58_UNPK_SK hact (by omega) (hsTail.get 1 (by rw [hsz2]; omega)) hlk58 decode_mv3FnBody_58
      ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, tail, by omega, by omega, by omega, by rw [hvEq],
       by rw [show Int.ofNat x2 % P = (evalPolyEF3 s u).c2 from congrArg EF3.c2 heVal,
              show Int.ofNat x1 % P = (evalPolyEF3 s u).c1 from congrArg EF3.c1 heVal,
              show Int.ofNat x0 % P = (evalPolyEF3 s u).c0 from congrArg EF3.c0 heVal]⟩
    exact runsTo_refl _
  rw [show off + 3 + 6 * 15 = off + 93 by omega] at hMac
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hHead hMac) hTail)

private theorem mv3_run_fn62_suf (ops : Array Opcode) (off : Nat)
    (hslice : Mv3SliceAt ops mv3Fn62_sufOps off)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasMiniVmV3Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (e : EF3) (u : Int) (tail alt : List ByteArray) :
    RunsTo 44
      { ops, ip := off, codeSep := cs,
        stack := encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 ::
                 (mv3UPowStack u 16 ++ tail),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := off + 29, codeSep := cs,
        stack := encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 ::
                 encodeScriptNum ((u ^ 127) % P) :: tail,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hlk34 := mv3FnLookup_of_hasTable htbl mv3FnLookup_34
  have hle := hslice.le
  have hsz : mv3Fn62_sufOps.size = 29 := rfl
  rw [hsz] at hle
  have hu32 : (fpPow u 16 * fpPow u 16) % P = fpPow u 32 := mv3_fe_fpPow_mul u 16 16
  have hu64 : (fpPow u 32 * fpPow u 32) % P = fpPow u 64 := mv3_fe_fpPow_mul u 32 32
  have hu96 : (fpPow u 32 * fpPow u 64) % P = fpPow u 96 := mv3_fe_fpPow_mul u 32 64
  have hu112 : (fpPow u 16 * fpPow u 96) % P = fpPow u 112 := mv3_fe_fpPow_mul u 16 96
  have hu127 : (fpPow u 15 * fpPow u 112) % P = (u ^ 127) % P := by
    rw [mv3_fe_fpPow_mul u 15 112, fpPow_eq_pow_mod]
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+3+(1+(1+(1+(1+3+(1+(1+3+(1+(1+3+(1+(1+3+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))))))))))))))))) (by decide)
  apply rt_toAlt hact (by omega) (hslice.get 0 (by rw [hsz]; omega))
  apply rt_toAlt hact (by omega) (hslice.get 1 (by rw [hsz]; omega))
  apply rt_toAlt hact (by omega) (hslice.get 2 (by rw [hsz]; omega))
  -- Stack: `u^16 :: u^15 :: u^14 :: ... :: u^1 :: tail`
  change RunsTo _
    { ops, ip := off + 1 + 1 + 1, codeSep := cs,
      stack := encodeScriptNum (fpPow u 16) :: encodeScriptNum (fpPow u 15) ::
               encodeScriptNum (fpPow u 14) :: encodeScriptNum (fpPow u 13) ::
               encodeScriptNum (fpPow u 12) :: encodeScriptNum (fpPow u 11) ::
               encodeScriptNum (fpPow u 10) :: encodeScriptNum (fpPow u 9) ::
               encodeScriptNum (fpPow u 8)  :: encodeScriptNum (fpPow u 7) ::
               encodeScriptNum (fpPow u 6)  :: encodeScriptNum (fpPow u 5) ::
               encodeScriptNum (fpPow u 4)  :: encodeScriptNum (fpPow u 3) ::
               encodeScriptNum (fpPow u 2)  :: encodeScriptNum (fpPow u 1) :: tail,
      altStack := _, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } _
  apply rt_dup hact (by omega) (hslice.get 3 (by rw [hsz]; omega))
  apply rt_dup hact (by omega) (hslice.get 4 (by rw [hsz]; omega))
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by omega) (hslice.get 5 (by rw [hsz]; omega)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn34_MUL_MOD_P hact (by omega) (hslice.get 6 (by rw [hsz]; omega)) hlk34 decode_mv3FnBody_34
    ⟨hcfg, rfl, rfl, rfl, fpPow u 16, fpPow u 16, _,
     (mv3_fe_fpPow_canon u 16).1, (mv3_fe_fpPow_canon u 16).2,
     (mv3_fe_fpPow_canon u 16).1, (mv3_fe_fpPow_canon u 16).2, rfl, by rw [hu32]⟩
  apply rt_dup hact (by omega) (hslice.get 7 (by rw [hsz]; omega))
  apply rt_dup hact (by omega) (hslice.get 8 (by rw [hsz]; omega))
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by omega) (hslice.get 9 (by rw [hsz]; omega)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn34_MUL_MOD_P hact (by omega) (hslice.get 10 (by rw [hsz]; omega)) hlk34 decode_mv3FnBody_34
    ⟨hcfg, rfl, rfl, rfl, fpPow u 32, fpPow u 32, _,
     (mv3_fe_fpPow_canon u 32).1, (mv3_fe_fpPow_canon u 32).2,
     (mv3_fe_fpPow_canon u 32).1, (mv3_fe_fpPow_canon u 32).2, rfl, by rw [hu64]⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by omega) (hslice.get 11 (by rw [hsz]; omega)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn34_MUL_MOD_P hact (by omega) (hslice.get 12 (by rw [hsz]; omega)) hlk34 decode_mv3FnBody_34
    ⟨hcfg, rfl, rfl, rfl, fpPow u 32, fpPow u 64, _,
     (mv3_fe_fpPow_canon u 32).1, (mv3_fe_fpPow_canon u 32).2,
     (mv3_fe_fpPow_canon u 64).1, (mv3_fe_fpPow_canon u 64).2, rfl, by rw [hu96]⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by omega) (hslice.get 13 (by rw [hsz]; omega)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn34_MUL_MOD_P hact (by omega) (hslice.get 14 (by rw [hsz]; omega)) hlk34 decode_mv3FnBody_34
    ⟨hcfg, rfl, rfl, rfl, fpPow u 16, fpPow u 96, _,
     (mv3_fe_fpPow_canon u 16).1, (mv3_fe_fpPow_canon u 16).2,
     (mv3_fe_fpPow_canon u 96).1, (mv3_fe_fpPow_canon u 96).2, rfl, by rw [hu112]⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by omega) (hslice.get 15 (by rw [hsz]; omega)) (by decide) (by decide)
  apply rt_invoke cert_mv3_fn34_MUL_MOD_P hact (by omega) (hslice.get 16 (by rw [hsz]; omega)) hlk34 decode_mv3FnBody_34
    ⟨hcfg, rfl, rfl, rfl, fpPow u 15, fpPow u 112, _,
     (mv3_fe_fpPow_canon u 15).1, (mv3_fe_fpPow_canon u 15).2,
     (mv3_fe_fpPow_canon u 112).1, (mv3_fe_fpPow_canon u 112).2, rfl, by rw [hu127]⟩
  apply rt_toAlt hact (by omega) (hslice.get 17 (by rw [hsz]; omega))
  apply rt_2drop hact (by omega) (hslice.get 18 (by rw [hsz]; omega))
  apply rt_2drop hact (by omega) (hslice.get 19 (by rw [hsz]; omega))
  apply rt_2drop hact (by omega) (hslice.get 20 (by rw [hsz]; omega))
  apply rt_2drop hact (by omega) (hslice.get 21 (by rw [hsz]; omega))
  apply rt_2drop hact (by omega) (hslice.get 22 (by rw [hsz]; omega))
  apply rt_2drop hact (by omega) (hslice.get 23 (by rw [hsz]; omega))
  apply rt_2drop hact (by omega) (hslice.get 24 (by rw [hsz]; omega))
  apply rt_fromAlt hact (by omega) (hslice.get 25 (by rw [hsz]; omega))
  apply rt_fromAlt hact (by omega) (hslice.get 26 (by rw [hsz]; omega))
  apply rt_fromAlt hact (by omega) (hslice.get 27 (by rw [hsz]; omega))
  apply rt_fromAlt hact (by omega) (hslice.get 28 (by rw [hsz]; omega))
  exact runsTo_refl _

/-! ## Section 4: Master Theorem `cert_mv3_fn62_FINAL_EVAL` -/

set_option maxRecDepth 200000 in
private theorem mv3Fn62_slice_pre : Mv3SliceAt mv3FnOps_62 mv3Fn62_preOps 0 :=
  mv3Slice_of_list mv3FnOps_62_toList_eq rfl (by rw [mv3FnOps_62_size]; decide) (by decide)
set_option maxRecDepth 200000 in
private theorem mv3Fn62_slice_g7 : Mv3SliceAt mv3FnOps_62 mv3Fn62_group7Ops 12 :=
  mv3Slice_of_list mv3FnOps_62_toList_eq mv3Fn62_group7_toList
    (by rw [mv3FnOps_62_size]; simp [mv3Fn62_group7Ops, Array.size_append, mv3Fn62_macRange_size]) (by decide)
set_option maxRecDepth 200000 in
private theorem mv3Fn62_slice_g6 : Mv3SliceAt mv3FnOps_62 (mv3Fn62_groupOps 6) 101 :=
  mv3Slice_of_list mv3FnOps_62_toList_eq (mv3Fn62_group_toList 6)
    (by rw [mv3FnOps_62_size]; simp [mv3Fn62_groupOps, Array.size_append, mv3Fn62_macRange_size]) (by decide)
set_option maxRecDepth 200000 in
private theorem mv3Fn62_slice_g5 : Mv3SliceAt mv3FnOps_62 (mv3Fn62_groupOps 5) 191 :=
  mv3Slice_of_list mv3FnOps_62_toList_eq (mv3Fn62_group_toList 5)
    (by rw [mv3FnOps_62_size]; simp [mv3Fn62_groupOps, Array.size_append, mv3Fn62_macRange_size]) (by decide)
set_option maxRecDepth 200000 in
private theorem mv3Fn62_slice_g4 : Mv3SliceAt mv3FnOps_62 (mv3Fn62_groupOps 4) 281 :=
  mv3Slice_of_list mv3FnOps_62_toList_eq (mv3Fn62_group_toList 4)
    (by rw [mv3FnOps_62_size]; simp [mv3Fn62_groupOps, Array.size_append, mv3Fn62_macRange_size]) (by decide)
set_option maxRecDepth 200000 in
private theorem mv3Fn62_slice_g3 : Mv3SliceAt mv3FnOps_62 (mv3Fn62_groupOps 3) 371 :=
  mv3Slice_of_list mv3FnOps_62_toList_eq (mv3Fn62_group_toList 3)
    (by rw [mv3FnOps_62_size]; simp [mv3Fn62_groupOps, Array.size_append, mv3Fn62_macRange_size]) (by decide)
set_option maxRecDepth 200000 in
private theorem mv3Fn62_slice_g2 : Mv3SliceAt mv3FnOps_62 (mv3Fn62_groupOps 2) 461 :=
  mv3Slice_of_list mv3FnOps_62_toList_eq (mv3Fn62_group_toList 2)
    (by rw [mv3FnOps_62_size]; simp [mv3Fn62_groupOps, Array.size_append, mv3Fn62_macRange_size]) (by decide)
set_option maxRecDepth 200000 in
private theorem mv3Fn62_slice_g1 : Mv3SliceAt mv3FnOps_62 (mv3Fn62_groupOps 1) 551 :=
  mv3Slice_of_list mv3FnOps_62_toList_eq (mv3Fn62_group_toList 1)
    (by rw [mv3FnOps_62_size]; simp [mv3Fn62_groupOps, Array.size_append, mv3Fn62_macRange_size]) (by decide)
set_option maxRecDepth 200000 in
private theorem mv3Fn62_slice_g0 : Mv3SliceAt mv3FnOps_62 mv3Fn62_group0Ops 641 :=
  mv3Slice_of_list mv3FnOps_62_toList_eq mv3Fn62_group0_toList
    (by rw [mv3FnOps_62_size]; simp [mv3Fn62_group0Ops, Array.size_append, mv3Fn62_macRange_size]) (by decide)
set_option maxRecDepth 200000 in
private theorem mv3Fn62_slice_suf : Mv3SliceAt mv3FnOps_62 mv3Fn62_sufOps 736 :=
  mv3Slice_of_list mv3FnOps_62_toList_eq rfl (by rw [mv3FnOps_62_size]; decide) (by decide)

/-- **Certified `mv3FnBody_62` (`FINAL_EVAL`, 765 ops, exact cost 1143):**
    Evaluates the 128-coefficient `F_{p³}` polynomial `coeffs` at base-field point `u ∈ F_p`,
    returning exact `WhirD13V2Spec.finalEvalSpec coeffs u = (evalPoly128EF3 coeffs u, u^127 mod P)`
    while preserving all 128 packed coefficients on the stack! -/
theorem cert_mv3_fn62_FINAL_EVAL :
    FnSpec mv3FnOps_62 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 1143 ∧ altOut = alt ∧ fnOut = fn ∧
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
  have hS_pre := mv3Fn62_slice_pre
  have hS_g7  := mv3Fn62_slice_g7
  have hS_g6  := mv3Fn62_slice_g6
  have hS_g5  := mv3Fn62_slice_g5
  have hS_g4  := mv3Fn62_slice_g4
  have hS_g3  := mv3Fn62_slice_g3
  have hS_g2  := mv3Fn62_slice_g2
  have hS_g1  := mv3Fn62_slice_g1
  have hS_g0  := mv3Fn62_slice_g0
  have hS_suf := mv3Fn62_slice_suf
  have hR_pre := mv3_run_fn62_pre mv3FnOps_62 hS_pre tx idx cfg hcfg fnOut htbl cs ctrl hact u hu
    (s.map (fun c => encodeScriptNum (pack17 c)) ++ rest) altOut
  have hR_g7 := mv3_run_fn62_group7 mv3FnOps_62 12 hS_g7 tx idx cfg hcfg fnOut htbl cs ctrl hact s hsLen hsCanon u hu rest altOut
  have hR_g6 := mv3_run_fn62_group mv3FnOps_62 101 6 (by decide) (by decide) hS_g6 tx idx cfg hcfg fnOut htbl cs ctrl hact s hsLen hsCanon u hu rest altOut
  have hR_g5 := mv3_run_fn62_group mv3FnOps_62 191 5 (by decide) (by decide) hS_g5 tx idx cfg hcfg fnOut htbl cs ctrl hact s hsLen hsCanon u hu rest altOut
  have hR_g4 := mv3_run_fn62_group mv3FnOps_62 281 4 (by decide) (by decide) hS_g4 tx idx cfg hcfg fnOut htbl cs ctrl hact s hsLen hsCanon u hu rest altOut
  have hR_g3 := mv3_run_fn62_group mv3FnOps_62 371 3 (by decide) (by decide) hS_g3 tx idx cfg hcfg fnOut htbl cs ctrl hact s hsLen hsCanon u hu rest altOut
  have hR_g2 := mv3_run_fn62_group mv3FnOps_62 461 2 (by decide) (by decide) hS_g2 tx idx cfg hcfg fnOut htbl cs ctrl hact s hsLen hsCanon u hu rest altOut
  have hR_g1 := mv3_run_fn62_group mv3FnOps_62 551 1 (by decide) (by decide) hS_g1 tx idx cfg hcfg fnOut htbl cs ctrl hact s hsLen hsCanon u hu rest altOut
  have hR_g0 := mv3_run_fn62_group0 mv3FnOps_62 641 hS_g0 tx idx cfg hcfg fnOut htbl cs ctrl hact s hsLen hsCanon u hu rest altOut
  have hR_suf := mv3_run_fn62_suf mv3FnOps_62 736 hS_suf tx idx cfg hcfg fnOut htbl cs ctrl hact (evalPolyEF3 s u) u
    (s.map (fun c => encodeScriptNum (pack17 c)) ++ rest) altOut
  have hTot := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hR_pre hR_g7) hR_g6) hR_g5) hR_g4) hR_g3) hR_g2) hR_g1) hR_g0) hR_suf
  rw [show (736 + 29 : Nat) = mv3FnOps_62.size by rw [mv3FnOps_62_size]] at hTot
  exact rt_cast_cost (by decide) hTot

end CashVM.MiniVmV3Cert

